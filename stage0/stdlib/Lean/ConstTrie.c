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
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_parentOf(lean_object* v_x_635_){
_start:
{
if (lean_obj_tag(v_x_635_) == 0)
{
return v_x_635_;
}
else
{
lean_object* v_pre_636_; 
v_pre_636_ = lean_ctor_get(v_x_635_, 0);
lean_inc(v_pre_636_);
return v_pre_636_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_parentOf___boxed(lean_object* v_x_637_){
_start:
{
lean_object* v_res_638_; 
v_res_638_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_parentOf(v_x_637_);
lean_dec(v_x_637_);
return v_res_638_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg(lean_object* v_a_639_, lean_object* v_x_640_){
_start:
{
if (lean_obj_tag(v_x_640_) == 0)
{
uint8_t v___x_641_; 
v___x_641_ = 0;
return v___x_641_;
}
else
{
lean_object* v_key_642_; lean_object* v_tail_643_; uint8_t v___x_644_; 
v_key_642_ = lean_ctor_get(v_x_640_, 0);
v_tail_643_ = lean_ctor_get(v_x_640_, 2);
v___x_644_ = lean_name_eq(v_key_642_, v_a_639_);
if (v___x_644_ == 0)
{
v_x_640_ = v_tail_643_;
goto _start;
}
else
{
return v___x_644_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg___boxed(lean_object* v_a_646_, lean_object* v_x_647_){
_start:
{
uint8_t v_res_648_; lean_object* v_r_649_; 
v_res_648_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg(v_a_646_, v_x_647_);
lean_dec(v_x_647_);
lean_dec(v_a_646_);
v_r_649_ = lean_box(v_res_648_);
return v_r_649_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0___redArg(lean_object* v_m_650_, lean_object* v_a_651_){
_start:
{
lean_object* v_buckets_652_; lean_object* v___x_653_; uint64_t v___y_655_; 
v_buckets_652_ = lean_ctor_get(v_m_650_, 1);
v___x_653_ = lean_array_get_size(v_buckets_652_);
if (lean_obj_tag(v_a_651_) == 0)
{
uint64_t v___x_669_; 
v___x_669_ = 1723ULL;
v___y_655_ = v___x_669_;
goto v___jp_654_;
}
else
{
uint64_t v_hash_670_; 
v_hash_670_ = lean_ctor_get_uint64(v_a_651_, sizeof(void*)*2);
v___y_655_ = v_hash_670_;
goto v___jp_654_;
}
v___jp_654_:
{
uint64_t v___x_656_; uint64_t v___x_657_; uint64_t v_fold_658_; uint64_t v___x_659_; uint64_t v___x_660_; uint64_t v___x_661_; size_t v___x_662_; size_t v___x_663_; size_t v___x_664_; size_t v___x_665_; size_t v___x_666_; lean_object* v___x_667_; uint8_t v___x_668_; 
v___x_656_ = 32ULL;
v___x_657_ = lean_uint64_shift_right(v___y_655_, v___x_656_);
v_fold_658_ = lean_uint64_xor(v___y_655_, v___x_657_);
v___x_659_ = 16ULL;
v___x_660_ = lean_uint64_shift_right(v_fold_658_, v___x_659_);
v___x_661_ = lean_uint64_xor(v_fold_658_, v___x_660_);
v___x_662_ = lean_uint64_to_usize(v___x_661_);
v___x_663_ = lean_usize_of_nat(v___x_653_);
v___x_664_ = ((size_t)1ULL);
v___x_665_ = lean_usize_sub(v___x_663_, v___x_664_);
v___x_666_ = lean_usize_land(v___x_662_, v___x_665_);
v___x_667_ = lean_array_uget_borrowed(v_buckets_652_, v___x_666_);
v___x_668_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg(v_a_651_, v___x_667_);
return v___x_668_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0___redArg___boxed(lean_object* v_m_671_, lean_object* v_a_672_){
_start:
{
uint8_t v_res_673_; lean_object* v_r_674_; 
v_res_673_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0___redArg(v_m_671_, v_a_672_);
lean_dec(v_a_672_);
lean_dec_ref(v_m_671_);
v_r_674_ = lean_box(v_res_673_);
return v_r_674_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3_spec__5___redArg(lean_object* v_x_675_, lean_object* v_x_676_){
_start:
{
if (lean_obj_tag(v_x_676_) == 0)
{
return v_x_675_;
}
else
{
lean_object* v_key_677_; lean_object* v_value_678_; lean_object* v_tail_679_; lean_object* v___x_681_; uint8_t v_isShared_682_; uint8_t v_isSharedCheck_705_; 
v_key_677_ = lean_ctor_get(v_x_676_, 0);
v_value_678_ = lean_ctor_get(v_x_676_, 1);
v_tail_679_ = lean_ctor_get(v_x_676_, 2);
v_isSharedCheck_705_ = !lean_is_exclusive(v_x_676_);
if (v_isSharedCheck_705_ == 0)
{
v___x_681_ = v_x_676_;
v_isShared_682_ = v_isSharedCheck_705_;
goto v_resetjp_680_;
}
else
{
lean_inc(v_tail_679_);
lean_inc(v_value_678_);
lean_inc(v_key_677_);
lean_dec(v_x_676_);
v___x_681_ = lean_box(0);
v_isShared_682_ = v_isSharedCheck_705_;
goto v_resetjp_680_;
}
v_resetjp_680_:
{
lean_object* v___x_683_; uint64_t v___y_685_; 
v___x_683_ = lean_array_get_size(v_x_675_);
if (lean_obj_tag(v_key_677_) == 0)
{
uint64_t v___x_703_; 
v___x_703_ = 1723ULL;
v___y_685_ = v___x_703_;
goto v___jp_684_;
}
else
{
uint64_t v_hash_704_; 
v_hash_704_ = lean_ctor_get_uint64(v_key_677_, sizeof(void*)*2);
v___y_685_ = v_hash_704_;
goto v___jp_684_;
}
v___jp_684_:
{
uint64_t v___x_686_; uint64_t v___x_687_; uint64_t v_fold_688_; uint64_t v___x_689_; uint64_t v___x_690_; uint64_t v___x_691_; size_t v___x_692_; size_t v___x_693_; size_t v___x_694_; size_t v___x_695_; size_t v___x_696_; lean_object* v___x_697_; lean_object* v___x_699_; 
v___x_686_ = 32ULL;
v___x_687_ = lean_uint64_shift_right(v___y_685_, v___x_686_);
v_fold_688_ = lean_uint64_xor(v___y_685_, v___x_687_);
v___x_689_ = 16ULL;
v___x_690_ = lean_uint64_shift_right(v_fold_688_, v___x_689_);
v___x_691_ = lean_uint64_xor(v_fold_688_, v___x_690_);
v___x_692_ = lean_uint64_to_usize(v___x_691_);
v___x_693_ = lean_usize_of_nat(v___x_683_);
v___x_694_ = ((size_t)1ULL);
v___x_695_ = lean_usize_sub(v___x_693_, v___x_694_);
v___x_696_ = lean_usize_land(v___x_692_, v___x_695_);
v___x_697_ = lean_array_uget_borrowed(v_x_675_, v___x_696_);
lean_inc(v___x_697_);
if (v_isShared_682_ == 0)
{
lean_ctor_set(v___x_681_, 2, v___x_697_);
v___x_699_ = v___x_681_;
goto v_reusejp_698_;
}
else
{
lean_object* v_reuseFailAlloc_702_; 
v_reuseFailAlloc_702_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_702_, 0, v_key_677_);
lean_ctor_set(v_reuseFailAlloc_702_, 1, v_value_678_);
lean_ctor_set(v_reuseFailAlloc_702_, 2, v___x_697_);
v___x_699_ = v_reuseFailAlloc_702_;
goto v_reusejp_698_;
}
v_reusejp_698_:
{
lean_object* v___x_700_; 
v___x_700_ = lean_array_uset(v_x_675_, v___x_696_, v___x_699_);
v_x_675_ = v___x_700_;
v_x_676_ = v_tail_679_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3___redArg(lean_object* v_i_706_, lean_object* v_source_707_, lean_object* v_target_708_){
_start:
{
lean_object* v___x_709_; uint8_t v___x_710_; 
v___x_709_ = lean_array_get_size(v_source_707_);
v___x_710_ = lean_nat_dec_lt(v_i_706_, v___x_709_);
if (v___x_710_ == 0)
{
lean_dec_ref(v_source_707_);
lean_dec(v_i_706_);
return v_target_708_;
}
else
{
lean_object* v_es_711_; lean_object* v___x_712_; lean_object* v_source_713_; lean_object* v_target_714_; lean_object* v___x_715_; lean_object* v___x_716_; 
v_es_711_ = lean_array_fget(v_source_707_, v_i_706_);
v___x_712_ = lean_box(0);
v_source_713_ = lean_array_fset(v_source_707_, v_i_706_, v___x_712_);
v_target_714_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3_spec__5___redArg(v_target_708_, v_es_711_);
v___x_715_ = lean_unsigned_to_nat(1u);
v___x_716_ = lean_nat_add(v_i_706_, v___x_715_);
lean_dec(v_i_706_);
v_i_706_ = v___x_716_;
v_source_707_ = v_source_713_;
v_target_708_ = v_target_714_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2___redArg(lean_object* v_data_718_){
_start:
{
lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v_nbuckets_721_; lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v___x_726_; 
v___x_719_ = lean_array_get_size(v_data_718_);
v___x_720_ = lean_unsigned_to_nat(2u);
v_nbuckets_721_ = lean_nat_mul(v___x_719_, v___x_720_);
v___x_722_ = lean_unsigned_to_nat(0u);
v___x_723_ = lean_box(0);
v___x_724_ = lean_mk_array(v_nbuckets_721_, v___x_723_);
v___x_725_ = lean_array_propagate_mark(v_data_718_, v___x_724_);
v___x_726_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3___redArg(v___x_722_, v_data_718_, v___x_725_);
return v___x_726_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1___redArg(lean_object* v_m_727_, lean_object* v_a_728_, lean_object* v_b_729_){
_start:
{
lean_object* v_size_730_; lean_object* v_buckets_731_; lean_object* v___x_732_; uint64_t v___y_734_; 
v_size_730_ = lean_ctor_get(v_m_727_, 0);
v_buckets_731_ = lean_ctor_get(v_m_727_, 1);
v___x_732_ = lean_array_get_size(v_buckets_731_);
if (lean_obj_tag(v_a_728_) == 0)
{
uint64_t v___x_771_; 
v___x_771_ = 1723ULL;
v___y_734_ = v___x_771_;
goto v___jp_733_;
}
else
{
uint64_t v_hash_772_; 
v_hash_772_ = lean_ctor_get_uint64(v_a_728_, sizeof(void*)*2);
v___y_734_ = v_hash_772_;
goto v___jp_733_;
}
v___jp_733_:
{
uint64_t v___x_735_; uint64_t v___x_736_; uint64_t v_fold_737_; uint64_t v___x_738_; uint64_t v___x_739_; uint64_t v___x_740_; size_t v___x_741_; size_t v___x_742_; size_t v___x_743_; size_t v___x_744_; size_t v___x_745_; lean_object* v_bkt_746_; uint8_t v___x_747_; 
v___x_735_ = 32ULL;
v___x_736_ = lean_uint64_shift_right(v___y_734_, v___x_735_);
v_fold_737_ = lean_uint64_xor(v___y_734_, v___x_736_);
v___x_738_ = 16ULL;
v___x_739_ = lean_uint64_shift_right(v_fold_737_, v___x_738_);
v___x_740_ = lean_uint64_xor(v_fold_737_, v___x_739_);
v___x_741_ = lean_uint64_to_usize(v___x_740_);
v___x_742_ = lean_usize_of_nat(v___x_732_);
v___x_743_ = ((size_t)1ULL);
v___x_744_ = lean_usize_sub(v___x_742_, v___x_743_);
v___x_745_ = lean_usize_land(v___x_741_, v___x_744_);
v_bkt_746_ = lean_array_uget_borrowed(v_buckets_731_, v___x_745_);
v___x_747_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg(v_a_728_, v_bkt_746_);
if (v___x_747_ == 0)
{
lean_object* v___x_749_; uint8_t v_isShared_750_; uint8_t v_isSharedCheck_768_; 
lean_inc_ref(v_buckets_731_);
lean_inc(v_size_730_);
v_isSharedCheck_768_ = !lean_is_exclusive(v_m_727_);
if (v_isSharedCheck_768_ == 0)
{
lean_object* v_unused_769_; lean_object* v_unused_770_; 
v_unused_769_ = lean_ctor_get(v_m_727_, 1);
lean_dec(v_unused_769_);
v_unused_770_ = lean_ctor_get(v_m_727_, 0);
lean_dec(v_unused_770_);
v___x_749_ = v_m_727_;
v_isShared_750_ = v_isSharedCheck_768_;
goto v_resetjp_748_;
}
else
{
lean_dec(v_m_727_);
v___x_749_ = lean_box(0);
v_isShared_750_ = v_isSharedCheck_768_;
goto v_resetjp_748_;
}
v_resetjp_748_:
{
lean_object* v___x_751_; lean_object* v_size_x27_752_; lean_object* v___x_753_; lean_object* v_buckets_x27_754_; lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v___x_757_; lean_object* v___x_758_; lean_object* v___x_759_; uint8_t v___x_760_; 
v___x_751_ = lean_unsigned_to_nat(1u);
v_size_x27_752_ = lean_nat_add(v_size_730_, v___x_751_);
lean_dec(v_size_730_);
lean_inc(v_bkt_746_);
v___x_753_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_753_, 0, v_a_728_);
lean_ctor_set(v___x_753_, 1, v_b_729_);
lean_ctor_set(v___x_753_, 2, v_bkt_746_);
v_buckets_x27_754_ = lean_array_uset(v_buckets_731_, v___x_745_, v___x_753_);
v___x_755_ = lean_unsigned_to_nat(4u);
v___x_756_ = lean_nat_mul(v_size_x27_752_, v___x_755_);
v___x_757_ = lean_unsigned_to_nat(3u);
v___x_758_ = lean_nat_div(v___x_756_, v___x_757_);
lean_dec(v___x_756_);
v___x_759_ = lean_array_get_size(v_buckets_x27_754_);
v___x_760_ = lean_nat_dec_le(v___x_758_, v___x_759_);
lean_dec(v___x_758_);
if (v___x_760_ == 0)
{
lean_object* v_val_761_; lean_object* v___x_763_; 
v_val_761_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2___redArg(v_buckets_x27_754_);
if (v_isShared_750_ == 0)
{
lean_ctor_set(v___x_749_, 1, v_val_761_);
lean_ctor_set(v___x_749_, 0, v_size_x27_752_);
v___x_763_ = v___x_749_;
goto v_reusejp_762_;
}
else
{
lean_object* v_reuseFailAlloc_764_; 
v_reuseFailAlloc_764_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_764_, 0, v_size_x27_752_);
lean_ctor_set(v_reuseFailAlloc_764_, 1, v_val_761_);
v___x_763_ = v_reuseFailAlloc_764_;
goto v_reusejp_762_;
}
v_reusejp_762_:
{
return v___x_763_;
}
}
else
{
lean_object* v___x_766_; 
if (v_isShared_750_ == 0)
{
lean_ctor_set(v___x_749_, 1, v_buckets_x27_754_);
lean_ctor_set(v___x_749_, 0, v_size_x27_752_);
v___x_766_ = v___x_749_;
goto v_reusejp_765_;
}
else
{
lean_object* v_reuseFailAlloc_767_; 
v_reuseFailAlloc_767_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_767_, 0, v_size_x27_752_);
lean_ctor_set(v_reuseFailAlloc_767_, 1, v_buckets_x27_754_);
v___x_766_ = v_reuseFailAlloc_767_;
goto v_reusejp_765_;
}
v_reusejp_765_:
{
return v___x_766_;
}
}
}
}
else
{
lean_dec(v_b_729_);
lean_dec(v_a_728_);
return v_m_727_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4___lam__0(lean_object* v_cur_775_, lean_object* v_cs_x3f_776_){
_start:
{
lean_object* v___y_778_; 
if (lean_obj_tag(v_cs_x3f_776_) == 0)
{
lean_object* v___x_781_; 
v___x_781_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4___lam__0___closed__0));
v___y_778_ = v___x_781_;
goto v___jp_777_;
}
else
{
lean_object* v_val_782_; 
v_val_782_ = lean_ctor_get(v_cs_x3f_776_, 0);
lean_inc(v_val_782_);
lean_dec_ref_known(v_cs_x3f_776_, 1);
v___y_778_ = v_val_782_;
goto v___jp_777_;
}
v___jp_777_:
{
lean_object* v___x_779_; lean_object* v___x_780_; 
v___x_779_ = lean_array_push(v___y_778_, v_cur_775_);
v___x_780_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_780_, 0, v___x_779_);
return v___x_780_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4(lean_object* v_cur_783_, lean_object* v_a_784_, lean_object* v_x_785_){
_start:
{
if (lean_obj_tag(v_x_785_) == 0)
{
lean_object* v___x_786_; lean_object* v___x_787_; lean_object* v_val_788_; lean_object* v___x_789_; 
v___x_786_ = lean_box(0);
v___x_787_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4___lam__0(v_cur_783_, v___x_786_);
v_val_788_ = lean_ctor_get(v___x_787_, 0);
lean_inc(v_val_788_);
lean_dec(v___x_787_);
v___x_789_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_789_, 0, v_a_784_);
lean_ctor_set(v___x_789_, 1, v_val_788_);
lean_ctor_set(v___x_789_, 2, v_x_785_);
return v___x_789_;
}
else
{
lean_object* v_key_790_; lean_object* v_value_791_; lean_object* v_tail_792_; lean_object* v___x_794_; uint8_t v_isShared_795_; uint8_t v_isSharedCheck_807_; 
v_key_790_ = lean_ctor_get(v_x_785_, 0);
v_value_791_ = lean_ctor_get(v_x_785_, 1);
v_tail_792_ = lean_ctor_get(v_x_785_, 2);
v_isSharedCheck_807_ = !lean_is_exclusive(v_x_785_);
if (v_isSharedCheck_807_ == 0)
{
v___x_794_ = v_x_785_;
v_isShared_795_ = v_isSharedCheck_807_;
goto v_resetjp_793_;
}
else
{
lean_inc(v_tail_792_);
lean_inc(v_value_791_);
lean_inc(v_key_790_);
lean_dec(v_x_785_);
v___x_794_ = lean_box(0);
v_isShared_795_ = v_isSharedCheck_807_;
goto v_resetjp_793_;
}
v_resetjp_793_:
{
uint8_t v___x_796_; 
v___x_796_ = lean_name_eq(v_key_790_, v_a_784_);
if (v___x_796_ == 0)
{
lean_object* v_tail_797_; lean_object* v___x_799_; 
v_tail_797_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4(v_cur_783_, v_a_784_, v_tail_792_);
if (v_isShared_795_ == 0)
{
lean_ctor_set(v___x_794_, 2, v_tail_797_);
v___x_799_ = v___x_794_;
goto v_reusejp_798_;
}
else
{
lean_object* v_reuseFailAlloc_800_; 
v_reuseFailAlloc_800_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_800_, 0, v_key_790_);
lean_ctor_set(v_reuseFailAlloc_800_, 1, v_value_791_);
lean_ctor_set(v_reuseFailAlloc_800_, 2, v_tail_797_);
v___x_799_ = v_reuseFailAlloc_800_;
goto v_reusejp_798_;
}
v_reusejp_798_:
{
return v___x_799_;
}
}
else
{
lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v_val_803_; lean_object* v___x_805_; 
lean_dec(v_key_790_);
v___x_801_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_801_, 0, v_value_791_);
v___x_802_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4___lam__0(v_cur_783_, v___x_801_);
v_val_803_ = lean_ctor_get(v___x_802_, 0);
lean_inc(v_val_803_);
lean_dec(v___x_802_);
if (v_isShared_795_ == 0)
{
lean_ctor_set(v___x_794_, 1, v_val_803_);
lean_ctor_set(v___x_794_, 0, v_a_784_);
v___x_805_ = v___x_794_;
goto v_reusejp_804_;
}
else
{
lean_object* v_reuseFailAlloc_806_; 
v_reuseFailAlloc_806_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_806_, 0, v_a_784_);
lean_ctor_set(v_reuseFailAlloc_806_, 1, v_val_803_);
lean_ctor_set(v_reuseFailAlloc_806_, 2, v_tail_792_);
v___x_805_ = v_reuseFailAlloc_806_;
goto v_reusejp_804_;
}
v_reusejp_804_:
{
return v___x_805_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2(lean_object* v_cur_808_, lean_object* v_m_809_, lean_object* v_a_810_){
_start:
{
lean_object* v___y_812_; size_t v___y_813_; lean_object* v___y_814_; lean_object* v___y_815_; lean_object* v_size_818_; lean_object* v_buckets_819_; lean_object* v___x_821_; uint8_t v_isShared_822_; uint8_t v_isSharedCheck_866_; 
v_size_818_ = lean_ctor_get(v_m_809_, 0);
v_buckets_819_ = lean_ctor_get(v_m_809_, 1);
v_isSharedCheck_866_ = !lean_is_exclusive(v_m_809_);
if (v_isSharedCheck_866_ == 0)
{
v___x_821_ = v_m_809_;
v_isShared_822_ = v_isSharedCheck_866_;
goto v_resetjp_820_;
}
else
{
lean_inc(v_buckets_819_);
lean_inc(v_size_818_);
lean_dec(v_m_809_);
v___x_821_ = lean_box(0);
v_isShared_822_ = v_isSharedCheck_866_;
goto v_resetjp_820_;
}
v___jp_811_:
{
lean_object* v___x_816_; lean_object* v___x_817_; 
v___x_816_ = lean_array_uset(v___y_812_, v___y_813_, v___y_814_);
v___x_817_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_817_, 0, v___y_815_);
lean_ctor_set(v___x_817_, 1, v___x_816_);
return v___x_817_;
}
v_resetjp_820_:
{
lean_object* v___x_823_; uint64_t v___y_825_; 
v___x_823_ = lean_array_get_size(v_buckets_819_);
if (lean_obj_tag(v_a_810_) == 0)
{
uint64_t v___x_864_; 
v___x_864_ = 1723ULL;
v___y_825_ = v___x_864_;
goto v___jp_824_;
}
else
{
uint64_t v_hash_865_; 
v_hash_865_ = lean_ctor_get_uint64(v_a_810_, sizeof(void*)*2);
v___y_825_ = v_hash_865_;
goto v___jp_824_;
}
v___jp_824_:
{
uint64_t v___x_826_; uint64_t v___x_827_; uint64_t v_fold_828_; uint64_t v___x_829_; uint64_t v___x_830_; uint64_t v___x_831_; size_t v___x_832_; size_t v___x_833_; size_t v___x_834_; size_t v___x_835_; size_t v___x_836_; lean_object* v_bkt_837_; uint8_t v___x_838_; 
v___x_826_ = 32ULL;
v___x_827_ = lean_uint64_shift_right(v___y_825_, v___x_826_);
v_fold_828_ = lean_uint64_xor(v___y_825_, v___x_827_);
v___x_829_ = 16ULL;
v___x_830_ = lean_uint64_shift_right(v_fold_828_, v___x_829_);
v___x_831_ = lean_uint64_xor(v_fold_828_, v___x_830_);
v___x_832_ = lean_uint64_to_usize(v___x_831_);
v___x_833_ = lean_usize_of_nat(v___x_823_);
v___x_834_ = ((size_t)1ULL);
v___x_835_ = lean_usize_sub(v___x_833_, v___x_834_);
v___x_836_ = lean_usize_land(v___x_832_, v___x_835_);
v_bkt_837_ = lean_array_uget_borrowed(v_buckets_819_, v___x_836_);
v___x_838_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg(v_a_810_, v_bkt_837_);
if (v___x_838_ == 0)
{
lean_object* v___x_839_; lean_object* v___x_840_; lean_object* v___x_841_; lean_object* v_size_x27_842_; lean_object* v___x_843_; lean_object* v_buckets_x27_844_; lean_object* v___x_845_; lean_object* v___x_846_; lean_object* v___x_847_; lean_object* v___x_848_; lean_object* v___x_849_; uint8_t v___x_850_; 
v___x_839_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4___lam__0___closed__0));
v___x_840_ = lean_array_push(v___x_839_, v_cur_808_);
v___x_841_ = lean_unsigned_to_nat(1u);
v_size_x27_842_ = lean_nat_add(v_size_818_, v___x_841_);
lean_dec(v_size_818_);
lean_inc(v_bkt_837_);
v___x_843_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_843_, 0, v_a_810_);
lean_ctor_set(v___x_843_, 1, v___x_840_);
lean_ctor_set(v___x_843_, 2, v_bkt_837_);
v_buckets_x27_844_ = lean_array_uset(v_buckets_819_, v___x_836_, v___x_843_);
v___x_845_ = lean_unsigned_to_nat(4u);
v___x_846_ = lean_nat_mul(v_size_x27_842_, v___x_845_);
v___x_847_ = lean_unsigned_to_nat(3u);
v___x_848_ = lean_nat_div(v___x_846_, v___x_847_);
lean_dec(v___x_846_);
v___x_849_ = lean_array_get_size(v_buckets_x27_844_);
v___x_850_ = lean_nat_dec_le(v___x_848_, v___x_849_);
lean_dec(v___x_848_);
if (v___x_850_ == 0)
{
lean_object* v_val_851_; lean_object* v___x_853_; 
v_val_851_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2___redArg(v_buckets_x27_844_);
if (v_isShared_822_ == 0)
{
lean_ctor_set(v___x_821_, 1, v_val_851_);
lean_ctor_set(v___x_821_, 0, v_size_x27_842_);
v___x_853_ = v___x_821_;
goto v_reusejp_852_;
}
else
{
lean_object* v_reuseFailAlloc_854_; 
v_reuseFailAlloc_854_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_854_, 0, v_size_x27_842_);
lean_ctor_set(v_reuseFailAlloc_854_, 1, v_val_851_);
v___x_853_ = v_reuseFailAlloc_854_;
goto v_reusejp_852_;
}
v_reusejp_852_:
{
return v___x_853_;
}
}
else
{
lean_object* v___x_856_; 
if (v_isShared_822_ == 0)
{
lean_ctor_set(v___x_821_, 1, v_buckets_x27_844_);
lean_ctor_set(v___x_821_, 0, v_size_x27_842_);
v___x_856_ = v___x_821_;
goto v_reusejp_855_;
}
else
{
lean_object* v_reuseFailAlloc_857_; 
v_reuseFailAlloc_857_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_857_, 0, v_size_x27_842_);
lean_ctor_set(v_reuseFailAlloc_857_, 1, v_buckets_x27_844_);
v___x_856_ = v_reuseFailAlloc_857_;
goto v_reusejp_855_;
}
v_reusejp_855_:
{
return v___x_856_;
}
}
}
else
{
lean_object* v___x_858_; lean_object* v_buckets_x27_859_; lean_object* v_bkt_x27_860_; uint8_t v___x_861_; 
lean_inc(v_bkt_837_);
lean_del_object(v___x_821_);
v___x_858_ = lean_box(0);
v_buckets_x27_859_ = lean_array_uset(v_buckets_819_, v___x_836_, v___x_858_);
lean_inc(v_a_810_);
v_bkt_x27_860_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4(v_cur_808_, v_a_810_, v_bkt_837_);
v___x_861_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg(v_a_810_, v_bkt_x27_860_);
lean_dec(v_a_810_);
if (v___x_861_ == 0)
{
lean_object* v___x_862_; lean_object* v___x_863_; 
v___x_862_ = lean_unsigned_to_nat(1u);
v___x_863_ = lean_nat_sub(v_size_818_, v___x_862_);
lean_dec(v_size_818_);
v___y_812_ = v_buckets_x27_859_;
v___y_813_ = v___x_836_;
v___y_814_ = v_bkt_x27_860_;
v___y_815_ = v___x_863_;
goto v___jp_811_;
}
else
{
v___y_812_ = v_buckets_x27_859_;
v___y_813_ = v___x_836_;
v___y_814_ = v_bkt_x27_860_;
v___y_815_ = v_size_818_;
goto v___jp_811_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName___redArg(lean_object* v_b_867_, lean_object* v_cur_868_){
_start:
{
lean_object* v___x_869_; uint8_t v___x_870_; 
v___x_869_ = lean_box(0);
v___x_870_ = lean_name_eq(v_cur_868_, v___x_869_);
if (v___x_870_ == 0)
{
lean_object* v_values_871_; lean_object* v_seen_872_; lean_object* v_children_873_; uint8_t v___x_874_; 
v_values_871_ = lean_ctor_get(v_b_867_, 0);
v_seen_872_ = lean_ctor_get(v_b_867_, 1);
v_children_873_ = lean_ctor_get(v_b_867_, 2);
v___x_874_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0___redArg(v_seen_872_, v_cur_868_);
if (v___x_874_ == 0)
{
lean_object* v___x_876_; uint8_t v_isShared_877_; uint8_t v_isSharedCheck_888_; 
lean_inc_ref(v_children_873_);
lean_inc_ref(v_seen_872_);
lean_inc_ref(v_values_871_);
v_isSharedCheck_888_ = !lean_is_exclusive(v_b_867_);
if (v_isSharedCheck_888_ == 0)
{
lean_object* v_unused_889_; lean_object* v_unused_890_; lean_object* v_unused_891_; 
v_unused_889_ = lean_ctor_get(v_b_867_, 2);
lean_dec(v_unused_889_);
v_unused_890_ = lean_ctor_get(v_b_867_, 1);
lean_dec(v_unused_890_);
v_unused_891_ = lean_ctor_get(v_b_867_, 0);
lean_dec(v_unused_891_);
v___x_876_ = v_b_867_;
v_isShared_877_ = v_isSharedCheck_888_;
goto v_resetjp_875_;
}
else
{
lean_dec(v_b_867_);
v___x_876_ = lean_box(0);
v_isShared_877_ = v_isSharedCheck_888_;
goto v_resetjp_875_;
}
v_resetjp_875_:
{
lean_object* v___x_878_; lean_object* v___x_879_; lean_object* v___y_881_; 
v___x_878_ = lean_box(0);
lean_inc(v_cur_868_);
v___x_879_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1___redArg(v_seen_872_, v_cur_868_, v___x_878_);
if (lean_obj_tag(v_cur_868_) == 0)
{
v___y_881_ = v_cur_868_;
goto v___jp_880_;
}
else
{
lean_object* v_pre_887_; 
v_pre_887_ = lean_ctor_get(v_cur_868_, 0);
lean_inc(v_pre_887_);
v___y_881_ = v_pre_887_;
goto v___jp_880_;
}
v___jp_880_:
{
lean_object* v___x_882_; lean_object* v___x_884_; 
lean_inc(v___y_881_);
v___x_882_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2(v_cur_868_, v_children_873_, v___y_881_);
if (v_isShared_877_ == 0)
{
lean_ctor_set(v___x_876_, 2, v___x_882_);
lean_ctor_set(v___x_876_, 1, v___x_879_);
v___x_884_ = v___x_876_;
goto v_reusejp_883_;
}
else
{
lean_object* v_reuseFailAlloc_886_; 
v_reuseFailAlloc_886_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_886_, 0, v_values_871_);
lean_ctor_set(v_reuseFailAlloc_886_, 1, v___x_879_);
lean_ctor_set(v_reuseFailAlloc_886_, 2, v___x_882_);
v___x_884_ = v_reuseFailAlloc_886_;
goto v_reusejp_883_;
}
v_reusejp_883_:
{
v_b_867_ = v___x_884_;
v_cur_868_ = v___y_881_;
goto _start;
}
}
}
}
else
{
lean_dec(v_cur_868_);
return v_b_867_;
}
}
else
{
lean_dec(v_cur_868_);
return v_b_867_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName(lean_object* v_00_u03b1_892_, lean_object* v_b_893_, lean_object* v_cur_894_){
_start:
{
lean_object* v___x_895_; 
v___x_895_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName___redArg(v_b_893_, v_cur_894_);
return v___x_895_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0(lean_object* v_00_u03b2_896_, lean_object* v_m_897_, lean_object* v_a_898_){
_start:
{
uint8_t v___x_899_; 
v___x_899_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0___redArg(v_m_897_, v_a_898_);
return v___x_899_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0___boxed(lean_object* v_00_u03b2_900_, lean_object* v_m_901_, lean_object* v_a_902_){
_start:
{
uint8_t v_res_903_; lean_object* v_r_904_; 
v_res_903_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0(v_00_u03b2_900_, v_m_901_, v_a_902_);
lean_dec(v_a_902_);
lean_dec_ref(v_m_901_);
v_r_904_ = lean_box(v_res_903_);
return v_r_904_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1(lean_object* v_00_u03b2_905_, lean_object* v_m_906_, lean_object* v_a_907_, lean_object* v_b_908_){
_start:
{
lean_object* v___x_909_; 
v___x_909_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1___redArg(v_m_906_, v_a_907_, v_b_908_);
return v___x_909_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0(lean_object* v_00_u03b2_910_, lean_object* v_a_911_, lean_object* v_x_912_){
_start:
{
uint8_t v___x_913_; 
v___x_913_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg(v_a_911_, v_x_912_);
return v___x_913_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___boxed(lean_object* v_00_u03b2_914_, lean_object* v_a_915_, lean_object* v_x_916_){
_start:
{
uint8_t v_res_917_; lean_object* v_r_918_; 
v_res_917_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0(v_00_u03b2_914_, v_a_915_, v_x_916_);
lean_dec(v_x_916_);
lean_dec(v_a_915_);
v_r_918_ = lean_box(v_res_917_);
return v_r_918_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2(lean_object* v_00_u03b2_919_, lean_object* v_data_920_){
_start:
{
lean_object* v___x_921_; 
v___x_921_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2___redArg(v_data_920_);
return v___x_921_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_922_, lean_object* v_i_923_, lean_object* v_source_924_, lean_object* v_target_925_){
_start:
{
lean_object* v___x_926_; 
v___x_926_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3___redArg(v_i_923_, v_source_924_, v_target_925_);
return v___x_926_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3_spec__5(lean_object* v_00_u03b2_927_, lean_object* v_x_928_, lean_object* v_x_929_){
_start:
{
lean_object* v___x_930_; 
v___x_930_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3_spec__5___redArg(v_x_928_, v_x_929_);
return v___x_930_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___redArg(lean_object* v_a_931_, lean_object* v_x_932_){
_start:
{
if (lean_obj_tag(v_x_932_) == 0)
{
lean_object* v___x_933_; 
v___x_933_ = lean_box(0);
return v___x_933_;
}
else
{
lean_object* v_key_934_; lean_object* v_value_935_; lean_object* v_tail_936_; uint8_t v___x_937_; 
v_key_934_ = lean_ctor_get(v_x_932_, 0);
v_value_935_ = lean_ctor_get(v_x_932_, 1);
v_tail_936_ = lean_ctor_get(v_x_932_, 2);
v___x_937_ = lean_name_eq(v_key_934_, v_a_931_);
if (v___x_937_ == 0)
{
v_x_932_ = v_tail_936_;
goto _start;
}
else
{
lean_object* v___x_939_; 
lean_inc(v_value_935_);
v___x_939_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_939_, 0, v_value_935_);
return v___x_939_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___redArg___boxed(lean_object* v_a_940_, lean_object* v_x_941_){
_start:
{
lean_object* v_res_942_; 
v_res_942_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___redArg(v_a_940_, v_x_941_);
lean_dec(v_x_941_);
lean_dec(v_a_940_);
return v_res_942_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg(lean_object* v_m_943_, lean_object* v_a_944_){
_start:
{
lean_object* v_buckets_945_; lean_object* v___x_946_; uint64_t v___y_948_; 
v_buckets_945_ = lean_ctor_get(v_m_943_, 1);
v___x_946_ = lean_array_get_size(v_buckets_945_);
if (lean_obj_tag(v_a_944_) == 0)
{
uint64_t v___x_962_; 
v___x_962_ = 1723ULL;
v___y_948_ = v___x_962_;
goto v___jp_947_;
}
else
{
uint64_t v_hash_963_; 
v_hash_963_ = lean_ctor_get_uint64(v_a_944_, sizeof(void*)*2);
v___y_948_ = v_hash_963_;
goto v___jp_947_;
}
v___jp_947_:
{
uint64_t v___x_949_; uint64_t v___x_950_; uint64_t v_fold_951_; uint64_t v___x_952_; uint64_t v___x_953_; uint64_t v___x_954_; size_t v___x_955_; size_t v___x_956_; size_t v___x_957_; size_t v___x_958_; size_t v___x_959_; lean_object* v___x_960_; lean_object* v___x_961_; 
v___x_949_ = 32ULL;
v___x_950_ = lean_uint64_shift_right(v___y_948_, v___x_949_);
v_fold_951_ = lean_uint64_xor(v___y_948_, v___x_950_);
v___x_952_ = 16ULL;
v___x_953_ = lean_uint64_shift_right(v_fold_951_, v___x_952_);
v___x_954_ = lean_uint64_xor(v_fold_951_, v___x_953_);
v___x_955_ = lean_uint64_to_usize(v___x_954_);
v___x_956_ = lean_usize_of_nat(v___x_946_);
v___x_957_ = ((size_t)1ULL);
v___x_958_ = lean_usize_sub(v___x_956_, v___x_957_);
v___x_959_ = lean_usize_land(v___x_955_, v___x_958_);
v___x_960_ = lean_array_uget_borrowed(v_buckets_945_, v___x_959_);
v___x_961_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___redArg(v_a_944_, v___x_960_);
return v___x_961_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg___boxed(lean_object* v_m_964_, lean_object* v_a_965_){
_start:
{
lean_object* v_res_966_; 
v_res_966_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg(v_m_964_, v_a_965_);
lean_dec(v_a_965_);
lean_dec_ref(v_m_964_);
return v_res_966_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3___redArg(lean_object* v_hi_967_, lean_object* v_pivot_968_, lean_object* v_as_969_, lean_object* v_i_970_, lean_object* v_k_971_){
_start:
{
uint64_t v___y_973_; uint64_t v___y_974_; uint64_t v___y_985_; lean_object* v___y_986_; uint64_t v___y_990_; lean_object* v___y_993_; uint8_t v___x_996_; 
v___x_996_ = lean_nat_dec_lt(v_k_971_, v_hi_967_);
if (v___x_996_ == 0)
{
lean_object* v___x_997_; lean_object* v___x_998_; 
lean_dec(v_k_971_);
v___x_997_ = lean_array_fswap(v_as_969_, v_i_970_, v_hi_967_);
v___x_998_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_998_, 0, v_i_970_);
lean_ctor_set(v___x_998_, 1, v___x_997_);
return v___x_998_;
}
else
{
lean_object* v___x_999_; lean_object* v_key_1000_; 
v___x_999_ = lean_array_fget_borrowed(v_as_969_, v_k_971_);
v_key_1000_ = lean_ctor_get(v___x_999_, 0);
lean_inc(v_key_1000_);
v___y_993_ = v_key_1000_;
goto v___jp_992_;
}
v___jp_972_:
{
uint8_t v___x_975_; 
v___x_975_ = lean_uint64_dec_lt(v___y_973_, v___y_974_);
if (v___x_975_ == 0)
{
lean_object* v___x_976_; lean_object* v___x_977_; 
v___x_976_ = lean_unsigned_to_nat(1u);
v___x_977_ = lean_nat_add(v_k_971_, v___x_976_);
lean_dec(v_k_971_);
v_k_971_ = v___x_977_;
goto _start;
}
else
{
lean_object* v___x_979_; lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___x_982_; 
v___x_979_ = lean_array_fswap(v_as_969_, v_i_970_, v_k_971_);
v___x_980_ = lean_unsigned_to_nat(1u);
v___x_981_ = lean_nat_add(v_i_970_, v___x_980_);
lean_dec(v_i_970_);
v___x_982_ = lean_nat_add(v_k_971_, v___x_980_);
lean_dec(v_k_971_);
v_as_969_ = v___x_979_;
v_i_970_ = v___x_981_;
v_k_971_ = v___x_982_;
goto _start;
}
}
v___jp_984_:
{
if (lean_obj_tag(v___y_986_) == 0)
{
uint64_t v___x_987_; 
v___x_987_ = 1723ULL;
v___y_973_ = v___y_985_;
v___y_974_ = v___x_987_;
goto v___jp_972_;
}
else
{
uint64_t v_hash_988_; 
v_hash_988_ = lean_ctor_get_uint64(v___y_986_, sizeof(void*)*2);
v___y_973_ = v___y_985_;
v___y_974_ = v_hash_988_;
goto v___jp_972_;
}
}
v___jp_989_:
{
lean_object* v_key_991_; 
v_key_991_ = lean_ctor_get(v_pivot_968_, 0);
v___y_985_ = v___y_990_;
v___y_986_ = v_key_991_;
goto v___jp_984_;
}
v___jp_992_:
{
if (lean_obj_tag(v___y_993_) == 0)
{
uint64_t v___x_994_; 
v___x_994_ = 1723ULL;
v___y_990_ = v___x_994_;
goto v___jp_989_;
}
else
{
uint64_t v_hash_995_; 
v_hash_995_ = lean_ctor_get_uint64(v___y_993_, sizeof(void*)*2);
lean_dec(v___y_993_);
v___y_990_ = v_hash_995_;
goto v___jp_989_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3___redArg___boxed(lean_object* v_hi_1001_, lean_object* v_pivot_1002_, lean_object* v_as_1003_, lean_object* v_i_1004_, lean_object* v_k_1005_){
_start:
{
lean_object* v_res_1006_; 
v_res_1006_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3___redArg(v_hi_1001_, v_pivot_1002_, v_as_1003_, v_i_1004_, v_k_1005_);
lean_dec_ref(v_pivot_1002_);
lean_dec(v_hi_1001_);
return v_res_1006_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg___lam__0(lean_object* v_c_u2081_1007_, lean_object* v_c_u2082_1008_){
_start:
{
uint64_t v___y_1010_; lean_object* v___y_1011_; uint64_t v___y_1017_; lean_object* v___y_1020_; lean_object* v_key_1023_; 
v_key_1023_ = lean_ctor_get(v_c_u2081_1007_, 0);
v___y_1020_ = v_key_1023_;
goto v___jp_1019_;
v___jp_1009_:
{
if (lean_obj_tag(v___y_1011_) == 0)
{
uint64_t v___x_1012_; uint8_t v___x_1013_; 
v___x_1012_ = 1723ULL;
v___x_1013_ = lean_uint64_dec_lt(v___y_1010_, v___x_1012_);
return v___x_1013_;
}
else
{
uint64_t v_hash_1014_; uint8_t v___x_1015_; 
v_hash_1014_ = lean_ctor_get_uint64(v___y_1011_, sizeof(void*)*2);
v___x_1015_ = lean_uint64_dec_lt(v___y_1010_, v_hash_1014_);
return v___x_1015_;
}
}
v___jp_1016_:
{
lean_object* v_key_1018_; 
v_key_1018_ = lean_ctor_get(v_c_u2082_1008_, 0);
v___y_1010_ = v___y_1017_;
v___y_1011_ = v_key_1018_;
goto v___jp_1009_;
}
v___jp_1019_:
{
if (lean_obj_tag(v___y_1020_) == 0)
{
uint64_t v___x_1021_; 
v___x_1021_ = 1723ULL;
v___y_1017_ = v___x_1021_;
goto v___jp_1016_;
}
else
{
uint64_t v_hash_1022_; 
v_hash_1022_ = lean_ctor_get_uint64(v___y_1020_, sizeof(void*)*2);
v___y_1017_ = v_hash_1022_;
goto v___jp_1016_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg___lam__0___boxed(lean_object* v_c_u2081_1024_, lean_object* v_c_u2082_1025_){
_start:
{
uint8_t v_res_1026_; lean_object* v_r_1027_; 
v_res_1026_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg___lam__0(v_c_u2081_1024_, v_c_u2082_1025_);
lean_dec_ref(v_c_u2082_1025_);
lean_dec_ref(v_c_u2081_1024_);
v_r_1027_ = lean_box(v_res_1026_);
return v_r_1027_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg(lean_object* v_n_1028_, lean_object* v_as_1029_, lean_object* v_lo_1030_, lean_object* v_hi_1031_){
_start:
{
lean_object* v___y_1033_; uint8_t v___x_1043_; 
v___x_1043_ = lean_nat_dec_lt(v_lo_1030_, v_hi_1031_);
if (v___x_1043_ == 0)
{
lean_dec(v_lo_1030_);
return v_as_1029_;
}
else
{
lean_object* v___x_1044_; lean_object* v___x_1045_; lean_object* v_mid_1046_; lean_object* v___y_1048_; lean_object* v___y_1054_; lean_object* v___x_1059_; lean_object* v___x_1060_; uint8_t v___x_1061_; 
v___x_1044_ = lean_nat_add(v_lo_1030_, v_hi_1031_);
v___x_1045_ = lean_unsigned_to_nat(1u);
v_mid_1046_ = lean_nat_shiftr(v___x_1044_, v___x_1045_);
lean_dec(v___x_1044_);
v___x_1059_ = lean_array_fget_borrowed(v_as_1029_, v_mid_1046_);
v___x_1060_ = lean_array_fget_borrowed(v_as_1029_, v_lo_1030_);
v___x_1061_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg___lam__0(v___x_1059_, v___x_1060_);
if (v___x_1061_ == 0)
{
v___y_1054_ = v_as_1029_;
goto v___jp_1053_;
}
else
{
lean_object* v___x_1062_; 
v___x_1062_ = lean_array_fswap(v_as_1029_, v_lo_1030_, v_mid_1046_);
v___y_1054_ = v___x_1062_;
goto v___jp_1053_;
}
v___jp_1047_:
{
lean_object* v___x_1049_; lean_object* v___x_1050_; uint8_t v___x_1051_; 
v___x_1049_ = lean_array_fget_borrowed(v___y_1048_, v_mid_1046_);
v___x_1050_ = lean_array_fget_borrowed(v___y_1048_, v_hi_1031_);
v___x_1051_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg___lam__0(v___x_1049_, v___x_1050_);
if (v___x_1051_ == 0)
{
lean_dec(v_mid_1046_);
v___y_1033_ = v___y_1048_;
goto v___jp_1032_;
}
else
{
lean_object* v___x_1052_; 
v___x_1052_ = lean_array_fswap(v___y_1048_, v_mid_1046_, v_hi_1031_);
lean_dec(v_mid_1046_);
v___y_1033_ = v___x_1052_;
goto v___jp_1032_;
}
}
v___jp_1053_:
{
lean_object* v___x_1055_; lean_object* v___x_1056_; uint8_t v___x_1057_; 
v___x_1055_ = lean_array_fget_borrowed(v___y_1054_, v_hi_1031_);
v___x_1056_ = lean_array_fget_borrowed(v___y_1054_, v_lo_1030_);
v___x_1057_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg___lam__0(v___x_1055_, v___x_1056_);
if (v___x_1057_ == 0)
{
v___y_1048_ = v___y_1054_;
goto v___jp_1047_;
}
else
{
lean_object* v___x_1058_; 
v___x_1058_ = lean_array_fswap(v___y_1054_, v_lo_1030_, v_hi_1031_);
v___y_1048_ = v___x_1058_;
goto v___jp_1047_;
}
}
}
v___jp_1032_:
{
lean_object* v_pivot_1034_; lean_object* v___x_1035_; lean_object* v_fst_1036_; lean_object* v_snd_1037_; uint8_t v___x_1038_; 
v_pivot_1034_ = lean_array_fget(v___y_1033_, v_hi_1031_);
lean_inc_n(v_lo_1030_, 2);
v___x_1035_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3___redArg(v_hi_1031_, v_pivot_1034_, v___y_1033_, v_lo_1030_, v_lo_1030_);
lean_dec(v_pivot_1034_);
v_fst_1036_ = lean_ctor_get(v___x_1035_, 0);
lean_inc(v_fst_1036_);
v_snd_1037_ = lean_ctor_get(v___x_1035_, 1);
lean_inc(v_snd_1037_);
lean_dec_ref(v___x_1035_);
v___x_1038_ = lean_nat_dec_le(v_hi_1031_, v_fst_1036_);
if (v___x_1038_ == 0)
{
lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1041_; 
v___x_1039_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg(v_n_1028_, v_snd_1037_, v_lo_1030_, v_fst_1036_);
v___x_1040_ = lean_unsigned_to_nat(1u);
v___x_1041_ = lean_nat_add(v_fst_1036_, v___x_1040_);
lean_dec(v_fst_1036_);
v_as_1029_ = v___x_1039_;
v_lo_1030_ = v___x_1041_;
goto _start;
}
else
{
lean_dec(v_fst_1036_);
lean_dec(v_lo_1030_);
return v_snd_1037_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg___boxed(lean_object* v_n_1063_, lean_object* v_as_1064_, lean_object* v_lo_1065_, lean_object* v_hi_1066_){
_start:
{
lean_object* v_res_1067_; 
v_res_1067_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg(v_n_1063_, v_as_1064_, v_lo_1065_, v_hi_1066_);
lean_dec(v_hi_1066_);
lean_dec(v_n_1063_);
return v_res_1067_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg(lean_object* v_b_1068_, lean_object* v_key_1069_, lean_object* v_x_1070_){
_start:
{
lean_object* v_zero_1071_; uint8_t v_isZero_1072_; 
v_zero_1071_ = lean_unsigned_to_nat(0u);
v_isZero_1072_ = lean_nat_dec_eq(v_x_1070_, v_zero_1071_);
if (v_isZero_1072_ == 1)
{
lean_object* v_values_1073_; lean_object* v___x_1074_; lean_object* v___x_1075_; lean_object* v___x_1076_; 
v_values_1073_ = lean_ctor_get(v_b_1068_, 0);
v___x_1074_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg(v_values_1073_, v_key_1069_);
v___x_1075_ = ((lean_object*)(l_Lean_instInhabitedConstTrie___redArg___closed__0));
v___x_1076_ = l_Lean_ConstTrie_mk___redArg(v_key_1069_, v___x_1074_, v___x_1075_);
lean_dec(v___x_1074_);
return v___x_1076_;
}
else
{
lean_object* v_values_1077_; lean_object* v_children_1078_; lean_object* v___y_1080_; lean_object* v___y_1084_; lean_object* v___y_1085_; lean_object* v___y_1086_; lean_object* v___y_1087_; lean_object* v___y_1090_; lean_object* v___y_1091_; lean_object* v___y_1092_; lean_object* v___y_1093_; lean_object* v_one_1095_; lean_object* v_n_1096_; lean_object* v___y_1098_; lean_object* v___x_1106_; 
v_values_1077_ = lean_ctor_get(v_b_1068_, 0);
v_children_1078_ = lean_ctor_get(v_b_1068_, 2);
v_one_1095_ = lean_unsigned_to_nat(1u);
v_n_1096_ = lean_nat_sub(v_x_1070_, v_one_1095_);
v___x_1106_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg(v_children_1078_, v_key_1069_);
if (lean_obj_tag(v___x_1106_) == 0)
{
lean_object* v___x_1107_; 
v___x_1107_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4___lam__0___closed__0));
v___y_1098_ = v___x_1107_;
goto v___jp_1097_;
}
else
{
lean_object* v_val_1108_; 
v_val_1108_ = lean_ctor_get(v___x_1106_, 0);
lean_inc(v_val_1108_);
lean_dec_ref_known(v___x_1106_, 1);
v___y_1098_ = v_val_1108_;
goto v___jp_1097_;
}
v___jp_1079_:
{
lean_object* v___x_1081_; lean_object* v___x_1082_; 
v___x_1081_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg(v_values_1077_, v_key_1069_);
v___x_1082_ = l_Lean_ConstTrie_mk___redArg(v_key_1069_, v___x_1081_, v___y_1080_);
lean_dec(v___x_1081_);
return v___x_1082_;
}
v___jp_1083_:
{
lean_object* v___x_1088_; 
v___x_1088_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg(v___y_1085_, v___y_1086_, v___y_1084_, v___y_1087_);
lean_dec(v___y_1087_);
lean_dec(v___y_1085_);
v___y_1080_ = v___x_1088_;
goto v___jp_1079_;
}
v___jp_1089_:
{
uint8_t v___x_1094_; 
v___x_1094_ = lean_nat_dec_le(v___y_1093_, v___y_1090_);
if (v___x_1094_ == 0)
{
lean_dec(v___y_1090_);
lean_inc(v___y_1093_);
v___y_1084_ = v___y_1093_;
v___y_1085_ = v___y_1091_;
v___y_1086_ = v___y_1092_;
v___y_1087_ = v___y_1093_;
goto v___jp_1083_;
}
else
{
v___y_1084_ = v___y_1093_;
v___y_1085_ = v___y_1091_;
v___y_1086_ = v___y_1092_;
v___y_1087_ = v___y_1090_;
goto v___jp_1083_;
}
}
v___jp_1097_:
{
size_t v_sz_1099_; size_t v___x_1100_; lean_object* v_children_1101_; lean_object* v___x_1102_; uint8_t v___x_1103_; 
v_sz_1099_ = lean_array_size(v___y_1098_);
v___x_1100_ = ((size_t)0ULL);
v_children_1101_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1___redArg(v_b_1068_, v_n_1096_, v_sz_1099_, v___x_1100_, v___y_1098_);
lean_dec(v_n_1096_);
v___x_1102_ = lean_array_get_size(v_children_1101_);
v___x_1103_ = lean_nat_dec_eq(v___x_1102_, v_zero_1071_);
if (v___x_1103_ == 0)
{
lean_object* v___x_1104_; uint8_t v___x_1105_; 
v___x_1104_ = lean_nat_sub(v___x_1102_, v_one_1095_);
v___x_1105_ = lean_nat_dec_le(v_zero_1071_, v___x_1104_);
if (v___x_1105_ == 0)
{
lean_inc(v___x_1104_);
v___y_1090_ = v___x_1104_;
v___y_1091_ = v___x_1102_;
v___y_1092_ = v_children_1101_;
v___y_1093_ = v___x_1104_;
goto v___jp_1089_;
}
else
{
v___y_1090_ = v___x_1104_;
v___y_1091_ = v___x_1102_;
v___y_1092_ = v_children_1101_;
v___y_1093_ = v_zero_1071_;
goto v___jp_1089_;
}
}
else
{
v___y_1080_ = v_children_1101_;
goto v___jp_1079_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1___redArg(lean_object* v_b_1109_, lean_object* v_n_1110_, size_t v_sz_1111_, size_t v_i_1112_, lean_object* v_bs_1113_){
_start:
{
uint8_t v___x_1114_; 
v___x_1114_ = lean_usize_dec_lt(v_i_1112_, v_sz_1111_);
if (v___x_1114_ == 0)
{
return v_bs_1113_;
}
else
{
lean_object* v_v_1115_; lean_object* v___x_1116_; lean_object* v_bs_x27_1117_; lean_object* v___x_1118_; size_t v___x_1119_; size_t v___x_1120_; lean_object* v___x_1121_; 
v_v_1115_ = lean_array_uget(v_bs_1113_, v_i_1112_);
v___x_1116_ = lean_unsigned_to_nat(0u);
v_bs_x27_1117_ = lean_array_uset(v_bs_1113_, v_i_1112_, v___x_1116_);
v___x_1118_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg(v_b_1109_, v_v_1115_, v_n_1110_);
v___x_1119_ = ((size_t)1ULL);
v___x_1120_ = lean_usize_add(v_i_1112_, v___x_1119_);
v___x_1121_ = lean_array_uset(v_bs_x27_1117_, v_i_1112_, v___x_1118_);
v_i_1112_ = v___x_1120_;
v_bs_1113_ = v___x_1121_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1___redArg___boxed(lean_object* v_b_1123_, lean_object* v_n_1124_, lean_object* v_sz_1125_, lean_object* v_i_1126_, lean_object* v_bs_1127_){
_start:
{
size_t v_sz_boxed_1128_; size_t v_i_boxed_1129_; lean_object* v_res_1130_; 
v_sz_boxed_1128_ = lean_unbox_usize(v_sz_1125_);
lean_dec(v_sz_1125_);
v_i_boxed_1129_ = lean_unbox_usize(v_i_1126_);
lean_dec(v_i_1126_);
v_res_1130_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1___redArg(v_b_1123_, v_n_1124_, v_sz_boxed_1128_, v_i_boxed_1129_, v_bs_1127_);
lean_dec(v_n_1124_);
lean_dec_ref(v_b_1123_);
return v_res_1130_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg___boxed(lean_object* v_b_1131_, lean_object* v_key_1132_, lean_object* v_x_1133_){
_start:
{
lean_object* v_res_1134_; 
v_res_1134_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg(v_b_1131_, v_key_1132_, v_x_1133_);
lean_dec(v_x_1133_);
lean_dec_ref(v_b_1131_);
return v_res_1134_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie(lean_object* v_00_u03b1_1135_, lean_object* v_b_1136_, lean_object* v_key_1137_, lean_object* v_x_1138_){
_start:
{
lean_object* v___x_1139_; 
v___x_1139_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg(v_b_1136_, v_key_1137_, v_x_1138_);
return v___x_1139_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___boxed(lean_object* v_00_u03b1_1140_, lean_object* v_b_1141_, lean_object* v_key_1142_, lean_object* v_x_1143_){
_start:
{
lean_object* v_res_1144_; 
v_res_1144_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie(v_00_u03b1_1140_, v_b_1141_, v_key_1142_, v_x_1143_);
lean_dec(v_x_1143_);
lean_dec_ref(v_b_1141_);
return v_res_1144_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0(lean_object* v_00_u03b2_1145_, lean_object* v_m_1146_, lean_object* v_a_1147_){
_start:
{
lean_object* v___x_1148_; 
v___x_1148_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg(v_m_1146_, v_a_1147_);
return v___x_1148_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___boxed(lean_object* v_00_u03b2_1149_, lean_object* v_m_1150_, lean_object* v_a_1151_){
_start:
{
lean_object* v_res_1152_; 
v_res_1152_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0(v_00_u03b2_1149_, v_m_1150_, v_a_1151_);
lean_dec(v_a_1151_);
lean_dec_ref(v_m_1150_);
return v_res_1152_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1(lean_object* v_00_u03b1_1153_, lean_object* v_b_1154_, lean_object* v_n_1155_, size_t v_sz_1156_, size_t v_i_1157_, lean_object* v_bs_1158_){
_start:
{
lean_object* v___x_1159_; 
v___x_1159_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1___redArg(v_b_1154_, v_n_1155_, v_sz_1156_, v_i_1157_, v_bs_1158_);
return v___x_1159_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1___boxed(lean_object* v_00_u03b1_1160_, lean_object* v_b_1161_, lean_object* v_n_1162_, lean_object* v_sz_1163_, lean_object* v_i_1164_, lean_object* v_bs_1165_){
_start:
{
size_t v_sz_boxed_1166_; size_t v_i_boxed_1167_; lean_object* v_res_1168_; 
v_sz_boxed_1166_ = lean_unbox_usize(v_sz_1163_);
lean_dec(v_sz_1163_);
v_i_boxed_1167_ = lean_unbox_usize(v_i_1164_);
lean_dec(v_i_1164_);
v_res_1168_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1(v_00_u03b1_1160_, v_b_1161_, v_n_1162_, v_sz_boxed_1166_, v_i_boxed_1167_, v_bs_1165_);
lean_dec(v_n_1162_);
lean_dec_ref(v_b_1161_);
return v_res_1168_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2(lean_object* v_00_u03b1_1169_, lean_object* v_n_1170_, lean_object* v_as_1171_, lean_object* v_lo_1172_, lean_object* v_hi_1173_, lean_object* v_w_1174_, lean_object* v_hlo_1175_, lean_object* v_hhi_1176_){
_start:
{
lean_object* v___x_1177_; 
v___x_1177_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg(v_n_1170_, v_as_1171_, v_lo_1172_, v_hi_1173_);
return v___x_1177_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___boxed(lean_object* v_00_u03b1_1178_, lean_object* v_n_1179_, lean_object* v_as_1180_, lean_object* v_lo_1181_, lean_object* v_hi_1182_, lean_object* v_w_1183_, lean_object* v_hlo_1184_, lean_object* v_hhi_1185_){
_start:
{
lean_object* v_res_1186_; 
v_res_1186_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2(v_00_u03b1_1178_, v_n_1179_, v_as_1180_, v_lo_1181_, v_hi_1182_, v_w_1183_, v_hlo_1184_, v_hhi_1185_);
lean_dec(v_hi_1182_);
lean_dec(v_n_1179_);
return v_res_1186_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0(lean_object* v_00_u03b2_1187_, lean_object* v_a_1188_, lean_object* v_x_1189_){
_start:
{
lean_object* v___x_1190_; 
v___x_1190_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___redArg(v_a_1188_, v_x_1189_);
return v___x_1190_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1191_, lean_object* v_a_1192_, lean_object* v_x_1193_){
_start:
{
lean_object* v_res_1194_; 
v_res_1194_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0(v_00_u03b2_1191_, v_a_1192_, v_x_1193_);
lean_dec(v_x_1193_);
lean_dec(v_a_1192_);
return v_res_1194_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3(lean_object* v_00_u03b1_1195_, lean_object* v_n_1196_, lean_object* v_lo_1197_, lean_object* v_hi_1198_, lean_object* v_hhi_1199_, lean_object* v_pivot_1200_, lean_object* v_as_1201_, lean_object* v_i_1202_, lean_object* v_k_1203_, lean_object* v_ilo_1204_, lean_object* v_ik_1205_, lean_object* v_w_1206_){
_start:
{
lean_object* v___x_1207_; 
v___x_1207_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3___redArg(v_hi_1198_, v_pivot_1200_, v_as_1201_, v_i_1202_, v_k_1203_);
return v___x_1207_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3___boxed(lean_object* v_00_u03b1_1208_, lean_object* v_n_1209_, lean_object* v_lo_1210_, lean_object* v_hi_1211_, lean_object* v_hhi_1212_, lean_object* v_pivot_1213_, lean_object* v_as_1214_, lean_object* v_i_1215_, lean_object* v_k_1216_, lean_object* v_ilo_1217_, lean_object* v_ik_1218_, lean_object* v_w_1219_){
_start:
{
lean_object* v_res_1220_; 
v_res_1220_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3(v_00_u03b1_1208_, v_n_1209_, v_lo_1210_, v_hi_1211_, v_hhi_1212_, v_pivot_1213_, v_as_1214_, v_i_1215_, v_k_1216_, v_ilo_1217_, v_ik_1218_, v_w_1219_);
lean_dec_ref(v_pivot_1213_);
lean_dec(v_hi_1211_);
lean_dec(v_lo_1210_);
lean_dec(v_n_1209_);
return v_res_1220_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound_spec__0(lean_object* v_as_1221_, size_t v_i_1222_, size_t v_stop_1223_, lean_object* v_b_1224_){
_start:
{
lean_object* v___y_1226_; uint8_t v___x_1230_; 
v___x_1230_ = lean_usize_dec_eq(v_i_1222_, v_stop_1223_);
if (v___x_1230_ == 0)
{
lean_object* v___x_1231_; lean_object* v___x_1232_; uint8_t v___x_1233_; 
v___x_1231_ = lean_array_uget_borrowed(v_as_1221_, v_i_1222_);
v___x_1232_ = l_Lean_Name_getNumParts(v___x_1231_);
v___x_1233_ = lean_nat_dec_le(v_b_1224_, v___x_1232_);
if (v___x_1233_ == 0)
{
lean_dec(v___x_1232_);
v___y_1226_ = v_b_1224_;
goto v___jp_1225_;
}
else
{
lean_dec(v_b_1224_);
v___y_1226_ = v___x_1232_;
goto v___jp_1225_;
}
}
else
{
return v_b_1224_;
}
v___jp_1225_:
{
size_t v___x_1227_; size_t v___x_1228_; 
v___x_1227_ = ((size_t)1ULL);
v___x_1228_ = lean_usize_add(v_i_1222_, v___x_1227_);
v_i_1222_ = v___x_1228_;
v_b_1224_ = v___y_1226_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound_spec__0___boxed(lean_object* v_as_1234_, lean_object* v_i_1235_, lean_object* v_stop_1236_, lean_object* v_b_1237_){
_start:
{
size_t v_i_boxed_1238_; size_t v_stop_boxed_1239_; lean_object* v_res_1240_; 
v_i_boxed_1238_ = lean_unbox_usize(v_i_1235_);
lean_dec(v_i_1235_);
v_stop_boxed_1239_ = lean_unbox_usize(v_stop_1236_);
lean_dec(v_stop_1236_);
v_res_1240_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound_spec__0(v_as_1234_, v_i_boxed_1238_, v_stop_boxed_1239_, v_b_1237_);
lean_dec_ref(v_as_1234_);
return v_res_1240_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound(lean_object* v_names_1241_){
_start:
{
lean_object* v___x_1242_; lean_object* v___x_1243_; uint8_t v___x_1244_; 
v___x_1242_ = lean_unsigned_to_nat(0u);
v___x_1243_ = lean_array_get_size(v_names_1241_);
v___x_1244_ = lean_nat_dec_lt(v___x_1242_, v___x_1243_);
if (v___x_1244_ == 0)
{
return v___x_1242_;
}
else
{
size_t v___x_1245_; size_t v___x_1246_; lean_object* v___x_1247_; 
v___x_1245_ = ((size_t)0ULL);
v___x_1246_ = lean_usize_of_nat(v___x_1243_);
v___x_1247_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound_spec__0(v_names_1241_, v___x_1245_, v___x_1246_, v___x_1242_);
return v___x_1247_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound___boxed(lean_object* v_names_1248_){
_start:
{
lean_object* v_res_1249_; 
v_res_1249_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound(v_names_1248_);
lean_dec_ref(v_names_1248_);
return v_res_1249_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0_spec__0___redArg(lean_object* v_a_1250_, lean_object* v_b_1251_, lean_object* v_x_1252_){
_start:
{
if (lean_obj_tag(v_x_1252_) == 0)
{
lean_dec(v_b_1251_);
lean_dec(v_a_1250_);
return v_x_1252_;
}
else
{
lean_object* v_key_1253_; lean_object* v_value_1254_; lean_object* v_tail_1255_; lean_object* v___x_1257_; uint8_t v_isShared_1258_; uint8_t v_isSharedCheck_1267_; 
v_key_1253_ = lean_ctor_get(v_x_1252_, 0);
v_value_1254_ = lean_ctor_get(v_x_1252_, 1);
v_tail_1255_ = lean_ctor_get(v_x_1252_, 2);
v_isSharedCheck_1267_ = !lean_is_exclusive(v_x_1252_);
if (v_isSharedCheck_1267_ == 0)
{
v___x_1257_ = v_x_1252_;
v_isShared_1258_ = v_isSharedCheck_1267_;
goto v_resetjp_1256_;
}
else
{
lean_inc(v_tail_1255_);
lean_inc(v_value_1254_);
lean_inc(v_key_1253_);
lean_dec(v_x_1252_);
v___x_1257_ = lean_box(0);
v_isShared_1258_ = v_isSharedCheck_1267_;
goto v_resetjp_1256_;
}
v_resetjp_1256_:
{
uint8_t v___x_1259_; 
v___x_1259_ = lean_name_eq(v_key_1253_, v_a_1250_);
if (v___x_1259_ == 0)
{
lean_object* v___x_1260_; lean_object* v___x_1262_; 
v___x_1260_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0_spec__0___redArg(v_a_1250_, v_b_1251_, v_tail_1255_);
if (v_isShared_1258_ == 0)
{
lean_ctor_set(v___x_1257_, 2, v___x_1260_);
v___x_1262_ = v___x_1257_;
goto v_reusejp_1261_;
}
else
{
lean_object* v_reuseFailAlloc_1263_; 
v_reuseFailAlloc_1263_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1263_, 0, v_key_1253_);
lean_ctor_set(v_reuseFailAlloc_1263_, 1, v_value_1254_);
lean_ctor_set(v_reuseFailAlloc_1263_, 2, v___x_1260_);
v___x_1262_ = v_reuseFailAlloc_1263_;
goto v_reusejp_1261_;
}
v_reusejp_1261_:
{
return v___x_1262_;
}
}
else
{
lean_object* v___x_1265_; 
lean_dec(v_value_1254_);
lean_dec(v_key_1253_);
if (v_isShared_1258_ == 0)
{
lean_ctor_set(v___x_1257_, 1, v_b_1251_);
lean_ctor_set(v___x_1257_, 0, v_a_1250_);
v___x_1265_ = v___x_1257_;
goto v_reusejp_1264_;
}
else
{
lean_object* v_reuseFailAlloc_1266_; 
v_reuseFailAlloc_1266_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1266_, 0, v_a_1250_);
lean_ctor_set(v_reuseFailAlloc_1266_, 1, v_b_1251_);
lean_ctor_set(v_reuseFailAlloc_1266_, 2, v_tail_1255_);
v___x_1265_ = v_reuseFailAlloc_1266_;
goto v_reusejp_1264_;
}
v_reusejp_1264_:
{
return v___x_1265_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0___redArg(lean_object* v_m_1268_, lean_object* v_a_1269_, lean_object* v_b_1270_){
_start:
{
lean_object* v_size_1271_; lean_object* v_buckets_1272_; lean_object* v___x_1274_; uint8_t v_isShared_1275_; uint8_t v_isSharedCheck_1318_; 
v_size_1271_ = lean_ctor_get(v_m_1268_, 0);
v_buckets_1272_ = lean_ctor_get(v_m_1268_, 1);
v_isSharedCheck_1318_ = !lean_is_exclusive(v_m_1268_);
if (v_isSharedCheck_1318_ == 0)
{
v___x_1274_ = v_m_1268_;
v_isShared_1275_ = v_isSharedCheck_1318_;
goto v_resetjp_1273_;
}
else
{
lean_inc(v_buckets_1272_);
lean_inc(v_size_1271_);
lean_dec(v_m_1268_);
v___x_1274_ = lean_box(0);
v_isShared_1275_ = v_isSharedCheck_1318_;
goto v_resetjp_1273_;
}
v_resetjp_1273_:
{
lean_object* v___x_1276_; uint64_t v___y_1278_; 
v___x_1276_ = lean_array_get_size(v_buckets_1272_);
if (lean_obj_tag(v_a_1269_) == 0)
{
uint64_t v___x_1316_; 
v___x_1316_ = 1723ULL;
v___y_1278_ = v___x_1316_;
goto v___jp_1277_;
}
else
{
uint64_t v_hash_1317_; 
v_hash_1317_ = lean_ctor_get_uint64(v_a_1269_, sizeof(void*)*2);
v___y_1278_ = v_hash_1317_;
goto v___jp_1277_;
}
v___jp_1277_:
{
uint64_t v___x_1279_; uint64_t v___x_1280_; uint64_t v_fold_1281_; uint64_t v___x_1282_; uint64_t v___x_1283_; uint64_t v___x_1284_; size_t v___x_1285_; size_t v___x_1286_; size_t v___x_1287_; size_t v___x_1288_; size_t v___x_1289_; lean_object* v_bkt_1290_; uint8_t v___x_1291_; 
v___x_1279_ = 32ULL;
v___x_1280_ = lean_uint64_shift_right(v___y_1278_, v___x_1279_);
v_fold_1281_ = lean_uint64_xor(v___y_1278_, v___x_1280_);
v___x_1282_ = 16ULL;
v___x_1283_ = lean_uint64_shift_right(v_fold_1281_, v___x_1282_);
v___x_1284_ = lean_uint64_xor(v_fold_1281_, v___x_1283_);
v___x_1285_ = lean_uint64_to_usize(v___x_1284_);
v___x_1286_ = lean_usize_of_nat(v___x_1276_);
v___x_1287_ = ((size_t)1ULL);
v___x_1288_ = lean_usize_sub(v___x_1286_, v___x_1287_);
v___x_1289_ = lean_usize_land(v___x_1285_, v___x_1288_);
v_bkt_1290_ = lean_array_uget_borrowed(v_buckets_1272_, v___x_1289_);
v___x_1291_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg(v_a_1269_, v_bkt_1290_);
if (v___x_1291_ == 0)
{
lean_object* v___x_1292_; lean_object* v_size_x27_1293_; lean_object* v___x_1294_; lean_object* v_buckets_x27_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; uint8_t v___x_1301_; 
v___x_1292_ = lean_unsigned_to_nat(1u);
v_size_x27_1293_ = lean_nat_add(v_size_1271_, v___x_1292_);
lean_dec(v_size_1271_);
lean_inc(v_bkt_1290_);
v___x_1294_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1294_, 0, v_a_1269_);
lean_ctor_set(v___x_1294_, 1, v_b_1270_);
lean_ctor_set(v___x_1294_, 2, v_bkt_1290_);
v_buckets_x27_1295_ = lean_array_uset(v_buckets_1272_, v___x_1289_, v___x_1294_);
v___x_1296_ = lean_unsigned_to_nat(4u);
v___x_1297_ = lean_nat_mul(v_size_x27_1293_, v___x_1296_);
v___x_1298_ = lean_unsigned_to_nat(3u);
v___x_1299_ = lean_nat_div(v___x_1297_, v___x_1298_);
lean_dec(v___x_1297_);
v___x_1300_ = lean_array_get_size(v_buckets_x27_1295_);
v___x_1301_ = lean_nat_dec_le(v___x_1299_, v___x_1300_);
lean_dec(v___x_1299_);
if (v___x_1301_ == 0)
{
lean_object* v_val_1302_; lean_object* v___x_1304_; 
v_val_1302_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2___redArg(v_buckets_x27_1295_);
if (v_isShared_1275_ == 0)
{
lean_ctor_set(v___x_1274_, 1, v_val_1302_);
lean_ctor_set(v___x_1274_, 0, v_size_x27_1293_);
v___x_1304_ = v___x_1274_;
goto v_reusejp_1303_;
}
else
{
lean_object* v_reuseFailAlloc_1305_; 
v_reuseFailAlloc_1305_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1305_, 0, v_size_x27_1293_);
lean_ctor_set(v_reuseFailAlloc_1305_, 1, v_val_1302_);
v___x_1304_ = v_reuseFailAlloc_1305_;
goto v_reusejp_1303_;
}
v_reusejp_1303_:
{
return v___x_1304_;
}
}
else
{
lean_object* v___x_1307_; 
if (v_isShared_1275_ == 0)
{
lean_ctor_set(v___x_1274_, 1, v_buckets_x27_1295_);
lean_ctor_set(v___x_1274_, 0, v_size_x27_1293_);
v___x_1307_ = v___x_1274_;
goto v_reusejp_1306_;
}
else
{
lean_object* v_reuseFailAlloc_1308_; 
v_reuseFailAlloc_1308_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1308_, 0, v_size_x27_1293_);
lean_ctor_set(v_reuseFailAlloc_1308_, 1, v_buckets_x27_1295_);
v___x_1307_ = v_reuseFailAlloc_1308_;
goto v_reusejp_1306_;
}
v_reusejp_1306_:
{
return v___x_1307_;
}
}
}
else
{
lean_object* v___x_1309_; lean_object* v_buckets_x27_1310_; lean_object* v___x_1311_; lean_object* v___x_1312_; lean_object* v___x_1314_; 
lean_inc(v_bkt_1290_);
v___x_1309_ = lean_box(0);
v_buckets_x27_1310_ = lean_array_uset(v_buckets_1272_, v___x_1289_, v___x_1309_);
v___x_1311_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0_spec__0___redArg(v_a_1269_, v_b_1270_, v_bkt_1290_);
v___x_1312_ = lean_array_uset(v_buckets_x27_1310_, v___x_1289_, v___x_1311_);
if (v_isShared_1275_ == 0)
{
lean_ctor_set(v___x_1274_, 1, v___x_1312_);
v___x_1314_ = v___x_1274_;
goto v_reusejp_1313_;
}
else
{
lean_object* v_reuseFailAlloc_1315_; 
v_reuseFailAlloc_1315_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1315_, 0, v_size_1271_);
lean_ctor_set(v_reuseFailAlloc_1315_, 1, v___x_1312_);
v___x_1314_ = v_reuseFailAlloc_1315_;
goto v_reusejp_1313_;
}
v_reusejp_1313_:
{
return v___x_1314_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go___redArg(lean_object* v_names_1319_, lean_object* v_vals_1320_, lean_object* v_i_1321_, lean_object* v_b_1322_){
_start:
{
lean_object* v___x_1323_; uint8_t v___x_1324_; 
v___x_1323_ = lean_array_get_size(v_names_1319_);
v___x_1324_ = lean_nat_dec_lt(v_i_1321_, v___x_1323_);
if (v___x_1324_ == 0)
{
lean_dec(v_i_1321_);
return v_b_1322_;
}
else
{
lean_object* v___x_1325_; uint8_t v___x_1326_; 
v___x_1325_ = lean_array_get_size(v_vals_1320_);
v___x_1326_ = lean_nat_dec_lt(v_i_1321_, v___x_1325_);
if (v___x_1326_ == 0)
{
lean_dec(v_i_1321_);
return v_b_1322_;
}
else
{
lean_object* v_values_1327_; lean_object* v_seen_1328_; lean_object* v_children_1329_; lean_object* v___x_1331_; uint8_t v_isShared_1332_; uint8_t v_isSharedCheck_1343_; 
v_values_1327_ = lean_ctor_get(v_b_1322_, 0);
v_seen_1328_ = lean_ctor_get(v_b_1322_, 1);
v_children_1329_ = lean_ctor_get(v_b_1322_, 2);
v_isSharedCheck_1343_ = !lean_is_exclusive(v_b_1322_);
if (v_isSharedCheck_1343_ == 0)
{
v___x_1331_ = v_b_1322_;
v_isShared_1332_ = v_isSharedCheck_1343_;
goto v_resetjp_1330_;
}
else
{
lean_inc(v_children_1329_);
lean_inc(v_seen_1328_);
lean_inc(v_values_1327_);
lean_dec(v_b_1322_);
v___x_1331_ = lean_box(0);
v_isShared_1332_ = v_isSharedCheck_1343_;
goto v_resetjp_1330_;
}
v_resetjp_1330_:
{
lean_object* v___x_1333_; lean_object* v___x_1334_; lean_object* v___x_1335_; lean_object* v_b_1337_; 
v___x_1333_ = lean_array_fget_borrowed(v_names_1319_, v_i_1321_);
v___x_1334_ = lean_array_fget_borrowed(v_vals_1320_, v_i_1321_);
lean_inc(v___x_1334_);
lean_inc(v___x_1333_);
v___x_1335_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0___redArg(v_values_1327_, v___x_1333_, v___x_1334_);
if (v_isShared_1332_ == 0)
{
lean_ctor_set(v___x_1331_, 0, v___x_1335_);
v_b_1337_ = v___x_1331_;
goto v_reusejp_1336_;
}
else
{
lean_object* v_reuseFailAlloc_1342_; 
v_reuseFailAlloc_1342_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1342_, 0, v___x_1335_);
lean_ctor_set(v_reuseFailAlloc_1342_, 1, v_seen_1328_);
lean_ctor_set(v_reuseFailAlloc_1342_, 2, v_children_1329_);
v_b_1337_ = v_reuseFailAlloc_1342_;
goto v_reusejp_1336_;
}
v_reusejp_1336_:
{
lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; 
v___x_1338_ = lean_unsigned_to_nat(1u);
v___x_1339_ = lean_nat_add(v_i_1321_, v___x_1338_);
lean_dec(v_i_1321_);
lean_inc(v___x_1333_);
v___x_1340_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName___redArg(v_b_1337_, v___x_1333_);
v_i_1321_ = v___x_1339_;
v_b_1322_ = v___x_1340_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go___redArg___boxed(lean_object* v_names_1344_, lean_object* v_vals_1345_, lean_object* v_i_1346_, lean_object* v_b_1347_){
_start:
{
lean_object* v_res_1348_; 
v_res_1348_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go___redArg(v_names_1344_, v_vals_1345_, v_i_1346_, v_b_1347_);
lean_dec_ref(v_vals_1345_);
lean_dec_ref(v_names_1344_);
return v_res_1348_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go(lean_object* v_00_u03b1_1349_, lean_object* v_names_1350_, lean_object* v_vals_1351_, lean_object* v_i_1352_, lean_object* v_b_1353_){
_start:
{
lean_object* v___x_1354_; 
v___x_1354_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go___redArg(v_names_1350_, v_vals_1351_, v_i_1352_, v_b_1353_);
return v___x_1354_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go___boxed(lean_object* v_00_u03b1_1355_, lean_object* v_names_1356_, lean_object* v_vals_1357_, lean_object* v_i_1358_, lean_object* v_b_1359_){
_start:
{
lean_object* v_res_1360_; 
v_res_1360_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go(v_00_u03b1_1355_, v_names_1356_, v_vals_1357_, v_i_1358_, v_b_1359_);
lean_dec_ref(v_vals_1357_);
lean_dec_ref(v_names_1356_);
return v_res_1360_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0(lean_object* v_00_u03b2_1361_, lean_object* v_m_1362_, lean_object* v_a_1363_, lean_object* v_b_1364_){
_start:
{
lean_object* v___x_1365_; 
v___x_1365_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0___redArg(v_m_1362_, v_a_1363_, v_b_1364_);
return v___x_1365_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0_spec__0(lean_object* v_00_u03b2_1366_, lean_object* v_a_1367_, lean_object* v_b_1368_, lean_object* v_x_1369_){
_start:
{
lean_object* v___x_1370_; 
v___x_1370_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0_spec__0___redArg(v_a_1367_, v_b_1368_, v_x_1369_);
return v___x_1370_;
}
}
static lean_object* _init_l_Lean_ConstTrie_ofArrays___redArg___closed__0(void){
_start:
{
lean_object* v___x_1371_; lean_object* v___x_1372_; lean_object* v___x_1373_; 
v___x_1371_ = lean_box(0);
v___x_1372_ = lean_unsigned_to_nat(16u);
v___x_1373_ = lean_mk_array(v___x_1372_, v___x_1371_);
return v___x_1373_;
}
}
static lean_object* _init_l_Lean_ConstTrie_ofArrays___redArg___closed__1(void){
_start:
{
lean_object* v___x_1374_; lean_object* v___x_1375_; lean_object* v___x_1376_; 
v___x_1374_ = lean_obj_once(&l_Lean_ConstTrie_ofArrays___redArg___closed__0, &l_Lean_ConstTrie_ofArrays___redArg___closed__0_once, _init_l_Lean_ConstTrie_ofArrays___redArg___closed__0);
v___x_1375_ = lean_unsigned_to_nat(0u);
v___x_1376_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1376_, 0, v___x_1375_);
lean_ctor_set(v___x_1376_, 1, v___x_1374_);
return v___x_1376_;
}
}
static lean_object* _init_l_Lean_ConstTrie_ofArrays___redArg___closed__2(void){
_start:
{
lean_object* v___x_1377_; lean_object* v___x_1378_; 
v___x_1377_ = lean_obj_once(&l_Lean_ConstTrie_ofArrays___redArg___closed__1, &l_Lean_ConstTrie_ofArrays___redArg___closed__1_once, _init_l_Lean_ConstTrie_ofArrays___redArg___closed__1);
v___x_1378_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1378_, 0, v___x_1377_);
lean_ctor_set(v___x_1378_, 1, v___x_1377_);
lean_ctor_set(v___x_1378_, 2, v___x_1377_);
return v___x_1378_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofArrays___redArg(lean_object* v_names_1379_, lean_object* v_vals_1380_){
_start:
{
lean_object* v___x_1381_; lean_object* v___x_1382_; lean_object* v___x_1383_; lean_object* v___x_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; 
v___x_1381_ = lean_unsigned_to_nat(0u);
v___x_1382_ = lean_obj_once(&l_Lean_ConstTrie_ofArrays___redArg___closed__2, &l_Lean_ConstTrie_ofArrays___redArg___closed__2_once, _init_l_Lean_ConstTrie_ofArrays___redArg___closed__2);
v___x_1383_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go___redArg(v_names_1379_, v_vals_1380_, v___x_1381_, v___x_1382_);
v___x_1384_ = lean_box(0);
v___x_1385_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound(v_names_1379_);
v___x_1386_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg(v___x_1383_, v___x_1384_, v___x_1385_);
lean_dec(v___x_1385_);
lean_dec_ref(v___x_1383_);
return v___x_1386_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofArrays___redArg___boxed(lean_object* v_names_1387_, lean_object* v_vals_1388_){
_start:
{
lean_object* v_res_1389_; 
v_res_1389_ = l_Lean_ConstTrie_ofArrays___redArg(v_names_1387_, v_vals_1388_);
lean_dec_ref(v_vals_1388_);
lean_dec_ref(v_names_1387_);
return v_res_1389_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofArrays(lean_object* v_00_u03b1_1390_, lean_object* v_names_1391_, lean_object* v_vals_1392_){
_start:
{
lean_object* v___x_1393_; 
v___x_1393_ = l_Lean_ConstTrie_ofArrays___redArg(v_names_1391_, v_vals_1392_);
return v___x_1393_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofArrays___boxed(lean_object* v_00_u03b1_1394_, lean_object* v_names_1395_, lean_object* v_vals_1396_){
_start:
{
lean_object* v_res_1397_; 
v_res_1397_ = l_Lean_ConstTrie_ofArrays(v_00_u03b1_1394_, v_names_1395_, v_vals_1396_);
lean_dec_ref(v_vals_1396_);
lean_dec_ref(v_names_1395_);
return v_res_1397_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_ofNames_spec__0(lean_object* v_as_1398_, size_t v_sz_1399_, size_t v_i_1400_, lean_object* v_b_1401_){
_start:
{
uint8_t v___x_1402_; 
v___x_1402_ = lean_usize_dec_lt(v_i_1400_, v_sz_1399_);
if (v___x_1402_ == 0)
{
return v_b_1401_;
}
else
{
lean_object* v_values_1403_; lean_object* v_seen_1404_; lean_object* v_children_1405_; lean_object* v___x_1407_; uint8_t v_isShared_1408_; uint8_t v_isSharedCheck_1419_; 
v_values_1403_ = lean_ctor_get(v_b_1401_, 0);
v_seen_1404_ = lean_ctor_get(v_b_1401_, 1);
v_children_1405_ = lean_ctor_get(v_b_1401_, 2);
v_isSharedCheck_1419_ = !lean_is_exclusive(v_b_1401_);
if (v_isSharedCheck_1419_ == 0)
{
v___x_1407_ = v_b_1401_;
v_isShared_1408_ = v_isSharedCheck_1419_;
goto v_resetjp_1406_;
}
else
{
lean_inc(v_children_1405_);
lean_inc(v_seen_1404_);
lean_inc(v_values_1403_);
lean_dec(v_b_1401_);
v___x_1407_ = lean_box(0);
v_isShared_1408_ = v_isSharedCheck_1419_;
goto v_resetjp_1406_;
}
v_resetjp_1406_:
{
lean_object* v_a_1409_; lean_object* v___x_1410_; lean_object* v___x_1411_; lean_object* v___x_1413_; 
v_a_1409_ = lean_array_uget_borrowed(v_as_1398_, v_i_1400_);
v___x_1410_ = lean_box(0);
lean_inc(v_a_1409_);
v___x_1411_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0___redArg(v_values_1403_, v_a_1409_, v___x_1410_);
if (v_isShared_1408_ == 0)
{
lean_ctor_set(v___x_1407_, 0, v___x_1411_);
v___x_1413_ = v___x_1407_;
goto v_reusejp_1412_;
}
else
{
lean_object* v_reuseFailAlloc_1418_; 
v_reuseFailAlloc_1418_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1418_, 0, v___x_1411_);
lean_ctor_set(v_reuseFailAlloc_1418_, 1, v_seen_1404_);
lean_ctor_set(v_reuseFailAlloc_1418_, 2, v_children_1405_);
v___x_1413_ = v_reuseFailAlloc_1418_;
goto v_reusejp_1412_;
}
v_reusejp_1412_:
{
lean_object* v___x_1414_; size_t v___x_1415_; size_t v___x_1416_; 
lean_inc(v_a_1409_);
v___x_1414_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName___redArg(v___x_1413_, v_a_1409_);
v___x_1415_ = ((size_t)1ULL);
v___x_1416_ = lean_usize_add(v_i_1400_, v___x_1415_);
v_i_1400_ = v___x_1416_;
v_b_1401_ = v___x_1414_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_ofNames_spec__0___boxed(lean_object* v_as_1420_, lean_object* v_sz_1421_, lean_object* v_i_1422_, lean_object* v_b_1423_){
_start:
{
size_t v_sz_boxed_1424_; size_t v_i_boxed_1425_; lean_object* v_res_1426_; 
v_sz_boxed_1424_ = lean_unbox_usize(v_sz_1421_);
lean_dec(v_sz_1421_);
v_i_boxed_1425_ = lean_unbox_usize(v_i_1422_);
lean_dec(v_i_1422_);
v_res_1426_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_ofNames_spec__0(v_as_1420_, v_sz_boxed_1424_, v_i_boxed_1425_, v_b_1423_);
lean_dec_ref(v_as_1420_);
return v_res_1426_;
}
}
static lean_object* _init_l_Lean_ConstTrie_ofNames___closed__0(void){
_start:
{
lean_object* v___x_1427_; lean_object* v_b_1428_; 
v___x_1427_ = lean_obj_once(&l_Lean_ConstTrie_ofArrays___redArg___closed__1, &l_Lean_ConstTrie_ofArrays___redArg___closed__1_once, _init_l_Lean_ConstTrie_ofArrays___redArg___closed__1);
v_b_1428_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_b_1428_, 0, v___x_1427_);
lean_ctor_set(v_b_1428_, 1, v___x_1427_);
lean_ctor_set(v_b_1428_, 2, v___x_1427_);
return v_b_1428_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofNames(lean_object* v_names_1429_){
_start:
{
lean_object* v_b_1430_; size_t v_sz_1431_; size_t v___x_1432_; lean_object* v___x_1433_; lean_object* v___x_1434_; lean_object* v___x_1435_; lean_object* v___x_1436_; 
v_b_1430_ = lean_obj_once(&l_Lean_ConstTrie_ofNames___closed__0, &l_Lean_ConstTrie_ofNames___closed__0_once, _init_l_Lean_ConstTrie_ofNames___closed__0);
v_sz_1431_ = lean_array_size(v_names_1429_);
v___x_1432_ = ((size_t)0ULL);
v___x_1433_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_ofNames_spec__0(v_names_1429_, v_sz_1431_, v___x_1432_, v_b_1430_);
v___x_1434_ = lean_box(0);
v___x_1435_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound(v_names_1429_);
v___x_1436_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg(v___x_1433_, v___x_1434_, v___x_1435_);
lean_dec(v___x_1435_);
lean_dec_ref(v___x_1433_);
return v___x_1436_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofNames___boxed(lean_object* v_names_1437_){
_start:
{
lean_object* v_res_1438_; 
v_res_1438_ = l_Lean_ConstTrie_ofNames(v_names_1437_);
lean_dec_ref(v_names_1437_);
return v_res_1438_;
}
}
static lean_object* _init_l___private_Lean_ConstTrie_0__Lean_LookupCacheImpl(void){
_start:
{
lean_object* v___x_1439_; 
v___x_1439_ = lean_box(0);
return v___x_1439_;
}
}
LEAN_EXPORT lean_object* l_Lean_LookupCache_new___boxed(lean_object* v_a_00___x40___internal___hyg_1441_){
_start:
{
lean_object* v_res_1442_; 
v_res_1442_ = lean_imported_consts_cache_new();
return v_res_1442_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorIdx___impl___redArg(lean_object* v_x_1443_){
_start:
{
lean_object* v___x_1444_; 
v___x_1444_ = lean_obj_tag_nat(v_x_1443_);
return v___x_1444_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorIdx___impl___redArg___boxed(lean_object* v_x_1445_){
_start:
{
lean_object* v_res_1446_; 
v_res_1446_ = l_Lean_ImportedTree_ctorIdx___impl___redArg(v_x_1445_);
lean_dec_ref(v_x_1445_);
return v_res_1446_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorIdx___impl(lean_object* v_00_u03b1_1447_, lean_object* v_x_1448_){
_start:
{
lean_object* v___x_1449_; 
v___x_1449_ = lean_obj_tag_nat(v_x_1448_);
return v___x_1449_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorIdx___impl___boxed(lean_object* v_00_u03b1_1450_, lean_object* v_x_1451_){
_start:
{
lean_object* v_res_1452_; 
v_res_1452_ = l_Lean_ImportedTree_ctorIdx___impl(v_00_u03b1_1450_, v_x_1451_);
lean_dec_ref(v_x_1451_);
return v_res_1452_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorElim___redArg(lean_object* v_t_1453_, lean_object* v_k_1454_){
_start:
{
if (lean_obj_tag(v_t_1453_) == 0)
{
lean_object* v_modIdx_1455_; lean_object* v_tree_1456_; lean_object* v___x_1457_; 
v_modIdx_1455_ = lean_ctor_get(v_t_1453_, 0);
lean_inc(v_modIdx_1455_);
v_tree_1456_ = lean_ctor_get(v_t_1453_, 1);
lean_inc_ref(v_tree_1456_);
lean_dec_ref_known(v_t_1453_, 2);
v___x_1457_ = lean_apply_2(v_k_1454_, v_modIdx_1455_, v_tree_1456_);
return v___x_1457_;
}
else
{
lean_object* v_key_1458_; lean_object* v_entry_x3f_1459_; lean_object* v_children_1460_; lean_object* v___x_1461_; 
v_key_1458_ = lean_ctor_get(v_t_1453_, 0);
lean_inc(v_key_1458_);
v_entry_x3f_1459_ = lean_ctor_get(v_t_1453_, 1);
lean_inc(v_entry_x3f_1459_);
v_children_1460_ = lean_ctor_get(v_t_1453_, 2);
lean_inc_ref(v_children_1460_);
lean_dec_ref(v_t_1453_);
v___x_1461_ = lean_apply_3(v_k_1454_, v_key_1458_, v_entry_x3f_1459_, v_children_1460_);
return v___x_1461_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorElim(lean_object* v_00_u03b1_1462_, lean_object* v_motive__1_1463_, lean_object* v_ctorIdx_1464_, lean_object* v_t_1465_, lean_object* v_h_1466_, lean_object* v_k_1467_){
_start:
{
lean_object* v___x_1468_; 
v___x_1468_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1465_, v_k_1467_);
return v___x_1468_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorElim___boxed(lean_object* v_00_u03b1_1469_, lean_object* v_motive__1_1470_, lean_object* v_ctorIdx_1471_, lean_object* v_t_1472_, lean_object* v_h_1473_, lean_object* v_k_1474_){
_start:
{
lean_object* v_res_1475_; 
v_res_1475_ = l_Lean_ImportedTree_ctorElim(v_00_u03b1_1469_, v_motive__1_1470_, v_ctorIdx_1471_, v_t_1472_, v_h_1473_, v_k_1474_);
lean_dec(v_ctorIdx_1471_);
return v_res_1475_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_mod_elim___redArg(lean_object* v_t_1476_, lean_object* v_mod_1477_){
_start:
{
lean_object* v___x_1478_; 
v___x_1478_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1476_, v_mod_1477_);
return v___x_1478_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_mod_elim(lean_object* v_00_u03b1_1479_, lean_object* v_motive__1_1480_, lean_object* v_t_1481_, lean_object* v_h_1482_, lean_object* v_mod_1483_){
_start:
{
lean_object* v___x_1484_; 
v___x_1484_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1481_, v_mod_1483_);
return v___x_1484_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_merged_elim___redArg(lean_object* v_t_1485_, lean_object* v_merged_1486_){
_start:
{
lean_object* v___x_1487_; 
v___x_1487_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1485_, v_merged_1486_);
return v___x_1487_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_merged_elim(lean_object* v_00_u03b1_1488_, lean_object* v_motive__1_1489_, lean_object* v_t_1490_, lean_object* v_h_1491_, lean_object* v_merged_1492_){
_start:
{
lean_object* v___x_1493_; 
v___x_1493_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1490_, v_merged_1492_);
return v___x_1493_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_lazy_elim___redArg(lean_object* v_t_1494_, lean_object* v_lazy_1495_){
_start:
{
lean_object* v___x_1496_; 
v___x_1496_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1494_, v_lazy_1495_);
return v___x_1496_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_lazy_elim(lean_object* v_00_u03b1_1497_, lean_object* v_motive__1_1498_, lean_object* v_t_1499_, lean_object* v_h_1500_, lean_object* v_lazy_1501_){
_start:
{
lean_object* v___x_1502_; 
v___x_1502_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1499_, v_lazy_1501_);
return v___x_1502_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedTree___redArg(){
_start:
{
lean_object* v___x_1510_; 
v___x_1510_ = ((lean_object*)(l_Lean_instInhabitedImportedTree___redArg___closed__1));
return v___x_1510_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedTree___redArg___boxed(lean_object* v___dummy_1511_){
_start:
{
lean_object* v_res_1512_; 
v_res_1512_ = l_Lean_instInhabitedImportedTree___redArg();
return v_res_1512_;
}
}
static lean_object* _init_l_Lean_instInhabitedImportedTree___closed__0(void){
_start:
{
lean_object* v___x_1513_; 
v___x_1513_ = l_Lean_instInhabitedImportedTree___redArg();
return v___x_1513_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedTree(lean_object* v_00_u03b1_1514_){
_start:
{
lean_object* v___x_1515_; 
v___x_1515_ = lean_obj_once(&l_Lean_instInhabitedImportedTree___closed__0, &l_Lean_instInhabitedImportedTree___closed__0_once, _init_l_Lean_instInhabitedImportedTree___closed__0);
return v___x_1515_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedConsts___redArg(){
_start:
{
lean_object* v___x_1524_; 
v___x_1524_ = ((lean_object*)(l_Lean_instInhabitedImportedConsts___redArg___closed__1));
return v___x_1524_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedConsts___redArg___boxed(lean_object* v___dummy_1525_){
_start:
{
lean_object* v_res_1526_; 
v_res_1526_ = l_Lean_instInhabitedImportedConsts___redArg();
return v_res_1526_;
}
}
static lean_object* _init_l_Lean_instInhabitedImportedConsts___closed__0(void){
_start:
{
lean_object* v___x_1527_; 
v___x_1527_ = l_Lean_instInhabitedImportedConsts___redArg();
return v___x_1527_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedConsts(lean_object* v_00_u03b1_1528_){
_start:
{
lean_object* v___x_1529_; 
v___x_1529_ = lean_obj_once(&l_Lean_instInhabitedImportedConsts___closed__0, &l_Lean_instInhabitedImportedConsts___closed__0_once, _init_l_Lean_instInhabitedImportedConsts___closed__0);
return v___x_1529_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___redArg(lean_object* v_x_1530_){
_start:
{
if (lean_obj_tag(v_x_1530_) == 0)
{
lean_object* v_tree_1531_; lean_object* v_key_1532_; 
v_tree_1531_ = lean_ctor_get(v_x_1530_, 1);
v_key_1532_ = lean_ctor_get(v_tree_1531_, 0);
lean_inc(v_key_1532_);
return v_key_1532_;
}
else
{
lean_object* v_key_1533_; 
v_key_1533_ = lean_ctor_get(v_x_1530_, 0);
lean_inc(v_key_1533_);
return v_key_1533_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___redArg___boxed(lean_object* v_x_1534_){
_start:
{
lean_object* v_res_1535_; 
v_res_1535_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___redArg(v_x_1534_);
lean_dec_ref(v_x_1534_);
return v_res_1535_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_key(lean_object* v_00_u03b1_1536_, lean_object* v_x_1537_){
_start:
{
lean_object* v___x_1538_; 
v___x_1538_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___redArg(v_x_1537_);
return v___x_1538_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___boxed(lean_object* v_00_u03b1_1539_, lean_object* v_x_1540_){
_start:
{
lean_object* v_res_1541_; 
v_res_1541_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_key(v_00_u03b1_1539_, v_x_1540_);
lean_dec_ref(v_x_1540_);
return v_res_1541_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0___redArg(lean_object* v_cs_1542_, uint64_t v_h_1543_, lean_object* v_lo_1544_, lean_object* v_hi_1545_){
_start:
{
uint8_t v___x_1546_; 
v___x_1546_ = lean_nat_dec_lt(v_lo_1544_, v_hi_1545_);
if (v___x_1546_ == 0)
{
lean_dec(v_hi_1545_);
return v_lo_1544_;
}
else
{
lean_object* v___x_1547_; lean_object* v___x_1548_; lean_object* v___x_1549_; lean_object* v_mid_1550_; uint64_t v___y_1552_; lean_object* v___x_1557_; lean_object* v___x_1558_; 
v___x_1547_ = lean_obj_once(&l_Lean_instInhabitedImportedTree___closed__0, &l_Lean_instInhabitedImportedTree___closed__0_once, _init_l_Lean_instInhabitedImportedTree___closed__0);
v___x_1548_ = lean_nat_add(v_lo_1544_, v_hi_1545_);
v___x_1549_ = lean_unsigned_to_nat(1u);
v_mid_1550_ = lean_nat_shiftr(v___x_1548_, v___x_1549_);
lean_dec(v___x_1548_);
v___x_1557_ = lean_array_get_borrowed(v___x_1547_, v_cs_1542_, v_mid_1550_);
v___x_1558_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___redArg(v___x_1557_);
if (lean_obj_tag(v___x_1558_) == 0)
{
uint64_t v___x_1559_; 
v___x_1559_ = 1723ULL;
v___y_1552_ = v___x_1559_;
goto v___jp_1551_;
}
else
{
uint64_t v_hash_1560_; 
v_hash_1560_ = lean_ctor_get_uint64(v___x_1558_, sizeof(void*)*2);
lean_dec(v___x_1558_);
v___y_1552_ = v_hash_1560_;
goto v___jp_1551_;
}
v___jp_1551_:
{
uint8_t v___x_1553_; 
v___x_1553_ = lean_uint64_dec_lt(v___y_1552_, v_h_1543_);
if (v___x_1553_ == 0)
{
lean_dec(v_hi_1545_);
v_hi_1545_ = v_mid_1550_;
goto _start;
}
else
{
lean_object* v___x_1555_; 
lean_dec(v_lo_1544_);
v___x_1555_ = lean_nat_add(v_mid_1550_, v___x_1549_);
lean_dec(v_mid_1550_);
v_lo_1544_ = v___x_1555_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0___redArg___boxed(lean_object* v_cs_1561_, lean_object* v_h_1562_, lean_object* v_lo_1563_, lean_object* v_hi_1564_){
_start:
{
uint64_t v_h_boxed_1565_; lean_object* v_res_1566_; 
v_h_boxed_1565_ = lean_unbox_uint64(v_h_1562_);
lean_dec_ref(v_h_1562_);
v_res_1566_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0___redArg(v_cs_1561_, v_h_boxed_1565_, v_lo_1563_, v_hi_1564_);
lean_dec_ref(v_cs_1561_);
return v_res_1566_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1___redArg(lean_object* v_cs_1567_, lean_object* v_k_1568_, uint64_t v_h_1569_, lean_object* v_j_1570_){
_start:
{
uint8_t v___y_1576_; lean_object* v___x_1578_; uint8_t v___x_1579_; 
v___x_1578_ = lean_array_get_size(v_cs_1567_);
v___x_1579_ = lean_nat_dec_lt(v_j_1570_, v___x_1578_);
if (v___x_1579_ == 0)
{
lean_object* v___x_1580_; 
lean_dec(v_j_1570_);
v___x_1580_ = lean_box(0);
return v___x_1580_;
}
else
{
lean_object* v___x_1581_; lean_object* v___x_1582_; lean_object* v_c_1583_; uint64_t v___y_1585_; 
v___x_1581_ = lean_obj_once(&l_Lean_instInhabitedImportedTree___closed__0, &l_Lean_instInhabitedImportedTree___closed__0_once, _init_l_Lean_instInhabitedImportedTree___closed__0);
v___x_1582_ = lean_array_get_borrowed(v___x_1581_, v_cs_1567_, v_j_1570_);
v_c_1583_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___redArg(v___x_1582_);
if (lean_obj_tag(v_c_1583_) == 0)
{
uint64_t v___x_1595_; 
v___x_1595_ = 1723ULL;
v___y_1585_ = v___x_1595_;
goto v___jp_1584_;
}
else
{
uint64_t v_hash_1596_; 
v_hash_1596_ = lean_ctor_get_uint64(v_c_1583_, sizeof(void*)*2);
v___y_1585_ = v_hash_1596_;
goto v___jp_1584_;
}
v___jp_1584_:
{
uint8_t v___x_1586_; 
v___x_1586_ = lean_uint64_dec_eq(v___y_1585_, v_h_1569_);
if (v___x_1586_ == 0)
{
lean_object* v___x_1587_; 
lean_dec(v_c_1583_);
lean_dec(v_j_1570_);
v___x_1587_ = lean_box(0);
return v___x_1587_;
}
else
{
switch(lean_obj_tag(v_c_1583_))
{
case 0:
{
if (lean_obj_tag(v_k_1568_) == 0)
{
lean_object* v___x_1588_; 
v___x_1588_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1588_, 0, v_j_1570_);
return v___x_1588_;
}
else
{
goto v___jp_1571_;
}
}
case 1:
{
if (lean_obj_tag(v_k_1568_) == 1)
{
lean_object* v_str_1589_; lean_object* v_str_1590_; uint8_t v___x_1591_; 
v_str_1589_ = lean_ctor_get(v_c_1583_, 1);
lean_inc_ref(v_str_1589_);
lean_dec_ref_known(v_c_1583_, 2);
v_str_1590_ = lean_ctor_get(v_k_1568_, 1);
v___x_1591_ = lean_string_dec_eq(v_str_1589_, v_str_1590_);
lean_dec_ref(v_str_1589_);
v___y_1576_ = v___x_1591_;
goto v___jp_1575_;
}
else
{
lean_dec_ref_known(v_c_1583_, 2);
goto v___jp_1571_;
}
}
default: 
{
if (lean_obj_tag(v_k_1568_) == 2)
{
lean_object* v_i_1592_; lean_object* v_i_1593_; uint8_t v___x_1594_; 
v_i_1592_ = lean_ctor_get(v_c_1583_, 1);
lean_inc(v_i_1592_);
lean_dec_ref_known(v_c_1583_, 2);
v_i_1593_ = lean_ctor_get(v_k_1568_, 1);
v___x_1594_ = lean_nat_dec_eq(v_i_1592_, v_i_1593_);
lean_dec(v_i_1592_);
v___y_1576_ = v___x_1594_;
goto v___jp_1575_;
}
else
{
lean_dec_ref_known(v_c_1583_, 2);
goto v___jp_1571_;
}
}
}
}
}
}
v___jp_1571_:
{
lean_object* v___x_1572_; lean_object* v___x_1573_; 
v___x_1572_ = lean_unsigned_to_nat(1u);
v___x_1573_ = lean_nat_add(v_j_1570_, v___x_1572_);
lean_dec(v_j_1570_);
v_j_1570_ = v___x_1573_;
goto _start;
}
v___jp_1575_:
{
if (v___y_1576_ == 0)
{
goto v___jp_1571_;
}
else
{
lean_object* v___x_1577_; 
v___x_1577_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1577_, 0, v_j_1570_);
return v___x_1577_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1___redArg___boxed(lean_object* v_cs_1597_, lean_object* v_k_1598_, lean_object* v_h_1599_, lean_object* v_j_1600_){
_start:
{
uint64_t v_h_boxed_1601_; lean_object* v_res_1602_; 
v_h_boxed_1601_ = lean_unbox_uint64(v_h_1599_);
lean_dec_ref(v_h_1599_);
v_res_1602_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1___redArg(v_cs_1597_, v_k_1598_, v_h_boxed_1601_, v_j_1600_);
lean_dec(v_k_1598_);
lean_dec_ref(v_cs_1597_);
return v_res_1602_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(lean_object* v_cs_1603_, lean_object* v_k_1604_){
_start:
{
uint64_t v___y_1606_; 
if (lean_obj_tag(v_k_1604_) == 0)
{
uint64_t v___x_1611_; 
v___x_1611_ = 1723ULL;
v___y_1606_ = v___x_1611_;
goto v___jp_1605_;
}
else
{
uint64_t v_hash_1612_; 
v_hash_1612_ = lean_ctor_get_uint64(v_k_1604_, sizeof(void*)*2);
v___y_1606_ = v_hash_1612_;
goto v___jp_1605_;
}
v___jp_1605_:
{
lean_object* v___x_1607_; lean_object* v___x_1608_; lean_object* v___x_1609_; lean_object* v___x_1610_; 
v___x_1607_ = lean_unsigned_to_nat(0u);
v___x_1608_ = lean_array_get_size(v_cs_1603_);
v___x_1609_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0___redArg(v_cs_1603_, v___y_1606_, v___x_1607_, v___x_1608_);
v___x_1610_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1___redArg(v_cs_1603_, v_k_1604_, v___y_1606_, v___x_1609_);
return v___x_1610_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg___boxed(lean_object* v_cs_1613_, lean_object* v_k_1614_){
_start:
{
lean_object* v_res_1615_; 
v_res_1615_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(v_cs_1613_, v_k_1614_);
lean_dec(v_k_1614_);
lean_dec_ref(v_cs_1613_);
return v_res_1615_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux___redArg(lean_object* v_x_1616_, lean_object* v_x_1617_, lean_object* v_x_1618_){
_start:
{
lean_object* v___x_1619_; lean_object* v___x_1620_; 
v___x_1619_ = lean_box(0);
v___x_1620_ = lean_obj_once(&l_Lean_instInhabitedImportedTree___closed__0, &l_Lean_instInhabitedImportedTree___closed__0_once, _init_l_Lean_instInhabitedImportedTree___closed__0);
switch(lean_obj_tag(v_x_1616_))
{
case 0:
{
lean_object* v_tree_1621_; lean_object* v___x_1622_; 
v_tree_1621_ = lean_ctor_get(v_x_1616_, 1);
lean_inc_ref(v_tree_1621_);
lean_dec_ref_known(v_x_1616_, 2);
v___x_1622_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_findAux___redArg(v_tree_1621_, v_x_1617_, v_x_1618_);
lean_dec_ref(v_tree_1621_);
return v___x_1622_;
}
case 1:
{
lean_object* v_entry_x3f_1623_; lean_object* v_children_1624_; lean_object* v___x_1625_; uint8_t v___x_1626_; 
v_entry_x3f_1623_ = lean_ctor_get(v_x_1616_, 1);
lean_inc(v_entry_x3f_1623_);
v_children_1624_ = lean_ctor_get(v_x_1616_, 2);
lean_inc_ref(v_children_1624_);
lean_dec_ref_known(v_x_1616_, 3);
v___x_1625_ = lean_unsigned_to_nat(0u);
v___x_1626_ = lean_nat_dec_eq(v_x_1618_, v___x_1625_);
if (v___x_1626_ == 0)
{
lean_object* v___x_1627_; lean_object* v___x_1628_; lean_object* v___x_1629_; lean_object* v___x_1630_; 
lean_dec(v_entry_x3f_1623_);
v___x_1627_ = lean_unsigned_to_nat(1u);
v___x_1628_ = lean_nat_sub(v_x_1618_, v___x_1627_);
lean_dec(v_x_1618_);
v___x_1629_ = lean_array_get_borrowed(v___x_1619_, v_x_1617_, v___x_1628_);
v___x_1630_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(v_children_1624_, v___x_1629_);
if (lean_obj_tag(v___x_1630_) == 0)
{
lean_object* v___x_1631_; 
lean_dec(v___x_1628_);
lean_dec_ref(v_children_1624_);
v___x_1631_ = lean_box(0);
return v___x_1631_;
}
else
{
lean_object* v_val_1632_; lean_object* v___x_1633_; 
v_val_1632_ = lean_ctor_get(v___x_1630_, 0);
lean_inc(v_val_1632_);
lean_dec_ref_known(v___x_1630_, 1);
v___x_1633_ = lean_array_get(v___x_1620_, v_children_1624_, v_val_1632_);
lean_dec(v_val_1632_);
lean_dec_ref(v_children_1624_);
v_x_1616_ = v___x_1633_;
v_x_1618_ = v___x_1628_;
goto _start;
}
}
else
{
lean_dec_ref(v_children_1624_);
lean_dec(v_x_1618_);
if (lean_obj_tag(v_entry_x3f_1623_) == 0)
{
lean_object* v___x_1635_; 
v___x_1635_ = lean_box(0);
return v___x_1635_;
}
else
{
lean_object* v_val_1636_; lean_object* v___x_1638_; uint8_t v_isShared_1639_; uint8_t v_isSharedCheck_1644_; 
v_val_1636_ = lean_ctor_get(v_entry_x3f_1623_, 0);
v_isSharedCheck_1644_ = !lean_is_exclusive(v_entry_x3f_1623_);
if (v_isSharedCheck_1644_ == 0)
{
v___x_1638_ = v_entry_x3f_1623_;
v_isShared_1639_ = v_isSharedCheck_1644_;
goto v_resetjp_1637_;
}
else
{
lean_inc(v_val_1636_);
lean_dec(v_entry_x3f_1623_);
v___x_1638_ = lean_box(0);
v_isShared_1639_ = v_isSharedCheck_1644_;
goto v_resetjp_1637_;
}
v_resetjp_1637_:
{
lean_object* v_fst_1640_; lean_object* v___x_1642_; 
v_fst_1640_ = lean_ctor_get(v_val_1636_, 0);
lean_inc(v_fst_1640_);
lean_dec(v_val_1636_);
if (v_isShared_1639_ == 0)
{
lean_ctor_set(v___x_1638_, 0, v_fst_1640_);
v___x_1642_ = v___x_1638_;
goto v_reusejp_1641_;
}
else
{
lean_object* v_reuseFailAlloc_1643_; 
v_reuseFailAlloc_1643_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1643_, 0, v_fst_1640_);
v___x_1642_ = v_reuseFailAlloc_1643_;
goto v_reusejp_1641_;
}
v_reusejp_1641_:
{
return v___x_1642_;
}
}
}
}
}
default: 
{
lean_object* v_entry_x3f_1645_; lean_object* v_children_1646_; lean_object* v___x_1647_; uint8_t v___x_1648_; 
v_entry_x3f_1645_ = lean_ctor_get(v_x_1616_, 1);
lean_inc(v_entry_x3f_1645_);
v_children_1646_ = lean_ctor_get(v_x_1616_, 2);
lean_inc_ref(v_children_1646_);
lean_dec_ref_known(v_x_1616_, 3);
v___x_1647_ = lean_unsigned_to_nat(0u);
v___x_1648_ = lean_nat_dec_eq(v_x_1618_, v___x_1647_);
if (v___x_1648_ == 0)
{
lean_object* v_cs_1649_; lean_object* v___x_1650_; lean_object* v___x_1651_; lean_object* v___x_1652_; lean_object* v___x_1653_; 
lean_dec(v_entry_x3f_1645_);
v_cs_1649_ = lean_thunk_get_own(v_children_1646_);
lean_dec_ref(v_children_1646_);
v___x_1650_ = lean_unsigned_to_nat(1u);
v___x_1651_ = lean_nat_sub(v_x_1618_, v___x_1650_);
lean_dec(v_x_1618_);
v___x_1652_ = lean_array_get_borrowed(v___x_1619_, v_x_1617_, v___x_1651_);
v___x_1653_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(v_cs_1649_, v___x_1652_);
if (lean_obj_tag(v___x_1653_) == 0)
{
lean_object* v___x_1654_; 
lean_dec(v___x_1651_);
lean_dec(v_cs_1649_);
v___x_1654_ = lean_box(0);
return v___x_1654_;
}
else
{
lean_object* v_val_1655_; lean_object* v___x_1656_; 
v_val_1655_ = lean_ctor_get(v___x_1653_, 0);
lean_inc(v_val_1655_);
lean_dec_ref_known(v___x_1653_, 1);
v___x_1656_ = lean_array_get(v___x_1620_, v_cs_1649_, v_val_1655_);
lean_dec(v_val_1655_);
lean_dec(v_cs_1649_);
v_x_1616_ = v___x_1656_;
v_x_1618_ = v___x_1651_;
goto _start;
}
}
else
{
lean_dec_ref(v_children_1646_);
lean_dec(v_x_1618_);
if (lean_obj_tag(v_entry_x3f_1645_) == 0)
{
lean_object* v___x_1658_; 
v___x_1658_ = lean_box(0);
return v___x_1658_;
}
else
{
lean_object* v_val_1659_; lean_object* v___x_1661_; uint8_t v_isShared_1662_; uint8_t v_isSharedCheck_1667_; 
v_val_1659_ = lean_ctor_get(v_entry_x3f_1645_, 0);
v_isSharedCheck_1667_ = !lean_is_exclusive(v_entry_x3f_1645_);
if (v_isSharedCheck_1667_ == 0)
{
v___x_1661_ = v_entry_x3f_1645_;
v_isShared_1662_ = v_isSharedCheck_1667_;
goto v_resetjp_1660_;
}
else
{
lean_inc(v_val_1659_);
lean_dec(v_entry_x3f_1645_);
v___x_1661_ = lean_box(0);
v_isShared_1662_ = v_isSharedCheck_1667_;
goto v_resetjp_1660_;
}
v_resetjp_1660_:
{
lean_object* v_fst_1663_; lean_object* v___x_1665_; 
v_fst_1663_ = lean_ctor_get(v_val_1659_, 0);
lean_inc(v_fst_1663_);
lean_dec(v_val_1659_);
if (v_isShared_1662_ == 0)
{
lean_ctor_set(v___x_1661_, 0, v_fst_1663_);
v___x_1665_ = v___x_1661_;
goto v_reusejp_1664_;
}
else
{
lean_object* v_reuseFailAlloc_1666_; 
v_reuseFailAlloc_1666_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1666_, 0, v_fst_1663_);
v___x_1665_ = v_reuseFailAlloc_1666_;
goto v_reusejp_1664_;
}
v_reusejp_1664_:
{
return v___x_1665_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux___redArg___boxed(lean_object* v_x_1668_, lean_object* v_x_1669_, lean_object* v_x_1670_){
_start:
{
lean_object* v_res_1671_; 
v_res_1671_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux___redArg(v_x_1668_, v_x_1669_, v_x_1670_);
lean_dec_ref(v_x_1669_);
return v_res_1671_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux(lean_object* v_00_u03b1_1672_, lean_object* v_x_1673_, lean_object* v_x_1674_, lean_object* v_x_1675_){
_start:
{
lean_object* v___x_1676_; 
v___x_1676_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux___redArg(v_x_1673_, v_x_1674_, v_x_1675_);
return v___x_1676_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux___boxed(lean_object* v_00_u03b1_1677_, lean_object* v_x_1678_, lean_object* v_x_1679_, lean_object* v_x_1680_){
_start:
{
lean_object* v_res_1681_; 
v_res_1681_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux(v_00_u03b1_1677_, v_x_1678_, v_x_1679_, v_x_1680_);
lean_dec_ref(v_x_1679_);
return v_res_1681_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0(lean_object* v_00_u03b1_1682_, lean_object* v_cs_1683_, lean_object* v_k_1684_){
_start:
{
lean_object* v___x_1685_; 
v___x_1685_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(v_cs_1683_, v_k_1684_);
return v___x_1685_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___boxed(lean_object* v_00_u03b1_1686_, lean_object* v_cs_1687_, lean_object* v_k_1688_){
_start:
{
lean_object* v_res_1689_; 
v_res_1689_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0(v_00_u03b1_1686_, v_cs_1687_, v_k_1688_);
lean_dec(v_k_1688_);
lean_dec_ref(v_cs_1687_);
return v_res_1689_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0(lean_object* v_00_u03b1_1690_, lean_object* v_cs_1691_, uint64_t v_h_1692_, lean_object* v_lo_1693_, lean_object* v_hi_1694_){
_start:
{
lean_object* v___x_1695_; 
v___x_1695_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0___redArg(v_cs_1691_, v_h_1692_, v_lo_1693_, v_hi_1694_);
return v___x_1695_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1696_, lean_object* v_cs_1697_, lean_object* v_h_1698_, lean_object* v_lo_1699_, lean_object* v_hi_1700_){
_start:
{
uint64_t v_h_boxed_1701_; lean_object* v_res_1702_; 
v_h_boxed_1701_ = lean_unbox_uint64(v_h_1698_);
lean_dec_ref(v_h_1698_);
v_res_1702_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0(v_00_u03b1_1696_, v_cs_1697_, v_h_boxed_1701_, v_lo_1699_, v_hi_1700_);
lean_dec_ref(v_cs_1697_);
return v_res_1702_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1(lean_object* v_00_u03b1_1703_, lean_object* v_cs_1704_, lean_object* v_k_1705_, uint64_t v_h_1706_, lean_object* v_j_1707_){
_start:
{
lean_object* v___x_1708_; 
v___x_1708_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1___redArg(v_cs_1704_, v_k_1705_, v_h_1706_, v_j_1707_);
return v___x_1708_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1___boxed(lean_object* v_00_u03b1_1709_, lean_object* v_cs_1710_, lean_object* v_k_1711_, lean_object* v_h_1712_, lean_object* v_j_1713_){
_start:
{
uint64_t v_h_boxed_1714_; lean_object* v_res_1715_; 
v_h_boxed_1714_ = lean_unbox_uint64(v_h_1712_);
lean_dec_ref(v_h_1712_);
v_res_1715_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1(v_00_u03b1_1709_, v_cs_1710_, v_k_1711_, v_h_boxed_1714_, v_j_1713_);
lean_dec(v_k_1711_);
lean_dec_ref(v_cs_1710_);
return v_res_1715_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_match__1_splitter___redArg(lean_object* v_x_1716_, lean_object* v_x_1717_, lean_object* v_x_1718_, lean_object* v_h__1_1719_, lean_object* v_h__2_1720_, lean_object* v_h__3_1721_){
_start:
{
switch(lean_obj_tag(v_x_1716_))
{
case 0:
{
lean_object* v_modIdx_1722_; lean_object* v_tree_1723_; lean_object* v___x_1724_; 
lean_dec(v_h__3_1721_);
lean_dec(v_h__2_1720_);
v_modIdx_1722_ = lean_ctor_get(v_x_1716_, 0);
lean_inc(v_modIdx_1722_);
v_tree_1723_ = lean_ctor_get(v_x_1716_, 1);
lean_inc_ref(v_tree_1723_);
lean_dec_ref_known(v_x_1716_, 2);
v___x_1724_ = lean_apply_4(v_h__1_1719_, v_modIdx_1722_, v_tree_1723_, v_x_1717_, v_x_1718_);
return v___x_1724_;
}
case 1:
{
lean_object* v_key_1725_; lean_object* v_entry_x3f_1726_; lean_object* v_children_1727_; lean_object* v___x_1728_; 
lean_dec(v_h__2_1720_);
lean_dec(v_h__1_1719_);
v_key_1725_ = lean_ctor_get(v_x_1716_, 0);
lean_inc(v_key_1725_);
v_entry_x3f_1726_ = lean_ctor_get(v_x_1716_, 1);
lean_inc(v_entry_x3f_1726_);
v_children_1727_ = lean_ctor_get(v_x_1716_, 2);
lean_inc_ref(v_children_1727_);
lean_dec_ref_known(v_x_1716_, 3);
v___x_1728_ = lean_apply_5(v_h__3_1721_, v_key_1725_, v_entry_x3f_1726_, v_children_1727_, v_x_1717_, v_x_1718_);
return v___x_1728_;
}
default: 
{
lean_object* v_key_1729_; lean_object* v_entry_x3f_1730_; lean_object* v_children_1731_; lean_object* v___x_1732_; 
lean_dec(v_h__3_1721_);
lean_dec(v_h__1_1719_);
v_key_1729_ = lean_ctor_get(v_x_1716_, 0);
lean_inc(v_key_1729_);
v_entry_x3f_1730_ = lean_ctor_get(v_x_1716_, 1);
lean_inc(v_entry_x3f_1730_);
v_children_1731_ = lean_ctor_get(v_x_1716_, 2);
lean_inc_ref(v_children_1731_);
lean_dec_ref_known(v_x_1716_, 3);
v___x_1732_ = lean_apply_5(v_h__2_1720_, v_key_1729_, v_entry_x3f_1730_, v_children_1731_, v_x_1717_, v_x_1718_);
return v___x_1732_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_match__1_splitter(lean_object* v_00_u03b1_1733_, lean_object* v_motive_1734_, lean_object* v_x_1735_, lean_object* v_x_1736_, lean_object* v_x_1737_, lean_object* v_h__1_1738_, lean_object* v_h__2_1739_, lean_object* v_h__3_1740_){
_start:
{
switch(lean_obj_tag(v_x_1735_))
{
case 0:
{
lean_object* v_modIdx_1741_; lean_object* v_tree_1742_; lean_object* v___x_1743_; 
lean_dec(v_h__3_1740_);
lean_dec(v_h__2_1739_);
v_modIdx_1741_ = lean_ctor_get(v_x_1735_, 0);
lean_inc(v_modIdx_1741_);
v_tree_1742_ = lean_ctor_get(v_x_1735_, 1);
lean_inc_ref(v_tree_1742_);
lean_dec_ref_known(v_x_1735_, 2);
v___x_1743_ = lean_apply_4(v_h__1_1738_, v_modIdx_1741_, v_tree_1742_, v_x_1736_, v_x_1737_);
return v___x_1743_;
}
case 1:
{
lean_object* v_key_1744_; lean_object* v_entry_x3f_1745_; lean_object* v_children_1746_; lean_object* v___x_1747_; 
lean_dec(v_h__2_1739_);
lean_dec(v_h__1_1738_);
v_key_1744_ = lean_ctor_get(v_x_1735_, 0);
lean_inc(v_key_1744_);
v_entry_x3f_1745_ = lean_ctor_get(v_x_1735_, 1);
lean_inc(v_entry_x3f_1745_);
v_children_1746_ = lean_ctor_get(v_x_1735_, 2);
lean_inc_ref(v_children_1746_);
lean_dec_ref_known(v_x_1735_, 3);
v___x_1747_ = lean_apply_5(v_h__3_1740_, v_key_1744_, v_entry_x3f_1745_, v_children_1746_, v_x_1736_, v_x_1737_);
return v___x_1747_;
}
default: 
{
lean_object* v_key_1748_; lean_object* v_entry_x3f_1749_; lean_object* v_children_1750_; lean_object* v___x_1751_; 
lean_dec(v_h__3_1740_);
lean_dec(v_h__1_1738_);
v_key_1748_ = lean_ctor_get(v_x_1735_, 0);
lean_inc(v_key_1748_);
v_entry_x3f_1749_ = lean_ctor_get(v_x_1735_, 1);
lean_inc(v_entry_x3f_1749_);
v_children_1750_ = lean_ctor_get(v_x_1735_, 2);
lean_inc_ref(v_children_1750_);
lean_dec_ref_known(v_x_1735_, 3);
v___x_1751_ = lean_apply_5(v_h__2_1739_, v_key_1748_, v_entry_x3f_1749_, v_children_1750_, v_x_1736_, v_x_1737_);
return v___x_1751_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux___redArg(lean_object* v_x_1752_, lean_object* v_x_1753_, lean_object* v_x_1754_){
_start:
{
lean_object* v___x_1755_; lean_object* v___x_1756_; 
v___x_1755_ = lean_box(0);
v___x_1756_ = lean_obj_once(&l_Lean_instInhabitedImportedTree___closed__0, &l_Lean_instInhabitedImportedTree___closed__0_once, _init_l_Lean_instInhabitedImportedTree___closed__0);
switch(lean_obj_tag(v_x_1752_))
{
case 0:
{
lean_object* v_modIdx_1757_; lean_object* v_tree_1758_; lean_object* v___x_1760_; uint8_t v_isShared_1761_; uint8_t v_isSharedCheck_1775_; 
v_modIdx_1757_ = lean_ctor_get(v_x_1752_, 0);
v_tree_1758_ = lean_ctor_get(v_x_1752_, 1);
v_isSharedCheck_1775_ = !lean_is_exclusive(v_x_1752_);
if (v_isSharedCheck_1775_ == 0)
{
v___x_1760_ = v_x_1752_;
v_isShared_1761_ = v_isSharedCheck_1775_;
goto v_resetjp_1759_;
}
else
{
lean_inc(v_tree_1758_);
lean_inc(v_modIdx_1757_);
lean_dec(v_x_1752_);
v___x_1760_ = lean_box(0);
v_isShared_1761_ = v_isSharedCheck_1775_;
goto v_resetjp_1759_;
}
v_resetjp_1759_:
{
lean_object* v___x_1762_; 
v___x_1762_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_findAux___redArg(v_tree_1758_, v_x_1753_, v_x_1754_);
lean_dec_ref(v_tree_1758_);
if (lean_obj_tag(v___x_1762_) == 0)
{
lean_object* v___x_1763_; 
lean_del_object(v___x_1760_);
lean_dec(v_modIdx_1757_);
v___x_1763_ = lean_box(0);
return v___x_1763_;
}
else
{
lean_object* v_val_1764_; lean_object* v___x_1766_; uint8_t v_isShared_1767_; uint8_t v_isSharedCheck_1774_; 
v_val_1764_ = lean_ctor_get(v___x_1762_, 0);
v_isSharedCheck_1774_ = !lean_is_exclusive(v___x_1762_);
if (v_isSharedCheck_1774_ == 0)
{
v___x_1766_ = v___x_1762_;
v_isShared_1767_ = v_isSharedCheck_1774_;
goto v_resetjp_1765_;
}
else
{
lean_inc(v_val_1764_);
lean_dec(v___x_1762_);
v___x_1766_ = lean_box(0);
v_isShared_1767_ = v_isSharedCheck_1774_;
goto v_resetjp_1765_;
}
v_resetjp_1765_:
{
lean_object* v___x_1769_; 
if (v_isShared_1761_ == 0)
{
lean_ctor_set(v___x_1760_, 1, v_modIdx_1757_);
lean_ctor_set(v___x_1760_, 0, v_val_1764_);
v___x_1769_ = v___x_1760_;
goto v_reusejp_1768_;
}
else
{
lean_object* v_reuseFailAlloc_1773_; 
v_reuseFailAlloc_1773_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1773_, 0, v_val_1764_);
lean_ctor_set(v_reuseFailAlloc_1773_, 1, v_modIdx_1757_);
v___x_1769_ = v_reuseFailAlloc_1773_;
goto v_reusejp_1768_;
}
v_reusejp_1768_:
{
lean_object* v___x_1771_; 
if (v_isShared_1767_ == 0)
{
lean_ctor_set(v___x_1766_, 0, v___x_1769_);
v___x_1771_ = v___x_1766_;
goto v_reusejp_1770_;
}
else
{
lean_object* v_reuseFailAlloc_1772_; 
v_reuseFailAlloc_1772_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1772_, 0, v___x_1769_);
v___x_1771_ = v_reuseFailAlloc_1772_;
goto v_reusejp_1770_;
}
v_reusejp_1770_:
{
return v___x_1771_;
}
}
}
}
}
}
case 1:
{
lean_object* v_entry_x3f_1776_; lean_object* v_children_1777_; lean_object* v___x_1778_; uint8_t v___x_1779_; 
v_entry_x3f_1776_ = lean_ctor_get(v_x_1752_, 1);
lean_inc(v_entry_x3f_1776_);
v_children_1777_ = lean_ctor_get(v_x_1752_, 2);
lean_inc_ref(v_children_1777_);
lean_dec_ref_known(v_x_1752_, 3);
v___x_1778_ = lean_unsigned_to_nat(0u);
v___x_1779_ = lean_nat_dec_eq(v_x_1754_, v___x_1778_);
if (v___x_1779_ == 0)
{
lean_object* v___x_1780_; lean_object* v___x_1781_; lean_object* v___x_1782_; lean_object* v___x_1783_; 
lean_dec(v_entry_x3f_1776_);
v___x_1780_ = lean_unsigned_to_nat(1u);
v___x_1781_ = lean_nat_sub(v_x_1754_, v___x_1780_);
lean_dec(v_x_1754_);
v___x_1782_ = lean_array_get_borrowed(v___x_1755_, v_x_1753_, v___x_1781_);
v___x_1783_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(v_children_1777_, v___x_1782_);
if (lean_obj_tag(v___x_1783_) == 0)
{
lean_object* v___x_1784_; 
lean_dec(v___x_1781_);
lean_dec_ref(v_children_1777_);
v___x_1784_ = lean_box(0);
return v___x_1784_;
}
else
{
lean_object* v_val_1785_; lean_object* v___x_1786_; 
v_val_1785_ = lean_ctor_get(v___x_1783_, 0);
lean_inc(v_val_1785_);
lean_dec_ref_known(v___x_1783_, 1);
v___x_1786_ = lean_array_get(v___x_1756_, v_children_1777_, v_val_1785_);
lean_dec(v_val_1785_);
lean_dec_ref(v_children_1777_);
v_x_1752_ = v___x_1786_;
v_x_1754_ = v___x_1781_;
goto _start;
}
}
else
{
lean_dec_ref(v_children_1777_);
lean_dec(v_x_1754_);
return v_entry_x3f_1776_;
}
}
default: 
{
lean_object* v_entry_x3f_1788_; lean_object* v_children_1789_; lean_object* v___x_1790_; uint8_t v___x_1791_; 
v_entry_x3f_1788_ = lean_ctor_get(v_x_1752_, 1);
lean_inc(v_entry_x3f_1788_);
v_children_1789_ = lean_ctor_get(v_x_1752_, 2);
lean_inc_ref(v_children_1789_);
lean_dec_ref_known(v_x_1752_, 3);
v___x_1790_ = lean_unsigned_to_nat(0u);
v___x_1791_ = lean_nat_dec_eq(v_x_1754_, v___x_1790_);
if (v___x_1791_ == 0)
{
lean_object* v_cs_1792_; lean_object* v___x_1793_; lean_object* v___x_1794_; lean_object* v___x_1795_; lean_object* v___x_1796_; 
lean_dec(v_entry_x3f_1788_);
v_cs_1792_ = lean_thunk_get_own(v_children_1789_);
lean_dec_ref(v_children_1789_);
v___x_1793_ = lean_unsigned_to_nat(1u);
v___x_1794_ = lean_nat_sub(v_x_1754_, v___x_1793_);
lean_dec(v_x_1754_);
v___x_1795_ = lean_array_get_borrowed(v___x_1755_, v_x_1753_, v___x_1794_);
v___x_1796_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(v_cs_1792_, v___x_1795_);
if (lean_obj_tag(v___x_1796_) == 0)
{
lean_object* v___x_1797_; 
lean_dec(v___x_1794_);
lean_dec(v_cs_1792_);
v___x_1797_ = lean_box(0);
return v___x_1797_;
}
else
{
lean_object* v_val_1798_; lean_object* v___x_1799_; 
v_val_1798_ = lean_ctor_get(v___x_1796_, 0);
lean_inc(v_val_1798_);
lean_dec_ref_known(v___x_1796_, 1);
v___x_1799_ = lean_array_get(v___x_1756_, v_cs_1792_, v_val_1798_);
lean_dec(v_val_1798_);
lean_dec(v_cs_1792_);
v_x_1752_ = v___x_1799_;
v_x_1754_ = v___x_1794_;
goto _start;
}
}
else
{
lean_dec_ref(v_children_1789_);
lean_dec(v_x_1754_);
return v_entry_x3f_1788_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux___redArg___boxed(lean_object* v_x_1801_, lean_object* v_x_1802_, lean_object* v_x_1803_){
_start:
{
lean_object* v_res_1804_; 
v_res_1804_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux___redArg(v_x_1801_, v_x_1802_, v_x_1803_);
lean_dec_ref(v_x_1802_);
return v_res_1804_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux(lean_object* v_00_u03b1_1805_, lean_object* v_x_1806_, lean_object* v_x_1807_, lean_object* v_x_1808_){
_start:
{
lean_object* v___x_1809_; 
v___x_1809_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux___redArg(v_x_1806_, v_x_1807_, v_x_1808_);
return v___x_1809_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux___boxed(lean_object* v_00_u03b1_1810_, lean_object* v_x_1811_, lean_object* v_x_1812_, lean_object* v_x_1813_){
_start:
{
lean_object* v_res_1814_; 
v_res_1814_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux(v_00_u03b1_1810_, v_x_1811_, v_x_1812_, v_x_1813_);
lean_dec_ref(v_x_1812_);
return v_res_1814_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_empty___redArg(){
_start:
{
lean_object* v___x_1816_; 
v___x_1816_ = ((lean_object*)(l_Lean_instInhabitedImportedConsts___redArg___closed__1));
return v___x_1816_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_empty___redArg___boxed(lean_object* v___dummy_1817_){
_start:
{
lean_object* v_res_1818_; 
v_res_1818_ = l_Lean_ImportedConsts_empty___redArg();
return v_res_1818_;
}
}
static lean_object* _init_l_Lean_ImportedConsts_empty___closed__0(void){
_start:
{
lean_object* v___x_1819_; 
v___x_1819_ = l_Lean_ImportedConsts_empty___redArg();
return v___x_1819_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_empty(lean_object* v_00_u03b1_1820_){
_start:
{
lean_object* v___x_1821_; 
v___x_1821_ = lean_obj_once(&l_Lean_ImportedConsts_empty___closed__0, &l_Lean_ImportedConsts_empty___closed__0_once, _init_l_Lean_ImportedConsts_empty___closed__0);
return v___x_1821_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_withCache___redArg(lean_object* v_t_1822_){
_start:
{
lean_object* v___x_1824_; lean_object* v_tree_1825_; lean_object* v___x_1827_; uint8_t v_isShared_1828_; uint8_t v_isSharedCheck_1833_; 
v___x_1824_ = lean_imported_consts_cache_new();
v_tree_1825_ = lean_ctor_get(v_t_1822_, 1);
v_isSharedCheck_1833_ = !lean_is_exclusive(v_t_1822_);
if (v_isSharedCheck_1833_ == 0)
{
lean_object* v_unused_1834_; 
v_unused_1834_ = lean_ctor_get(v_t_1822_, 0);
lean_dec(v_unused_1834_);
v___x_1827_ = v_t_1822_;
v_isShared_1828_ = v_isSharedCheck_1833_;
goto v_resetjp_1826_;
}
else
{
lean_inc(v_tree_1825_);
lean_dec(v_t_1822_);
v___x_1827_ = lean_box(0);
v_isShared_1828_ = v_isSharedCheck_1833_;
goto v_resetjp_1826_;
}
v_resetjp_1826_:
{
lean_object* v___x_1829_; lean_object* v___x_1831_; 
v___x_1829_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1829_, 0, v___x_1824_);
if (v_isShared_1828_ == 0)
{
lean_ctor_set(v___x_1827_, 0, v___x_1829_);
v___x_1831_ = v___x_1827_;
goto v_reusejp_1830_;
}
else
{
lean_object* v_reuseFailAlloc_1832_; 
v_reuseFailAlloc_1832_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1832_, 0, v___x_1829_);
lean_ctor_set(v_reuseFailAlloc_1832_, 1, v_tree_1825_);
v___x_1831_ = v_reuseFailAlloc_1832_;
goto v_reusejp_1830_;
}
v_reusejp_1830_:
{
return v___x_1831_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_withCache___redArg___boxed(lean_object* v_t_1835_, lean_object* v_a_1836_){
_start:
{
lean_object* v_res_1837_; 
v_res_1837_ = l_Lean_ImportedConsts_withCache___redArg(v_t_1835_);
return v_res_1837_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_withCache(lean_object* v_00_u03b1_1838_, lean_object* v_t_1839_){
_start:
{
lean_object* v___x_1841_; 
v___x_1841_ = l_Lean_ImportedConsts_withCache___redArg(v_t_1839_);
return v___x_1841_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_withCache___boxed(lean_object* v_00_u03b1_1842_, lean_object* v_t_1843_, lean_object* v_a_1844_){
_start:
{
lean_object* v_res_1845_; 
v_res_1845_ = l_Lean_ImportedConsts_withCache(v_00_u03b1_1842_, v_t_1843_);
return v_res_1845_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findEntry_x3f___redArg(lean_object* v_t_1846_, lean_object* v_n_1847_){
_start:
{
lean_object* v_tree_1848_; lean_object* v___x_1849_; lean_object* v___x_1850_; lean_object* v_path_1851_; lean_object* v___x_1852_; lean_object* v___x_1853_; 
v_tree_1848_ = lean_ctor_get(v_t_1846_, 1);
lean_inc_ref(v_tree_1848_);
lean_dec_ref(v_t_1846_);
v___x_1849_ = lean_unsigned_to_nat(8u);
v___x_1850_ = lean_mk_empty_array_with_capacity(v___x_1849_);
v_path_1851_ = l___private_Lean_ConstTrie_0__Lean_prefixesOf(v_n_1847_, v___x_1850_);
v___x_1852_ = lean_array_get_size(v_path_1851_);
v___x_1853_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux___redArg(v_tree_1848_, v_path_1851_, v___x_1852_);
lean_dec_ref(v_path_1851_);
return v___x_1853_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findEntry_x3f(lean_object* v_00_u03b1_1854_, lean_object* v_t_1855_, lean_object* v_n_1856_){
_start:
{
lean_object* v___x_1857_; 
v___x_1857_ = l_Lean_ImportedConsts_findEntry_x3f___redArg(v_t_1855_, v_n_1856_);
return v___x_1857_;
}
}
LEAN_EXPORT lean_object* lean_imported_extra_consts_find_entry_core(lean_object* v_t_1858_, lean_object* v_n_1859_){
_start:
{
lean_object* v___x_1860_; 
v___x_1860_ = l_Lean_ImportedConsts_findEntry_x3f___redArg(v_t_1858_, v_n_1859_);
return v___x_1860_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_findExtraEntryCachedImpl___boxed(lean_object* v_cache_x3f_1864_, lean_object* v_t_1865_, lean_object* v_n_1866_){
_start:
{
lean_object* v_res_1867_; 
v_res_1867_ = lean_imported_extra_consts_find_entry_cached(v_cache_x3f_1864_, v_t_1865_, v_n_1866_);
lean_dec(v_n_1866_);
lean_dec_ref(v_t_1865_);
lean_dec(v_cache_x3f_1864_);
return v_res_1867_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findExtraEntryCached_x3f(lean_object* v_t_1868_, lean_object* v_n_1869_){
_start:
{
lean_object* v_cache_x3f_1870_; lean_object* v___x_1871_; 
v_cache_x3f_1870_ = lean_ctor_get(v_t_1868_, 0);
v___x_1871_ = lean_imported_extra_consts_find_entry_cached(v_cache_x3f_1870_, v_t_1868_, v_n_1869_);
return v___x_1871_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findExtraEntryCached_x3f___boxed(lean_object* v_t_1872_, lean_object* v_n_1873_){
_start:
{
lean_object* v_res_1874_; 
v_res_1874_ = l_Lean_ImportedConsts_findExtraEntryCached_x3f(v_t_1872_, v_n_1873_);
lean_dec(v_n_1873_);
lean_dec_ref(v_t_1872_);
return v_res_1874_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_findExtraModIdxCachedImpl___boxed(lean_object* v_cache_x3f_1878_, lean_object* v_t_1879_, lean_object* v_n_1880_){
_start:
{
lean_object* v_res_1881_; 
v_res_1881_ = lean_imported_extra_consts_find_mod_idx_cached(v_cache_x3f_1878_, v_t_1879_, v_n_1880_);
lean_dec(v_n_1880_);
lean_dec_ref(v_t_1879_);
lean_dec(v_cache_x3f_1878_);
return v_res_1881_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findExtraModIdxCached_x3f(lean_object* v_t_1882_, lean_object* v_n_1883_){
_start:
{
lean_object* v_cache_x3f_1884_; lean_object* v___x_1885_; lean_object* v_zero_1886_; uint8_t v_isZero_1887_; 
v_cache_x3f_1884_ = lean_ctor_get(v_t_1882_, 0);
v___x_1885_ = lean_imported_extra_consts_find_mod_idx_cached(v_cache_x3f_1884_, v_t_1882_, v_n_1883_);
v_zero_1886_ = lean_unsigned_to_nat(0u);
v_isZero_1887_ = lean_nat_dec_eq(v___x_1885_, v_zero_1886_);
if (v_isZero_1887_ == 1)
{
lean_object* v___x_1888_; 
lean_dec(v___x_1885_);
v___x_1888_ = lean_box(0);
return v___x_1888_;
}
else
{
lean_object* v_one_1889_; lean_object* v_n_1890_; lean_object* v___x_1891_; 
v_one_1889_ = lean_unsigned_to_nat(1u);
v_n_1890_ = lean_nat_sub(v___x_1885_, v_one_1889_);
lean_dec(v___x_1885_);
v___x_1891_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1891_, 0, v_n_1890_);
return v___x_1891_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findExtraModIdxCached_x3f___boxed(lean_object* v_t_1892_, lean_object* v_n_1893_){
_start:
{
lean_object* v_res_1894_; 
v_res_1894_ = l_Lean_ImportedConsts_findExtraModIdxCached_x3f(v_t_1892_, v_n_1893_);
lean_dec(v_n_1893_);
lean_dec_ref(v_t_1892_);
return v_res_1894_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_find_x3f___redArg(lean_object* v_t_1895_, lean_object* v_n_1896_){
_start:
{
lean_object* v_tree_1897_; lean_object* v___x_1898_; lean_object* v___x_1899_; lean_object* v_path_1900_; lean_object* v___x_1901_; lean_object* v___x_1902_; 
v_tree_1897_ = lean_ctor_get(v_t_1895_, 1);
lean_inc_ref(v_tree_1897_);
lean_dec_ref(v_t_1895_);
v___x_1898_ = lean_unsigned_to_nat(8u);
v___x_1899_ = lean_mk_empty_array_with_capacity(v___x_1898_);
v_path_1900_ = l___private_Lean_ConstTrie_0__Lean_prefixesOf(v_n_1896_, v___x_1899_);
v___x_1901_ = lean_array_get_size(v_path_1900_);
v___x_1902_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux___redArg(v_tree_1897_, v_path_1900_, v___x_1901_);
lean_dec_ref(v_path_1900_);
return v___x_1902_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_find_x3f(lean_object* v_00_u03b1_1903_, lean_object* v_t_1904_, lean_object* v_n_1905_){
_start:
{
lean_object* v___x_1906_; 
v___x_1906_ = l_Lean_ImportedConsts_find_x3f___redArg(v_t_1904_, v_n_1905_);
return v___x_1906_;
}
}
static lean_object* _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0(void){
_start:
{
lean_object* v___x_1907_; lean_object* v___x_1908_; lean_object* v___x_1909_; 
v___x_1907_ = lean_obj_once(&l_Lean_instInhabitedConstTrie___closed__0, &l_Lean_instInhabitedConstTrie___closed__0_once, _init_l_Lean_instInhabitedConstTrie___closed__0);
v___x_1908_ = lean_unsigned_to_nat(0u);
v___x_1909_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1909_, 0, v___x_1908_);
lean_ctor_set(v___x_1909_, 1, v___x_1907_);
return v___x_1909_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg(lean_object* v_single_1910_, lean_object* v_multi_1911_, lean_object* v_groups_1912_, lean_object* v_k_1913_, lean_object* v_s_1914_){
_start:
{
lean_object* v___x_1915_; uint8_t v___x_1916_; 
v___x_1915_ = lean_array_get_size(v_groups_1912_);
v___x_1916_ = lean_nat_dec_lt(v_k_1913_, v___x_1915_);
if (v___x_1916_ == 0)
{
lean_dec(v_k_1913_);
lean_dec(v_multi_1911_);
lean_dec(v_single_1910_);
return v_s_1914_;
}
else
{
lean_object* v_g_1917_; lean_object* v___x_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; uint8_t v___x_1921_; 
v_g_1917_ = lean_array_fget_borrowed(v_groups_1912_, v_k_1913_);
v___x_1918_ = lean_unsigned_to_nat(1u);
v___x_1919_ = lean_nat_add(v_k_1913_, v___x_1918_);
lean_dec(v_k_1913_);
v___x_1920_ = lean_array_get_size(v_g_1917_);
v___x_1921_ = lean_nat_dec_eq(v___x_1920_, v___x_1918_);
if (v___x_1921_ == 0)
{
lean_object* v___x_1922_; 
lean_inc(v_multi_1911_);
lean_inc(v_g_1917_);
v___x_1922_ = lean_apply_4(v_multi_1911_, v_s_1914_, v_g_1917_, lean_box(0), lean_box(0));
v_k_1913_ = v___x_1919_;
v_s_1914_ = v___x_1922_;
goto _start;
}
else
{
lean_object* v___x_1924_; lean_object* v___x_1925_; lean_object* v___x_1926_; lean_object* v_fst_1927_; lean_object* v_snd_1928_; lean_object* v___x_1929_; 
v___x_1924_ = lean_unsigned_to_nat(0u);
v___x_1925_ = lean_obj_once(&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0, &l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0_once, _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0);
v___x_1926_ = lean_array_get_borrowed(v___x_1925_, v_g_1917_, v___x_1924_);
v_fst_1927_ = lean_ctor_get(v___x_1926_, 0);
v_snd_1928_ = lean_ctor_get(v___x_1926_, 1);
lean_inc(v_single_1910_);
lean_inc(v_snd_1928_);
lean_inc(v_fst_1927_);
v___x_1929_ = lean_apply_3(v_single_1910_, v_s_1914_, v_fst_1927_, v_snd_1928_);
v_k_1913_ = v___x_1919_;
v_s_1914_ = v___x_1929_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___boxed(lean_object* v_single_1931_, lean_object* v_multi_1932_, lean_object* v_groups_1933_, lean_object* v_k_1934_, lean_object* v_s_1935_){
_start:
{
lean_object* v_res_1936_; 
v_res_1936_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg(v_single_1931_, v_multi_1932_, v_groups_1933_, v_k_1934_, v_s_1935_);
lean_dec_ref(v_groups_1933_);
return v_res_1936_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush(lean_object* v_00_u03b1_1937_, lean_object* v_00_u03c3_1938_, lean_object* v_cands_1939_, lean_object* v_single_1940_, lean_object* v_multi_1941_, lean_object* v_groups_1942_, lean_object* v_hgroups_1943_, lean_object* v_k_1944_, lean_object* v_s_1945_){
_start:
{
lean_object* v___x_1946_; 
v___x_1946_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg(v_single_1940_, v_multi_1941_, v_groups_1942_, v_k_1944_, v_s_1945_);
return v___x_1946_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___boxed(lean_object* v_00_u03b1_1947_, lean_object* v_00_u03c3_1948_, lean_object* v_cands_1949_, lean_object* v_single_1950_, lean_object* v_multi_1951_, lean_object* v_groups_1952_, lean_object* v_hgroups_1953_, lean_object* v_k_1954_, lean_object* v_s_1955_){
_start:
{
lean_object* v_res_1956_; 
v_res_1956_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush(v_00_u03b1_1947_, v_00_u03c3_1948_, v_cands_1949_, v_single_1950_, v_multi_1951_, v_groups_1952_, v_hgroups_1953_, v_k_1954_, v_s_1955_);
lean_dec_ref(v_groups_1952_);
lean_dec_ref(v_cands_1949_);
return v_res_1956_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___redArg(uint64_t v___x_1957_, uint64_t v_hash_u2080_1958_, lean_object* v_c_1959_, lean_object* v_as_1960_, lean_object* v_j_1961_){
_start:
{
uint8_t v___y_1967_; lean_object* v___x_1969_; uint8_t v___x_1970_; 
v___x_1969_ = lean_array_get_size(v_as_1960_);
v___x_1970_ = lean_nat_dec_lt(v_j_1961_, v___x_1969_);
if (v___x_1970_ == 0)
{
lean_object* v___x_1971_; 
lean_dec(v_j_1961_);
v___x_1971_ = lean_box(0);
return v___x_1971_;
}
else
{
lean_object* v___x_1972_; lean_object* v___x_1973_; lean_object* v___x_1974_; lean_object* v___x_1975_; lean_object* v_snd_1976_; uint8_t v___x_1977_; lean_object* v___y_1979_; lean_object* v___y_1980_; lean_object* v___y_1988_; lean_object* v_key_1990_; 
v___x_1972_ = lean_unsigned_to_nat(0u);
v___x_1973_ = lean_obj_once(&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0, &l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0_once, _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0);
v___x_1974_ = lean_array_fget_borrowed(v_as_1960_, v_j_1961_);
v___x_1975_ = lean_array_get_borrowed(v___x_1973_, v___x_1974_, v___x_1972_);
v_snd_1976_ = lean_ctor_get(v___x_1975_, 1);
v___x_1977_ = lean_uint64_dec_eq(v___x_1957_, v_hash_u2080_1958_);
v_key_1990_ = lean_ctor_get(v_snd_1976_, 0);
v___y_1988_ = v_key_1990_;
goto v___jp_1987_;
v___jp_1978_:
{
switch(lean_obj_tag(v___y_1979_))
{
case 0:
{
if (lean_obj_tag(v___y_1980_) == 0)
{
v___y_1967_ = v___x_1977_;
goto v___jp_1966_;
}
else
{
goto v___jp_1962_;
}
}
case 1:
{
if (lean_obj_tag(v___y_1980_) == 1)
{
lean_object* v_str_1981_; lean_object* v_str_1982_; uint8_t v___x_1983_; 
v_str_1981_ = lean_ctor_get(v___y_1979_, 1);
v_str_1982_ = lean_ctor_get(v___y_1980_, 1);
v___x_1983_ = lean_string_dec_eq(v_str_1981_, v_str_1982_);
v___y_1967_ = v___x_1983_;
goto v___jp_1966_;
}
else
{
goto v___jp_1962_;
}
}
default: 
{
if (lean_obj_tag(v___y_1980_) == 2)
{
lean_object* v_i_1984_; lean_object* v_i_1985_; uint8_t v___x_1986_; 
v_i_1984_ = lean_ctor_get(v___y_1979_, 1);
v_i_1985_ = lean_ctor_get(v___y_1980_, 1);
v___x_1986_ = lean_nat_dec_eq(v_i_1984_, v_i_1985_);
v___y_1967_ = v___x_1986_;
goto v___jp_1966_;
}
else
{
goto v___jp_1962_;
}
}
}
}
v___jp_1987_:
{
lean_object* v_key_1989_; 
v_key_1989_ = lean_ctor_get(v_c_1959_, 0);
v___y_1979_ = v___y_1988_;
v___y_1980_ = v_key_1989_;
goto v___jp_1978_;
}
}
v___jp_1962_:
{
lean_object* v___x_1963_; lean_object* v___x_1964_; 
v___x_1963_ = lean_unsigned_to_nat(1u);
v___x_1964_ = lean_nat_add(v_j_1961_, v___x_1963_);
lean_dec(v_j_1961_);
v_j_1961_ = v___x_1964_;
goto _start;
}
v___jp_1966_:
{
if (v___y_1967_ == 0)
{
goto v___jp_1962_;
}
else
{
lean_object* v___x_1968_; 
v___x_1968_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1968_, 0, v_j_1961_);
return v___x_1968_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___redArg___boxed(lean_object* v___x_1991_, lean_object* v_hash_u2080_1992_, lean_object* v_c_1993_, lean_object* v_as_1994_, lean_object* v_j_1995_){
_start:
{
uint64_t v___x_486__boxed_1996_; uint64_t v_hash_u2080_boxed_1997_; lean_object* v_res_1998_; 
v___x_486__boxed_1996_ = lean_unbox_uint64(v___x_1991_);
lean_dec_ref(v___x_1991_);
v_hash_u2080_boxed_1997_ = lean_unbox_uint64(v_hash_u2080_1992_);
lean_dec_ref(v_hash_u2080_1992_);
v_res_1998_ = l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___redArg(v___x_486__boxed_1996_, v_hash_u2080_boxed_1997_, v_c_1993_, v_as_1994_, v_j_1995_);
lean_dec_ref(v_as_1994_);
lean_dec_ref(v_c_1993_);
return v_res_1998_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(lean_object* v_sorted_1999_, uint64_t v_hash_u2080_2000_, lean_object* v_idx_2001_, lean_object* v_groups_2002_){
_start:
{
lean_object* v_val_2004_; lean_object* v___x_2008_; uint8_t v___x_2009_; 
v___x_2008_ = lean_array_get_size(v_sorted_1999_);
v___x_2009_ = lean_nat_dec_lt(v_idx_2001_, v___x_2008_);
if (v___x_2009_ == 0)
{
lean_object* v___x_2010_; 
v___x_2010_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2010_, 0, v_groups_2002_);
lean_ctor_set(v___x_2010_, 1, v_idx_2001_);
return v___x_2010_;
}
else
{
lean_object* v___x_2011_; uint64_t v_hash_2012_; lean_object* v_idx_2013_; lean_object* v_c_2014_; uint8_t v___x_2015_; 
v___x_2011_ = lean_array_fget_borrowed(v_sorted_1999_, v_idx_2001_);
v_hash_2012_ = lean_ctor_get_uint64(v___x_2011_, sizeof(void*)*2);
v_idx_2013_ = lean_ctor_get(v___x_2011_, 0);
v_c_2014_ = lean_ctor_get(v___x_2011_, 1);
v___x_2015_ = lean_uint64_dec_eq(v_hash_2012_, v_hash_u2080_2000_);
if (v___x_2015_ == 0)
{
lean_object* v___x_2016_; 
v___x_2016_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2016_, 0, v_groups_2002_);
lean_ctor_set(v___x_2016_, 1, v_idx_2001_);
return v___x_2016_;
}
else
{
lean_object* v___x_2017_; lean_object* v___x_2018_; 
v___x_2017_ = lean_unsigned_to_nat(0u);
v___x_2018_ = l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___redArg(v_hash_2012_, v_hash_u2080_2000_, v_c_2014_, v_groups_2002_, v___x_2017_);
if (lean_obj_tag(v___x_2018_) == 0)
{
lean_object* v___x_2019_; lean_object* v___x_2020_; lean_object* v___x_2021_; lean_object* v___x_2022_; lean_object* v___x_2023_; 
lean_inc_ref(v_c_2014_);
lean_inc(v_idx_2013_);
v___x_2019_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2019_, 0, v_idx_2013_);
lean_ctor_set(v___x_2019_, 1, v_c_2014_);
v___x_2020_ = lean_unsigned_to_nat(1u);
v___x_2021_ = lean_mk_empty_array_with_capacity(v___x_2020_);
v___x_2022_ = lean_array_push(v___x_2021_, v___x_2019_);
v___x_2023_ = lean_array_push(v_groups_2002_, v___x_2022_);
v_val_2004_ = v___x_2023_;
goto v___jp_2003_;
}
else
{
lean_object* v_val_2024_; lean_object* v___x_2025_; uint8_t v___x_2026_; 
v_val_2024_ = lean_ctor_get(v___x_2018_, 0);
lean_inc(v_val_2024_);
lean_dec_ref_known(v___x_2018_, 1);
v___x_2025_ = lean_array_get_size(v_groups_2002_);
v___x_2026_ = lean_nat_dec_lt(v_val_2024_, v___x_2025_);
if (v___x_2026_ == 0)
{
lean_dec(v_val_2024_);
v_val_2004_ = v_groups_2002_;
goto v___jp_2003_;
}
else
{
lean_object* v_v_2027_; lean_object* v___x_2028_; lean_object* v_xs_x27_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; lean_object* v___x_2032_; 
v_v_2027_ = lean_array_fget(v_groups_2002_, v_val_2024_);
v___x_2028_ = lean_box(0);
v_xs_x27_2029_ = lean_array_fset(v_groups_2002_, v_val_2024_, v___x_2028_);
lean_inc_ref(v_c_2014_);
lean_inc(v_idx_2013_);
v___x_2030_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2030_, 0, v_idx_2013_);
lean_ctor_set(v___x_2030_, 1, v_c_2014_);
v___x_2031_ = lean_array_push(v_v_2027_, v___x_2030_);
v___x_2032_ = lean_array_fset(v_xs_x27_2029_, v_val_2024_, v___x_2031_);
lean_dec(v_val_2024_);
v_val_2004_ = v___x_2032_;
goto v___jp_2003_;
}
}
}
}
v___jp_2003_:
{
lean_object* v___x_2005_; lean_object* v___x_2006_; 
v___x_2005_ = lean_unsigned_to_nat(1u);
v___x_2006_ = lean_nat_add(v_idx_2001_, v___x_2005_);
lean_dec(v_idx_2001_);
v_idx_2001_ = v___x_2006_;
v_groups_2002_ = v_val_2004_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg___boxed(lean_object* v_sorted_2033_, lean_object* v_hash_u2080_2034_, lean_object* v_idx_2035_, lean_object* v_groups_2036_){
_start:
{
uint64_t v_hash_u2080_boxed_2037_; lean_object* v_res_2038_; 
v_hash_u2080_boxed_2037_ = lean_unbox_uint64(v_hash_u2080_2034_);
lean_dec_ref(v_hash_u2080_2034_);
v_res_2038_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(v_sorted_2033_, v_hash_u2080_boxed_2037_, v_idx_2035_, v_groups_2036_);
lean_dec_ref(v_sorted_2033_);
return v_res_2038_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather(lean_object* v_00_u03b1_2039_, lean_object* v_cands_2040_, lean_object* v_sorted_2041_, uint64_t v_hash_u2080_2042_, lean_object* v_idx_2043_, lean_object* v_groups_2044_, lean_object* v_hgroups_2045_){
_start:
{
lean_object* v___x_2046_; 
v___x_2046_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(v_sorted_2041_, v_hash_u2080_2042_, v_idx_2043_, v_groups_2044_);
return v___x_2046_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___boxed(lean_object* v_00_u03b1_2047_, lean_object* v_cands_2048_, lean_object* v_sorted_2049_, lean_object* v_hash_u2080_2050_, lean_object* v_idx_2051_, lean_object* v_groups_2052_, lean_object* v_hgroups_2053_){
_start:
{
uint64_t v_hash_u2080_boxed_2054_; lean_object* v_res_2055_; 
v_hash_u2080_boxed_2054_ = lean_unbox_uint64(v_hash_u2080_2050_);
lean_dec_ref(v_hash_u2080_2050_);
v_res_2055_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather(v_00_u03b1_2047_, v_cands_2048_, v_sorted_2049_, v_hash_u2080_boxed_2054_, v_idx_2051_, v_groups_2052_, v_hgroups_2053_);
lean_dec_ref(v_sorted_2049_);
lean_dec_ref(v_cands_2048_);
return v_res_2055_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0(lean_object* v_00_u03b1_2056_, uint64_t v___x_2057_, uint64_t v_hash_u2080_2058_, lean_object* v_c_2059_, lean_object* v_as_2060_, lean_object* v_j_2061_){
_start:
{
lean_object* v___x_2062_; 
v___x_2062_ = l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___redArg(v___x_2057_, v_hash_u2080_2058_, v_c_2059_, v_as_2060_, v_j_2061_);
return v___x_2062_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___boxed(lean_object* v_00_u03b1_2063_, lean_object* v___x_2064_, lean_object* v_hash_u2080_2065_, lean_object* v_c_2066_, lean_object* v_as_2067_, lean_object* v_j_2068_){
_start:
{
uint64_t v___x_615__boxed_2069_; uint64_t v_hash_u2080_boxed_2070_; lean_object* v_res_2071_; 
v___x_615__boxed_2069_ = lean_unbox_uint64(v___x_2064_);
lean_dec_ref(v___x_2064_);
v_hash_u2080_boxed_2070_ = lean_unbox_uint64(v_hash_u2080_2065_);
lean_dec_ref(v_hash_u2080_2065_);
v_res_2071_ = l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0(v_00_u03b1_2063_, v___x_615__boxed_2069_, v_hash_u2080_boxed_2070_, v_c_2066_, v_as_2067_, v_j_2068_);
lean_dec_ref(v_as_2067_);
lean_dec_ref(v_c_2066_);
return v_res_2071_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(lean_object* v_single_2072_, lean_object* v_multi_2073_, lean_object* v_sorted_2074_, lean_object* v_idx_2075_, lean_object* v_s_2076_){
_start:
{
lean_object* v___x_2077_; uint8_t v___x_2078_; 
v___x_2077_ = lean_array_get_size(v_sorted_2074_);
v___x_2078_ = lean_nat_dec_lt(v_idx_2075_, v___x_2077_);
if (v___x_2078_ == 0)
{
lean_dec(v_idx_2075_);
lean_dec(v_multi_2073_);
lean_dec(v_single_2072_);
return v_s_2076_;
}
else
{
lean_object* v___x_2079_; uint64_t v_hash_2080_; lean_object* v_idx_2081_; lean_object* v_c_2082_; lean_object* v___x_2083_; lean_object* v_idx_2084_; uint8_t v___x_2085_; 
v___x_2079_ = lean_array_fget_borrowed(v_sorted_2074_, v_idx_2075_);
v_hash_2080_ = lean_ctor_get_uint64(v___x_2079_, sizeof(void*)*2);
v_idx_2081_ = lean_ctor_get(v___x_2079_, 0);
v_c_2082_ = lean_ctor_get(v___x_2079_, 1);
v___x_2083_ = lean_unsigned_to_nat(1u);
v_idx_2084_ = lean_nat_add(v_idx_2075_, v___x_2083_);
lean_dec(v_idx_2075_);
v___x_2085_ = lean_nat_dec_lt(v_idx_2084_, v___x_2077_);
if (v___x_2085_ == 0)
{
lean_object* v___x_2086_; 
lean_inc(v_single_2072_);
lean_inc_ref(v_c_2082_);
lean_inc(v_idx_2081_);
v___x_2086_ = lean_apply_3(v_single_2072_, v_s_2076_, v_idx_2081_, v_c_2082_);
v_idx_2075_ = v_idx_2084_;
v_s_2076_ = v___x_2086_;
goto _start;
}
else
{
lean_object* v___x_2088_; uint64_t v_hash_2089_; uint8_t v___x_2090_; 
v___x_2088_ = lean_array_fget_borrowed(v_sorted_2074_, v_idx_2084_);
v_hash_2089_ = lean_ctor_get_uint64(v___x_2088_, sizeof(void*)*2);
v___x_2090_ = lean_uint64_dec_eq(v_hash_2089_, v_hash_2080_);
if (v___x_2090_ == 0)
{
lean_object* v___x_2091_; 
lean_inc(v_single_2072_);
lean_inc_ref(v_c_2082_);
lean_inc(v_idx_2081_);
v___x_2091_ = lean_apply_3(v_single_2072_, v_s_2076_, v_idx_2081_, v_c_2082_);
v_idx_2075_ = v_idx_2084_;
v_s_2076_ = v___x_2091_;
goto _start;
}
else
{
lean_object* v___x_2093_; lean_object* v___x_2094_; lean_object* v___x_2095_; lean_object* v___x_2096_; lean_object* v_val_2097_; lean_object* v_fst_2098_; lean_object* v_snd_2099_; lean_object* v___x_2100_; lean_object* v___x_2101_; 
lean_inc_ref(v_c_2082_);
lean_inc(v_idx_2081_);
v___x_2093_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2093_, 0, v_idx_2081_);
lean_ctor_set(v___x_2093_, 1, v_c_2082_);
v___x_2094_ = lean_mk_empty_array_with_capacity(v___x_2083_);
lean_inc_ref(v___x_2094_);
v___x_2095_ = lean_array_push(v___x_2094_, v___x_2093_);
v___x_2096_ = lean_array_push(v___x_2094_, v___x_2095_);
v_val_2097_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(v_sorted_2074_, v_hash_2080_, v_idx_2084_, v___x_2096_);
v_fst_2098_ = lean_ctor_get(v_val_2097_, 0);
lean_inc(v_fst_2098_);
v_snd_2099_ = lean_ctor_get(v_val_2097_, 1);
lean_inc(v_snd_2099_);
lean_dec_ref(v_val_2097_);
v___x_2100_ = lean_unsigned_to_nat(0u);
lean_inc(v_multi_2073_);
lean_inc(v_single_2072_);
v___x_2101_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg(v_single_2072_, v_multi_2073_, v_fst_2098_, v___x_2100_, v_s_2076_);
lean_dec(v_fst_2098_);
v_idx_2075_ = v_snd_2099_;
v_s_2076_ = v___x_2101_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg___boxed(lean_object* v_single_2103_, lean_object* v_multi_2104_, lean_object* v_sorted_2105_, lean_object* v_idx_2106_, lean_object* v_s_2107_){
_start:
{
lean_object* v_res_2108_; 
v_res_2108_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2103_, v_multi_2104_, v_sorted_2105_, v_idx_2106_, v_s_2107_);
lean_dec_ref(v_sorted_2105_);
return v_res_2108_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go(lean_object* v_00_u03b1_2109_, lean_object* v_00_u03c3_2110_, lean_object* v_cands_2111_, lean_object* v_single_2112_, lean_object* v_multi_2113_, lean_object* v_sorted_2114_, lean_object* v_idx_2115_, lean_object* v_s_2116_){
_start:
{
lean_object* v___x_2117_; 
v___x_2117_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2112_, v_multi_2113_, v_sorted_2114_, v_idx_2115_, v_s_2116_);
return v___x_2117_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___boxed(lean_object* v_00_u03b1_2118_, lean_object* v_00_u03c3_2119_, lean_object* v_cands_2120_, lean_object* v_single_2121_, lean_object* v_multi_2122_, lean_object* v_sorted_2123_, lean_object* v_idx_2124_, lean_object* v_s_2125_){
_start:
{
lean_object* v_res_2126_; 
v_res_2126_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go(v_00_u03b1_2118_, v_00_u03c3_2119_, v_cands_2120_, v_single_2121_, v_multi_2122_, v_sorted_2123_, v_idx_2124_, v_s_2125_);
lean_dec_ref(v_sorted_2123_);
lean_dec_ref(v_cands_2120_);
return v_res_2126_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__0(lean_object* v_a_2127_, lean_object* v_x_2128_, lean_object* v___y_2129_){
_start:
{
lean_object* v___y_2131_; lean_object* v_snd_2135_; 
v_snd_2135_ = lean_ctor_get(v_a_2127_, 1);
switch(lean_obj_tag(v_snd_2135_))
{
case 0:
{
lean_object* v___x_2136_; 
v___x_2136_ = ((lean_object*)(l_Lean_instInhabitedConstTrie___redArg___closed__0));
v___y_2131_ = v___x_2136_;
goto v___jp_2130_;
}
case 1:
{
lean_object* v_children_2137_; 
v_children_2137_ = lean_ctor_get(v_snd_2135_, 1);
v___y_2131_ = v_children_2137_;
goto v___jp_2130_;
}
default: 
{
lean_object* v_children_2138_; 
v_children_2138_ = lean_ctor_get(v_snd_2135_, 2);
v___y_2131_ = v_children_2138_;
goto v___jp_2130_;
}
}
v___jp_2130_:
{
lean_object* v___x_2132_; lean_object* v___x_2133_; lean_object* v___x_2134_; 
v___x_2132_ = lean_array_get_size(v___y_2131_);
v___x_2133_ = lean_nat_add(v___y_2129_, v___x_2132_);
v___x_2134_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2134_, 0, v___x_2133_);
return v___x_2134_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__0___boxed(lean_object* v_a_2139_, lean_object* v_x_2140_, lean_object* v___y_2141_){
_start:
{
lean_object* v_res_2142_; 
v_res_2142_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__0(v_a_2139_, v_x_2140_, v___y_2141_);
lean_dec(v___y_2141_);
lean_dec_ref(v_a_2139_);
return v_res_2142_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__1(lean_object* v_fst_2143_, lean_object* v_c_2144_, lean_object* v_h_x27_2145_, lean_object* v_____s_2146_){
_start:
{
uint64_t v___y_2148_; lean_object* v___y_2153_; lean_object* v_key_2156_; 
v_key_2156_ = lean_ctor_get(v_c_2144_, 0);
lean_inc(v_key_2156_);
v___y_2153_ = v_key_2156_;
goto v___jp_2152_;
v___jp_2147_:
{
lean_object* v___x_2149_; lean_object* v___x_2150_; lean_object* v___x_2151_; 
v___x_2149_ = lean_alloc_ctor(0, 2, 8);
lean_ctor_set(v___x_2149_, 0, v_fst_2143_);
lean_ctor_set(v___x_2149_, 1, v_c_2144_);
lean_ctor_set_uint64(v___x_2149_, sizeof(void*)*2, v___y_2148_);
v___x_2150_ = lean_array_push(v_____s_2146_, v___x_2149_);
v___x_2151_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2151_, 0, v___x_2150_);
return v___x_2151_;
}
v___jp_2152_:
{
if (lean_obj_tag(v___y_2153_) == 0)
{
uint64_t v___x_2154_; 
v___x_2154_ = 1723ULL;
v___y_2148_ = v___x_2154_;
goto v___jp_2147_;
}
else
{
uint64_t v_hash_2155_; 
v_hash_2155_ = lean_ctor_get_uint64(v___y_2153_, sizeof(void*)*2);
lean_dec(v___y_2153_);
v___y_2148_ = v_hash_2155_;
goto v___jp_2147_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__2(lean_object* v___x_2157_, lean_object* v_p_2158_, lean_object* v_h_2159_, lean_object* v_____s_2160_){
_start:
{
lean_object* v_fst_2161_; lean_object* v_snd_2162_; lean_object* v___f_2163_; lean_object* v___y_2165_; 
v_fst_2161_ = lean_ctor_get(v_p_2158_, 0);
lean_inc(v_fst_2161_);
v_snd_2162_ = lean_ctor_get(v_p_2158_, 1);
lean_inc(v_snd_2162_);
lean_dec_ref(v_p_2158_);
v___f_2163_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__1), 4, 1);
lean_closure_set(v___f_2163_, 0, v_fst_2161_);
switch(lean_obj_tag(v_snd_2162_))
{
case 0:
{
lean_object* v___x_2170_; 
lean_dec_ref_known(v_snd_2162_, 2);
v___x_2170_ = ((lean_object*)(l_Lean_instInhabitedConstTrie___redArg___closed__0));
v___y_2165_ = v___x_2170_;
goto v___jp_2164_;
}
case 1:
{
lean_object* v_children_2171_; 
v_children_2171_ = lean_ctor_get(v_snd_2162_, 1);
lean_inc_ref(v_children_2171_);
lean_dec_ref_known(v_snd_2162_, 2);
v___y_2165_ = v_children_2171_;
goto v___jp_2164_;
}
default: 
{
lean_object* v_children_2172_; 
v_children_2172_ = lean_ctor_get(v_snd_2162_, 2);
lean_inc_ref(v_children_2172_);
lean_dec_ref_known(v_snd_2162_, 3);
v___y_2165_ = v_children_2172_;
goto v___jp_2164_;
}
}
v___jp_2164_:
{
size_t v_sz_2166_; size_t v___x_2167_; lean_object* v___x_2168_; lean_object* v___x_2169_; 
v_sz_2166_ = lean_array_size(v___y_2165_);
v___x_2167_ = ((size_t)0ULL);
v___x_2168_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2157_, v___y_2165_, v___f_2163_, v_sz_2166_, v___x_2167_, v_____s_2160_);
v___x_2169_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2169_, 0, v___x_2168_);
return v___x_2169_;
}
}
}
LEAN_EXPORT uint8_t l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3(lean_object* v_a_2173_, lean_object* v_b_2174_){
_start:
{
uint64_t v_hash_2175_; lean_object* v_idx_2176_; uint64_t v_hash_2177_; lean_object* v_idx_2178_; uint8_t v___x_2179_; 
v_hash_2175_ = lean_ctor_get_uint64(v_a_2173_, sizeof(void*)*2);
v_idx_2176_ = lean_ctor_get(v_a_2173_, 0);
v_hash_2177_ = lean_ctor_get_uint64(v_b_2174_, sizeof(void*)*2);
v_idx_2178_ = lean_ctor_get(v_b_2174_, 0);
v___x_2179_ = lean_uint64_dec_lt(v_hash_2175_, v_hash_2177_);
if (v___x_2179_ == 0)
{
uint8_t v___x_2180_; 
v___x_2180_ = lean_uint64_dec_eq(v_hash_2175_, v_hash_2177_);
if (v___x_2180_ == 0)
{
return v___x_2180_;
}
else
{
uint8_t v___x_2181_; 
v___x_2181_ = lean_nat_dec_lt(v_idx_2176_, v_idx_2178_);
return v___x_2181_;
}
}
else
{
return v___x_2179_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3___boxed(lean_object* v_a_2182_, lean_object* v_b_2183_){
_start:
{
uint8_t v_res_2184_; lean_object* v_r_2185_; 
v_res_2184_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3(v_a_2182_, v_b_2183_);
lean_dec_ref(v_b_2183_);
lean_dec_ref(v_a_2182_);
v_r_2185_ = lean_box(v_res_2184_);
return v_r_2185_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg(lean_object* v_cands_2209_, lean_object* v_init_2210_, lean_object* v_single_2211_, lean_object* v_multi_2212_){
_start:
{
lean_object* v___f_2213_; lean_object* v___x_2214_; lean_object* v___f_2215_; lean_object* v_total_2216_; size_t v_sz_2217_; size_t v___x_2218_; lean_object* v___x_2219_; lean_object* v___x_2220_; lean_object* v___x_2221_; lean_object* v___x_2222_; uint8_t v___x_2223_; 
v___f_2213_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__0));
v___x_2214_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__10));
v___f_2215_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__11));
v_total_2216_ = lean_unsigned_to_nat(0u);
v_sz_2217_ = lean_array_size(v_cands_2209_);
v___x_2218_ = ((size_t)0ULL);
lean_inc_ref(v_cands_2209_);
v___x_2219_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2214_, v_cands_2209_, v___f_2213_, v_sz_2217_, v___x_2218_, v_total_2216_);
v___x_2220_ = lean_mk_empty_array_with_capacity(v___x_2219_);
lean_dec(v___x_2219_);
v___x_2221_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2214_, v_cands_2209_, v___f_2215_, v_sz_2217_, v___x_2218_, v___x_2220_);
v___x_2222_ = lean_array_get_size(v___x_2221_);
v___x_2223_ = lean_nat_dec_eq(v___x_2222_, v_total_2216_);
if (v___x_2223_ == 0)
{
lean_object* v___f_2224_; lean_object* v___y_2226_; lean_object* v___y_2227_; lean_object* v___x_2230_; lean_object* v___x_2231_; lean_object* v___y_2233_; uint8_t v___x_2235_; 
v___f_2224_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__12));
v___x_2230_ = lean_unsigned_to_nat(1u);
v___x_2231_ = lean_nat_sub(v___x_2222_, v___x_2230_);
v___x_2235_ = lean_nat_dec_le(v_total_2216_, v___x_2231_);
if (v___x_2235_ == 0)
{
lean_inc(v___x_2231_);
v___y_2233_ = v___x_2231_;
goto v___jp_2232_;
}
else
{
v___y_2233_ = v_total_2216_;
goto v___jp_2232_;
}
v___jp_2225_:
{
lean_object* v___x_2228_; lean_object* v___x_2229_; 
v___x_2228_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_2224_, v___x_2222_, v___x_2221_, v___y_2226_, v___y_2227_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_2227_);
v___x_2229_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2211_, v_multi_2212_, v___x_2228_, v_total_2216_, v_init_2210_);
lean_dec_ref(v___x_2228_);
return v___x_2229_;
}
v___jp_2232_:
{
uint8_t v___x_2234_; 
v___x_2234_ = lean_nat_dec_le(v___y_2233_, v___x_2231_);
if (v___x_2234_ == 0)
{
lean_dec(v___x_2231_);
lean_inc(v___y_2233_);
v___y_2226_ = v___y_2233_;
v___y_2227_ = v___y_2233_;
goto v___jp_2225_;
}
else
{
v___y_2226_ = v___y_2233_;
v___y_2227_ = v___x_2231_;
goto v___jp_2225_;
}
}
}
else
{
lean_object* v___x_2236_; 
v___x_2236_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2211_, v_multi_2212_, v___x_2221_, v_total_2216_, v_init_2210_);
lean_dec(v___x_2221_);
return v___x_2236_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups(lean_object* v_00_u03b1_2237_, lean_object* v_00_u03c3_2238_, lean_object* v_cands_2239_, lean_object* v_init_2240_, lean_object* v_single_2241_, lean_object* v_multi_2242_){
_start:
{
lean_object* v___f_2243_; lean_object* v___x_2244_; lean_object* v___f_2245_; lean_object* v_total_2246_; size_t v_sz_2247_; size_t v___x_2248_; lean_object* v___x_2249_; lean_object* v___x_2250_; lean_object* v___x_2251_; lean_object* v___x_2252_; uint8_t v___x_2253_; 
v___f_2243_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__0));
v___x_2244_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__10));
v___f_2245_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__11));
v_total_2246_ = lean_unsigned_to_nat(0u);
v_sz_2247_ = lean_array_size(v_cands_2239_);
v___x_2248_ = ((size_t)0ULL);
lean_inc_ref(v_cands_2239_);
v___x_2249_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2244_, v_cands_2239_, v___f_2243_, v_sz_2247_, v___x_2248_, v_total_2246_);
v___x_2250_ = lean_mk_empty_array_with_capacity(v___x_2249_);
lean_dec(v___x_2249_);
v___x_2251_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2244_, v_cands_2239_, v___f_2245_, v_sz_2247_, v___x_2248_, v___x_2250_);
v___x_2252_ = lean_array_get_size(v___x_2251_);
v___x_2253_ = lean_nat_dec_eq(v___x_2252_, v_total_2246_);
if (v___x_2253_ == 0)
{
lean_object* v___f_2254_; lean_object* v___y_2256_; lean_object* v___y_2257_; lean_object* v___x_2260_; lean_object* v___x_2261_; lean_object* v___y_2263_; uint8_t v___x_2265_; 
v___f_2254_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__12));
v___x_2260_ = lean_unsigned_to_nat(1u);
v___x_2261_ = lean_nat_sub(v___x_2252_, v___x_2260_);
v___x_2265_ = lean_nat_dec_le(v_total_2246_, v___x_2261_);
if (v___x_2265_ == 0)
{
lean_inc(v___x_2261_);
v___y_2263_ = v___x_2261_;
goto v___jp_2262_;
}
else
{
v___y_2263_ = v_total_2246_;
goto v___jp_2262_;
}
v___jp_2255_:
{
lean_object* v___x_2258_; lean_object* v___x_2259_; 
v___x_2258_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_2254_, v___x_2252_, v___x_2251_, v___y_2256_, v___y_2257_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_2257_);
v___x_2259_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2241_, v_multi_2242_, v___x_2258_, v_total_2246_, v_init_2240_);
lean_dec_ref(v___x_2258_);
return v___x_2259_;
}
v___jp_2262_:
{
uint8_t v___x_2264_; 
v___x_2264_ = lean_nat_dec_le(v___y_2263_, v___x_2261_);
if (v___x_2264_ == 0)
{
lean_dec(v___x_2261_);
lean_inc(v___y_2263_);
v___y_2256_ = v___y_2263_;
v___y_2257_ = v___y_2263_;
goto v___jp_2255_;
}
else
{
v___y_2256_ = v___y_2263_;
v___y_2257_ = v___x_2261_;
goto v___jp_2255_;
}
}
}
else
{
lean_object* v___x_2266_; 
v___x_2266_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2241_, v_multi_2242_, v___x_2251_, v_total_2246_, v_init_2240_);
lean_dec(v___x_2251_);
return v___x_2266_;
}
}
}
LEAN_EXPORT uint64_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg(lean_object* v_covered_2269_, lean_object* v_as_2270_, size_t v_sz_2271_, size_t v_i_2272_, uint64_t v_b_2273_){
_start:
{
uint8_t v___x_2274_; 
v___x_2274_ = lean_usize_dec_lt(v_i_2272_, v_sz_2271_);
if (v___x_2274_ == 0)
{
return v_b_2273_;
}
else
{
lean_object* v_a_2275_; lean_object* v_fst_2276_; lean_object* v___x_2277_; lean_object* v___x_2278_; uint64_t v___x_2279_; uint64_t v___x_2280_; size_t v___x_2281_; size_t v___x_2282_; 
v_a_2275_ = lean_array_uget_borrowed(v_as_2270_, v_i_2272_);
v_fst_2276_ = lean_ctor_get(v_a_2275_, 0);
v___x_2277_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg___boxed__const__1));
v___x_2278_ = lean_array_get_borrowed(v___x_2277_, v_covered_2269_, v_fst_2276_);
v___x_2279_ = lean_unbox_uint64(v___x_2278_);
v___x_2280_ = lean_uint64_land(v_b_2273_, v___x_2279_);
v___x_2281_ = ((size_t)1ULL);
v___x_2282_ = lean_usize_add(v_i_2272_, v___x_2281_);
v_i_2272_ = v___x_2282_;
v_b_2273_ = v___x_2280_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg___boxed(lean_object* v_covered_2284_, lean_object* v_as_2285_, lean_object* v_sz_2286_, lean_object* v_i_2287_, lean_object* v_b_2288_){
_start:
{
size_t v_sz_boxed_2289_; size_t v_i_boxed_2290_; uint64_t v_b_boxed_2291_; uint64_t v_res_2292_; lean_object* v_r_2293_; 
v_sz_boxed_2289_ = lean_unbox_usize(v_sz_2286_);
lean_dec(v_sz_2286_);
v_i_boxed_2290_ = lean_unbox_usize(v_i_2287_);
lean_dec(v_i_2287_);
v_b_boxed_2291_ = lean_unbox_uint64(v_b_2288_);
lean_dec_ref(v_b_2288_);
v_res_2292_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg(v_covered_2284_, v_as_2285_, v_sz_boxed_2289_, v_i_boxed_2290_, v_b_boxed_2291_);
lean_dec_ref(v_as_2285_);
lean_dec_ref(v_covered_2284_);
v_r_2293_ = lean_box_uint64(v_res_2292_);
return v_r_2293_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg(lean_object* v_p_2294_, lean_object* v_as_2295_, size_t v_sz_2296_, size_t v_i_2297_, lean_object* v_b_2298_){
_start:
{
uint8_t v___x_2299_; 
v___x_2299_ = lean_usize_dec_lt(v_i_2297_, v_sz_2296_);
if (v___x_2299_ == 0)
{
return v_b_2298_;
}
else
{
lean_object* v_a_2300_; uint64_t v___y_2302_; lean_object* v___y_2310_; lean_object* v_key_2313_; 
v_a_2300_ = lean_array_uget_borrowed(v_as_2295_, v_i_2297_);
v_key_2313_ = lean_ctor_get(v_a_2300_, 0);
v___y_2310_ = v_key_2313_;
goto v___jp_2309_;
v___jp_2301_:
{
lean_object* v_fst_2303_; lean_object* v___x_2304_; lean_object* v___x_2305_; size_t v___x_2306_; size_t v___x_2307_; 
v_fst_2303_ = lean_ctor_get(v_p_2294_, 0);
lean_inc(v_a_2300_);
lean_inc(v_fst_2303_);
v___x_2304_ = lean_alloc_ctor(0, 2, 8);
lean_ctor_set(v___x_2304_, 0, v_fst_2303_);
lean_ctor_set(v___x_2304_, 1, v_a_2300_);
lean_ctor_set_uint64(v___x_2304_, sizeof(void*)*2, v___y_2302_);
v___x_2305_ = lean_array_push(v_b_2298_, v___x_2304_);
v___x_2306_ = ((size_t)1ULL);
v___x_2307_ = lean_usize_add(v_i_2297_, v___x_2306_);
v_i_2297_ = v___x_2307_;
v_b_2298_ = v___x_2305_;
goto _start;
}
v___jp_2309_:
{
if (lean_obj_tag(v___y_2310_) == 0)
{
uint64_t v___x_2311_; 
v___x_2311_ = 1723ULL;
v___y_2302_ = v___x_2311_;
goto v___jp_2301_;
}
else
{
uint64_t v_hash_2312_; 
v_hash_2312_ = lean_ctor_get_uint64(v___y_2310_, sizeof(void*)*2);
v___y_2302_ = v_hash_2312_;
goto v___jp_2301_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg___boxed(lean_object* v_p_2314_, lean_object* v_as_2315_, lean_object* v_sz_2316_, lean_object* v_i_2317_, lean_object* v_b_2318_){
_start:
{
size_t v_sz_boxed_2319_; size_t v_i_boxed_2320_; lean_object* v_res_2321_; 
v_sz_boxed_2319_ = lean_unbox_usize(v_sz_2316_);
lean_dec(v_sz_2316_);
v_i_boxed_2320_ = lean_unbox_usize(v_i_2317_);
lean_dec(v_i_2317_);
v_res_2321_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg(v_p_2314_, v_as_2315_, v_sz_boxed_2319_, v_i_boxed_2320_, v_b_2318_);
lean_dec_ref(v_as_2315_);
lean_dec_ref(v_p_2314_);
return v_res_2321_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg(lean_object* v_cands_2322_, lean_object* v_as_2323_, size_t v_sz_2324_, size_t v_i_2325_, lean_object* v_b_2326_){
_start:
{
uint8_t v___x_2327_; 
v___x_2327_ = lean_usize_dec_lt(v_i_2325_, v_sz_2324_);
if (v___x_2327_ == 0)
{
return v_b_2326_;
}
else
{
lean_object* v_a_2328_; lean_object* v___y_2330_; lean_object* v_snd_2337_; 
v_a_2328_ = lean_array_uget_borrowed(v_as_2323_, v_i_2325_);
v_snd_2337_ = lean_ctor_get(v_a_2328_, 1);
switch(lean_obj_tag(v_snd_2337_))
{
case 0:
{
lean_object* v___x_2338_; 
v___x_2338_ = ((lean_object*)(l_Lean_instInhabitedConstTrie___redArg___closed__0));
v___y_2330_ = v___x_2338_;
goto v___jp_2329_;
}
case 1:
{
lean_object* v_children_2339_; 
v_children_2339_ = lean_ctor_get(v_snd_2337_, 1);
v___y_2330_ = v_children_2339_;
goto v___jp_2329_;
}
default: 
{
lean_object* v_children_2340_; 
v_children_2340_ = lean_ctor_get(v_snd_2337_, 2);
v___y_2330_ = v_children_2340_;
goto v___jp_2329_;
}
}
v___jp_2329_:
{
size_t v_sz_2331_; size_t v___x_2332_; lean_object* v___x_2333_; size_t v___x_2334_; size_t v___x_2335_; 
v_sz_2331_ = lean_array_size(v___y_2330_);
v___x_2332_ = ((size_t)0ULL);
v___x_2333_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg(v_a_2328_, v___y_2330_, v_sz_2331_, v___x_2332_, v_b_2326_);
v___x_2334_ = ((size_t)1ULL);
v___x_2335_ = lean_usize_add(v_i_2325_, v___x_2334_);
v_i_2325_ = v___x_2335_;
v_b_2326_ = v___x_2333_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg___boxed(lean_object* v_cands_2341_, lean_object* v_as_2342_, lean_object* v_sz_2343_, lean_object* v_i_2344_, lean_object* v_b_2345_){
_start:
{
size_t v_sz_boxed_2346_; size_t v_i_boxed_2347_; lean_object* v_res_2348_; 
v_sz_boxed_2346_ = lean_unbox_usize(v_sz_2343_);
lean_dec(v_sz_2343_);
v_i_boxed_2347_ = lean_unbox_usize(v_i_2344_);
lean_dec(v_i_2344_);
v_res_2348_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg(v_cands_2341_, v_as_2342_, v_sz_boxed_2346_, v_i_boxed_2347_, v_b_2345_);
lean_dec_ref(v_as_2342_);
lean_dec_ref(v_cands_2341_);
return v_res_2348_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___redArg(lean_object* v_as_2349_, size_t v_i_2350_, size_t v_stop_2351_, lean_object* v_b_2352_){
_start:
{
lean_object* v___y_2354_; uint8_t v___x_2358_; 
v___x_2358_ = lean_usize_dec_eq(v_i_2350_, v_stop_2351_);
if (v___x_2358_ == 0)
{
lean_object* v___x_2359_; lean_object* v_fst_2360_; lean_object* v_snd_2361_; lean_object* v___x_2363_; uint8_t v_isShared_2364_; uint8_t v_isSharedCheck_2372_; 
v___x_2359_ = lean_array_uget(v_as_2349_, v_i_2350_);
v_fst_2360_ = lean_ctor_get(v___x_2359_, 0);
v_snd_2361_ = lean_ctor_get(v___x_2359_, 1);
v_isSharedCheck_2372_ = !lean_is_exclusive(v___x_2359_);
if (v_isSharedCheck_2372_ == 0)
{
v___x_2363_ = v___x_2359_;
v_isShared_2364_ = v_isSharedCheck_2372_;
goto v_resetjp_2362_;
}
else
{
lean_inc(v_snd_2361_);
lean_inc(v_fst_2360_);
lean_dec(v___x_2359_);
v___x_2363_ = lean_box(0);
v_isShared_2364_ = v_isSharedCheck_2372_;
goto v_resetjp_2362_;
}
v_resetjp_2362_:
{
lean_object* v_val_2366_; 
if (lean_obj_tag(v_snd_2361_) == 1)
{
lean_dec_ref_known(v_snd_2361_, 2);
lean_del_object(v___x_2363_);
lean_dec(v_fst_2360_);
v___y_2354_ = v_b_2352_;
goto v___jp_2353_;
}
else
{
lean_object* v_val_2371_; 
v_val_2371_ = lean_ctor_get(v_snd_2361_, 1);
lean_inc(v_val_2371_);
lean_dec(v_snd_2361_);
v_val_2366_ = v_val_2371_;
goto v___jp_2365_;
}
v___jp_2365_:
{
lean_object* v___x_2368_; 
if (v_isShared_2364_ == 0)
{
lean_ctor_set(v___x_2363_, 1, v_fst_2360_);
lean_ctor_set(v___x_2363_, 0, v_val_2366_);
v___x_2368_ = v___x_2363_;
goto v_reusejp_2367_;
}
else
{
lean_object* v_reuseFailAlloc_2370_; 
v_reuseFailAlloc_2370_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2370_, 0, v_val_2366_);
lean_ctor_set(v_reuseFailAlloc_2370_, 1, v_fst_2360_);
v___x_2368_ = v_reuseFailAlloc_2370_;
goto v_reusejp_2367_;
}
v_reusejp_2367_:
{
lean_object* v___x_2369_; 
v___x_2369_ = lean_array_push(v_b_2352_, v___x_2368_);
v___y_2354_ = v___x_2369_;
goto v___jp_2353_;
}
}
}
}
else
{
return v_b_2352_;
}
v___jp_2353_:
{
size_t v___x_2355_; size_t v___x_2356_; 
v___x_2355_ = ((size_t)1ULL);
v___x_2356_ = lean_usize_add(v_i_2350_, v___x_2355_);
v_i_2350_ = v___x_2356_;
v_b_2352_ = v___y_2354_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___redArg___boxed(lean_object* v_as_2373_, lean_object* v_i_2374_, lean_object* v_stop_2375_, lean_object* v_b_2376_){
_start:
{
size_t v_i_boxed_2377_; size_t v_stop_boxed_2378_; lean_object* v_res_2379_; 
v_i_boxed_2377_ = lean_unbox_usize(v_i_2374_);
lean_dec(v_i_2374_);
v_stop_boxed_2378_ = lean_unbox_usize(v_stop_2375_);
lean_dec(v_stop_2375_);
v_res_2379_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___redArg(v_as_2373_, v_i_boxed_2377_, v_stop_boxed_2378_, v_b_2376_);
lean_dec_ref(v_as_2373_);
return v_res_2379_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg(lean_object* v_as_2382_, lean_object* v_start_2383_, lean_object* v_stop_2384_){
_start:
{
lean_object* v___x_2385_; uint8_t v___x_2386_; 
v___x_2385_ = ((lean_object*)(l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg___closed__0));
v___x_2386_ = lean_nat_dec_lt(v_start_2383_, v_stop_2384_);
if (v___x_2386_ == 0)
{
return v___x_2385_;
}
else
{
lean_object* v___x_2387_; uint8_t v___x_2388_; 
v___x_2387_ = lean_array_get_size(v_as_2382_);
v___x_2388_ = lean_nat_dec_le(v_stop_2384_, v___x_2387_);
if (v___x_2388_ == 0)
{
uint8_t v___x_2389_; 
v___x_2389_ = lean_nat_dec_lt(v_start_2383_, v___x_2387_);
if (v___x_2389_ == 0)
{
return v___x_2385_;
}
else
{
size_t v___x_2390_; size_t v___x_2391_; lean_object* v___x_2392_; 
v___x_2390_ = lean_usize_of_nat(v_start_2383_);
v___x_2391_ = lean_usize_of_nat(v___x_2387_);
v___x_2392_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___redArg(v_as_2382_, v___x_2390_, v___x_2391_, v___x_2385_);
return v___x_2392_;
}
}
else
{
size_t v___x_2393_; size_t v___x_2394_; lean_object* v___x_2395_; 
v___x_2393_ = lean_usize_of_nat(v_start_2383_);
v___x_2394_ = lean_usize_of_nat(v_stop_2384_);
v___x_2395_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___redArg(v_as_2382_, v___x_2393_, v___x_2394_, v___x_2385_);
return v___x_2395_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg___boxed(lean_object* v_as_2396_, lean_object* v_start_2397_, lean_object* v_stop_2398_){
_start:
{
lean_object* v_res_2399_; 
v_res_2399_ = l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg(v_as_2396_, v_start_2397_, v_stop_2398_);
lean_dec(v_stop_2398_);
lean_dec(v_start_2397_);
lean_dec_ref(v_as_2396_);
return v_res_2399_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___redArg(lean_object* v_hi_2400_, lean_object* v_pivot_2401_, lean_object* v_as_2402_, lean_object* v_i_2403_, lean_object* v_k_2404_){
_start:
{
uint8_t v___x_2415_; 
v___x_2415_ = lean_nat_dec_lt(v_k_2404_, v_hi_2400_);
if (v___x_2415_ == 0)
{
lean_object* v___x_2416_; lean_object* v___x_2417_; 
lean_dec(v_k_2404_);
v___x_2416_ = lean_array_fswap(v_as_2402_, v_i_2403_, v_hi_2400_);
v___x_2417_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2417_, 0, v_i_2403_);
lean_ctor_set(v___x_2417_, 1, v___x_2416_);
return v___x_2417_;
}
else
{
lean_object* v___x_2418_; uint64_t v_hash_2419_; lean_object* v_idx_2420_; uint64_t v_hash_2421_; lean_object* v_idx_2422_; uint8_t v___x_2423_; 
v___x_2418_ = lean_array_fget_borrowed(v_as_2402_, v_k_2404_);
v_hash_2419_ = lean_ctor_get_uint64(v___x_2418_, sizeof(void*)*2);
v_idx_2420_ = lean_ctor_get(v___x_2418_, 0);
v_hash_2421_ = lean_ctor_get_uint64(v_pivot_2401_, sizeof(void*)*2);
v_idx_2422_ = lean_ctor_get(v_pivot_2401_, 0);
v___x_2423_ = lean_uint64_dec_lt(v_hash_2419_, v_hash_2421_);
if (v___x_2423_ == 0)
{
uint8_t v___x_2424_; 
v___x_2424_ = lean_uint64_dec_eq(v_hash_2419_, v_hash_2421_);
if (v___x_2424_ == 0)
{
goto v___jp_2411_;
}
else
{
uint8_t v___x_2425_; 
v___x_2425_ = lean_nat_dec_lt(v_idx_2420_, v_idx_2422_);
if (v___x_2425_ == 0)
{
goto v___jp_2411_;
}
else
{
goto v___jp_2405_;
}
}
}
else
{
goto v___jp_2405_;
}
}
v___jp_2405_:
{
lean_object* v___x_2406_; lean_object* v___x_2407_; lean_object* v___x_2408_; lean_object* v___x_2409_; 
v___x_2406_ = lean_array_fswap(v_as_2402_, v_i_2403_, v_k_2404_);
v___x_2407_ = lean_unsigned_to_nat(1u);
v___x_2408_ = lean_nat_add(v_i_2403_, v___x_2407_);
lean_dec(v_i_2403_);
v___x_2409_ = lean_nat_add(v_k_2404_, v___x_2407_);
lean_dec(v_k_2404_);
v_as_2402_ = v___x_2406_;
v_i_2403_ = v___x_2408_;
v_k_2404_ = v___x_2409_;
goto _start;
}
v___jp_2411_:
{
lean_object* v___x_2412_; lean_object* v___x_2413_; 
v___x_2412_ = lean_unsigned_to_nat(1u);
v___x_2413_ = lean_nat_add(v_k_2404_, v___x_2412_);
lean_dec(v_k_2404_);
v_k_2404_ = v___x_2413_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___redArg___boxed(lean_object* v_hi_2426_, lean_object* v_pivot_2427_, lean_object* v_as_2428_, lean_object* v_i_2429_, lean_object* v_k_2430_){
_start:
{
lean_object* v_res_2431_; 
v_res_2431_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___redArg(v_hi_2426_, v_pivot_2427_, v_as_2428_, v_i_2429_, v_k_2430_);
lean_dec_ref(v_pivot_2427_);
lean_dec(v_hi_2426_);
return v_res_2431_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(lean_object* v_n_2432_, lean_object* v_as_2433_, lean_object* v_lo_2434_, lean_object* v_hi_2435_){
_start:
{
lean_object* v___y_2437_; uint8_t v___x_2447_; 
v___x_2447_ = lean_nat_dec_lt(v_lo_2434_, v_hi_2435_);
if (v___x_2447_ == 0)
{
lean_dec(v_lo_2434_);
return v_as_2433_;
}
else
{
lean_object* v___x_2448_; lean_object* v___x_2449_; lean_object* v_mid_2450_; lean_object* v___y_2452_; lean_object* v___y_2458_; lean_object* v___x_2463_; lean_object* v___x_2464_; uint8_t v___x_2465_; 
v___x_2448_ = lean_nat_add(v_lo_2434_, v_hi_2435_);
v___x_2449_ = lean_unsigned_to_nat(1u);
v_mid_2450_ = lean_nat_shiftr(v___x_2448_, v___x_2449_);
lean_dec(v___x_2448_);
v___x_2463_ = lean_array_fget_borrowed(v_as_2433_, v_mid_2450_);
v___x_2464_ = lean_array_fget_borrowed(v_as_2433_, v_lo_2434_);
v___x_2465_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3(v___x_2463_, v___x_2464_);
if (v___x_2465_ == 0)
{
v___y_2458_ = v_as_2433_;
goto v___jp_2457_;
}
else
{
lean_object* v___x_2466_; 
v___x_2466_ = lean_array_fswap(v_as_2433_, v_lo_2434_, v_mid_2450_);
v___y_2458_ = v___x_2466_;
goto v___jp_2457_;
}
v___jp_2451_:
{
lean_object* v___x_2453_; lean_object* v___x_2454_; uint8_t v___x_2455_; 
v___x_2453_ = lean_array_fget_borrowed(v___y_2452_, v_mid_2450_);
v___x_2454_ = lean_array_fget_borrowed(v___y_2452_, v_hi_2435_);
v___x_2455_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3(v___x_2453_, v___x_2454_);
if (v___x_2455_ == 0)
{
lean_dec(v_mid_2450_);
v___y_2437_ = v___y_2452_;
goto v___jp_2436_;
}
else
{
lean_object* v___x_2456_; 
v___x_2456_ = lean_array_fswap(v___y_2452_, v_mid_2450_, v_hi_2435_);
lean_dec(v_mid_2450_);
v___y_2437_ = v___x_2456_;
goto v___jp_2436_;
}
}
v___jp_2457_:
{
lean_object* v___x_2459_; lean_object* v___x_2460_; uint8_t v___x_2461_; 
v___x_2459_ = lean_array_fget_borrowed(v___y_2458_, v_hi_2435_);
v___x_2460_ = lean_array_fget_borrowed(v___y_2458_, v_lo_2434_);
v___x_2461_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3(v___x_2459_, v___x_2460_);
if (v___x_2461_ == 0)
{
v___y_2452_ = v___y_2458_;
goto v___jp_2451_;
}
else
{
lean_object* v___x_2462_; 
v___x_2462_ = lean_array_fswap(v___y_2458_, v_lo_2434_, v_hi_2435_);
v___y_2452_ = v___x_2462_;
goto v___jp_2451_;
}
}
}
v___jp_2436_:
{
lean_object* v_pivot_2438_; lean_object* v___x_2439_; lean_object* v_fst_2440_; lean_object* v_snd_2441_; uint8_t v___x_2442_; 
v_pivot_2438_ = lean_array_fget(v___y_2437_, v_hi_2435_);
lean_inc_n(v_lo_2434_, 2);
v___x_2439_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___redArg(v_hi_2435_, v_pivot_2438_, v___y_2437_, v_lo_2434_, v_lo_2434_);
lean_dec(v_pivot_2438_);
v_fst_2440_ = lean_ctor_get(v___x_2439_, 0);
lean_inc(v_fst_2440_);
v_snd_2441_ = lean_ctor_get(v___x_2439_, 1);
lean_inc(v_snd_2441_);
lean_dec_ref(v___x_2439_);
v___x_2442_ = lean_nat_dec_le(v_hi_2435_, v_fst_2440_);
if (v___x_2442_ == 0)
{
lean_object* v___x_2443_; lean_object* v___x_2444_; lean_object* v___x_2445_; 
v___x_2443_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(v_n_2432_, v_snd_2441_, v_lo_2434_, v_fst_2440_);
v___x_2444_ = lean_unsigned_to_nat(1u);
v___x_2445_ = lean_nat_add(v_fst_2440_, v___x_2444_);
lean_dec(v_fst_2440_);
v_as_2433_ = v___x_2443_;
v_lo_2434_ = v___x_2445_;
goto _start;
}
else
{
lean_dec(v_fst_2440_);
lean_dec(v_lo_2434_);
return v_snd_2441_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg___boxed(lean_object* v_n_2467_, lean_object* v_as_2468_, lean_object* v_lo_2469_, lean_object* v_hi_2470_){
_start:
{
lean_object* v_res_2471_; 
v_res_2471_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(v_n_2467_, v_as_2468_, v_lo_2469_, v_hi_2470_);
lean_dec(v_hi_2470_);
lean_dec(v_n_2467_);
return v_res_2471_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg(lean_object* v_as_2472_, size_t v_sz_2473_, size_t v_i_2474_, lean_object* v_b_2475_){
_start:
{
lean_object* v___y_2477_; uint8_t v___x_2483_; 
v___x_2483_ = lean_usize_dec_lt(v_i_2474_, v_sz_2473_);
if (v___x_2483_ == 0)
{
return v_b_2475_;
}
else
{
lean_object* v_a_2484_; lean_object* v_snd_2485_; 
v_a_2484_ = lean_array_uget_borrowed(v_as_2472_, v_i_2474_);
v_snd_2485_ = lean_ctor_get(v_a_2484_, 1);
switch(lean_obj_tag(v_snd_2485_))
{
case 0:
{
lean_object* v___x_2486_; 
v___x_2486_ = ((lean_object*)(l_Lean_instInhabitedConstTrie___redArg___closed__0));
v___y_2477_ = v___x_2486_;
goto v___jp_2476_;
}
case 1:
{
lean_object* v_children_2487_; 
v_children_2487_ = lean_ctor_get(v_snd_2485_, 1);
v___y_2477_ = v_children_2487_;
goto v___jp_2476_;
}
default: 
{
lean_object* v_children_2488_; 
v_children_2488_ = lean_ctor_get(v_snd_2485_, 2);
v___y_2477_ = v_children_2488_;
goto v___jp_2476_;
}
}
}
v___jp_2476_:
{
lean_object* v___x_2478_; lean_object* v___x_2479_; size_t v___x_2480_; size_t v___x_2481_; 
v___x_2478_ = lean_array_get_size(v___y_2477_);
v___x_2479_ = lean_nat_add(v_b_2475_, v___x_2478_);
lean_dec(v_b_2475_);
v___x_2480_ = ((size_t)1ULL);
v___x_2481_ = lean_usize_add(v_i_2474_, v___x_2480_);
v_i_2474_ = v___x_2481_;
v_b_2475_ = v___x_2479_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg___boxed(lean_object* v_as_2489_, lean_object* v_sz_2490_, lean_object* v_i_2491_, lean_object* v_b_2492_){
_start:
{
size_t v_sz_boxed_2493_; size_t v_i_boxed_2494_; lean_object* v_res_2495_; 
v_sz_boxed_2493_ = lean_unbox_usize(v_sz_2490_);
lean_dec(v_sz_2490_);
v_i_boxed_2494_ = lean_unbox_usize(v_i_2491_);
lean_dec(v_i_2491_);
v_res_2495_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg(v_as_2489_, v_sz_boxed_2493_, v_i_boxed_2494_, v_b_2492_);
lean_dec_ref(v_as_2489_);
return v_res_2495_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg(lean_object* v_covered_2496_, lean_object* v_cands_2497_, lean_object* v_sorted_2498_, lean_object* v_idx_2499_, lean_object* v_s_2500_){
_start:
{
lean_object* v___x_2501_; uint8_t v___x_2502_; 
v___x_2501_ = lean_array_get_size(v_sorted_2498_);
v___x_2502_ = lean_nat_dec_lt(v_idx_2499_, v___x_2501_);
if (v___x_2502_ == 0)
{
lean_dec(v_idx_2499_);
return v_s_2500_;
}
else
{
lean_object* v___x_2503_; uint64_t v_hash_2504_; lean_object* v_idx_2505_; lean_object* v_c_2506_; lean_object* v___x_2507_; lean_object* v_idx_2508_; uint8_t v___x_2509_; 
v___x_2503_ = lean_array_fget_borrowed(v_sorted_2498_, v_idx_2499_);
v_hash_2504_ = lean_ctor_get_uint64(v___x_2503_, sizeof(void*)*2);
v_idx_2505_ = lean_ctor_get(v___x_2503_, 0);
v_c_2506_ = lean_ctor_get(v___x_2503_, 1);
v___x_2507_ = lean_unsigned_to_nat(1u);
v_idx_2508_ = lean_nat_add(v_idx_2499_, v___x_2507_);
lean_dec(v_idx_2499_);
v___x_2509_ = lean_nat_dec_lt(v_idx_2508_, v___x_2501_);
if (v___x_2509_ == 0)
{
v_idx_2499_ = v_idx_2508_;
goto _start;
}
else
{
lean_object* v___x_2511_; uint64_t v_hash_2512_; uint8_t v___x_2513_; 
v___x_2511_ = lean_array_fget_borrowed(v_sorted_2498_, v_idx_2508_);
v_hash_2512_ = lean_ctor_get_uint64(v___x_2511_, sizeof(void*)*2);
v___x_2513_ = lean_uint64_dec_eq(v_hash_2512_, v_hash_2504_);
if (v___x_2513_ == 0)
{
v_idx_2499_ = v_idx_2508_;
goto _start;
}
else
{
lean_object* v___x_2515_; lean_object* v___x_2516_; lean_object* v___x_2517_; lean_object* v___x_2518_; lean_object* v_val_2519_; lean_object* v_fst_2520_; lean_object* v_snd_2521_; lean_object* v___x_2522_; lean_object* v___x_2523_; 
lean_inc_ref(v_c_2506_);
lean_inc(v_idx_2505_);
v___x_2515_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2515_, 0, v_idx_2505_);
lean_ctor_set(v___x_2515_, 1, v_c_2506_);
v___x_2516_ = lean_mk_empty_array_with_capacity(v___x_2507_);
lean_inc_ref(v___x_2516_);
v___x_2517_ = lean_array_push(v___x_2516_, v___x_2515_);
v___x_2518_ = lean_array_push(v___x_2516_, v___x_2517_);
v_val_2519_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(v_sorted_2498_, v_hash_2504_, v_idx_2508_, v___x_2518_);
v_fst_2520_ = lean_ctor_get(v_val_2519_, 0);
lean_inc(v_fst_2520_);
v_snd_2521_ = lean_ctor_get(v_val_2519_, 1);
lean_inc(v_snd_2521_);
lean_dec_ref(v_val_2519_);
v___x_2522_ = lean_unsigned_to_nat(0u);
v___x_2523_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5___redArg(v_covered_2496_, v_fst_2520_, v___x_2522_, v_s_2500_);
lean_dec(v_fst_2520_);
v_idx_2499_ = v_snd_2521_;
v_s_2500_ = v___x_2523_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg(lean_object* v_covered_2525_, lean_object* v_key_2526_, lean_object* v_cands_2527_, lean_object* v_acc_2528_){
_start:
{
lean_object* v___y_2530_; lean_object* v___y_2531_; lean_object* v___y_2532_; lean_object* v___y_2533_; lean_object* v___y_2534_; lean_object* v___y_2535_; lean_object* v___y_2539_; lean_object* v___y_2540_; lean_object* v___y_2541_; lean_object* v___y_2542_; lean_object* v___y_2543_; lean_object* v___y_2544_; lean_object* v___y_2547_; lean_object* v_acc_2548_; lean_object* v___x_2569_; lean_object* v___x_2570_; uint8_t v___x_2571_; 
v___x_2569_ = lean_array_get_size(v_covered_2525_);
v___x_2570_ = lean_unsigned_to_nat(0u);
v___x_2571_ = lean_nat_dec_eq(v___x_2569_, v___x_2570_);
if (v___x_2571_ == 0)
{
uint64_t v_common_2572_; size_t v_sz_2573_; size_t v___x_2574_; uint64_t v___x_2575_; uint64_t v___x_2576_; uint8_t v___x_2577_; 
v_common_2572_ = 18446744073709551615ULL;
v_sz_2573_ = lean_array_size(v_cands_2527_);
v___x_2574_ = ((size_t)0ULL);
v___x_2575_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg(v_covered_2525_, v_cands_2527_, v_sz_2573_, v___x_2574_, v_common_2572_);
v___x_2576_ = 0ULL;
v___x_2577_ = lean_uint64_dec_eq(v___x_2575_, v___x_2576_);
if (v___x_2577_ == 0)
{
lean_dec(v_key_2526_);
return v_acc_2528_;
}
else
{
goto v___jp_2560_;
}
}
else
{
goto v___jp_2560_;
}
v___jp_2529_:
{
lean_object* v___x_2536_; lean_object* v___x_2537_; 
v___x_2536_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(v___y_2531_, v___y_2534_, v___y_2530_, v___y_2535_);
lean_dec(v___y_2535_);
lean_dec(v___y_2531_);
v___x_2537_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg(v_covered_2525_, v_cands_2527_, v___x_2536_, v___y_2532_, v___y_2533_);
lean_dec_ref(v___x_2536_);
return v___x_2537_;
}
v___jp_2538_:
{
uint8_t v___x_2545_; 
v___x_2545_ = lean_nat_dec_le(v___y_2544_, v___y_2540_);
if (v___x_2545_ == 0)
{
lean_dec(v___y_2540_);
lean_inc(v___y_2544_);
v___y_2530_ = v___y_2544_;
v___y_2531_ = v___y_2539_;
v___y_2532_ = v___y_2541_;
v___y_2533_ = v___y_2542_;
v___y_2534_ = v___y_2543_;
v___y_2535_ = v___y_2544_;
goto v___jp_2529_;
}
else
{
v___y_2530_ = v___y_2544_;
v___y_2531_ = v___y_2539_;
v___y_2532_ = v___y_2541_;
v___y_2533_ = v___y_2542_;
v___y_2534_ = v___y_2543_;
v___y_2535_ = v___y_2540_;
goto v___jp_2529_;
}
}
v___jp_2546_:
{
size_t v_sz_2549_; size_t v___x_2550_; lean_object* v___x_2551_; lean_object* v___x_2552_; lean_object* v___x_2553_; lean_object* v___x_2554_; uint8_t v___x_2555_; 
v_sz_2549_ = lean_array_size(v_cands_2527_);
v___x_2550_ = ((size_t)0ULL);
lean_inc(v___y_2547_);
v___x_2551_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg(v_cands_2527_, v_sz_2549_, v___x_2550_, v___y_2547_);
v___x_2552_ = lean_mk_empty_array_with_capacity(v___x_2551_);
lean_dec(v___x_2551_);
v___x_2553_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg(v_cands_2527_, v_cands_2527_, v_sz_2549_, v___x_2550_, v___x_2552_);
v___x_2554_ = lean_array_get_size(v___x_2553_);
v___x_2555_ = lean_nat_dec_eq(v___x_2554_, v___y_2547_);
if (v___x_2555_ == 0)
{
lean_object* v___x_2556_; lean_object* v___x_2557_; uint8_t v___x_2558_; 
v___x_2556_ = lean_unsigned_to_nat(1u);
v___x_2557_ = lean_nat_sub(v___x_2554_, v___x_2556_);
v___x_2558_ = lean_nat_dec_le(v___y_2547_, v___x_2557_);
if (v___x_2558_ == 0)
{
lean_inc(v___x_2557_);
v___y_2539_ = v___x_2554_;
v___y_2540_ = v___x_2557_;
v___y_2541_ = v___y_2547_;
v___y_2542_ = v_acc_2548_;
v___y_2543_ = v___x_2553_;
v___y_2544_ = v___x_2557_;
goto v___jp_2538_;
}
else
{
lean_inc(v___y_2547_);
v___y_2539_ = v___x_2554_;
v___y_2540_ = v___x_2557_;
v___y_2541_ = v___y_2547_;
v___y_2542_ = v_acc_2548_;
v___y_2543_ = v___x_2553_;
v___y_2544_ = v___y_2547_;
goto v___jp_2538_;
}
}
else
{
lean_object* v___x_2559_; 
v___x_2559_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg(v_covered_2525_, v_cands_2527_, v___x_2553_, v___y_2547_, v_acc_2548_);
lean_dec_ref(v___x_2553_);
return v___x_2559_;
}
}
v___jp_2560_:
{
lean_object* v___x_2561_; lean_object* v___x_2562_; lean_object* v_entries_2563_; lean_object* v___x_2564_; lean_object* v___x_2565_; uint8_t v___x_2566_; 
v___x_2561_ = lean_unsigned_to_nat(0u);
v___x_2562_ = lean_array_get_size(v_cands_2527_);
v_entries_2563_ = l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg(v_cands_2527_, v___x_2561_, v___x_2562_);
v___x_2564_ = lean_unsigned_to_nat(1u);
v___x_2565_ = lean_array_get_size(v_entries_2563_);
v___x_2566_ = lean_nat_dec_lt(v___x_2564_, v___x_2565_);
if (v___x_2566_ == 0)
{
lean_dec_ref(v_entries_2563_);
lean_dec(v_key_2526_);
v___y_2547_ = v___x_2561_;
v_acc_2548_ = v_acc_2528_;
goto v___jp_2546_;
}
else
{
lean_object* v___x_2567_; lean_object* v_acc_2568_; 
v___x_2567_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2567_, 0, v_key_2526_);
lean_ctor_set(v___x_2567_, 1, v_entries_2563_);
v_acc_2568_ = lean_array_push(v_acc_2528_, v___x_2567_);
v___y_2547_ = v___x_2561_;
v_acc_2548_ = v_acc_2568_;
goto v___jp_2546_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5___redArg(lean_object* v_covered_2578_, lean_object* v_groups_2579_, lean_object* v_k_2580_, lean_object* v_s_2581_){
_start:
{
lean_object* v___x_2582_; uint8_t v___x_2583_; 
v___x_2582_ = lean_array_get_size(v_groups_2579_);
v___x_2583_ = lean_nat_dec_lt(v_k_2580_, v___x_2582_);
if (v___x_2583_ == 0)
{
lean_dec(v_k_2580_);
return v_s_2581_;
}
else
{
lean_object* v_g_2584_; lean_object* v___x_2585_; lean_object* v___x_2586_; lean_object* v___x_2587_; uint8_t v___x_2588_; 
v_g_2584_ = lean_array_fget_borrowed(v_groups_2579_, v_k_2580_);
v___x_2585_ = lean_unsigned_to_nat(1u);
v___x_2586_ = lean_nat_add(v_k_2580_, v___x_2585_);
lean_dec(v_k_2580_);
v___x_2587_ = lean_array_get_size(v_g_2584_);
v___x_2588_ = lean_nat_dec_eq(v___x_2587_, v___x_2585_);
if (v___x_2588_ == 0)
{
lean_object* v___x_2589_; lean_object* v___x_2590_; lean_object* v___x_2591_; lean_object* v_snd_2592_; lean_object* v_key_2593_; lean_object* v___x_2594_; 
v___x_2589_ = lean_unsigned_to_nat(0u);
v___x_2590_ = lean_obj_once(&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0, &l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0_once, _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0);
v___x_2591_ = lean_array_get_borrowed(v___x_2590_, v_g_2584_, v___x_2589_);
v_snd_2592_ = lean_ctor_get(v___x_2591_, 1);
v_key_2593_ = lean_ctor_get(v_snd_2592_, 0);
lean_inc(v_key_2593_);
v___x_2594_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg(v_covered_2578_, v_key_2593_, v_g_2584_, v_s_2581_);
v_k_2580_ = v___x_2586_;
v_s_2581_ = v___x_2594_;
goto _start;
}
else
{
v_k_2580_ = v___x_2586_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5___redArg___boxed(lean_object* v_covered_2597_, lean_object* v_groups_2598_, lean_object* v_k_2599_, lean_object* v_s_2600_){
_start:
{
lean_object* v_res_2601_; 
v_res_2601_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5___redArg(v_covered_2597_, v_groups_2598_, v_k_2599_, v_s_2600_);
lean_dec_ref(v_groups_2598_);
lean_dec_ref(v_covered_2597_);
return v_res_2601_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg___boxed(lean_object* v_covered_2602_, lean_object* v_cands_2603_, lean_object* v_sorted_2604_, lean_object* v_idx_2605_, lean_object* v_s_2606_){
_start:
{
lean_object* v_res_2607_; 
v_res_2607_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg(v_covered_2602_, v_cands_2603_, v_sorted_2604_, v_idx_2605_, v_s_2606_);
lean_dec_ref(v_sorted_2604_);
lean_dec_ref(v_cands_2603_);
lean_dec_ref(v_covered_2602_);
return v_res_2607_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg___boxed(lean_object* v_covered_2608_, lean_object* v_key_2609_, lean_object* v_cands_2610_, lean_object* v_acc_2611_){
_start:
{
lean_object* v_res_2612_; 
v_res_2612_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg(v_covered_2608_, v_key_2609_, v_cands_2610_, v_acc_2611_);
lean_dec_ref(v_cands_2610_);
lean_dec_ref(v_covered_2608_);
return v_res_2612_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux(lean_object* v_00_u03b1_2613_, lean_object* v_covered_2614_, lean_object* v_key_2615_, lean_object* v_cands_2616_, lean_object* v_acc_2617_){
_start:
{
lean_object* v___x_2618_; 
v___x_2618_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg(v_covered_2614_, v_key_2615_, v_cands_2616_, v_acc_2617_);
return v___x_2618_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___boxed(lean_object* v_00_u03b1_2619_, lean_object* v_covered_2620_, lean_object* v_key_2621_, lean_object* v_cands_2622_, lean_object* v_acc_2623_){
_start:
{
lean_object* v_res_2624_; 
v_res_2624_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux(v_00_u03b1_2619_, v_covered_2620_, v_key_2621_, v_cands_2622_, v_acc_2623_);
lean_dec_ref(v_cands_2622_);
lean_dec_ref(v_covered_2620_);
return v_res_2624_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0(lean_object* v_00_u03b1_2625_, lean_object* v_p_2626_, lean_object* v_cands_2627_, lean_object* v_as_2628_, size_t v_sz_2629_, size_t v_i_2630_, lean_object* v_b_2631_){
_start:
{
lean_object* v___x_2632_; 
v___x_2632_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg(v_p_2626_, v_as_2628_, v_sz_2629_, v_i_2630_, v_b_2631_);
return v___x_2632_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___boxed(lean_object* v_00_u03b1_2633_, lean_object* v_p_2634_, lean_object* v_cands_2635_, lean_object* v_as_2636_, lean_object* v_sz_2637_, lean_object* v_i_2638_, lean_object* v_b_2639_){
_start:
{
size_t v_sz_boxed_2640_; size_t v_i_boxed_2641_; lean_object* v_res_2642_; 
v_sz_boxed_2640_ = lean_unbox_usize(v_sz_2637_);
lean_dec(v_sz_2637_);
v_i_boxed_2641_ = lean_unbox_usize(v_i_2638_);
lean_dec(v_i_2638_);
v_res_2642_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0(v_00_u03b1_2633_, v_p_2634_, v_cands_2635_, v_as_2636_, v_sz_boxed_2640_, v_i_boxed_2641_, v_b_2639_);
lean_dec_ref(v_as_2636_);
lean_dec_ref(v_cands_2635_);
lean_dec_ref(v_p_2634_);
return v_res_2642_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1(lean_object* v_00_u03b1_2643_, lean_object* v_as_2644_, size_t v_sz_2645_, size_t v_i_2646_, lean_object* v_b_2647_){
_start:
{
lean_object* v___x_2648_; 
v___x_2648_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg(v_as_2644_, v_sz_2645_, v_i_2646_, v_b_2647_);
return v___x_2648_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___boxed(lean_object* v_00_u03b1_2649_, lean_object* v_as_2650_, lean_object* v_sz_2651_, lean_object* v_i_2652_, lean_object* v_b_2653_){
_start:
{
size_t v_sz_boxed_2654_; size_t v_i_boxed_2655_; lean_object* v_res_2656_; 
v_sz_boxed_2654_ = lean_unbox_usize(v_sz_2651_);
lean_dec(v_sz_2651_);
v_i_boxed_2655_ = lean_unbox_usize(v_i_2652_);
lean_dec(v_i_2652_);
v_res_2656_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1(v_00_u03b1_2649_, v_as_2650_, v_sz_boxed_2654_, v_i_boxed_2655_, v_b_2653_);
lean_dec_ref(v_as_2650_);
return v_res_2656_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2(lean_object* v_00_u03b1_2657_, lean_object* v_cands_2658_, lean_object* v_as_2659_, size_t v_sz_2660_, size_t v_i_2661_, lean_object* v_b_2662_){
_start:
{
lean_object* v___x_2663_; 
v___x_2663_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg(v_cands_2658_, v_as_2659_, v_sz_2660_, v_i_2661_, v_b_2662_);
return v___x_2663_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___boxed(lean_object* v_00_u03b1_2664_, lean_object* v_cands_2665_, lean_object* v_as_2666_, lean_object* v_sz_2667_, lean_object* v_i_2668_, lean_object* v_b_2669_){
_start:
{
size_t v_sz_boxed_2670_; size_t v_i_boxed_2671_; lean_object* v_res_2672_; 
v_sz_boxed_2670_ = lean_unbox_usize(v_sz_2667_);
lean_dec(v_sz_2667_);
v_i_boxed_2671_ = lean_unbox_usize(v_i_2668_);
lean_dec(v_i_2668_);
v_res_2672_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2(v_00_u03b1_2664_, v_cands_2665_, v_as_2666_, v_sz_boxed_2670_, v_i_boxed_2671_, v_b_2669_);
lean_dec_ref(v_as_2666_);
lean_dec_ref(v_cands_2665_);
return v_res_2672_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3(lean_object* v_00_u03b1_2673_, lean_object* v_n_2674_, lean_object* v_as_2675_, lean_object* v_lo_2676_, lean_object* v_hi_2677_, lean_object* v_w_2678_, lean_object* v_hlo_2679_, lean_object* v_hhi_2680_){
_start:
{
lean_object* v___x_2681_; 
v___x_2681_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(v_n_2674_, v_as_2675_, v_lo_2676_, v_hi_2677_);
return v___x_2681_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___boxed(lean_object* v_00_u03b1_2682_, lean_object* v_n_2683_, lean_object* v_as_2684_, lean_object* v_lo_2685_, lean_object* v_hi_2686_, lean_object* v_w_2687_, lean_object* v_hlo_2688_, lean_object* v_hhi_2689_){
_start:
{
lean_object* v_res_2690_; 
v_res_2690_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3(v_00_u03b1_2682_, v_n_2683_, v_as_2684_, v_lo_2685_, v_hi_2686_, v_w_2687_, v_hlo_2688_, v_hhi_2689_);
lean_dec(v_hi_2686_);
lean_dec(v_n_2683_);
return v_res_2690_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4(lean_object* v_00_u03b1_2691_, lean_object* v_covered_2692_, lean_object* v_cands_2693_, lean_object* v_sorted_2694_, lean_object* v_idx_2695_, lean_object* v_s_2696_){
_start:
{
lean_object* v___x_2697_; 
v___x_2697_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg(v_covered_2692_, v_cands_2693_, v_sorted_2694_, v_idx_2695_, v_s_2696_);
return v___x_2697_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___boxed(lean_object* v_00_u03b1_2698_, lean_object* v_covered_2699_, lean_object* v_cands_2700_, lean_object* v_sorted_2701_, lean_object* v_idx_2702_, lean_object* v_s_2703_){
_start:
{
lean_object* v_res_2704_; 
v_res_2704_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4(v_00_u03b1_2698_, v_covered_2699_, v_cands_2700_, v_sorted_2701_, v_idx_2702_, v_s_2703_);
lean_dec_ref(v_sorted_2701_);
lean_dec_ref(v_cands_2700_);
lean_dec_ref(v_covered_2699_);
return v_res_2704_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5(lean_object* v_00_u03b1_2705_, lean_object* v_as_2706_, lean_object* v_start_2707_, lean_object* v_stop_2708_){
_start:
{
lean_object* v___x_2709_; 
v___x_2709_ = l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg(v_as_2706_, v_start_2707_, v_stop_2708_);
return v___x_2709_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___boxed(lean_object* v_00_u03b1_2710_, lean_object* v_as_2711_, lean_object* v_start_2712_, lean_object* v_stop_2713_){
_start:
{
lean_object* v_res_2714_; 
v_res_2714_ = l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5(v_00_u03b1_2710_, v_as_2711_, v_start_2712_, v_stop_2713_);
lean_dec(v_stop_2713_);
lean_dec(v_start_2712_);
lean_dec_ref(v_as_2711_);
return v_res_2714_;
}
}
LEAN_EXPORT uint64_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6(lean_object* v_00_u03b1_2715_, lean_object* v_covered_2716_, lean_object* v_as_2717_, size_t v_sz_2718_, size_t v_i_2719_, uint64_t v_b_2720_){
_start:
{
uint64_t v___x_2721_; 
v___x_2721_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg(v_covered_2716_, v_as_2717_, v_sz_2718_, v_i_2719_, v_b_2720_);
return v___x_2721_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___boxed(lean_object* v_00_u03b1_2722_, lean_object* v_covered_2723_, lean_object* v_as_2724_, lean_object* v_sz_2725_, lean_object* v_i_2726_, lean_object* v_b_2727_){
_start:
{
size_t v_sz_boxed_2728_; size_t v_i_boxed_2729_; uint64_t v_b_boxed_2730_; uint64_t v_res_2731_; lean_object* v_r_2732_; 
v_sz_boxed_2728_ = lean_unbox_usize(v_sz_2725_);
lean_dec(v_sz_2725_);
v_i_boxed_2729_ = lean_unbox_usize(v_i_2726_);
lean_dec(v_i_2726_);
v_b_boxed_2730_ = lean_unbox_uint64(v_b_2727_);
lean_dec_ref(v_b_2727_);
v_res_2731_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6(v_00_u03b1_2722_, v_covered_2723_, v_as_2724_, v_sz_boxed_2728_, v_i_boxed_2729_, v_b_boxed_2730_);
lean_dec_ref(v_as_2724_);
lean_dec_ref(v_covered_2723_);
v_r_2732_ = lean_box_uint64(v_res_2731_);
return v_r_2732_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3(lean_object* v_00_u03b1_2733_, lean_object* v_n_2734_, lean_object* v_lo_2735_, lean_object* v_hi_2736_, lean_object* v_hhi_2737_, lean_object* v_pivot_2738_, lean_object* v_as_2739_, lean_object* v_i_2740_, lean_object* v_k_2741_, lean_object* v_ilo_2742_, lean_object* v_ik_2743_, lean_object* v_w_2744_){
_start:
{
lean_object* v___x_2745_; 
v___x_2745_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___redArg(v_hi_2736_, v_pivot_2738_, v_as_2739_, v_i_2740_, v_k_2741_);
return v___x_2745_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___boxed(lean_object* v_00_u03b1_2746_, lean_object* v_n_2747_, lean_object* v_lo_2748_, lean_object* v_hi_2749_, lean_object* v_hhi_2750_, lean_object* v_pivot_2751_, lean_object* v_as_2752_, lean_object* v_i_2753_, lean_object* v_k_2754_, lean_object* v_ilo_2755_, lean_object* v_ik_2756_, lean_object* v_w_2757_){
_start:
{
lean_object* v_res_2758_; 
v_res_2758_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3(v_00_u03b1_2746_, v_n_2747_, v_lo_2748_, v_hi_2749_, v_hhi_2750_, v_pivot_2751_, v_as_2752_, v_i_2753_, v_k_2754_, v_ilo_2755_, v_ik_2756_, v_w_2757_);
lean_dec_ref(v_pivot_2751_);
lean_dec(v_hi_2749_);
lean_dec(v_lo_2748_);
lean_dec(v_n_2747_);
return v_res_2758_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5(lean_object* v_00_u03b1_2759_, lean_object* v_covered_2760_, lean_object* v_cands_2761_, lean_object* v_groups_2762_, lean_object* v_hgroups_2763_, lean_object* v_k_2764_, lean_object* v_s_2765_){
_start:
{
lean_object* v___x_2766_; 
v___x_2766_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5___redArg(v_covered_2760_, v_groups_2762_, v_k_2764_, v_s_2765_);
return v___x_2766_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5___boxed(lean_object* v_00_u03b1_2767_, lean_object* v_covered_2768_, lean_object* v_cands_2769_, lean_object* v_groups_2770_, lean_object* v_hgroups_2771_, lean_object* v_k_2772_, lean_object* v_s_2773_){
_start:
{
lean_object* v_res_2774_; 
v_res_2774_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5(v_00_u03b1_2767_, v_covered_2768_, v_cands_2769_, v_groups_2770_, v_hgroups_2771_, v_k_2772_, v_s_2773_);
lean_dec_ref(v_groups_2770_);
lean_dec_ref(v_cands_2769_);
lean_dec_ref(v_covered_2768_);
return v_res_2774_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7(lean_object* v_00_u03b1_2775_, lean_object* v_as_2776_, size_t v_i_2777_, size_t v_stop_2778_, lean_object* v_b_2779_){
_start:
{
lean_object* v___x_2780_; 
v___x_2780_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___redArg(v_as_2776_, v_i_2777_, v_stop_2778_, v_b_2779_);
return v___x_2780_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___boxed(lean_object* v_00_u03b1_2781_, lean_object* v_as_2782_, lean_object* v_i_2783_, lean_object* v_stop_2784_, lean_object* v_b_2785_){
_start:
{
size_t v_i_boxed_2786_; size_t v_stop_boxed_2787_; lean_object* v_res_2788_; 
v_i_boxed_2786_ = lean_unbox_usize(v_i_2783_);
lean_dec(v_i_2783_);
v_stop_boxed_2787_ = lean_unbox_usize(v_stop_2784_);
lean_dec(v_stop_2784_);
v_res_2788_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7(v_00_u03b1_2781_, v_as_2782_, v_i_boxed_2786_, v_stop_boxed_2787_, v_b_2785_);
lean_dec_ref(v_as_2782_);
return v_res_2788_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_collectDuplicates___redArg(lean_object* v_trees_2791_, lean_object* v_covered_2792_){
_start:
{
lean_object* v___x_2793_; lean_object* v___x_2794_; uint8_t v___x_2795_; 
v___x_2793_ = lean_array_get_size(v_trees_2791_);
v___x_2794_ = lean_unsigned_to_nat(2u);
v___x_2795_ = lean_nat_dec_lt(v___x_2793_, v___x_2794_);
if (v___x_2795_ == 0)
{
lean_object* v___x_2796_; lean_object* v___x_2797_; lean_object* v___x_2798_; 
v___x_2796_ = lean_box(0);
v___x_2797_ = ((lean_object*)(l_Lean_ImportedConsts_collectDuplicates___redArg___closed__0));
v___x_2798_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg(v_covered_2792_, v___x_2796_, v_trees_2791_, v___x_2797_);
return v___x_2798_;
}
else
{
lean_object* v___x_2799_; 
v___x_2799_ = ((lean_object*)(l_Lean_ImportedConsts_collectDuplicates___redArg___closed__0));
return v___x_2799_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_collectDuplicates___redArg___boxed(lean_object* v_trees_2800_, lean_object* v_covered_2801_){
_start:
{
lean_object* v_res_2802_; 
v_res_2802_ = l_Lean_ImportedConsts_collectDuplicates___redArg(v_trees_2800_, v_covered_2801_);
lean_dec_ref(v_covered_2801_);
lean_dec_ref(v_trees_2800_);
return v_res_2802_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_collectDuplicates(lean_object* v_00_u03b1_2803_, lean_object* v_trees_2804_, lean_object* v_covered_2805_){
_start:
{
lean_object* v___x_2806_; 
v___x_2806_ = l_Lean_ImportedConsts_collectDuplicates___redArg(v_trees_2804_, v_covered_2805_);
return v___x_2806_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_collectDuplicates___boxed(lean_object* v_00_u03b1_2807_, lean_object* v_trees_2808_, lean_object* v_covered_2809_){
_start:
{
lean_object* v_res_2810_; 
v_res_2810_ = l_Lean_ImportedConsts_collectDuplicates(v_00_u03b1_2807_, v_trees_2808_, v_covered_2809_);
lean_dec_ref(v_covered_2809_);
lean_dec_ref(v_trees_2808_);
return v_res_2810_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg___lam__0(lean_object* v_cs_2811_, lean_object* v_i_2812_, lean_object* v_c_2813_){
_start:
{
lean_object* v___x_2814_; lean_object* v___x_2815_; 
v___x_2814_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2814_, 0, v_i_2812_);
lean_ctor_set(v___x_2814_, 1, v_c_2813_);
v___x_2815_ = lean_array_push(v_cs_2811_, v___x_2814_);
return v___x_2815_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg___lam__0___boxed(lean_object* v_resolve_2816_, lean_object* v_cands_2817_, lean_object* v_x_2818_){
_start:
{
lean_object* v_res_2819_; 
v_res_2819_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg___lam__0(v_resolve_2816_, v_cands_2817_, v_x_2818_);
lean_dec_ref(v_cands_2817_);
return v_res_2819_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg(lean_object* v_resolve_2820_, lean_object* v_key_2821_, lean_object* v_cands_2822_){
_start:
{
lean_object* v___x_2823_; lean_object* v___x_2824_; uint8_t v___x_2825_; 
v___x_2823_ = lean_array_get_size(v_cands_2822_);
v___x_2824_ = lean_unsigned_to_nat(1u);
v___x_2825_ = lean_nat_dec_eq(v___x_2823_, v___x_2824_);
if (v___x_2825_ == 0)
{
lean_object* v___f_2826_; lean_object* v___y_2828_; lean_object* v___x_2831_; lean_object* v_entries_2832_; lean_object* v___x_2833_; lean_object* v___x_2834_; uint8_t v___x_2835_; 
lean_inc_ref(v_cands_2822_);
lean_inc_ref(v_resolve_2820_);
v___f_2826_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_2826_, 0, v_resolve_2820_);
lean_closure_set(v___f_2826_, 1, v_cands_2822_);
v___x_2831_ = lean_unsigned_to_nat(0u);
v_entries_2832_ = l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg(v_cands_2822_, v___x_2831_, v___x_2823_);
lean_dec_ref(v_cands_2822_);
v___x_2833_ = lean_array_get_size(v_entries_2832_);
v___x_2834_ = lean_unsigned_to_nat(2u);
v___x_2835_ = lean_nat_dec_lt(v___x_2833_, v___x_2834_);
if (v___x_2835_ == 0)
{
lean_object* v___x_2836_; 
v___x_2836_ = lean_apply_1(v_resolve_2820_, v_entries_2832_);
v___y_2828_ = v___x_2836_;
goto v___jp_2827_;
}
else
{
uint8_t v___x_2837_; 
lean_dec_ref(v_resolve_2820_);
v___x_2837_ = lean_nat_dec_lt(v___x_2831_, v___x_2833_);
if (v___x_2837_ == 0)
{
lean_object* v___x_2838_; 
lean_dec_ref(v_entries_2832_);
v___x_2838_ = lean_box(0);
v___y_2828_ = v___x_2838_;
goto v___jp_2827_;
}
else
{
lean_object* v___x_2839_; lean_object* v___x_2840_; 
v___x_2839_ = lean_array_fget(v_entries_2832_, v___x_2831_);
lean_dec_ref(v_entries_2832_);
v___x_2840_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2840_, 0, v___x_2839_);
v___y_2828_ = v___x_2840_;
goto v___jp_2827_;
}
}
v___jp_2827_:
{
lean_object* v___x_2829_; lean_object* v___x_2830_; 
v___x_2829_ = lean_mk_thunk(v___f_2826_);
v___x_2830_ = lean_alloc_ctor(2, 3, 0);
lean_ctor_set(v___x_2830_, 0, v_key_2821_);
lean_ctor_set(v___x_2830_, 1, v___y_2828_);
lean_ctor_set(v___x_2830_, 2, v___x_2829_);
return v___x_2830_;
}
}
else
{
lean_object* v___x_2841_; lean_object* v___x_2842_; lean_object* v___x_2843_; lean_object* v_fst_2844_; lean_object* v_snd_2845_; lean_object* v___x_2847_; uint8_t v_isShared_2848_; uint8_t v_isSharedCheck_2852_; 
lean_dec(v_key_2821_);
lean_dec_ref(v_resolve_2820_);
v___x_2841_ = lean_unsigned_to_nat(0u);
v___x_2842_ = lean_obj_once(&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0, &l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0_once, _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0);
v___x_2843_ = lean_array_get(v___x_2842_, v_cands_2822_, v___x_2841_);
lean_dec_ref(v_cands_2822_);
v_fst_2844_ = lean_ctor_get(v___x_2843_, 0);
v_snd_2845_ = lean_ctor_get(v___x_2843_, 1);
v_isSharedCheck_2852_ = !lean_is_exclusive(v___x_2843_);
if (v_isSharedCheck_2852_ == 0)
{
v___x_2847_ = v___x_2843_;
v_isShared_2848_ = v_isSharedCheck_2852_;
goto v_resetjp_2846_;
}
else
{
lean_inc(v_snd_2845_);
lean_inc(v_fst_2844_);
lean_dec(v___x_2843_);
v___x_2847_ = lean_box(0);
v_isShared_2848_ = v_isSharedCheck_2852_;
goto v_resetjp_2846_;
}
v_resetjp_2846_:
{
lean_object* v___x_2850_; 
if (v_isShared_2848_ == 0)
{
v___x_2850_ = v___x_2847_;
goto v_reusejp_2849_;
}
else
{
lean_object* v_reuseFailAlloc_2851_; 
v_reuseFailAlloc_2851_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2851_, 0, v_fst_2844_);
lean_ctor_set(v_reuseFailAlloc_2851_, 1, v_snd_2845_);
v___x_2850_ = v_reuseFailAlloc_2851_;
goto v_reusejp_2849_;
}
v_reusejp_2849_:
{
return v___x_2850_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___redArg(lean_object* v_resolve_2853_, lean_object* v_groups_2854_, lean_object* v_k_2855_, lean_object* v_s_2856_){
_start:
{
lean_object* v___x_2857_; uint8_t v___x_2858_; 
v___x_2857_ = lean_array_get_size(v_groups_2854_);
v___x_2858_ = lean_nat_dec_lt(v_k_2855_, v___x_2857_);
if (v___x_2858_ == 0)
{
lean_dec(v_k_2855_);
lean_dec_ref(v_resolve_2853_);
return v_s_2856_;
}
else
{
lean_object* v___x_2859_; lean_object* v___x_2860_; lean_object* v_g_2861_; lean_object* v___x_2862_; lean_object* v___x_2863_; lean_object* v___y_2865_; lean_object* v___x_2869_; uint8_t v___x_2870_; 
v___x_2859_ = lean_unsigned_to_nat(0u);
v___x_2860_ = lean_obj_once(&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0, &l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0_once, _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0);
v_g_2861_ = lean_array_fget_borrowed(v_groups_2854_, v_k_2855_);
v___x_2862_ = lean_unsigned_to_nat(1u);
v___x_2863_ = lean_nat_add(v_k_2855_, v___x_2862_);
lean_dec(v_k_2855_);
v___x_2869_ = lean_array_get_size(v_g_2861_);
v___x_2870_ = lean_nat_dec_eq(v___x_2869_, v___x_2862_);
if (v___x_2870_ == 0)
{
lean_object* v___x_2871_; lean_object* v_snd_2872_; lean_object* v_key_2873_; 
v___x_2871_ = lean_array_get_borrowed(v___x_2860_, v_g_2861_, v___x_2859_);
v_snd_2872_ = lean_ctor_get(v___x_2871_, 1);
v_key_2873_ = lean_ctor_get(v_snd_2872_, 0);
lean_inc(v_key_2873_);
v___y_2865_ = v_key_2873_;
goto v___jp_2864_;
}
else
{
lean_object* v___x_2874_; lean_object* v_fst_2875_; lean_object* v_snd_2876_; lean_object* v___x_2878_; uint8_t v_isShared_2879_; uint8_t v_isSharedCheck_2885_; 
v___x_2874_ = lean_array_get(v___x_2860_, v_g_2861_, v___x_2859_);
v_fst_2875_ = lean_ctor_get(v___x_2874_, 0);
v_snd_2876_ = lean_ctor_get(v___x_2874_, 1);
v_isSharedCheck_2885_ = !lean_is_exclusive(v___x_2874_);
if (v_isSharedCheck_2885_ == 0)
{
v___x_2878_ = v___x_2874_;
v_isShared_2879_ = v_isSharedCheck_2885_;
goto v_resetjp_2877_;
}
else
{
lean_inc(v_snd_2876_);
lean_inc(v_fst_2875_);
lean_dec(v___x_2874_);
v___x_2878_ = lean_box(0);
v_isShared_2879_ = v_isSharedCheck_2885_;
goto v_resetjp_2877_;
}
v_resetjp_2877_:
{
lean_object* v___x_2881_; 
if (v_isShared_2879_ == 0)
{
v___x_2881_ = v___x_2878_;
goto v_reusejp_2880_;
}
else
{
lean_object* v_reuseFailAlloc_2884_; 
v_reuseFailAlloc_2884_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2884_, 0, v_fst_2875_);
lean_ctor_set(v_reuseFailAlloc_2884_, 1, v_snd_2876_);
v___x_2881_ = v_reuseFailAlloc_2884_;
goto v_reusejp_2880_;
}
v_reusejp_2880_:
{
lean_object* v___x_2882_; 
v___x_2882_ = lean_array_push(v_s_2856_, v___x_2881_);
v_k_2855_ = v___x_2863_;
v_s_2856_ = v___x_2882_;
goto _start;
}
}
}
v___jp_2864_:
{
lean_object* v___x_2866_; lean_object* v___x_2867_; 
lean_inc(v_g_2861_);
lean_inc_ref(v_resolve_2853_);
v___x_2866_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg(v_resolve_2853_, v___y_2865_, v_g_2861_);
v___x_2867_ = lean_array_push(v_s_2856_, v___x_2866_);
v_k_2855_ = v___x_2863_;
v_s_2856_ = v___x_2867_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg(lean_object* v_resolve_2886_, lean_object* v_cands_2887_, lean_object* v_sorted_2888_, lean_object* v_idx_2889_, lean_object* v_s_2890_){
_start:
{
lean_object* v___x_2891_; uint8_t v___x_2892_; 
v___x_2891_ = lean_array_get_size(v_sorted_2888_);
v___x_2892_ = lean_nat_dec_lt(v_idx_2889_, v___x_2891_);
if (v___x_2892_ == 0)
{
lean_dec(v_idx_2889_);
lean_dec_ref(v_resolve_2886_);
return v_s_2890_;
}
else
{
lean_object* v___x_2893_; uint64_t v_hash_2894_; lean_object* v_idx_2895_; lean_object* v_c_2896_; lean_object* v___x_2897_; lean_object* v_idx_2898_; uint8_t v___x_2899_; 
v___x_2893_ = lean_array_fget_borrowed(v_sorted_2888_, v_idx_2889_);
v_hash_2894_ = lean_ctor_get_uint64(v___x_2893_, sizeof(void*)*2);
v_idx_2895_ = lean_ctor_get(v___x_2893_, 0);
v_c_2896_ = lean_ctor_get(v___x_2893_, 1);
v___x_2897_ = lean_unsigned_to_nat(1u);
v_idx_2898_ = lean_nat_add(v_idx_2889_, v___x_2897_);
lean_dec(v_idx_2889_);
v___x_2899_ = lean_nat_dec_lt(v_idx_2898_, v___x_2891_);
if (v___x_2899_ == 0)
{
lean_object* v___x_2900_; 
lean_inc_ref(v_c_2896_);
lean_inc(v_idx_2895_);
v___x_2900_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg___lam__0(v_s_2890_, v_idx_2895_, v_c_2896_);
v_idx_2889_ = v_idx_2898_;
v_s_2890_ = v___x_2900_;
goto _start;
}
else
{
lean_object* v___x_2902_; uint64_t v_hash_2903_; uint8_t v___x_2904_; 
v___x_2902_ = lean_array_fget_borrowed(v_sorted_2888_, v_idx_2898_);
v_hash_2903_ = lean_ctor_get_uint64(v___x_2902_, sizeof(void*)*2);
v___x_2904_ = lean_uint64_dec_eq(v_hash_2903_, v_hash_2894_);
if (v___x_2904_ == 0)
{
lean_object* v___x_2905_; 
lean_inc_ref(v_c_2896_);
lean_inc(v_idx_2895_);
v___x_2905_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg___lam__0(v_s_2890_, v_idx_2895_, v_c_2896_);
v_idx_2889_ = v_idx_2898_;
v_s_2890_ = v___x_2905_;
goto _start;
}
else
{
lean_object* v___x_2907_; lean_object* v___x_2908_; lean_object* v___x_2909_; lean_object* v___x_2910_; lean_object* v_val_2911_; lean_object* v_fst_2912_; lean_object* v_snd_2913_; lean_object* v___x_2914_; lean_object* v___x_2915_; 
lean_inc_ref(v_c_2896_);
lean_inc(v_idx_2895_);
v___x_2907_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2907_, 0, v_idx_2895_);
lean_ctor_set(v___x_2907_, 1, v_c_2896_);
v___x_2908_ = lean_mk_empty_array_with_capacity(v___x_2897_);
lean_inc_ref(v___x_2908_);
v___x_2909_ = lean_array_push(v___x_2908_, v___x_2907_);
v___x_2910_ = lean_array_push(v___x_2908_, v___x_2909_);
v_val_2911_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(v_sorted_2888_, v_hash_2894_, v_idx_2898_, v___x_2910_);
v_fst_2912_ = lean_ctor_get(v_val_2911_, 0);
lean_inc(v_fst_2912_);
v_snd_2913_ = lean_ctor_get(v_val_2911_, 1);
lean_inc(v_snd_2913_);
lean_dec_ref(v_val_2911_);
v___x_2914_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_resolve_2886_);
v___x_2915_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___redArg(v_resolve_2886_, v_fst_2912_, v___x_2914_, v_s_2890_);
lean_dec(v_fst_2912_);
v_idx_2889_ = v_snd_2913_;
v_s_2890_ = v___x_2915_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg(lean_object* v_resolve_2917_, lean_object* v_cands_2918_){
_start:
{
lean_object* v___x_2919_; lean_object* v___x_2920_; size_t v_sz_2921_; size_t v___x_2922_; lean_object* v___x_2923_; lean_object* v___x_2924_; lean_object* v___x_2925_; lean_object* v___x_2926_; lean_object* v___y_2928_; lean_object* v___y_2929_; uint8_t v___x_2932_; 
v___x_2919_ = lean_unsigned_to_nat(0u);
v___x_2920_ = ((lean_object*)(l_Lean_instInhabitedImportedTree___redArg___closed__0));
v_sz_2921_ = lean_array_size(v_cands_2918_);
v___x_2922_ = ((size_t)0ULL);
v___x_2923_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg(v_cands_2918_, v_sz_2921_, v___x_2922_, v___x_2919_);
v___x_2924_ = lean_mk_empty_array_with_capacity(v___x_2923_);
lean_dec(v___x_2923_);
v___x_2925_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg(v_cands_2918_, v_cands_2918_, v_sz_2921_, v___x_2922_, v___x_2924_);
v___x_2926_ = lean_array_get_size(v___x_2925_);
v___x_2932_ = lean_nat_dec_eq(v___x_2926_, v___x_2919_);
if (v___x_2932_ == 0)
{
lean_object* v___x_2933_; lean_object* v___x_2934_; lean_object* v___y_2936_; uint8_t v___x_2938_; 
v___x_2933_ = lean_unsigned_to_nat(1u);
v___x_2934_ = lean_nat_sub(v___x_2926_, v___x_2933_);
v___x_2938_ = lean_nat_dec_le(v___x_2919_, v___x_2934_);
if (v___x_2938_ == 0)
{
lean_inc(v___x_2934_);
v___y_2936_ = v___x_2934_;
goto v___jp_2935_;
}
else
{
v___y_2936_ = v___x_2919_;
goto v___jp_2935_;
}
v___jp_2935_:
{
uint8_t v___x_2937_; 
v___x_2937_ = lean_nat_dec_le(v___y_2936_, v___x_2934_);
if (v___x_2937_ == 0)
{
lean_dec(v___x_2934_);
lean_inc(v___y_2936_);
v___y_2928_ = v___y_2936_;
v___y_2929_ = v___y_2936_;
goto v___jp_2927_;
}
else
{
v___y_2928_ = v___y_2936_;
v___y_2929_ = v___x_2934_;
goto v___jp_2927_;
}
}
}
else
{
lean_object* v___x_2939_; 
v___x_2939_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg(v_resolve_2917_, v_cands_2918_, v___x_2925_, v___x_2919_, v___x_2920_);
lean_dec_ref(v___x_2925_);
return v___x_2939_;
}
v___jp_2927_:
{
lean_object* v___x_2930_; lean_object* v___x_2931_; 
v___x_2930_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(v___x_2926_, v___x_2925_, v___y_2928_, v___y_2929_);
lean_dec(v___y_2929_);
v___x_2931_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg(v_resolve_2917_, v_cands_2918_, v___x_2930_, v___x_2919_, v___x_2920_);
lean_dec_ref(v___x_2930_);
return v___x_2931_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg___lam__0(lean_object* v_resolve_2940_, lean_object* v_cands_2941_, lean_object* v_x_2942_){
_start:
{
lean_object* v___x_2943_; 
v___x_2943_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg(v_resolve_2940_, v_cands_2941_);
return v___x_2943_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg___boxed(lean_object* v_resolve_2944_, lean_object* v_cands_2945_){
_start:
{
lean_object* v_res_2946_; 
v_res_2946_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg(v_resolve_2944_, v_cands_2945_);
lean_dec_ref(v_cands_2945_);
return v_res_2946_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg___boxed(lean_object* v_resolve_2947_, lean_object* v_cands_2948_, lean_object* v_sorted_2949_, lean_object* v_idx_2950_, lean_object* v_s_2951_){
_start:
{
lean_object* v_res_2952_; 
v_res_2952_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg(v_resolve_2947_, v_cands_2948_, v_sorted_2949_, v_idx_2950_, v_s_2951_);
lean_dec_ref(v_sorted_2949_);
lean_dec_ref(v_cands_2948_);
return v_res_2952_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___redArg___boxed(lean_object* v_resolve_2953_, lean_object* v_groups_2954_, lean_object* v_k_2955_, lean_object* v_s_2956_){
_start:
{
lean_object* v_res_2957_; 
v_res_2957_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___redArg(v_resolve_2953_, v_groups_2954_, v_k_2955_, v_s_2956_);
lean_dec_ref(v_groups_2954_);
return v_res_2957_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy(lean_object* v_00_u03b1_2958_, lean_object* v_resolve_2959_, lean_object* v_cands_2960_){
_start:
{
lean_object* v___x_2961_; 
v___x_2961_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg(v_resolve_2959_, v_cands_2960_);
return v___x_2961_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___boxed(lean_object* v_00_u03b1_2962_, lean_object* v_resolve_2963_, lean_object* v_cands_2964_){
_start:
{
lean_object* v_res_2965_; 
v_res_2965_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy(v_00_u03b1_2962_, v_resolve_2963_, v_cands_2964_);
lean_dec_ref(v_cands_2964_);
return v_res_2965_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy(lean_object* v_00_u03b1_2966_, lean_object* v_resolve_2967_, lean_object* v_key_2968_, lean_object* v_cands_2969_){
_start:
{
lean_object* v___x_2970_; 
v___x_2970_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg(v_resolve_2967_, v_key_2968_, v_cands_2969_);
return v___x_2970_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0(lean_object* v_00_u03b1_2971_, lean_object* v_resolve_2972_, lean_object* v_cands_2973_, lean_object* v_sorted_2974_, lean_object* v_idx_2975_, lean_object* v_s_2976_){
_start:
{
lean_object* v___x_2977_; 
v___x_2977_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg(v_resolve_2972_, v_cands_2973_, v_sorted_2974_, v_idx_2975_, v_s_2976_);
return v___x_2977_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___boxed(lean_object* v_00_u03b1_2978_, lean_object* v_resolve_2979_, lean_object* v_cands_2980_, lean_object* v_sorted_2981_, lean_object* v_idx_2982_, lean_object* v_s_2983_){
_start:
{
lean_object* v_res_2984_; 
v_res_2984_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0(v_00_u03b1_2978_, v_resolve_2979_, v_cands_2980_, v_sorted_2981_, v_idx_2982_, v_s_2983_);
lean_dec_ref(v_sorted_2981_);
lean_dec_ref(v_cands_2980_);
return v_res_2984_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0(lean_object* v_00_u03b1_2985_, lean_object* v_resolve_2986_, lean_object* v_cands_2987_, lean_object* v_groups_2988_, lean_object* v_hgroups_2989_, lean_object* v_k_2990_, lean_object* v_s_2991_){
_start:
{
lean_object* v___x_2992_; 
v___x_2992_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___redArg(v_resolve_2986_, v_groups_2988_, v_k_2990_, v_s_2991_);
return v___x_2992_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___boxed(lean_object* v_00_u03b1_2993_, lean_object* v_resolve_2994_, lean_object* v_cands_2995_, lean_object* v_groups_2996_, lean_object* v_hgroups_2997_, lean_object* v_k_2998_, lean_object* v_s_2999_){
_start:
{
lean_object* v_res_3000_; 
v_res_3000_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0(v_00_u03b1_2993_, v_resolve_2994_, v_cands_2995_, v_groups_2996_, v_hgroups_2997_, v_k_2998_, v_s_2999_);
lean_dec_ref(v_groups_2996_);
lean_dec_ref(v_cands_2995_);
return v_res_3000_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_mergeModuleTreesLazy___redArg(lean_object* v_trees_3001_, lean_object* v_resolve_3002_){
_start:
{
lean_object* v___x_3003_; lean_object* v___x_3004_; lean_object* v___x_3005_; lean_object* v___x_3006_; 
v___x_3003_ = lean_box(0);
v___x_3004_ = lean_box(0);
v___x_3005_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg(v_resolve_3002_, v___x_3004_, v_trees_3001_);
v___x_3006_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3006_, 0, v___x_3003_);
lean_ctor_set(v___x_3006_, 1, v___x_3005_);
return v___x_3006_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_mergeModuleTreesLazy(lean_object* v_00_u03b1_3007_, lean_object* v_trees_3008_, lean_object* v_resolve_3009_){
_start:
{
lean_object* v___x_3010_; 
v___x_3010_ = l_Lean_ImportedConsts_mergeModuleTreesLazy___redArg(v_trees_3008_, v_resolve_3009_);
return v___x_3010_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___redArg(lean_object* v_n_3012_, lean_object* v_f_3013_, lean_object* v_a_3014_){
_start:
{
switch(lean_obj_tag(v_a_3014_))
{
case 0:
{
lean_dec_ref(v_f_3013_);
return v_a_3014_;
}
case 1:
{
lean_object* v_key_3015_; lean_object* v_entry_x3f_3016_; lean_object* v_children_3017_; lean_object* v___x_3018_; lean_object* v___x_3019_; lean_object* v___x_3020_; 
v_key_3015_ = lean_ctor_get(v_a_3014_, 0);
v_entry_x3f_3016_ = lean_ctor_get(v_a_3014_, 1);
v_children_3017_ = lean_ctor_get(v_a_3014_, 2);
v___x_3018_ = lean_obj_once(&l_Lean_instInhabitedImportedTree___closed__0, &l_Lean_instInhabitedImportedTree___closed__0_once, _init_l_Lean_instInhabitedImportedTree___closed__0);
v___x_3019_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___redArg___closed__0));
v___x_3020_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___redArg(v___x_3018_, v_children_3017_, v___x_3019_, v_n_3012_);
if (lean_obj_tag(v___x_3020_) == 0)
{
lean_dec_ref(v_f_3013_);
return v_a_3014_;
}
else
{
lean_object* v_val_3021_; lean_object* v___x_3022_; uint8_t v___x_3023_; 
v_val_3021_ = lean_ctor_get(v___x_3020_, 0);
lean_inc(v_val_3021_);
lean_dec_ref_known(v___x_3020_, 1);
v___x_3022_ = lean_array_get_size(v_children_3017_);
v___x_3023_ = lean_nat_dec_lt(v_val_3021_, v___x_3022_);
if (v___x_3023_ == 0)
{
lean_dec(v_val_3021_);
lean_dec_ref(v_f_3013_);
return v_a_3014_;
}
else
{
lean_object* v___x_3025_; uint8_t v_isShared_3026_; uint8_t v_isSharedCheck_3035_; 
lean_inc_ref(v_children_3017_);
lean_inc(v_entry_x3f_3016_);
lean_inc(v_key_3015_);
v_isSharedCheck_3035_ = !lean_is_exclusive(v_a_3014_);
if (v_isSharedCheck_3035_ == 0)
{
lean_object* v_unused_3036_; lean_object* v_unused_3037_; lean_object* v_unused_3038_; 
v_unused_3036_ = lean_ctor_get(v_a_3014_, 2);
lean_dec(v_unused_3036_);
v_unused_3037_ = lean_ctor_get(v_a_3014_, 1);
lean_dec(v_unused_3037_);
v_unused_3038_ = lean_ctor_get(v_a_3014_, 0);
lean_dec(v_unused_3038_);
v___x_3025_ = v_a_3014_;
v_isShared_3026_ = v_isSharedCheck_3035_;
goto v_resetjp_3024_;
}
else
{
lean_dec(v_a_3014_);
v___x_3025_ = lean_box(0);
v_isShared_3026_ = v_isSharedCheck_3035_;
goto v_resetjp_3024_;
}
v_resetjp_3024_:
{
lean_object* v_v_3027_; lean_object* v___x_3028_; lean_object* v_xs_x27_3029_; lean_object* v___x_3030_; lean_object* v___x_3031_; lean_object* v___x_3033_; 
v_v_3027_ = lean_array_fget(v_children_3017_, v_val_3021_);
v___x_3028_ = lean_box(0);
v_xs_x27_3029_ = lean_array_fset(v_children_3017_, v_val_3021_, v___x_3028_);
v___x_3030_ = lean_apply_1(v_f_3013_, v_v_3027_);
v___x_3031_ = lean_array_fset(v_xs_x27_3029_, v_val_3021_, v___x_3030_);
lean_dec(v_val_3021_);
if (v_isShared_3026_ == 0)
{
lean_ctor_set(v___x_3025_, 2, v___x_3031_);
v___x_3033_ = v___x_3025_;
goto v_reusejp_3032_;
}
else
{
lean_object* v_reuseFailAlloc_3034_; 
v_reuseFailAlloc_3034_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3034_, 0, v_key_3015_);
lean_ctor_set(v_reuseFailAlloc_3034_, 1, v_entry_x3f_3016_);
lean_ctor_set(v_reuseFailAlloc_3034_, 2, v___x_3031_);
v___x_3033_ = v_reuseFailAlloc_3034_;
goto v_reusejp_3032_;
}
v_reusejp_3032_:
{
return v___x_3033_;
}
}
}
}
}
default: 
{
lean_object* v_key_3039_; lean_object* v_entry_x3f_3040_; lean_object* v_children_3041_; lean_object* v___x_3043_; uint8_t v_isShared_3044_; uint8_t v_isSharedCheck_3050_; 
v_key_3039_ = lean_ctor_get(v_a_3014_, 0);
v_entry_x3f_3040_ = lean_ctor_get(v_a_3014_, 1);
v_children_3041_ = lean_ctor_get(v_a_3014_, 2);
v_isSharedCheck_3050_ = !lean_is_exclusive(v_a_3014_);
if (v_isSharedCheck_3050_ == 0)
{
v___x_3043_ = v_a_3014_;
v_isShared_3044_ = v_isSharedCheck_3050_;
goto v_resetjp_3042_;
}
else
{
lean_inc(v_children_3041_);
lean_inc(v_entry_x3f_3040_);
lean_inc(v_key_3039_);
lean_dec(v_a_3014_);
v___x_3043_ = lean_box(0);
v_isShared_3044_ = v_isSharedCheck_3050_;
goto v_resetjp_3042_;
}
v_resetjp_3042_:
{
lean_object* v___x_3045_; lean_object* v___x_3047_; 
v___x_3045_ = lean_thunk_get_own(v_children_3041_);
lean_dec_ref(v_children_3041_);
if (v_isShared_3044_ == 0)
{
lean_ctor_set_tag(v___x_3043_, 1);
lean_ctor_set(v___x_3043_, 2, v___x_3045_);
v___x_3047_ = v___x_3043_;
goto v_reusejp_3046_;
}
else
{
lean_object* v_reuseFailAlloc_3049_; 
v_reuseFailAlloc_3049_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3049_, 0, v_key_3039_);
lean_ctor_set(v_reuseFailAlloc_3049_, 1, v_entry_x3f_3040_);
lean_ctor_set(v_reuseFailAlloc_3049_, 2, v___x_3045_);
v___x_3047_ = v_reuseFailAlloc_3049_;
goto v_reusejp_3046_;
}
v_reusejp_3046_:
{
v_a_3014_ = v___x_3047_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___redArg___boxed(lean_object* v_n_3051_, lean_object* v_f_3052_, lean_object* v_a_3053_){
_start:
{
lean_object* v_res_3054_; 
v_res_3054_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___redArg(v_n_3051_, v_f_3052_, v_a_3053_);
lean_dec(v_n_3051_);
return v_res_3054_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild(lean_object* v_00_u03b1_3055_, lean_object* v_n_3056_, lean_object* v_f_3057_, lean_object* v_a_3058_){
_start:
{
lean_object* v___x_3059_; 
v___x_3059_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___redArg(v_n_3056_, v_f_3057_, v_a_3058_);
return v___x_3059_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___boxed(lean_object* v_00_u03b1_3060_, lean_object* v_n_3061_, lean_object* v_f_3062_, lean_object* v_a_3063_){
_start:
{
lean_object* v_res_3064_; 
v_res_3064_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild(v_00_u03b1_3060_, v_n_3061_, v_f_3062_, v_a_3063_);
lean_dec(v_n_3061_);
return v_res_3064_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt___redArg(lean_object* v_t_3065_, lean_object* v_n_3066_, lean_object* v_f_3067_){
_start:
{
if (lean_obj_tag(v_n_3066_) == 0)
{
lean_object* v___x_3068_; 
v___x_3068_ = lean_apply_1(v_f_3067_, v_t_3065_);
return v___x_3068_;
}
else
{
lean_object* v_pre_3069_; lean_object* v___x_3070_; 
v_pre_3069_ = lean_ctor_get(v_n_3066_, 0);
lean_inc(v_pre_3069_);
v___x_3070_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___boxed), 4, 3);
lean_closure_set(v___x_3070_, 0, lean_box(0));
lean_closure_set(v___x_3070_, 1, v_n_3066_);
lean_closure_set(v___x_3070_, 2, v_f_3067_);
v_n_3066_ = v_pre_3069_;
v_f_3067_ = v___x_3070_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt(lean_object* v_00_u03b1_3072_, lean_object* v_t_3073_, lean_object* v_n_3074_, lean_object* v_f_3075_){
_start:
{
lean_object* v___x_3076_; 
v___x_3076_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt___redArg(v_t_3073_, v_n_3074_, v_f_3075_);
return v___x_3076_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__2(lean_object* v___f_3077_, lean_object* v_____x_3078_){
_start:
{
lean_object* v___x_3079_; lean_object* v___x_3080_; 
v___x_3079_ = lean_box(0);
v___x_3080_ = lean_apply_2(v___f_3077_, v___x_3079_, v_____x_3078_);
return v___x_3080_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4(lean_object* v_toApplicative_3081_, lean_object* v_children_3082_, lean_object* v_inst_3083_, lean_object* v___f_3084_, lean_object* v_____r_3085_, lean_object* v_s_3086_){
_start:
{
lean_object* v_toPure_3087_; lean_object* v___x_3088_; lean_object* v___x_3089_; lean_object* v___x_3090_; uint8_t v___x_3091_; 
v_toPure_3087_ = lean_ctor_get(v_toApplicative_3081_, 1);
lean_inc(v_toPure_3087_);
lean_dec_ref(v_toApplicative_3081_);
v___x_3088_ = lean_thunk_get_own(v_children_3082_);
v___x_3089_ = lean_unsigned_to_nat(0u);
v___x_3090_ = lean_array_get_size(v___x_3088_);
v___x_3091_ = lean_nat_dec_lt(v___x_3089_, v___x_3090_);
if (v___x_3091_ == 0)
{
lean_object* v___x_3092_; 
lean_dec(v___x_3088_);
lean_dec(v___f_3084_);
lean_dec_ref(v_inst_3083_);
v___x_3092_ = lean_apply_2(v_toPure_3087_, lean_box(0), v_s_3086_);
return v___x_3092_;
}
else
{
size_t v___x_3093_; size_t v___x_3094_; lean_object* v___x_3095_; 
lean_dec(v_toPure_3087_);
v___x_3093_ = ((size_t)0ULL);
v___x_3094_ = lean_usize_of_nat(v___x_3090_);
v___x_3095_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_3083_, v___f_3084_, v___x_3088_, v___x_3093_, v___x_3094_, v_s_3086_);
return v___x_3095_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4___boxed(lean_object* v_toApplicative_3096_, lean_object* v_children_3097_, lean_object* v_inst_3098_, lean_object* v___f_3099_, lean_object* v_____r_3100_, lean_object* v_s_3101_){
_start:
{
lean_object* v_res_3102_; 
v_res_3102_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4(v_toApplicative_3096_, v_children_3097_, v_inst_3098_, v___f_3099_, v_____r_3100_, v_s_3101_);
lean_dec_ref(v_children_3097_);
return v_res_3102_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__1(lean_object* v_toApplicative_3103_, lean_object* v_children_3104_, lean_object* v_inst_3105_, lean_object* v___f_3106_, lean_object* v_____r_3107_, lean_object* v_s_3108_){
_start:
{
lean_object* v_toPure_3109_; lean_object* v___x_3110_; lean_object* v___x_3111_; uint8_t v___x_3112_; 
v_toPure_3109_ = lean_ctor_get(v_toApplicative_3103_, 1);
lean_inc(v_toPure_3109_);
lean_dec_ref(v_toApplicative_3103_);
v___x_3110_ = lean_unsigned_to_nat(0u);
v___x_3111_ = lean_array_get_size(v_children_3104_);
v___x_3112_ = lean_nat_dec_lt(v___x_3110_, v___x_3111_);
if (v___x_3112_ == 0)
{
lean_object* v___x_3113_; 
lean_dec(v___f_3106_);
lean_dec_ref(v_inst_3105_);
lean_dec_ref(v_children_3104_);
v___x_3113_ = lean_apply_2(v_toPure_3109_, lean_box(0), v_s_3108_);
return v___x_3113_;
}
else
{
size_t v___x_3114_; size_t v___x_3115_; lean_object* v___x_3116_; 
lean_dec(v_toPure_3109_);
v___x_3114_ = ((size_t)0ULL);
v___x_3115_ = lean_usize_of_nat(v___x_3111_);
v___x_3116_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_3105_, v___f_3106_, v_children_3104_, v___x_3114_, v___x_3115_, v_s_3108_);
return v___x_3116_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg(lean_object* v_inst_3117_, lean_object* v_t_3118_, lean_object* v_f_3119_, lean_object* v_init_3120_){
_start:
{
switch(lean_obj_tag(v_t_3118_))
{
case 0:
{
lean_object* v_tree_3121_; lean_object* v___x_3122_; 
v_tree_3121_ = lean_ctor_get(v_t_3118_, 1);
lean_inc_ref(v_tree_3121_);
lean_dec_ref_known(v_t_3118_, 2);
v___x_3122_ = l_Lean_ConstTrie_foldlM___redArg(v_inst_3117_, v_tree_3121_, v_f_3119_, v_init_3120_);
return v___x_3122_;
}
case 1:
{
lean_object* v_toApplicative_3123_; lean_object* v_toBind_3124_; lean_object* v_key_3125_; lean_object* v_entry_x3f_3126_; lean_object* v_children_3127_; lean_object* v___f_3128_; lean_object* v___f_3129_; 
v_toApplicative_3123_ = lean_ctor_get(v_inst_3117_, 0);
lean_inc_ref_n(v_toApplicative_3123_, 2);
v_toBind_3124_ = lean_ctor_get(v_inst_3117_, 1);
v_key_3125_ = lean_ctor_get(v_t_3118_, 0);
lean_inc(v_key_3125_);
v_entry_x3f_3126_ = lean_ctor_get(v_t_3118_, 1);
lean_inc(v_entry_x3f_3126_);
v_children_3127_ = lean_ctor_get(v_t_3118_, 2);
lean_inc_ref_n(v_children_3127_, 2);
lean_dec_ref_known(v_t_3118_, 3);
lean_inc(v_f_3119_);
lean_inc_ref_n(v_inst_3117_, 2);
v___f_3128_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__0), 4, 2);
lean_closure_set(v___f_3128_, 0, v_inst_3117_);
lean_closure_set(v___f_3128_, 1, v_f_3119_);
lean_inc_ref(v___f_3128_);
v___f_3129_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__1), 6, 4);
lean_closure_set(v___f_3129_, 0, v_toApplicative_3123_);
lean_closure_set(v___f_3129_, 1, v_children_3127_);
lean_closure_set(v___f_3129_, 2, v_inst_3117_);
lean_closure_set(v___f_3129_, 3, v___f_3128_);
if (lean_obj_tag(v_entry_x3f_3126_) == 1)
{
lean_object* v_val_3130_; lean_object* v_fst_3131_; lean_object* v___f_3132_; lean_object* v___x_3133_; lean_object* v___x_3134_; 
lean_inc(v_toBind_3124_);
lean_dec_ref(v___f_3128_);
lean_dec_ref(v_children_3127_);
lean_dec_ref(v_toApplicative_3123_);
lean_dec_ref(v_inst_3117_);
v_val_3130_ = lean_ctor_get(v_entry_x3f_3126_, 0);
lean_inc(v_val_3130_);
lean_dec_ref_known(v_entry_x3f_3126_, 1);
v_fst_3131_ = lean_ctor_get(v_val_3130_, 0);
lean_inc(v_fst_3131_);
lean_dec(v_val_3130_);
v___f_3132_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__2), 2, 1);
lean_closure_set(v___f_3132_, 0, v___f_3129_);
v___x_3133_ = lean_apply_3(v_f_3119_, v_init_3120_, v_key_3125_, v_fst_3131_);
v___x_3134_ = lean_apply_4(v_toBind_3124_, lean_box(0), lean_box(0), v___x_3133_, v___f_3132_);
return v___x_3134_;
}
else
{
lean_object* v___x_3135_; lean_object* v___x_3136_; 
lean_dec_ref(v___f_3129_);
lean_dec(v_entry_x3f_3126_);
lean_dec(v_key_3125_);
lean_dec(v_f_3119_);
v___x_3135_ = lean_box(0);
v___x_3136_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__1(v_toApplicative_3123_, v_children_3127_, v_inst_3117_, v___f_3128_, v___x_3135_, v_init_3120_);
return v___x_3136_;
}
}
default: 
{
lean_object* v_toApplicative_3137_; lean_object* v_toBind_3138_; lean_object* v_key_3139_; lean_object* v_entry_x3f_3140_; lean_object* v_children_3141_; lean_object* v___f_3142_; lean_object* v___f_3143_; 
v_toApplicative_3137_ = lean_ctor_get(v_inst_3117_, 0);
lean_inc_ref_n(v_toApplicative_3137_, 2);
v_toBind_3138_ = lean_ctor_get(v_inst_3117_, 1);
v_key_3139_ = lean_ctor_get(v_t_3118_, 0);
lean_inc(v_key_3139_);
v_entry_x3f_3140_ = lean_ctor_get(v_t_3118_, 1);
lean_inc(v_entry_x3f_3140_);
v_children_3141_ = lean_ctor_get(v_t_3118_, 2);
lean_inc_ref_n(v_children_3141_, 2);
lean_dec_ref_known(v_t_3118_, 3);
lean_inc(v_f_3119_);
lean_inc_ref_n(v_inst_3117_, 2);
v___f_3142_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__0), 4, 2);
lean_closure_set(v___f_3142_, 0, v_inst_3117_);
lean_closure_set(v___f_3142_, 1, v_f_3119_);
lean_inc_ref(v___f_3142_);
v___f_3143_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4___boxed), 6, 4);
lean_closure_set(v___f_3143_, 0, v_toApplicative_3137_);
lean_closure_set(v___f_3143_, 1, v_children_3141_);
lean_closure_set(v___f_3143_, 2, v_inst_3117_);
lean_closure_set(v___f_3143_, 3, v___f_3142_);
if (lean_obj_tag(v_entry_x3f_3140_) == 1)
{
lean_object* v_val_3144_; lean_object* v_fst_3145_; lean_object* v___f_3146_; lean_object* v___x_3147_; lean_object* v___x_3148_; 
lean_inc(v_toBind_3138_);
lean_dec_ref(v___f_3142_);
lean_dec_ref(v_children_3141_);
lean_dec_ref(v_toApplicative_3137_);
lean_dec_ref(v_inst_3117_);
v_val_3144_ = lean_ctor_get(v_entry_x3f_3140_, 0);
lean_inc(v_val_3144_);
lean_dec_ref_known(v_entry_x3f_3140_, 1);
v_fst_3145_ = lean_ctor_get(v_val_3144_, 0);
lean_inc(v_fst_3145_);
lean_dec(v_val_3144_);
v___f_3146_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__2), 2, 1);
lean_closure_set(v___f_3146_, 0, v___f_3143_);
v___x_3147_ = lean_apply_3(v_f_3119_, v_init_3120_, v_key_3139_, v_fst_3145_);
v___x_3148_ = lean_apply_4(v_toBind_3138_, lean_box(0), lean_box(0), v___x_3147_, v___f_3146_);
return v___x_3148_;
}
else
{
lean_object* v___x_3149_; lean_object* v___x_3150_; 
lean_dec_ref(v___f_3143_);
lean_dec(v_entry_x3f_3140_);
lean_dec(v_key_3139_);
lean_dec(v_f_3119_);
v___x_3149_ = lean_box(0);
v___x_3150_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4(v_toApplicative_3137_, v_children_3141_, v_inst_3117_, v___f_3142_, v___x_3149_, v_init_3120_);
lean_dec_ref(v_children_3141_);
return v___x_3150_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__0(lean_object* v_inst_3151_, lean_object* v_f_3152_, lean_object* v_s_3153_, lean_object* v_c_3154_){
_start:
{
lean_object* v___x_3155_; 
v___x_3155_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg(v_inst_3151_, v_c_3154_, v_f_3152_, v_s_3153_);
return v___x_3155_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM(lean_object* v_m_3156_, lean_object* v_00_u03b1_3157_, lean_object* v_00_u03c3_3158_, lean_object* v_inst_3159_, lean_object* v_t_3160_, lean_object* v_f_3161_, lean_object* v_init_3162_){
_start:
{
lean_object* v___x_3163_; 
v___x_3163_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg(v_inst_3159_, v_t_3160_, v_f_3161_, v_init_3162_);
return v___x_3163_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg___lam__0(lean_object* v_modIdx_3164_, lean_object* v_f_3165_, lean_object* v_s_3166_, lean_object* v_n_3167_, lean_object* v_v_3168_){
_start:
{
lean_object* v___x_3169_; lean_object* v___x_3170_; 
v___x_3169_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3169_, 0, v_v_3168_);
lean_ctor_set(v___x_3169_, 1, v_modIdx_3164_);
v___x_3170_ = lean_apply_3(v_f_3165_, v_s_3166_, v_n_3167_, v___x_3169_);
return v___x_3170_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg(lean_object* v_inst_3171_, lean_object* v_t_3172_, lean_object* v_f_3173_, lean_object* v_init_3174_){
_start:
{
switch(lean_obj_tag(v_t_3172_))
{
case 0:
{
lean_object* v_modIdx_3175_; lean_object* v_tree_3176_; lean_object* v___f_3177_; lean_object* v___x_3178_; 
v_modIdx_3175_ = lean_ctor_get(v_t_3172_, 0);
lean_inc(v_modIdx_3175_);
v_tree_3176_ = lean_ctor_get(v_t_3172_, 1);
lean_inc_ref(v_tree_3176_);
lean_dec_ref_known(v_t_3172_, 2);
v___f_3177_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg___lam__0), 5, 2);
lean_closure_set(v___f_3177_, 0, v_modIdx_3175_);
lean_closure_set(v___f_3177_, 1, v_f_3173_);
v___x_3178_ = l_Lean_ConstTrie_foldlM___redArg(v_inst_3171_, v_tree_3176_, v___f_3177_, v_init_3174_);
return v___x_3178_;
}
case 1:
{
lean_object* v_toApplicative_3179_; lean_object* v_toBind_3180_; lean_object* v_key_3181_; lean_object* v_entry_x3f_3182_; lean_object* v_children_3183_; lean_object* v___f_3184_; lean_object* v___f_3185_; 
v_toApplicative_3179_ = lean_ctor_get(v_inst_3171_, 0);
lean_inc_ref_n(v_toApplicative_3179_, 2);
v_toBind_3180_ = lean_ctor_get(v_inst_3171_, 1);
v_key_3181_ = lean_ctor_get(v_t_3172_, 0);
lean_inc(v_key_3181_);
v_entry_x3f_3182_ = lean_ctor_get(v_t_3172_, 1);
lean_inc(v_entry_x3f_3182_);
v_children_3183_ = lean_ctor_get(v_t_3172_, 2);
lean_inc_ref_n(v_children_3183_, 2);
lean_dec_ref_known(v_t_3172_, 3);
lean_inc(v_f_3173_);
lean_inc_ref_n(v_inst_3171_, 2);
v___f_3184_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg___lam__1), 4, 2);
lean_closure_set(v___f_3184_, 0, v_inst_3171_);
lean_closure_set(v___f_3184_, 1, v_f_3173_);
lean_inc_ref(v___f_3184_);
v___f_3185_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__1), 6, 4);
lean_closure_set(v___f_3185_, 0, v_toApplicative_3179_);
lean_closure_set(v___f_3185_, 1, v_children_3183_);
lean_closure_set(v___f_3185_, 2, v_inst_3171_);
lean_closure_set(v___f_3185_, 3, v___f_3184_);
if (lean_obj_tag(v_entry_x3f_3182_) == 1)
{
lean_object* v_val_3186_; lean_object* v___f_3187_; lean_object* v___x_3188_; lean_object* v___x_3189_; 
lean_inc(v_toBind_3180_);
lean_dec_ref(v___f_3184_);
lean_dec_ref(v_children_3183_);
lean_dec_ref(v_toApplicative_3179_);
lean_dec_ref(v_inst_3171_);
v_val_3186_ = lean_ctor_get(v_entry_x3f_3182_, 0);
lean_inc(v_val_3186_);
lean_dec_ref_known(v_entry_x3f_3182_, 1);
v___f_3187_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__2), 2, 1);
lean_closure_set(v___f_3187_, 0, v___f_3185_);
v___x_3188_ = lean_apply_3(v_f_3173_, v_init_3174_, v_key_3181_, v_val_3186_);
v___x_3189_ = lean_apply_4(v_toBind_3180_, lean_box(0), lean_box(0), v___x_3188_, v___f_3187_);
return v___x_3189_;
}
else
{
lean_object* v___x_3190_; lean_object* v___x_3191_; 
lean_dec_ref(v___f_3185_);
lean_dec(v_entry_x3f_3182_);
lean_dec(v_key_3181_);
lean_dec(v_f_3173_);
v___x_3190_ = lean_box(0);
v___x_3191_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__1(v_toApplicative_3179_, v_children_3183_, v_inst_3171_, v___f_3184_, v___x_3190_, v_init_3174_);
return v___x_3191_;
}
}
default: 
{
lean_object* v_toApplicative_3192_; lean_object* v_toBind_3193_; lean_object* v_key_3194_; lean_object* v_entry_x3f_3195_; lean_object* v_children_3196_; lean_object* v___f_3197_; lean_object* v___f_3198_; 
v_toApplicative_3192_ = lean_ctor_get(v_inst_3171_, 0);
lean_inc_ref_n(v_toApplicative_3192_, 2);
v_toBind_3193_ = lean_ctor_get(v_inst_3171_, 1);
v_key_3194_ = lean_ctor_get(v_t_3172_, 0);
lean_inc(v_key_3194_);
v_entry_x3f_3195_ = lean_ctor_get(v_t_3172_, 1);
lean_inc(v_entry_x3f_3195_);
v_children_3196_ = lean_ctor_get(v_t_3172_, 2);
lean_inc_ref_n(v_children_3196_, 2);
lean_dec_ref_known(v_t_3172_, 3);
lean_inc(v_f_3173_);
lean_inc_ref_n(v_inst_3171_, 2);
v___f_3197_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg___lam__1), 4, 2);
lean_closure_set(v___f_3197_, 0, v_inst_3171_);
lean_closure_set(v___f_3197_, 1, v_f_3173_);
lean_inc_ref(v___f_3197_);
v___f_3198_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4___boxed), 6, 4);
lean_closure_set(v___f_3198_, 0, v_toApplicative_3192_);
lean_closure_set(v___f_3198_, 1, v_children_3196_);
lean_closure_set(v___f_3198_, 2, v_inst_3171_);
lean_closure_set(v___f_3198_, 3, v___f_3197_);
if (lean_obj_tag(v_entry_x3f_3195_) == 1)
{
lean_object* v_val_3199_; lean_object* v___f_3200_; lean_object* v___x_3201_; lean_object* v___x_3202_; 
lean_inc(v_toBind_3193_);
lean_dec_ref(v___f_3197_);
lean_dec_ref(v_children_3196_);
lean_dec_ref(v_toApplicative_3192_);
lean_dec_ref(v_inst_3171_);
v_val_3199_ = lean_ctor_get(v_entry_x3f_3195_, 0);
lean_inc(v_val_3199_);
lean_dec_ref_known(v_entry_x3f_3195_, 1);
v___f_3200_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__2), 2, 1);
lean_closure_set(v___f_3200_, 0, v___f_3198_);
v___x_3201_ = lean_apply_3(v_f_3173_, v_init_3174_, v_key_3194_, v_val_3199_);
v___x_3202_ = lean_apply_4(v_toBind_3193_, lean_box(0), lean_box(0), v___x_3201_, v___f_3200_);
return v___x_3202_;
}
else
{
lean_object* v___x_3203_; lean_object* v___x_3204_; 
lean_dec_ref(v___f_3198_);
lean_dec(v_entry_x3f_3195_);
lean_dec(v_key_3194_);
lean_dec(v_f_3173_);
v___x_3203_ = lean_box(0);
v___x_3204_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4(v_toApplicative_3192_, v_children_3196_, v_inst_3171_, v___f_3197_, v___x_3203_, v_init_3174_);
lean_dec_ref(v_children_3196_);
return v___x_3204_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg___lam__1(lean_object* v_inst_3205_, lean_object* v_f_3206_, lean_object* v_s_3207_, lean_object* v_c_3208_){
_start:
{
lean_object* v___x_3209_; 
v___x_3209_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg(v_inst_3205_, v_c_3208_, v_f_3206_, v_s_3207_);
return v___x_3209_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM(lean_object* v_m_3210_, lean_object* v_00_u03b1_3211_, lean_object* v_00_u03c3_3212_, lean_object* v_inst_3213_, lean_object* v_t_3214_, lean_object* v_f_3215_, lean_object* v_init_3216_){
_start:
{
lean_object* v___x_3217_; 
v___x_3217_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg(v_inst_3213_, v_t_3214_, v_f_3215_, v_init_3216_);
return v___x_3217_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_modifyAt___redArg(lean_object* v_t_3218_, lean_object* v_n_3219_, lean_object* v_f_3220_){
_start:
{
lean_object* v_tree_3221_; lean_object* v___x_3223_; uint8_t v_isShared_3224_; uint8_t v_isSharedCheck_3230_; 
v_tree_3221_ = lean_ctor_get(v_t_3218_, 1);
v_isSharedCheck_3230_ = !lean_is_exclusive(v_t_3218_);
if (v_isSharedCheck_3230_ == 0)
{
lean_object* v_unused_3231_; 
v_unused_3231_ = lean_ctor_get(v_t_3218_, 0);
lean_dec(v_unused_3231_);
v___x_3223_ = v_t_3218_;
v_isShared_3224_ = v_isSharedCheck_3230_;
goto v_resetjp_3222_;
}
else
{
lean_inc(v_tree_3221_);
lean_dec(v_t_3218_);
v___x_3223_ = lean_box(0);
v_isShared_3224_ = v_isSharedCheck_3230_;
goto v_resetjp_3222_;
}
v_resetjp_3222_:
{
lean_object* v___x_3225_; lean_object* v___x_3226_; lean_object* v___x_3228_; 
v___x_3225_ = lean_box(0);
v___x_3226_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt___redArg(v_tree_3221_, v_n_3219_, v_f_3220_);
if (v_isShared_3224_ == 0)
{
lean_ctor_set(v___x_3223_, 1, v___x_3226_);
lean_ctor_set(v___x_3223_, 0, v___x_3225_);
v___x_3228_ = v___x_3223_;
goto v_reusejp_3227_;
}
else
{
lean_object* v_reuseFailAlloc_3229_; 
v_reuseFailAlloc_3229_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3229_, 0, v___x_3225_);
lean_ctor_set(v_reuseFailAlloc_3229_, 1, v___x_3226_);
v___x_3228_ = v_reuseFailAlloc_3229_;
goto v_reusejp_3227_;
}
v_reusejp_3227_:
{
return v___x_3228_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_modifyAt(lean_object* v_00_u03b1_3232_, lean_object* v_t_3233_, lean_object* v_n_3234_, lean_object* v_f_3235_){
_start:
{
lean_object* v___x_3236_; 
v___x_3236_ = l_Lean_ImportedConsts_modifyAt___redArg(v_t_3233_, v_n_3234_, v_f_3235_);
return v___x_3236_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___redArg(lean_object* v_inst_3237_, lean_object* v_t_3238_, lean_object* v_f_3239_, lean_object* v_init_3240_){
_start:
{
lean_object* v_tree_3241_; lean_object* v___x_3242_; 
v_tree_3241_ = lean_ctor_get(v_t_3238_, 1);
lean_inc_ref(v_tree_3241_);
lean_dec_ref(v_t_3238_);
v___x_3242_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg(v_inst_3237_, v_tree_3241_, v_f_3239_, v_init_3240_);
return v___x_3242_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM(lean_object* v_m_3243_, lean_object* v_00_u03b1_3244_, lean_object* v_00_u03c3_3245_, lean_object* v_inst_3246_, lean_object* v_t_3247_, lean_object* v_f_3248_, lean_object* v_init_3249_){
_start:
{
lean_object* v___x_3250_; 
v___x_3250_ = l_Lean_ImportedConsts_foldlM___redArg(v_inst_3246_, v_t_3247_, v_f_3248_, v_init_3249_);
return v___x_3250_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___redArg(lean_object* v_t_3251_, lean_object* v_f_3252_, lean_object* v_init_3253_){
_start:
{
switch(lean_obj_tag(v_t_3251_))
{
case 0:
{
lean_object* v_key_3254_; lean_object* v_val_3255_; lean_object* v___x_3256_; 
v_key_3254_ = lean_ctor_get(v_t_3251_, 0);
lean_inc(v_key_3254_);
v_val_3255_ = lean_ctor_get(v_t_3251_, 1);
lean_inc(v_val_3255_);
lean_dec_ref_known(v_t_3251_, 2);
v___x_3256_ = lean_apply_3(v_f_3252_, v_init_3253_, v_key_3254_, v_val_3255_);
return v___x_3256_;
}
case 1:
{
lean_object* v_children_3257_; lean_object* v___x_3258_; lean_object* v___x_3259_; uint8_t v___x_3260_; 
v_children_3257_ = lean_ctor_get(v_t_3251_, 1);
lean_inc_ref(v_children_3257_);
lean_dec_ref_known(v_t_3251_, 2);
v___x_3258_ = lean_unsigned_to_nat(0u);
v___x_3259_ = lean_array_get_size(v_children_3257_);
v___x_3260_ = lean_nat_dec_lt(v___x_3258_, v___x_3259_);
if (v___x_3260_ == 0)
{
lean_dec_ref(v_children_3257_);
lean_dec(v_f_3252_);
return v_init_3253_;
}
else
{
size_t v___x_3261_; size_t v___x_3262_; lean_object* v___x_3263_; 
v___x_3261_ = ((size_t)0ULL);
v___x_3262_ = lean_usize_of_nat(v___x_3259_);
v___x_3263_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg(v_f_3252_, v_children_3257_, v___x_3261_, v___x_3262_, v_init_3253_);
lean_dec_ref(v_children_3257_);
return v___x_3263_;
}
}
default: 
{
lean_object* v_key_3264_; lean_object* v_val_3265_; lean_object* v_children_3266_; lean_object* v___x_3267_; lean_object* v___x_3268_; lean_object* v___x_3269_; uint8_t v___x_3270_; 
v_key_3264_ = lean_ctor_get(v_t_3251_, 0);
lean_inc(v_key_3264_);
v_val_3265_ = lean_ctor_get(v_t_3251_, 1);
lean_inc(v_val_3265_);
v_children_3266_ = lean_ctor_get(v_t_3251_, 2);
lean_inc_ref(v_children_3266_);
lean_dec_ref_known(v_t_3251_, 3);
lean_inc(v_f_3252_);
v___x_3267_ = lean_apply_3(v_f_3252_, v_init_3253_, v_key_3264_, v_val_3265_);
v___x_3268_ = lean_unsigned_to_nat(0u);
v___x_3269_ = lean_array_get_size(v_children_3266_);
v___x_3270_ = lean_nat_dec_lt(v___x_3268_, v___x_3269_);
if (v___x_3270_ == 0)
{
lean_dec_ref(v_children_3266_);
lean_dec(v_f_3252_);
return v___x_3267_;
}
else
{
size_t v___x_3271_; size_t v___x_3272_; lean_object* v___x_3273_; 
v___x_3271_ = ((size_t)0ULL);
v___x_3272_ = lean_usize_of_nat(v___x_3269_);
v___x_3273_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg(v_f_3252_, v_children_3266_, v___x_3271_, v___x_3272_, v___x_3267_);
lean_dec_ref(v_children_3266_);
return v___x_3273_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_f_3274_, lean_object* v_as_3275_, size_t v_i_3276_, size_t v_stop_3277_, lean_object* v_b_3278_){
_start:
{
uint8_t v___x_3279_; 
v___x_3279_ = lean_usize_dec_eq(v_i_3276_, v_stop_3277_);
if (v___x_3279_ == 0)
{
lean_object* v___x_3280_; lean_object* v___x_3281_; size_t v___x_3282_; size_t v___x_3283_; 
v___x_3280_ = lean_array_uget_borrowed(v_as_3275_, v_i_3276_);
lean_inc(v_f_3274_);
lean_inc(v___x_3280_);
v___x_3281_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___redArg(v___x_3280_, v_f_3274_, v_b_3278_);
v___x_3282_ = ((size_t)1ULL);
v___x_3283_ = lean_usize_add(v_i_3276_, v___x_3282_);
v_i_3276_ = v___x_3283_;
v_b_3278_ = v___x_3281_;
goto _start;
}
else
{
lean_dec(v_f_3274_);
return v_b_3278_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_f_3285_, lean_object* v_as_3286_, lean_object* v_i_3287_, lean_object* v_stop_3288_, lean_object* v_b_3289_){
_start:
{
size_t v_i_boxed_3290_; size_t v_stop_boxed_3291_; lean_object* v_res_3292_; 
v_i_boxed_3290_ = lean_unbox_usize(v_i_3287_);
lean_dec(v_i_3287_);
v_stop_boxed_3291_ = lean_unbox_usize(v_stop_3288_);
lean_dec(v_stop_3288_);
v_res_3292_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg(v_f_3285_, v_as_3286_, v_i_boxed_3290_, v_stop_boxed_3291_, v_b_3289_);
lean_dec_ref(v_as_3286_);
return v_res_3292_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___redArg(lean_object* v_t_3293_, lean_object* v_f_3294_, lean_object* v_init_3295_){
_start:
{
switch(lean_obj_tag(v_t_3293_))
{
case 0:
{
lean_object* v_tree_3296_; lean_object* v___x_3297_; 
v_tree_3296_ = lean_ctor_get(v_t_3293_, 1);
lean_inc_ref(v_tree_3296_);
lean_dec_ref_known(v_t_3293_, 2);
v___x_3297_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___redArg(v_tree_3296_, v_f_3294_, v_init_3295_);
return v___x_3297_;
}
case 1:
{
lean_object* v_key_3298_; lean_object* v_entry_x3f_3299_; lean_object* v_children_3300_; lean_object* v_s_3302_; 
v_key_3298_ = lean_ctor_get(v_t_3293_, 0);
lean_inc(v_key_3298_);
v_entry_x3f_3299_ = lean_ctor_get(v_t_3293_, 1);
lean_inc(v_entry_x3f_3299_);
v_children_3300_ = lean_ctor_get(v_t_3293_, 2);
lean_inc_ref(v_children_3300_);
lean_dec_ref_known(v_t_3293_, 3);
if (lean_obj_tag(v_entry_x3f_3299_) == 1)
{
lean_object* v_val_3309_; lean_object* v_fst_3310_; lean_object* v___x_3311_; 
v_val_3309_ = lean_ctor_get(v_entry_x3f_3299_, 0);
lean_inc(v_val_3309_);
lean_dec_ref_known(v_entry_x3f_3299_, 1);
v_fst_3310_ = lean_ctor_get(v_val_3309_, 0);
lean_inc(v_fst_3310_);
lean_dec(v_val_3309_);
lean_inc(v_f_3294_);
v___x_3311_ = lean_apply_3(v_f_3294_, v_init_3295_, v_key_3298_, v_fst_3310_);
v_s_3302_ = v___x_3311_;
goto v___jp_3301_;
}
else
{
lean_dec(v_entry_x3f_3299_);
lean_dec(v_key_3298_);
v_s_3302_ = v_init_3295_;
goto v___jp_3301_;
}
v___jp_3301_:
{
lean_object* v___x_3303_; lean_object* v___x_3304_; uint8_t v___x_3305_; 
v___x_3303_ = lean_unsigned_to_nat(0u);
v___x_3304_ = lean_array_get_size(v_children_3300_);
v___x_3305_ = lean_nat_dec_lt(v___x_3303_, v___x_3304_);
if (v___x_3305_ == 0)
{
lean_dec_ref(v_children_3300_);
lean_dec(v_f_3294_);
return v_s_3302_;
}
else
{
size_t v___x_3306_; size_t v___x_3307_; lean_object* v___x_3308_; 
v___x_3306_ = ((size_t)0ULL);
v___x_3307_ = lean_usize_of_nat(v___x_3304_);
v___x_3308_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg(v_f_3294_, v_children_3300_, v___x_3306_, v___x_3307_, v_s_3302_);
lean_dec_ref(v_children_3300_);
return v___x_3308_;
}
}
}
default: 
{
lean_object* v_key_3312_; lean_object* v_entry_x3f_3313_; lean_object* v_children_3314_; lean_object* v_s_3316_; 
v_key_3312_ = lean_ctor_get(v_t_3293_, 0);
lean_inc(v_key_3312_);
v_entry_x3f_3313_ = lean_ctor_get(v_t_3293_, 1);
lean_inc(v_entry_x3f_3313_);
v_children_3314_ = lean_ctor_get(v_t_3293_, 2);
lean_inc_ref(v_children_3314_);
lean_dec_ref_known(v_t_3293_, 3);
if (lean_obj_tag(v_entry_x3f_3313_) == 1)
{
lean_object* v_val_3324_; lean_object* v_fst_3325_; lean_object* v___x_3326_; 
v_val_3324_ = lean_ctor_get(v_entry_x3f_3313_, 0);
lean_inc(v_val_3324_);
lean_dec_ref_known(v_entry_x3f_3313_, 1);
v_fst_3325_ = lean_ctor_get(v_val_3324_, 0);
lean_inc(v_fst_3325_);
lean_dec(v_val_3324_);
lean_inc(v_f_3294_);
v___x_3326_ = lean_apply_3(v_f_3294_, v_init_3295_, v_key_3312_, v_fst_3325_);
v_s_3316_ = v___x_3326_;
goto v___jp_3315_;
}
else
{
lean_dec(v_entry_x3f_3313_);
lean_dec(v_key_3312_);
v_s_3316_ = v_init_3295_;
goto v___jp_3315_;
}
v___jp_3315_:
{
lean_object* v___x_3317_; lean_object* v___x_3318_; lean_object* v___x_3319_; uint8_t v___x_3320_; 
v___x_3317_ = lean_thunk_get_own(v_children_3314_);
lean_dec_ref(v_children_3314_);
v___x_3318_ = lean_unsigned_to_nat(0u);
v___x_3319_ = lean_array_get_size(v___x_3317_);
v___x_3320_ = lean_nat_dec_lt(v___x_3318_, v___x_3319_);
if (v___x_3320_ == 0)
{
lean_dec(v___x_3317_);
lean_dec(v_f_3294_);
return v_s_3316_;
}
else
{
size_t v___x_3321_; size_t v___x_3322_; lean_object* v___x_3323_; 
v___x_3321_ = ((size_t)0ULL);
v___x_3322_ = lean_usize_of_nat(v___x_3319_);
v___x_3323_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg(v_f_3294_, v___x_3317_, v___x_3321_, v___x_3322_, v_s_3316_);
lean_dec(v___x_3317_);
return v___x_3323_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg(lean_object* v_f_3327_, lean_object* v_as_3328_, size_t v_i_3329_, size_t v_stop_3330_, lean_object* v_b_3331_){
_start:
{
uint8_t v___x_3332_; 
v___x_3332_ = lean_usize_dec_eq(v_i_3329_, v_stop_3330_);
if (v___x_3332_ == 0)
{
lean_object* v___x_3333_; lean_object* v___x_3334_; size_t v___x_3335_; size_t v___x_3336_; 
v___x_3333_ = lean_array_uget_borrowed(v_as_3328_, v_i_3329_);
lean_inc(v_f_3327_);
lean_inc(v___x_3333_);
v___x_3334_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___redArg(v___x_3333_, v_f_3327_, v_b_3331_);
v___x_3335_ = ((size_t)1ULL);
v___x_3336_ = lean_usize_add(v_i_3329_, v___x_3335_);
v_i_3329_ = v___x_3336_;
v_b_3331_ = v___x_3334_;
goto _start;
}
else
{
lean_dec(v_f_3327_);
return v_b_3331_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_f_3338_, lean_object* v_as_3339_, lean_object* v_i_3340_, lean_object* v_stop_3341_, lean_object* v_b_3342_){
_start:
{
size_t v_i_boxed_3343_; size_t v_stop_boxed_3344_; lean_object* v_res_3345_; 
v_i_boxed_3343_ = lean_unbox_usize(v_i_3340_);
lean_dec(v_i_3340_);
v_stop_boxed_3344_ = lean_unbox_usize(v_stop_3341_);
lean_dec(v_stop_3341_);
v_res_3345_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg(v_f_3338_, v_as_3339_, v_i_boxed_3343_, v_stop_boxed_3344_, v_b_3342_);
lean_dec_ref(v_as_3339_);
return v_res_3345_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(lean_object* v_t_3346_, lean_object* v_f_3347_, lean_object* v_init_3348_){
_start:
{
lean_object* v_tree_3349_; lean_object* v___x_3350_; 
v_tree_3349_ = lean_ctor_get(v_t_3346_, 1);
lean_inc_ref(v_tree_3349_);
lean_dec_ref(v_t_3346_);
v___x_3350_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___redArg(v_tree_3349_, v_f_3347_, v_init_3348_);
return v___x_3350_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldl___redArg(lean_object* v_t_3351_, lean_object* v_f_3352_, lean_object* v_init_3353_){
_start:
{
lean_object* v___x_3354_; 
v___x_3354_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(v_t_3351_, v_f_3352_, v_init_3353_);
return v___x_3354_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldl(lean_object* v_00_u03b1_3355_, lean_object* v_00_u03c3_3356_, lean_object* v_t_3357_, lean_object* v_f_3358_, lean_object* v_init_3359_){
_start:
{
lean_object* v___x_3360_; 
v___x_3360_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(v_t_3357_, v_f_3358_, v_init_3359_);
return v___x_3360_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0(lean_object* v_00_u03b1_3361_, lean_object* v_00_u03c3_3362_, lean_object* v_t_3363_, lean_object* v_f_3364_, lean_object* v_init_3365_){
_start:
{
lean_object* v___x_3366_; 
v___x_3366_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(v_t_3363_, v_f_3364_, v_init_3365_);
return v___x_3366_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0(lean_object* v_00_u03b1_3367_, lean_object* v_00_u03c3_3368_, lean_object* v_t_3369_, lean_object* v_f_3370_, lean_object* v_init_3371_){
_start:
{
lean_object* v___x_3372_; 
v___x_3372_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___redArg(v_t_3369_, v_f_3370_, v_init_3371_);
return v___x_3372_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_3373_, lean_object* v_00_u03c3_3374_, lean_object* v_t_3375_, lean_object* v_f_3376_, lean_object* v_init_3377_){
_start:
{
lean_object* v___x_3378_; 
v___x_3378_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___redArg(v_t_3375_, v_f_3376_, v_init_3377_);
return v___x_3378_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_3379_, lean_object* v_00_u03c3_3380_, lean_object* v_f_3381_, lean_object* v_as_3382_, size_t v_i_3383_, size_t v_stop_3384_, lean_object* v_b_3385_){
_start:
{
lean_object* v___x_3386_; 
v___x_3386_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg(v_f_3381_, v_as_3382_, v_i_3383_, v_stop_3384_, v_b_3385_);
return v___x_3386_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_3387_, lean_object* v_00_u03c3_3388_, lean_object* v_f_3389_, lean_object* v_as_3390_, lean_object* v_i_3391_, lean_object* v_stop_3392_, lean_object* v_b_3393_){
_start:
{
size_t v_i_boxed_3394_; size_t v_stop_boxed_3395_; lean_object* v_res_3396_; 
v_i_boxed_3394_ = lean_unbox_usize(v_i_3391_);
lean_dec(v_i_3391_);
v_stop_boxed_3395_ = lean_unbox_usize(v_stop_3392_);
lean_dec(v_stop_3392_);
v_res_3396_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2(v_00_u03b1_3387_, v_00_u03c3_3388_, v_f_3389_, v_as_3390_, v_i_boxed_3394_, v_stop_boxed_3395_, v_b_3393_);
lean_dec_ref(v_as_3390_);
return v_res_3396_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_3397_, lean_object* v_00_u03c3_3398_, lean_object* v_f_3399_, lean_object* v_as_3400_, size_t v_i_3401_, size_t v_stop_3402_, lean_object* v_b_3403_){
_start:
{
lean_object* v___x_3404_; 
v___x_3404_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg(v_f_3399_, v_as_3400_, v_i_3401_, v_stop_3402_, v_b_3403_);
return v___x_3404_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_3405_, lean_object* v_00_u03c3_3406_, lean_object* v_f_3407_, lean_object* v_as_3408_, lean_object* v_i_3409_, lean_object* v_stop_3410_, lean_object* v_b_3411_){
_start:
{
size_t v_i_boxed_3412_; size_t v_stop_boxed_3413_; lean_object* v_res_3414_; 
v_i_boxed_3412_ = lean_unbox_usize(v_i_3409_);
lean_dec(v_i_3409_);
v_stop_boxed_3413_ = lean_unbox_usize(v_stop_3410_);
lean_dec(v_stop_3410_);
v_res_3414_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_3405_, v_00_u03c3_3406_, v_f_3407_, v_as_3408_, v_i_boxed_3412_, v_stop_boxed_3413_, v_b_3411_);
lean_dec_ref(v_as_3408_);
return v_res_3414_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlEntriesM___redArg(lean_object* v_inst_3415_, lean_object* v_t_3416_, lean_object* v_f_3417_, lean_object* v_init_3418_){
_start:
{
lean_object* v_tree_3419_; lean_object* v___x_3420_; 
v_tree_3419_ = lean_ctor_get(v_t_3416_, 1);
lean_inc_ref(v_tree_3419_);
lean_dec_ref(v_t_3416_);
v___x_3420_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg(v_inst_3415_, v_tree_3419_, v_f_3417_, v_init_3418_);
return v___x_3420_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlEntriesM(lean_object* v_m_3421_, lean_object* v_00_u03b1_3422_, lean_object* v_00_u03c3_3423_, lean_object* v_inst_3424_, lean_object* v_t_3425_, lean_object* v_f_3426_, lean_object* v_init_3427_){
_start:
{
lean_object* v___x_3428_; 
v___x_3428_ = l_Lean_ImportedConsts_foldlEntriesM___redArg(v_inst_3424_, v_t_3425_, v_f_3426_, v_init_3427_);
return v___x_3428_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___redArg___lam__0(lean_object* v_f_3429_, lean_object* v_x_3430_, lean_object* v_n_3431_, lean_object* v_v_3432_){
_start:
{
lean_object* v___x_3433_; 
v___x_3433_ = lean_apply_2(v_f_3429_, v_n_3431_, v_v_3432_);
return v___x_3433_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___redArg(lean_object* v_inst_3434_, lean_object* v_t_3435_, lean_object* v_f_3436_){
_start:
{
lean_object* v___f_3437_; lean_object* v___x_3438_; lean_object* v___x_3439_; 
v___f_3437_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_forM___redArg___lam__0), 4, 1);
lean_closure_set(v___f_3437_, 0, v_f_3436_);
v___x_3438_ = lean_box(0);
v___x_3439_ = l_Lean_ImportedConsts_foldlM___redArg(v_inst_3434_, v_t_3435_, v___f_3437_, v___x_3438_);
return v___x_3439_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM(lean_object* v_m_3440_, lean_object* v_00_u03b1_3441_, lean_object* v_inst_3442_, lean_object* v_t_3443_, lean_object* v_f_3444_){
_start:
{
lean_object* v___x_3445_; 
v___x_3445_ = l_Lean_ImportedConsts_forM___redArg(v_inst_3442_, v_t_3443_, v_f_3444_);
return v___x_3445_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___lam__0(lean_object* v_n_3446_, lean_object* v_x_3447_, lean_object* v_x_3448_){
_start:
{
lean_object* v___x_3449_; lean_object* v___x_3450_; 
v___x_3449_ = lean_unsigned_to_nat(1u);
v___x_3450_ = lean_nat_add(v_n_3446_, v___x_3449_);
return v___x_3450_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___lam__0___boxed(lean_object* v_n_3451_, lean_object* v_x_3452_, lean_object* v_x_3453_){
_start:
{
lean_object* v_res_3454_; 
v_res_3454_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___lam__0(v_n_3451_, v_x_3452_, v_x_3453_);
lean_dec(v_x_3453_);
lean_dec(v_x_3452_);
lean_dec(v_n_3451_);
return v_res_3454_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___lam__0(lean_object* v_n_3455_, lean_object* v_x_3456_, lean_object* v_x_3457_){
_start:
{
lean_object* v___x_3458_; lean_object* v___x_3459_; 
v___x_3458_ = lean_unsigned_to_nat(1u);
v___x_3459_ = lean_nat_add(v_n_3455_, v___x_3458_);
return v___x_3459_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___lam__0___boxed(lean_object* v_n_3460_, lean_object* v_x_3461_, lean_object* v_x_3462_){
_start:
{
lean_object* v_res_3463_; 
v_res_3463_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___lam__0(v_n_3460_, v_x_3461_, v_x_3462_);
lean_dec(v_x_3462_);
lean_dec(v_x_3461_);
lean_dec(v_n_3460_);
return v_res_3463_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg(lean_object* v_t_3464_, lean_object* v_init_3465_){
_start:
{
switch(lean_obj_tag(v_t_3464_))
{
case 0:
{
lean_object* v_key_3466_; lean_object* v_val_3467_; lean_object* v___x_3468_; 
v_key_3466_ = lean_ctor_get(v_t_3464_, 0);
v_val_3467_ = lean_ctor_get(v_t_3464_, 1);
v___x_3468_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___lam__0(v_init_3465_, v_key_3466_, v_val_3467_);
lean_dec(v_init_3465_);
return v___x_3468_;
}
case 1:
{
lean_object* v_children_3469_; lean_object* v___x_3470_; lean_object* v___x_3471_; uint8_t v___x_3472_; 
v_children_3469_ = lean_ctor_get(v_t_3464_, 1);
v___x_3470_ = lean_unsigned_to_nat(0u);
v___x_3471_ = lean_array_get_size(v_children_3469_);
v___x_3472_ = lean_nat_dec_lt(v___x_3470_, v___x_3471_);
if (v___x_3472_ == 0)
{
return v_init_3465_;
}
else
{
size_t v___x_3473_; size_t v___x_3474_; lean_object* v___x_3475_; 
v___x_3473_ = ((size_t)0ULL);
v___x_3474_ = lean_usize_of_nat(v___x_3471_);
v___x_3475_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg(v_children_3469_, v___x_3473_, v___x_3474_, v_init_3465_);
return v___x_3475_;
}
}
default: 
{
lean_object* v_key_3476_; lean_object* v_val_3477_; lean_object* v_children_3478_; lean_object* v___x_3479_; lean_object* v___x_3480_; lean_object* v___x_3481_; uint8_t v___x_3482_; 
v_key_3476_ = lean_ctor_get(v_t_3464_, 0);
v_val_3477_ = lean_ctor_get(v_t_3464_, 1);
v_children_3478_ = lean_ctor_get(v_t_3464_, 2);
v___x_3479_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___lam__0(v_init_3465_, v_key_3476_, v_val_3477_);
lean_dec(v_init_3465_);
v___x_3480_ = lean_unsigned_to_nat(0u);
v___x_3481_ = lean_array_get_size(v_children_3478_);
v___x_3482_ = lean_nat_dec_lt(v___x_3480_, v___x_3481_);
if (v___x_3482_ == 0)
{
return v___x_3479_;
}
else
{
size_t v___x_3483_; size_t v___x_3484_; lean_object* v___x_3485_; 
v___x_3483_ = ((size_t)0ULL);
v___x_3484_ = lean_usize_of_nat(v___x_3481_);
v___x_3485_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg(v_children_3478_, v___x_3483_, v___x_3484_, v___x_3479_);
return v___x_3485_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_as_3486_, size_t v_i_3487_, size_t v_stop_3488_, lean_object* v_b_3489_){
_start:
{
uint8_t v___x_3490_; 
v___x_3490_ = lean_usize_dec_eq(v_i_3487_, v_stop_3488_);
if (v___x_3490_ == 0)
{
lean_object* v___x_3491_; lean_object* v___x_3492_; size_t v___x_3493_; size_t v___x_3494_; 
v___x_3491_ = lean_array_uget_borrowed(v_as_3486_, v_i_3487_);
v___x_3492_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg(v___x_3491_, v_b_3489_);
v___x_3493_ = ((size_t)1ULL);
v___x_3494_ = lean_usize_add(v_i_3487_, v___x_3493_);
v_i_3487_ = v___x_3494_;
v_b_3489_ = v___x_3492_;
goto _start;
}
else
{
return v_b_3489_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_as_3496_, lean_object* v_i_3497_, lean_object* v_stop_3498_, lean_object* v_b_3499_){
_start:
{
size_t v_i_boxed_3500_; size_t v_stop_boxed_3501_; lean_object* v_res_3502_; 
v_i_boxed_3500_ = lean_unbox_usize(v_i_3497_);
lean_dec(v_i_3497_);
v_stop_boxed_3501_ = lean_unbox_usize(v_stop_3498_);
lean_dec(v_stop_3498_);
v_res_3502_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg(v_as_3496_, v_i_boxed_3500_, v_stop_boxed_3501_, v_b_3499_);
lean_dec_ref(v_as_3496_);
return v_res_3502_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_t_3503_, lean_object* v_init_3504_){
_start:
{
lean_object* v_res_3505_; 
v_res_3505_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg(v_t_3503_, v_init_3504_);
lean_dec_ref(v_t_3503_);
return v_res_3505_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg(lean_object* v_t_3506_, lean_object* v_init_3507_){
_start:
{
switch(lean_obj_tag(v_t_3506_))
{
case 0:
{
lean_object* v_tree_3508_; lean_object* v___x_3509_; 
v_tree_3508_ = lean_ctor_get(v_t_3506_, 1);
v___x_3509_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg(v_tree_3508_, v_init_3507_);
return v___x_3509_;
}
case 1:
{
lean_object* v_key_3510_; lean_object* v_entry_x3f_3511_; lean_object* v_children_3512_; lean_object* v_s_3514_; 
v_key_3510_ = lean_ctor_get(v_t_3506_, 0);
v_entry_x3f_3511_ = lean_ctor_get(v_t_3506_, 1);
v_children_3512_ = lean_ctor_get(v_t_3506_, 2);
if (lean_obj_tag(v_entry_x3f_3511_) == 1)
{
lean_object* v_val_3521_; lean_object* v_fst_3522_; lean_object* v___x_3523_; 
v_val_3521_ = lean_ctor_get(v_entry_x3f_3511_, 0);
v_fst_3522_ = lean_ctor_get(v_val_3521_, 0);
v___x_3523_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___lam__0(v_init_3507_, v_key_3510_, v_fst_3522_);
lean_dec(v_init_3507_);
v_s_3514_ = v___x_3523_;
goto v___jp_3513_;
}
else
{
v_s_3514_ = v_init_3507_;
goto v___jp_3513_;
}
v___jp_3513_:
{
lean_object* v___x_3515_; lean_object* v___x_3516_; uint8_t v___x_3517_; 
v___x_3515_ = lean_unsigned_to_nat(0u);
v___x_3516_ = lean_array_get_size(v_children_3512_);
v___x_3517_ = lean_nat_dec_lt(v___x_3515_, v___x_3516_);
if (v___x_3517_ == 0)
{
return v_s_3514_;
}
else
{
size_t v___x_3518_; size_t v___x_3519_; lean_object* v___x_3520_; 
v___x_3518_ = ((size_t)0ULL);
v___x_3519_ = lean_usize_of_nat(v___x_3516_);
v___x_3520_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg(v_children_3512_, v___x_3518_, v___x_3519_, v_s_3514_);
return v___x_3520_;
}
}
}
default: 
{
lean_object* v_key_3524_; lean_object* v_entry_x3f_3525_; lean_object* v_children_3526_; lean_object* v_s_3528_; 
v_key_3524_ = lean_ctor_get(v_t_3506_, 0);
v_entry_x3f_3525_ = lean_ctor_get(v_t_3506_, 1);
v_children_3526_ = lean_ctor_get(v_t_3506_, 2);
if (lean_obj_tag(v_entry_x3f_3525_) == 1)
{
lean_object* v_val_3536_; lean_object* v_fst_3537_; lean_object* v___x_3538_; 
v_val_3536_ = lean_ctor_get(v_entry_x3f_3525_, 0);
v_fst_3537_ = lean_ctor_get(v_val_3536_, 0);
v___x_3538_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___lam__0(v_init_3507_, v_key_3524_, v_fst_3537_);
lean_dec(v_init_3507_);
v_s_3528_ = v___x_3538_;
goto v___jp_3527_;
}
else
{
v_s_3528_ = v_init_3507_;
goto v___jp_3527_;
}
v___jp_3527_:
{
lean_object* v___x_3529_; lean_object* v___x_3530_; lean_object* v___x_3531_; uint8_t v___x_3532_; 
v___x_3529_ = lean_thunk_get_own(v_children_3526_);
v___x_3530_ = lean_unsigned_to_nat(0u);
v___x_3531_ = lean_array_get_size(v___x_3529_);
v___x_3532_ = lean_nat_dec_lt(v___x_3530_, v___x_3531_);
if (v___x_3532_ == 0)
{
lean_dec(v___x_3529_);
return v_s_3528_;
}
else
{
size_t v___x_3533_; size_t v___x_3534_; lean_object* v___x_3535_; 
v___x_3533_ = ((size_t)0ULL);
v___x_3534_ = lean_usize_of_nat(v___x_3531_);
v___x_3535_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg(v___x_3529_, v___x_3533_, v___x_3534_, v_s_3528_);
lean_dec(v___x_3529_);
return v___x_3535_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg(lean_object* v_as_3539_, size_t v_i_3540_, size_t v_stop_3541_, lean_object* v_b_3542_){
_start:
{
uint8_t v___x_3543_; 
v___x_3543_ = lean_usize_dec_eq(v_i_3540_, v_stop_3541_);
if (v___x_3543_ == 0)
{
lean_object* v___x_3544_; lean_object* v___x_3545_; size_t v___x_3546_; size_t v___x_3547_; 
v___x_3544_ = lean_array_uget_borrowed(v_as_3539_, v_i_3540_);
v___x_3545_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg(v___x_3544_, v_b_3542_);
v___x_3546_ = ((size_t)1ULL);
v___x_3547_ = lean_usize_add(v_i_3540_, v___x_3546_);
v_i_3540_ = v___x_3547_;
v_b_3542_ = v___x_3545_;
goto _start;
}
else
{
return v_b_3542_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_as_3549_, lean_object* v_i_3550_, lean_object* v_stop_3551_, lean_object* v_b_3552_){
_start:
{
size_t v_i_boxed_3553_; size_t v_stop_boxed_3554_; lean_object* v_res_3555_; 
v_i_boxed_3553_ = lean_unbox_usize(v_i_3550_);
lean_dec(v_i_3550_);
v_stop_boxed_3554_ = lean_unbox_usize(v_stop_3551_);
lean_dec(v_stop_3551_);
v_res_3555_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg(v_as_3549_, v_i_boxed_3553_, v_stop_boxed_3554_, v_b_3552_);
lean_dec_ref(v_as_3549_);
return v_res_3555_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___boxed(lean_object* v_t_3556_, lean_object* v_init_3557_){
_start:
{
lean_object* v_res_3558_; 
v_res_3558_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg(v_t_3556_, v_init_3557_);
lean_dec_ref(v_t_3556_);
return v_res_3558_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___redArg(lean_object* v_t_3559_, lean_object* v_init_3560_){
_start:
{
lean_object* v_tree_3561_; lean_object* v___x_3562_; 
v_tree_3561_ = lean_ctor_get(v_t_3559_, 1);
v___x_3562_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg(v_tree_3561_, v_init_3560_);
return v___x_3562_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___redArg___boxed(lean_object* v_t_3563_, lean_object* v_init_3564_){
_start:
{
lean_object* v_res_3565_; 
v_res_3565_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___redArg(v_t_3563_, v_init_3564_);
lean_dec_ref(v_t_3563_);
return v_res_3565_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_size___redArg(lean_object* v_t_3566_){
_start:
{
lean_object* v___x_3567_; lean_object* v___x_3568_; 
v___x_3567_ = lean_unsigned_to_nat(0u);
v___x_3568_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___redArg(v_t_3566_, v___x_3567_);
return v___x_3568_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_size___redArg___boxed(lean_object* v_t_3569_){
_start:
{
lean_object* v_res_3570_; 
v_res_3570_ = l_Lean_ImportedConsts_size___redArg(v_t_3569_);
lean_dec_ref(v_t_3569_);
return v_res_3570_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_size(lean_object* v_00_u03b1_3571_, lean_object* v_t_3572_){
_start:
{
lean_object* v___x_3573_; 
v___x_3573_ = l_Lean_ImportedConsts_size___redArg(v_t_3572_);
return v___x_3573_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_size___boxed(lean_object* v_00_u03b1_3574_, lean_object* v_t_3575_){
_start:
{
lean_object* v_res_3576_; 
v_res_3576_ = l_Lean_ImportedConsts_size(v_00_u03b1_3574_, v_t_3575_);
lean_dec_ref(v_t_3575_);
return v_res_3576_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0(lean_object* v_00_u03b1_3577_, lean_object* v_t_3578_, lean_object* v_init_3579_){
_start:
{
lean_object* v___x_3580_; 
v___x_3580_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___redArg(v_t_3578_, v_init_3579_);
return v___x_3580_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___boxed(lean_object* v_00_u03b1_3581_, lean_object* v_t_3582_, lean_object* v_init_3583_){
_start:
{
lean_object* v_res_3584_; 
v_res_3584_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0(v_00_u03b1_3581_, v_t_3582_, v_init_3583_);
lean_dec_ref(v_t_3582_);
return v_res_3584_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0(lean_object* v_00_u03b1_3585_, lean_object* v_t_3586_, lean_object* v_init_3587_){
_start:
{
lean_object* v___x_3588_; 
v___x_3588_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg(v_t_3586_, v_init_3587_);
return v___x_3588_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___boxed(lean_object* v_00_u03b1_3589_, lean_object* v_t_3590_, lean_object* v_init_3591_){
_start:
{
lean_object* v_res_3592_; 
v_res_3592_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0(v_00_u03b1_3589_, v_t_3590_, v_init_3591_);
lean_dec_ref(v_t_3590_);
return v_res_3592_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_3593_, lean_object* v_t_3594_, lean_object* v_init_3595_){
_start:
{
lean_object* v___x_3596_; 
v___x_3596_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg(v_t_3594_, v_init_3595_);
return v___x_3596_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_3597_, lean_object* v_t_3598_, lean_object* v_init_3599_){
_start:
{
lean_object* v_res_3600_; 
v_res_3600_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1(v_00_u03b1_3597_, v_t_3598_, v_init_3599_);
lean_dec_ref(v_t_3598_);
return v_res_3600_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_3601_, lean_object* v_as_3602_, size_t v_i_3603_, size_t v_stop_3604_, lean_object* v_b_3605_){
_start:
{
lean_object* v___x_3606_; 
v___x_3606_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg(v_as_3602_, v_i_3603_, v_stop_3604_, v_b_3605_);
return v___x_3606_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_3607_, lean_object* v_as_3608_, lean_object* v_i_3609_, lean_object* v_stop_3610_, lean_object* v_b_3611_){
_start:
{
size_t v_i_boxed_3612_; size_t v_stop_boxed_3613_; lean_object* v_res_3614_; 
v_i_boxed_3612_ = lean_unbox_usize(v_i_3609_);
lean_dec(v_i_3609_);
v_stop_boxed_3613_ = lean_unbox_usize(v_stop_3610_);
lean_dec(v_stop_3610_);
v_res_3614_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2(v_00_u03b1_3607_, v_as_3608_, v_i_boxed_3612_, v_stop_boxed_3613_, v_b_3611_);
lean_dec_ref(v_as_3608_);
return v_res_3614_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_3615_, lean_object* v_as_3616_, size_t v_i_3617_, size_t v_stop_3618_, lean_object* v_b_3619_){
_start:
{
lean_object* v___x_3620_; 
v___x_3620_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg(v_as_3616_, v_i_3617_, v_stop_3618_, v_b_3619_);
return v___x_3620_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_3621_, lean_object* v_as_3622_, lean_object* v_i_3623_, lean_object* v_stop_3624_, lean_object* v_b_3625_){
_start:
{
size_t v_i_boxed_3626_; size_t v_stop_boxed_3627_; lean_object* v_res_3628_; 
v_i_boxed_3626_ = lean_unbox_usize(v_i_3623_);
lean_dec(v_i_3623_);
v_stop_boxed_3627_ = lean_unbox_usize(v_stop_3624_);
lean_dec(v_stop_3624_);
v_res_3628_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_3621_, v_as_3622_, v_i_boxed_3626_, v_stop_boxed_3627_, v_b_3625_);
lean_dec_ref(v_as_3622_);
return v_res_3628_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_fold___redArg(lean_object* v_t_3629_, lean_object* v_f_3630_, lean_object* v_init_3631_){
_start:
{
lean_object* v___x_3632_; 
v___x_3632_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(v_t_3629_, v_f_3630_, v_init_3631_);
return v___x_3632_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_fold(lean_object* v_00_u03b1_3633_, lean_object* v_00_u03c3_3634_, lean_object* v_t_3635_, lean_object* v_f_3636_, lean_object* v_init_3637_){
_start:
{
lean_object* v___x_3638_; 
v___x_3638_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(v_t_3635_, v_f_3636_, v_init_3637_);
return v___x_3638_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldM___redArg(lean_object* v_inst_3639_, lean_object* v_t_3640_, lean_object* v_f_3641_, lean_object* v_init_3642_){
_start:
{
lean_object* v___x_3643_; 
v___x_3643_ = l_Lean_ImportedConsts_foldlM___redArg(v_inst_3639_, v_t_3640_, v_f_3641_, v_init_3642_);
return v___x_3643_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldM(lean_object* v_m_3644_, lean_object* v_00_u03b1_3645_, lean_object* v_00_u03c3_3646_, lean_object* v_inst_3647_, lean_object* v_t_3648_, lean_object* v_f_3649_, lean_object* v_init_3650_){
_start:
{
lean_object* v___x_3651_; 
v___x_3651_ = l_Lean_ImportedConsts_foldlM___redArg(v_inst_3647_, v_t_3648_, v_f_3649_, v_init_3650_);
return v___x_3651_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg___lam__0(lean_object* v_l_3652_, lean_object* v_n_3653_, lean_object* v_v_3654_){
_start:
{
lean_object* v___x_3655_; lean_object* v___x_3656_; 
v___x_3655_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3655_, 0, v_n_3653_);
lean_ctor_set(v___x_3655_, 1, v_v_3654_);
v___x_3656_ = lean_array_push(v_l_3652_, v___x_3655_);
return v___x_3656_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg___lam__0(lean_object* v_l_3657_, lean_object* v_n_3658_, lean_object* v_v_3659_){
_start:
{
lean_object* v___x_3660_; lean_object* v___x_3661_; 
v___x_3660_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3660_, 0, v_n_3658_);
lean_ctor_set(v___x_3660_, 1, v_v_3659_);
v___x_3661_ = lean_array_push(v_l_3657_, v___x_3660_);
return v___x_3661_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg(lean_object* v_t_3662_, lean_object* v_init_3663_){
_start:
{
switch(lean_obj_tag(v_t_3662_))
{
case 0:
{
lean_object* v_key_3664_; lean_object* v_val_3665_; lean_object* v___x_3666_; 
v_key_3664_ = lean_ctor_get(v_t_3662_, 0);
lean_inc(v_key_3664_);
v_val_3665_ = lean_ctor_get(v_t_3662_, 1);
lean_inc(v_val_3665_);
lean_dec_ref_known(v_t_3662_, 2);
v___x_3666_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg___lam__0(v_init_3663_, v_key_3664_, v_val_3665_);
return v___x_3666_;
}
case 1:
{
lean_object* v_children_3667_; lean_object* v___x_3668_; lean_object* v___x_3669_; uint8_t v___x_3670_; 
v_children_3667_ = lean_ctor_get(v_t_3662_, 1);
lean_inc_ref(v_children_3667_);
lean_dec_ref_known(v_t_3662_, 2);
v___x_3668_ = lean_unsigned_to_nat(0u);
v___x_3669_ = lean_array_get_size(v_children_3667_);
v___x_3670_ = lean_nat_dec_lt(v___x_3668_, v___x_3669_);
if (v___x_3670_ == 0)
{
lean_dec_ref(v_children_3667_);
return v_init_3663_;
}
else
{
size_t v___x_3671_; size_t v___x_3672_; lean_object* v___x_3673_; 
v___x_3671_ = ((size_t)0ULL);
v___x_3672_ = lean_usize_of_nat(v___x_3669_);
v___x_3673_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg(v_children_3667_, v___x_3671_, v___x_3672_, v_init_3663_);
lean_dec_ref(v_children_3667_);
return v___x_3673_;
}
}
default: 
{
lean_object* v_key_3674_; lean_object* v_val_3675_; lean_object* v_children_3676_; lean_object* v___x_3677_; lean_object* v___x_3678_; lean_object* v___x_3679_; uint8_t v___x_3680_; 
v_key_3674_ = lean_ctor_get(v_t_3662_, 0);
lean_inc(v_key_3674_);
v_val_3675_ = lean_ctor_get(v_t_3662_, 1);
lean_inc(v_val_3675_);
v_children_3676_ = lean_ctor_get(v_t_3662_, 2);
lean_inc_ref(v_children_3676_);
lean_dec_ref_known(v_t_3662_, 3);
v___x_3677_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg___lam__0(v_init_3663_, v_key_3674_, v_val_3675_);
v___x_3678_ = lean_unsigned_to_nat(0u);
v___x_3679_ = lean_array_get_size(v_children_3676_);
v___x_3680_ = lean_nat_dec_lt(v___x_3678_, v___x_3679_);
if (v___x_3680_ == 0)
{
lean_dec_ref(v_children_3676_);
return v___x_3677_;
}
else
{
size_t v___x_3681_; size_t v___x_3682_; lean_object* v___x_3683_; 
v___x_3681_ = ((size_t)0ULL);
v___x_3682_ = lean_usize_of_nat(v___x_3679_);
v___x_3683_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg(v_children_3676_, v___x_3681_, v___x_3682_, v___x_3677_);
lean_dec_ref(v_children_3676_);
return v___x_3683_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_as_3684_, size_t v_i_3685_, size_t v_stop_3686_, lean_object* v_b_3687_){
_start:
{
uint8_t v___x_3688_; 
v___x_3688_ = lean_usize_dec_eq(v_i_3685_, v_stop_3686_);
if (v___x_3688_ == 0)
{
lean_object* v___x_3689_; lean_object* v___x_3690_; size_t v___x_3691_; size_t v___x_3692_; 
v___x_3689_ = lean_array_uget_borrowed(v_as_3684_, v_i_3685_);
lean_inc(v___x_3689_);
v___x_3690_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg(v___x_3689_, v_b_3687_);
v___x_3691_ = ((size_t)1ULL);
v___x_3692_ = lean_usize_add(v_i_3685_, v___x_3691_);
v_i_3685_ = v___x_3692_;
v_b_3687_ = v___x_3690_;
goto _start;
}
else
{
return v_b_3687_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_as_3694_, lean_object* v_i_3695_, lean_object* v_stop_3696_, lean_object* v_b_3697_){
_start:
{
size_t v_i_boxed_3698_; size_t v_stop_boxed_3699_; lean_object* v_res_3700_; 
v_i_boxed_3698_ = lean_unbox_usize(v_i_3695_);
lean_dec(v_i_3695_);
v_stop_boxed_3699_ = lean_unbox_usize(v_stop_3696_);
lean_dec(v_stop_3696_);
v_res_3700_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg(v_as_3694_, v_i_boxed_3698_, v_stop_boxed_3699_, v_b_3697_);
lean_dec_ref(v_as_3694_);
return v_res_3700_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg(lean_object* v_t_3701_, lean_object* v_init_3702_){
_start:
{
switch(lean_obj_tag(v_t_3701_))
{
case 0:
{
lean_object* v_tree_3703_; lean_object* v___x_3704_; 
v_tree_3703_ = lean_ctor_get(v_t_3701_, 1);
lean_inc_ref(v_tree_3703_);
lean_dec_ref_known(v_t_3701_, 2);
v___x_3704_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg(v_tree_3703_, v_init_3702_);
return v___x_3704_;
}
case 1:
{
lean_object* v_key_3705_; lean_object* v_entry_x3f_3706_; lean_object* v_children_3707_; lean_object* v_s_3709_; 
v_key_3705_ = lean_ctor_get(v_t_3701_, 0);
lean_inc(v_key_3705_);
v_entry_x3f_3706_ = lean_ctor_get(v_t_3701_, 1);
lean_inc(v_entry_x3f_3706_);
v_children_3707_ = lean_ctor_get(v_t_3701_, 2);
lean_inc_ref(v_children_3707_);
lean_dec_ref_known(v_t_3701_, 3);
if (lean_obj_tag(v_entry_x3f_3706_) == 1)
{
lean_object* v_val_3716_; lean_object* v_fst_3717_; lean_object* v___x_3718_; 
v_val_3716_ = lean_ctor_get(v_entry_x3f_3706_, 0);
lean_inc(v_val_3716_);
lean_dec_ref_known(v_entry_x3f_3706_, 1);
v_fst_3717_ = lean_ctor_get(v_val_3716_, 0);
lean_inc(v_fst_3717_);
lean_dec(v_val_3716_);
v___x_3718_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg___lam__0(v_init_3702_, v_key_3705_, v_fst_3717_);
v_s_3709_ = v___x_3718_;
goto v___jp_3708_;
}
else
{
lean_dec(v_entry_x3f_3706_);
lean_dec(v_key_3705_);
v_s_3709_ = v_init_3702_;
goto v___jp_3708_;
}
v___jp_3708_:
{
lean_object* v___x_3710_; lean_object* v___x_3711_; uint8_t v___x_3712_; 
v___x_3710_ = lean_unsigned_to_nat(0u);
v___x_3711_ = lean_array_get_size(v_children_3707_);
v___x_3712_ = lean_nat_dec_lt(v___x_3710_, v___x_3711_);
if (v___x_3712_ == 0)
{
lean_dec_ref(v_children_3707_);
return v_s_3709_;
}
else
{
size_t v___x_3713_; size_t v___x_3714_; lean_object* v___x_3715_; 
v___x_3713_ = ((size_t)0ULL);
v___x_3714_ = lean_usize_of_nat(v___x_3711_);
v___x_3715_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg(v_children_3707_, v___x_3713_, v___x_3714_, v_s_3709_);
lean_dec_ref(v_children_3707_);
return v___x_3715_;
}
}
}
default: 
{
lean_object* v_key_3719_; lean_object* v_entry_x3f_3720_; lean_object* v_children_3721_; lean_object* v_s_3723_; 
v_key_3719_ = lean_ctor_get(v_t_3701_, 0);
lean_inc(v_key_3719_);
v_entry_x3f_3720_ = lean_ctor_get(v_t_3701_, 1);
lean_inc(v_entry_x3f_3720_);
v_children_3721_ = lean_ctor_get(v_t_3701_, 2);
lean_inc_ref(v_children_3721_);
lean_dec_ref_known(v_t_3701_, 3);
if (lean_obj_tag(v_entry_x3f_3720_) == 1)
{
lean_object* v_val_3731_; lean_object* v_fst_3732_; lean_object* v___x_3733_; 
v_val_3731_ = lean_ctor_get(v_entry_x3f_3720_, 0);
lean_inc(v_val_3731_);
lean_dec_ref_known(v_entry_x3f_3720_, 1);
v_fst_3732_ = lean_ctor_get(v_val_3731_, 0);
lean_inc(v_fst_3732_);
lean_dec(v_val_3731_);
v___x_3733_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg___lam__0(v_init_3702_, v_key_3719_, v_fst_3732_);
v_s_3723_ = v___x_3733_;
goto v___jp_3722_;
}
else
{
lean_dec(v_entry_x3f_3720_);
lean_dec(v_key_3719_);
v_s_3723_ = v_init_3702_;
goto v___jp_3722_;
}
v___jp_3722_:
{
lean_object* v___x_3724_; lean_object* v___x_3725_; lean_object* v___x_3726_; uint8_t v___x_3727_; 
v___x_3724_ = lean_thunk_get_own(v_children_3721_);
lean_dec_ref(v_children_3721_);
v___x_3725_ = lean_unsigned_to_nat(0u);
v___x_3726_ = lean_array_get_size(v___x_3724_);
v___x_3727_ = lean_nat_dec_lt(v___x_3725_, v___x_3726_);
if (v___x_3727_ == 0)
{
lean_dec(v___x_3724_);
return v_s_3723_;
}
else
{
size_t v___x_3728_; size_t v___x_3729_; lean_object* v___x_3730_; 
v___x_3728_ = ((size_t)0ULL);
v___x_3729_ = lean_usize_of_nat(v___x_3726_);
v___x_3730_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg(v___x_3724_, v___x_3728_, v___x_3729_, v_s_3723_);
lean_dec(v___x_3724_);
return v___x_3730_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg(lean_object* v_as_3734_, size_t v_i_3735_, size_t v_stop_3736_, lean_object* v_b_3737_){
_start:
{
uint8_t v___x_3738_; 
v___x_3738_ = lean_usize_dec_eq(v_i_3735_, v_stop_3736_);
if (v___x_3738_ == 0)
{
lean_object* v___x_3739_; lean_object* v___x_3740_; size_t v___x_3741_; size_t v___x_3742_; 
v___x_3739_ = lean_array_uget_borrowed(v_as_3734_, v_i_3735_);
lean_inc(v___x_3739_);
v___x_3740_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg(v___x_3739_, v_b_3737_);
v___x_3741_ = ((size_t)1ULL);
v___x_3742_ = lean_usize_add(v_i_3735_, v___x_3741_);
v_i_3735_ = v___x_3742_;
v_b_3737_ = v___x_3740_;
goto _start;
}
else
{
return v_b_3737_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_as_3744_, lean_object* v_i_3745_, lean_object* v_stop_3746_, lean_object* v_b_3747_){
_start:
{
size_t v_i_boxed_3748_; size_t v_stop_boxed_3749_; lean_object* v_res_3750_; 
v_i_boxed_3748_ = lean_unbox_usize(v_i_3745_);
lean_dec(v_i_3745_);
v_stop_boxed_3749_ = lean_unbox_usize(v_stop_3746_);
lean_dec(v_stop_3746_);
v_res_3750_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg(v_as_3744_, v_i_boxed_3748_, v_stop_boxed_3749_, v_b_3747_);
lean_dec_ref(v_as_3744_);
return v_res_3750_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0___redArg(lean_object* v_t_3751_, lean_object* v_init_3752_){
_start:
{
lean_object* v_tree_3753_; lean_object* v___x_3754_; 
v_tree_3753_ = lean_ctor_get(v_t_3751_, 1);
lean_inc_ref(v_tree_3753_);
lean_dec_ref(v_t_3751_);
v___x_3754_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg(v_tree_3753_, v_init_3752_);
return v___x_3754_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_toArray___redArg(lean_object* v_t_3757_){
_start:
{
lean_object* v___x_3758_; lean_object* v___x_3759_; 
v___x_3758_ = ((lean_object*)(l_Lean_ImportedConsts_toArray___redArg___closed__0));
v___x_3759_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0___redArg(v_t_3757_, v___x_3758_);
return v___x_3759_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_toArray(lean_object* v_00_u03b1_3760_, lean_object* v_t_3761_){
_start:
{
lean_object* v___x_3762_; 
v___x_3762_ = l_Lean_ImportedConsts_toArray___redArg(v_t_3761_);
return v___x_3762_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0(lean_object* v_00_u03b1_3763_, lean_object* v_t_3764_, lean_object* v_init_3765_){
_start:
{
lean_object* v___x_3766_; 
v___x_3766_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0___redArg(v_t_3764_, v_init_3765_);
return v___x_3766_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0(lean_object* v_00_u03b1_3767_, lean_object* v_t_3768_, lean_object* v_init_3769_){
_start:
{
lean_object* v___x_3770_; 
v___x_3770_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg(v_t_3768_, v_init_3769_);
return v___x_3770_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_3771_, lean_object* v_t_3772_, lean_object* v_init_3773_){
_start:
{
lean_object* v___x_3774_; 
v___x_3774_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg(v_t_3772_, v_init_3773_);
return v___x_3774_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_3775_, lean_object* v_as_3776_, size_t v_i_3777_, size_t v_stop_3778_, lean_object* v_b_3779_){
_start:
{
lean_object* v___x_3780_; 
v___x_3780_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg(v_as_3776_, v_i_3777_, v_stop_3778_, v_b_3779_);
return v___x_3780_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_3781_, lean_object* v_as_3782_, lean_object* v_i_3783_, lean_object* v_stop_3784_, lean_object* v_b_3785_){
_start:
{
size_t v_i_boxed_3786_; size_t v_stop_boxed_3787_; lean_object* v_res_3788_; 
v_i_boxed_3786_ = lean_unbox_usize(v_i_3783_);
lean_dec(v_i_3783_);
v_stop_boxed_3787_ = lean_unbox_usize(v_stop_3784_);
lean_dec(v_stop_3784_);
v_res_3788_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2(v_00_u03b1_3781_, v_as_3782_, v_i_boxed_3786_, v_stop_boxed_3787_, v_b_3785_);
lean_dec_ref(v_as_3782_);
return v_res_3788_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_3789_, lean_object* v_as_3790_, size_t v_i_3791_, size_t v_stop_3792_, lean_object* v_b_3793_){
_start:
{
lean_object* v___x_3794_; 
v___x_3794_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg(v_as_3790_, v_i_3791_, v_stop_3792_, v_b_3793_);
return v___x_3794_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_3795_, lean_object* v_as_3796_, lean_object* v_i_3797_, lean_object* v_stop_3798_, lean_object* v_b_3799_){
_start:
{
size_t v_i_boxed_3800_; size_t v_stop_boxed_3801_; lean_object* v_res_3802_; 
v_i_boxed_3800_ = lean_unbox_usize(v_i_3797_);
lean_dec(v_i_3797_);
v_stop_boxed_3801_ = lean_unbox_usize(v_stop_3798_);
lean_dec(v_stop_3798_);
v_res_3802_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_3795_, v_as_3796_, v_i_boxed_3800_, v_stop_boxed_3801_, v_b_3799_);
lean_dec_ref(v_as_3796_);
return v_res_3802_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1___redArg(lean_object* v_t_3803_, lean_object* v_init_3804_){
_start:
{
switch(lean_obj_tag(v_t_3803_))
{
case 0:
{
lean_object* v_val_3805_; lean_object* v___x_3807_; uint8_t v_isShared_3808_; uint8_t v_isSharedCheck_3812_; 
v_val_3805_ = lean_ctor_get(v_t_3803_, 1);
v_isSharedCheck_3812_ = !lean_is_exclusive(v_t_3803_);
if (v_isSharedCheck_3812_ == 0)
{
lean_object* v_unused_3813_; 
v_unused_3813_ = lean_ctor_get(v_t_3803_, 0);
lean_dec(v_unused_3813_);
v___x_3807_ = v_t_3803_;
v_isShared_3808_ = v_isSharedCheck_3812_;
goto v_resetjp_3806_;
}
else
{
lean_inc(v_val_3805_);
lean_dec(v_t_3803_);
v___x_3807_ = lean_box(0);
v_isShared_3808_ = v_isSharedCheck_3812_;
goto v_resetjp_3806_;
}
v_resetjp_3806_:
{
lean_object* v___x_3810_; 
if (v_isShared_3808_ == 0)
{
lean_ctor_set_tag(v___x_3807_, 1);
lean_ctor_set(v___x_3807_, 1, v_init_3804_);
lean_ctor_set(v___x_3807_, 0, v_val_3805_);
v___x_3810_ = v___x_3807_;
goto v_reusejp_3809_;
}
else
{
lean_object* v_reuseFailAlloc_3811_; 
v_reuseFailAlloc_3811_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3811_, 0, v_val_3805_);
lean_ctor_set(v_reuseFailAlloc_3811_, 1, v_init_3804_);
v___x_3810_ = v_reuseFailAlloc_3811_;
goto v_reusejp_3809_;
}
v_reusejp_3809_:
{
return v___x_3810_;
}
}
}
case 1:
{
lean_object* v_children_3814_; lean_object* v___x_3815_; lean_object* v___x_3816_; uint8_t v___x_3817_; 
v_children_3814_ = lean_ctor_get(v_t_3803_, 1);
lean_inc_ref(v_children_3814_);
lean_dec_ref_known(v_t_3803_, 2);
v___x_3815_ = lean_unsigned_to_nat(0u);
v___x_3816_ = lean_array_get_size(v_children_3814_);
v___x_3817_ = lean_nat_dec_lt(v___x_3815_, v___x_3816_);
if (v___x_3817_ == 0)
{
lean_dec_ref(v_children_3814_);
return v_init_3804_;
}
else
{
size_t v___x_3818_; size_t v___x_3819_; lean_object* v___x_3820_; 
v___x_3818_ = ((size_t)0ULL);
v___x_3819_ = lean_usize_of_nat(v___x_3816_);
v___x_3820_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg(v_children_3814_, v___x_3818_, v___x_3819_, v_init_3804_);
lean_dec_ref(v_children_3814_);
return v___x_3820_;
}
}
default: 
{
lean_object* v_val_3821_; lean_object* v_children_3822_; lean_object* v___x_3823_; lean_object* v___x_3824_; lean_object* v___x_3825_; uint8_t v___x_3826_; 
v_val_3821_ = lean_ctor_get(v_t_3803_, 1);
lean_inc(v_val_3821_);
v_children_3822_ = lean_ctor_get(v_t_3803_, 2);
lean_inc_ref(v_children_3822_);
lean_dec_ref_known(v_t_3803_, 3);
v___x_3823_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3823_, 0, v_val_3821_);
lean_ctor_set(v___x_3823_, 1, v_init_3804_);
v___x_3824_ = lean_unsigned_to_nat(0u);
v___x_3825_ = lean_array_get_size(v_children_3822_);
v___x_3826_ = lean_nat_dec_lt(v___x_3824_, v___x_3825_);
if (v___x_3826_ == 0)
{
lean_dec_ref(v_children_3822_);
return v___x_3823_;
}
else
{
size_t v___x_3827_; size_t v___x_3828_; lean_object* v___x_3829_; 
v___x_3827_ = ((size_t)0ULL);
v___x_3828_ = lean_usize_of_nat(v___x_3825_);
v___x_3829_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg(v_children_3822_, v___x_3827_, v___x_3828_, v___x_3823_);
lean_dec_ref(v_children_3822_);
return v___x_3829_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_as_3830_, size_t v_i_3831_, size_t v_stop_3832_, lean_object* v_b_3833_){
_start:
{
uint8_t v___x_3834_; 
v___x_3834_ = lean_usize_dec_eq(v_i_3831_, v_stop_3832_);
if (v___x_3834_ == 0)
{
lean_object* v___x_3835_; lean_object* v___x_3836_; size_t v___x_3837_; size_t v___x_3838_; 
v___x_3835_ = lean_array_uget_borrowed(v_as_3830_, v_i_3831_);
lean_inc(v___x_3835_);
v___x_3836_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1___redArg(v___x_3835_, v_b_3833_);
v___x_3837_ = ((size_t)1ULL);
v___x_3838_ = lean_usize_add(v_i_3831_, v___x_3837_);
v_i_3831_ = v___x_3838_;
v_b_3833_ = v___x_3836_;
goto _start;
}
else
{
return v_b_3833_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_as_3840_, lean_object* v_i_3841_, lean_object* v_stop_3842_, lean_object* v_b_3843_){
_start:
{
size_t v_i_boxed_3844_; size_t v_stop_boxed_3845_; lean_object* v_res_3846_; 
v_i_boxed_3844_ = lean_unbox_usize(v_i_3841_);
lean_dec(v_i_3841_);
v_stop_boxed_3845_ = lean_unbox_usize(v_stop_3842_);
lean_dec(v_stop_3842_);
v_res_3846_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg(v_as_3840_, v_i_boxed_3844_, v_stop_boxed_3845_, v_b_3843_);
lean_dec_ref(v_as_3840_);
return v_res_3846_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0___redArg(lean_object* v_t_3847_, lean_object* v_init_3848_){
_start:
{
switch(lean_obj_tag(v_t_3847_))
{
case 0:
{
lean_object* v_tree_3849_; lean_object* v___x_3850_; 
v_tree_3849_ = lean_ctor_get(v_t_3847_, 1);
lean_inc_ref(v_tree_3849_);
lean_dec_ref_known(v_t_3847_, 2);
v___x_3850_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1___redArg(v_tree_3849_, v_init_3848_);
return v___x_3850_;
}
case 1:
{
lean_object* v_entry_x3f_3851_; lean_object* v_children_3852_; lean_object* v_s_3854_; 
v_entry_x3f_3851_ = lean_ctor_get(v_t_3847_, 1);
lean_inc(v_entry_x3f_3851_);
v_children_3852_ = lean_ctor_get(v_t_3847_, 2);
lean_inc_ref(v_children_3852_);
lean_dec_ref_known(v_t_3847_, 3);
if (lean_obj_tag(v_entry_x3f_3851_) == 1)
{
lean_object* v_val_3861_; lean_object* v_fst_3862_; lean_object* v___x_3864_; uint8_t v_isShared_3865_; uint8_t v_isSharedCheck_3869_; 
v_val_3861_ = lean_ctor_get(v_entry_x3f_3851_, 0);
lean_inc(v_val_3861_);
lean_dec_ref_known(v_entry_x3f_3851_, 1);
v_fst_3862_ = lean_ctor_get(v_val_3861_, 0);
v_isSharedCheck_3869_ = !lean_is_exclusive(v_val_3861_);
if (v_isSharedCheck_3869_ == 0)
{
lean_object* v_unused_3870_; 
v_unused_3870_ = lean_ctor_get(v_val_3861_, 1);
lean_dec(v_unused_3870_);
v___x_3864_ = v_val_3861_;
v_isShared_3865_ = v_isSharedCheck_3869_;
goto v_resetjp_3863_;
}
else
{
lean_inc(v_fst_3862_);
lean_dec(v_val_3861_);
v___x_3864_ = lean_box(0);
v_isShared_3865_ = v_isSharedCheck_3869_;
goto v_resetjp_3863_;
}
v_resetjp_3863_:
{
lean_object* v___x_3867_; 
if (v_isShared_3865_ == 0)
{
lean_ctor_set_tag(v___x_3864_, 1);
lean_ctor_set(v___x_3864_, 1, v_init_3848_);
v___x_3867_ = v___x_3864_;
goto v_reusejp_3866_;
}
else
{
lean_object* v_reuseFailAlloc_3868_; 
v_reuseFailAlloc_3868_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3868_, 0, v_fst_3862_);
lean_ctor_set(v_reuseFailAlloc_3868_, 1, v_init_3848_);
v___x_3867_ = v_reuseFailAlloc_3868_;
goto v_reusejp_3866_;
}
v_reusejp_3866_:
{
v_s_3854_ = v___x_3867_;
goto v___jp_3853_;
}
}
}
else
{
lean_dec(v_entry_x3f_3851_);
v_s_3854_ = v_init_3848_;
goto v___jp_3853_;
}
v___jp_3853_:
{
lean_object* v___x_3855_; lean_object* v___x_3856_; uint8_t v___x_3857_; 
v___x_3855_ = lean_unsigned_to_nat(0u);
v___x_3856_ = lean_array_get_size(v_children_3852_);
v___x_3857_ = lean_nat_dec_lt(v___x_3855_, v___x_3856_);
if (v___x_3857_ == 0)
{
lean_dec_ref(v_children_3852_);
return v_s_3854_;
}
else
{
size_t v___x_3858_; size_t v___x_3859_; lean_object* v___x_3860_; 
v___x_3858_ = ((size_t)0ULL);
v___x_3859_ = lean_usize_of_nat(v___x_3856_);
v___x_3860_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg(v_children_3852_, v___x_3858_, v___x_3859_, v_s_3854_);
lean_dec_ref(v_children_3852_);
return v___x_3860_;
}
}
}
default: 
{
lean_object* v_entry_x3f_3871_; lean_object* v_children_3872_; lean_object* v_s_3874_; 
v_entry_x3f_3871_ = lean_ctor_get(v_t_3847_, 1);
lean_inc(v_entry_x3f_3871_);
v_children_3872_ = lean_ctor_get(v_t_3847_, 2);
lean_inc_ref(v_children_3872_);
lean_dec_ref_known(v_t_3847_, 3);
if (lean_obj_tag(v_entry_x3f_3871_) == 1)
{
lean_object* v_val_3882_; lean_object* v_fst_3883_; lean_object* v___x_3885_; uint8_t v_isShared_3886_; uint8_t v_isSharedCheck_3890_; 
v_val_3882_ = lean_ctor_get(v_entry_x3f_3871_, 0);
lean_inc(v_val_3882_);
lean_dec_ref_known(v_entry_x3f_3871_, 1);
v_fst_3883_ = lean_ctor_get(v_val_3882_, 0);
v_isSharedCheck_3890_ = !lean_is_exclusive(v_val_3882_);
if (v_isSharedCheck_3890_ == 0)
{
lean_object* v_unused_3891_; 
v_unused_3891_ = lean_ctor_get(v_val_3882_, 1);
lean_dec(v_unused_3891_);
v___x_3885_ = v_val_3882_;
v_isShared_3886_ = v_isSharedCheck_3890_;
goto v_resetjp_3884_;
}
else
{
lean_inc(v_fst_3883_);
lean_dec(v_val_3882_);
v___x_3885_ = lean_box(0);
v_isShared_3886_ = v_isSharedCheck_3890_;
goto v_resetjp_3884_;
}
v_resetjp_3884_:
{
lean_object* v___x_3888_; 
if (v_isShared_3886_ == 0)
{
lean_ctor_set_tag(v___x_3885_, 1);
lean_ctor_set(v___x_3885_, 1, v_init_3848_);
v___x_3888_ = v___x_3885_;
goto v_reusejp_3887_;
}
else
{
lean_object* v_reuseFailAlloc_3889_; 
v_reuseFailAlloc_3889_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3889_, 0, v_fst_3883_);
lean_ctor_set(v_reuseFailAlloc_3889_, 1, v_init_3848_);
v___x_3888_ = v_reuseFailAlloc_3889_;
goto v_reusejp_3887_;
}
v_reusejp_3887_:
{
v_s_3874_ = v___x_3888_;
goto v___jp_3873_;
}
}
}
else
{
lean_dec(v_entry_x3f_3871_);
v_s_3874_ = v_init_3848_;
goto v___jp_3873_;
}
v___jp_3873_:
{
lean_object* v___x_3875_; lean_object* v___x_3876_; lean_object* v___x_3877_; uint8_t v___x_3878_; 
v___x_3875_ = lean_thunk_get_own(v_children_3872_);
lean_dec_ref(v_children_3872_);
v___x_3876_ = lean_unsigned_to_nat(0u);
v___x_3877_ = lean_array_get_size(v___x_3875_);
v___x_3878_ = lean_nat_dec_lt(v___x_3876_, v___x_3877_);
if (v___x_3878_ == 0)
{
lean_dec(v___x_3875_);
return v_s_3874_;
}
else
{
size_t v___x_3879_; size_t v___x_3880_; lean_object* v___x_3881_; 
v___x_3879_ = ((size_t)0ULL);
v___x_3880_ = lean_usize_of_nat(v___x_3877_);
v___x_3881_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg(v___x_3875_, v___x_3879_, v___x_3880_, v_s_3874_);
lean_dec(v___x_3875_);
return v___x_3881_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg(lean_object* v_as_3892_, size_t v_i_3893_, size_t v_stop_3894_, lean_object* v_b_3895_){
_start:
{
uint8_t v___x_3896_; 
v___x_3896_ = lean_usize_dec_eq(v_i_3893_, v_stop_3894_);
if (v___x_3896_ == 0)
{
lean_object* v___x_3897_; lean_object* v___x_3898_; size_t v___x_3899_; size_t v___x_3900_; 
v___x_3897_ = lean_array_uget_borrowed(v_as_3892_, v_i_3893_);
lean_inc(v___x_3897_);
v___x_3898_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0___redArg(v___x_3897_, v_b_3895_);
v___x_3899_ = ((size_t)1ULL);
v___x_3900_ = lean_usize_add(v_i_3893_, v___x_3899_);
v_i_3893_ = v___x_3900_;
v_b_3895_ = v___x_3898_;
goto _start;
}
else
{
return v_b_3895_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_as_3902_, lean_object* v_i_3903_, lean_object* v_stop_3904_, lean_object* v_b_3905_){
_start:
{
size_t v_i_boxed_3906_; size_t v_stop_boxed_3907_; lean_object* v_res_3908_; 
v_i_boxed_3906_ = lean_unbox_usize(v_i_3903_);
lean_dec(v_i_3903_);
v_stop_boxed_3907_ = lean_unbox_usize(v_stop_3904_);
lean_dec(v_stop_3904_);
v_res_3908_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg(v_as_3902_, v_i_boxed_3906_, v_stop_boxed_3907_, v_b_3905_);
lean_dec_ref(v_as_3902_);
return v_res_3908_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0___redArg(lean_object* v_t_3909_, lean_object* v_init_3910_){
_start:
{
lean_object* v_tree_3911_; lean_object* v___x_3912_; 
v_tree_3911_ = lean_ctor_get(v_t_3909_, 1);
lean_inc_ref(v_tree_3911_);
lean_dec_ref(v_t_3909_);
v___x_3912_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0___redArg(v_tree_3911_, v_init_3910_);
return v___x_3912_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_values___redArg(lean_object* v_t_3913_){
_start:
{
lean_object* v___x_3914_; lean_object* v___x_3915_; 
v___x_3914_ = lean_box(0);
v___x_3915_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0___redArg(v_t_3913_, v___x_3914_);
return v___x_3915_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_values(lean_object* v_00_u03b1_3916_, lean_object* v_t_3917_){
_start:
{
lean_object* v___x_3918_; 
v___x_3918_ = l_Lean_ImportedConsts_values___redArg(v_t_3917_);
return v___x_3918_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0(lean_object* v_00_u03b1_3919_, lean_object* v_t_3920_, lean_object* v_init_3921_){
_start:
{
lean_object* v___x_3922_; 
v___x_3922_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0___redArg(v_t_3920_, v_init_3921_);
return v___x_3922_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0(lean_object* v_00_u03b1_3923_, lean_object* v_t_3924_, lean_object* v_init_3925_){
_start:
{
lean_object* v___x_3926_; 
v___x_3926_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0___redArg(v_t_3924_, v_init_3925_);
return v___x_3926_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_3927_, lean_object* v_t_3928_, lean_object* v_init_3929_){
_start:
{
lean_object* v___x_3930_; 
v___x_3930_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1___redArg(v_t_3928_, v_init_3929_);
return v___x_3930_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_3931_, lean_object* v_as_3932_, size_t v_i_3933_, size_t v_stop_3934_, lean_object* v_b_3935_){
_start:
{
lean_object* v___x_3936_; 
v___x_3936_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg(v_as_3932_, v_i_3933_, v_stop_3934_, v_b_3935_);
return v___x_3936_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_3937_, lean_object* v_as_3938_, lean_object* v_i_3939_, lean_object* v_stop_3940_, lean_object* v_b_3941_){
_start:
{
size_t v_i_boxed_3942_; size_t v_stop_boxed_3943_; lean_object* v_res_3944_; 
v_i_boxed_3942_ = lean_unbox_usize(v_i_3939_);
lean_dec(v_i_3939_);
v_stop_boxed_3943_ = lean_unbox_usize(v_stop_3940_);
lean_dec(v_stop_3940_);
v_res_3944_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2(v_00_u03b1_3937_, v_as_3938_, v_i_boxed_3942_, v_stop_boxed_3943_, v_b_3941_);
lean_dec_ref(v_as_3938_);
return v_res_3944_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_3945_, lean_object* v_as_3946_, size_t v_i_3947_, size_t v_stop_3948_, lean_object* v_b_3949_){
_start:
{
lean_object* v___x_3950_; 
v___x_3950_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg(v_as_3946_, v_i_3947_, v_stop_3948_, v_b_3949_);
return v___x_3950_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_3951_, lean_object* v_as_3952_, lean_object* v_i_3953_, lean_object* v_stop_3954_, lean_object* v_b_3955_){
_start:
{
size_t v_i_boxed_3956_; size_t v_stop_boxed_3957_; lean_object* v_res_3958_; 
v_i_boxed_3956_ = lean_unbox_usize(v_i_3953_);
lean_dec(v_i_3953_);
v_stop_boxed_3957_ = lean_unbox_usize(v_stop_3954_);
lean_dec(v_stop_3954_);
v_res_3958_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_3951_, v_as_3952_, v_i_boxed_3956_, v_stop_boxed_3957_, v_b_3955_);
lean_dec_ref(v_as_3952_);
return v_res_3958_;
}
}
static lean_object* _init_l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_3962_; lean_object* v___x_3963_; lean_object* v___x_3964_; lean_object* v___x_3965_; lean_object* v___x_3966_; lean_object* v___x_3967_; 
v___x_3962_ = ((lean_object*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__2));
v___x_3963_ = lean_unsigned_to_nat(14u);
v___x_3964_ = lean_unsigned_to_nat(22u);
v___x_3965_ = ((lean_object*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__1));
v___x_3966_ = ((lean_object*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__0));
v___x_3967_ = l_mkPanicMessageWithDecl(v___x_3966_, v___x_3965_, v___x_3964_, v___x_3963_, v___x_3962_);
return v___x_3967_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0(lean_object* v_inst_3968_, lean_object* v_t_3969_, lean_object* v_n_3970_, lean_object* v_x_3971_){
_start:
{
lean_object* v___x_3972_; 
v___x_3972_ = l_Lean_ImportedConsts_find_x3f___redArg(v_t_3969_, v_n_3970_);
if (lean_obj_tag(v___x_3972_) == 0)
{
lean_object* v___x_3973_; lean_object* v___x_3974_; 
v___x_3973_ = lean_obj_once(&l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__3, &l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__3_once, _init_l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__3);
v___x_3974_ = l_panic___redArg(v_inst_3968_, v___x_3973_);
return v___x_3974_;
}
else
{
lean_object* v_val_3975_; 
v_val_3975_ = lean_ctor_get(v___x_3972_, 0);
lean_inc(v_val_3975_);
lean_dec_ref_known(v___x_3972_, 1);
return v_val_3975_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___boxed(lean_object* v_inst_3976_, lean_object* v_t_3977_, lean_object* v_n_3978_, lean_object* v_x_3979_){
_start:
{
lean_object* v_res_3980_; 
v_res_3980_ = l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0(v_inst_3976_, v_t_3977_, v_n_3978_, v_x_3979_);
lean_dec(v_inst_3976_);
return v_res_3980_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__1(lean_object* v_inst_3981_, lean_object* v_xs_3982_, lean_object* v_i_3983_){
_start:
{
lean_object* v___x_3984_; 
v___x_3984_ = l_Lean_ImportedConsts_find_x3f___redArg(v_xs_3982_, v_i_3983_);
if (lean_obj_tag(v___x_3984_) == 0)
{
lean_object* v___x_3985_; 
v___x_3985_ = l_outOfBounds___redArg(v_inst_3981_);
return v___x_3985_;
}
else
{
lean_object* v_val_3986_; 
v_val_3986_ = lean_ctor_get(v___x_3984_, 0);
lean_inc(v_val_3986_);
lean_dec_ref_known(v___x_3984_, 1);
return v_val_3986_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__1___boxed(lean_object* v_inst_3987_, lean_object* v_xs_3988_, lean_object* v_i_3989_){
_start:
{
lean_object* v_res_3990_; 
v_res_3990_ = l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__1(v_inst_3987_, v_xs_3988_, v_i_3989_);
lean_dec(v_inst_3987_);
return v_res_3990_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg(lean_object* v_inst_3993_){
_start:
{
lean_object* v___f_3994_; lean_object* v___f_3995_; lean_object* v___f_3996_; lean_object* v___x_3997_; 
v___f_3994_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_3994_, 0, v_inst_3993_);
v___f_3995_ = ((lean_object*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___closed__0));
v___f_3996_ = ((lean_object*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___closed__1));
v___x_3997_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3997_, 0, v___f_3994_);
lean_ctor_set(v___x_3997_, 1, v___f_3995_);
lean_ctor_set(v___x_3997_, 2, v___f_3996_);
return v___x_3997_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited(lean_object* v_00_u03b1_3998_, lean_object* v_inst_3999_){
_start:
{
lean_object* v___x_4000_; 
v___x_4000_ = l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg(v_inst_3999_);
return v___x_4000_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg___lam__0(lean_object* v_f_4001_, lean_object* v_n_4002_, lean_object* v_v_4003_){
_start:
{
lean_object* v___x_4004_; lean_object* v___x_4005_; 
v___x_4004_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4004_, 0, v_n_4002_);
lean_ctor_set(v___x_4004_, 1, v_v_4003_);
v___x_4005_ = lean_apply_1(v_f_4001_, v___x_4004_);
return v___x_4005_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg___lam__1(lean_object* v_inst_4006_, lean_object* v_t_4007_, lean_object* v_f_4008_){
_start:
{
lean_object* v___f_4009_; lean_object* v___x_4010_; 
v___f_4009_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg___lam__0), 3, 1);
lean_closure_set(v___f_4009_, 0, v_f_4008_);
v___x_4010_ = l_Lean_ImportedConsts_forM___redArg(v_inst_4006_, v_t_4007_, v___f_4009_);
return v___x_4010_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg(lean_object* v_inst_4011_){
_start:
{
lean_object* v___f_4012_; 
v___f_4012_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg___lam__1), 3, 1);
lean_closure_set(v___f_4012_, 0, v_inst_4011_);
return v___f_4012_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForMProdNameOfMonad(lean_object* v_m_4013_, lean_object* v_00_u03b1_4014_, lean_object* v_inst_4015_){
_start:
{
lean_object* v___f_4016_; 
v___f_4016_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg___lam__1), 3, 1);
lean_closure_set(v___f_4016_, 0, v_inst_4015_);
return v___f_4016_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__0(lean_object* v_toPure_4017_, lean_object* v_____do__lift_4018_){
_start:
{
if (lean_obj_tag(v_____do__lift_4018_) == 0)
{
lean_object* v_a_4019_; lean_object* v___x_4020_; 
v_a_4019_ = lean_ctor_get(v_____do__lift_4018_, 0);
lean_inc(v_a_4019_);
lean_dec_ref_known(v_____do__lift_4018_, 1);
v___x_4020_ = lean_apply_2(v_toPure_4017_, lean_box(0), v_a_4019_);
return v___x_4020_;
}
else
{
lean_object* v_a_4021_; lean_object* v_snd_4022_; lean_object* v___x_4023_; 
v_a_4021_ = lean_ctor_get(v_____do__lift_4018_, 0);
lean_inc(v_a_4021_);
lean_dec_ref_known(v_____do__lift_4018_, 1);
v_snd_4022_ = lean_ctor_get(v_a_4021_, 1);
lean_inc(v_snd_4022_);
lean_dec(v_a_4021_);
v___x_4023_ = lean_apply_2(v_toPure_4017_, lean_box(0), v_snd_4022_);
return v___x_4023_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__1(lean_object* v_toPure_4024_, lean_object* v_____do__lift_4025_){
_start:
{
if (lean_obj_tag(v_____do__lift_4025_) == 0)
{
lean_object* v_a_4026_; lean_object* v___x_4028_; uint8_t v_isShared_4029_; uint8_t v_isSharedCheck_4034_; 
v_a_4026_ = lean_ctor_get(v_____do__lift_4025_, 0);
v_isSharedCheck_4034_ = !lean_is_exclusive(v_____do__lift_4025_);
if (v_isSharedCheck_4034_ == 0)
{
v___x_4028_ = v_____do__lift_4025_;
v_isShared_4029_ = v_isSharedCheck_4034_;
goto v_resetjp_4027_;
}
else
{
lean_inc(v_a_4026_);
lean_dec(v_____do__lift_4025_);
v___x_4028_ = lean_box(0);
v_isShared_4029_ = v_isSharedCheck_4034_;
goto v_resetjp_4027_;
}
v_resetjp_4027_:
{
lean_object* v___x_4031_; 
if (v_isShared_4029_ == 0)
{
v___x_4031_ = v___x_4028_;
goto v_reusejp_4030_;
}
else
{
lean_object* v_reuseFailAlloc_4033_; 
v_reuseFailAlloc_4033_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4033_, 0, v_a_4026_);
v___x_4031_ = v_reuseFailAlloc_4033_;
goto v_reusejp_4030_;
}
v_reusejp_4030_:
{
lean_object* v___x_4032_; 
v___x_4032_ = lean_apply_2(v_toPure_4024_, lean_box(0), v___x_4031_);
return v___x_4032_;
}
}
}
else
{
lean_object* v_a_4035_; lean_object* v___x_4037_; uint8_t v_isShared_4038_; uint8_t v_isSharedCheck_4045_; 
v_a_4035_ = lean_ctor_get(v_____do__lift_4025_, 0);
v_isSharedCheck_4045_ = !lean_is_exclusive(v_____do__lift_4025_);
if (v_isSharedCheck_4045_ == 0)
{
v___x_4037_ = v_____do__lift_4025_;
v_isShared_4038_ = v_isSharedCheck_4045_;
goto v_resetjp_4036_;
}
else
{
lean_inc(v_a_4035_);
lean_dec(v_____do__lift_4025_);
v___x_4037_ = lean_box(0);
v_isShared_4038_ = v_isSharedCheck_4045_;
goto v_resetjp_4036_;
}
v_resetjp_4036_:
{
lean_object* v___x_4039_; lean_object* v___x_4040_; lean_object* v___x_4042_; 
v___x_4039_ = lean_box(0);
v___x_4040_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4040_, 0, v___x_4039_);
lean_ctor_set(v___x_4040_, 1, v_a_4035_);
if (v_isShared_4038_ == 0)
{
lean_ctor_set(v___x_4037_, 0, v___x_4040_);
v___x_4042_ = v___x_4037_;
goto v_reusejp_4041_;
}
else
{
lean_object* v_reuseFailAlloc_4044_; 
v_reuseFailAlloc_4044_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4044_, 0, v___x_4040_);
v___x_4042_ = v_reuseFailAlloc_4044_;
goto v_reusejp_4041_;
}
v_reusejp_4041_:
{
lean_object* v___x_4043_; 
v___x_4043_ = lean_apply_2(v_toPure_4024_, lean_box(0), v___x_4042_);
return v___x_4043_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__2(lean_object* v___y_4046_, lean_object* v_toBind_4047_, lean_object* v___f_4048_, lean_object* v_n_4049_, lean_object* v_v_4050_, lean_object* v___y_4051_){
_start:
{
lean_object* v___x_4052_; lean_object* v___x_4053_; lean_object* v___x_4054_; 
v___x_4052_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4052_, 0, v_n_4049_);
lean_ctor_set(v___x_4052_, 1, v_v_4050_);
v___x_4053_ = lean_apply_2(v___y_4046_, v___x_4052_, v___y_4051_);
v___x_4054_ = lean_apply_4(v_toBind_4047_, lean_box(0), lean_box(0), v___x_4053_, v___f_4048_);
return v___x_4054_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__3(lean_object* v_inst_4055_, lean_object* v_00_u03b2_4056_, lean_object* v___y_4057_, lean_object* v___y_4058_, lean_object* v___y_4059_){
_start:
{
lean_object* v___f_4060_; lean_object* v___f_4061_; lean_object* v___f_4062_; lean_object* v___f_4063_; lean_object* v___x_4064_; lean_object* v___x_4065_; lean_object* v___x_4066_; lean_object* v___x_4067_; lean_object* v___x_4068_; lean_object* v___x_4069_; lean_object* v___f_4070_; lean_object* v___f_4071_; lean_object* v___f_4072_; lean_object* v___f_4073_; lean_object* v___x_4074_; lean_object* v___x_4075_; lean_object* v___x_4076_; lean_object* v___x_4077_; lean_object* v___x_4078_; lean_object* v___x_4079_; lean_object* v_toApplicative_4080_; lean_object* v_toBind_4081_; lean_object* v_toPure_4082_; lean_object* v___f_4083_; lean_object* v___f_4084_; lean_object* v___f_4085_; lean_object* v___x_138__overap_4086_; lean_object* v___x_4087_; lean_object* v___x_4088_; 
lean_inc_ref_n(v_inst_4055_, 7);
v___f_4060_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__1), 5, 1);
lean_closure_set(v___f_4060_, 0, v_inst_4055_);
v___f_4061_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__4), 5, 1);
lean_closure_set(v___f_4061_, 0, v_inst_4055_);
v___f_4062_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__7), 5, 1);
lean_closure_set(v___f_4062_, 0, v_inst_4055_);
v___f_4063_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__9), 5, 1);
lean_closure_set(v___f_4063_, 0, v_inst_4055_);
v___x_4064_ = lean_alloc_closure((void*)(l_ExceptT_map), 7, 3);
lean_closure_set(v___x_4064_, 0, lean_box(0));
lean_closure_set(v___x_4064_, 1, lean_box(0));
lean_closure_set(v___x_4064_, 2, v_inst_4055_);
v___x_4065_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4065_, 0, v___x_4064_);
lean_ctor_set(v___x_4065_, 1, v___f_4060_);
v___x_4066_ = lean_alloc_closure((void*)(l_ExceptT_pure), 5, 3);
lean_closure_set(v___x_4066_, 0, lean_box(0));
lean_closure_set(v___x_4066_, 1, lean_box(0));
lean_closure_set(v___x_4066_, 2, v_inst_4055_);
v___x_4067_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4067_, 0, v___x_4065_);
lean_ctor_set(v___x_4067_, 1, v___x_4066_);
lean_ctor_set(v___x_4067_, 2, v___f_4061_);
lean_ctor_set(v___x_4067_, 3, v___f_4062_);
lean_ctor_set(v___x_4067_, 4, v___f_4063_);
v___x_4068_ = lean_alloc_closure((void*)(l_ExceptT_bind), 7, 3);
lean_closure_set(v___x_4068_, 0, lean_box(0));
lean_closure_set(v___x_4068_, 1, lean_box(0));
lean_closure_set(v___x_4068_, 2, v_inst_4055_);
v___x_4069_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4069_, 0, v___x_4067_);
lean_ctor_set(v___x_4069_, 1, v___x_4068_);
lean_inc_ref_n(v___x_4069_, 6);
v___f_4070_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_4070_, 0, v___x_4069_);
v___f_4071_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_4071_, 0, v___x_4069_);
v___f_4072_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_4072_, 0, v___x_4069_);
v___f_4073_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_4073_, 0, v___x_4069_);
v___x_4074_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_4074_, 0, lean_box(0));
lean_closure_set(v___x_4074_, 1, lean_box(0));
lean_closure_set(v___x_4074_, 2, v___x_4069_);
v___x_4075_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4075_, 0, v___x_4074_);
lean_ctor_set(v___x_4075_, 1, v___f_4070_);
v___x_4076_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_4076_, 0, lean_box(0));
lean_closure_set(v___x_4076_, 1, lean_box(0));
lean_closure_set(v___x_4076_, 2, v___x_4069_);
v___x_4077_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4077_, 0, v___x_4075_);
lean_ctor_set(v___x_4077_, 1, v___x_4076_);
lean_ctor_set(v___x_4077_, 2, v___f_4071_);
lean_ctor_set(v___x_4077_, 3, v___f_4072_);
lean_ctor_set(v___x_4077_, 4, v___f_4073_);
v___x_4078_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_4078_, 0, lean_box(0));
lean_closure_set(v___x_4078_, 1, lean_box(0));
lean_closure_set(v___x_4078_, 2, v___x_4069_);
v___x_4079_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4079_, 0, v___x_4077_);
lean_ctor_set(v___x_4079_, 1, v___x_4078_);
v_toApplicative_4080_ = lean_ctor_get(v_inst_4055_, 0);
lean_inc_ref(v_toApplicative_4080_);
v_toBind_4081_ = lean_ctor_get(v_inst_4055_, 1);
lean_inc_n(v_toBind_4081_, 2);
lean_dec_ref(v_inst_4055_);
v_toPure_4082_ = lean_ctor_get(v_toApplicative_4080_, 1);
lean_inc_n(v_toPure_4082_, 2);
lean_dec_ref(v_toApplicative_4080_);
v___f_4083_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__0), 2, 1);
lean_closure_set(v___f_4083_, 0, v_toPure_4082_);
v___f_4084_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__1), 2, 1);
lean_closure_set(v___f_4084_, 0, v_toPure_4082_);
v___f_4085_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__2), 6, 3);
lean_closure_set(v___f_4085_, 0, v___y_4059_);
lean_closure_set(v___f_4085_, 1, v_toBind_4081_);
lean_closure_set(v___f_4085_, 2, v___f_4084_);
v___x_138__overap_4086_ = l_Lean_ImportedConsts_forM___redArg(v___x_4079_, v___y_4057_, v___f_4085_);
v___x_4087_ = lean_apply_1(v___x_138__overap_4086_, v___y_4058_);
v___x_4088_ = lean_apply_4(v_toBind_4081_, lean_box(0), lean_box(0), v___x_4087_, v___f_4083_);
return v___x_4088_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg(lean_object* v_inst_4089_){
_start:
{
lean_object* v___f_4090_; 
v___f_4090_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__3), 5, 1);
lean_closure_set(v___f_4090_, 0, v_inst_4089_);
return v___f_4090_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad(lean_object* v_m_4091_, lean_object* v_00_u03b1_4092_, lean_object* v_inst_4093_){
_start:
{
lean_object* v___f_4094_; 
v___f_4094_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__3), 5, 1);
lean_closure_set(v___f_4094_, 0, v_inst_4093_);
return v___f_4094_;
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
