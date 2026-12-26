// Lean compiler output
// Module: Lean.ConstTrie
// Imports: public import Init.System.IO public import Init.Data.Option.BasicAux import Lean.Data.Name import Std.Data.HashMap.Basic import Std.Data.HashSet.Basic import Init.Data.Array.QSort import Init.Data.ByteArray.Extra import Init.Data.Nat.Log2 import Init.While import Init.Omega import Init.Data.Array.Lemmas import Init.Data.Array.Monadic import Init.Data.Array.Mem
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
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t l_ByteArray_isEmpty(lean_object*);
lean_object* lean_byte_array_size(lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
uint64_t lean_uint64_sub(uint64_t, uint64_t);
uint64_t lean_uint64_land(uint64_t, uint64_t);
lean_object* lean_uint64_to_nat(uint64_t);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_byte_array_fget(lean_object*, lean_object*);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
lean_object* lean_array_get_size(lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* lean_thunk_get_own(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_uint8_land(uint8_t, uint8_t);
lean_object* lean_byte_array_fset(lean_object*, lean_object*, uint8_t);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_nat_log2(lean_object*);
lean_object* lean_nat_shiftl(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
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
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_byte_array_replicate(lean_object*, uint8_t);
uint8_t lean_uint64_to_uint8(uint64_t);
extern lean_object* l_ByteArray_empty;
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
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_outOfBounds___redArg(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_bucketCount(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_bucketCount___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_bucketIdx(uint64_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_bucketIdx___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_ConstTrie_0__Lean_ImportedConsts_updateMask(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_updateMask___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_addMask___redArg(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_addMask___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_addMask(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_addMask___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__0___redArg(uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__1___redArg___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
LEAN_EXPORT const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__1___redArg___boxed__const__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__1___redArg___boxed__const__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__1___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__0(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__1(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_ConstTrie_0__Lean_ImportedConsts_needsCheck(lean_object*, uint64_t);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_needsCheck___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_masksFor___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_masksFor___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_masksFor(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_masksFor___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT uint8_t l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3(lean_object*, lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__0 = (const lean_object*)&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__0_value;
static const lean_closure_object l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__1 = (const lean_object*)&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__1_value;
static const lean_closure_object l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__2 = (const lean_object*)&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__2_value;
static const lean_closure_object l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__3 = (const lean_object*)&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__3_value;
static const lean_closure_object l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__4 = (const lean_object*)&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__4_value;
static const lean_closure_object l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__5 = (const lean_object*)&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__5_value;
static const lean_closure_object l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__6 = (const lean_object*)&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__6_value;
static const lean_closure_object l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__7 = (const lean_object*)&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__7_value;
static const lean_closure_object l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__8 = (const lean_object*)&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__8_value;
static const lean_ctor_object l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__2_value),((lean_object*)&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__3_value)}};
static const lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__9 = (const lean_object*)&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__9_value;
static const lean_ctor_object l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__9_value),((lean_object*)&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__4_value),((lean_object*)&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__5_value),((lean_object*)&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__6_value),((lean_object*)&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__7_value)}};
static const lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__10 = (const lean_object*)&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__10_value;
static const lean_ctor_object l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__10_value),((lean_object*)&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__8_value)}};
static const lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__11 = (const lean_object*)&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__11_value;
static const lean_ctor_object l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + sizeof(size_t)*1, .m_other = 0, .m_tag = 0}, .m_objs = {(lean_object*)(size_t)(0ULL)}};
LEAN_EXPORT const lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___boxed__const__1 = (const lean_object*)&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___boxed__const__1_value;
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint64_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg(lean_object*, lean_object*, size_t, size_t, uint64_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg___closed__0 = (const lean_object*)&l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
static lean_once_cell_t l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg___closed__0;
static lean_once_cell_t l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg___boxed(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_bucketCount(lean_object* v_total_1826_){
_start:
{
lean_object* v___x_1827_; lean_object* v___x_1828_; lean_object* v___x_1829_; lean_object* v___x_1830_; lean_object* v___x_1831_; 
v___x_1827_ = lean_unsigned_to_nat(1u);
v___x_1828_ = lean_nat_log2(v_total_1826_);
v___x_1829_ = lean_unsigned_to_nat(3u);
v___x_1830_ = lean_nat_add(v___x_1828_, v___x_1829_);
lean_dec(v___x_1828_);
v___x_1831_ = lean_nat_shiftl(v___x_1827_, v___x_1830_);
lean_dec(v___x_1830_);
return v___x_1831_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_bucketCount___boxed(lean_object* v_total_1832_){
_start:
{
lean_object* v_res_1833_; 
v_res_1833_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_bucketCount(v_total_1832_);
lean_dec(v_total_1832_);
return v_res_1833_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_bucketIdx(uint64_t v_hash_1834_, lean_object* v_n_1835_){
_start:
{
uint64_t v___x_1836_; uint64_t v___x_1837_; uint64_t v___x_1838_; uint64_t v___x_1839_; lean_object* v___x_1840_; 
v___x_1836_ = lean_uint64_of_nat(v_n_1835_);
v___x_1837_ = 1ULL;
v___x_1838_ = lean_uint64_sub(v___x_1836_, v___x_1837_);
v___x_1839_ = lean_uint64_land(v_hash_1834_, v___x_1838_);
v___x_1840_ = lean_uint64_to_nat(v___x_1839_);
return v___x_1840_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_bucketIdx___boxed(lean_object* v_hash_1841_, lean_object* v_n_1842_){
_start:
{
uint64_t v_hash_boxed_1843_; lean_object* v_res_1844_; 
v_hash_boxed_1843_ = lean_unbox_uint64(v_hash_1841_);
lean_dec_ref(v_hash_1841_);
v_res_1844_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_bucketIdx(v_hash_boxed_1843_, v_n_1842_);
lean_dec(v_n_1842_);
return v_res_1844_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_ConstTrie_0__Lean_ImportedConsts_updateMask(uint8_t v_old_1845_, uint8_t v_mask_1846_){
_start:
{
uint8_t v___x_1847_; uint8_t v___x_1848_; 
v___x_1847_ = 255;
v___x_1848_ = lean_uint8_dec_eq(v_old_1845_, v___x_1847_);
if (v___x_1848_ == 0)
{
uint8_t v___x_1849_; 
v___x_1849_ = lean_uint8_land(v_old_1845_, v_mask_1846_);
return v___x_1849_;
}
else
{
uint8_t v___x_1850_; uint8_t v___x_1851_; 
v___x_1850_ = 0;
v___x_1851_ = lean_uint8_dec_eq(v_mask_1846_, v___x_1850_);
if (v___x_1851_ == 0)
{
uint8_t v___x_1852_; 
v___x_1852_ = lean_uint8_land(v_old_1845_, v_mask_1846_);
return v___x_1852_;
}
else
{
uint8_t v___x_1853_; 
v___x_1853_ = 128;
return v___x_1853_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_updateMask___boxed(lean_object* v_old_1854_, lean_object* v_mask_1855_){
_start:
{
uint8_t v_old_boxed_1856_; uint8_t v_mask_boxed_1857_; uint8_t v_res_1858_; lean_object* v_r_1859_; 
v_old_boxed_1856_ = lean_unbox(v_old_1854_);
v_mask_boxed_1857_ = lean_unbox(v_mask_1855_);
v_res_1858_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_updateMask(v_old_boxed_1856_, v_mask_boxed_1857_);
v_r_1859_ = lean_box(v_res_1858_);
return v_r_1859_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_addMask___redArg(uint8_t v_mask_1860_, lean_object* v_masks_1861_, lean_object* v_c_1862_){
_start:
{
uint64_t v___y_1864_; lean_object* v___y_1884_; lean_object* v_key_1887_; 
v_key_1887_ = lean_ctor_get(v_c_1862_, 0);
v___y_1884_ = v_key_1887_;
goto v___jp_1883_;
v___jp_1863_:
{
lean_object* v___x_1865_; uint64_t v___x_1866_; uint64_t v___x_1867_; uint64_t v___x_1868_; uint64_t v___x_1869_; lean_object* v_i_1870_; uint8_t v___x_1871_; 
v___x_1865_ = lean_byte_array_size(v_masks_1861_);
v___x_1866_ = lean_uint64_of_nat(v___x_1865_);
v___x_1867_ = 1ULL;
v___x_1868_ = lean_uint64_sub(v___x_1866_, v___x_1867_);
v___x_1869_ = lean_uint64_land(v___y_1864_, v___x_1868_);
v_i_1870_ = lean_uint64_to_nat(v___x_1869_);
v___x_1871_ = lean_nat_dec_lt(v_i_1870_, v___x_1865_);
if (v___x_1871_ == 0)
{
lean_dec(v_i_1870_);
return v_masks_1861_;
}
else
{
uint8_t v___x_1872_; uint8_t v___x_1873_; uint8_t v___x_1874_; 
v___x_1872_ = lean_byte_array_fget(v_masks_1861_, v_i_1870_);
v___x_1873_ = 255;
v___x_1874_ = lean_uint8_dec_eq(v___x_1872_, v___x_1873_);
if (v___x_1874_ == 0)
{
uint8_t v___x_1875_; lean_object* v___x_1876_; 
v___x_1875_ = lean_uint8_land(v___x_1872_, v_mask_1860_);
v___x_1876_ = lean_byte_array_fset(v_masks_1861_, v_i_1870_, v___x_1875_);
lean_dec(v_i_1870_);
return v___x_1876_;
}
else
{
uint8_t v___x_1877_; uint8_t v___x_1878_; 
v___x_1877_ = 0;
v___x_1878_ = lean_uint8_dec_eq(v_mask_1860_, v___x_1877_);
if (v___x_1878_ == 0)
{
uint8_t v___x_1879_; lean_object* v___x_1880_; 
v___x_1879_ = lean_uint8_land(v___x_1872_, v_mask_1860_);
v___x_1880_ = lean_byte_array_fset(v_masks_1861_, v_i_1870_, v___x_1879_);
lean_dec(v_i_1870_);
return v___x_1880_;
}
else
{
uint8_t v___x_1881_; lean_object* v___x_1882_; 
v___x_1881_ = 128;
v___x_1882_ = lean_byte_array_fset(v_masks_1861_, v_i_1870_, v___x_1881_);
lean_dec(v_i_1870_);
return v___x_1882_;
}
}
}
}
v___jp_1883_:
{
if (lean_obj_tag(v___y_1884_) == 0)
{
uint64_t v___x_1885_; 
v___x_1885_ = 1723ULL;
v___y_1864_ = v___x_1885_;
goto v___jp_1863_;
}
else
{
uint64_t v_hash_1886_; 
v_hash_1886_ = lean_ctor_get_uint64(v___y_1884_, sizeof(void*)*2);
v___y_1864_ = v_hash_1886_;
goto v___jp_1863_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_addMask___redArg___boxed(lean_object* v_mask_1888_, lean_object* v_masks_1889_, lean_object* v_c_1890_){
_start:
{
uint8_t v_mask_boxed_1891_; lean_object* v_res_1892_; 
v_mask_boxed_1891_ = lean_unbox(v_mask_1888_);
v_res_1892_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_addMask___redArg(v_mask_boxed_1891_, v_masks_1889_, v_c_1890_);
lean_dec_ref(v_c_1890_);
return v_res_1892_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_addMask(lean_object* v_00_u03b1_1893_, uint8_t v_mask_1894_, lean_object* v_masks_1895_, lean_object* v_c_1896_){
_start:
{
uint64_t v___y_1898_; lean_object* v___y_1918_; lean_object* v_key_1921_; 
v_key_1921_ = lean_ctor_get(v_c_1896_, 0);
v___y_1918_ = v_key_1921_;
goto v___jp_1917_;
v___jp_1897_:
{
lean_object* v___x_1899_; uint64_t v___x_1900_; uint64_t v___x_1901_; uint64_t v___x_1902_; uint64_t v___x_1903_; lean_object* v_i_1904_; uint8_t v___x_1905_; 
v___x_1899_ = lean_byte_array_size(v_masks_1895_);
v___x_1900_ = lean_uint64_of_nat(v___x_1899_);
v___x_1901_ = 1ULL;
v___x_1902_ = lean_uint64_sub(v___x_1900_, v___x_1901_);
v___x_1903_ = lean_uint64_land(v___y_1898_, v___x_1902_);
v_i_1904_ = lean_uint64_to_nat(v___x_1903_);
v___x_1905_ = lean_nat_dec_lt(v_i_1904_, v___x_1899_);
if (v___x_1905_ == 0)
{
lean_dec(v_i_1904_);
return v_masks_1895_;
}
else
{
uint8_t v___x_1906_; uint8_t v___x_1907_; uint8_t v___x_1908_; 
v___x_1906_ = lean_byte_array_fget(v_masks_1895_, v_i_1904_);
v___x_1907_ = 255;
v___x_1908_ = lean_uint8_dec_eq(v___x_1906_, v___x_1907_);
if (v___x_1908_ == 0)
{
uint8_t v___x_1909_; lean_object* v___x_1910_; 
v___x_1909_ = lean_uint8_land(v___x_1906_, v_mask_1894_);
v___x_1910_ = lean_byte_array_fset(v_masks_1895_, v_i_1904_, v___x_1909_);
lean_dec(v_i_1904_);
return v___x_1910_;
}
else
{
uint8_t v___x_1911_; uint8_t v___x_1912_; 
v___x_1911_ = 0;
v___x_1912_ = lean_uint8_dec_eq(v_mask_1894_, v___x_1911_);
if (v___x_1912_ == 0)
{
uint8_t v___x_1913_; lean_object* v___x_1914_; 
v___x_1913_ = lean_uint8_land(v___x_1906_, v_mask_1894_);
v___x_1914_ = lean_byte_array_fset(v_masks_1895_, v_i_1904_, v___x_1913_);
lean_dec(v_i_1904_);
return v___x_1914_;
}
else
{
uint8_t v___x_1915_; lean_object* v___x_1916_; 
v___x_1915_ = 128;
v___x_1916_ = lean_byte_array_fset(v_masks_1895_, v_i_1904_, v___x_1915_);
lean_dec(v_i_1904_);
return v___x_1916_;
}
}
}
}
v___jp_1917_:
{
if (lean_obj_tag(v___y_1918_) == 0)
{
uint64_t v___x_1919_; 
v___x_1919_ = 1723ULL;
v___y_1898_ = v___x_1919_;
goto v___jp_1897_;
}
else
{
uint64_t v_hash_1920_; 
v_hash_1920_ = lean_ctor_get_uint64(v___y_1918_, sizeof(void*)*2);
v___y_1898_ = v_hash_1920_;
goto v___jp_1897_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_addMask___boxed(lean_object* v_00_u03b1_1922_, lean_object* v_mask_1923_, lean_object* v_masks_1924_, lean_object* v_c_1925_){
_start:
{
uint8_t v_mask_boxed_1926_; lean_object* v_res_1927_; 
v_mask_boxed_1926_ = lean_unbox(v_mask_1923_);
v_res_1927_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_addMask(v_00_u03b1_1922_, v_mask_boxed_1926_, v_masks_1924_, v_c_1925_);
lean_dec_ref(v_c_1925_);
return v_res_1927_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__0___redArg(uint8_t v___x_1928_, lean_object* v_as_1929_, size_t v_i_1930_, size_t v_stop_1931_, lean_object* v_b_1932_){
_start:
{
lean_object* v___y_1934_; uint64_t v___y_1939_; lean_object* v___y_1959_; uint8_t v___x_1962_; 
v___x_1962_ = lean_usize_dec_eq(v_i_1930_, v_stop_1931_);
if (v___x_1962_ == 0)
{
lean_object* v___x_1963_; lean_object* v_key_1964_; 
v___x_1963_ = lean_array_uget_borrowed(v_as_1929_, v_i_1930_);
v_key_1964_ = lean_ctor_get(v___x_1963_, 0);
v___y_1959_ = v_key_1964_;
goto v___jp_1958_;
}
else
{
return v_b_1932_;
}
v___jp_1933_:
{
size_t v___x_1935_; size_t v___x_1936_; 
v___x_1935_ = ((size_t)1ULL);
v___x_1936_ = lean_usize_add(v_i_1930_, v___x_1935_);
v_i_1930_ = v___x_1936_;
v_b_1932_ = v___y_1934_;
goto _start;
}
v___jp_1938_:
{
lean_object* v___x_1940_; uint64_t v___x_1941_; uint64_t v___x_1942_; uint64_t v___x_1943_; uint64_t v___x_1944_; lean_object* v_i_1945_; uint8_t v___x_1946_; 
v___x_1940_ = lean_byte_array_size(v_b_1932_);
v___x_1941_ = lean_uint64_of_nat(v___x_1940_);
v___x_1942_ = 1ULL;
v___x_1943_ = lean_uint64_sub(v___x_1941_, v___x_1942_);
v___x_1944_ = lean_uint64_land(v___y_1939_, v___x_1943_);
v_i_1945_ = lean_uint64_to_nat(v___x_1944_);
v___x_1946_ = lean_nat_dec_lt(v_i_1945_, v___x_1940_);
if (v___x_1946_ == 0)
{
lean_dec(v_i_1945_);
v___y_1934_ = v_b_1932_;
goto v___jp_1933_;
}
else
{
uint8_t v___x_1947_; uint8_t v___x_1948_; uint8_t v___x_1949_; 
v___x_1947_ = lean_byte_array_fget(v_b_1932_, v_i_1945_);
v___x_1948_ = 255;
v___x_1949_ = lean_uint8_dec_eq(v___x_1947_, v___x_1948_);
if (v___x_1949_ == 0)
{
uint8_t v___x_1950_; lean_object* v___x_1951_; 
v___x_1950_ = lean_uint8_land(v___x_1947_, v___x_1928_);
v___x_1951_ = lean_byte_array_fset(v_b_1932_, v_i_1945_, v___x_1950_);
lean_dec(v_i_1945_);
v___y_1934_ = v___x_1951_;
goto v___jp_1933_;
}
else
{
uint8_t v___x_1952_; uint8_t v___x_1953_; 
v___x_1952_ = 0;
v___x_1953_ = lean_uint8_dec_eq(v___x_1928_, v___x_1952_);
if (v___x_1953_ == 0)
{
uint8_t v___x_1954_; lean_object* v___x_1955_; 
v___x_1954_ = lean_uint8_land(v___x_1947_, v___x_1928_);
v___x_1955_ = lean_byte_array_fset(v_b_1932_, v_i_1945_, v___x_1954_);
lean_dec(v_i_1945_);
v___y_1934_ = v___x_1955_;
goto v___jp_1933_;
}
else
{
uint8_t v___x_1956_; lean_object* v___x_1957_; 
v___x_1956_ = 128;
v___x_1957_ = lean_byte_array_fset(v_b_1932_, v_i_1945_, v___x_1956_);
lean_dec(v_i_1945_);
v___y_1934_ = v___x_1957_;
goto v___jp_1933_;
}
}
}
}
v___jp_1958_:
{
if (lean_obj_tag(v___y_1959_) == 0)
{
uint64_t v___x_1960_; 
v___x_1960_ = 1723ULL;
v___y_1939_ = v___x_1960_;
goto v___jp_1938_;
}
else
{
uint64_t v_hash_1961_; 
v_hash_1961_ = lean_ctor_get_uint64(v___y_1959_, sizeof(void*)*2);
v___y_1939_ = v_hash_1961_;
goto v___jp_1938_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__0___redArg___boxed(lean_object* v___x_1965_, lean_object* v_as_1966_, lean_object* v_i_1967_, lean_object* v_stop_1968_, lean_object* v_b_1969_){
_start:
{
uint8_t v___x_648__boxed_1970_; size_t v_i_boxed_1971_; size_t v_stop_boxed_1972_; lean_object* v_res_1973_; 
v___x_648__boxed_1970_ = lean_unbox(v___x_1965_);
v_i_boxed_1971_ = lean_unbox_usize(v_i_1967_);
lean_dec(v_i_1967_);
v_stop_boxed_1972_ = lean_unbox_usize(v_stop_1968_);
lean_dec(v_stop_1968_);
v_res_1973_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__0___redArg(v___x_648__boxed_1970_, v_as_1966_, v_i_boxed_1971_, v_stop_boxed_1972_, v_b_1969_);
lean_dec_ref(v_as_1966_);
return v_res_1973_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__1___redArg(lean_object* v_covered_1976_, lean_object* v_as_1977_, size_t v_i_1978_, size_t v_stop_1979_, lean_object* v_b_1980_){
_start:
{
lean_object* v___y_1982_; uint8_t v___x_1986_; 
v___x_1986_ = lean_usize_dec_eq(v_i_1978_, v_stop_1979_);
if (v___x_1986_ == 0)
{
lean_object* v___x_1987_; lean_object* v_fst_1988_; lean_object* v_snd_1989_; lean_object* v___x_1990_; lean_object* v___x_1991_; uint64_t v___x_1992_; uint8_t v___x_1993_; uint8_t v___x_1994_; uint8_t v___x_1995_; lean_object* v___y_1997_; 
v___x_1987_ = lean_array_uget_borrowed(v_as_1977_, v_i_1978_);
v_fst_1988_ = lean_ctor_get(v___x_1987_, 0);
v_snd_1989_ = lean_ctor_get(v___x_1987_, 1);
v___x_1990_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__1___redArg___boxed__const__1));
v___x_1991_ = lean_array_get_borrowed(v___x_1990_, v_covered_1976_, v_fst_1988_);
v___x_1992_ = lean_unbox_uint64(v___x_1991_);
v___x_1993_ = lean_uint64_to_uint8(v___x_1992_);
v___x_1994_ = 127;
v___x_1995_ = lean_uint8_land(v___x_1993_, v___x_1994_);
switch(lean_obj_tag(v_snd_1989_))
{
case 0:
{
lean_object* v___x_2004_; 
v___x_2004_ = ((lean_object*)(l_Lean_instInhabitedConstTrie___redArg___closed__0));
v___y_1997_ = v___x_2004_;
goto v___jp_1996_;
}
case 1:
{
lean_object* v_children_2005_; 
v_children_2005_ = lean_ctor_get(v_snd_1989_, 1);
v___y_1997_ = v_children_2005_;
goto v___jp_1996_;
}
default: 
{
lean_object* v_children_2006_; 
v_children_2006_ = lean_ctor_get(v_snd_1989_, 2);
v___y_1997_ = v_children_2006_;
goto v___jp_1996_;
}
}
v___jp_1996_:
{
lean_object* v___x_1998_; lean_object* v___x_1999_; uint8_t v___x_2000_; 
v___x_1998_ = lean_unsigned_to_nat(0u);
v___x_1999_ = lean_array_get_size(v___y_1997_);
v___x_2000_ = lean_nat_dec_lt(v___x_1998_, v___x_1999_);
if (v___x_2000_ == 0)
{
v___y_1982_ = v_b_1980_;
goto v___jp_1981_;
}
else
{
size_t v___x_2001_; size_t v___x_2002_; lean_object* v___x_2003_; 
v___x_2001_ = ((size_t)0ULL);
v___x_2002_ = lean_usize_of_nat(v___x_1999_);
v___x_2003_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__0___redArg(v___x_1995_, v___y_1997_, v___x_2001_, v___x_2002_, v_b_1980_);
v___y_1982_ = v___x_2003_;
goto v___jp_1981_;
}
}
}
else
{
return v_b_1980_;
}
v___jp_1981_:
{
size_t v___x_1983_; size_t v___x_1984_; 
v___x_1983_ = ((size_t)1ULL);
v___x_1984_ = lean_usize_add(v_i_1978_, v___x_1983_);
v_i_1978_ = v___x_1984_;
v_b_1980_ = v___y_1982_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__1___redArg___boxed(lean_object* v_covered_2007_, lean_object* v_as_2008_, lean_object* v_i_2009_, lean_object* v_stop_2010_, lean_object* v_b_2011_){
_start:
{
size_t v_i_boxed_2012_; size_t v_stop_boxed_2013_; lean_object* v_res_2014_; 
v_i_boxed_2012_ = lean_unbox_usize(v_i_2009_);
lean_dec(v_i_2009_);
v_stop_boxed_2013_ = lean_unbox_usize(v_stop_2010_);
lean_dec(v_stop_2010_);
v_res_2014_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__1___redArg(v_covered_2007_, v_as_2008_, v_i_boxed_2012_, v_stop_boxed_2013_, v_b_2011_);
lean_dec_ref(v_as_2008_);
lean_dec_ref(v_covered_2007_);
return v_res_2014_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks___redArg(lean_object* v_cands_2015_, lean_object* v_covered_2016_, lean_object* v_n_2017_){
_start:
{
uint8_t v___x_2018_; lean_object* v___x_2019_; lean_object* v___x_2020_; lean_object* v___x_2021_; uint8_t v___x_2022_; 
v___x_2018_ = 255;
v___x_2019_ = lean_byte_array_replicate(v_n_2017_, v___x_2018_);
v___x_2020_ = lean_unsigned_to_nat(0u);
v___x_2021_ = lean_array_get_size(v_cands_2015_);
v___x_2022_ = lean_nat_dec_lt(v___x_2020_, v___x_2021_);
if (v___x_2022_ == 0)
{
return v___x_2019_;
}
else
{
size_t v___x_2023_; size_t v___x_2024_; lean_object* v___x_2025_; 
v___x_2023_ = ((size_t)0ULL);
v___x_2024_ = lean_usize_of_nat(v___x_2021_);
v___x_2025_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__1___redArg(v_covered_2016_, v_cands_2015_, v___x_2023_, v___x_2024_, v___x_2019_);
return v___x_2025_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks___redArg___boxed(lean_object* v_cands_2026_, lean_object* v_covered_2027_, lean_object* v_n_2028_){
_start:
{
lean_object* v_res_2029_; 
v_res_2029_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks___redArg(v_cands_2026_, v_covered_2027_, v_n_2028_);
lean_dec(v_n_2028_);
lean_dec_ref(v_covered_2027_);
lean_dec_ref(v_cands_2026_);
return v_res_2029_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks(lean_object* v_00_u03b1_2030_, lean_object* v_cands_2031_, lean_object* v_covered_2032_, lean_object* v_n_2033_){
_start:
{
lean_object* v___x_2034_; 
v___x_2034_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks___redArg(v_cands_2031_, v_covered_2032_, v_n_2033_);
return v___x_2034_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks___boxed(lean_object* v_00_u03b1_2035_, lean_object* v_cands_2036_, lean_object* v_covered_2037_, lean_object* v_n_2038_){
_start:
{
lean_object* v_res_2039_; 
v_res_2039_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks(v_00_u03b1_2035_, v_cands_2036_, v_covered_2037_, v_n_2038_);
lean_dec(v_n_2038_);
lean_dec_ref(v_covered_2037_);
lean_dec_ref(v_cands_2036_);
return v_res_2039_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__0(lean_object* v_00_u03b1_2040_, uint8_t v___x_2041_, lean_object* v_as_2042_, size_t v_i_2043_, size_t v_stop_2044_, lean_object* v_b_2045_){
_start:
{
lean_object* v___x_2046_; 
v___x_2046_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__0___redArg(v___x_2041_, v_as_2042_, v_i_2043_, v_stop_2044_, v_b_2045_);
return v___x_2046_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__0___boxed(lean_object* v_00_u03b1_2047_, lean_object* v___x_2048_, lean_object* v_as_2049_, lean_object* v_i_2050_, lean_object* v_stop_2051_, lean_object* v_b_2052_){
_start:
{
uint8_t v___x_796__boxed_2053_; size_t v_i_boxed_2054_; size_t v_stop_boxed_2055_; lean_object* v_res_2056_; 
v___x_796__boxed_2053_ = lean_unbox(v___x_2048_);
v_i_boxed_2054_ = lean_unbox_usize(v_i_2050_);
lean_dec(v_i_2050_);
v_stop_boxed_2055_ = lean_unbox_usize(v_stop_2051_);
lean_dec(v_stop_2051_);
v_res_2056_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__0(v_00_u03b1_2047_, v___x_796__boxed_2053_, v_as_2049_, v_i_boxed_2054_, v_stop_boxed_2055_, v_b_2052_);
lean_dec_ref(v_as_2049_);
return v_res_2056_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__1(lean_object* v_00_u03b1_2057_, lean_object* v_covered_2058_, lean_object* v_as_2059_, size_t v_i_2060_, size_t v_stop_2061_, lean_object* v_b_2062_){
_start:
{
lean_object* v___x_2063_; 
v___x_2063_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__1___redArg(v_covered_2058_, v_as_2059_, v_i_2060_, v_stop_2061_, v_b_2062_);
return v___x_2063_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__1___boxed(lean_object* v_00_u03b1_2064_, lean_object* v_covered_2065_, lean_object* v_as_2066_, lean_object* v_i_2067_, lean_object* v_stop_2068_, lean_object* v_b_2069_){
_start:
{
size_t v_i_boxed_2070_; size_t v_stop_boxed_2071_; lean_object* v_res_2072_; 
v_i_boxed_2070_ = lean_unbox_usize(v_i_2067_);
lean_dec(v_i_2067_);
v_stop_boxed_2071_ = lean_unbox_usize(v_stop_2068_);
lean_dec(v_stop_2068_);
v_res_2072_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__1(v_00_u03b1_2064_, v_covered_2065_, v_as_2066_, v_i_boxed_2070_, v_stop_boxed_2071_, v_b_2069_);
lean_dec_ref(v_as_2066_);
lean_dec_ref(v_covered_2065_);
return v_res_2072_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_ConstTrie_0__Lean_ImportedConsts_needsCheck(lean_object* v_masks_2073_, uint64_t v_hash_2074_){
_start:
{
uint8_t v___x_2075_; uint8_t v___x_2076_; 
v___x_2075_ = l_ByteArray_isEmpty(v_masks_2073_);
v___x_2076_ = 1;
if (v___x_2075_ == 0)
{
lean_object* v___x_2077_; uint64_t v___x_2078_; uint64_t v___x_2079_; uint64_t v___x_2080_; uint64_t v___x_2081_; lean_object* v_i_2082_; uint8_t v___x_2083_; 
v___x_2077_ = lean_byte_array_size(v_masks_2073_);
v___x_2078_ = lean_uint64_of_nat(v___x_2077_);
v___x_2079_ = 1ULL;
v___x_2080_ = lean_uint64_sub(v___x_2078_, v___x_2079_);
v___x_2081_ = lean_uint64_land(v_hash_2074_, v___x_2080_);
v_i_2082_ = lean_uint64_to_nat(v___x_2081_);
v___x_2083_ = lean_nat_dec_lt(v_i_2082_, v___x_2077_);
if (v___x_2083_ == 0)
{
lean_dec(v_i_2082_);
return v___x_2076_;
}
else
{
uint8_t v___x_2084_; uint8_t v___x_2085_; uint8_t v___x_2086_; 
v___x_2084_ = lean_byte_array_fget(v_masks_2073_, v_i_2082_);
lean_dec(v_i_2082_);
v___x_2085_ = 0;
v___x_2086_ = lean_uint8_dec_eq(v___x_2084_, v___x_2085_);
return v___x_2086_;
}
}
else
{
return v___x_2076_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_needsCheck___boxed(lean_object* v_masks_2087_, lean_object* v_hash_2088_){
_start:
{
uint64_t v_hash_boxed_2089_; uint8_t v_res_2090_; lean_object* v_r_2091_; 
v_hash_boxed_2089_ = lean_unbox_uint64(v_hash_2088_);
lean_dec_ref(v_hash_2088_);
v_res_2090_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_needsCheck(v_masks_2087_, v_hash_boxed_2089_);
lean_dec_ref(v_masks_2087_);
v_r_2091_ = lean_box(v_res_2090_);
return v_r_2091_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_masksFor___redArg(lean_object* v_cands_2092_, lean_object* v_covered_2093_, lean_object* v_total_2094_){
_start:
{
lean_object* v___x_2095_; lean_object* v___x_2096_; uint8_t v___x_2097_; 
v___x_2095_ = lean_array_get_size(v_covered_2093_);
v___x_2096_ = lean_unsigned_to_nat(0u);
v___x_2097_ = lean_nat_dec_eq(v___x_2095_, v___x_2096_);
if (v___x_2097_ == 0)
{
lean_object* v___x_2098_; uint8_t v___x_2099_; 
v___x_2098_ = lean_unsigned_to_nat(64u);
v___x_2099_ = lean_nat_dec_lt(v_total_2094_, v___x_2098_);
if (v___x_2099_ == 0)
{
lean_object* v___x_2100_; lean_object* v___x_2101_; lean_object* v___x_2102_; lean_object* v___x_2103_; lean_object* v___x_2104_; lean_object* v___x_2105_; 
v___x_2100_ = lean_unsigned_to_nat(1u);
v___x_2101_ = lean_nat_log2(v_total_2094_);
v___x_2102_ = lean_unsigned_to_nat(3u);
v___x_2103_ = lean_nat_add(v___x_2101_, v___x_2102_);
lean_dec(v___x_2101_);
v___x_2104_ = lean_nat_shiftl(v___x_2100_, v___x_2103_);
lean_dec(v___x_2103_);
v___x_2105_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks___redArg(v_cands_2092_, v_covered_2093_, v___x_2104_);
lean_dec(v___x_2104_);
return v___x_2105_;
}
else
{
lean_object* v___x_2106_; 
v___x_2106_ = l_ByteArray_empty;
return v___x_2106_;
}
}
else
{
lean_object* v___x_2107_; 
v___x_2107_ = l_ByteArray_empty;
return v___x_2107_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_masksFor___redArg___boxed(lean_object* v_cands_2108_, lean_object* v_covered_2109_, lean_object* v_total_2110_){
_start:
{
lean_object* v_res_2111_; 
v_res_2111_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_masksFor___redArg(v_cands_2108_, v_covered_2109_, v_total_2110_);
lean_dec(v_total_2110_);
lean_dec_ref(v_covered_2109_);
lean_dec_ref(v_cands_2108_);
return v_res_2111_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_masksFor(lean_object* v_00_u03b1_2112_, lean_object* v_cands_2113_, lean_object* v_covered_2114_, lean_object* v_total_2115_){
_start:
{
lean_object* v___x_2116_; lean_object* v___x_2117_; uint8_t v___x_2118_; 
v___x_2116_ = lean_array_get_size(v_covered_2114_);
v___x_2117_ = lean_unsigned_to_nat(0u);
v___x_2118_ = lean_nat_dec_eq(v___x_2116_, v___x_2117_);
if (v___x_2118_ == 0)
{
lean_object* v___x_2119_; uint8_t v___x_2120_; 
v___x_2119_ = lean_unsigned_to_nat(64u);
v___x_2120_ = lean_nat_dec_lt(v_total_2115_, v___x_2119_);
if (v___x_2120_ == 0)
{
lean_object* v___x_2121_; lean_object* v___x_2122_; lean_object* v___x_2123_; lean_object* v___x_2124_; lean_object* v___x_2125_; lean_object* v___x_2126_; 
v___x_2121_ = lean_unsigned_to_nat(1u);
v___x_2122_ = lean_nat_log2(v_total_2115_);
v___x_2123_ = lean_unsigned_to_nat(3u);
v___x_2124_ = lean_nat_add(v___x_2122_, v___x_2123_);
lean_dec(v___x_2122_);
v___x_2125_ = lean_nat_shiftl(v___x_2121_, v___x_2124_);
lean_dec(v___x_2124_);
v___x_2126_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks___redArg(v_cands_2113_, v_covered_2114_, v___x_2125_);
lean_dec(v___x_2125_);
return v___x_2126_;
}
else
{
lean_object* v___x_2127_; 
v___x_2127_ = l_ByteArray_empty;
return v___x_2127_;
}
}
else
{
lean_object* v___x_2128_; 
v___x_2128_ = l_ByteArray_empty;
return v___x_2128_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_masksFor___boxed(lean_object* v_00_u03b1_2129_, lean_object* v_cands_2130_, lean_object* v_covered_2131_, lean_object* v_total_2132_){
_start:
{
lean_object* v_res_2133_; 
v_res_2133_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_masksFor(v_00_u03b1_2129_, v_cands_2130_, v_covered_2131_, v_total_2132_);
lean_dec(v_total_2132_);
lean_dec_ref(v_covered_2131_);
lean_dec_ref(v_cands_2130_);
return v_res_2133_;
}
}
static lean_object* _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0(void){
_start:
{
lean_object* v___x_2134_; lean_object* v___x_2135_; lean_object* v___x_2136_; 
v___x_2134_ = lean_obj_once(&l_Lean_instInhabitedConstTrie___closed__0, &l_Lean_instInhabitedConstTrie___closed__0_once, _init_l_Lean_instInhabitedConstTrie___closed__0);
v___x_2135_ = lean_unsigned_to_nat(0u);
v___x_2136_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2136_, 0, v___x_2135_);
lean_ctor_set(v___x_2136_, 1, v___x_2134_);
return v___x_2136_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg(lean_object* v_single_2137_, lean_object* v_multi_2138_, lean_object* v_groups_2139_, lean_object* v_k_2140_, lean_object* v_s_2141_){
_start:
{
lean_object* v___x_2142_; uint8_t v___x_2143_; 
v___x_2142_ = lean_array_get_size(v_groups_2139_);
v___x_2143_ = lean_nat_dec_lt(v_k_2140_, v___x_2142_);
if (v___x_2143_ == 0)
{
lean_dec(v_k_2140_);
lean_dec(v_multi_2138_);
lean_dec(v_single_2137_);
return v_s_2141_;
}
else
{
lean_object* v_g_2144_; lean_object* v___x_2145_; lean_object* v___x_2146_; lean_object* v___x_2147_; uint8_t v___x_2148_; 
v_g_2144_ = lean_array_fget_borrowed(v_groups_2139_, v_k_2140_);
v___x_2145_ = lean_unsigned_to_nat(1u);
v___x_2146_ = lean_nat_add(v_k_2140_, v___x_2145_);
lean_dec(v_k_2140_);
v___x_2147_ = lean_array_get_size(v_g_2144_);
v___x_2148_ = lean_nat_dec_eq(v___x_2147_, v___x_2145_);
if (v___x_2148_ == 0)
{
lean_object* v___x_2149_; 
lean_inc(v_multi_2138_);
lean_inc(v_g_2144_);
v___x_2149_ = lean_apply_4(v_multi_2138_, v_s_2141_, v_g_2144_, lean_box(0), lean_box(0));
v_k_2140_ = v___x_2146_;
v_s_2141_ = v___x_2149_;
goto _start;
}
else
{
lean_object* v___x_2151_; lean_object* v___x_2152_; lean_object* v___x_2153_; lean_object* v_fst_2154_; lean_object* v_snd_2155_; lean_object* v___x_2156_; 
v___x_2151_ = lean_unsigned_to_nat(0u);
v___x_2152_ = lean_obj_once(&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0, &l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0_once, _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0);
v___x_2153_ = lean_array_get_borrowed(v___x_2152_, v_g_2144_, v___x_2151_);
v_fst_2154_ = lean_ctor_get(v___x_2153_, 0);
v_snd_2155_ = lean_ctor_get(v___x_2153_, 1);
lean_inc(v_single_2137_);
lean_inc(v_snd_2155_);
lean_inc(v_fst_2154_);
v___x_2156_ = lean_apply_3(v_single_2137_, v_s_2141_, v_fst_2154_, v_snd_2155_);
v_k_2140_ = v___x_2146_;
v_s_2141_ = v___x_2156_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___boxed(lean_object* v_single_2158_, lean_object* v_multi_2159_, lean_object* v_groups_2160_, lean_object* v_k_2161_, lean_object* v_s_2162_){
_start:
{
lean_object* v_res_2163_; 
v_res_2163_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg(v_single_2158_, v_multi_2159_, v_groups_2160_, v_k_2161_, v_s_2162_);
lean_dec_ref(v_groups_2160_);
return v_res_2163_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush(lean_object* v_00_u03b1_2164_, lean_object* v_00_u03c3_2165_, lean_object* v_cands_2166_, lean_object* v_single_2167_, lean_object* v_multi_2168_, lean_object* v_groups_2169_, lean_object* v_hgroups_2170_, lean_object* v_k_2171_, lean_object* v_s_2172_){
_start:
{
lean_object* v___x_2173_; 
v___x_2173_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg(v_single_2167_, v_multi_2168_, v_groups_2169_, v_k_2171_, v_s_2172_);
return v___x_2173_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___boxed(lean_object* v_00_u03b1_2174_, lean_object* v_00_u03c3_2175_, lean_object* v_cands_2176_, lean_object* v_single_2177_, lean_object* v_multi_2178_, lean_object* v_groups_2179_, lean_object* v_hgroups_2180_, lean_object* v_k_2181_, lean_object* v_s_2182_){
_start:
{
lean_object* v_res_2183_; 
v_res_2183_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush(v_00_u03b1_2174_, v_00_u03c3_2175_, v_cands_2176_, v_single_2177_, v_multi_2178_, v_groups_2179_, v_hgroups_2180_, v_k_2181_, v_s_2182_);
lean_dec_ref(v_groups_2179_);
lean_dec_ref(v_cands_2176_);
return v_res_2183_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___redArg(uint64_t v___x_2184_, uint64_t v_hash_u2080_2185_, lean_object* v_c_2186_, lean_object* v_as_2187_, lean_object* v_j_2188_){
_start:
{
uint8_t v___y_2194_; lean_object* v___x_2196_; uint8_t v___x_2197_; 
v___x_2196_ = lean_array_get_size(v_as_2187_);
v___x_2197_ = lean_nat_dec_lt(v_j_2188_, v___x_2196_);
if (v___x_2197_ == 0)
{
lean_object* v___x_2198_; 
lean_dec(v_j_2188_);
v___x_2198_ = lean_box(0);
return v___x_2198_;
}
else
{
lean_object* v___x_2199_; lean_object* v___x_2200_; lean_object* v___x_2201_; lean_object* v___x_2202_; lean_object* v_snd_2203_; uint8_t v___x_2204_; lean_object* v___y_2206_; lean_object* v___y_2207_; lean_object* v___y_2215_; lean_object* v_key_2217_; 
v___x_2199_ = lean_unsigned_to_nat(0u);
v___x_2200_ = lean_obj_once(&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0, &l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0_once, _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0);
v___x_2201_ = lean_array_fget_borrowed(v_as_2187_, v_j_2188_);
v___x_2202_ = lean_array_get_borrowed(v___x_2200_, v___x_2201_, v___x_2199_);
v_snd_2203_ = lean_ctor_get(v___x_2202_, 1);
v___x_2204_ = lean_uint64_dec_eq(v___x_2184_, v_hash_u2080_2185_);
v_key_2217_ = lean_ctor_get(v_snd_2203_, 0);
v___y_2215_ = v_key_2217_;
goto v___jp_2214_;
v___jp_2205_:
{
switch(lean_obj_tag(v___y_2206_))
{
case 0:
{
if (lean_obj_tag(v___y_2207_) == 0)
{
v___y_2194_ = v___x_2204_;
goto v___jp_2193_;
}
else
{
goto v___jp_2189_;
}
}
case 1:
{
if (lean_obj_tag(v___y_2207_) == 1)
{
lean_object* v_str_2208_; lean_object* v_str_2209_; uint8_t v___x_2210_; 
v_str_2208_ = lean_ctor_get(v___y_2206_, 1);
v_str_2209_ = lean_ctor_get(v___y_2207_, 1);
v___x_2210_ = lean_string_dec_eq(v_str_2208_, v_str_2209_);
v___y_2194_ = v___x_2210_;
goto v___jp_2193_;
}
else
{
goto v___jp_2189_;
}
}
default: 
{
if (lean_obj_tag(v___y_2207_) == 2)
{
lean_object* v_i_2211_; lean_object* v_i_2212_; uint8_t v___x_2213_; 
v_i_2211_ = lean_ctor_get(v___y_2206_, 1);
v_i_2212_ = lean_ctor_get(v___y_2207_, 1);
v___x_2213_ = lean_nat_dec_eq(v_i_2211_, v_i_2212_);
v___y_2194_ = v___x_2213_;
goto v___jp_2193_;
}
else
{
goto v___jp_2189_;
}
}
}
}
v___jp_2214_:
{
lean_object* v_key_2216_; 
v_key_2216_ = lean_ctor_get(v_c_2186_, 0);
v___y_2206_ = v___y_2215_;
v___y_2207_ = v_key_2216_;
goto v___jp_2205_;
}
}
v___jp_2189_:
{
lean_object* v___x_2190_; lean_object* v___x_2191_; 
v___x_2190_ = lean_unsigned_to_nat(1u);
v___x_2191_ = lean_nat_add(v_j_2188_, v___x_2190_);
lean_dec(v_j_2188_);
v_j_2188_ = v___x_2191_;
goto _start;
}
v___jp_2193_:
{
if (v___y_2194_ == 0)
{
goto v___jp_2189_;
}
else
{
lean_object* v___x_2195_; 
v___x_2195_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2195_, 0, v_j_2188_);
return v___x_2195_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___redArg___boxed(lean_object* v___x_2218_, lean_object* v_hash_u2080_2219_, lean_object* v_c_2220_, lean_object* v_as_2221_, lean_object* v_j_2222_){
_start:
{
uint64_t v___x_486__boxed_2223_; uint64_t v_hash_u2080_boxed_2224_; lean_object* v_res_2225_; 
v___x_486__boxed_2223_ = lean_unbox_uint64(v___x_2218_);
lean_dec_ref(v___x_2218_);
v_hash_u2080_boxed_2224_ = lean_unbox_uint64(v_hash_u2080_2219_);
lean_dec_ref(v_hash_u2080_2219_);
v_res_2225_ = l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___redArg(v___x_486__boxed_2223_, v_hash_u2080_boxed_2224_, v_c_2220_, v_as_2221_, v_j_2222_);
lean_dec_ref(v_as_2221_);
lean_dec_ref(v_c_2220_);
return v_res_2225_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(lean_object* v_sorted_2226_, uint64_t v_hash_u2080_2227_, lean_object* v_idx_2228_, lean_object* v_groups_2229_){
_start:
{
lean_object* v_val_2231_; lean_object* v___x_2235_; uint8_t v___x_2236_; 
v___x_2235_ = lean_array_get_size(v_sorted_2226_);
v___x_2236_ = lean_nat_dec_lt(v_idx_2228_, v___x_2235_);
if (v___x_2236_ == 0)
{
lean_object* v___x_2237_; 
v___x_2237_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2237_, 0, v_groups_2229_);
lean_ctor_set(v___x_2237_, 1, v_idx_2228_);
return v___x_2237_;
}
else
{
lean_object* v___x_2238_; uint64_t v_hash_2239_; lean_object* v_idx_2240_; lean_object* v_c_2241_; uint8_t v___x_2242_; 
v___x_2238_ = lean_array_fget_borrowed(v_sorted_2226_, v_idx_2228_);
v_hash_2239_ = lean_ctor_get_uint64(v___x_2238_, sizeof(void*)*2);
v_idx_2240_ = lean_ctor_get(v___x_2238_, 0);
v_c_2241_ = lean_ctor_get(v___x_2238_, 1);
v___x_2242_ = lean_uint64_dec_eq(v_hash_2239_, v_hash_u2080_2227_);
if (v___x_2242_ == 0)
{
lean_object* v___x_2243_; 
v___x_2243_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2243_, 0, v_groups_2229_);
lean_ctor_set(v___x_2243_, 1, v_idx_2228_);
return v___x_2243_;
}
else
{
lean_object* v___x_2244_; lean_object* v___x_2245_; 
v___x_2244_ = lean_unsigned_to_nat(0u);
v___x_2245_ = l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___redArg(v_hash_2239_, v_hash_u2080_2227_, v_c_2241_, v_groups_2229_, v___x_2244_);
if (lean_obj_tag(v___x_2245_) == 0)
{
lean_object* v___x_2246_; lean_object* v___x_2247_; lean_object* v___x_2248_; lean_object* v___x_2249_; lean_object* v___x_2250_; 
lean_inc_ref(v_c_2241_);
lean_inc(v_idx_2240_);
v___x_2246_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2246_, 0, v_idx_2240_);
lean_ctor_set(v___x_2246_, 1, v_c_2241_);
v___x_2247_ = lean_unsigned_to_nat(1u);
v___x_2248_ = lean_mk_empty_array_with_capacity(v___x_2247_);
v___x_2249_ = lean_array_push(v___x_2248_, v___x_2246_);
v___x_2250_ = lean_array_push(v_groups_2229_, v___x_2249_);
v_val_2231_ = v___x_2250_;
goto v___jp_2230_;
}
else
{
lean_object* v_val_2251_; lean_object* v___x_2252_; uint8_t v___x_2253_; 
v_val_2251_ = lean_ctor_get(v___x_2245_, 0);
lean_inc(v_val_2251_);
lean_dec_ref_known(v___x_2245_, 1);
v___x_2252_ = lean_array_get_size(v_groups_2229_);
v___x_2253_ = lean_nat_dec_lt(v_val_2251_, v___x_2252_);
if (v___x_2253_ == 0)
{
lean_dec(v_val_2251_);
v_val_2231_ = v_groups_2229_;
goto v___jp_2230_;
}
else
{
lean_object* v_v_2254_; lean_object* v___x_2255_; lean_object* v_xs_x27_2256_; lean_object* v___x_2257_; lean_object* v___x_2258_; lean_object* v___x_2259_; 
v_v_2254_ = lean_array_fget(v_groups_2229_, v_val_2251_);
v___x_2255_ = lean_box(0);
v_xs_x27_2256_ = lean_array_fset(v_groups_2229_, v_val_2251_, v___x_2255_);
lean_inc_ref(v_c_2241_);
lean_inc(v_idx_2240_);
v___x_2257_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2257_, 0, v_idx_2240_);
lean_ctor_set(v___x_2257_, 1, v_c_2241_);
v___x_2258_ = lean_array_push(v_v_2254_, v___x_2257_);
v___x_2259_ = lean_array_fset(v_xs_x27_2256_, v_val_2251_, v___x_2258_);
lean_dec(v_val_2251_);
v_val_2231_ = v___x_2259_;
goto v___jp_2230_;
}
}
}
}
v___jp_2230_:
{
lean_object* v___x_2232_; lean_object* v___x_2233_; 
v___x_2232_ = lean_unsigned_to_nat(1u);
v___x_2233_ = lean_nat_add(v_idx_2228_, v___x_2232_);
lean_dec(v_idx_2228_);
v_idx_2228_ = v___x_2233_;
v_groups_2229_ = v_val_2231_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg___boxed(lean_object* v_sorted_2260_, lean_object* v_hash_u2080_2261_, lean_object* v_idx_2262_, lean_object* v_groups_2263_){
_start:
{
uint64_t v_hash_u2080_boxed_2264_; lean_object* v_res_2265_; 
v_hash_u2080_boxed_2264_ = lean_unbox_uint64(v_hash_u2080_2261_);
lean_dec_ref(v_hash_u2080_2261_);
v_res_2265_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(v_sorted_2260_, v_hash_u2080_boxed_2264_, v_idx_2262_, v_groups_2263_);
lean_dec_ref(v_sorted_2260_);
return v_res_2265_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather(lean_object* v_00_u03b1_2266_, lean_object* v_cands_2267_, lean_object* v_sorted_2268_, uint64_t v_hash_u2080_2269_, lean_object* v_idx_2270_, lean_object* v_groups_2271_, lean_object* v_hgroups_2272_){
_start:
{
lean_object* v___x_2273_; 
v___x_2273_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(v_sorted_2268_, v_hash_u2080_2269_, v_idx_2270_, v_groups_2271_);
return v___x_2273_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___boxed(lean_object* v_00_u03b1_2274_, lean_object* v_cands_2275_, lean_object* v_sorted_2276_, lean_object* v_hash_u2080_2277_, lean_object* v_idx_2278_, lean_object* v_groups_2279_, lean_object* v_hgroups_2280_){
_start:
{
uint64_t v_hash_u2080_boxed_2281_; lean_object* v_res_2282_; 
v_hash_u2080_boxed_2281_ = lean_unbox_uint64(v_hash_u2080_2277_);
lean_dec_ref(v_hash_u2080_2277_);
v_res_2282_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather(v_00_u03b1_2274_, v_cands_2275_, v_sorted_2276_, v_hash_u2080_boxed_2281_, v_idx_2278_, v_groups_2279_, v_hgroups_2280_);
lean_dec_ref(v_sorted_2276_);
lean_dec_ref(v_cands_2275_);
return v_res_2282_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0(lean_object* v_00_u03b1_2283_, uint64_t v___x_2284_, uint64_t v_hash_u2080_2285_, lean_object* v_c_2286_, lean_object* v_as_2287_, lean_object* v_j_2288_){
_start:
{
lean_object* v___x_2289_; 
v___x_2289_ = l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___redArg(v___x_2284_, v_hash_u2080_2285_, v_c_2286_, v_as_2287_, v_j_2288_);
return v___x_2289_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___boxed(lean_object* v_00_u03b1_2290_, lean_object* v___x_2291_, lean_object* v_hash_u2080_2292_, lean_object* v_c_2293_, lean_object* v_as_2294_, lean_object* v_j_2295_){
_start:
{
uint64_t v___x_615__boxed_2296_; uint64_t v_hash_u2080_boxed_2297_; lean_object* v_res_2298_; 
v___x_615__boxed_2296_ = lean_unbox_uint64(v___x_2291_);
lean_dec_ref(v___x_2291_);
v_hash_u2080_boxed_2297_ = lean_unbox_uint64(v_hash_u2080_2292_);
lean_dec_ref(v_hash_u2080_2292_);
v_res_2298_ = l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0(v_00_u03b1_2290_, v___x_615__boxed_2296_, v_hash_u2080_boxed_2297_, v_c_2293_, v_as_2294_, v_j_2295_);
lean_dec_ref(v_as_2294_);
lean_dec_ref(v_c_2293_);
return v_res_2298_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(lean_object* v_single_2299_, lean_object* v_multi_2300_, lean_object* v_sorted_2301_, lean_object* v_idx_2302_, lean_object* v_s_2303_){
_start:
{
lean_object* v___x_2304_; uint8_t v___x_2305_; 
v___x_2304_ = lean_array_get_size(v_sorted_2301_);
v___x_2305_ = lean_nat_dec_lt(v_idx_2302_, v___x_2304_);
if (v___x_2305_ == 0)
{
lean_dec(v_idx_2302_);
lean_dec(v_multi_2300_);
lean_dec(v_single_2299_);
return v_s_2303_;
}
else
{
lean_object* v___x_2306_; uint64_t v_hash_2307_; lean_object* v_idx_2308_; lean_object* v_c_2309_; lean_object* v___x_2310_; lean_object* v_idx_2311_; uint8_t v___x_2312_; 
v___x_2306_ = lean_array_fget_borrowed(v_sorted_2301_, v_idx_2302_);
v_hash_2307_ = lean_ctor_get_uint64(v___x_2306_, sizeof(void*)*2);
v_idx_2308_ = lean_ctor_get(v___x_2306_, 0);
v_c_2309_ = lean_ctor_get(v___x_2306_, 1);
v___x_2310_ = lean_unsigned_to_nat(1u);
v_idx_2311_ = lean_nat_add(v_idx_2302_, v___x_2310_);
lean_dec(v_idx_2302_);
v___x_2312_ = lean_nat_dec_lt(v_idx_2311_, v___x_2304_);
if (v___x_2312_ == 0)
{
lean_object* v___x_2313_; 
lean_inc(v_single_2299_);
lean_inc_ref(v_c_2309_);
lean_inc(v_idx_2308_);
v___x_2313_ = lean_apply_3(v_single_2299_, v_s_2303_, v_idx_2308_, v_c_2309_);
v_idx_2302_ = v_idx_2311_;
v_s_2303_ = v___x_2313_;
goto _start;
}
else
{
lean_object* v___x_2315_; uint64_t v_hash_2316_; uint8_t v___x_2317_; 
v___x_2315_ = lean_array_fget_borrowed(v_sorted_2301_, v_idx_2311_);
v_hash_2316_ = lean_ctor_get_uint64(v___x_2315_, sizeof(void*)*2);
v___x_2317_ = lean_uint64_dec_eq(v_hash_2316_, v_hash_2307_);
if (v___x_2317_ == 0)
{
lean_object* v___x_2318_; 
lean_inc(v_single_2299_);
lean_inc_ref(v_c_2309_);
lean_inc(v_idx_2308_);
v___x_2318_ = lean_apply_3(v_single_2299_, v_s_2303_, v_idx_2308_, v_c_2309_);
v_idx_2302_ = v_idx_2311_;
v_s_2303_ = v___x_2318_;
goto _start;
}
else
{
lean_object* v___x_2320_; lean_object* v___x_2321_; lean_object* v___x_2322_; lean_object* v___x_2323_; lean_object* v_val_2324_; lean_object* v_fst_2325_; lean_object* v_snd_2326_; lean_object* v___x_2327_; lean_object* v___x_2328_; 
lean_inc_ref(v_c_2309_);
lean_inc(v_idx_2308_);
v___x_2320_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2320_, 0, v_idx_2308_);
lean_ctor_set(v___x_2320_, 1, v_c_2309_);
v___x_2321_ = lean_mk_empty_array_with_capacity(v___x_2310_);
lean_inc_ref(v___x_2321_);
v___x_2322_ = lean_array_push(v___x_2321_, v___x_2320_);
v___x_2323_ = lean_array_push(v___x_2321_, v___x_2322_);
v_val_2324_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(v_sorted_2301_, v_hash_2307_, v_idx_2311_, v___x_2323_);
v_fst_2325_ = lean_ctor_get(v_val_2324_, 0);
lean_inc(v_fst_2325_);
v_snd_2326_ = lean_ctor_get(v_val_2324_, 1);
lean_inc(v_snd_2326_);
lean_dec_ref(v_val_2324_);
v___x_2327_ = lean_unsigned_to_nat(0u);
lean_inc(v_multi_2300_);
lean_inc(v_single_2299_);
v___x_2328_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg(v_single_2299_, v_multi_2300_, v_fst_2325_, v___x_2327_, v_s_2303_);
lean_dec(v_fst_2325_);
v_idx_2302_ = v_snd_2326_;
v_s_2303_ = v___x_2328_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg___boxed(lean_object* v_single_2330_, lean_object* v_multi_2331_, lean_object* v_sorted_2332_, lean_object* v_idx_2333_, lean_object* v_s_2334_){
_start:
{
lean_object* v_res_2335_; 
v_res_2335_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2330_, v_multi_2331_, v_sorted_2332_, v_idx_2333_, v_s_2334_);
lean_dec_ref(v_sorted_2332_);
return v_res_2335_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go(lean_object* v_00_u03b1_2336_, lean_object* v_00_u03c3_2337_, lean_object* v_cands_2338_, lean_object* v_single_2339_, lean_object* v_multi_2340_, lean_object* v_sorted_2341_, lean_object* v_idx_2342_, lean_object* v_s_2343_){
_start:
{
lean_object* v___x_2344_; 
v___x_2344_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2339_, v_multi_2340_, v_sorted_2341_, v_idx_2342_, v_s_2343_);
return v___x_2344_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___boxed(lean_object* v_00_u03b1_2345_, lean_object* v_00_u03c3_2346_, lean_object* v_cands_2347_, lean_object* v_single_2348_, lean_object* v_multi_2349_, lean_object* v_sorted_2350_, lean_object* v_idx_2351_, lean_object* v_s_2352_){
_start:
{
lean_object* v_res_2353_; 
v_res_2353_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go(v_00_u03b1_2345_, v_00_u03c3_2346_, v_cands_2347_, v_single_2348_, v_multi_2349_, v_sorted_2350_, v_idx_2351_, v_s_2352_);
lean_dec_ref(v_sorted_2350_);
lean_dec_ref(v_cands_2347_);
return v_res_2353_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__0(lean_object* v_a_2354_, lean_object* v_x_2355_, lean_object* v___y_2356_){
_start:
{
lean_object* v___y_2358_; lean_object* v_snd_2362_; 
v_snd_2362_ = lean_ctor_get(v_a_2354_, 1);
switch(lean_obj_tag(v_snd_2362_))
{
case 0:
{
lean_object* v___x_2363_; 
v___x_2363_ = ((lean_object*)(l_Lean_instInhabitedConstTrie___redArg___closed__0));
v___y_2358_ = v___x_2363_;
goto v___jp_2357_;
}
case 1:
{
lean_object* v_children_2364_; 
v_children_2364_ = lean_ctor_get(v_snd_2362_, 1);
v___y_2358_ = v_children_2364_;
goto v___jp_2357_;
}
default: 
{
lean_object* v_children_2365_; 
v_children_2365_ = lean_ctor_get(v_snd_2362_, 2);
v___y_2358_ = v_children_2365_;
goto v___jp_2357_;
}
}
v___jp_2357_:
{
lean_object* v___x_2359_; lean_object* v___x_2360_; lean_object* v___x_2361_; 
v___x_2359_ = lean_array_get_size(v___y_2358_);
v___x_2360_ = lean_nat_add(v___y_2356_, v___x_2359_);
v___x_2361_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2361_, 0, v___x_2360_);
return v___x_2361_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__0___boxed(lean_object* v_a_2366_, lean_object* v_x_2367_, lean_object* v___y_2368_){
_start:
{
lean_object* v_res_2369_; 
v_res_2369_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__0(v_a_2366_, v_x_2367_, v___y_2368_);
lean_dec(v___y_2368_);
lean_dec_ref(v_a_2366_);
return v_res_2369_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__1(lean_object* v_a_2370_, lean_object* v_b_2371_){
_start:
{
uint64_t v_hash_2372_; lean_object* v_idx_2373_; uint64_t v_hash_2374_; lean_object* v_idx_2375_; uint8_t v___x_2376_; 
v_hash_2372_ = lean_ctor_get_uint64(v_a_2370_, sizeof(void*)*2);
v_idx_2373_ = lean_ctor_get(v_a_2370_, 0);
v_hash_2374_ = lean_ctor_get_uint64(v_b_2371_, sizeof(void*)*2);
v_idx_2375_ = lean_ctor_get(v_b_2371_, 0);
v___x_2376_ = lean_uint64_dec_lt(v_hash_2372_, v_hash_2374_);
if (v___x_2376_ == 0)
{
uint8_t v___x_2377_; 
v___x_2377_ = lean_uint64_dec_eq(v_hash_2372_, v_hash_2374_);
if (v___x_2377_ == 0)
{
return v___x_2377_;
}
else
{
uint8_t v___x_2378_; 
v___x_2378_ = lean_nat_dec_lt(v_idx_2373_, v_idx_2375_);
return v___x_2378_;
}
}
else
{
return v___x_2376_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__1___boxed(lean_object* v_a_2379_, lean_object* v_b_2380_){
_start:
{
uint8_t v_res_2381_; lean_object* v_r_2382_; 
v_res_2381_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__1(v_a_2379_, v_b_2380_);
lean_dec_ref(v_b_2380_);
lean_dec_ref(v_a_2379_);
v_r_2382_ = lean_box(v_res_2381_);
return v_r_2382_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__2(lean_object* v_fst_2383_, lean_object* v___y_2384_, lean_object* v_c_2385_, lean_object* v_h_x27_2386_, lean_object* v_____s_2387_){
_start:
{
uint64_t v___y_2389_; uint64_t v___y_2394_; lean_object* v___y_2408_; lean_object* v_key_2411_; 
v_key_2411_ = lean_ctor_get(v_c_2385_, 0);
lean_inc(v_key_2411_);
v___y_2408_ = v_key_2411_;
goto v___jp_2407_;
v___jp_2388_:
{
lean_object* v___x_2390_; lean_object* v___x_2391_; lean_object* v___x_2392_; 
v___x_2390_ = lean_alloc_ctor(0, 2, 8);
lean_ctor_set(v___x_2390_, 0, v_fst_2383_);
lean_ctor_set(v___x_2390_, 1, v_c_2385_);
lean_ctor_set_uint64(v___x_2390_, sizeof(void*)*2, v___y_2389_);
v___x_2391_ = lean_array_push(v_____s_2387_, v___x_2390_);
v___x_2392_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2392_, 0, v___x_2391_);
return v___x_2392_;
}
v___jp_2393_:
{
uint8_t v___x_2395_; 
v___x_2395_ = l_ByteArray_isEmpty(v___y_2384_);
if (v___x_2395_ == 0)
{
lean_object* v___x_2396_; uint64_t v___x_2397_; uint64_t v___x_2398_; uint64_t v___x_2399_; uint64_t v___x_2400_; lean_object* v_i_2401_; uint8_t v___x_2402_; 
v___x_2396_ = lean_byte_array_size(v___y_2384_);
v___x_2397_ = lean_uint64_of_nat(v___x_2396_);
v___x_2398_ = 1ULL;
v___x_2399_ = lean_uint64_sub(v___x_2397_, v___x_2398_);
v___x_2400_ = lean_uint64_land(v___y_2394_, v___x_2399_);
v_i_2401_ = lean_uint64_to_nat(v___x_2400_);
v___x_2402_ = lean_nat_dec_lt(v_i_2401_, v___x_2396_);
if (v___x_2402_ == 0)
{
lean_dec(v_i_2401_);
v___y_2389_ = v___y_2394_;
goto v___jp_2388_;
}
else
{
uint8_t v___x_2403_; uint8_t v___x_2404_; uint8_t v___x_2405_; 
v___x_2403_ = lean_byte_array_fget(v___y_2384_, v_i_2401_);
lean_dec(v_i_2401_);
v___x_2404_ = 0;
v___x_2405_ = lean_uint8_dec_eq(v___x_2403_, v___x_2404_);
if (v___x_2405_ == 0)
{
lean_object* v___x_2406_; 
lean_dec_ref(v_c_2385_);
lean_dec(v_fst_2383_);
v___x_2406_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2406_, 0, v_____s_2387_);
return v___x_2406_;
}
else
{
v___y_2389_ = v___y_2394_;
goto v___jp_2388_;
}
}
}
else
{
v___y_2389_ = v___y_2394_;
goto v___jp_2388_;
}
}
v___jp_2407_:
{
if (lean_obj_tag(v___y_2408_) == 0)
{
uint64_t v___x_2409_; 
v___x_2409_ = 1723ULL;
v___y_2394_ = v___x_2409_;
goto v___jp_2393_;
}
else
{
uint64_t v_hash_2410_; 
v_hash_2410_ = lean_ctor_get_uint64(v___y_2408_, sizeof(void*)*2);
lean_dec(v___y_2408_);
v___y_2394_ = v_hash_2410_;
goto v___jp_2393_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__2___boxed(lean_object* v_fst_2412_, lean_object* v___y_2413_, lean_object* v_c_2414_, lean_object* v_h_x27_2415_, lean_object* v_____s_2416_){
_start:
{
lean_object* v_res_2417_; 
v_res_2417_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__2(v_fst_2412_, v___y_2413_, v_c_2414_, v_h_x27_2415_, v_____s_2416_);
lean_dec_ref(v___y_2413_);
return v_res_2417_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3(lean_object* v___y_2418_, lean_object* v___x_2419_, size_t v___x_2420_, lean_object* v_total_2421_, lean_object* v_p_2422_, lean_object* v_h_2423_, lean_object* v_____s_2424_){
_start:
{
lean_object* v_fst_2425_; lean_object* v_snd_2426_; lean_object* v___f_2427_; lean_object* v___y_2429_; 
v_fst_2425_ = lean_ctor_get(v_p_2422_, 0);
lean_inc(v_fst_2425_);
v_snd_2426_ = lean_ctor_get(v_p_2422_, 1);
lean_inc(v_snd_2426_);
lean_dec_ref(v_p_2422_);
v___f_2427_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__2___boxed), 5, 2);
lean_closure_set(v___f_2427_, 0, v_fst_2425_);
lean_closure_set(v___f_2427_, 1, v___y_2418_);
switch(lean_obj_tag(v_snd_2426_))
{
case 0:
{
lean_object* v___x_2433_; 
lean_dec_ref_known(v_snd_2426_, 2);
v___x_2433_ = lean_mk_empty_array_with_capacity(v_total_2421_);
v___y_2429_ = v___x_2433_;
goto v___jp_2428_;
}
case 1:
{
lean_object* v_children_2434_; 
v_children_2434_ = lean_ctor_get(v_snd_2426_, 1);
lean_inc_ref(v_children_2434_);
lean_dec_ref_known(v_snd_2426_, 2);
v___y_2429_ = v_children_2434_;
goto v___jp_2428_;
}
default: 
{
lean_object* v_children_2435_; 
v_children_2435_ = lean_ctor_get(v_snd_2426_, 2);
lean_inc_ref(v_children_2435_);
lean_dec_ref_known(v_snd_2426_, 3);
v___y_2429_ = v_children_2435_;
goto v___jp_2428_;
}
}
v___jp_2428_:
{
size_t v_sz_2430_; lean_object* v___x_2431_; lean_object* v___x_2432_; 
v_sz_2430_ = lean_array_size(v___y_2429_);
v___x_2431_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2419_, v___y_2429_, v___f_2427_, v_sz_2430_, v___x_2420_, v_____s_2424_);
v___x_2432_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2432_, 0, v___x_2431_);
return v___x_2432_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3___boxed(lean_object* v___y_2436_, lean_object* v___x_2437_, lean_object* v___x_2438_, lean_object* v_total_2439_, lean_object* v_p_2440_, lean_object* v_h_2441_, lean_object* v_____s_2442_){
_start:
{
size_t v___x_1112__boxed_2443_; lean_object* v_res_2444_; 
v___x_1112__boxed_2443_ = lean_unbox_usize(v___x_2438_);
lean_dec(v___x_2438_);
v_res_2444_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3(v___y_2436_, v___x_2437_, v___x_1112__boxed_2443_, v_total_2439_, v_p_2440_, v_h_2441_, v_____s_2442_);
lean_dec(v_total_2439_);
return v_res_2444_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg(lean_object* v_cands_2468_, lean_object* v_init_2469_, lean_object* v_single_2470_, lean_object* v_multi_2471_, lean_object* v_covered_2472_){
_start:
{
lean_object* v___f_2473_; lean_object* v___f_2474_; lean_object* v___x_2475_; lean_object* v_total_2476_; lean_object* v___y_2478_; lean_object* v___y_2479_; lean_object* v___y_2480_; lean_object* v___y_2481_; lean_object* v___y_2485_; lean_object* v___y_2486_; lean_object* v___y_2487_; lean_object* v___y_2488_; size_t v_sz_2490_; size_t v___x_2491_; lean_object* v___x_2492_; lean_object* v___y_2494_; lean_object* v___x_2505_; uint8_t v___x_2506_; 
v___f_2473_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__0));
v___f_2474_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__1));
v___x_2475_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__11));
v_total_2476_ = lean_unsigned_to_nat(0u);
v_sz_2490_ = lean_array_size(v_cands_2468_);
v___x_2491_ = ((size_t)0ULL);
lean_inc_ref(v_cands_2468_);
v___x_2492_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2475_, v_cands_2468_, v___f_2473_, v_sz_2490_, v___x_2491_, v_total_2476_);
v___x_2505_ = lean_array_get_size(v_covered_2472_);
v___x_2506_ = lean_nat_dec_eq(v___x_2505_, v_total_2476_);
if (v___x_2506_ == 0)
{
lean_object* v___x_2507_; uint8_t v___x_2508_; 
v___x_2507_ = lean_unsigned_to_nat(64u);
v___x_2508_ = lean_nat_dec_lt(v___x_2492_, v___x_2507_);
if (v___x_2508_ == 0)
{
lean_object* v___x_2509_; lean_object* v___x_2510_; lean_object* v___x_2511_; lean_object* v___x_2512_; lean_object* v___x_2513_; lean_object* v___x_2514_; 
v___x_2509_ = lean_unsigned_to_nat(1u);
v___x_2510_ = lean_nat_log2(v___x_2492_);
v___x_2511_ = lean_unsigned_to_nat(3u);
v___x_2512_ = lean_nat_add(v___x_2510_, v___x_2511_);
lean_dec(v___x_2510_);
v___x_2513_ = lean_nat_shiftl(v___x_2509_, v___x_2512_);
lean_dec(v___x_2512_);
v___x_2514_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks___redArg(v_cands_2468_, v_covered_2472_, v___x_2513_);
lean_dec(v___x_2513_);
v___y_2494_ = v___x_2514_;
goto v___jp_2493_;
}
else
{
lean_object* v___x_2515_; 
v___x_2515_ = l_ByteArray_empty;
v___y_2494_ = v___x_2515_;
goto v___jp_2493_;
}
}
else
{
lean_object* v___x_2516_; 
v___x_2516_ = l_ByteArray_empty;
v___y_2494_ = v___x_2516_;
goto v___jp_2493_;
}
v___jp_2477_:
{
lean_object* v___x_2482_; lean_object* v___x_2483_; 
v___x_2482_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_2474_, v___y_2480_, v___y_2479_, v___y_2478_, v___y_2481_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_2481_);
lean_dec(v___y_2480_);
v___x_2483_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2470_, v_multi_2471_, v___x_2482_, v_total_2476_, v_init_2469_);
lean_dec_ref(v___x_2482_);
return v___x_2483_;
}
v___jp_2484_:
{
uint8_t v___x_2489_; 
v___x_2489_ = lean_nat_dec_le(v___y_2488_, v___y_2485_);
if (v___x_2489_ == 0)
{
lean_dec(v___y_2485_);
lean_inc(v___y_2488_);
v___y_2478_ = v___y_2488_;
v___y_2479_ = v___y_2486_;
v___y_2480_ = v___y_2487_;
v___y_2481_ = v___y_2488_;
goto v___jp_2477_;
}
else
{
v___y_2478_ = v___y_2488_;
v___y_2479_ = v___y_2486_;
v___y_2480_ = v___y_2487_;
v___y_2481_ = v___y_2485_;
goto v___jp_2477_;
}
}
v___jp_2493_:
{
lean_object* v___x_2495_; lean_object* v___f_2496_; lean_object* v___x_2497_; lean_object* v___x_2498_; lean_object* v___x_2499_; uint8_t v___x_2500_; 
v___x_2495_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___boxed__const__1));
v___f_2496_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3___boxed), 7, 4);
lean_closure_set(v___f_2496_, 0, v___y_2494_);
lean_closure_set(v___f_2496_, 1, v___x_2475_);
lean_closure_set(v___f_2496_, 2, v___x_2495_);
lean_closure_set(v___f_2496_, 3, v_total_2476_);
v___x_2497_ = lean_mk_empty_array_with_capacity(v___x_2492_);
lean_dec(v___x_2492_);
v___x_2498_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2475_, v_cands_2468_, v___f_2496_, v_sz_2490_, v___x_2491_, v___x_2497_);
v___x_2499_ = lean_array_get_size(v___x_2498_);
v___x_2500_ = lean_nat_dec_eq(v___x_2499_, v_total_2476_);
if (v___x_2500_ == 0)
{
lean_object* v___x_2501_; lean_object* v___x_2502_; uint8_t v___x_2503_; 
v___x_2501_ = lean_unsigned_to_nat(1u);
v___x_2502_ = lean_nat_sub(v___x_2499_, v___x_2501_);
v___x_2503_ = lean_nat_dec_le(v_total_2476_, v___x_2502_);
if (v___x_2503_ == 0)
{
lean_inc(v___x_2502_);
v___y_2485_ = v___x_2502_;
v___y_2486_ = v___x_2498_;
v___y_2487_ = v___x_2499_;
v___y_2488_ = v___x_2502_;
goto v___jp_2484_;
}
else
{
v___y_2485_ = v___x_2502_;
v___y_2486_ = v___x_2498_;
v___y_2487_ = v___x_2499_;
v___y_2488_ = v_total_2476_;
goto v___jp_2484_;
}
}
else
{
lean_object* v___x_2504_; 
v___x_2504_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2470_, v_multi_2471_, v___x_2498_, v_total_2476_, v_init_2469_);
lean_dec(v___x_2498_);
return v___x_2504_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___boxed(lean_object* v_cands_2517_, lean_object* v_init_2518_, lean_object* v_single_2519_, lean_object* v_multi_2520_, lean_object* v_covered_2521_){
_start:
{
lean_object* v_res_2522_; 
v_res_2522_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg(v_cands_2517_, v_init_2518_, v_single_2519_, v_multi_2520_, v_covered_2521_);
lean_dec_ref(v_covered_2521_);
return v_res_2522_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups(lean_object* v_00_u03b1_2523_, lean_object* v_00_u03c3_2524_, lean_object* v_cands_2525_, lean_object* v_init_2526_, lean_object* v_single_2527_, lean_object* v_multi_2528_, lean_object* v_covered_2529_){
_start:
{
lean_object* v___f_2530_; lean_object* v___f_2531_; lean_object* v___x_2532_; lean_object* v_total_2533_; lean_object* v___y_2535_; lean_object* v___y_2536_; lean_object* v___y_2537_; lean_object* v___y_2538_; lean_object* v___y_2542_; lean_object* v___y_2543_; lean_object* v___y_2544_; lean_object* v___y_2545_; size_t v_sz_2547_; size_t v___x_2548_; lean_object* v___x_2549_; lean_object* v___y_2551_; lean_object* v___x_2562_; uint8_t v___x_2563_; 
v___f_2530_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__0));
v___f_2531_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__1));
v___x_2532_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__11));
v_total_2533_ = lean_unsigned_to_nat(0u);
v_sz_2547_ = lean_array_size(v_cands_2525_);
v___x_2548_ = ((size_t)0ULL);
lean_inc_ref(v_cands_2525_);
v___x_2549_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2532_, v_cands_2525_, v___f_2530_, v_sz_2547_, v___x_2548_, v_total_2533_);
v___x_2562_ = lean_array_get_size(v_covered_2529_);
v___x_2563_ = lean_nat_dec_eq(v___x_2562_, v_total_2533_);
if (v___x_2563_ == 0)
{
lean_object* v___x_2564_; uint8_t v___x_2565_; 
v___x_2564_ = lean_unsigned_to_nat(64u);
v___x_2565_ = lean_nat_dec_lt(v___x_2549_, v___x_2564_);
if (v___x_2565_ == 0)
{
lean_object* v___x_2566_; lean_object* v___x_2567_; lean_object* v___x_2568_; lean_object* v___x_2569_; lean_object* v___x_2570_; lean_object* v___x_2571_; 
v___x_2566_ = lean_unsigned_to_nat(1u);
v___x_2567_ = lean_nat_log2(v___x_2549_);
v___x_2568_ = lean_unsigned_to_nat(3u);
v___x_2569_ = lean_nat_add(v___x_2567_, v___x_2568_);
lean_dec(v___x_2567_);
v___x_2570_ = lean_nat_shiftl(v___x_2566_, v___x_2569_);
lean_dec(v___x_2569_);
v___x_2571_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks___redArg(v_cands_2525_, v_covered_2529_, v___x_2570_);
lean_dec(v___x_2570_);
v___y_2551_ = v___x_2571_;
goto v___jp_2550_;
}
else
{
lean_object* v___x_2572_; 
v___x_2572_ = l_ByteArray_empty;
v___y_2551_ = v___x_2572_;
goto v___jp_2550_;
}
}
else
{
lean_object* v___x_2573_; 
v___x_2573_ = l_ByteArray_empty;
v___y_2551_ = v___x_2573_;
goto v___jp_2550_;
}
v___jp_2534_:
{
lean_object* v___x_2539_; lean_object* v___x_2540_; 
v___x_2539_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_2531_, v___y_2537_, v___y_2536_, v___y_2535_, v___y_2538_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_2538_);
lean_dec(v___y_2537_);
v___x_2540_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2527_, v_multi_2528_, v___x_2539_, v_total_2533_, v_init_2526_);
lean_dec_ref(v___x_2539_);
return v___x_2540_;
}
v___jp_2541_:
{
uint8_t v___x_2546_; 
v___x_2546_ = lean_nat_dec_le(v___y_2545_, v___y_2542_);
if (v___x_2546_ == 0)
{
lean_dec(v___y_2542_);
lean_inc(v___y_2545_);
v___y_2535_ = v___y_2545_;
v___y_2536_ = v___y_2543_;
v___y_2537_ = v___y_2544_;
v___y_2538_ = v___y_2545_;
goto v___jp_2534_;
}
else
{
v___y_2535_ = v___y_2545_;
v___y_2536_ = v___y_2543_;
v___y_2537_ = v___y_2544_;
v___y_2538_ = v___y_2542_;
goto v___jp_2534_;
}
}
v___jp_2550_:
{
lean_object* v___x_2552_; lean_object* v___f_2553_; lean_object* v___x_2554_; lean_object* v___x_2555_; lean_object* v___x_2556_; uint8_t v___x_2557_; 
v___x_2552_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___boxed__const__1));
v___f_2553_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3___boxed), 7, 4);
lean_closure_set(v___f_2553_, 0, v___y_2551_);
lean_closure_set(v___f_2553_, 1, v___x_2532_);
lean_closure_set(v___f_2553_, 2, v___x_2552_);
lean_closure_set(v___f_2553_, 3, v_total_2533_);
v___x_2554_ = lean_mk_empty_array_with_capacity(v___x_2549_);
lean_dec(v___x_2549_);
v___x_2555_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2532_, v_cands_2525_, v___f_2553_, v_sz_2547_, v___x_2548_, v___x_2554_);
v___x_2556_ = lean_array_get_size(v___x_2555_);
v___x_2557_ = lean_nat_dec_eq(v___x_2556_, v_total_2533_);
if (v___x_2557_ == 0)
{
lean_object* v___x_2558_; lean_object* v___x_2559_; uint8_t v___x_2560_; 
v___x_2558_ = lean_unsigned_to_nat(1u);
v___x_2559_ = lean_nat_sub(v___x_2556_, v___x_2558_);
v___x_2560_ = lean_nat_dec_le(v_total_2533_, v___x_2559_);
if (v___x_2560_ == 0)
{
lean_inc(v___x_2559_);
v___y_2542_ = v___x_2559_;
v___y_2543_ = v___x_2555_;
v___y_2544_ = v___x_2556_;
v___y_2545_ = v___x_2559_;
goto v___jp_2541_;
}
else
{
v___y_2542_ = v___x_2559_;
v___y_2543_ = v___x_2555_;
v___y_2544_ = v___x_2556_;
v___y_2545_ = v_total_2533_;
goto v___jp_2541_;
}
}
else
{
lean_object* v___x_2561_; 
v___x_2561_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2527_, v_multi_2528_, v___x_2555_, v_total_2533_, v_init_2526_);
lean_dec(v___x_2555_);
return v___x_2561_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___boxed(lean_object* v_00_u03b1_2574_, lean_object* v_00_u03c3_2575_, lean_object* v_cands_2576_, lean_object* v_init_2577_, lean_object* v_single_2578_, lean_object* v_multi_2579_, lean_object* v_covered_2580_){
_start:
{
lean_object* v_res_2581_; 
v_res_2581_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups(v_00_u03b1_2574_, v_00_u03c3_2575_, v_cands_2576_, v_init_2577_, v_single_2578_, v_multi_2579_, v_covered_2580_);
lean_dec_ref(v_covered_2580_);
return v_res_2581_;
}
}
LEAN_EXPORT uint64_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg(lean_object* v_covered_2582_, lean_object* v_as_2583_, size_t v_sz_2584_, size_t v_i_2585_, uint64_t v_b_2586_){
_start:
{
uint8_t v___x_2587_; 
v___x_2587_ = lean_usize_dec_lt(v_i_2585_, v_sz_2584_);
if (v___x_2587_ == 0)
{
return v_b_2586_;
}
else
{
lean_object* v_a_2588_; lean_object* v_fst_2589_; lean_object* v___x_2590_; lean_object* v___x_2591_; uint64_t v___x_2592_; uint64_t v___x_2593_; size_t v___x_2594_; size_t v___x_2595_; 
v_a_2588_ = lean_array_uget_borrowed(v_as_2583_, v_i_2585_);
v_fst_2589_ = lean_ctor_get(v_a_2588_, 0);
v___x_2590_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__1___redArg___boxed__const__1));
v___x_2591_ = lean_array_get_borrowed(v___x_2590_, v_covered_2582_, v_fst_2589_);
v___x_2592_ = lean_unbox_uint64(v___x_2591_);
v___x_2593_ = lean_uint64_land(v_b_2586_, v___x_2592_);
v___x_2594_ = ((size_t)1ULL);
v___x_2595_ = lean_usize_add(v_i_2585_, v___x_2594_);
v_i_2585_ = v___x_2595_;
v_b_2586_ = v___x_2593_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg___boxed(lean_object* v_covered_2597_, lean_object* v_as_2598_, lean_object* v_sz_2599_, lean_object* v_i_2600_, lean_object* v_b_2601_){
_start:
{
size_t v_sz_boxed_2602_; size_t v_i_boxed_2603_; uint64_t v_b_boxed_2604_; uint64_t v_res_2605_; lean_object* v_r_2606_; 
v_sz_boxed_2602_ = lean_unbox_usize(v_sz_2599_);
lean_dec(v_sz_2599_);
v_i_boxed_2603_ = lean_unbox_usize(v_i_2600_);
lean_dec(v_i_2600_);
v_b_boxed_2604_ = lean_unbox_uint64(v_b_2601_);
lean_dec_ref(v_b_2601_);
v_res_2605_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg(v_covered_2597_, v_as_2598_, v_sz_boxed_2602_, v_i_boxed_2603_, v_b_boxed_2604_);
lean_dec_ref(v_as_2598_);
lean_dec_ref(v_covered_2597_);
v_r_2606_ = lean_box_uint64(v_res_2605_);
return v_r_2606_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg(lean_object* v_p_2607_, lean_object* v___y_2608_, lean_object* v_as_2609_, size_t v_sz_2610_, size_t v_i_2611_, lean_object* v_b_2612_){
_start:
{
lean_object* v_a_2614_; uint8_t v___x_2618_; 
v___x_2618_ = lean_usize_dec_lt(v_i_2611_, v_sz_2610_);
if (v___x_2618_ == 0)
{
return v_b_2612_;
}
else
{
lean_object* v_a_2619_; uint64_t v___y_2621_; uint64_t v___y_2626_; lean_object* v___y_2639_; lean_object* v_key_2642_; 
v_a_2619_ = lean_array_uget_borrowed(v_as_2609_, v_i_2611_);
v_key_2642_ = lean_ctor_get(v_a_2619_, 0);
v___y_2639_ = v_key_2642_;
goto v___jp_2638_;
v___jp_2620_:
{
lean_object* v_fst_2622_; lean_object* v___x_2623_; lean_object* v___x_2624_; 
v_fst_2622_ = lean_ctor_get(v_p_2607_, 0);
lean_inc(v_a_2619_);
lean_inc(v_fst_2622_);
v___x_2623_ = lean_alloc_ctor(0, 2, 8);
lean_ctor_set(v___x_2623_, 0, v_fst_2622_);
lean_ctor_set(v___x_2623_, 1, v_a_2619_);
lean_ctor_set_uint64(v___x_2623_, sizeof(void*)*2, v___y_2621_);
v___x_2624_ = lean_array_push(v_b_2612_, v___x_2623_);
v_a_2614_ = v___x_2624_;
goto v___jp_2613_;
}
v___jp_2625_:
{
uint8_t v___x_2627_; 
v___x_2627_ = l_ByteArray_isEmpty(v___y_2608_);
if (v___x_2627_ == 0)
{
lean_object* v___x_2628_; uint64_t v___x_2629_; uint64_t v___x_2630_; uint64_t v___x_2631_; uint64_t v___x_2632_; lean_object* v_i_2633_; uint8_t v___x_2634_; 
v___x_2628_ = lean_byte_array_size(v___y_2608_);
v___x_2629_ = lean_uint64_of_nat(v___x_2628_);
v___x_2630_ = 1ULL;
v___x_2631_ = lean_uint64_sub(v___x_2629_, v___x_2630_);
v___x_2632_ = lean_uint64_land(v___y_2626_, v___x_2631_);
v_i_2633_ = lean_uint64_to_nat(v___x_2632_);
v___x_2634_ = lean_nat_dec_lt(v_i_2633_, v___x_2628_);
if (v___x_2634_ == 0)
{
lean_dec(v_i_2633_);
v___y_2621_ = v___y_2626_;
goto v___jp_2620_;
}
else
{
uint8_t v___x_2635_; uint8_t v___x_2636_; uint8_t v___x_2637_; 
v___x_2635_ = lean_byte_array_fget(v___y_2608_, v_i_2633_);
lean_dec(v_i_2633_);
v___x_2636_ = 0;
v___x_2637_ = lean_uint8_dec_eq(v___x_2635_, v___x_2636_);
if (v___x_2637_ == 0)
{
v_a_2614_ = v_b_2612_;
goto v___jp_2613_;
}
else
{
v___y_2621_ = v___y_2626_;
goto v___jp_2620_;
}
}
}
else
{
v___y_2621_ = v___y_2626_;
goto v___jp_2620_;
}
}
v___jp_2638_:
{
if (lean_obj_tag(v___y_2639_) == 0)
{
uint64_t v___x_2640_; 
v___x_2640_ = 1723ULL;
v___y_2626_ = v___x_2640_;
goto v___jp_2625_;
}
else
{
uint64_t v_hash_2641_; 
v_hash_2641_ = lean_ctor_get_uint64(v___y_2639_, sizeof(void*)*2);
v___y_2626_ = v_hash_2641_;
goto v___jp_2625_;
}
}
}
v___jp_2613_:
{
size_t v___x_2615_; size_t v___x_2616_; 
v___x_2615_ = ((size_t)1ULL);
v___x_2616_ = lean_usize_add(v_i_2611_, v___x_2615_);
v_i_2611_ = v___x_2616_;
v_b_2612_ = v_a_2614_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg___boxed(lean_object* v_p_2643_, lean_object* v___y_2644_, lean_object* v_as_2645_, lean_object* v_sz_2646_, lean_object* v_i_2647_, lean_object* v_b_2648_){
_start:
{
size_t v_sz_boxed_2649_; size_t v_i_boxed_2650_; lean_object* v_res_2651_; 
v_sz_boxed_2649_ = lean_unbox_usize(v_sz_2646_);
lean_dec(v_sz_2646_);
v_i_boxed_2650_ = lean_unbox_usize(v_i_2647_);
lean_dec(v_i_2647_);
v_res_2651_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg(v_p_2643_, v___y_2644_, v_as_2645_, v_sz_boxed_2649_, v_i_boxed_2650_, v_b_2648_);
lean_dec_ref(v_as_2645_);
lean_dec_ref(v___y_2644_);
lean_dec_ref(v_p_2643_);
return v_res_2651_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg(lean_object* v_cands_2652_, lean_object* v___y_2653_, lean_object* v_as_2654_, size_t v_sz_2655_, size_t v_i_2656_, lean_object* v_b_2657_){
_start:
{
uint8_t v___x_2658_; 
v___x_2658_ = lean_usize_dec_lt(v_i_2656_, v_sz_2655_);
if (v___x_2658_ == 0)
{
return v_b_2657_;
}
else
{
lean_object* v_a_2659_; lean_object* v_snd_2660_; size_t v___x_2661_; lean_object* v___y_2663_; 
v_a_2659_ = lean_array_uget_borrowed(v_as_2654_, v_i_2656_);
v_snd_2660_ = lean_ctor_get(v_a_2659_, 1);
v___x_2661_ = ((size_t)0ULL);
switch(lean_obj_tag(v_snd_2660_))
{
case 0:
{
lean_object* v___x_2669_; 
v___x_2669_ = ((lean_object*)(l_Lean_instInhabitedConstTrie___redArg___closed__0));
v___y_2663_ = v___x_2669_;
goto v___jp_2662_;
}
case 1:
{
lean_object* v_children_2670_; 
v_children_2670_ = lean_ctor_get(v_snd_2660_, 1);
v___y_2663_ = v_children_2670_;
goto v___jp_2662_;
}
default: 
{
lean_object* v_children_2671_; 
v_children_2671_ = lean_ctor_get(v_snd_2660_, 2);
v___y_2663_ = v_children_2671_;
goto v___jp_2662_;
}
}
v___jp_2662_:
{
size_t v_sz_2664_; lean_object* v___x_2665_; size_t v___x_2666_; size_t v___x_2667_; 
v_sz_2664_ = lean_array_size(v___y_2663_);
v___x_2665_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg(v_a_2659_, v___y_2653_, v___y_2663_, v_sz_2664_, v___x_2661_, v_b_2657_);
v___x_2666_ = ((size_t)1ULL);
v___x_2667_ = lean_usize_add(v_i_2656_, v___x_2666_);
v_i_2656_ = v___x_2667_;
v_b_2657_ = v___x_2665_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg___boxed(lean_object* v_cands_2672_, lean_object* v___y_2673_, lean_object* v_as_2674_, lean_object* v_sz_2675_, lean_object* v_i_2676_, lean_object* v_b_2677_){
_start:
{
size_t v_sz_boxed_2678_; size_t v_i_boxed_2679_; lean_object* v_res_2680_; 
v_sz_boxed_2678_ = lean_unbox_usize(v_sz_2675_);
lean_dec(v_sz_2675_);
v_i_boxed_2679_ = lean_unbox_usize(v_i_2676_);
lean_dec(v_i_2676_);
v_res_2680_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg(v_cands_2672_, v___y_2673_, v_as_2674_, v_sz_boxed_2678_, v_i_boxed_2679_, v_b_2677_);
lean_dec_ref(v_as_2674_);
lean_dec_ref(v___y_2673_);
lean_dec_ref(v_cands_2672_);
return v_res_2680_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___redArg(lean_object* v_as_2681_, size_t v_i_2682_, size_t v_stop_2683_, lean_object* v_b_2684_){
_start:
{
lean_object* v___y_2686_; uint8_t v___x_2690_; 
v___x_2690_ = lean_usize_dec_eq(v_i_2682_, v_stop_2683_);
if (v___x_2690_ == 0)
{
lean_object* v___x_2691_; lean_object* v_fst_2692_; lean_object* v_snd_2693_; lean_object* v___x_2695_; uint8_t v_isShared_2696_; uint8_t v_isSharedCheck_2704_; 
v___x_2691_ = lean_array_uget(v_as_2681_, v_i_2682_);
v_fst_2692_ = lean_ctor_get(v___x_2691_, 0);
v_snd_2693_ = lean_ctor_get(v___x_2691_, 1);
v_isSharedCheck_2704_ = !lean_is_exclusive(v___x_2691_);
if (v_isSharedCheck_2704_ == 0)
{
v___x_2695_ = v___x_2691_;
v_isShared_2696_ = v_isSharedCheck_2704_;
goto v_resetjp_2694_;
}
else
{
lean_inc(v_snd_2693_);
lean_inc(v_fst_2692_);
lean_dec(v___x_2691_);
v___x_2695_ = lean_box(0);
v_isShared_2696_ = v_isSharedCheck_2704_;
goto v_resetjp_2694_;
}
v_resetjp_2694_:
{
lean_object* v_val_2698_; 
if (lean_obj_tag(v_snd_2693_) == 1)
{
lean_dec_ref_known(v_snd_2693_, 2);
lean_del_object(v___x_2695_);
lean_dec(v_fst_2692_);
v___y_2686_ = v_b_2684_;
goto v___jp_2685_;
}
else
{
lean_object* v_val_2703_; 
v_val_2703_ = lean_ctor_get(v_snd_2693_, 1);
lean_inc(v_val_2703_);
lean_dec(v_snd_2693_);
v_val_2698_ = v_val_2703_;
goto v___jp_2697_;
}
v___jp_2697_:
{
lean_object* v___x_2700_; 
if (v_isShared_2696_ == 0)
{
lean_ctor_set(v___x_2695_, 1, v_fst_2692_);
lean_ctor_set(v___x_2695_, 0, v_val_2698_);
v___x_2700_ = v___x_2695_;
goto v_reusejp_2699_;
}
else
{
lean_object* v_reuseFailAlloc_2702_; 
v_reuseFailAlloc_2702_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2702_, 0, v_val_2698_);
lean_ctor_set(v_reuseFailAlloc_2702_, 1, v_fst_2692_);
v___x_2700_ = v_reuseFailAlloc_2702_;
goto v_reusejp_2699_;
}
v_reusejp_2699_:
{
lean_object* v___x_2701_; 
v___x_2701_ = lean_array_push(v_b_2684_, v___x_2700_);
v___y_2686_ = v___x_2701_;
goto v___jp_2685_;
}
}
}
}
else
{
return v_b_2684_;
}
v___jp_2685_:
{
size_t v___x_2687_; size_t v___x_2688_; 
v___x_2687_ = ((size_t)1ULL);
v___x_2688_ = lean_usize_add(v_i_2682_, v___x_2687_);
v_i_2682_ = v___x_2688_;
v_b_2684_ = v___y_2686_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___redArg___boxed(lean_object* v_as_2705_, lean_object* v_i_2706_, lean_object* v_stop_2707_, lean_object* v_b_2708_){
_start:
{
size_t v_i_boxed_2709_; size_t v_stop_boxed_2710_; lean_object* v_res_2711_; 
v_i_boxed_2709_ = lean_unbox_usize(v_i_2706_);
lean_dec(v_i_2706_);
v_stop_boxed_2710_ = lean_unbox_usize(v_stop_2707_);
lean_dec(v_stop_2707_);
v_res_2711_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___redArg(v_as_2705_, v_i_boxed_2709_, v_stop_boxed_2710_, v_b_2708_);
lean_dec_ref(v_as_2705_);
return v_res_2711_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg(lean_object* v_as_2714_, lean_object* v_start_2715_, lean_object* v_stop_2716_){
_start:
{
lean_object* v___x_2717_; uint8_t v___x_2718_; 
v___x_2717_ = ((lean_object*)(l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg___closed__0));
v___x_2718_ = lean_nat_dec_lt(v_start_2715_, v_stop_2716_);
if (v___x_2718_ == 0)
{
return v___x_2717_;
}
else
{
lean_object* v___x_2719_; uint8_t v___x_2720_; 
v___x_2719_ = lean_array_get_size(v_as_2714_);
v___x_2720_ = lean_nat_dec_le(v_stop_2716_, v___x_2719_);
if (v___x_2720_ == 0)
{
uint8_t v___x_2721_; 
v___x_2721_ = lean_nat_dec_lt(v_start_2715_, v___x_2719_);
if (v___x_2721_ == 0)
{
return v___x_2717_;
}
else
{
size_t v___x_2722_; size_t v___x_2723_; lean_object* v___x_2724_; 
v___x_2722_ = lean_usize_of_nat(v_start_2715_);
v___x_2723_ = lean_usize_of_nat(v___x_2719_);
v___x_2724_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___redArg(v_as_2714_, v___x_2722_, v___x_2723_, v___x_2717_);
return v___x_2724_;
}
}
else
{
size_t v___x_2725_; size_t v___x_2726_; lean_object* v___x_2727_; 
v___x_2725_ = lean_usize_of_nat(v_start_2715_);
v___x_2726_ = lean_usize_of_nat(v_stop_2716_);
v___x_2727_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___redArg(v_as_2714_, v___x_2725_, v___x_2726_, v___x_2717_);
return v___x_2727_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg___boxed(lean_object* v_as_2728_, lean_object* v_start_2729_, lean_object* v_stop_2730_){
_start:
{
lean_object* v_res_2731_; 
v_res_2731_ = l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg(v_as_2728_, v_start_2729_, v_stop_2730_);
lean_dec(v_stop_2730_);
lean_dec(v_start_2729_);
lean_dec_ref(v_as_2728_);
return v_res_2731_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg(lean_object* v_as_2732_, size_t v_sz_2733_, size_t v_i_2734_, lean_object* v_b_2735_){
_start:
{
lean_object* v___y_2737_; uint8_t v___x_2743_; 
v___x_2743_ = lean_usize_dec_lt(v_i_2734_, v_sz_2733_);
if (v___x_2743_ == 0)
{
return v_b_2735_;
}
else
{
lean_object* v_a_2744_; lean_object* v_snd_2745_; 
v_a_2744_ = lean_array_uget_borrowed(v_as_2732_, v_i_2734_);
v_snd_2745_ = lean_ctor_get(v_a_2744_, 1);
switch(lean_obj_tag(v_snd_2745_))
{
case 0:
{
lean_object* v___x_2746_; 
v___x_2746_ = ((lean_object*)(l_Lean_instInhabitedConstTrie___redArg___closed__0));
v___y_2737_ = v___x_2746_;
goto v___jp_2736_;
}
case 1:
{
lean_object* v_children_2747_; 
v_children_2747_ = lean_ctor_get(v_snd_2745_, 1);
v___y_2737_ = v_children_2747_;
goto v___jp_2736_;
}
default: 
{
lean_object* v_children_2748_; 
v_children_2748_ = lean_ctor_get(v_snd_2745_, 2);
v___y_2737_ = v_children_2748_;
goto v___jp_2736_;
}
}
}
v___jp_2736_:
{
lean_object* v___x_2738_; lean_object* v___x_2739_; size_t v___x_2740_; size_t v___x_2741_; 
v___x_2738_ = lean_array_get_size(v___y_2737_);
v___x_2739_ = lean_nat_add(v_b_2735_, v___x_2738_);
lean_dec(v_b_2735_);
v___x_2740_ = ((size_t)1ULL);
v___x_2741_ = lean_usize_add(v_i_2734_, v___x_2740_);
v_i_2734_ = v___x_2741_;
v_b_2735_ = v___x_2739_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg___boxed(lean_object* v_as_2749_, lean_object* v_sz_2750_, lean_object* v_i_2751_, lean_object* v_b_2752_){
_start:
{
size_t v_sz_boxed_2753_; size_t v_i_boxed_2754_; lean_object* v_res_2755_; 
v_sz_boxed_2753_ = lean_unbox_usize(v_sz_2750_);
lean_dec(v_sz_2750_);
v_i_boxed_2754_ = lean_unbox_usize(v_i_2751_);
lean_dec(v_i_2751_);
v_res_2755_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg(v_as_2749_, v_sz_boxed_2753_, v_i_boxed_2754_, v_b_2752_);
lean_dec_ref(v_as_2749_);
return v_res_2755_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___redArg(lean_object* v_hi_2756_, lean_object* v_pivot_2757_, lean_object* v_as_2758_, lean_object* v_i_2759_, lean_object* v_k_2760_){
_start:
{
uint8_t v___x_2771_; 
v___x_2771_ = lean_nat_dec_lt(v_k_2760_, v_hi_2756_);
if (v___x_2771_ == 0)
{
lean_object* v___x_2772_; lean_object* v___x_2773_; 
lean_dec(v_k_2760_);
v___x_2772_ = lean_array_fswap(v_as_2758_, v_i_2759_, v_hi_2756_);
v___x_2773_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2773_, 0, v_i_2759_);
lean_ctor_set(v___x_2773_, 1, v___x_2772_);
return v___x_2773_;
}
else
{
lean_object* v___x_2774_; uint64_t v_hash_2775_; lean_object* v_idx_2776_; uint64_t v_hash_2777_; lean_object* v_idx_2778_; uint8_t v___x_2779_; 
v___x_2774_ = lean_array_fget_borrowed(v_as_2758_, v_k_2760_);
v_hash_2775_ = lean_ctor_get_uint64(v___x_2774_, sizeof(void*)*2);
v_idx_2776_ = lean_ctor_get(v___x_2774_, 0);
v_hash_2777_ = lean_ctor_get_uint64(v_pivot_2757_, sizeof(void*)*2);
v_idx_2778_ = lean_ctor_get(v_pivot_2757_, 0);
v___x_2779_ = lean_uint64_dec_lt(v_hash_2775_, v_hash_2777_);
if (v___x_2779_ == 0)
{
uint8_t v___x_2780_; 
v___x_2780_ = lean_uint64_dec_eq(v_hash_2775_, v_hash_2777_);
if (v___x_2780_ == 0)
{
goto v___jp_2767_;
}
else
{
uint8_t v___x_2781_; 
v___x_2781_ = lean_nat_dec_lt(v_idx_2776_, v_idx_2778_);
if (v___x_2781_ == 0)
{
goto v___jp_2767_;
}
else
{
goto v___jp_2761_;
}
}
}
else
{
goto v___jp_2761_;
}
}
v___jp_2761_:
{
lean_object* v___x_2762_; lean_object* v___x_2763_; lean_object* v___x_2764_; lean_object* v___x_2765_; 
v___x_2762_ = lean_array_fswap(v_as_2758_, v_i_2759_, v_k_2760_);
v___x_2763_ = lean_unsigned_to_nat(1u);
v___x_2764_ = lean_nat_add(v_i_2759_, v___x_2763_);
lean_dec(v_i_2759_);
v___x_2765_ = lean_nat_add(v_k_2760_, v___x_2763_);
lean_dec(v_k_2760_);
v_as_2758_ = v___x_2762_;
v_i_2759_ = v___x_2764_;
v_k_2760_ = v___x_2765_;
goto _start;
}
v___jp_2767_:
{
lean_object* v___x_2768_; lean_object* v___x_2769_; 
v___x_2768_ = lean_unsigned_to_nat(1u);
v___x_2769_ = lean_nat_add(v_k_2760_, v___x_2768_);
lean_dec(v_k_2760_);
v_k_2760_ = v___x_2769_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___redArg___boxed(lean_object* v_hi_2782_, lean_object* v_pivot_2783_, lean_object* v_as_2784_, lean_object* v_i_2785_, lean_object* v_k_2786_){
_start:
{
lean_object* v_res_2787_; 
v_res_2787_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___redArg(v_hi_2782_, v_pivot_2783_, v_as_2784_, v_i_2785_, v_k_2786_);
lean_dec_ref(v_pivot_2783_);
lean_dec(v_hi_2782_);
return v_res_2787_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(lean_object* v_n_2788_, lean_object* v_as_2789_, lean_object* v_lo_2790_, lean_object* v_hi_2791_){
_start:
{
lean_object* v___y_2793_; uint8_t v___x_2803_; 
v___x_2803_ = lean_nat_dec_lt(v_lo_2790_, v_hi_2791_);
if (v___x_2803_ == 0)
{
lean_dec(v_lo_2790_);
return v_as_2789_;
}
else
{
lean_object* v___x_2804_; lean_object* v___x_2805_; lean_object* v_mid_2806_; lean_object* v___y_2808_; lean_object* v___y_2814_; lean_object* v___x_2819_; lean_object* v___x_2820_; uint8_t v___x_2821_; 
v___x_2804_ = lean_nat_add(v_lo_2790_, v_hi_2791_);
v___x_2805_ = lean_unsigned_to_nat(1u);
v_mid_2806_ = lean_nat_shiftr(v___x_2804_, v___x_2805_);
lean_dec(v___x_2804_);
v___x_2819_ = lean_array_fget_borrowed(v_as_2789_, v_mid_2806_);
v___x_2820_ = lean_array_fget_borrowed(v_as_2789_, v_lo_2790_);
v___x_2821_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__1(v___x_2819_, v___x_2820_);
if (v___x_2821_ == 0)
{
v___y_2814_ = v_as_2789_;
goto v___jp_2813_;
}
else
{
lean_object* v___x_2822_; 
v___x_2822_ = lean_array_fswap(v_as_2789_, v_lo_2790_, v_mid_2806_);
v___y_2814_ = v___x_2822_;
goto v___jp_2813_;
}
v___jp_2807_:
{
lean_object* v___x_2809_; lean_object* v___x_2810_; uint8_t v___x_2811_; 
v___x_2809_ = lean_array_fget_borrowed(v___y_2808_, v_mid_2806_);
v___x_2810_ = lean_array_fget_borrowed(v___y_2808_, v_hi_2791_);
v___x_2811_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__1(v___x_2809_, v___x_2810_);
if (v___x_2811_ == 0)
{
lean_dec(v_mid_2806_);
v___y_2793_ = v___y_2808_;
goto v___jp_2792_;
}
else
{
lean_object* v___x_2812_; 
v___x_2812_ = lean_array_fswap(v___y_2808_, v_mid_2806_, v_hi_2791_);
lean_dec(v_mid_2806_);
v___y_2793_ = v___x_2812_;
goto v___jp_2792_;
}
}
v___jp_2813_:
{
lean_object* v___x_2815_; lean_object* v___x_2816_; uint8_t v___x_2817_; 
v___x_2815_ = lean_array_fget_borrowed(v___y_2814_, v_hi_2791_);
v___x_2816_ = lean_array_fget_borrowed(v___y_2814_, v_lo_2790_);
v___x_2817_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__1(v___x_2815_, v___x_2816_);
if (v___x_2817_ == 0)
{
v___y_2808_ = v___y_2814_;
goto v___jp_2807_;
}
else
{
lean_object* v___x_2818_; 
v___x_2818_ = lean_array_fswap(v___y_2814_, v_lo_2790_, v_hi_2791_);
v___y_2808_ = v___x_2818_;
goto v___jp_2807_;
}
}
}
v___jp_2792_:
{
lean_object* v_pivot_2794_; lean_object* v___x_2795_; lean_object* v_fst_2796_; lean_object* v_snd_2797_; uint8_t v___x_2798_; 
v_pivot_2794_ = lean_array_fget(v___y_2793_, v_hi_2791_);
lean_inc_n(v_lo_2790_, 2);
v___x_2795_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___redArg(v_hi_2791_, v_pivot_2794_, v___y_2793_, v_lo_2790_, v_lo_2790_);
lean_dec(v_pivot_2794_);
v_fst_2796_ = lean_ctor_get(v___x_2795_, 0);
lean_inc(v_fst_2796_);
v_snd_2797_ = lean_ctor_get(v___x_2795_, 1);
lean_inc(v_snd_2797_);
lean_dec_ref(v___x_2795_);
v___x_2798_ = lean_nat_dec_le(v_hi_2791_, v_fst_2796_);
if (v___x_2798_ == 0)
{
lean_object* v___x_2799_; lean_object* v___x_2800_; lean_object* v___x_2801_; 
v___x_2799_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(v_n_2788_, v_snd_2797_, v_lo_2790_, v_fst_2796_);
v___x_2800_ = lean_unsigned_to_nat(1u);
v___x_2801_ = lean_nat_add(v_fst_2796_, v___x_2800_);
lean_dec(v_fst_2796_);
v_as_2789_ = v___x_2799_;
v_lo_2790_ = v___x_2801_;
goto _start;
}
else
{
lean_dec(v_fst_2796_);
lean_dec(v_lo_2790_);
return v_snd_2797_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg___boxed(lean_object* v_n_2823_, lean_object* v_as_2824_, lean_object* v_lo_2825_, lean_object* v_hi_2826_){
_start:
{
lean_object* v_res_2827_; 
v_res_2827_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(v_n_2823_, v_as_2824_, v_lo_2825_, v_hi_2826_);
lean_dec(v_hi_2826_);
lean_dec(v_n_2823_);
return v_res_2827_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg(lean_object* v_covered_2828_, lean_object* v_cands_2829_, lean_object* v_sorted_2830_, lean_object* v_idx_2831_, lean_object* v_s_2832_){
_start:
{
lean_object* v___x_2833_; uint8_t v___x_2834_; 
v___x_2833_ = lean_array_get_size(v_sorted_2830_);
v___x_2834_ = lean_nat_dec_lt(v_idx_2831_, v___x_2833_);
if (v___x_2834_ == 0)
{
lean_dec(v_idx_2831_);
return v_s_2832_;
}
else
{
lean_object* v___x_2835_; uint64_t v_hash_2836_; lean_object* v_idx_2837_; lean_object* v_c_2838_; lean_object* v___x_2839_; lean_object* v_idx_2840_; uint8_t v___x_2841_; 
v___x_2835_ = lean_array_fget_borrowed(v_sorted_2830_, v_idx_2831_);
v_hash_2836_ = lean_ctor_get_uint64(v___x_2835_, sizeof(void*)*2);
v_idx_2837_ = lean_ctor_get(v___x_2835_, 0);
v_c_2838_ = lean_ctor_get(v___x_2835_, 1);
v___x_2839_ = lean_unsigned_to_nat(1u);
v_idx_2840_ = lean_nat_add(v_idx_2831_, v___x_2839_);
lean_dec(v_idx_2831_);
v___x_2841_ = lean_nat_dec_lt(v_idx_2840_, v___x_2833_);
if (v___x_2841_ == 0)
{
v_idx_2831_ = v_idx_2840_;
goto _start;
}
else
{
lean_object* v___x_2843_; uint64_t v_hash_2844_; uint8_t v___x_2845_; 
v___x_2843_ = lean_array_fget_borrowed(v_sorted_2830_, v_idx_2840_);
v_hash_2844_ = lean_ctor_get_uint64(v___x_2843_, sizeof(void*)*2);
v___x_2845_ = lean_uint64_dec_eq(v_hash_2844_, v_hash_2836_);
if (v___x_2845_ == 0)
{
v_idx_2831_ = v_idx_2840_;
goto _start;
}
else
{
lean_object* v___x_2847_; lean_object* v___x_2848_; lean_object* v___x_2849_; lean_object* v___x_2850_; lean_object* v_val_2851_; lean_object* v_fst_2852_; lean_object* v_snd_2853_; lean_object* v___x_2854_; lean_object* v___x_2855_; 
lean_inc_ref(v_c_2838_);
lean_inc(v_idx_2837_);
v___x_2847_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2847_, 0, v_idx_2837_);
lean_ctor_set(v___x_2847_, 1, v_c_2838_);
v___x_2848_ = lean_mk_empty_array_with_capacity(v___x_2839_);
lean_inc_ref(v___x_2848_);
v___x_2849_ = lean_array_push(v___x_2848_, v___x_2847_);
v___x_2850_ = lean_array_push(v___x_2848_, v___x_2849_);
v_val_2851_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(v_sorted_2830_, v_hash_2836_, v_idx_2840_, v___x_2850_);
v_fst_2852_ = lean_ctor_get(v_val_2851_, 0);
lean_inc(v_fst_2852_);
v_snd_2853_ = lean_ctor_get(v_val_2851_, 1);
lean_inc(v_snd_2853_);
lean_dec_ref(v_val_2851_);
v___x_2854_ = lean_unsigned_to_nat(0u);
v___x_2855_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5___redArg(v_covered_2828_, v_fst_2852_, v___x_2854_, v_s_2832_);
lean_dec(v_fst_2852_);
v_idx_2831_ = v_snd_2853_;
v_s_2832_ = v___x_2855_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg(lean_object* v_covered_2857_, lean_object* v_key_2858_, lean_object* v_cands_2859_, lean_object* v_acc_2860_){
_start:
{
lean_object* v___y_2862_; lean_object* v___y_2863_; lean_object* v___y_2864_; lean_object* v___y_2865_; lean_object* v___y_2866_; lean_object* v___y_2867_; lean_object* v___y_2871_; lean_object* v___y_2872_; lean_object* v___y_2873_; lean_object* v___y_2874_; lean_object* v___y_2875_; lean_object* v___y_2876_; size_t v___y_2879_; lean_object* v___y_2880_; size_t v___y_2881_; lean_object* v___y_2882_; lean_object* v___y_2883_; lean_object* v___y_2884_; lean_object* v___y_2894_; lean_object* v_acc_2895_; lean_object* v___x_2920_; lean_object* v___x_2921_; uint8_t v___x_2922_; 
v___x_2920_ = lean_array_get_size(v_covered_2857_);
v___x_2921_ = lean_unsigned_to_nat(0u);
v___x_2922_ = lean_nat_dec_eq(v___x_2920_, v___x_2921_);
if (v___x_2922_ == 0)
{
uint64_t v_common_2923_; size_t v_sz_2924_; size_t v___x_2925_; uint64_t v___x_2926_; uint64_t v___x_2927_; uint8_t v___x_2928_; 
v_common_2923_ = 18446744073709551615ULL;
v_sz_2924_ = lean_array_size(v_cands_2859_);
v___x_2925_ = ((size_t)0ULL);
v___x_2926_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg(v_covered_2857_, v_cands_2859_, v_sz_2924_, v___x_2925_, v_common_2923_);
v___x_2927_ = 0ULL;
v___x_2928_ = lean_uint64_dec_eq(v___x_2926_, v___x_2927_);
if (v___x_2928_ == 0)
{
lean_dec(v_key_2858_);
return v_acc_2860_;
}
else
{
goto v___jp_2911_;
}
}
else
{
goto v___jp_2911_;
}
v___jp_2861_:
{
lean_object* v___x_2868_; lean_object* v___x_2869_; 
v___x_2868_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(v___y_2864_, v___y_2866_, v___y_2862_, v___y_2867_);
lean_dec(v___y_2867_);
lean_dec(v___y_2864_);
v___x_2869_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg(v_covered_2857_, v_cands_2859_, v___x_2868_, v___y_2865_, v___y_2863_);
lean_dec_ref(v___x_2868_);
return v___x_2869_;
}
v___jp_2870_:
{
uint8_t v___x_2877_; 
v___x_2877_ = lean_nat_dec_le(v___y_2876_, v___y_2872_);
if (v___x_2877_ == 0)
{
lean_dec(v___y_2872_);
lean_inc(v___y_2876_);
v___y_2862_ = v___y_2876_;
v___y_2863_ = v___y_2871_;
v___y_2864_ = v___y_2873_;
v___y_2865_ = v___y_2875_;
v___y_2866_ = v___y_2874_;
v___y_2867_ = v___y_2876_;
goto v___jp_2861_;
}
else
{
v___y_2862_ = v___y_2876_;
v___y_2863_ = v___y_2871_;
v___y_2864_ = v___y_2873_;
v___y_2865_ = v___y_2875_;
v___y_2866_ = v___y_2874_;
v___y_2867_ = v___y_2872_;
goto v___jp_2861_;
}
}
v___jp_2878_:
{
lean_object* v___x_2885_; lean_object* v___x_2886_; lean_object* v___x_2887_; uint8_t v___x_2888_; 
v___x_2885_ = lean_mk_empty_array_with_capacity(v___y_2883_);
lean_dec(v___y_2883_);
v___x_2886_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg(v_cands_2859_, v___y_2884_, v_cands_2859_, v___y_2879_, v___y_2881_, v___x_2885_);
lean_dec_ref(v___y_2884_);
v___x_2887_ = lean_array_get_size(v___x_2886_);
v___x_2888_ = lean_nat_dec_eq(v___x_2887_, v___y_2882_);
if (v___x_2888_ == 0)
{
lean_object* v___x_2889_; lean_object* v___x_2890_; uint8_t v___x_2891_; 
v___x_2889_ = lean_unsigned_to_nat(1u);
v___x_2890_ = lean_nat_sub(v___x_2887_, v___x_2889_);
v___x_2891_ = lean_nat_dec_le(v___y_2882_, v___x_2890_);
if (v___x_2891_ == 0)
{
lean_inc(v___x_2890_);
v___y_2871_ = v___y_2880_;
v___y_2872_ = v___x_2890_;
v___y_2873_ = v___x_2887_;
v___y_2874_ = v___x_2886_;
v___y_2875_ = v___y_2882_;
v___y_2876_ = v___x_2890_;
goto v___jp_2870_;
}
else
{
lean_inc(v___y_2882_);
v___y_2871_ = v___y_2880_;
v___y_2872_ = v___x_2890_;
v___y_2873_ = v___x_2887_;
v___y_2874_ = v___x_2886_;
v___y_2875_ = v___y_2882_;
v___y_2876_ = v___y_2882_;
goto v___jp_2870_;
}
}
else
{
lean_object* v___x_2892_; 
v___x_2892_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg(v_covered_2857_, v_cands_2859_, v___x_2886_, v___y_2882_, v___y_2880_);
lean_dec_ref(v___x_2886_);
return v___x_2892_;
}
}
v___jp_2893_:
{
size_t v_sz_2896_; size_t v___x_2897_; lean_object* v___x_2898_; lean_object* v___x_2899_; uint8_t v___x_2900_; 
v_sz_2896_ = lean_array_size(v_cands_2859_);
v___x_2897_ = ((size_t)0ULL);
lean_inc(v___y_2894_);
v___x_2898_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg(v_cands_2859_, v_sz_2896_, v___x_2897_, v___y_2894_);
v___x_2899_ = lean_array_get_size(v_covered_2857_);
v___x_2900_ = lean_nat_dec_eq(v___x_2899_, v___y_2894_);
if (v___x_2900_ == 0)
{
lean_object* v___x_2901_; uint8_t v___x_2902_; 
v___x_2901_ = lean_unsigned_to_nat(64u);
v___x_2902_ = lean_nat_dec_lt(v___x_2898_, v___x_2901_);
if (v___x_2902_ == 0)
{
lean_object* v___x_2903_; lean_object* v___x_2904_; lean_object* v___x_2905_; lean_object* v___x_2906_; lean_object* v___x_2907_; lean_object* v___x_2908_; 
v___x_2903_ = lean_unsigned_to_nat(1u);
v___x_2904_ = lean_nat_log2(v___x_2898_);
v___x_2905_ = lean_unsigned_to_nat(3u);
v___x_2906_ = lean_nat_add(v___x_2904_, v___x_2905_);
lean_dec(v___x_2904_);
v___x_2907_ = lean_nat_shiftl(v___x_2903_, v___x_2906_);
lean_dec(v___x_2906_);
v___x_2908_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks___redArg(v_cands_2859_, v_covered_2857_, v___x_2907_);
lean_dec(v___x_2907_);
v___y_2879_ = v_sz_2896_;
v___y_2880_ = v_acc_2895_;
v___y_2881_ = v___x_2897_;
v___y_2882_ = v___y_2894_;
v___y_2883_ = v___x_2898_;
v___y_2884_ = v___x_2908_;
goto v___jp_2878_;
}
else
{
lean_object* v___x_2909_; 
v___x_2909_ = l_ByteArray_empty;
v___y_2879_ = v_sz_2896_;
v___y_2880_ = v_acc_2895_;
v___y_2881_ = v___x_2897_;
v___y_2882_ = v___y_2894_;
v___y_2883_ = v___x_2898_;
v___y_2884_ = v___x_2909_;
goto v___jp_2878_;
}
}
else
{
lean_object* v___x_2910_; 
v___x_2910_ = l_ByteArray_empty;
v___y_2879_ = v_sz_2896_;
v___y_2880_ = v_acc_2895_;
v___y_2881_ = v___x_2897_;
v___y_2882_ = v___y_2894_;
v___y_2883_ = v___x_2898_;
v___y_2884_ = v___x_2910_;
goto v___jp_2878_;
}
}
v___jp_2911_:
{
lean_object* v___x_2912_; lean_object* v___x_2913_; lean_object* v_entries_2914_; lean_object* v___x_2915_; lean_object* v___x_2916_; uint8_t v___x_2917_; 
v___x_2912_ = lean_unsigned_to_nat(0u);
v___x_2913_ = lean_array_get_size(v_cands_2859_);
v_entries_2914_ = l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg(v_cands_2859_, v___x_2912_, v___x_2913_);
v___x_2915_ = lean_unsigned_to_nat(1u);
v___x_2916_ = lean_array_get_size(v_entries_2914_);
v___x_2917_ = lean_nat_dec_lt(v___x_2915_, v___x_2916_);
if (v___x_2917_ == 0)
{
lean_dec_ref(v_entries_2914_);
lean_dec(v_key_2858_);
v___y_2894_ = v___x_2912_;
v_acc_2895_ = v_acc_2860_;
goto v___jp_2893_;
}
else
{
lean_object* v___x_2918_; lean_object* v_acc_2919_; 
v___x_2918_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2918_, 0, v_key_2858_);
lean_ctor_set(v___x_2918_, 1, v_entries_2914_);
v_acc_2919_ = lean_array_push(v_acc_2860_, v___x_2918_);
v___y_2894_ = v___x_2912_;
v_acc_2895_ = v_acc_2919_;
goto v___jp_2893_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5___redArg(lean_object* v_covered_2929_, lean_object* v_groups_2930_, lean_object* v_k_2931_, lean_object* v_s_2932_){
_start:
{
lean_object* v___x_2933_; uint8_t v___x_2934_; 
v___x_2933_ = lean_array_get_size(v_groups_2930_);
v___x_2934_ = lean_nat_dec_lt(v_k_2931_, v___x_2933_);
if (v___x_2934_ == 0)
{
lean_dec(v_k_2931_);
return v_s_2932_;
}
else
{
lean_object* v_g_2935_; lean_object* v___x_2936_; lean_object* v___x_2937_; lean_object* v___x_2938_; uint8_t v___x_2939_; 
v_g_2935_ = lean_array_fget_borrowed(v_groups_2930_, v_k_2931_);
v___x_2936_ = lean_unsigned_to_nat(1u);
v___x_2937_ = lean_nat_add(v_k_2931_, v___x_2936_);
lean_dec(v_k_2931_);
v___x_2938_ = lean_array_get_size(v_g_2935_);
v___x_2939_ = lean_nat_dec_eq(v___x_2938_, v___x_2936_);
if (v___x_2939_ == 0)
{
lean_object* v___x_2940_; lean_object* v___x_2941_; lean_object* v___x_2942_; lean_object* v_snd_2943_; lean_object* v_key_2944_; lean_object* v___x_2945_; 
v___x_2940_ = lean_unsigned_to_nat(0u);
v___x_2941_ = lean_obj_once(&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0, &l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0_once, _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0);
v___x_2942_ = lean_array_get_borrowed(v___x_2941_, v_g_2935_, v___x_2940_);
v_snd_2943_ = lean_ctor_get(v___x_2942_, 1);
v_key_2944_ = lean_ctor_get(v_snd_2943_, 0);
lean_inc(v_key_2944_);
v___x_2945_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg(v_covered_2929_, v_key_2944_, v_g_2935_, v_s_2932_);
v_k_2931_ = v___x_2937_;
v_s_2932_ = v___x_2945_;
goto _start;
}
else
{
v_k_2931_ = v___x_2937_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5___redArg___boxed(lean_object* v_covered_2948_, lean_object* v_groups_2949_, lean_object* v_k_2950_, lean_object* v_s_2951_){
_start:
{
lean_object* v_res_2952_; 
v_res_2952_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5___redArg(v_covered_2948_, v_groups_2949_, v_k_2950_, v_s_2951_);
lean_dec_ref(v_groups_2949_);
lean_dec_ref(v_covered_2948_);
return v_res_2952_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg___boxed(lean_object* v_covered_2953_, lean_object* v_cands_2954_, lean_object* v_sorted_2955_, lean_object* v_idx_2956_, lean_object* v_s_2957_){
_start:
{
lean_object* v_res_2958_; 
v_res_2958_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg(v_covered_2953_, v_cands_2954_, v_sorted_2955_, v_idx_2956_, v_s_2957_);
lean_dec_ref(v_sorted_2955_);
lean_dec_ref(v_cands_2954_);
lean_dec_ref(v_covered_2953_);
return v_res_2958_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg___boxed(lean_object* v_covered_2959_, lean_object* v_key_2960_, lean_object* v_cands_2961_, lean_object* v_acc_2962_){
_start:
{
lean_object* v_res_2963_; 
v_res_2963_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg(v_covered_2959_, v_key_2960_, v_cands_2961_, v_acc_2962_);
lean_dec_ref(v_cands_2961_);
lean_dec_ref(v_covered_2959_);
return v_res_2963_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux(lean_object* v_00_u03b1_2964_, lean_object* v_covered_2965_, lean_object* v_key_2966_, lean_object* v_cands_2967_, lean_object* v_acc_2968_){
_start:
{
lean_object* v___x_2969_; 
v___x_2969_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg(v_covered_2965_, v_key_2966_, v_cands_2967_, v_acc_2968_);
return v___x_2969_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___boxed(lean_object* v_00_u03b1_2970_, lean_object* v_covered_2971_, lean_object* v_key_2972_, lean_object* v_cands_2973_, lean_object* v_acc_2974_){
_start:
{
lean_object* v_res_2975_; 
v_res_2975_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux(v_00_u03b1_2970_, v_covered_2971_, v_key_2972_, v_cands_2973_, v_acc_2974_);
lean_dec_ref(v_cands_2973_);
lean_dec_ref(v_covered_2971_);
return v_res_2975_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0(lean_object* v_00_u03b1_2976_, lean_object* v_as_2977_, size_t v_sz_2978_, size_t v_i_2979_, lean_object* v_b_2980_){
_start:
{
lean_object* v___x_2981_; 
v___x_2981_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg(v_as_2977_, v_sz_2978_, v_i_2979_, v_b_2980_);
return v___x_2981_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___boxed(lean_object* v_00_u03b1_2982_, lean_object* v_as_2983_, lean_object* v_sz_2984_, lean_object* v_i_2985_, lean_object* v_b_2986_){
_start:
{
size_t v_sz_boxed_2987_; size_t v_i_boxed_2988_; lean_object* v_res_2989_; 
v_sz_boxed_2987_ = lean_unbox_usize(v_sz_2984_);
lean_dec(v_sz_2984_);
v_i_boxed_2988_ = lean_unbox_usize(v_i_2985_);
lean_dec(v_i_2985_);
v_res_2989_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0(v_00_u03b1_2982_, v_as_2983_, v_sz_boxed_2987_, v_i_boxed_2988_, v_b_2986_);
lean_dec_ref(v_as_2983_);
return v_res_2989_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1(lean_object* v_00_u03b1_2990_, lean_object* v_p_2991_, lean_object* v_cands_2992_, lean_object* v___y_2993_, lean_object* v_as_2994_, size_t v_sz_2995_, size_t v_i_2996_, lean_object* v_b_2997_){
_start:
{
lean_object* v___x_2998_; 
v___x_2998_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg(v_p_2991_, v___y_2993_, v_as_2994_, v_sz_2995_, v_i_2996_, v_b_2997_);
return v___x_2998_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___boxed(lean_object* v_00_u03b1_2999_, lean_object* v_p_3000_, lean_object* v_cands_3001_, lean_object* v___y_3002_, lean_object* v_as_3003_, lean_object* v_sz_3004_, lean_object* v_i_3005_, lean_object* v_b_3006_){
_start:
{
size_t v_sz_boxed_3007_; size_t v_i_boxed_3008_; lean_object* v_res_3009_; 
v_sz_boxed_3007_ = lean_unbox_usize(v_sz_3004_);
lean_dec(v_sz_3004_);
v_i_boxed_3008_ = lean_unbox_usize(v_i_3005_);
lean_dec(v_i_3005_);
v_res_3009_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1(v_00_u03b1_2999_, v_p_3000_, v_cands_3001_, v___y_3002_, v_as_3003_, v_sz_boxed_3007_, v_i_boxed_3008_, v_b_3006_);
lean_dec_ref(v_as_3003_);
lean_dec_ref(v___y_3002_);
lean_dec_ref(v_cands_3001_);
lean_dec_ref(v_p_3000_);
return v_res_3009_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2(lean_object* v_00_u03b1_3010_, lean_object* v_cands_3011_, lean_object* v___y_3012_, lean_object* v_as_3013_, size_t v_sz_3014_, size_t v_i_3015_, lean_object* v_b_3016_){
_start:
{
lean_object* v___x_3017_; 
v___x_3017_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg(v_cands_3011_, v___y_3012_, v_as_3013_, v_sz_3014_, v_i_3015_, v_b_3016_);
return v___x_3017_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___boxed(lean_object* v_00_u03b1_3018_, lean_object* v_cands_3019_, lean_object* v___y_3020_, lean_object* v_as_3021_, lean_object* v_sz_3022_, lean_object* v_i_3023_, lean_object* v_b_3024_){
_start:
{
size_t v_sz_boxed_3025_; size_t v_i_boxed_3026_; lean_object* v_res_3027_; 
v_sz_boxed_3025_ = lean_unbox_usize(v_sz_3022_);
lean_dec(v_sz_3022_);
v_i_boxed_3026_ = lean_unbox_usize(v_i_3023_);
lean_dec(v_i_3023_);
v_res_3027_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2(v_00_u03b1_3018_, v_cands_3019_, v___y_3020_, v_as_3021_, v_sz_boxed_3025_, v_i_boxed_3026_, v_b_3024_);
lean_dec_ref(v_as_3021_);
lean_dec_ref(v___y_3020_);
lean_dec_ref(v_cands_3019_);
return v_res_3027_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3(lean_object* v_00_u03b1_3028_, lean_object* v_n_3029_, lean_object* v_as_3030_, lean_object* v_lo_3031_, lean_object* v_hi_3032_, lean_object* v_w_3033_, lean_object* v_hlo_3034_, lean_object* v_hhi_3035_){
_start:
{
lean_object* v___x_3036_; 
v___x_3036_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(v_n_3029_, v_as_3030_, v_lo_3031_, v_hi_3032_);
return v___x_3036_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___boxed(lean_object* v_00_u03b1_3037_, lean_object* v_n_3038_, lean_object* v_as_3039_, lean_object* v_lo_3040_, lean_object* v_hi_3041_, lean_object* v_w_3042_, lean_object* v_hlo_3043_, lean_object* v_hhi_3044_){
_start:
{
lean_object* v_res_3045_; 
v_res_3045_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3(v_00_u03b1_3037_, v_n_3038_, v_as_3039_, v_lo_3040_, v_hi_3041_, v_w_3042_, v_hlo_3043_, v_hhi_3044_);
lean_dec(v_hi_3041_);
lean_dec(v_n_3038_);
return v_res_3045_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4(lean_object* v_00_u03b1_3046_, lean_object* v_covered_3047_, lean_object* v_cands_3048_, lean_object* v_sorted_3049_, lean_object* v_idx_3050_, lean_object* v_s_3051_){
_start:
{
lean_object* v___x_3052_; 
v___x_3052_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg(v_covered_3047_, v_cands_3048_, v_sorted_3049_, v_idx_3050_, v_s_3051_);
return v___x_3052_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___boxed(lean_object* v_00_u03b1_3053_, lean_object* v_covered_3054_, lean_object* v_cands_3055_, lean_object* v_sorted_3056_, lean_object* v_idx_3057_, lean_object* v_s_3058_){
_start:
{
lean_object* v_res_3059_; 
v_res_3059_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4(v_00_u03b1_3053_, v_covered_3054_, v_cands_3055_, v_sorted_3056_, v_idx_3057_, v_s_3058_);
lean_dec_ref(v_sorted_3056_);
lean_dec_ref(v_cands_3055_);
lean_dec_ref(v_covered_3054_);
return v_res_3059_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5(lean_object* v_00_u03b1_3060_, lean_object* v_as_3061_, lean_object* v_start_3062_, lean_object* v_stop_3063_){
_start:
{
lean_object* v___x_3064_; 
v___x_3064_ = l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg(v_as_3061_, v_start_3062_, v_stop_3063_);
return v___x_3064_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___boxed(lean_object* v_00_u03b1_3065_, lean_object* v_as_3066_, lean_object* v_start_3067_, lean_object* v_stop_3068_){
_start:
{
lean_object* v_res_3069_; 
v_res_3069_ = l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5(v_00_u03b1_3065_, v_as_3066_, v_start_3067_, v_stop_3068_);
lean_dec(v_stop_3068_);
lean_dec(v_start_3067_);
lean_dec_ref(v_as_3066_);
return v_res_3069_;
}
}
LEAN_EXPORT uint64_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6(lean_object* v_00_u03b1_3070_, lean_object* v_covered_3071_, lean_object* v_as_3072_, size_t v_sz_3073_, size_t v_i_3074_, uint64_t v_b_3075_){
_start:
{
uint64_t v___x_3076_; 
v___x_3076_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg(v_covered_3071_, v_as_3072_, v_sz_3073_, v_i_3074_, v_b_3075_);
return v___x_3076_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___boxed(lean_object* v_00_u03b1_3077_, lean_object* v_covered_3078_, lean_object* v_as_3079_, lean_object* v_sz_3080_, lean_object* v_i_3081_, lean_object* v_b_3082_){
_start:
{
size_t v_sz_boxed_3083_; size_t v_i_boxed_3084_; uint64_t v_b_boxed_3085_; uint64_t v_res_3086_; lean_object* v_r_3087_; 
v_sz_boxed_3083_ = lean_unbox_usize(v_sz_3080_);
lean_dec(v_sz_3080_);
v_i_boxed_3084_ = lean_unbox_usize(v_i_3081_);
lean_dec(v_i_3081_);
v_b_boxed_3085_ = lean_unbox_uint64(v_b_3082_);
lean_dec_ref(v_b_3082_);
v_res_3086_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6(v_00_u03b1_3077_, v_covered_3078_, v_as_3079_, v_sz_boxed_3083_, v_i_boxed_3084_, v_b_boxed_3085_);
lean_dec_ref(v_as_3079_);
lean_dec_ref(v_covered_3078_);
v_r_3087_ = lean_box_uint64(v_res_3086_);
return v_r_3087_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3(lean_object* v_00_u03b1_3088_, lean_object* v_n_3089_, lean_object* v_lo_3090_, lean_object* v_hi_3091_, lean_object* v_hhi_3092_, lean_object* v_pivot_3093_, lean_object* v_as_3094_, lean_object* v_i_3095_, lean_object* v_k_3096_, lean_object* v_ilo_3097_, lean_object* v_ik_3098_, lean_object* v_w_3099_){
_start:
{
lean_object* v___x_3100_; 
v___x_3100_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___redArg(v_hi_3091_, v_pivot_3093_, v_as_3094_, v_i_3095_, v_k_3096_);
return v___x_3100_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___boxed(lean_object* v_00_u03b1_3101_, lean_object* v_n_3102_, lean_object* v_lo_3103_, lean_object* v_hi_3104_, lean_object* v_hhi_3105_, lean_object* v_pivot_3106_, lean_object* v_as_3107_, lean_object* v_i_3108_, lean_object* v_k_3109_, lean_object* v_ilo_3110_, lean_object* v_ik_3111_, lean_object* v_w_3112_){
_start:
{
lean_object* v_res_3113_; 
v_res_3113_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3(v_00_u03b1_3101_, v_n_3102_, v_lo_3103_, v_hi_3104_, v_hhi_3105_, v_pivot_3106_, v_as_3107_, v_i_3108_, v_k_3109_, v_ilo_3110_, v_ik_3111_, v_w_3112_);
lean_dec_ref(v_pivot_3106_);
lean_dec(v_hi_3104_);
lean_dec(v_lo_3103_);
lean_dec(v_n_3102_);
return v_res_3113_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5(lean_object* v_00_u03b1_3114_, lean_object* v_covered_3115_, lean_object* v_cands_3116_, lean_object* v_groups_3117_, lean_object* v_hgroups_3118_, lean_object* v_k_3119_, lean_object* v_s_3120_){
_start:
{
lean_object* v___x_3121_; 
v___x_3121_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5___redArg(v_covered_3115_, v_groups_3117_, v_k_3119_, v_s_3120_);
return v___x_3121_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5___boxed(lean_object* v_00_u03b1_3122_, lean_object* v_covered_3123_, lean_object* v_cands_3124_, lean_object* v_groups_3125_, lean_object* v_hgroups_3126_, lean_object* v_k_3127_, lean_object* v_s_3128_){
_start:
{
lean_object* v_res_3129_; 
v_res_3129_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5(v_00_u03b1_3122_, v_covered_3123_, v_cands_3124_, v_groups_3125_, v_hgroups_3126_, v_k_3127_, v_s_3128_);
lean_dec_ref(v_groups_3125_);
lean_dec_ref(v_cands_3124_);
lean_dec_ref(v_covered_3123_);
return v_res_3129_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7(lean_object* v_00_u03b1_3130_, lean_object* v_as_3131_, size_t v_i_3132_, size_t v_stop_3133_, lean_object* v_b_3134_){
_start:
{
lean_object* v___x_3135_; 
v___x_3135_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___redArg(v_as_3131_, v_i_3132_, v_stop_3133_, v_b_3134_);
return v___x_3135_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___boxed(lean_object* v_00_u03b1_3136_, lean_object* v_as_3137_, lean_object* v_i_3138_, lean_object* v_stop_3139_, lean_object* v_b_3140_){
_start:
{
size_t v_i_boxed_3141_; size_t v_stop_boxed_3142_; lean_object* v_res_3143_; 
v_i_boxed_3141_ = lean_unbox_usize(v_i_3138_);
lean_dec(v_i_3138_);
v_stop_boxed_3142_ = lean_unbox_usize(v_stop_3139_);
lean_dec(v_stop_3139_);
v_res_3143_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7(v_00_u03b1_3136_, v_as_3137_, v_i_boxed_3141_, v_stop_boxed_3142_, v_b_3140_);
lean_dec_ref(v_as_3137_);
return v_res_3143_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_collectDuplicates___redArg(lean_object* v_trees_3146_, lean_object* v_covered_3147_){
_start:
{
lean_object* v___x_3148_; lean_object* v___x_3149_; uint8_t v___x_3150_; 
v___x_3148_ = lean_array_get_size(v_trees_3146_);
v___x_3149_ = lean_unsigned_to_nat(2u);
v___x_3150_ = lean_nat_dec_lt(v___x_3148_, v___x_3149_);
if (v___x_3150_ == 0)
{
lean_object* v___x_3151_; lean_object* v___x_3152_; lean_object* v___x_3153_; 
v___x_3151_ = lean_box(0);
v___x_3152_ = ((lean_object*)(l_Lean_ImportedConsts_collectDuplicates___redArg___closed__0));
v___x_3153_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg(v_covered_3147_, v___x_3151_, v_trees_3146_, v___x_3152_);
return v___x_3153_;
}
else
{
lean_object* v___x_3154_; 
v___x_3154_ = ((lean_object*)(l_Lean_ImportedConsts_collectDuplicates___redArg___closed__0));
return v___x_3154_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_collectDuplicates___redArg___boxed(lean_object* v_trees_3155_, lean_object* v_covered_3156_){
_start:
{
lean_object* v_res_3157_; 
v_res_3157_ = l_Lean_ImportedConsts_collectDuplicates___redArg(v_trees_3155_, v_covered_3156_);
lean_dec_ref(v_covered_3156_);
lean_dec_ref(v_trees_3155_);
return v_res_3157_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_collectDuplicates(lean_object* v_00_u03b1_3158_, lean_object* v_trees_3159_, lean_object* v_covered_3160_){
_start:
{
lean_object* v___x_3161_; 
v___x_3161_ = l_Lean_ImportedConsts_collectDuplicates___redArg(v_trees_3159_, v_covered_3160_);
return v___x_3161_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_collectDuplicates___boxed(lean_object* v_00_u03b1_3162_, lean_object* v_trees_3163_, lean_object* v_covered_3164_){
_start:
{
lean_object* v_res_3165_; 
v_res_3165_ = l_Lean_ImportedConsts_collectDuplicates(v_00_u03b1_3162_, v_trees_3163_, v_covered_3164_);
lean_dec_ref(v_covered_3164_);
lean_dec_ref(v_trees_3163_);
return v_res_3165_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg___lam__0(lean_object* v_cs_3166_, lean_object* v_i_3167_, lean_object* v_c_3168_){
_start:
{
lean_object* v___x_3169_; lean_object* v___x_3170_; 
v___x_3169_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3169_, 0, v_i_3167_);
lean_ctor_set(v___x_3169_, 1, v_c_3168_);
v___x_3170_ = lean_array_push(v_cs_3166_, v___x_3169_);
return v___x_3170_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg___lam__0___boxed(lean_object* v_resolve_3171_, lean_object* v_cands_3172_, lean_object* v_x_3173_){
_start:
{
lean_object* v_res_3174_; 
v_res_3174_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg___lam__0(v_resolve_3171_, v_cands_3172_, v_x_3173_);
lean_dec_ref(v_cands_3172_);
return v_res_3174_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg(lean_object* v_resolve_3175_, lean_object* v_key_3176_, lean_object* v_cands_3177_){
_start:
{
lean_object* v___x_3178_; lean_object* v___x_3179_; uint8_t v___x_3180_; 
v___x_3178_ = lean_array_get_size(v_cands_3177_);
v___x_3179_ = lean_unsigned_to_nat(1u);
v___x_3180_ = lean_nat_dec_eq(v___x_3178_, v___x_3179_);
if (v___x_3180_ == 0)
{
lean_object* v___f_3181_; lean_object* v___y_3183_; lean_object* v___x_3186_; lean_object* v_entries_3187_; lean_object* v___x_3188_; lean_object* v___x_3189_; uint8_t v___x_3190_; 
lean_inc_ref(v_cands_3177_);
lean_inc_ref(v_resolve_3175_);
v___f_3181_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3181_, 0, v_resolve_3175_);
lean_closure_set(v___f_3181_, 1, v_cands_3177_);
v___x_3186_ = lean_unsigned_to_nat(0u);
v_entries_3187_ = l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg(v_cands_3177_, v___x_3186_, v___x_3178_);
lean_dec_ref(v_cands_3177_);
v___x_3188_ = lean_array_get_size(v_entries_3187_);
v___x_3189_ = lean_unsigned_to_nat(2u);
v___x_3190_ = lean_nat_dec_lt(v___x_3188_, v___x_3189_);
if (v___x_3190_ == 0)
{
lean_object* v___x_3191_; 
v___x_3191_ = lean_apply_1(v_resolve_3175_, v_entries_3187_);
v___y_3183_ = v___x_3191_;
goto v___jp_3182_;
}
else
{
uint8_t v___x_3192_; 
lean_dec_ref(v_resolve_3175_);
v___x_3192_ = lean_nat_dec_lt(v___x_3186_, v___x_3188_);
if (v___x_3192_ == 0)
{
lean_object* v___x_3193_; 
lean_dec_ref(v_entries_3187_);
v___x_3193_ = lean_box(0);
v___y_3183_ = v___x_3193_;
goto v___jp_3182_;
}
else
{
lean_object* v___x_3194_; lean_object* v___x_3195_; 
v___x_3194_ = lean_array_fget(v_entries_3187_, v___x_3186_);
lean_dec_ref(v_entries_3187_);
v___x_3195_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3195_, 0, v___x_3194_);
v___y_3183_ = v___x_3195_;
goto v___jp_3182_;
}
}
v___jp_3182_:
{
lean_object* v___x_3184_; lean_object* v___x_3185_; 
v___x_3184_ = lean_mk_thunk(v___f_3181_);
v___x_3185_ = lean_alloc_ctor(2, 3, 0);
lean_ctor_set(v___x_3185_, 0, v_key_3176_);
lean_ctor_set(v___x_3185_, 1, v___y_3183_);
lean_ctor_set(v___x_3185_, 2, v___x_3184_);
return v___x_3185_;
}
}
else
{
lean_object* v___x_3196_; lean_object* v___x_3197_; lean_object* v___x_3198_; lean_object* v_fst_3199_; lean_object* v_snd_3200_; lean_object* v___x_3202_; uint8_t v_isShared_3203_; uint8_t v_isSharedCheck_3207_; 
lean_dec(v_key_3176_);
lean_dec_ref(v_resolve_3175_);
v___x_3196_ = lean_unsigned_to_nat(0u);
v___x_3197_ = lean_obj_once(&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0, &l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0_once, _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0);
v___x_3198_ = lean_array_get(v___x_3197_, v_cands_3177_, v___x_3196_);
lean_dec_ref(v_cands_3177_);
v_fst_3199_ = lean_ctor_get(v___x_3198_, 0);
v_snd_3200_ = lean_ctor_get(v___x_3198_, 1);
v_isSharedCheck_3207_ = !lean_is_exclusive(v___x_3198_);
if (v_isSharedCheck_3207_ == 0)
{
v___x_3202_ = v___x_3198_;
v_isShared_3203_ = v_isSharedCheck_3207_;
goto v_resetjp_3201_;
}
else
{
lean_inc(v_snd_3200_);
lean_inc(v_fst_3199_);
lean_dec(v___x_3198_);
v___x_3202_ = lean_box(0);
v_isShared_3203_ = v_isSharedCheck_3207_;
goto v_resetjp_3201_;
}
v_resetjp_3201_:
{
lean_object* v___x_3205_; 
if (v_isShared_3203_ == 0)
{
v___x_3205_ = v___x_3202_;
goto v_reusejp_3204_;
}
else
{
lean_object* v_reuseFailAlloc_3206_; 
v_reuseFailAlloc_3206_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3206_, 0, v_fst_3199_);
lean_ctor_set(v_reuseFailAlloc_3206_, 1, v_snd_3200_);
v___x_3205_ = v_reuseFailAlloc_3206_;
goto v_reusejp_3204_;
}
v_reusejp_3204_:
{
return v___x_3205_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___redArg(lean_object* v_resolve_3208_, lean_object* v_groups_3209_, lean_object* v_k_3210_, lean_object* v_s_3211_){
_start:
{
lean_object* v___x_3212_; uint8_t v___x_3213_; 
v___x_3212_ = lean_array_get_size(v_groups_3209_);
v___x_3213_ = lean_nat_dec_lt(v_k_3210_, v___x_3212_);
if (v___x_3213_ == 0)
{
lean_dec(v_k_3210_);
lean_dec_ref(v_resolve_3208_);
return v_s_3211_;
}
else
{
lean_object* v___x_3214_; lean_object* v___x_3215_; lean_object* v_g_3216_; lean_object* v___x_3217_; lean_object* v___x_3218_; lean_object* v___y_3220_; lean_object* v___x_3224_; uint8_t v___x_3225_; 
v___x_3214_ = lean_unsigned_to_nat(0u);
v___x_3215_ = lean_obj_once(&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0, &l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0_once, _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0);
v_g_3216_ = lean_array_fget_borrowed(v_groups_3209_, v_k_3210_);
v___x_3217_ = lean_unsigned_to_nat(1u);
v___x_3218_ = lean_nat_add(v_k_3210_, v___x_3217_);
lean_dec(v_k_3210_);
v___x_3224_ = lean_array_get_size(v_g_3216_);
v___x_3225_ = lean_nat_dec_eq(v___x_3224_, v___x_3217_);
if (v___x_3225_ == 0)
{
lean_object* v___x_3226_; lean_object* v_snd_3227_; lean_object* v_key_3228_; 
v___x_3226_ = lean_array_get_borrowed(v___x_3215_, v_g_3216_, v___x_3214_);
v_snd_3227_ = lean_ctor_get(v___x_3226_, 1);
v_key_3228_ = lean_ctor_get(v_snd_3227_, 0);
lean_inc(v_key_3228_);
v___y_3220_ = v_key_3228_;
goto v___jp_3219_;
}
else
{
lean_object* v___x_3229_; lean_object* v_fst_3230_; lean_object* v_snd_3231_; lean_object* v___x_3233_; uint8_t v_isShared_3234_; uint8_t v_isSharedCheck_3240_; 
v___x_3229_ = lean_array_get(v___x_3215_, v_g_3216_, v___x_3214_);
v_fst_3230_ = lean_ctor_get(v___x_3229_, 0);
v_snd_3231_ = lean_ctor_get(v___x_3229_, 1);
v_isSharedCheck_3240_ = !lean_is_exclusive(v___x_3229_);
if (v_isSharedCheck_3240_ == 0)
{
v___x_3233_ = v___x_3229_;
v_isShared_3234_ = v_isSharedCheck_3240_;
goto v_resetjp_3232_;
}
else
{
lean_inc(v_snd_3231_);
lean_inc(v_fst_3230_);
lean_dec(v___x_3229_);
v___x_3233_ = lean_box(0);
v_isShared_3234_ = v_isSharedCheck_3240_;
goto v_resetjp_3232_;
}
v_resetjp_3232_:
{
lean_object* v___x_3236_; 
if (v_isShared_3234_ == 0)
{
v___x_3236_ = v___x_3233_;
goto v_reusejp_3235_;
}
else
{
lean_object* v_reuseFailAlloc_3239_; 
v_reuseFailAlloc_3239_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3239_, 0, v_fst_3230_);
lean_ctor_set(v_reuseFailAlloc_3239_, 1, v_snd_3231_);
v___x_3236_ = v_reuseFailAlloc_3239_;
goto v_reusejp_3235_;
}
v_reusejp_3235_:
{
lean_object* v___x_3237_; 
v___x_3237_ = lean_array_push(v_s_3211_, v___x_3236_);
v_k_3210_ = v___x_3218_;
v_s_3211_ = v___x_3237_;
goto _start;
}
}
}
v___jp_3219_:
{
lean_object* v___x_3221_; lean_object* v___x_3222_; 
lean_inc(v_g_3216_);
lean_inc_ref(v_resolve_3208_);
v___x_3221_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg(v_resolve_3208_, v___y_3220_, v_g_3216_);
v___x_3222_ = lean_array_push(v_s_3211_, v___x_3221_);
v_k_3210_ = v___x_3218_;
v_s_3211_ = v___x_3222_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg(lean_object* v_resolve_3241_, lean_object* v_cands_3242_, lean_object* v_sorted_3243_, lean_object* v_idx_3244_, lean_object* v_s_3245_){
_start:
{
lean_object* v___x_3246_; uint8_t v___x_3247_; 
v___x_3246_ = lean_array_get_size(v_sorted_3243_);
v___x_3247_ = lean_nat_dec_lt(v_idx_3244_, v___x_3246_);
if (v___x_3247_ == 0)
{
lean_dec(v_idx_3244_);
lean_dec_ref(v_resolve_3241_);
return v_s_3245_;
}
else
{
lean_object* v___x_3248_; uint64_t v_hash_3249_; lean_object* v_idx_3250_; lean_object* v_c_3251_; lean_object* v___x_3252_; lean_object* v_idx_3253_; uint8_t v___x_3254_; 
v___x_3248_ = lean_array_fget_borrowed(v_sorted_3243_, v_idx_3244_);
v_hash_3249_ = lean_ctor_get_uint64(v___x_3248_, sizeof(void*)*2);
v_idx_3250_ = lean_ctor_get(v___x_3248_, 0);
v_c_3251_ = lean_ctor_get(v___x_3248_, 1);
v___x_3252_ = lean_unsigned_to_nat(1u);
v_idx_3253_ = lean_nat_add(v_idx_3244_, v___x_3252_);
lean_dec(v_idx_3244_);
v___x_3254_ = lean_nat_dec_lt(v_idx_3253_, v___x_3246_);
if (v___x_3254_ == 0)
{
lean_object* v___x_3255_; 
lean_inc_ref(v_c_3251_);
lean_inc(v_idx_3250_);
v___x_3255_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg___lam__0(v_s_3245_, v_idx_3250_, v_c_3251_);
v_idx_3244_ = v_idx_3253_;
v_s_3245_ = v___x_3255_;
goto _start;
}
else
{
lean_object* v___x_3257_; uint64_t v_hash_3258_; uint8_t v___x_3259_; 
v___x_3257_ = lean_array_fget_borrowed(v_sorted_3243_, v_idx_3253_);
v_hash_3258_ = lean_ctor_get_uint64(v___x_3257_, sizeof(void*)*2);
v___x_3259_ = lean_uint64_dec_eq(v_hash_3258_, v_hash_3249_);
if (v___x_3259_ == 0)
{
lean_object* v___x_3260_; 
lean_inc_ref(v_c_3251_);
lean_inc(v_idx_3250_);
v___x_3260_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg___lam__0(v_s_3245_, v_idx_3250_, v_c_3251_);
v_idx_3244_ = v_idx_3253_;
v_s_3245_ = v___x_3260_;
goto _start;
}
else
{
lean_object* v___x_3262_; lean_object* v___x_3263_; lean_object* v___x_3264_; lean_object* v___x_3265_; lean_object* v_val_3266_; lean_object* v_fst_3267_; lean_object* v_snd_3268_; lean_object* v___x_3269_; lean_object* v___x_3270_; 
lean_inc_ref(v_c_3251_);
lean_inc(v_idx_3250_);
v___x_3262_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3262_, 0, v_idx_3250_);
lean_ctor_set(v___x_3262_, 1, v_c_3251_);
v___x_3263_ = lean_mk_empty_array_with_capacity(v___x_3252_);
lean_inc_ref(v___x_3263_);
v___x_3264_ = lean_array_push(v___x_3263_, v___x_3262_);
v___x_3265_ = lean_array_push(v___x_3263_, v___x_3264_);
v_val_3266_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(v_sorted_3243_, v_hash_3249_, v_idx_3253_, v___x_3265_);
v_fst_3267_ = lean_ctor_get(v_val_3266_, 0);
lean_inc(v_fst_3267_);
v_snd_3268_ = lean_ctor_get(v_val_3266_, 1);
lean_inc(v_snd_3268_);
lean_dec_ref(v_val_3266_);
v___x_3269_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_resolve_3241_);
v___x_3270_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___redArg(v_resolve_3241_, v_fst_3267_, v___x_3269_, v_s_3245_);
lean_dec(v_fst_3267_);
v_idx_3244_ = v_snd_3268_;
v_s_3245_ = v___x_3270_;
goto _start;
}
}
}
}
}
static lean_object* _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg___closed__0(void){
_start:
{
lean_object* v___x_3272_; lean_object* v___x_3273_; 
v___x_3272_ = ((lean_object*)(l_Lean_instInhabitedImportedTree___redArg___closed__0));
v___x_3273_ = lean_array_get_size(v___x_3272_);
return v___x_3273_;
}
}
static uint8_t _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg___closed__1(void){
_start:
{
lean_object* v___x_3274_; lean_object* v___x_3275_; uint8_t v___x_3276_; 
v___x_3274_ = lean_unsigned_to_nat(0u);
v___x_3275_ = lean_obj_once(&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg___closed__0, &l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg___closed__0_once, _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg___closed__0);
v___x_3276_ = lean_nat_dec_eq(v___x_3275_, v___x_3274_);
return v___x_3276_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg(lean_object* v_resolve_3277_, lean_object* v_cands_3278_){
_start:
{
lean_object* v___x_3279_; lean_object* v___x_3280_; lean_object* v___y_3282_; lean_object* v___y_3283_; lean_object* v___y_3284_; lean_object* v___y_3285_; lean_object* v___y_3289_; lean_object* v___y_3290_; lean_object* v___y_3291_; lean_object* v___y_3292_; size_t v_sz_3294_; size_t v___x_3295_; lean_object* v___x_3296_; lean_object* v___y_3298_; uint8_t v___x_3307_; 
v___x_3279_ = lean_unsigned_to_nat(0u);
v___x_3280_ = ((lean_object*)(l_Lean_instInhabitedImportedTree___redArg___closed__0));
v_sz_3294_ = lean_array_size(v_cands_3278_);
v___x_3295_ = ((size_t)0ULL);
v___x_3296_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg(v_cands_3278_, v_sz_3294_, v___x_3295_, v___x_3279_);
v___x_3307_ = lean_uint8_once(&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg___closed__1, &l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg___closed__1_once, _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg___closed__1);
if (v___x_3307_ == 0)
{
lean_object* v___x_3308_; uint8_t v___x_3309_; 
v___x_3308_ = lean_unsigned_to_nat(64u);
v___x_3309_ = lean_nat_dec_lt(v___x_3296_, v___x_3308_);
if (v___x_3309_ == 0)
{
lean_object* v___x_3310_; lean_object* v___x_3311_; lean_object* v___x_3312_; lean_object* v___x_3313_; lean_object* v___x_3314_; lean_object* v___x_3315_; 
v___x_3310_ = lean_unsigned_to_nat(1u);
v___x_3311_ = lean_nat_log2(v___x_3296_);
v___x_3312_ = lean_unsigned_to_nat(3u);
v___x_3313_ = lean_nat_add(v___x_3311_, v___x_3312_);
lean_dec(v___x_3311_);
v___x_3314_ = lean_nat_shiftl(v___x_3310_, v___x_3313_);
lean_dec(v___x_3313_);
v___x_3315_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks___redArg(v_cands_3278_, v___x_3280_, v___x_3314_);
lean_dec(v___x_3314_);
v___y_3298_ = v___x_3315_;
goto v___jp_3297_;
}
else
{
lean_object* v___x_3316_; 
v___x_3316_ = l_ByteArray_empty;
v___y_3298_ = v___x_3316_;
goto v___jp_3297_;
}
}
else
{
lean_object* v___x_3317_; 
v___x_3317_ = l_ByteArray_empty;
v___y_3298_ = v___x_3317_;
goto v___jp_3297_;
}
v___jp_3281_:
{
lean_object* v___x_3286_; lean_object* v___x_3287_; 
v___x_3286_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(v___y_3282_, v___y_3283_, v___y_3284_, v___y_3285_);
lean_dec(v___y_3285_);
lean_dec(v___y_3282_);
v___x_3287_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg(v_resolve_3277_, v_cands_3278_, v___x_3286_, v___x_3279_, v___x_3280_);
lean_dec_ref(v___x_3286_);
return v___x_3287_;
}
v___jp_3288_:
{
uint8_t v___x_3293_; 
v___x_3293_ = lean_nat_dec_le(v___y_3292_, v___y_3290_);
if (v___x_3293_ == 0)
{
lean_dec(v___y_3290_);
lean_inc(v___y_3292_);
v___y_3282_ = v___y_3289_;
v___y_3283_ = v___y_3291_;
v___y_3284_ = v___y_3292_;
v___y_3285_ = v___y_3292_;
goto v___jp_3281_;
}
else
{
v___y_3282_ = v___y_3289_;
v___y_3283_ = v___y_3291_;
v___y_3284_ = v___y_3292_;
v___y_3285_ = v___y_3290_;
goto v___jp_3281_;
}
}
v___jp_3297_:
{
lean_object* v___x_3299_; lean_object* v___x_3300_; lean_object* v___x_3301_; uint8_t v___x_3302_; 
v___x_3299_ = lean_mk_empty_array_with_capacity(v___x_3296_);
lean_dec(v___x_3296_);
v___x_3300_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg(v_cands_3278_, v___y_3298_, v_cands_3278_, v_sz_3294_, v___x_3295_, v___x_3299_);
lean_dec_ref(v___y_3298_);
v___x_3301_ = lean_array_get_size(v___x_3300_);
v___x_3302_ = lean_nat_dec_eq(v___x_3301_, v___x_3279_);
if (v___x_3302_ == 0)
{
lean_object* v___x_3303_; lean_object* v___x_3304_; uint8_t v___x_3305_; 
v___x_3303_ = lean_unsigned_to_nat(1u);
v___x_3304_ = lean_nat_sub(v___x_3301_, v___x_3303_);
v___x_3305_ = lean_nat_dec_le(v___x_3279_, v___x_3304_);
if (v___x_3305_ == 0)
{
lean_inc(v___x_3304_);
v___y_3289_ = v___x_3301_;
v___y_3290_ = v___x_3304_;
v___y_3291_ = v___x_3300_;
v___y_3292_ = v___x_3304_;
goto v___jp_3288_;
}
else
{
v___y_3289_ = v___x_3301_;
v___y_3290_ = v___x_3304_;
v___y_3291_ = v___x_3300_;
v___y_3292_ = v___x_3279_;
goto v___jp_3288_;
}
}
else
{
lean_object* v___x_3306_; 
v___x_3306_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg(v_resolve_3277_, v_cands_3278_, v___x_3300_, v___x_3279_, v___x_3280_);
lean_dec_ref(v___x_3300_);
return v___x_3306_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg___lam__0(lean_object* v_resolve_3318_, lean_object* v_cands_3319_, lean_object* v_x_3320_){
_start:
{
lean_object* v___x_3321_; 
v___x_3321_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg(v_resolve_3318_, v_cands_3319_);
return v___x_3321_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg___boxed(lean_object* v_resolve_3322_, lean_object* v_cands_3323_, lean_object* v_sorted_3324_, lean_object* v_idx_3325_, lean_object* v_s_3326_){
_start:
{
lean_object* v_res_3327_; 
v_res_3327_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg(v_resolve_3322_, v_cands_3323_, v_sorted_3324_, v_idx_3325_, v_s_3326_);
lean_dec_ref(v_sorted_3324_);
lean_dec_ref(v_cands_3323_);
return v_res_3327_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___redArg___boxed(lean_object* v_resolve_3328_, lean_object* v_groups_3329_, lean_object* v_k_3330_, lean_object* v_s_3331_){
_start:
{
lean_object* v_res_3332_; 
v_res_3332_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___redArg(v_resolve_3328_, v_groups_3329_, v_k_3330_, v_s_3331_);
lean_dec_ref(v_groups_3329_);
return v_res_3332_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg___boxed(lean_object* v_resolve_3333_, lean_object* v_cands_3334_){
_start:
{
lean_object* v_res_3335_; 
v_res_3335_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg(v_resolve_3333_, v_cands_3334_);
lean_dec_ref(v_cands_3334_);
return v_res_3335_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy(lean_object* v_00_u03b1_3336_, lean_object* v_resolve_3337_, lean_object* v_cands_3338_){
_start:
{
lean_object* v___x_3339_; 
v___x_3339_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg(v_resolve_3337_, v_cands_3338_);
return v___x_3339_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___boxed(lean_object* v_00_u03b1_3340_, lean_object* v_resolve_3341_, lean_object* v_cands_3342_){
_start:
{
lean_object* v_res_3343_; 
v_res_3343_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy(v_00_u03b1_3340_, v_resolve_3341_, v_cands_3342_);
lean_dec_ref(v_cands_3342_);
return v_res_3343_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy(lean_object* v_00_u03b1_3344_, lean_object* v_resolve_3345_, lean_object* v_key_3346_, lean_object* v_cands_3347_){
_start:
{
lean_object* v___x_3348_; 
v___x_3348_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg(v_resolve_3345_, v_key_3346_, v_cands_3347_);
return v___x_3348_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0(lean_object* v_00_u03b1_3349_, lean_object* v_resolve_3350_, lean_object* v_cands_3351_, lean_object* v_sorted_3352_, lean_object* v_idx_3353_, lean_object* v_s_3354_){
_start:
{
lean_object* v___x_3355_; 
v___x_3355_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg(v_resolve_3350_, v_cands_3351_, v_sorted_3352_, v_idx_3353_, v_s_3354_);
return v___x_3355_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___boxed(lean_object* v_00_u03b1_3356_, lean_object* v_resolve_3357_, lean_object* v_cands_3358_, lean_object* v_sorted_3359_, lean_object* v_idx_3360_, lean_object* v_s_3361_){
_start:
{
lean_object* v_res_3362_; 
v_res_3362_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0(v_00_u03b1_3356_, v_resolve_3357_, v_cands_3358_, v_sorted_3359_, v_idx_3360_, v_s_3361_);
lean_dec_ref(v_sorted_3359_);
lean_dec_ref(v_cands_3358_);
return v_res_3362_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0(lean_object* v_00_u03b1_3363_, lean_object* v_resolve_3364_, lean_object* v_cands_3365_, lean_object* v_groups_3366_, lean_object* v_hgroups_3367_, lean_object* v_k_3368_, lean_object* v_s_3369_){
_start:
{
lean_object* v___x_3370_; 
v___x_3370_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___redArg(v_resolve_3364_, v_groups_3366_, v_k_3368_, v_s_3369_);
return v___x_3370_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___boxed(lean_object* v_00_u03b1_3371_, lean_object* v_resolve_3372_, lean_object* v_cands_3373_, lean_object* v_groups_3374_, lean_object* v_hgroups_3375_, lean_object* v_k_3376_, lean_object* v_s_3377_){
_start:
{
lean_object* v_res_3378_; 
v_res_3378_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0(v_00_u03b1_3371_, v_resolve_3372_, v_cands_3373_, v_groups_3374_, v_hgroups_3375_, v_k_3376_, v_s_3377_);
lean_dec_ref(v_groups_3374_);
lean_dec_ref(v_cands_3373_);
return v_res_3378_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_mergeModuleTreesLazy___redArg(lean_object* v_trees_3379_, lean_object* v_resolve_3380_){
_start:
{
lean_object* v___x_3381_; lean_object* v___x_3382_; lean_object* v___x_3383_; lean_object* v___x_3384_; 
v___x_3381_ = lean_box(0);
v___x_3382_ = lean_box(0);
v___x_3383_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg(v_resolve_3380_, v___x_3382_, v_trees_3379_);
v___x_3384_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3384_, 0, v___x_3381_);
lean_ctor_set(v___x_3384_, 1, v___x_3383_);
return v___x_3384_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_mergeModuleTreesLazy(lean_object* v_00_u03b1_3385_, lean_object* v_trees_3386_, lean_object* v_resolve_3387_){
_start:
{
lean_object* v___x_3388_; 
v___x_3388_ = l_Lean_ImportedConsts_mergeModuleTreesLazy___redArg(v_trees_3386_, v_resolve_3387_);
return v___x_3388_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___redArg(lean_object* v_n_3390_, lean_object* v_f_3391_, lean_object* v_a_3392_){
_start:
{
switch(lean_obj_tag(v_a_3392_))
{
case 0:
{
lean_dec_ref(v_f_3391_);
return v_a_3392_;
}
case 1:
{
lean_object* v_key_3393_; lean_object* v_entry_x3f_3394_; lean_object* v_children_3395_; lean_object* v___x_3396_; lean_object* v___x_3397_; lean_object* v___x_3398_; 
v_key_3393_ = lean_ctor_get(v_a_3392_, 0);
v_entry_x3f_3394_ = lean_ctor_get(v_a_3392_, 1);
v_children_3395_ = lean_ctor_get(v_a_3392_, 2);
v___x_3396_ = lean_obj_once(&l_Lean_instInhabitedImportedTree___closed__0, &l_Lean_instInhabitedImportedTree___closed__0_once, _init_l_Lean_instInhabitedImportedTree___closed__0);
v___x_3397_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___redArg___closed__0));
v___x_3398_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___redArg(v___x_3396_, v_children_3395_, v___x_3397_, v_n_3390_);
if (lean_obj_tag(v___x_3398_) == 0)
{
lean_dec_ref(v_f_3391_);
return v_a_3392_;
}
else
{
lean_object* v_val_3399_; lean_object* v___x_3400_; uint8_t v___x_3401_; 
v_val_3399_ = lean_ctor_get(v___x_3398_, 0);
lean_inc(v_val_3399_);
lean_dec_ref_known(v___x_3398_, 1);
v___x_3400_ = lean_array_get_size(v_children_3395_);
v___x_3401_ = lean_nat_dec_lt(v_val_3399_, v___x_3400_);
if (v___x_3401_ == 0)
{
lean_dec(v_val_3399_);
lean_dec_ref(v_f_3391_);
return v_a_3392_;
}
else
{
lean_object* v___x_3403_; uint8_t v_isShared_3404_; uint8_t v_isSharedCheck_3413_; 
lean_inc_ref(v_children_3395_);
lean_inc(v_entry_x3f_3394_);
lean_inc(v_key_3393_);
v_isSharedCheck_3413_ = !lean_is_exclusive(v_a_3392_);
if (v_isSharedCheck_3413_ == 0)
{
lean_object* v_unused_3414_; lean_object* v_unused_3415_; lean_object* v_unused_3416_; 
v_unused_3414_ = lean_ctor_get(v_a_3392_, 2);
lean_dec(v_unused_3414_);
v_unused_3415_ = lean_ctor_get(v_a_3392_, 1);
lean_dec(v_unused_3415_);
v_unused_3416_ = lean_ctor_get(v_a_3392_, 0);
lean_dec(v_unused_3416_);
v___x_3403_ = v_a_3392_;
v_isShared_3404_ = v_isSharedCheck_3413_;
goto v_resetjp_3402_;
}
else
{
lean_dec(v_a_3392_);
v___x_3403_ = lean_box(0);
v_isShared_3404_ = v_isSharedCheck_3413_;
goto v_resetjp_3402_;
}
v_resetjp_3402_:
{
lean_object* v_v_3405_; lean_object* v___x_3406_; lean_object* v_xs_x27_3407_; lean_object* v___x_3408_; lean_object* v___x_3409_; lean_object* v___x_3411_; 
v_v_3405_ = lean_array_fget(v_children_3395_, v_val_3399_);
v___x_3406_ = lean_box(0);
v_xs_x27_3407_ = lean_array_fset(v_children_3395_, v_val_3399_, v___x_3406_);
v___x_3408_ = lean_apply_1(v_f_3391_, v_v_3405_);
v___x_3409_ = lean_array_fset(v_xs_x27_3407_, v_val_3399_, v___x_3408_);
lean_dec(v_val_3399_);
if (v_isShared_3404_ == 0)
{
lean_ctor_set(v___x_3403_, 2, v___x_3409_);
v___x_3411_ = v___x_3403_;
goto v_reusejp_3410_;
}
else
{
lean_object* v_reuseFailAlloc_3412_; 
v_reuseFailAlloc_3412_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3412_, 0, v_key_3393_);
lean_ctor_set(v_reuseFailAlloc_3412_, 1, v_entry_x3f_3394_);
lean_ctor_set(v_reuseFailAlloc_3412_, 2, v___x_3409_);
v___x_3411_ = v_reuseFailAlloc_3412_;
goto v_reusejp_3410_;
}
v_reusejp_3410_:
{
return v___x_3411_;
}
}
}
}
}
default: 
{
lean_object* v_key_3417_; lean_object* v_entry_x3f_3418_; lean_object* v_children_3419_; lean_object* v___x_3421_; uint8_t v_isShared_3422_; uint8_t v_isSharedCheck_3428_; 
v_key_3417_ = lean_ctor_get(v_a_3392_, 0);
v_entry_x3f_3418_ = lean_ctor_get(v_a_3392_, 1);
v_children_3419_ = lean_ctor_get(v_a_3392_, 2);
v_isSharedCheck_3428_ = !lean_is_exclusive(v_a_3392_);
if (v_isSharedCheck_3428_ == 0)
{
v___x_3421_ = v_a_3392_;
v_isShared_3422_ = v_isSharedCheck_3428_;
goto v_resetjp_3420_;
}
else
{
lean_inc(v_children_3419_);
lean_inc(v_entry_x3f_3418_);
lean_inc(v_key_3417_);
lean_dec(v_a_3392_);
v___x_3421_ = lean_box(0);
v_isShared_3422_ = v_isSharedCheck_3428_;
goto v_resetjp_3420_;
}
v_resetjp_3420_:
{
lean_object* v___x_3423_; lean_object* v___x_3425_; 
v___x_3423_ = lean_thunk_get_own(v_children_3419_);
lean_dec_ref(v_children_3419_);
if (v_isShared_3422_ == 0)
{
lean_ctor_set_tag(v___x_3421_, 1);
lean_ctor_set(v___x_3421_, 2, v___x_3423_);
v___x_3425_ = v___x_3421_;
goto v_reusejp_3424_;
}
else
{
lean_object* v_reuseFailAlloc_3427_; 
v_reuseFailAlloc_3427_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3427_, 0, v_key_3417_);
lean_ctor_set(v_reuseFailAlloc_3427_, 1, v_entry_x3f_3418_);
lean_ctor_set(v_reuseFailAlloc_3427_, 2, v___x_3423_);
v___x_3425_ = v_reuseFailAlloc_3427_;
goto v_reusejp_3424_;
}
v_reusejp_3424_:
{
v_a_3392_ = v___x_3425_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___redArg___boxed(lean_object* v_n_3429_, lean_object* v_f_3430_, lean_object* v_a_3431_){
_start:
{
lean_object* v_res_3432_; 
v_res_3432_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___redArg(v_n_3429_, v_f_3430_, v_a_3431_);
lean_dec(v_n_3429_);
return v_res_3432_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild(lean_object* v_00_u03b1_3433_, lean_object* v_n_3434_, lean_object* v_f_3435_, lean_object* v_a_3436_){
_start:
{
lean_object* v___x_3437_; 
v___x_3437_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___redArg(v_n_3434_, v_f_3435_, v_a_3436_);
return v___x_3437_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___boxed(lean_object* v_00_u03b1_3438_, lean_object* v_n_3439_, lean_object* v_f_3440_, lean_object* v_a_3441_){
_start:
{
lean_object* v_res_3442_; 
v_res_3442_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild(v_00_u03b1_3438_, v_n_3439_, v_f_3440_, v_a_3441_);
lean_dec(v_n_3439_);
return v_res_3442_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt___redArg(lean_object* v_t_3443_, lean_object* v_n_3444_, lean_object* v_f_3445_){
_start:
{
if (lean_obj_tag(v_n_3444_) == 0)
{
lean_object* v___x_3446_; 
v___x_3446_ = lean_apply_1(v_f_3445_, v_t_3443_);
return v___x_3446_;
}
else
{
lean_object* v_pre_3447_; lean_object* v___x_3448_; 
v_pre_3447_ = lean_ctor_get(v_n_3444_, 0);
lean_inc(v_pre_3447_);
v___x_3448_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___boxed), 4, 3);
lean_closure_set(v___x_3448_, 0, lean_box(0));
lean_closure_set(v___x_3448_, 1, v_n_3444_);
lean_closure_set(v___x_3448_, 2, v_f_3445_);
v_n_3444_ = v_pre_3447_;
v_f_3445_ = v___x_3448_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt(lean_object* v_00_u03b1_3450_, lean_object* v_t_3451_, lean_object* v_n_3452_, lean_object* v_f_3453_){
_start:
{
lean_object* v___x_3454_; 
v___x_3454_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt___redArg(v_t_3451_, v_n_3452_, v_f_3453_);
return v___x_3454_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__2(lean_object* v___f_3455_, lean_object* v_____x_3456_){
_start:
{
lean_object* v___x_3457_; lean_object* v___x_3458_; 
v___x_3457_ = lean_box(0);
v___x_3458_ = lean_apply_2(v___f_3455_, v___x_3457_, v_____x_3456_);
return v___x_3458_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4(lean_object* v_toApplicative_3459_, lean_object* v_children_3460_, lean_object* v_inst_3461_, lean_object* v___f_3462_, lean_object* v_____r_3463_, lean_object* v_s_3464_){
_start:
{
lean_object* v_toPure_3465_; lean_object* v___x_3466_; lean_object* v___x_3467_; lean_object* v___x_3468_; uint8_t v___x_3469_; 
v_toPure_3465_ = lean_ctor_get(v_toApplicative_3459_, 1);
lean_inc(v_toPure_3465_);
lean_dec_ref(v_toApplicative_3459_);
v___x_3466_ = lean_thunk_get_own(v_children_3460_);
v___x_3467_ = lean_unsigned_to_nat(0u);
v___x_3468_ = lean_array_get_size(v___x_3466_);
v___x_3469_ = lean_nat_dec_lt(v___x_3467_, v___x_3468_);
if (v___x_3469_ == 0)
{
lean_object* v___x_3470_; 
lean_dec(v___x_3466_);
lean_dec(v___f_3462_);
lean_dec_ref(v_inst_3461_);
v___x_3470_ = lean_apply_2(v_toPure_3465_, lean_box(0), v_s_3464_);
return v___x_3470_;
}
else
{
size_t v___x_3471_; size_t v___x_3472_; lean_object* v___x_3473_; 
lean_dec(v_toPure_3465_);
v___x_3471_ = ((size_t)0ULL);
v___x_3472_ = lean_usize_of_nat(v___x_3468_);
v___x_3473_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_3461_, v___f_3462_, v___x_3466_, v___x_3471_, v___x_3472_, v_s_3464_);
return v___x_3473_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4___boxed(lean_object* v_toApplicative_3474_, lean_object* v_children_3475_, lean_object* v_inst_3476_, lean_object* v___f_3477_, lean_object* v_____r_3478_, lean_object* v_s_3479_){
_start:
{
lean_object* v_res_3480_; 
v_res_3480_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4(v_toApplicative_3474_, v_children_3475_, v_inst_3476_, v___f_3477_, v_____r_3478_, v_s_3479_);
lean_dec_ref(v_children_3475_);
return v_res_3480_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__1(lean_object* v_toApplicative_3481_, lean_object* v_children_3482_, lean_object* v_inst_3483_, lean_object* v___f_3484_, lean_object* v_____r_3485_, lean_object* v_s_3486_){
_start:
{
lean_object* v_toPure_3487_; lean_object* v___x_3488_; lean_object* v___x_3489_; uint8_t v___x_3490_; 
v_toPure_3487_ = lean_ctor_get(v_toApplicative_3481_, 1);
lean_inc(v_toPure_3487_);
lean_dec_ref(v_toApplicative_3481_);
v___x_3488_ = lean_unsigned_to_nat(0u);
v___x_3489_ = lean_array_get_size(v_children_3482_);
v___x_3490_ = lean_nat_dec_lt(v___x_3488_, v___x_3489_);
if (v___x_3490_ == 0)
{
lean_object* v___x_3491_; 
lean_dec(v___f_3484_);
lean_dec_ref(v_inst_3483_);
lean_dec_ref(v_children_3482_);
v___x_3491_ = lean_apply_2(v_toPure_3487_, lean_box(0), v_s_3486_);
return v___x_3491_;
}
else
{
size_t v___x_3492_; size_t v___x_3493_; lean_object* v___x_3494_; 
lean_dec(v_toPure_3487_);
v___x_3492_ = ((size_t)0ULL);
v___x_3493_ = lean_usize_of_nat(v___x_3489_);
v___x_3494_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_3483_, v___f_3484_, v_children_3482_, v___x_3492_, v___x_3493_, v_s_3486_);
return v___x_3494_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg(lean_object* v_inst_3495_, lean_object* v_t_3496_, lean_object* v_f_3497_, lean_object* v_init_3498_){
_start:
{
switch(lean_obj_tag(v_t_3496_))
{
case 0:
{
lean_object* v_tree_3499_; lean_object* v___x_3500_; 
v_tree_3499_ = lean_ctor_get(v_t_3496_, 1);
lean_inc_ref(v_tree_3499_);
lean_dec_ref_known(v_t_3496_, 2);
v___x_3500_ = l_Lean_ConstTrie_foldlM___redArg(v_inst_3495_, v_tree_3499_, v_f_3497_, v_init_3498_);
return v___x_3500_;
}
case 1:
{
lean_object* v_toApplicative_3501_; lean_object* v_toBind_3502_; lean_object* v_key_3503_; lean_object* v_entry_x3f_3504_; lean_object* v_children_3505_; lean_object* v___f_3506_; lean_object* v___f_3507_; 
v_toApplicative_3501_ = lean_ctor_get(v_inst_3495_, 0);
lean_inc_ref_n(v_toApplicative_3501_, 2);
v_toBind_3502_ = lean_ctor_get(v_inst_3495_, 1);
v_key_3503_ = lean_ctor_get(v_t_3496_, 0);
lean_inc(v_key_3503_);
v_entry_x3f_3504_ = lean_ctor_get(v_t_3496_, 1);
lean_inc(v_entry_x3f_3504_);
v_children_3505_ = lean_ctor_get(v_t_3496_, 2);
lean_inc_ref_n(v_children_3505_, 2);
lean_dec_ref_known(v_t_3496_, 3);
lean_inc(v_f_3497_);
lean_inc_ref_n(v_inst_3495_, 2);
v___f_3506_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__0), 4, 2);
lean_closure_set(v___f_3506_, 0, v_inst_3495_);
lean_closure_set(v___f_3506_, 1, v_f_3497_);
lean_inc_ref(v___f_3506_);
v___f_3507_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__1), 6, 4);
lean_closure_set(v___f_3507_, 0, v_toApplicative_3501_);
lean_closure_set(v___f_3507_, 1, v_children_3505_);
lean_closure_set(v___f_3507_, 2, v_inst_3495_);
lean_closure_set(v___f_3507_, 3, v___f_3506_);
if (lean_obj_tag(v_entry_x3f_3504_) == 1)
{
lean_object* v_val_3508_; lean_object* v_fst_3509_; lean_object* v___f_3510_; lean_object* v___x_3511_; lean_object* v___x_3512_; 
lean_inc(v_toBind_3502_);
lean_dec_ref(v___f_3506_);
lean_dec_ref(v_children_3505_);
lean_dec_ref(v_toApplicative_3501_);
lean_dec_ref(v_inst_3495_);
v_val_3508_ = lean_ctor_get(v_entry_x3f_3504_, 0);
lean_inc(v_val_3508_);
lean_dec_ref_known(v_entry_x3f_3504_, 1);
v_fst_3509_ = lean_ctor_get(v_val_3508_, 0);
lean_inc(v_fst_3509_);
lean_dec(v_val_3508_);
v___f_3510_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__2), 2, 1);
lean_closure_set(v___f_3510_, 0, v___f_3507_);
v___x_3511_ = lean_apply_3(v_f_3497_, v_init_3498_, v_key_3503_, v_fst_3509_);
v___x_3512_ = lean_apply_4(v_toBind_3502_, lean_box(0), lean_box(0), v___x_3511_, v___f_3510_);
return v___x_3512_;
}
else
{
lean_object* v___x_3513_; lean_object* v___x_3514_; 
lean_dec_ref(v___f_3507_);
lean_dec(v_entry_x3f_3504_);
lean_dec(v_key_3503_);
lean_dec(v_f_3497_);
v___x_3513_ = lean_box(0);
v___x_3514_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__1(v_toApplicative_3501_, v_children_3505_, v_inst_3495_, v___f_3506_, v___x_3513_, v_init_3498_);
return v___x_3514_;
}
}
default: 
{
lean_object* v_toApplicative_3515_; lean_object* v_toBind_3516_; lean_object* v_key_3517_; lean_object* v_entry_x3f_3518_; lean_object* v_children_3519_; lean_object* v___f_3520_; lean_object* v___f_3521_; 
v_toApplicative_3515_ = lean_ctor_get(v_inst_3495_, 0);
lean_inc_ref_n(v_toApplicative_3515_, 2);
v_toBind_3516_ = lean_ctor_get(v_inst_3495_, 1);
v_key_3517_ = lean_ctor_get(v_t_3496_, 0);
lean_inc(v_key_3517_);
v_entry_x3f_3518_ = lean_ctor_get(v_t_3496_, 1);
lean_inc(v_entry_x3f_3518_);
v_children_3519_ = lean_ctor_get(v_t_3496_, 2);
lean_inc_ref_n(v_children_3519_, 2);
lean_dec_ref_known(v_t_3496_, 3);
lean_inc(v_f_3497_);
lean_inc_ref_n(v_inst_3495_, 2);
v___f_3520_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__0), 4, 2);
lean_closure_set(v___f_3520_, 0, v_inst_3495_);
lean_closure_set(v___f_3520_, 1, v_f_3497_);
lean_inc_ref(v___f_3520_);
v___f_3521_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4___boxed), 6, 4);
lean_closure_set(v___f_3521_, 0, v_toApplicative_3515_);
lean_closure_set(v___f_3521_, 1, v_children_3519_);
lean_closure_set(v___f_3521_, 2, v_inst_3495_);
lean_closure_set(v___f_3521_, 3, v___f_3520_);
if (lean_obj_tag(v_entry_x3f_3518_) == 1)
{
lean_object* v_val_3522_; lean_object* v_fst_3523_; lean_object* v___f_3524_; lean_object* v___x_3525_; lean_object* v___x_3526_; 
lean_inc(v_toBind_3516_);
lean_dec_ref(v___f_3520_);
lean_dec_ref(v_children_3519_);
lean_dec_ref(v_toApplicative_3515_);
lean_dec_ref(v_inst_3495_);
v_val_3522_ = lean_ctor_get(v_entry_x3f_3518_, 0);
lean_inc(v_val_3522_);
lean_dec_ref_known(v_entry_x3f_3518_, 1);
v_fst_3523_ = lean_ctor_get(v_val_3522_, 0);
lean_inc(v_fst_3523_);
lean_dec(v_val_3522_);
v___f_3524_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__2), 2, 1);
lean_closure_set(v___f_3524_, 0, v___f_3521_);
v___x_3525_ = lean_apply_3(v_f_3497_, v_init_3498_, v_key_3517_, v_fst_3523_);
v___x_3526_ = lean_apply_4(v_toBind_3516_, lean_box(0), lean_box(0), v___x_3525_, v___f_3524_);
return v___x_3526_;
}
else
{
lean_object* v___x_3527_; lean_object* v___x_3528_; 
lean_dec_ref(v___f_3521_);
lean_dec(v_entry_x3f_3518_);
lean_dec(v_key_3517_);
lean_dec(v_f_3497_);
v___x_3527_ = lean_box(0);
v___x_3528_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4(v_toApplicative_3515_, v_children_3519_, v_inst_3495_, v___f_3520_, v___x_3527_, v_init_3498_);
lean_dec_ref(v_children_3519_);
return v___x_3528_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__0(lean_object* v_inst_3529_, lean_object* v_f_3530_, lean_object* v_s_3531_, lean_object* v_c_3532_){
_start:
{
lean_object* v___x_3533_; 
v___x_3533_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg(v_inst_3529_, v_c_3532_, v_f_3530_, v_s_3531_);
return v___x_3533_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM(lean_object* v_m_3534_, lean_object* v_00_u03b1_3535_, lean_object* v_00_u03c3_3536_, lean_object* v_inst_3537_, lean_object* v_t_3538_, lean_object* v_f_3539_, lean_object* v_init_3540_){
_start:
{
lean_object* v___x_3541_; 
v___x_3541_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg(v_inst_3537_, v_t_3538_, v_f_3539_, v_init_3540_);
return v___x_3541_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg___lam__0(lean_object* v_modIdx_3542_, lean_object* v_f_3543_, lean_object* v_s_3544_, lean_object* v_n_3545_, lean_object* v_v_3546_){
_start:
{
lean_object* v___x_3547_; lean_object* v___x_3548_; 
v___x_3547_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3547_, 0, v_v_3546_);
lean_ctor_set(v___x_3547_, 1, v_modIdx_3542_);
v___x_3548_ = lean_apply_3(v_f_3543_, v_s_3544_, v_n_3545_, v___x_3547_);
return v___x_3548_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg(lean_object* v_inst_3549_, lean_object* v_t_3550_, lean_object* v_f_3551_, lean_object* v_init_3552_){
_start:
{
switch(lean_obj_tag(v_t_3550_))
{
case 0:
{
lean_object* v_modIdx_3553_; lean_object* v_tree_3554_; lean_object* v___f_3555_; lean_object* v___x_3556_; 
v_modIdx_3553_ = lean_ctor_get(v_t_3550_, 0);
lean_inc(v_modIdx_3553_);
v_tree_3554_ = lean_ctor_get(v_t_3550_, 1);
lean_inc_ref(v_tree_3554_);
lean_dec_ref_known(v_t_3550_, 2);
v___f_3555_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg___lam__0), 5, 2);
lean_closure_set(v___f_3555_, 0, v_modIdx_3553_);
lean_closure_set(v___f_3555_, 1, v_f_3551_);
v___x_3556_ = l_Lean_ConstTrie_foldlM___redArg(v_inst_3549_, v_tree_3554_, v___f_3555_, v_init_3552_);
return v___x_3556_;
}
case 1:
{
lean_object* v_toApplicative_3557_; lean_object* v_toBind_3558_; lean_object* v_key_3559_; lean_object* v_entry_x3f_3560_; lean_object* v_children_3561_; lean_object* v___f_3562_; lean_object* v___f_3563_; 
v_toApplicative_3557_ = lean_ctor_get(v_inst_3549_, 0);
lean_inc_ref_n(v_toApplicative_3557_, 2);
v_toBind_3558_ = lean_ctor_get(v_inst_3549_, 1);
v_key_3559_ = lean_ctor_get(v_t_3550_, 0);
lean_inc(v_key_3559_);
v_entry_x3f_3560_ = lean_ctor_get(v_t_3550_, 1);
lean_inc(v_entry_x3f_3560_);
v_children_3561_ = lean_ctor_get(v_t_3550_, 2);
lean_inc_ref_n(v_children_3561_, 2);
lean_dec_ref_known(v_t_3550_, 3);
lean_inc(v_f_3551_);
lean_inc_ref_n(v_inst_3549_, 2);
v___f_3562_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg___lam__1), 4, 2);
lean_closure_set(v___f_3562_, 0, v_inst_3549_);
lean_closure_set(v___f_3562_, 1, v_f_3551_);
lean_inc_ref(v___f_3562_);
v___f_3563_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__1), 6, 4);
lean_closure_set(v___f_3563_, 0, v_toApplicative_3557_);
lean_closure_set(v___f_3563_, 1, v_children_3561_);
lean_closure_set(v___f_3563_, 2, v_inst_3549_);
lean_closure_set(v___f_3563_, 3, v___f_3562_);
if (lean_obj_tag(v_entry_x3f_3560_) == 1)
{
lean_object* v_val_3564_; lean_object* v___f_3565_; lean_object* v___x_3566_; lean_object* v___x_3567_; 
lean_inc(v_toBind_3558_);
lean_dec_ref(v___f_3562_);
lean_dec_ref(v_children_3561_);
lean_dec_ref(v_toApplicative_3557_);
lean_dec_ref(v_inst_3549_);
v_val_3564_ = lean_ctor_get(v_entry_x3f_3560_, 0);
lean_inc(v_val_3564_);
lean_dec_ref_known(v_entry_x3f_3560_, 1);
v___f_3565_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__2), 2, 1);
lean_closure_set(v___f_3565_, 0, v___f_3563_);
v___x_3566_ = lean_apply_3(v_f_3551_, v_init_3552_, v_key_3559_, v_val_3564_);
v___x_3567_ = lean_apply_4(v_toBind_3558_, lean_box(0), lean_box(0), v___x_3566_, v___f_3565_);
return v___x_3567_;
}
else
{
lean_object* v___x_3568_; lean_object* v___x_3569_; 
lean_dec_ref(v___f_3563_);
lean_dec(v_entry_x3f_3560_);
lean_dec(v_key_3559_);
lean_dec(v_f_3551_);
v___x_3568_ = lean_box(0);
v___x_3569_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__1(v_toApplicative_3557_, v_children_3561_, v_inst_3549_, v___f_3562_, v___x_3568_, v_init_3552_);
return v___x_3569_;
}
}
default: 
{
lean_object* v_toApplicative_3570_; lean_object* v_toBind_3571_; lean_object* v_key_3572_; lean_object* v_entry_x3f_3573_; lean_object* v_children_3574_; lean_object* v___f_3575_; lean_object* v___f_3576_; 
v_toApplicative_3570_ = lean_ctor_get(v_inst_3549_, 0);
lean_inc_ref_n(v_toApplicative_3570_, 2);
v_toBind_3571_ = lean_ctor_get(v_inst_3549_, 1);
v_key_3572_ = lean_ctor_get(v_t_3550_, 0);
lean_inc(v_key_3572_);
v_entry_x3f_3573_ = lean_ctor_get(v_t_3550_, 1);
lean_inc(v_entry_x3f_3573_);
v_children_3574_ = lean_ctor_get(v_t_3550_, 2);
lean_inc_ref_n(v_children_3574_, 2);
lean_dec_ref_known(v_t_3550_, 3);
lean_inc(v_f_3551_);
lean_inc_ref_n(v_inst_3549_, 2);
v___f_3575_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg___lam__1), 4, 2);
lean_closure_set(v___f_3575_, 0, v_inst_3549_);
lean_closure_set(v___f_3575_, 1, v_f_3551_);
lean_inc_ref(v___f_3575_);
v___f_3576_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4___boxed), 6, 4);
lean_closure_set(v___f_3576_, 0, v_toApplicative_3570_);
lean_closure_set(v___f_3576_, 1, v_children_3574_);
lean_closure_set(v___f_3576_, 2, v_inst_3549_);
lean_closure_set(v___f_3576_, 3, v___f_3575_);
if (lean_obj_tag(v_entry_x3f_3573_) == 1)
{
lean_object* v_val_3577_; lean_object* v___f_3578_; lean_object* v___x_3579_; lean_object* v___x_3580_; 
lean_inc(v_toBind_3571_);
lean_dec_ref(v___f_3575_);
lean_dec_ref(v_children_3574_);
lean_dec_ref(v_toApplicative_3570_);
lean_dec_ref(v_inst_3549_);
v_val_3577_ = lean_ctor_get(v_entry_x3f_3573_, 0);
lean_inc(v_val_3577_);
lean_dec_ref_known(v_entry_x3f_3573_, 1);
v___f_3578_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__2), 2, 1);
lean_closure_set(v___f_3578_, 0, v___f_3576_);
v___x_3579_ = lean_apply_3(v_f_3551_, v_init_3552_, v_key_3572_, v_val_3577_);
v___x_3580_ = lean_apply_4(v_toBind_3571_, lean_box(0), lean_box(0), v___x_3579_, v___f_3578_);
return v___x_3580_;
}
else
{
lean_object* v___x_3581_; lean_object* v___x_3582_; 
lean_dec_ref(v___f_3576_);
lean_dec(v_entry_x3f_3573_);
lean_dec(v_key_3572_);
lean_dec(v_f_3551_);
v___x_3581_ = lean_box(0);
v___x_3582_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4(v_toApplicative_3570_, v_children_3574_, v_inst_3549_, v___f_3575_, v___x_3581_, v_init_3552_);
lean_dec_ref(v_children_3574_);
return v___x_3582_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg___lam__1(lean_object* v_inst_3583_, lean_object* v_f_3584_, lean_object* v_s_3585_, lean_object* v_c_3586_){
_start:
{
lean_object* v___x_3587_; 
v___x_3587_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg(v_inst_3583_, v_c_3586_, v_f_3584_, v_s_3585_);
return v___x_3587_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM(lean_object* v_m_3588_, lean_object* v_00_u03b1_3589_, lean_object* v_00_u03c3_3590_, lean_object* v_inst_3591_, lean_object* v_t_3592_, lean_object* v_f_3593_, lean_object* v_init_3594_){
_start:
{
lean_object* v___x_3595_; 
v___x_3595_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg(v_inst_3591_, v_t_3592_, v_f_3593_, v_init_3594_);
return v___x_3595_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_modifyAt___redArg(lean_object* v_t_3596_, lean_object* v_n_3597_, lean_object* v_f_3598_){
_start:
{
lean_object* v_tree_3599_; lean_object* v___x_3601_; uint8_t v_isShared_3602_; uint8_t v_isSharedCheck_3608_; 
v_tree_3599_ = lean_ctor_get(v_t_3596_, 1);
v_isSharedCheck_3608_ = !lean_is_exclusive(v_t_3596_);
if (v_isSharedCheck_3608_ == 0)
{
lean_object* v_unused_3609_; 
v_unused_3609_ = lean_ctor_get(v_t_3596_, 0);
lean_dec(v_unused_3609_);
v___x_3601_ = v_t_3596_;
v_isShared_3602_ = v_isSharedCheck_3608_;
goto v_resetjp_3600_;
}
else
{
lean_inc(v_tree_3599_);
lean_dec(v_t_3596_);
v___x_3601_ = lean_box(0);
v_isShared_3602_ = v_isSharedCheck_3608_;
goto v_resetjp_3600_;
}
v_resetjp_3600_:
{
lean_object* v___x_3603_; lean_object* v___x_3604_; lean_object* v___x_3606_; 
v___x_3603_ = lean_box(0);
v___x_3604_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt___redArg(v_tree_3599_, v_n_3597_, v_f_3598_);
if (v_isShared_3602_ == 0)
{
lean_ctor_set(v___x_3601_, 1, v___x_3604_);
lean_ctor_set(v___x_3601_, 0, v___x_3603_);
v___x_3606_ = v___x_3601_;
goto v_reusejp_3605_;
}
else
{
lean_object* v_reuseFailAlloc_3607_; 
v_reuseFailAlloc_3607_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3607_, 0, v___x_3603_);
lean_ctor_set(v_reuseFailAlloc_3607_, 1, v___x_3604_);
v___x_3606_ = v_reuseFailAlloc_3607_;
goto v_reusejp_3605_;
}
v_reusejp_3605_:
{
return v___x_3606_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_modifyAt(lean_object* v_00_u03b1_3610_, lean_object* v_t_3611_, lean_object* v_n_3612_, lean_object* v_f_3613_){
_start:
{
lean_object* v___x_3614_; 
v___x_3614_ = l_Lean_ImportedConsts_modifyAt___redArg(v_t_3611_, v_n_3612_, v_f_3613_);
return v___x_3614_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___redArg(lean_object* v_inst_3615_, lean_object* v_t_3616_, lean_object* v_f_3617_, lean_object* v_init_3618_){
_start:
{
lean_object* v_tree_3619_; lean_object* v___x_3620_; 
v_tree_3619_ = lean_ctor_get(v_t_3616_, 1);
lean_inc_ref(v_tree_3619_);
lean_dec_ref(v_t_3616_);
v___x_3620_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg(v_inst_3615_, v_tree_3619_, v_f_3617_, v_init_3618_);
return v___x_3620_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM(lean_object* v_m_3621_, lean_object* v_00_u03b1_3622_, lean_object* v_00_u03c3_3623_, lean_object* v_inst_3624_, lean_object* v_t_3625_, lean_object* v_f_3626_, lean_object* v_init_3627_){
_start:
{
lean_object* v___x_3628_; 
v___x_3628_ = l_Lean_ImportedConsts_foldlM___redArg(v_inst_3624_, v_t_3625_, v_f_3626_, v_init_3627_);
return v___x_3628_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___redArg(lean_object* v_t_3629_, lean_object* v_f_3630_, lean_object* v_init_3631_){
_start:
{
switch(lean_obj_tag(v_t_3629_))
{
case 0:
{
lean_object* v_key_3632_; lean_object* v_val_3633_; lean_object* v___x_3634_; 
v_key_3632_ = lean_ctor_get(v_t_3629_, 0);
lean_inc(v_key_3632_);
v_val_3633_ = lean_ctor_get(v_t_3629_, 1);
lean_inc(v_val_3633_);
lean_dec_ref_known(v_t_3629_, 2);
v___x_3634_ = lean_apply_3(v_f_3630_, v_init_3631_, v_key_3632_, v_val_3633_);
return v___x_3634_;
}
case 1:
{
lean_object* v_children_3635_; lean_object* v___x_3636_; lean_object* v___x_3637_; uint8_t v___x_3638_; 
v_children_3635_ = lean_ctor_get(v_t_3629_, 1);
lean_inc_ref(v_children_3635_);
lean_dec_ref_known(v_t_3629_, 2);
v___x_3636_ = lean_unsigned_to_nat(0u);
v___x_3637_ = lean_array_get_size(v_children_3635_);
v___x_3638_ = lean_nat_dec_lt(v___x_3636_, v___x_3637_);
if (v___x_3638_ == 0)
{
lean_dec_ref(v_children_3635_);
lean_dec(v_f_3630_);
return v_init_3631_;
}
else
{
size_t v___x_3639_; size_t v___x_3640_; lean_object* v___x_3641_; 
v___x_3639_ = ((size_t)0ULL);
v___x_3640_ = lean_usize_of_nat(v___x_3637_);
v___x_3641_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg(v_f_3630_, v_children_3635_, v___x_3639_, v___x_3640_, v_init_3631_);
lean_dec_ref(v_children_3635_);
return v___x_3641_;
}
}
default: 
{
lean_object* v_key_3642_; lean_object* v_val_3643_; lean_object* v_children_3644_; lean_object* v___x_3645_; lean_object* v___x_3646_; lean_object* v___x_3647_; uint8_t v___x_3648_; 
v_key_3642_ = lean_ctor_get(v_t_3629_, 0);
lean_inc(v_key_3642_);
v_val_3643_ = lean_ctor_get(v_t_3629_, 1);
lean_inc(v_val_3643_);
v_children_3644_ = lean_ctor_get(v_t_3629_, 2);
lean_inc_ref(v_children_3644_);
lean_dec_ref_known(v_t_3629_, 3);
lean_inc(v_f_3630_);
v___x_3645_ = lean_apply_3(v_f_3630_, v_init_3631_, v_key_3642_, v_val_3643_);
v___x_3646_ = lean_unsigned_to_nat(0u);
v___x_3647_ = lean_array_get_size(v_children_3644_);
v___x_3648_ = lean_nat_dec_lt(v___x_3646_, v___x_3647_);
if (v___x_3648_ == 0)
{
lean_dec_ref(v_children_3644_);
lean_dec(v_f_3630_);
return v___x_3645_;
}
else
{
size_t v___x_3649_; size_t v___x_3650_; lean_object* v___x_3651_; 
v___x_3649_ = ((size_t)0ULL);
v___x_3650_ = lean_usize_of_nat(v___x_3647_);
v___x_3651_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg(v_f_3630_, v_children_3644_, v___x_3649_, v___x_3650_, v___x_3645_);
lean_dec_ref(v_children_3644_);
return v___x_3651_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_f_3652_, lean_object* v_as_3653_, size_t v_i_3654_, size_t v_stop_3655_, lean_object* v_b_3656_){
_start:
{
uint8_t v___x_3657_; 
v___x_3657_ = lean_usize_dec_eq(v_i_3654_, v_stop_3655_);
if (v___x_3657_ == 0)
{
lean_object* v___x_3658_; lean_object* v___x_3659_; size_t v___x_3660_; size_t v___x_3661_; 
v___x_3658_ = lean_array_uget_borrowed(v_as_3653_, v_i_3654_);
lean_inc(v_f_3652_);
lean_inc(v___x_3658_);
v___x_3659_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___redArg(v___x_3658_, v_f_3652_, v_b_3656_);
v___x_3660_ = ((size_t)1ULL);
v___x_3661_ = lean_usize_add(v_i_3654_, v___x_3660_);
v_i_3654_ = v___x_3661_;
v_b_3656_ = v___x_3659_;
goto _start;
}
else
{
lean_dec(v_f_3652_);
return v_b_3656_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_f_3663_, lean_object* v_as_3664_, lean_object* v_i_3665_, lean_object* v_stop_3666_, lean_object* v_b_3667_){
_start:
{
size_t v_i_boxed_3668_; size_t v_stop_boxed_3669_; lean_object* v_res_3670_; 
v_i_boxed_3668_ = lean_unbox_usize(v_i_3665_);
lean_dec(v_i_3665_);
v_stop_boxed_3669_ = lean_unbox_usize(v_stop_3666_);
lean_dec(v_stop_3666_);
v_res_3670_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg(v_f_3663_, v_as_3664_, v_i_boxed_3668_, v_stop_boxed_3669_, v_b_3667_);
lean_dec_ref(v_as_3664_);
return v_res_3670_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___redArg(lean_object* v_t_3671_, lean_object* v_f_3672_, lean_object* v_init_3673_){
_start:
{
switch(lean_obj_tag(v_t_3671_))
{
case 0:
{
lean_object* v_tree_3674_; lean_object* v___x_3675_; 
v_tree_3674_ = lean_ctor_get(v_t_3671_, 1);
lean_inc_ref(v_tree_3674_);
lean_dec_ref_known(v_t_3671_, 2);
v___x_3675_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___redArg(v_tree_3674_, v_f_3672_, v_init_3673_);
return v___x_3675_;
}
case 1:
{
lean_object* v_key_3676_; lean_object* v_entry_x3f_3677_; lean_object* v_children_3678_; lean_object* v_s_3680_; 
v_key_3676_ = lean_ctor_get(v_t_3671_, 0);
lean_inc(v_key_3676_);
v_entry_x3f_3677_ = lean_ctor_get(v_t_3671_, 1);
lean_inc(v_entry_x3f_3677_);
v_children_3678_ = lean_ctor_get(v_t_3671_, 2);
lean_inc_ref(v_children_3678_);
lean_dec_ref_known(v_t_3671_, 3);
if (lean_obj_tag(v_entry_x3f_3677_) == 1)
{
lean_object* v_val_3687_; lean_object* v_fst_3688_; lean_object* v___x_3689_; 
v_val_3687_ = lean_ctor_get(v_entry_x3f_3677_, 0);
lean_inc(v_val_3687_);
lean_dec_ref_known(v_entry_x3f_3677_, 1);
v_fst_3688_ = lean_ctor_get(v_val_3687_, 0);
lean_inc(v_fst_3688_);
lean_dec(v_val_3687_);
lean_inc(v_f_3672_);
v___x_3689_ = lean_apply_3(v_f_3672_, v_init_3673_, v_key_3676_, v_fst_3688_);
v_s_3680_ = v___x_3689_;
goto v___jp_3679_;
}
else
{
lean_dec(v_entry_x3f_3677_);
lean_dec(v_key_3676_);
v_s_3680_ = v_init_3673_;
goto v___jp_3679_;
}
v___jp_3679_:
{
lean_object* v___x_3681_; lean_object* v___x_3682_; uint8_t v___x_3683_; 
v___x_3681_ = lean_unsigned_to_nat(0u);
v___x_3682_ = lean_array_get_size(v_children_3678_);
v___x_3683_ = lean_nat_dec_lt(v___x_3681_, v___x_3682_);
if (v___x_3683_ == 0)
{
lean_dec_ref(v_children_3678_);
lean_dec(v_f_3672_);
return v_s_3680_;
}
else
{
size_t v___x_3684_; size_t v___x_3685_; lean_object* v___x_3686_; 
v___x_3684_ = ((size_t)0ULL);
v___x_3685_ = lean_usize_of_nat(v___x_3682_);
v___x_3686_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg(v_f_3672_, v_children_3678_, v___x_3684_, v___x_3685_, v_s_3680_);
lean_dec_ref(v_children_3678_);
return v___x_3686_;
}
}
}
default: 
{
lean_object* v_key_3690_; lean_object* v_entry_x3f_3691_; lean_object* v_children_3692_; lean_object* v_s_3694_; 
v_key_3690_ = lean_ctor_get(v_t_3671_, 0);
lean_inc(v_key_3690_);
v_entry_x3f_3691_ = lean_ctor_get(v_t_3671_, 1);
lean_inc(v_entry_x3f_3691_);
v_children_3692_ = lean_ctor_get(v_t_3671_, 2);
lean_inc_ref(v_children_3692_);
lean_dec_ref_known(v_t_3671_, 3);
if (lean_obj_tag(v_entry_x3f_3691_) == 1)
{
lean_object* v_val_3702_; lean_object* v_fst_3703_; lean_object* v___x_3704_; 
v_val_3702_ = lean_ctor_get(v_entry_x3f_3691_, 0);
lean_inc(v_val_3702_);
lean_dec_ref_known(v_entry_x3f_3691_, 1);
v_fst_3703_ = lean_ctor_get(v_val_3702_, 0);
lean_inc(v_fst_3703_);
lean_dec(v_val_3702_);
lean_inc(v_f_3672_);
v___x_3704_ = lean_apply_3(v_f_3672_, v_init_3673_, v_key_3690_, v_fst_3703_);
v_s_3694_ = v___x_3704_;
goto v___jp_3693_;
}
else
{
lean_dec(v_entry_x3f_3691_);
lean_dec(v_key_3690_);
v_s_3694_ = v_init_3673_;
goto v___jp_3693_;
}
v___jp_3693_:
{
lean_object* v___x_3695_; lean_object* v___x_3696_; lean_object* v___x_3697_; uint8_t v___x_3698_; 
v___x_3695_ = lean_thunk_get_own(v_children_3692_);
lean_dec_ref(v_children_3692_);
v___x_3696_ = lean_unsigned_to_nat(0u);
v___x_3697_ = lean_array_get_size(v___x_3695_);
v___x_3698_ = lean_nat_dec_lt(v___x_3696_, v___x_3697_);
if (v___x_3698_ == 0)
{
lean_dec(v___x_3695_);
lean_dec(v_f_3672_);
return v_s_3694_;
}
else
{
size_t v___x_3699_; size_t v___x_3700_; lean_object* v___x_3701_; 
v___x_3699_ = ((size_t)0ULL);
v___x_3700_ = lean_usize_of_nat(v___x_3697_);
v___x_3701_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg(v_f_3672_, v___x_3695_, v___x_3699_, v___x_3700_, v_s_3694_);
lean_dec(v___x_3695_);
return v___x_3701_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg(lean_object* v_f_3705_, lean_object* v_as_3706_, size_t v_i_3707_, size_t v_stop_3708_, lean_object* v_b_3709_){
_start:
{
uint8_t v___x_3710_; 
v___x_3710_ = lean_usize_dec_eq(v_i_3707_, v_stop_3708_);
if (v___x_3710_ == 0)
{
lean_object* v___x_3711_; lean_object* v___x_3712_; size_t v___x_3713_; size_t v___x_3714_; 
v___x_3711_ = lean_array_uget_borrowed(v_as_3706_, v_i_3707_);
lean_inc(v_f_3705_);
lean_inc(v___x_3711_);
v___x_3712_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___redArg(v___x_3711_, v_f_3705_, v_b_3709_);
v___x_3713_ = ((size_t)1ULL);
v___x_3714_ = lean_usize_add(v_i_3707_, v___x_3713_);
v_i_3707_ = v___x_3714_;
v_b_3709_ = v___x_3712_;
goto _start;
}
else
{
lean_dec(v_f_3705_);
return v_b_3709_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_f_3716_, lean_object* v_as_3717_, lean_object* v_i_3718_, lean_object* v_stop_3719_, lean_object* v_b_3720_){
_start:
{
size_t v_i_boxed_3721_; size_t v_stop_boxed_3722_; lean_object* v_res_3723_; 
v_i_boxed_3721_ = lean_unbox_usize(v_i_3718_);
lean_dec(v_i_3718_);
v_stop_boxed_3722_ = lean_unbox_usize(v_stop_3719_);
lean_dec(v_stop_3719_);
v_res_3723_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg(v_f_3716_, v_as_3717_, v_i_boxed_3721_, v_stop_boxed_3722_, v_b_3720_);
lean_dec_ref(v_as_3717_);
return v_res_3723_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(lean_object* v_t_3724_, lean_object* v_f_3725_, lean_object* v_init_3726_){
_start:
{
lean_object* v_tree_3727_; lean_object* v___x_3728_; 
v_tree_3727_ = lean_ctor_get(v_t_3724_, 1);
lean_inc_ref(v_tree_3727_);
lean_dec_ref(v_t_3724_);
v___x_3728_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___redArg(v_tree_3727_, v_f_3725_, v_init_3726_);
return v___x_3728_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldl___redArg(lean_object* v_t_3729_, lean_object* v_f_3730_, lean_object* v_init_3731_){
_start:
{
lean_object* v___x_3732_; 
v___x_3732_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(v_t_3729_, v_f_3730_, v_init_3731_);
return v___x_3732_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldl(lean_object* v_00_u03b1_3733_, lean_object* v_00_u03c3_3734_, lean_object* v_t_3735_, lean_object* v_f_3736_, lean_object* v_init_3737_){
_start:
{
lean_object* v___x_3738_; 
v___x_3738_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(v_t_3735_, v_f_3736_, v_init_3737_);
return v___x_3738_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0(lean_object* v_00_u03b1_3739_, lean_object* v_00_u03c3_3740_, lean_object* v_t_3741_, lean_object* v_f_3742_, lean_object* v_init_3743_){
_start:
{
lean_object* v___x_3744_; 
v___x_3744_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(v_t_3741_, v_f_3742_, v_init_3743_);
return v___x_3744_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0(lean_object* v_00_u03b1_3745_, lean_object* v_00_u03c3_3746_, lean_object* v_t_3747_, lean_object* v_f_3748_, lean_object* v_init_3749_){
_start:
{
lean_object* v___x_3750_; 
v___x_3750_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___redArg(v_t_3747_, v_f_3748_, v_init_3749_);
return v___x_3750_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_3751_, lean_object* v_00_u03c3_3752_, lean_object* v_t_3753_, lean_object* v_f_3754_, lean_object* v_init_3755_){
_start:
{
lean_object* v___x_3756_; 
v___x_3756_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___redArg(v_t_3753_, v_f_3754_, v_init_3755_);
return v___x_3756_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_3757_, lean_object* v_00_u03c3_3758_, lean_object* v_f_3759_, lean_object* v_as_3760_, size_t v_i_3761_, size_t v_stop_3762_, lean_object* v_b_3763_){
_start:
{
lean_object* v___x_3764_; 
v___x_3764_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg(v_f_3759_, v_as_3760_, v_i_3761_, v_stop_3762_, v_b_3763_);
return v___x_3764_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_3765_, lean_object* v_00_u03c3_3766_, lean_object* v_f_3767_, lean_object* v_as_3768_, lean_object* v_i_3769_, lean_object* v_stop_3770_, lean_object* v_b_3771_){
_start:
{
size_t v_i_boxed_3772_; size_t v_stop_boxed_3773_; lean_object* v_res_3774_; 
v_i_boxed_3772_ = lean_unbox_usize(v_i_3769_);
lean_dec(v_i_3769_);
v_stop_boxed_3773_ = lean_unbox_usize(v_stop_3770_);
lean_dec(v_stop_3770_);
v_res_3774_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2(v_00_u03b1_3765_, v_00_u03c3_3766_, v_f_3767_, v_as_3768_, v_i_boxed_3772_, v_stop_boxed_3773_, v_b_3771_);
lean_dec_ref(v_as_3768_);
return v_res_3774_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_3775_, lean_object* v_00_u03c3_3776_, lean_object* v_f_3777_, lean_object* v_as_3778_, size_t v_i_3779_, size_t v_stop_3780_, lean_object* v_b_3781_){
_start:
{
lean_object* v___x_3782_; 
v___x_3782_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg(v_f_3777_, v_as_3778_, v_i_3779_, v_stop_3780_, v_b_3781_);
return v___x_3782_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_3783_, lean_object* v_00_u03c3_3784_, lean_object* v_f_3785_, lean_object* v_as_3786_, lean_object* v_i_3787_, lean_object* v_stop_3788_, lean_object* v_b_3789_){
_start:
{
size_t v_i_boxed_3790_; size_t v_stop_boxed_3791_; lean_object* v_res_3792_; 
v_i_boxed_3790_ = lean_unbox_usize(v_i_3787_);
lean_dec(v_i_3787_);
v_stop_boxed_3791_ = lean_unbox_usize(v_stop_3788_);
lean_dec(v_stop_3788_);
v_res_3792_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_3783_, v_00_u03c3_3784_, v_f_3785_, v_as_3786_, v_i_boxed_3790_, v_stop_boxed_3791_, v_b_3789_);
lean_dec_ref(v_as_3786_);
return v_res_3792_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlEntriesM___redArg(lean_object* v_inst_3793_, lean_object* v_t_3794_, lean_object* v_f_3795_, lean_object* v_init_3796_){
_start:
{
lean_object* v_tree_3797_; lean_object* v___x_3798_; 
v_tree_3797_ = lean_ctor_get(v_t_3794_, 1);
lean_inc_ref(v_tree_3797_);
lean_dec_ref(v_t_3794_);
v___x_3798_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg(v_inst_3793_, v_tree_3797_, v_f_3795_, v_init_3796_);
return v___x_3798_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlEntriesM(lean_object* v_m_3799_, lean_object* v_00_u03b1_3800_, lean_object* v_00_u03c3_3801_, lean_object* v_inst_3802_, lean_object* v_t_3803_, lean_object* v_f_3804_, lean_object* v_init_3805_){
_start:
{
lean_object* v___x_3806_; 
v___x_3806_ = l_Lean_ImportedConsts_foldlEntriesM___redArg(v_inst_3802_, v_t_3803_, v_f_3804_, v_init_3805_);
return v___x_3806_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___redArg___lam__0(lean_object* v_f_3807_, lean_object* v_x_3808_, lean_object* v_n_3809_, lean_object* v_v_3810_){
_start:
{
lean_object* v___x_3811_; 
v___x_3811_ = lean_apply_2(v_f_3807_, v_n_3809_, v_v_3810_);
return v___x_3811_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___redArg(lean_object* v_inst_3812_, lean_object* v_t_3813_, lean_object* v_f_3814_){
_start:
{
lean_object* v___f_3815_; lean_object* v___x_3816_; lean_object* v___x_3817_; 
v___f_3815_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_forM___redArg___lam__0), 4, 1);
lean_closure_set(v___f_3815_, 0, v_f_3814_);
v___x_3816_ = lean_box(0);
v___x_3817_ = l_Lean_ImportedConsts_foldlM___redArg(v_inst_3812_, v_t_3813_, v___f_3815_, v___x_3816_);
return v___x_3817_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM(lean_object* v_m_3818_, lean_object* v_00_u03b1_3819_, lean_object* v_inst_3820_, lean_object* v_t_3821_, lean_object* v_f_3822_){
_start:
{
lean_object* v___x_3823_; 
v___x_3823_ = l_Lean_ImportedConsts_forM___redArg(v_inst_3820_, v_t_3821_, v_f_3822_);
return v___x_3823_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___lam__0(lean_object* v_n_3824_, lean_object* v_x_3825_, lean_object* v_x_3826_){
_start:
{
lean_object* v___x_3827_; lean_object* v___x_3828_; 
v___x_3827_ = lean_unsigned_to_nat(1u);
v___x_3828_ = lean_nat_add(v_n_3824_, v___x_3827_);
return v___x_3828_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___lam__0___boxed(lean_object* v_n_3829_, lean_object* v_x_3830_, lean_object* v_x_3831_){
_start:
{
lean_object* v_res_3832_; 
v_res_3832_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___lam__0(v_n_3829_, v_x_3830_, v_x_3831_);
lean_dec(v_x_3831_);
lean_dec(v_x_3830_);
lean_dec(v_n_3829_);
return v_res_3832_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___lam__0(lean_object* v_n_3833_, lean_object* v_x_3834_, lean_object* v_x_3835_){
_start:
{
lean_object* v___x_3836_; lean_object* v___x_3837_; 
v___x_3836_ = lean_unsigned_to_nat(1u);
v___x_3837_ = lean_nat_add(v_n_3833_, v___x_3836_);
return v___x_3837_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___lam__0___boxed(lean_object* v_n_3838_, lean_object* v_x_3839_, lean_object* v_x_3840_){
_start:
{
lean_object* v_res_3841_; 
v_res_3841_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___lam__0(v_n_3838_, v_x_3839_, v_x_3840_);
lean_dec(v_x_3840_);
lean_dec(v_x_3839_);
lean_dec(v_n_3838_);
return v_res_3841_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg(lean_object* v_t_3842_, lean_object* v_init_3843_){
_start:
{
switch(lean_obj_tag(v_t_3842_))
{
case 0:
{
lean_object* v_key_3844_; lean_object* v_val_3845_; lean_object* v___x_3846_; 
v_key_3844_ = lean_ctor_get(v_t_3842_, 0);
v_val_3845_ = lean_ctor_get(v_t_3842_, 1);
v___x_3846_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___lam__0(v_init_3843_, v_key_3844_, v_val_3845_);
lean_dec(v_init_3843_);
return v___x_3846_;
}
case 1:
{
lean_object* v_children_3847_; lean_object* v___x_3848_; lean_object* v___x_3849_; uint8_t v___x_3850_; 
v_children_3847_ = lean_ctor_get(v_t_3842_, 1);
v___x_3848_ = lean_unsigned_to_nat(0u);
v___x_3849_ = lean_array_get_size(v_children_3847_);
v___x_3850_ = lean_nat_dec_lt(v___x_3848_, v___x_3849_);
if (v___x_3850_ == 0)
{
return v_init_3843_;
}
else
{
size_t v___x_3851_; size_t v___x_3852_; lean_object* v___x_3853_; 
v___x_3851_ = ((size_t)0ULL);
v___x_3852_ = lean_usize_of_nat(v___x_3849_);
v___x_3853_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg(v_children_3847_, v___x_3851_, v___x_3852_, v_init_3843_);
return v___x_3853_;
}
}
default: 
{
lean_object* v_key_3854_; lean_object* v_val_3855_; lean_object* v_children_3856_; lean_object* v___x_3857_; lean_object* v___x_3858_; lean_object* v___x_3859_; uint8_t v___x_3860_; 
v_key_3854_ = lean_ctor_get(v_t_3842_, 0);
v_val_3855_ = lean_ctor_get(v_t_3842_, 1);
v_children_3856_ = lean_ctor_get(v_t_3842_, 2);
v___x_3857_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___lam__0(v_init_3843_, v_key_3854_, v_val_3855_);
lean_dec(v_init_3843_);
v___x_3858_ = lean_unsigned_to_nat(0u);
v___x_3859_ = lean_array_get_size(v_children_3856_);
v___x_3860_ = lean_nat_dec_lt(v___x_3858_, v___x_3859_);
if (v___x_3860_ == 0)
{
return v___x_3857_;
}
else
{
size_t v___x_3861_; size_t v___x_3862_; lean_object* v___x_3863_; 
v___x_3861_ = ((size_t)0ULL);
v___x_3862_ = lean_usize_of_nat(v___x_3859_);
v___x_3863_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg(v_children_3856_, v___x_3861_, v___x_3862_, v___x_3857_);
return v___x_3863_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_as_3864_, size_t v_i_3865_, size_t v_stop_3866_, lean_object* v_b_3867_){
_start:
{
uint8_t v___x_3868_; 
v___x_3868_ = lean_usize_dec_eq(v_i_3865_, v_stop_3866_);
if (v___x_3868_ == 0)
{
lean_object* v___x_3869_; lean_object* v___x_3870_; size_t v___x_3871_; size_t v___x_3872_; 
v___x_3869_ = lean_array_uget_borrowed(v_as_3864_, v_i_3865_);
v___x_3870_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg(v___x_3869_, v_b_3867_);
v___x_3871_ = ((size_t)1ULL);
v___x_3872_ = lean_usize_add(v_i_3865_, v___x_3871_);
v_i_3865_ = v___x_3872_;
v_b_3867_ = v___x_3870_;
goto _start;
}
else
{
return v_b_3867_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_as_3874_, lean_object* v_i_3875_, lean_object* v_stop_3876_, lean_object* v_b_3877_){
_start:
{
size_t v_i_boxed_3878_; size_t v_stop_boxed_3879_; lean_object* v_res_3880_; 
v_i_boxed_3878_ = lean_unbox_usize(v_i_3875_);
lean_dec(v_i_3875_);
v_stop_boxed_3879_ = lean_unbox_usize(v_stop_3876_);
lean_dec(v_stop_3876_);
v_res_3880_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg(v_as_3874_, v_i_boxed_3878_, v_stop_boxed_3879_, v_b_3877_);
lean_dec_ref(v_as_3874_);
return v_res_3880_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_t_3881_, lean_object* v_init_3882_){
_start:
{
lean_object* v_res_3883_; 
v_res_3883_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg(v_t_3881_, v_init_3882_);
lean_dec_ref(v_t_3881_);
return v_res_3883_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg(lean_object* v_t_3884_, lean_object* v_init_3885_){
_start:
{
switch(lean_obj_tag(v_t_3884_))
{
case 0:
{
lean_object* v_tree_3886_; lean_object* v___x_3887_; 
v_tree_3886_ = lean_ctor_get(v_t_3884_, 1);
v___x_3887_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg(v_tree_3886_, v_init_3885_);
return v___x_3887_;
}
case 1:
{
lean_object* v_key_3888_; lean_object* v_entry_x3f_3889_; lean_object* v_children_3890_; lean_object* v_s_3892_; 
v_key_3888_ = lean_ctor_get(v_t_3884_, 0);
v_entry_x3f_3889_ = lean_ctor_get(v_t_3884_, 1);
v_children_3890_ = lean_ctor_get(v_t_3884_, 2);
if (lean_obj_tag(v_entry_x3f_3889_) == 1)
{
lean_object* v_val_3899_; lean_object* v_fst_3900_; lean_object* v___x_3901_; 
v_val_3899_ = lean_ctor_get(v_entry_x3f_3889_, 0);
v_fst_3900_ = lean_ctor_get(v_val_3899_, 0);
v___x_3901_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___lam__0(v_init_3885_, v_key_3888_, v_fst_3900_);
lean_dec(v_init_3885_);
v_s_3892_ = v___x_3901_;
goto v___jp_3891_;
}
else
{
v_s_3892_ = v_init_3885_;
goto v___jp_3891_;
}
v___jp_3891_:
{
lean_object* v___x_3893_; lean_object* v___x_3894_; uint8_t v___x_3895_; 
v___x_3893_ = lean_unsigned_to_nat(0u);
v___x_3894_ = lean_array_get_size(v_children_3890_);
v___x_3895_ = lean_nat_dec_lt(v___x_3893_, v___x_3894_);
if (v___x_3895_ == 0)
{
return v_s_3892_;
}
else
{
size_t v___x_3896_; size_t v___x_3897_; lean_object* v___x_3898_; 
v___x_3896_ = ((size_t)0ULL);
v___x_3897_ = lean_usize_of_nat(v___x_3894_);
v___x_3898_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg(v_children_3890_, v___x_3896_, v___x_3897_, v_s_3892_);
return v___x_3898_;
}
}
}
default: 
{
lean_object* v_key_3902_; lean_object* v_entry_x3f_3903_; lean_object* v_children_3904_; lean_object* v_s_3906_; 
v_key_3902_ = lean_ctor_get(v_t_3884_, 0);
v_entry_x3f_3903_ = lean_ctor_get(v_t_3884_, 1);
v_children_3904_ = lean_ctor_get(v_t_3884_, 2);
if (lean_obj_tag(v_entry_x3f_3903_) == 1)
{
lean_object* v_val_3914_; lean_object* v_fst_3915_; lean_object* v___x_3916_; 
v_val_3914_ = lean_ctor_get(v_entry_x3f_3903_, 0);
v_fst_3915_ = lean_ctor_get(v_val_3914_, 0);
v___x_3916_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___lam__0(v_init_3885_, v_key_3902_, v_fst_3915_);
lean_dec(v_init_3885_);
v_s_3906_ = v___x_3916_;
goto v___jp_3905_;
}
else
{
v_s_3906_ = v_init_3885_;
goto v___jp_3905_;
}
v___jp_3905_:
{
lean_object* v___x_3907_; lean_object* v___x_3908_; lean_object* v___x_3909_; uint8_t v___x_3910_; 
v___x_3907_ = lean_thunk_get_own(v_children_3904_);
v___x_3908_ = lean_unsigned_to_nat(0u);
v___x_3909_ = lean_array_get_size(v___x_3907_);
v___x_3910_ = lean_nat_dec_lt(v___x_3908_, v___x_3909_);
if (v___x_3910_ == 0)
{
lean_dec(v___x_3907_);
return v_s_3906_;
}
else
{
size_t v___x_3911_; size_t v___x_3912_; lean_object* v___x_3913_; 
v___x_3911_ = ((size_t)0ULL);
v___x_3912_ = lean_usize_of_nat(v___x_3909_);
v___x_3913_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg(v___x_3907_, v___x_3911_, v___x_3912_, v_s_3906_);
lean_dec(v___x_3907_);
return v___x_3913_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg(lean_object* v_as_3917_, size_t v_i_3918_, size_t v_stop_3919_, lean_object* v_b_3920_){
_start:
{
uint8_t v___x_3921_; 
v___x_3921_ = lean_usize_dec_eq(v_i_3918_, v_stop_3919_);
if (v___x_3921_ == 0)
{
lean_object* v___x_3922_; lean_object* v___x_3923_; size_t v___x_3924_; size_t v___x_3925_; 
v___x_3922_ = lean_array_uget_borrowed(v_as_3917_, v_i_3918_);
v___x_3923_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg(v___x_3922_, v_b_3920_);
v___x_3924_ = ((size_t)1ULL);
v___x_3925_ = lean_usize_add(v_i_3918_, v___x_3924_);
v_i_3918_ = v___x_3925_;
v_b_3920_ = v___x_3923_;
goto _start;
}
else
{
return v_b_3920_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_as_3927_, lean_object* v_i_3928_, lean_object* v_stop_3929_, lean_object* v_b_3930_){
_start:
{
size_t v_i_boxed_3931_; size_t v_stop_boxed_3932_; lean_object* v_res_3933_; 
v_i_boxed_3931_ = lean_unbox_usize(v_i_3928_);
lean_dec(v_i_3928_);
v_stop_boxed_3932_ = lean_unbox_usize(v_stop_3929_);
lean_dec(v_stop_3929_);
v_res_3933_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg(v_as_3927_, v_i_boxed_3931_, v_stop_boxed_3932_, v_b_3930_);
lean_dec_ref(v_as_3927_);
return v_res_3933_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___boxed(lean_object* v_t_3934_, lean_object* v_init_3935_){
_start:
{
lean_object* v_res_3936_; 
v_res_3936_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg(v_t_3934_, v_init_3935_);
lean_dec_ref(v_t_3934_);
return v_res_3936_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___redArg(lean_object* v_t_3937_, lean_object* v_init_3938_){
_start:
{
lean_object* v_tree_3939_; lean_object* v___x_3940_; 
v_tree_3939_ = lean_ctor_get(v_t_3937_, 1);
v___x_3940_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg(v_tree_3939_, v_init_3938_);
return v___x_3940_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___redArg___boxed(lean_object* v_t_3941_, lean_object* v_init_3942_){
_start:
{
lean_object* v_res_3943_; 
v_res_3943_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___redArg(v_t_3941_, v_init_3942_);
lean_dec_ref(v_t_3941_);
return v_res_3943_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_size___redArg(lean_object* v_t_3944_){
_start:
{
lean_object* v___x_3945_; lean_object* v___x_3946_; 
v___x_3945_ = lean_unsigned_to_nat(0u);
v___x_3946_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___redArg(v_t_3944_, v___x_3945_);
return v___x_3946_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_size___redArg___boxed(lean_object* v_t_3947_){
_start:
{
lean_object* v_res_3948_; 
v_res_3948_ = l_Lean_ImportedConsts_size___redArg(v_t_3947_);
lean_dec_ref(v_t_3947_);
return v_res_3948_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_size(lean_object* v_00_u03b1_3949_, lean_object* v_t_3950_){
_start:
{
lean_object* v___x_3951_; 
v___x_3951_ = l_Lean_ImportedConsts_size___redArg(v_t_3950_);
return v___x_3951_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_size___boxed(lean_object* v_00_u03b1_3952_, lean_object* v_t_3953_){
_start:
{
lean_object* v_res_3954_; 
v_res_3954_ = l_Lean_ImportedConsts_size(v_00_u03b1_3952_, v_t_3953_);
lean_dec_ref(v_t_3953_);
return v_res_3954_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0(lean_object* v_00_u03b1_3955_, lean_object* v_t_3956_, lean_object* v_init_3957_){
_start:
{
lean_object* v___x_3958_; 
v___x_3958_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___redArg(v_t_3956_, v_init_3957_);
return v___x_3958_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___boxed(lean_object* v_00_u03b1_3959_, lean_object* v_t_3960_, lean_object* v_init_3961_){
_start:
{
lean_object* v_res_3962_; 
v_res_3962_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0(v_00_u03b1_3959_, v_t_3960_, v_init_3961_);
lean_dec_ref(v_t_3960_);
return v_res_3962_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0(lean_object* v_00_u03b1_3963_, lean_object* v_t_3964_, lean_object* v_init_3965_){
_start:
{
lean_object* v___x_3966_; 
v___x_3966_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg(v_t_3964_, v_init_3965_);
return v___x_3966_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___boxed(lean_object* v_00_u03b1_3967_, lean_object* v_t_3968_, lean_object* v_init_3969_){
_start:
{
lean_object* v_res_3970_; 
v_res_3970_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0(v_00_u03b1_3967_, v_t_3968_, v_init_3969_);
lean_dec_ref(v_t_3968_);
return v_res_3970_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_3971_, lean_object* v_t_3972_, lean_object* v_init_3973_){
_start:
{
lean_object* v___x_3974_; 
v___x_3974_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg(v_t_3972_, v_init_3973_);
return v___x_3974_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_3975_, lean_object* v_t_3976_, lean_object* v_init_3977_){
_start:
{
lean_object* v_res_3978_; 
v_res_3978_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1(v_00_u03b1_3975_, v_t_3976_, v_init_3977_);
lean_dec_ref(v_t_3976_);
return v_res_3978_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_3979_, lean_object* v_as_3980_, size_t v_i_3981_, size_t v_stop_3982_, lean_object* v_b_3983_){
_start:
{
lean_object* v___x_3984_; 
v___x_3984_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg(v_as_3980_, v_i_3981_, v_stop_3982_, v_b_3983_);
return v___x_3984_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_3985_, lean_object* v_as_3986_, lean_object* v_i_3987_, lean_object* v_stop_3988_, lean_object* v_b_3989_){
_start:
{
size_t v_i_boxed_3990_; size_t v_stop_boxed_3991_; lean_object* v_res_3992_; 
v_i_boxed_3990_ = lean_unbox_usize(v_i_3987_);
lean_dec(v_i_3987_);
v_stop_boxed_3991_ = lean_unbox_usize(v_stop_3988_);
lean_dec(v_stop_3988_);
v_res_3992_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2(v_00_u03b1_3985_, v_as_3986_, v_i_boxed_3990_, v_stop_boxed_3991_, v_b_3989_);
lean_dec_ref(v_as_3986_);
return v_res_3992_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_3993_, lean_object* v_as_3994_, size_t v_i_3995_, size_t v_stop_3996_, lean_object* v_b_3997_){
_start:
{
lean_object* v___x_3998_; 
v___x_3998_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg(v_as_3994_, v_i_3995_, v_stop_3996_, v_b_3997_);
return v___x_3998_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_3999_, lean_object* v_as_4000_, lean_object* v_i_4001_, lean_object* v_stop_4002_, lean_object* v_b_4003_){
_start:
{
size_t v_i_boxed_4004_; size_t v_stop_boxed_4005_; lean_object* v_res_4006_; 
v_i_boxed_4004_ = lean_unbox_usize(v_i_4001_);
lean_dec(v_i_4001_);
v_stop_boxed_4005_ = lean_unbox_usize(v_stop_4002_);
lean_dec(v_stop_4002_);
v_res_4006_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_3999_, v_as_4000_, v_i_boxed_4004_, v_stop_boxed_4005_, v_b_4003_);
lean_dec_ref(v_as_4000_);
return v_res_4006_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_fold___redArg(lean_object* v_t_4007_, lean_object* v_f_4008_, lean_object* v_init_4009_){
_start:
{
lean_object* v___x_4010_; 
v___x_4010_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(v_t_4007_, v_f_4008_, v_init_4009_);
return v___x_4010_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_fold(lean_object* v_00_u03b1_4011_, lean_object* v_00_u03c3_4012_, lean_object* v_t_4013_, lean_object* v_f_4014_, lean_object* v_init_4015_){
_start:
{
lean_object* v___x_4016_; 
v___x_4016_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(v_t_4013_, v_f_4014_, v_init_4015_);
return v___x_4016_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldM___redArg(lean_object* v_inst_4017_, lean_object* v_t_4018_, lean_object* v_f_4019_, lean_object* v_init_4020_){
_start:
{
lean_object* v___x_4021_; 
v___x_4021_ = l_Lean_ImportedConsts_foldlM___redArg(v_inst_4017_, v_t_4018_, v_f_4019_, v_init_4020_);
return v___x_4021_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldM(lean_object* v_m_4022_, lean_object* v_00_u03b1_4023_, lean_object* v_00_u03c3_4024_, lean_object* v_inst_4025_, lean_object* v_t_4026_, lean_object* v_f_4027_, lean_object* v_init_4028_){
_start:
{
lean_object* v___x_4029_; 
v___x_4029_ = l_Lean_ImportedConsts_foldlM___redArg(v_inst_4025_, v_t_4026_, v_f_4027_, v_init_4028_);
return v___x_4029_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg___lam__0(lean_object* v_l_4030_, lean_object* v_n_4031_, lean_object* v_v_4032_){
_start:
{
lean_object* v___x_4033_; lean_object* v___x_4034_; 
v___x_4033_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4033_, 0, v_n_4031_);
lean_ctor_set(v___x_4033_, 1, v_v_4032_);
v___x_4034_ = lean_array_push(v_l_4030_, v___x_4033_);
return v___x_4034_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg___lam__0(lean_object* v_l_4035_, lean_object* v_n_4036_, lean_object* v_v_4037_){
_start:
{
lean_object* v___x_4038_; lean_object* v___x_4039_; 
v___x_4038_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4038_, 0, v_n_4036_);
lean_ctor_set(v___x_4038_, 1, v_v_4037_);
v___x_4039_ = lean_array_push(v_l_4035_, v___x_4038_);
return v___x_4039_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg(lean_object* v_t_4040_, lean_object* v_init_4041_){
_start:
{
switch(lean_obj_tag(v_t_4040_))
{
case 0:
{
lean_object* v_key_4042_; lean_object* v_val_4043_; lean_object* v___x_4044_; 
v_key_4042_ = lean_ctor_get(v_t_4040_, 0);
lean_inc(v_key_4042_);
v_val_4043_ = lean_ctor_get(v_t_4040_, 1);
lean_inc(v_val_4043_);
lean_dec_ref_known(v_t_4040_, 2);
v___x_4044_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg___lam__0(v_init_4041_, v_key_4042_, v_val_4043_);
return v___x_4044_;
}
case 1:
{
lean_object* v_children_4045_; lean_object* v___x_4046_; lean_object* v___x_4047_; uint8_t v___x_4048_; 
v_children_4045_ = lean_ctor_get(v_t_4040_, 1);
lean_inc_ref(v_children_4045_);
lean_dec_ref_known(v_t_4040_, 2);
v___x_4046_ = lean_unsigned_to_nat(0u);
v___x_4047_ = lean_array_get_size(v_children_4045_);
v___x_4048_ = lean_nat_dec_lt(v___x_4046_, v___x_4047_);
if (v___x_4048_ == 0)
{
lean_dec_ref(v_children_4045_);
return v_init_4041_;
}
else
{
size_t v___x_4049_; size_t v___x_4050_; lean_object* v___x_4051_; 
v___x_4049_ = ((size_t)0ULL);
v___x_4050_ = lean_usize_of_nat(v___x_4047_);
v___x_4051_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg(v_children_4045_, v___x_4049_, v___x_4050_, v_init_4041_);
lean_dec_ref(v_children_4045_);
return v___x_4051_;
}
}
default: 
{
lean_object* v_key_4052_; lean_object* v_val_4053_; lean_object* v_children_4054_; lean_object* v___x_4055_; lean_object* v___x_4056_; lean_object* v___x_4057_; uint8_t v___x_4058_; 
v_key_4052_ = lean_ctor_get(v_t_4040_, 0);
lean_inc(v_key_4052_);
v_val_4053_ = lean_ctor_get(v_t_4040_, 1);
lean_inc(v_val_4053_);
v_children_4054_ = lean_ctor_get(v_t_4040_, 2);
lean_inc_ref(v_children_4054_);
lean_dec_ref_known(v_t_4040_, 3);
v___x_4055_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg___lam__0(v_init_4041_, v_key_4052_, v_val_4053_);
v___x_4056_ = lean_unsigned_to_nat(0u);
v___x_4057_ = lean_array_get_size(v_children_4054_);
v___x_4058_ = lean_nat_dec_lt(v___x_4056_, v___x_4057_);
if (v___x_4058_ == 0)
{
lean_dec_ref(v_children_4054_);
return v___x_4055_;
}
else
{
size_t v___x_4059_; size_t v___x_4060_; lean_object* v___x_4061_; 
v___x_4059_ = ((size_t)0ULL);
v___x_4060_ = lean_usize_of_nat(v___x_4057_);
v___x_4061_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg(v_children_4054_, v___x_4059_, v___x_4060_, v___x_4055_);
lean_dec_ref(v_children_4054_);
return v___x_4061_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_as_4062_, size_t v_i_4063_, size_t v_stop_4064_, lean_object* v_b_4065_){
_start:
{
uint8_t v___x_4066_; 
v___x_4066_ = lean_usize_dec_eq(v_i_4063_, v_stop_4064_);
if (v___x_4066_ == 0)
{
lean_object* v___x_4067_; lean_object* v___x_4068_; size_t v___x_4069_; size_t v___x_4070_; 
v___x_4067_ = lean_array_uget_borrowed(v_as_4062_, v_i_4063_);
lean_inc(v___x_4067_);
v___x_4068_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg(v___x_4067_, v_b_4065_);
v___x_4069_ = ((size_t)1ULL);
v___x_4070_ = lean_usize_add(v_i_4063_, v___x_4069_);
v_i_4063_ = v___x_4070_;
v_b_4065_ = v___x_4068_;
goto _start;
}
else
{
return v_b_4065_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_as_4072_, lean_object* v_i_4073_, lean_object* v_stop_4074_, lean_object* v_b_4075_){
_start:
{
size_t v_i_boxed_4076_; size_t v_stop_boxed_4077_; lean_object* v_res_4078_; 
v_i_boxed_4076_ = lean_unbox_usize(v_i_4073_);
lean_dec(v_i_4073_);
v_stop_boxed_4077_ = lean_unbox_usize(v_stop_4074_);
lean_dec(v_stop_4074_);
v_res_4078_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg(v_as_4072_, v_i_boxed_4076_, v_stop_boxed_4077_, v_b_4075_);
lean_dec_ref(v_as_4072_);
return v_res_4078_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg(lean_object* v_t_4079_, lean_object* v_init_4080_){
_start:
{
switch(lean_obj_tag(v_t_4079_))
{
case 0:
{
lean_object* v_tree_4081_; lean_object* v___x_4082_; 
v_tree_4081_ = lean_ctor_get(v_t_4079_, 1);
lean_inc_ref(v_tree_4081_);
lean_dec_ref_known(v_t_4079_, 2);
v___x_4082_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg(v_tree_4081_, v_init_4080_);
return v___x_4082_;
}
case 1:
{
lean_object* v_key_4083_; lean_object* v_entry_x3f_4084_; lean_object* v_children_4085_; lean_object* v_s_4087_; 
v_key_4083_ = lean_ctor_get(v_t_4079_, 0);
lean_inc(v_key_4083_);
v_entry_x3f_4084_ = lean_ctor_get(v_t_4079_, 1);
lean_inc(v_entry_x3f_4084_);
v_children_4085_ = lean_ctor_get(v_t_4079_, 2);
lean_inc_ref(v_children_4085_);
lean_dec_ref_known(v_t_4079_, 3);
if (lean_obj_tag(v_entry_x3f_4084_) == 1)
{
lean_object* v_val_4094_; lean_object* v_fst_4095_; lean_object* v___x_4096_; 
v_val_4094_ = lean_ctor_get(v_entry_x3f_4084_, 0);
lean_inc(v_val_4094_);
lean_dec_ref_known(v_entry_x3f_4084_, 1);
v_fst_4095_ = lean_ctor_get(v_val_4094_, 0);
lean_inc(v_fst_4095_);
lean_dec(v_val_4094_);
v___x_4096_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg___lam__0(v_init_4080_, v_key_4083_, v_fst_4095_);
v_s_4087_ = v___x_4096_;
goto v___jp_4086_;
}
else
{
lean_dec(v_entry_x3f_4084_);
lean_dec(v_key_4083_);
v_s_4087_ = v_init_4080_;
goto v___jp_4086_;
}
v___jp_4086_:
{
lean_object* v___x_4088_; lean_object* v___x_4089_; uint8_t v___x_4090_; 
v___x_4088_ = lean_unsigned_to_nat(0u);
v___x_4089_ = lean_array_get_size(v_children_4085_);
v___x_4090_ = lean_nat_dec_lt(v___x_4088_, v___x_4089_);
if (v___x_4090_ == 0)
{
lean_dec_ref(v_children_4085_);
return v_s_4087_;
}
else
{
size_t v___x_4091_; size_t v___x_4092_; lean_object* v___x_4093_; 
v___x_4091_ = ((size_t)0ULL);
v___x_4092_ = lean_usize_of_nat(v___x_4089_);
v___x_4093_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg(v_children_4085_, v___x_4091_, v___x_4092_, v_s_4087_);
lean_dec_ref(v_children_4085_);
return v___x_4093_;
}
}
}
default: 
{
lean_object* v_key_4097_; lean_object* v_entry_x3f_4098_; lean_object* v_children_4099_; lean_object* v_s_4101_; 
v_key_4097_ = lean_ctor_get(v_t_4079_, 0);
lean_inc(v_key_4097_);
v_entry_x3f_4098_ = lean_ctor_get(v_t_4079_, 1);
lean_inc(v_entry_x3f_4098_);
v_children_4099_ = lean_ctor_get(v_t_4079_, 2);
lean_inc_ref(v_children_4099_);
lean_dec_ref_known(v_t_4079_, 3);
if (lean_obj_tag(v_entry_x3f_4098_) == 1)
{
lean_object* v_val_4109_; lean_object* v_fst_4110_; lean_object* v___x_4111_; 
v_val_4109_ = lean_ctor_get(v_entry_x3f_4098_, 0);
lean_inc(v_val_4109_);
lean_dec_ref_known(v_entry_x3f_4098_, 1);
v_fst_4110_ = lean_ctor_get(v_val_4109_, 0);
lean_inc(v_fst_4110_);
lean_dec(v_val_4109_);
v___x_4111_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg___lam__0(v_init_4080_, v_key_4097_, v_fst_4110_);
v_s_4101_ = v___x_4111_;
goto v___jp_4100_;
}
else
{
lean_dec(v_entry_x3f_4098_);
lean_dec(v_key_4097_);
v_s_4101_ = v_init_4080_;
goto v___jp_4100_;
}
v___jp_4100_:
{
lean_object* v___x_4102_; lean_object* v___x_4103_; lean_object* v___x_4104_; uint8_t v___x_4105_; 
v___x_4102_ = lean_thunk_get_own(v_children_4099_);
lean_dec_ref(v_children_4099_);
v___x_4103_ = lean_unsigned_to_nat(0u);
v___x_4104_ = lean_array_get_size(v___x_4102_);
v___x_4105_ = lean_nat_dec_lt(v___x_4103_, v___x_4104_);
if (v___x_4105_ == 0)
{
lean_dec(v___x_4102_);
return v_s_4101_;
}
else
{
size_t v___x_4106_; size_t v___x_4107_; lean_object* v___x_4108_; 
v___x_4106_ = ((size_t)0ULL);
v___x_4107_ = lean_usize_of_nat(v___x_4104_);
v___x_4108_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg(v___x_4102_, v___x_4106_, v___x_4107_, v_s_4101_);
lean_dec(v___x_4102_);
return v___x_4108_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg(lean_object* v_as_4112_, size_t v_i_4113_, size_t v_stop_4114_, lean_object* v_b_4115_){
_start:
{
uint8_t v___x_4116_; 
v___x_4116_ = lean_usize_dec_eq(v_i_4113_, v_stop_4114_);
if (v___x_4116_ == 0)
{
lean_object* v___x_4117_; lean_object* v___x_4118_; size_t v___x_4119_; size_t v___x_4120_; 
v___x_4117_ = lean_array_uget_borrowed(v_as_4112_, v_i_4113_);
lean_inc(v___x_4117_);
v___x_4118_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg(v___x_4117_, v_b_4115_);
v___x_4119_ = ((size_t)1ULL);
v___x_4120_ = lean_usize_add(v_i_4113_, v___x_4119_);
v_i_4113_ = v___x_4120_;
v_b_4115_ = v___x_4118_;
goto _start;
}
else
{
return v_b_4115_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_as_4122_, lean_object* v_i_4123_, lean_object* v_stop_4124_, lean_object* v_b_4125_){
_start:
{
size_t v_i_boxed_4126_; size_t v_stop_boxed_4127_; lean_object* v_res_4128_; 
v_i_boxed_4126_ = lean_unbox_usize(v_i_4123_);
lean_dec(v_i_4123_);
v_stop_boxed_4127_ = lean_unbox_usize(v_stop_4124_);
lean_dec(v_stop_4124_);
v_res_4128_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg(v_as_4122_, v_i_boxed_4126_, v_stop_boxed_4127_, v_b_4125_);
lean_dec_ref(v_as_4122_);
return v_res_4128_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0___redArg(lean_object* v_t_4129_, lean_object* v_init_4130_){
_start:
{
lean_object* v_tree_4131_; lean_object* v___x_4132_; 
v_tree_4131_ = lean_ctor_get(v_t_4129_, 1);
lean_inc_ref(v_tree_4131_);
lean_dec_ref(v_t_4129_);
v___x_4132_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg(v_tree_4131_, v_init_4130_);
return v___x_4132_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_toArray___redArg(lean_object* v_t_4135_){
_start:
{
lean_object* v___x_4136_; lean_object* v___x_4137_; 
v___x_4136_ = ((lean_object*)(l_Lean_ImportedConsts_toArray___redArg___closed__0));
v___x_4137_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0___redArg(v_t_4135_, v___x_4136_);
return v___x_4137_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_toArray(lean_object* v_00_u03b1_4138_, lean_object* v_t_4139_){
_start:
{
lean_object* v___x_4140_; 
v___x_4140_ = l_Lean_ImportedConsts_toArray___redArg(v_t_4139_);
return v___x_4140_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0(lean_object* v_00_u03b1_4141_, lean_object* v_t_4142_, lean_object* v_init_4143_){
_start:
{
lean_object* v___x_4144_; 
v___x_4144_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0___redArg(v_t_4142_, v_init_4143_);
return v___x_4144_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0(lean_object* v_00_u03b1_4145_, lean_object* v_t_4146_, lean_object* v_init_4147_){
_start:
{
lean_object* v___x_4148_; 
v___x_4148_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg(v_t_4146_, v_init_4147_);
return v___x_4148_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_4149_, lean_object* v_t_4150_, lean_object* v_init_4151_){
_start:
{
lean_object* v___x_4152_; 
v___x_4152_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg(v_t_4150_, v_init_4151_);
return v___x_4152_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_4153_, lean_object* v_as_4154_, size_t v_i_4155_, size_t v_stop_4156_, lean_object* v_b_4157_){
_start:
{
lean_object* v___x_4158_; 
v___x_4158_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg(v_as_4154_, v_i_4155_, v_stop_4156_, v_b_4157_);
return v___x_4158_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_4159_, lean_object* v_as_4160_, lean_object* v_i_4161_, lean_object* v_stop_4162_, lean_object* v_b_4163_){
_start:
{
size_t v_i_boxed_4164_; size_t v_stop_boxed_4165_; lean_object* v_res_4166_; 
v_i_boxed_4164_ = lean_unbox_usize(v_i_4161_);
lean_dec(v_i_4161_);
v_stop_boxed_4165_ = lean_unbox_usize(v_stop_4162_);
lean_dec(v_stop_4162_);
v_res_4166_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2(v_00_u03b1_4159_, v_as_4160_, v_i_boxed_4164_, v_stop_boxed_4165_, v_b_4163_);
lean_dec_ref(v_as_4160_);
return v_res_4166_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_4167_, lean_object* v_as_4168_, size_t v_i_4169_, size_t v_stop_4170_, lean_object* v_b_4171_){
_start:
{
lean_object* v___x_4172_; 
v___x_4172_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg(v_as_4168_, v_i_4169_, v_stop_4170_, v_b_4171_);
return v___x_4172_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_4173_, lean_object* v_as_4174_, lean_object* v_i_4175_, lean_object* v_stop_4176_, lean_object* v_b_4177_){
_start:
{
size_t v_i_boxed_4178_; size_t v_stop_boxed_4179_; lean_object* v_res_4180_; 
v_i_boxed_4178_ = lean_unbox_usize(v_i_4175_);
lean_dec(v_i_4175_);
v_stop_boxed_4179_ = lean_unbox_usize(v_stop_4176_);
lean_dec(v_stop_4176_);
v_res_4180_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_4173_, v_as_4174_, v_i_boxed_4178_, v_stop_boxed_4179_, v_b_4177_);
lean_dec_ref(v_as_4174_);
return v_res_4180_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1___redArg(lean_object* v_t_4181_, lean_object* v_init_4182_){
_start:
{
switch(lean_obj_tag(v_t_4181_))
{
case 0:
{
lean_object* v_val_4183_; lean_object* v___x_4185_; uint8_t v_isShared_4186_; uint8_t v_isSharedCheck_4190_; 
v_val_4183_ = lean_ctor_get(v_t_4181_, 1);
v_isSharedCheck_4190_ = !lean_is_exclusive(v_t_4181_);
if (v_isSharedCheck_4190_ == 0)
{
lean_object* v_unused_4191_; 
v_unused_4191_ = lean_ctor_get(v_t_4181_, 0);
lean_dec(v_unused_4191_);
v___x_4185_ = v_t_4181_;
v_isShared_4186_ = v_isSharedCheck_4190_;
goto v_resetjp_4184_;
}
else
{
lean_inc(v_val_4183_);
lean_dec(v_t_4181_);
v___x_4185_ = lean_box(0);
v_isShared_4186_ = v_isSharedCheck_4190_;
goto v_resetjp_4184_;
}
v_resetjp_4184_:
{
lean_object* v___x_4188_; 
if (v_isShared_4186_ == 0)
{
lean_ctor_set_tag(v___x_4185_, 1);
lean_ctor_set(v___x_4185_, 1, v_init_4182_);
lean_ctor_set(v___x_4185_, 0, v_val_4183_);
v___x_4188_ = v___x_4185_;
goto v_reusejp_4187_;
}
else
{
lean_object* v_reuseFailAlloc_4189_; 
v_reuseFailAlloc_4189_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4189_, 0, v_val_4183_);
lean_ctor_set(v_reuseFailAlloc_4189_, 1, v_init_4182_);
v___x_4188_ = v_reuseFailAlloc_4189_;
goto v_reusejp_4187_;
}
v_reusejp_4187_:
{
return v___x_4188_;
}
}
}
case 1:
{
lean_object* v_children_4192_; lean_object* v___x_4193_; lean_object* v___x_4194_; uint8_t v___x_4195_; 
v_children_4192_ = lean_ctor_get(v_t_4181_, 1);
lean_inc_ref(v_children_4192_);
lean_dec_ref_known(v_t_4181_, 2);
v___x_4193_ = lean_unsigned_to_nat(0u);
v___x_4194_ = lean_array_get_size(v_children_4192_);
v___x_4195_ = lean_nat_dec_lt(v___x_4193_, v___x_4194_);
if (v___x_4195_ == 0)
{
lean_dec_ref(v_children_4192_);
return v_init_4182_;
}
else
{
size_t v___x_4196_; size_t v___x_4197_; lean_object* v___x_4198_; 
v___x_4196_ = ((size_t)0ULL);
v___x_4197_ = lean_usize_of_nat(v___x_4194_);
v___x_4198_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg(v_children_4192_, v___x_4196_, v___x_4197_, v_init_4182_);
lean_dec_ref(v_children_4192_);
return v___x_4198_;
}
}
default: 
{
lean_object* v_val_4199_; lean_object* v_children_4200_; lean_object* v___x_4201_; lean_object* v___x_4202_; lean_object* v___x_4203_; uint8_t v___x_4204_; 
v_val_4199_ = lean_ctor_get(v_t_4181_, 1);
lean_inc(v_val_4199_);
v_children_4200_ = lean_ctor_get(v_t_4181_, 2);
lean_inc_ref(v_children_4200_);
lean_dec_ref_known(v_t_4181_, 3);
v___x_4201_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4201_, 0, v_val_4199_);
lean_ctor_set(v___x_4201_, 1, v_init_4182_);
v___x_4202_ = lean_unsigned_to_nat(0u);
v___x_4203_ = lean_array_get_size(v_children_4200_);
v___x_4204_ = lean_nat_dec_lt(v___x_4202_, v___x_4203_);
if (v___x_4204_ == 0)
{
lean_dec_ref(v_children_4200_);
return v___x_4201_;
}
else
{
size_t v___x_4205_; size_t v___x_4206_; lean_object* v___x_4207_; 
v___x_4205_ = ((size_t)0ULL);
v___x_4206_ = lean_usize_of_nat(v___x_4203_);
v___x_4207_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg(v_children_4200_, v___x_4205_, v___x_4206_, v___x_4201_);
lean_dec_ref(v_children_4200_);
return v___x_4207_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_as_4208_, size_t v_i_4209_, size_t v_stop_4210_, lean_object* v_b_4211_){
_start:
{
uint8_t v___x_4212_; 
v___x_4212_ = lean_usize_dec_eq(v_i_4209_, v_stop_4210_);
if (v___x_4212_ == 0)
{
lean_object* v___x_4213_; lean_object* v___x_4214_; size_t v___x_4215_; size_t v___x_4216_; 
v___x_4213_ = lean_array_uget_borrowed(v_as_4208_, v_i_4209_);
lean_inc(v___x_4213_);
v___x_4214_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1___redArg(v___x_4213_, v_b_4211_);
v___x_4215_ = ((size_t)1ULL);
v___x_4216_ = lean_usize_add(v_i_4209_, v___x_4215_);
v_i_4209_ = v___x_4216_;
v_b_4211_ = v___x_4214_;
goto _start;
}
else
{
return v_b_4211_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_as_4218_, lean_object* v_i_4219_, lean_object* v_stop_4220_, lean_object* v_b_4221_){
_start:
{
size_t v_i_boxed_4222_; size_t v_stop_boxed_4223_; lean_object* v_res_4224_; 
v_i_boxed_4222_ = lean_unbox_usize(v_i_4219_);
lean_dec(v_i_4219_);
v_stop_boxed_4223_ = lean_unbox_usize(v_stop_4220_);
lean_dec(v_stop_4220_);
v_res_4224_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg(v_as_4218_, v_i_boxed_4222_, v_stop_boxed_4223_, v_b_4221_);
lean_dec_ref(v_as_4218_);
return v_res_4224_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0___redArg(lean_object* v_t_4225_, lean_object* v_init_4226_){
_start:
{
switch(lean_obj_tag(v_t_4225_))
{
case 0:
{
lean_object* v_tree_4227_; lean_object* v___x_4228_; 
v_tree_4227_ = lean_ctor_get(v_t_4225_, 1);
lean_inc_ref(v_tree_4227_);
lean_dec_ref_known(v_t_4225_, 2);
v___x_4228_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1___redArg(v_tree_4227_, v_init_4226_);
return v___x_4228_;
}
case 1:
{
lean_object* v_entry_x3f_4229_; lean_object* v_children_4230_; lean_object* v_s_4232_; 
v_entry_x3f_4229_ = lean_ctor_get(v_t_4225_, 1);
lean_inc(v_entry_x3f_4229_);
v_children_4230_ = lean_ctor_get(v_t_4225_, 2);
lean_inc_ref(v_children_4230_);
lean_dec_ref_known(v_t_4225_, 3);
if (lean_obj_tag(v_entry_x3f_4229_) == 1)
{
lean_object* v_val_4239_; lean_object* v_fst_4240_; lean_object* v___x_4242_; uint8_t v_isShared_4243_; uint8_t v_isSharedCheck_4247_; 
v_val_4239_ = lean_ctor_get(v_entry_x3f_4229_, 0);
lean_inc(v_val_4239_);
lean_dec_ref_known(v_entry_x3f_4229_, 1);
v_fst_4240_ = lean_ctor_get(v_val_4239_, 0);
v_isSharedCheck_4247_ = !lean_is_exclusive(v_val_4239_);
if (v_isSharedCheck_4247_ == 0)
{
lean_object* v_unused_4248_; 
v_unused_4248_ = lean_ctor_get(v_val_4239_, 1);
lean_dec(v_unused_4248_);
v___x_4242_ = v_val_4239_;
v_isShared_4243_ = v_isSharedCheck_4247_;
goto v_resetjp_4241_;
}
else
{
lean_inc(v_fst_4240_);
lean_dec(v_val_4239_);
v___x_4242_ = lean_box(0);
v_isShared_4243_ = v_isSharedCheck_4247_;
goto v_resetjp_4241_;
}
v_resetjp_4241_:
{
lean_object* v___x_4245_; 
if (v_isShared_4243_ == 0)
{
lean_ctor_set_tag(v___x_4242_, 1);
lean_ctor_set(v___x_4242_, 1, v_init_4226_);
v___x_4245_ = v___x_4242_;
goto v_reusejp_4244_;
}
else
{
lean_object* v_reuseFailAlloc_4246_; 
v_reuseFailAlloc_4246_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4246_, 0, v_fst_4240_);
lean_ctor_set(v_reuseFailAlloc_4246_, 1, v_init_4226_);
v___x_4245_ = v_reuseFailAlloc_4246_;
goto v_reusejp_4244_;
}
v_reusejp_4244_:
{
v_s_4232_ = v___x_4245_;
goto v___jp_4231_;
}
}
}
else
{
lean_dec(v_entry_x3f_4229_);
v_s_4232_ = v_init_4226_;
goto v___jp_4231_;
}
v___jp_4231_:
{
lean_object* v___x_4233_; lean_object* v___x_4234_; uint8_t v___x_4235_; 
v___x_4233_ = lean_unsigned_to_nat(0u);
v___x_4234_ = lean_array_get_size(v_children_4230_);
v___x_4235_ = lean_nat_dec_lt(v___x_4233_, v___x_4234_);
if (v___x_4235_ == 0)
{
lean_dec_ref(v_children_4230_);
return v_s_4232_;
}
else
{
size_t v___x_4236_; size_t v___x_4237_; lean_object* v___x_4238_; 
v___x_4236_ = ((size_t)0ULL);
v___x_4237_ = lean_usize_of_nat(v___x_4234_);
v___x_4238_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg(v_children_4230_, v___x_4236_, v___x_4237_, v_s_4232_);
lean_dec_ref(v_children_4230_);
return v___x_4238_;
}
}
}
default: 
{
lean_object* v_entry_x3f_4249_; lean_object* v_children_4250_; lean_object* v_s_4252_; 
v_entry_x3f_4249_ = lean_ctor_get(v_t_4225_, 1);
lean_inc(v_entry_x3f_4249_);
v_children_4250_ = lean_ctor_get(v_t_4225_, 2);
lean_inc_ref(v_children_4250_);
lean_dec_ref_known(v_t_4225_, 3);
if (lean_obj_tag(v_entry_x3f_4249_) == 1)
{
lean_object* v_val_4260_; lean_object* v_fst_4261_; lean_object* v___x_4263_; uint8_t v_isShared_4264_; uint8_t v_isSharedCheck_4268_; 
v_val_4260_ = lean_ctor_get(v_entry_x3f_4249_, 0);
lean_inc(v_val_4260_);
lean_dec_ref_known(v_entry_x3f_4249_, 1);
v_fst_4261_ = lean_ctor_get(v_val_4260_, 0);
v_isSharedCheck_4268_ = !lean_is_exclusive(v_val_4260_);
if (v_isSharedCheck_4268_ == 0)
{
lean_object* v_unused_4269_; 
v_unused_4269_ = lean_ctor_get(v_val_4260_, 1);
lean_dec(v_unused_4269_);
v___x_4263_ = v_val_4260_;
v_isShared_4264_ = v_isSharedCheck_4268_;
goto v_resetjp_4262_;
}
else
{
lean_inc(v_fst_4261_);
lean_dec(v_val_4260_);
v___x_4263_ = lean_box(0);
v_isShared_4264_ = v_isSharedCheck_4268_;
goto v_resetjp_4262_;
}
v_resetjp_4262_:
{
lean_object* v___x_4266_; 
if (v_isShared_4264_ == 0)
{
lean_ctor_set_tag(v___x_4263_, 1);
lean_ctor_set(v___x_4263_, 1, v_init_4226_);
v___x_4266_ = v___x_4263_;
goto v_reusejp_4265_;
}
else
{
lean_object* v_reuseFailAlloc_4267_; 
v_reuseFailAlloc_4267_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4267_, 0, v_fst_4261_);
lean_ctor_set(v_reuseFailAlloc_4267_, 1, v_init_4226_);
v___x_4266_ = v_reuseFailAlloc_4267_;
goto v_reusejp_4265_;
}
v_reusejp_4265_:
{
v_s_4252_ = v___x_4266_;
goto v___jp_4251_;
}
}
}
else
{
lean_dec(v_entry_x3f_4249_);
v_s_4252_ = v_init_4226_;
goto v___jp_4251_;
}
v___jp_4251_:
{
lean_object* v___x_4253_; lean_object* v___x_4254_; lean_object* v___x_4255_; uint8_t v___x_4256_; 
v___x_4253_ = lean_thunk_get_own(v_children_4250_);
lean_dec_ref(v_children_4250_);
v___x_4254_ = lean_unsigned_to_nat(0u);
v___x_4255_ = lean_array_get_size(v___x_4253_);
v___x_4256_ = lean_nat_dec_lt(v___x_4254_, v___x_4255_);
if (v___x_4256_ == 0)
{
lean_dec(v___x_4253_);
return v_s_4252_;
}
else
{
size_t v___x_4257_; size_t v___x_4258_; lean_object* v___x_4259_; 
v___x_4257_ = ((size_t)0ULL);
v___x_4258_ = lean_usize_of_nat(v___x_4255_);
v___x_4259_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg(v___x_4253_, v___x_4257_, v___x_4258_, v_s_4252_);
lean_dec(v___x_4253_);
return v___x_4259_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg(lean_object* v_as_4270_, size_t v_i_4271_, size_t v_stop_4272_, lean_object* v_b_4273_){
_start:
{
uint8_t v___x_4274_; 
v___x_4274_ = lean_usize_dec_eq(v_i_4271_, v_stop_4272_);
if (v___x_4274_ == 0)
{
lean_object* v___x_4275_; lean_object* v___x_4276_; size_t v___x_4277_; size_t v___x_4278_; 
v___x_4275_ = lean_array_uget_borrowed(v_as_4270_, v_i_4271_);
lean_inc(v___x_4275_);
v___x_4276_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0___redArg(v___x_4275_, v_b_4273_);
v___x_4277_ = ((size_t)1ULL);
v___x_4278_ = lean_usize_add(v_i_4271_, v___x_4277_);
v_i_4271_ = v___x_4278_;
v_b_4273_ = v___x_4276_;
goto _start;
}
else
{
return v_b_4273_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_as_4280_, lean_object* v_i_4281_, lean_object* v_stop_4282_, lean_object* v_b_4283_){
_start:
{
size_t v_i_boxed_4284_; size_t v_stop_boxed_4285_; lean_object* v_res_4286_; 
v_i_boxed_4284_ = lean_unbox_usize(v_i_4281_);
lean_dec(v_i_4281_);
v_stop_boxed_4285_ = lean_unbox_usize(v_stop_4282_);
lean_dec(v_stop_4282_);
v_res_4286_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg(v_as_4280_, v_i_boxed_4284_, v_stop_boxed_4285_, v_b_4283_);
lean_dec_ref(v_as_4280_);
return v_res_4286_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0___redArg(lean_object* v_t_4287_, lean_object* v_init_4288_){
_start:
{
lean_object* v_tree_4289_; lean_object* v___x_4290_; 
v_tree_4289_ = lean_ctor_get(v_t_4287_, 1);
lean_inc_ref(v_tree_4289_);
lean_dec_ref(v_t_4287_);
v___x_4290_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0___redArg(v_tree_4289_, v_init_4288_);
return v___x_4290_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_values___redArg(lean_object* v_t_4291_){
_start:
{
lean_object* v___x_4292_; lean_object* v___x_4293_; 
v___x_4292_ = lean_box(0);
v___x_4293_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0___redArg(v_t_4291_, v___x_4292_);
return v___x_4293_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_values(lean_object* v_00_u03b1_4294_, lean_object* v_t_4295_){
_start:
{
lean_object* v___x_4296_; 
v___x_4296_ = l_Lean_ImportedConsts_values___redArg(v_t_4295_);
return v___x_4296_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0(lean_object* v_00_u03b1_4297_, lean_object* v_t_4298_, lean_object* v_init_4299_){
_start:
{
lean_object* v___x_4300_; 
v___x_4300_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0___redArg(v_t_4298_, v_init_4299_);
return v___x_4300_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0(lean_object* v_00_u03b1_4301_, lean_object* v_t_4302_, lean_object* v_init_4303_){
_start:
{
lean_object* v___x_4304_; 
v___x_4304_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0___redArg(v_t_4302_, v_init_4303_);
return v___x_4304_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_4305_, lean_object* v_t_4306_, lean_object* v_init_4307_){
_start:
{
lean_object* v___x_4308_; 
v___x_4308_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1___redArg(v_t_4306_, v_init_4307_);
return v___x_4308_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_4309_, lean_object* v_as_4310_, size_t v_i_4311_, size_t v_stop_4312_, lean_object* v_b_4313_){
_start:
{
lean_object* v___x_4314_; 
v___x_4314_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg(v_as_4310_, v_i_4311_, v_stop_4312_, v_b_4313_);
return v___x_4314_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_4315_, lean_object* v_as_4316_, lean_object* v_i_4317_, lean_object* v_stop_4318_, lean_object* v_b_4319_){
_start:
{
size_t v_i_boxed_4320_; size_t v_stop_boxed_4321_; lean_object* v_res_4322_; 
v_i_boxed_4320_ = lean_unbox_usize(v_i_4317_);
lean_dec(v_i_4317_);
v_stop_boxed_4321_ = lean_unbox_usize(v_stop_4318_);
lean_dec(v_stop_4318_);
v_res_4322_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2(v_00_u03b1_4315_, v_as_4316_, v_i_boxed_4320_, v_stop_boxed_4321_, v_b_4319_);
lean_dec_ref(v_as_4316_);
return v_res_4322_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_4323_, lean_object* v_as_4324_, size_t v_i_4325_, size_t v_stop_4326_, lean_object* v_b_4327_){
_start:
{
lean_object* v___x_4328_; 
v___x_4328_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg(v_as_4324_, v_i_4325_, v_stop_4326_, v_b_4327_);
return v___x_4328_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_4329_, lean_object* v_as_4330_, lean_object* v_i_4331_, lean_object* v_stop_4332_, lean_object* v_b_4333_){
_start:
{
size_t v_i_boxed_4334_; size_t v_stop_boxed_4335_; lean_object* v_res_4336_; 
v_i_boxed_4334_ = lean_unbox_usize(v_i_4331_);
lean_dec(v_i_4331_);
v_stop_boxed_4335_ = lean_unbox_usize(v_stop_4332_);
lean_dec(v_stop_4332_);
v_res_4336_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_4329_, v_as_4330_, v_i_boxed_4334_, v_stop_boxed_4335_, v_b_4333_);
lean_dec_ref(v_as_4330_);
return v_res_4336_;
}
}
static lean_object* _init_l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_4340_; lean_object* v___x_4341_; lean_object* v___x_4342_; lean_object* v___x_4343_; lean_object* v___x_4344_; lean_object* v___x_4345_; 
v___x_4340_ = ((lean_object*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__2));
v___x_4341_ = lean_unsigned_to_nat(14u);
v___x_4342_ = lean_unsigned_to_nat(22u);
v___x_4343_ = ((lean_object*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__1));
v___x_4344_ = ((lean_object*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__0));
v___x_4345_ = l_mkPanicMessageWithDecl(v___x_4344_, v___x_4343_, v___x_4342_, v___x_4341_, v___x_4340_);
return v___x_4345_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0(lean_object* v_inst_4346_, lean_object* v_t_4347_, lean_object* v_n_4348_, lean_object* v_x_4349_){
_start:
{
lean_object* v___x_4350_; 
v___x_4350_ = l_Lean_ImportedConsts_find_x3f___redArg(v_t_4347_, v_n_4348_);
if (lean_obj_tag(v___x_4350_) == 0)
{
lean_object* v___x_4351_; lean_object* v___x_4352_; 
v___x_4351_ = lean_obj_once(&l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__3, &l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__3_once, _init_l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__3);
v___x_4352_ = l_panic___redArg(v_inst_4346_, v___x_4351_);
return v___x_4352_;
}
else
{
lean_object* v_val_4353_; 
v_val_4353_ = lean_ctor_get(v___x_4350_, 0);
lean_inc(v_val_4353_);
lean_dec_ref_known(v___x_4350_, 1);
return v_val_4353_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___boxed(lean_object* v_inst_4354_, lean_object* v_t_4355_, lean_object* v_n_4356_, lean_object* v_x_4357_){
_start:
{
lean_object* v_res_4358_; 
v_res_4358_ = l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0(v_inst_4354_, v_t_4355_, v_n_4356_, v_x_4357_);
lean_dec(v_inst_4354_);
return v_res_4358_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__1(lean_object* v_inst_4359_, lean_object* v_xs_4360_, lean_object* v_i_4361_){
_start:
{
lean_object* v___x_4362_; 
v___x_4362_ = l_Lean_ImportedConsts_find_x3f___redArg(v_xs_4360_, v_i_4361_);
if (lean_obj_tag(v___x_4362_) == 0)
{
lean_object* v___x_4363_; 
v___x_4363_ = l_outOfBounds___redArg(v_inst_4359_);
return v___x_4363_;
}
else
{
lean_object* v_val_4364_; 
v_val_4364_ = lean_ctor_get(v___x_4362_, 0);
lean_inc(v_val_4364_);
lean_dec_ref_known(v___x_4362_, 1);
return v_val_4364_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__1___boxed(lean_object* v_inst_4365_, lean_object* v_xs_4366_, lean_object* v_i_4367_){
_start:
{
lean_object* v_res_4368_; 
v_res_4368_ = l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__1(v_inst_4365_, v_xs_4366_, v_i_4367_);
lean_dec(v_inst_4365_);
return v_res_4368_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg(lean_object* v_inst_4371_){
_start:
{
lean_object* v___f_4372_; lean_object* v___f_4373_; lean_object* v___f_4374_; lean_object* v___x_4375_; 
v___f_4372_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_4372_, 0, v_inst_4371_);
v___f_4373_ = ((lean_object*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___closed__0));
v___f_4374_ = ((lean_object*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___closed__1));
v___x_4375_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4375_, 0, v___f_4372_);
lean_ctor_set(v___x_4375_, 1, v___f_4373_);
lean_ctor_set(v___x_4375_, 2, v___f_4374_);
return v___x_4375_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited(lean_object* v_00_u03b1_4376_, lean_object* v_inst_4377_){
_start:
{
lean_object* v___x_4378_; 
v___x_4378_ = l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg(v_inst_4377_);
return v___x_4378_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg___lam__0(lean_object* v_f_4379_, lean_object* v_n_4380_, lean_object* v_v_4381_){
_start:
{
lean_object* v___x_4382_; lean_object* v___x_4383_; 
v___x_4382_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4382_, 0, v_n_4380_);
lean_ctor_set(v___x_4382_, 1, v_v_4381_);
v___x_4383_ = lean_apply_1(v_f_4379_, v___x_4382_);
return v___x_4383_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg___lam__1(lean_object* v_inst_4384_, lean_object* v_t_4385_, lean_object* v_f_4386_){
_start:
{
lean_object* v___f_4387_; lean_object* v___x_4388_; 
v___f_4387_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg___lam__0), 3, 1);
lean_closure_set(v___f_4387_, 0, v_f_4386_);
v___x_4388_ = l_Lean_ImportedConsts_forM___redArg(v_inst_4384_, v_t_4385_, v___f_4387_);
return v___x_4388_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg(lean_object* v_inst_4389_){
_start:
{
lean_object* v___f_4390_; 
v___f_4390_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg___lam__1), 3, 1);
lean_closure_set(v___f_4390_, 0, v_inst_4389_);
return v___f_4390_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForMProdNameOfMonad(lean_object* v_m_4391_, lean_object* v_00_u03b1_4392_, lean_object* v_inst_4393_){
_start:
{
lean_object* v___f_4394_; 
v___f_4394_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg___lam__1), 3, 1);
lean_closure_set(v___f_4394_, 0, v_inst_4393_);
return v___f_4394_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__0(lean_object* v_toPure_4395_, lean_object* v_____do__lift_4396_){
_start:
{
if (lean_obj_tag(v_____do__lift_4396_) == 0)
{
lean_object* v_a_4397_; lean_object* v___x_4398_; 
v_a_4397_ = lean_ctor_get(v_____do__lift_4396_, 0);
lean_inc(v_a_4397_);
lean_dec_ref_known(v_____do__lift_4396_, 1);
v___x_4398_ = lean_apply_2(v_toPure_4395_, lean_box(0), v_a_4397_);
return v___x_4398_;
}
else
{
lean_object* v_a_4399_; lean_object* v_snd_4400_; lean_object* v___x_4401_; 
v_a_4399_ = lean_ctor_get(v_____do__lift_4396_, 0);
lean_inc(v_a_4399_);
lean_dec_ref_known(v_____do__lift_4396_, 1);
v_snd_4400_ = lean_ctor_get(v_a_4399_, 1);
lean_inc(v_snd_4400_);
lean_dec(v_a_4399_);
v___x_4401_ = lean_apply_2(v_toPure_4395_, lean_box(0), v_snd_4400_);
return v___x_4401_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__1(lean_object* v_toPure_4402_, lean_object* v_____do__lift_4403_){
_start:
{
if (lean_obj_tag(v_____do__lift_4403_) == 0)
{
lean_object* v_a_4404_; lean_object* v___x_4406_; uint8_t v_isShared_4407_; uint8_t v_isSharedCheck_4412_; 
v_a_4404_ = lean_ctor_get(v_____do__lift_4403_, 0);
v_isSharedCheck_4412_ = !lean_is_exclusive(v_____do__lift_4403_);
if (v_isSharedCheck_4412_ == 0)
{
v___x_4406_ = v_____do__lift_4403_;
v_isShared_4407_ = v_isSharedCheck_4412_;
goto v_resetjp_4405_;
}
else
{
lean_inc(v_a_4404_);
lean_dec(v_____do__lift_4403_);
v___x_4406_ = lean_box(0);
v_isShared_4407_ = v_isSharedCheck_4412_;
goto v_resetjp_4405_;
}
v_resetjp_4405_:
{
lean_object* v___x_4409_; 
if (v_isShared_4407_ == 0)
{
v___x_4409_ = v___x_4406_;
goto v_reusejp_4408_;
}
else
{
lean_object* v_reuseFailAlloc_4411_; 
v_reuseFailAlloc_4411_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4411_, 0, v_a_4404_);
v___x_4409_ = v_reuseFailAlloc_4411_;
goto v_reusejp_4408_;
}
v_reusejp_4408_:
{
lean_object* v___x_4410_; 
v___x_4410_ = lean_apply_2(v_toPure_4402_, lean_box(0), v___x_4409_);
return v___x_4410_;
}
}
}
else
{
lean_object* v_a_4413_; lean_object* v___x_4415_; uint8_t v_isShared_4416_; uint8_t v_isSharedCheck_4423_; 
v_a_4413_ = lean_ctor_get(v_____do__lift_4403_, 0);
v_isSharedCheck_4423_ = !lean_is_exclusive(v_____do__lift_4403_);
if (v_isSharedCheck_4423_ == 0)
{
v___x_4415_ = v_____do__lift_4403_;
v_isShared_4416_ = v_isSharedCheck_4423_;
goto v_resetjp_4414_;
}
else
{
lean_inc(v_a_4413_);
lean_dec(v_____do__lift_4403_);
v___x_4415_ = lean_box(0);
v_isShared_4416_ = v_isSharedCheck_4423_;
goto v_resetjp_4414_;
}
v_resetjp_4414_:
{
lean_object* v___x_4417_; lean_object* v___x_4418_; lean_object* v___x_4420_; 
v___x_4417_ = lean_box(0);
v___x_4418_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4418_, 0, v___x_4417_);
lean_ctor_set(v___x_4418_, 1, v_a_4413_);
if (v_isShared_4416_ == 0)
{
lean_ctor_set(v___x_4415_, 0, v___x_4418_);
v___x_4420_ = v___x_4415_;
goto v_reusejp_4419_;
}
else
{
lean_object* v_reuseFailAlloc_4422_; 
v_reuseFailAlloc_4422_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4422_, 0, v___x_4418_);
v___x_4420_ = v_reuseFailAlloc_4422_;
goto v_reusejp_4419_;
}
v_reusejp_4419_:
{
lean_object* v___x_4421_; 
v___x_4421_ = lean_apply_2(v_toPure_4402_, lean_box(0), v___x_4420_);
return v___x_4421_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__2(lean_object* v___y_4424_, lean_object* v_toBind_4425_, lean_object* v___f_4426_, lean_object* v_n_4427_, lean_object* v_v_4428_, lean_object* v___y_4429_){
_start:
{
lean_object* v___x_4430_; lean_object* v___x_4431_; lean_object* v___x_4432_; 
v___x_4430_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4430_, 0, v_n_4427_);
lean_ctor_set(v___x_4430_, 1, v_v_4428_);
v___x_4431_ = lean_apply_2(v___y_4424_, v___x_4430_, v___y_4429_);
v___x_4432_ = lean_apply_4(v_toBind_4425_, lean_box(0), lean_box(0), v___x_4431_, v___f_4426_);
return v___x_4432_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__3(lean_object* v_inst_4433_, lean_object* v_00_u03b2_4434_, lean_object* v___y_4435_, lean_object* v___y_4436_, lean_object* v___y_4437_){
_start:
{
lean_object* v___f_4438_; lean_object* v___f_4439_; lean_object* v___f_4440_; lean_object* v___f_4441_; lean_object* v___x_4442_; lean_object* v___x_4443_; lean_object* v___x_4444_; lean_object* v___x_4445_; lean_object* v___x_4446_; lean_object* v___x_4447_; lean_object* v___f_4448_; lean_object* v___f_4449_; lean_object* v___f_4450_; lean_object* v___f_4451_; lean_object* v___x_4452_; lean_object* v___x_4453_; lean_object* v___x_4454_; lean_object* v___x_4455_; lean_object* v___x_4456_; lean_object* v___x_4457_; lean_object* v_toApplicative_4458_; lean_object* v_toBind_4459_; lean_object* v_toPure_4460_; lean_object* v___f_4461_; lean_object* v___f_4462_; lean_object* v___f_4463_; lean_object* v___x_138__overap_4464_; lean_object* v___x_4465_; lean_object* v___x_4466_; 
lean_inc_ref_n(v_inst_4433_, 7);
v___f_4438_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__1), 5, 1);
lean_closure_set(v___f_4438_, 0, v_inst_4433_);
v___f_4439_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__4), 5, 1);
lean_closure_set(v___f_4439_, 0, v_inst_4433_);
v___f_4440_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__7), 5, 1);
lean_closure_set(v___f_4440_, 0, v_inst_4433_);
v___f_4441_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__9), 5, 1);
lean_closure_set(v___f_4441_, 0, v_inst_4433_);
v___x_4442_ = lean_alloc_closure((void*)(l_ExceptT_map), 7, 3);
lean_closure_set(v___x_4442_, 0, lean_box(0));
lean_closure_set(v___x_4442_, 1, lean_box(0));
lean_closure_set(v___x_4442_, 2, v_inst_4433_);
v___x_4443_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4443_, 0, v___x_4442_);
lean_ctor_set(v___x_4443_, 1, v___f_4438_);
v___x_4444_ = lean_alloc_closure((void*)(l_ExceptT_pure), 5, 3);
lean_closure_set(v___x_4444_, 0, lean_box(0));
lean_closure_set(v___x_4444_, 1, lean_box(0));
lean_closure_set(v___x_4444_, 2, v_inst_4433_);
v___x_4445_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4445_, 0, v___x_4443_);
lean_ctor_set(v___x_4445_, 1, v___x_4444_);
lean_ctor_set(v___x_4445_, 2, v___f_4439_);
lean_ctor_set(v___x_4445_, 3, v___f_4440_);
lean_ctor_set(v___x_4445_, 4, v___f_4441_);
v___x_4446_ = lean_alloc_closure((void*)(l_ExceptT_bind), 7, 3);
lean_closure_set(v___x_4446_, 0, lean_box(0));
lean_closure_set(v___x_4446_, 1, lean_box(0));
lean_closure_set(v___x_4446_, 2, v_inst_4433_);
v___x_4447_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4447_, 0, v___x_4445_);
lean_ctor_set(v___x_4447_, 1, v___x_4446_);
lean_inc_ref_n(v___x_4447_, 6);
v___f_4448_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_4448_, 0, v___x_4447_);
v___f_4449_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_4449_, 0, v___x_4447_);
v___f_4450_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_4450_, 0, v___x_4447_);
v___f_4451_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_4451_, 0, v___x_4447_);
v___x_4452_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_4452_, 0, lean_box(0));
lean_closure_set(v___x_4452_, 1, lean_box(0));
lean_closure_set(v___x_4452_, 2, v___x_4447_);
v___x_4453_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4453_, 0, v___x_4452_);
lean_ctor_set(v___x_4453_, 1, v___f_4448_);
v___x_4454_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_4454_, 0, lean_box(0));
lean_closure_set(v___x_4454_, 1, lean_box(0));
lean_closure_set(v___x_4454_, 2, v___x_4447_);
v___x_4455_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4455_, 0, v___x_4453_);
lean_ctor_set(v___x_4455_, 1, v___x_4454_);
lean_ctor_set(v___x_4455_, 2, v___f_4449_);
lean_ctor_set(v___x_4455_, 3, v___f_4450_);
lean_ctor_set(v___x_4455_, 4, v___f_4451_);
v___x_4456_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_4456_, 0, lean_box(0));
lean_closure_set(v___x_4456_, 1, lean_box(0));
lean_closure_set(v___x_4456_, 2, v___x_4447_);
v___x_4457_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4457_, 0, v___x_4455_);
lean_ctor_set(v___x_4457_, 1, v___x_4456_);
v_toApplicative_4458_ = lean_ctor_get(v_inst_4433_, 0);
lean_inc_ref(v_toApplicative_4458_);
v_toBind_4459_ = lean_ctor_get(v_inst_4433_, 1);
lean_inc_n(v_toBind_4459_, 2);
lean_dec_ref(v_inst_4433_);
v_toPure_4460_ = lean_ctor_get(v_toApplicative_4458_, 1);
lean_inc_n(v_toPure_4460_, 2);
lean_dec_ref(v_toApplicative_4458_);
v___f_4461_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__0), 2, 1);
lean_closure_set(v___f_4461_, 0, v_toPure_4460_);
v___f_4462_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__1), 2, 1);
lean_closure_set(v___f_4462_, 0, v_toPure_4460_);
v___f_4463_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__2), 6, 3);
lean_closure_set(v___f_4463_, 0, v___y_4437_);
lean_closure_set(v___f_4463_, 1, v_toBind_4459_);
lean_closure_set(v___f_4463_, 2, v___f_4462_);
v___x_138__overap_4464_ = l_Lean_ImportedConsts_forM___redArg(v___x_4457_, v___y_4435_, v___f_4463_);
v___x_4465_ = lean_apply_1(v___x_138__overap_4464_, v___y_4436_);
v___x_4466_ = lean_apply_4(v_toBind_4459_, lean_box(0), lean_box(0), v___x_4465_, v___f_4461_);
return v___x_4466_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg(lean_object* v_inst_4467_){
_start:
{
lean_object* v___f_4468_; 
v___f_4468_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__3), 5, 1);
lean_closure_set(v___f_4468_, 0, v_inst_4467_);
return v___f_4468_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad(lean_object* v_m_4469_, lean_object* v_00_u03b1_4470_, lean_object* v_inst_4471_){
_start:
{
lean_object* v___f_4472_; 
v___f_4472_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__3), 5, 1);
lean_closure_set(v___f_4472_, 0, v_inst_4471_);
return v___f_4472_;
}
}
lean_object* runtime_initialize_Init_System_IO(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Option_BasicAux(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Name(uint8_t builtin);
lean_object* runtime_initialize_Std_Data_HashMap_Basic(uint8_t builtin);
lean_object* runtime_initialize_Std_Data_HashSet_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_QSort(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ByteArray_Extra(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Log2(uint8_t builtin);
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
res = runtime_initialize_Init_Data_ByteArray_Extra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Log2(builtin);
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
lean_object* initialize_Init_Data_ByteArray_Extra(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Log2(uint8_t builtin);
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
res = initialize_Init_Data_ByteArray_Extra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Log2(builtin);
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
