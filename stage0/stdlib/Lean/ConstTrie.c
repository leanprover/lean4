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
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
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
switch(lean_ptr_tag(v_t_11_))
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
if (lean_ptr_tag(v_x_237_) == 1)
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
if (lean_ptr_tag(v_x_244_) == 1)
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
switch(lean_ptr_tag(v_x_251_))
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
switch(lean_ptr_tag(v_x_258_))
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
if (!lean_is_scalar(v_val_x3f_266_))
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
else
{
lean_object* v___x_268_; 
v___x_268_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_268_, 0, v_key_265_);
lean_ctor_set(v___x_268_, 1, v_children_267_);
return v___x_268_;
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
switch(lean_ptr_tag(v_t_368_))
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
if (!lean_is_scalar(v___x_378_))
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
else
{
lean_object* v___x_379_; 
lean_dec(v___x_376_);
v___x_379_ = lean_box(0);
return v___x_379_;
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
if (!lean_is_scalar(v___x_479_))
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
else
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
if (!lean_is_scalar(v_fst_508_))
{
lean_object* v_val_509_; 
v_val_509_ = lean_ctor_get(v_fst_508_, 0);
lean_inc(v_val_509_);
lean_dec_ref_known(v_fst_508_, 1);
return v_val_509_;
}
else
{
return v___x_503_;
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
switch(lean_ptr_tag(v_t_551_))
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
if (!lean_is_scalar(v_x_595_))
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
else
{
uint8_t v___x_596_; 
v___x_596_ = 0;
return v___x_596_;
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
if (!lean_is_scalar(v_x_631_))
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
else
{
return v_x_630_;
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
lean_object* v_xs_666_; lean_object* v_es_667_; lean_object* v___x_668_; lean_object* v_source_669_; lean_object* v_target_670_; lean_object* v___x_671_; lean_object* v___x_672_; 
v_xs_666_ = lean_ensure_exclusive_array(v_source_662_);
v_es_667_ = lean_array_fget_borrowed(v_xs_666_, v_i_661_);
v___x_668_ = lean_box(0);
v_source_669_ = lean_array_fset_exclusive_no_dec(v_xs_666_, v_i_661_, v___x_668_);
v_target_670_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3_spec__5___redArg(v_target_663_, v_es_667_);
v___x_671_ = lean_unsigned_to_nat(1u);
v___x_672_ = lean_nat_add(v_i_661_, v___x_671_);
lean_dec(v_i_661_);
v_i_661_ = v___x_672_;
v_source_662_ = v_source_669_;
v_target_663_ = v_target_670_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2___redArg(lean_object* v_data_674_){
_start:
{
lean_object* v___x_675_; lean_object* v___x_676_; lean_object* v_nbuckets_677_; lean_object* v___x_678_; lean_object* v___x_679_; lean_object* v___x_680_; lean_object* v___x_681_; lean_object* v___x_682_; 
v___x_675_ = lean_array_get_size(v_data_674_);
v___x_676_ = lean_unsigned_to_nat(2u);
v_nbuckets_677_ = lean_nat_mul(v___x_675_, v___x_676_);
v___x_678_ = lean_unsigned_to_nat(0u);
v___x_679_ = lean_box(0);
v___x_680_ = lean_mk_array(v_nbuckets_677_, v___x_679_);
v___x_681_ = lean_array_propagate_mark(v_data_674_, v___x_680_);
v___x_682_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3___redArg(v___x_678_, v_data_674_, v___x_681_);
return v___x_682_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1___redArg(lean_object* v_m_683_, lean_object* v_a_684_, lean_object* v_b_685_){
_start:
{
lean_object* v_size_686_; lean_object* v_buckets_687_; lean_object* v___x_688_; uint64_t v___y_690_; 
v_size_686_ = lean_ctor_get(v_m_683_, 0);
v_buckets_687_ = lean_ctor_get(v_m_683_, 1);
v___x_688_ = lean_array_get_size(v_buckets_687_);
if (lean_obj_tag(v_a_684_) == 0)
{
uint64_t v___x_727_; 
v___x_727_ = 1723ULL;
v___y_690_ = v___x_727_;
goto v___jp_689_;
}
else
{
uint64_t v_hash_728_; 
v_hash_728_ = lean_ctor_get_uint64(v_a_684_, sizeof(void*)*2);
v___y_690_ = v_hash_728_;
goto v___jp_689_;
}
v___jp_689_:
{
uint64_t v___x_691_; uint64_t v___x_692_; uint64_t v_fold_693_; uint64_t v___x_694_; uint64_t v___x_695_; uint64_t v___x_696_; size_t v___x_697_; size_t v___x_698_; size_t v___x_699_; size_t v___x_700_; size_t v___x_701_; lean_object* v_bkt_702_; uint8_t v___x_703_; 
v___x_691_ = 32ULL;
v___x_692_ = lean_uint64_shift_right(v___y_690_, v___x_691_);
v_fold_693_ = lean_uint64_xor(v___y_690_, v___x_692_);
v___x_694_ = 16ULL;
v___x_695_ = lean_uint64_shift_right(v_fold_693_, v___x_694_);
v___x_696_ = lean_uint64_xor(v_fold_693_, v___x_695_);
v___x_697_ = lean_uint64_to_usize(v___x_696_);
v___x_698_ = lean_usize_of_nat(v___x_688_);
v___x_699_ = ((size_t)1ULL);
v___x_700_ = lean_usize_sub(v___x_698_, v___x_699_);
v___x_701_ = lean_usize_land(v___x_697_, v___x_700_);
v_bkt_702_ = lean_array_uget_borrowed(v_buckets_687_, v___x_701_);
v___x_703_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg(v_a_684_, v_bkt_702_);
if (v___x_703_ == 0)
{
lean_object* v___x_705_; uint8_t v_isShared_706_; uint8_t v_isSharedCheck_724_; 
lean_inc_ref(v_buckets_687_);
lean_inc(v_size_686_);
v_isSharedCheck_724_ = !lean_is_exclusive(v_m_683_);
if (v_isSharedCheck_724_ == 0)
{
lean_object* v_unused_725_; lean_object* v_unused_726_; 
v_unused_725_ = lean_ctor_get(v_m_683_, 1);
lean_dec(v_unused_725_);
v_unused_726_ = lean_ctor_get(v_m_683_, 0);
lean_dec(v_unused_726_);
v___x_705_ = v_m_683_;
v_isShared_706_ = v_isSharedCheck_724_;
goto v_resetjp_704_;
}
else
{
lean_dec(v_m_683_);
v___x_705_ = lean_box(0);
v_isShared_706_ = v_isSharedCheck_724_;
goto v_resetjp_704_;
}
v_resetjp_704_:
{
lean_object* v___x_707_; lean_object* v_size_x27_708_; lean_object* v___x_709_; lean_object* v_buckets_x27_710_; lean_object* v___x_711_; lean_object* v___x_712_; lean_object* v___x_713_; lean_object* v___x_714_; lean_object* v___x_715_; uint8_t v___x_716_; 
v___x_707_ = lean_unsigned_to_nat(1u);
v_size_x27_708_ = lean_nat_add(v_size_686_, v___x_707_);
lean_dec(v_size_686_);
lean_inc(v_bkt_702_);
v___x_709_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_709_, 0, v_a_684_);
lean_ctor_set(v___x_709_, 1, v_b_685_);
lean_ctor_set(v___x_709_, 2, v_bkt_702_);
v_buckets_x27_710_ = lean_array_uset(v_buckets_687_, v___x_701_, v___x_709_);
v___x_711_ = lean_unsigned_to_nat(4u);
v___x_712_ = lean_nat_mul(v_size_x27_708_, v___x_711_);
v___x_713_ = lean_unsigned_to_nat(3u);
v___x_714_ = lean_nat_div(v___x_712_, v___x_713_);
lean_dec(v___x_712_);
v___x_715_ = lean_array_get_size(v_buckets_x27_710_);
v___x_716_ = lean_nat_dec_le(v___x_714_, v___x_715_);
lean_dec(v___x_714_);
if (v___x_716_ == 0)
{
lean_object* v_val_717_; lean_object* v___x_719_; 
v_val_717_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2___redArg(v_buckets_x27_710_);
if (v_isShared_706_ == 0)
{
lean_ctor_set(v___x_705_, 1, v_val_717_);
lean_ctor_set(v___x_705_, 0, v_size_x27_708_);
v___x_719_ = v___x_705_;
goto v_reusejp_718_;
}
else
{
lean_object* v_reuseFailAlloc_720_; 
v_reuseFailAlloc_720_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_720_, 0, v_size_x27_708_);
lean_ctor_set(v_reuseFailAlloc_720_, 1, v_val_717_);
v___x_719_ = v_reuseFailAlloc_720_;
goto v_reusejp_718_;
}
v_reusejp_718_:
{
return v___x_719_;
}
}
else
{
lean_object* v___x_722_; 
if (v_isShared_706_ == 0)
{
lean_ctor_set(v___x_705_, 1, v_buckets_x27_710_);
lean_ctor_set(v___x_705_, 0, v_size_x27_708_);
v___x_722_ = v___x_705_;
goto v_reusejp_721_;
}
else
{
lean_object* v_reuseFailAlloc_723_; 
v_reuseFailAlloc_723_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_723_, 0, v_size_x27_708_);
lean_ctor_set(v_reuseFailAlloc_723_, 1, v_buckets_x27_710_);
v___x_722_ = v_reuseFailAlloc_723_;
goto v_reusejp_721_;
}
v_reusejp_721_:
{
return v___x_722_;
}
}
}
}
else
{
lean_dec(v_b_685_);
lean_dec(v_a_684_);
return v_m_683_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4___lam__0(lean_object* v_cur_731_, lean_object* v_cs_x3f_732_){
_start:
{
lean_object* v___y_734_; 
if (!lean_is_scalar(v_cs_x3f_732_))
{
lean_object* v_val_738_; 
v_val_738_ = lean_ctor_get(v_cs_x3f_732_, 0);
lean_inc(v_val_738_);
lean_dec_ref_known(v_cs_x3f_732_, 1);
v___y_734_ = v_val_738_;
goto v___jp_733_;
}
else
{
lean_object* v___x_737_; 
v___x_737_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4___lam__0___closed__0));
v___y_734_ = v___x_737_;
goto v___jp_733_;
}
v___jp_733_:
{
lean_object* v___x_735_; lean_object* v___x_736_; 
v___x_735_ = lean_array_push(v___y_734_, v_cur_731_);
v___x_736_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_736_, 0, v___x_735_);
return v___x_736_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4(lean_object* v_cur_739_, lean_object* v_a_740_, lean_object* v_x_741_){
_start:
{
if (!lean_is_scalar(v_x_741_))
{
lean_object* v_key_746_; lean_object* v_value_747_; lean_object* v_tail_748_; lean_object* v___x_750_; uint8_t v_isShared_751_; uint8_t v_isSharedCheck_763_; 
v_key_746_ = lean_ctor_get(v_x_741_, 0);
v_value_747_ = lean_ctor_get(v_x_741_, 1);
v_tail_748_ = lean_ctor_get(v_x_741_, 2);
v_isSharedCheck_763_ = !lean_is_exclusive(v_x_741_);
if (v_isSharedCheck_763_ == 0)
{
v___x_750_ = v_x_741_;
v_isShared_751_ = v_isSharedCheck_763_;
goto v_resetjp_749_;
}
else
{
lean_inc(v_tail_748_);
lean_inc(v_value_747_);
lean_inc(v_key_746_);
lean_dec(v_x_741_);
v___x_750_ = lean_box(0);
v_isShared_751_ = v_isSharedCheck_763_;
goto v_resetjp_749_;
}
v_resetjp_749_:
{
uint8_t v___x_752_; 
v___x_752_ = lean_name_eq(v_key_746_, v_a_740_);
if (v___x_752_ == 0)
{
lean_object* v_tail_753_; lean_object* v___x_755_; 
v_tail_753_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4(v_cur_739_, v_a_740_, v_tail_748_);
if (v_isShared_751_ == 0)
{
lean_ctor_set(v___x_750_, 2, v_tail_753_);
v___x_755_ = v___x_750_;
goto v_reusejp_754_;
}
else
{
lean_object* v_reuseFailAlloc_756_; 
v_reuseFailAlloc_756_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_756_, 0, v_key_746_);
lean_ctor_set(v_reuseFailAlloc_756_, 1, v_value_747_);
lean_ctor_set(v_reuseFailAlloc_756_, 2, v_tail_753_);
v___x_755_ = v_reuseFailAlloc_756_;
goto v_reusejp_754_;
}
v_reusejp_754_:
{
return v___x_755_;
}
}
else
{
lean_object* v___x_757_; lean_object* v___x_758_; lean_object* v_val_759_; lean_object* v___x_761_; 
lean_dec(v_key_746_);
v___x_757_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_757_, 0, v_value_747_);
v___x_758_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4___lam__0(v_cur_739_, v___x_757_);
v_val_759_ = lean_ctor_get(v___x_758_, 0);
lean_inc(v_val_759_);
lean_dec(v___x_758_);
if (v_isShared_751_ == 0)
{
lean_ctor_set(v___x_750_, 1, v_val_759_);
lean_ctor_set(v___x_750_, 0, v_a_740_);
v___x_761_ = v___x_750_;
goto v_reusejp_760_;
}
else
{
lean_object* v_reuseFailAlloc_762_; 
v_reuseFailAlloc_762_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_762_, 0, v_a_740_);
lean_ctor_set(v_reuseFailAlloc_762_, 1, v_val_759_);
lean_ctor_set(v_reuseFailAlloc_762_, 2, v_tail_748_);
v___x_761_ = v_reuseFailAlloc_762_;
goto v_reusejp_760_;
}
v_reusejp_760_:
{
return v___x_761_;
}
}
}
}
else
{
lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v_val_744_; lean_object* v___x_745_; 
v___x_742_ = lean_box(0);
v___x_743_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4___lam__0(v_cur_739_, v___x_742_);
v_val_744_ = lean_ctor_get(v___x_743_, 0);
lean_inc(v_val_744_);
lean_dec(v___x_743_);
v___x_745_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_745_, 0, v_a_740_);
lean_ctor_set(v___x_745_, 1, v_val_744_);
lean_ctor_set(v___x_745_, 2, v_x_741_);
return v___x_745_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2(lean_object* v_cur_764_, lean_object* v_m_765_, lean_object* v_a_766_){
_start:
{
lean_object* v___y_768_; size_t v___y_769_; lean_object* v___y_770_; lean_object* v___y_771_; lean_object* v_size_774_; lean_object* v_buckets_775_; lean_object* v___x_777_; uint8_t v_isShared_778_; uint8_t v_isSharedCheck_822_; 
v_size_774_ = lean_ctor_get(v_m_765_, 0);
v_buckets_775_ = lean_ctor_get(v_m_765_, 1);
v_isSharedCheck_822_ = !lean_is_exclusive(v_m_765_);
if (v_isSharedCheck_822_ == 0)
{
v___x_777_ = v_m_765_;
v_isShared_778_ = v_isSharedCheck_822_;
goto v_resetjp_776_;
}
else
{
lean_inc(v_buckets_775_);
lean_inc(v_size_774_);
lean_dec(v_m_765_);
v___x_777_ = lean_box(0);
v_isShared_778_ = v_isSharedCheck_822_;
goto v_resetjp_776_;
}
v___jp_767_:
{
lean_object* v___x_772_; lean_object* v___x_773_; 
v___x_772_ = lean_array_uset(v___y_768_, v___y_769_, v___y_770_);
v___x_773_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_773_, 0, v___y_771_);
lean_ctor_set(v___x_773_, 1, v___x_772_);
return v___x_773_;
}
v_resetjp_776_:
{
lean_object* v___x_779_; uint64_t v___y_781_; 
v___x_779_ = lean_array_get_size(v_buckets_775_);
if (lean_obj_tag(v_a_766_) == 0)
{
uint64_t v___x_820_; 
v___x_820_ = 1723ULL;
v___y_781_ = v___x_820_;
goto v___jp_780_;
}
else
{
uint64_t v_hash_821_; 
v_hash_821_ = lean_ctor_get_uint64(v_a_766_, sizeof(void*)*2);
v___y_781_ = v_hash_821_;
goto v___jp_780_;
}
v___jp_780_:
{
uint64_t v___x_782_; uint64_t v___x_783_; uint64_t v_fold_784_; uint64_t v___x_785_; uint64_t v___x_786_; uint64_t v___x_787_; size_t v___x_788_; size_t v___x_789_; size_t v___x_790_; size_t v___x_791_; size_t v___x_792_; lean_object* v_bkt_793_; uint8_t v___x_794_; 
v___x_782_ = 32ULL;
v___x_783_ = lean_uint64_shift_right(v___y_781_, v___x_782_);
v_fold_784_ = lean_uint64_xor(v___y_781_, v___x_783_);
v___x_785_ = 16ULL;
v___x_786_ = lean_uint64_shift_right(v_fold_784_, v___x_785_);
v___x_787_ = lean_uint64_xor(v_fold_784_, v___x_786_);
v___x_788_ = lean_uint64_to_usize(v___x_787_);
v___x_789_ = lean_usize_of_nat(v___x_779_);
v___x_790_ = ((size_t)1ULL);
v___x_791_ = lean_usize_sub(v___x_789_, v___x_790_);
v___x_792_ = lean_usize_land(v___x_788_, v___x_791_);
v_bkt_793_ = lean_array_uget_borrowed(v_buckets_775_, v___x_792_);
v___x_794_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg(v_a_766_, v_bkt_793_);
if (v___x_794_ == 0)
{
lean_object* v___x_795_; lean_object* v___x_796_; lean_object* v___x_797_; lean_object* v_size_x27_798_; lean_object* v___x_799_; lean_object* v_buckets_x27_800_; lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v___x_803_; lean_object* v___x_804_; lean_object* v___x_805_; uint8_t v___x_806_; 
v___x_795_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4___lam__0___closed__0));
v___x_796_ = lean_array_push(v___x_795_, v_cur_764_);
v___x_797_ = lean_unsigned_to_nat(1u);
v_size_x27_798_ = lean_nat_add(v_size_774_, v___x_797_);
lean_dec(v_size_774_);
lean_inc(v_bkt_793_);
v___x_799_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_799_, 0, v_a_766_);
lean_ctor_set(v___x_799_, 1, v___x_796_);
lean_ctor_set(v___x_799_, 2, v_bkt_793_);
v_buckets_x27_800_ = lean_array_uset(v_buckets_775_, v___x_792_, v___x_799_);
v___x_801_ = lean_unsigned_to_nat(4u);
v___x_802_ = lean_nat_mul(v_size_x27_798_, v___x_801_);
v___x_803_ = lean_unsigned_to_nat(3u);
v___x_804_ = lean_nat_div(v___x_802_, v___x_803_);
lean_dec(v___x_802_);
v___x_805_ = lean_array_get_size(v_buckets_x27_800_);
v___x_806_ = lean_nat_dec_le(v___x_804_, v___x_805_);
lean_dec(v___x_804_);
if (v___x_806_ == 0)
{
lean_object* v_val_807_; lean_object* v___x_809_; 
v_val_807_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2___redArg(v_buckets_x27_800_);
if (v_isShared_778_ == 0)
{
lean_ctor_set(v___x_777_, 1, v_val_807_);
lean_ctor_set(v___x_777_, 0, v_size_x27_798_);
v___x_809_ = v___x_777_;
goto v_reusejp_808_;
}
else
{
lean_object* v_reuseFailAlloc_810_; 
v_reuseFailAlloc_810_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_810_, 0, v_size_x27_798_);
lean_ctor_set(v_reuseFailAlloc_810_, 1, v_val_807_);
v___x_809_ = v_reuseFailAlloc_810_;
goto v_reusejp_808_;
}
v_reusejp_808_:
{
return v___x_809_;
}
}
else
{
lean_object* v___x_812_; 
if (v_isShared_778_ == 0)
{
lean_ctor_set(v___x_777_, 1, v_buckets_x27_800_);
lean_ctor_set(v___x_777_, 0, v_size_x27_798_);
v___x_812_ = v___x_777_;
goto v_reusejp_811_;
}
else
{
lean_object* v_reuseFailAlloc_813_; 
v_reuseFailAlloc_813_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_813_, 0, v_size_x27_798_);
lean_ctor_set(v_reuseFailAlloc_813_, 1, v_buckets_x27_800_);
v___x_812_ = v_reuseFailAlloc_813_;
goto v_reusejp_811_;
}
v_reusejp_811_:
{
return v___x_812_;
}
}
}
else
{
lean_object* v___x_814_; lean_object* v_buckets_x27_815_; lean_object* v_bkt_x27_816_; uint8_t v___x_817_; 
lean_inc(v_bkt_793_);
lean_del_object(v___x_777_);
v___x_814_ = lean_box(0);
v_buckets_x27_815_ = lean_array_uset(v_buckets_775_, v___x_792_, v___x_814_);
lean_inc(v_a_766_);
v_bkt_x27_816_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4(v_cur_764_, v_a_766_, v_bkt_793_);
v___x_817_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg(v_a_766_, v_bkt_x27_816_);
lean_dec(v_a_766_);
if (v___x_817_ == 0)
{
lean_object* v___x_818_; lean_object* v___x_819_; 
v___x_818_ = lean_unsigned_to_nat(1u);
v___x_819_ = lean_nat_sub(v_size_774_, v___x_818_);
lean_dec(v_size_774_);
v___y_768_ = v_buckets_x27_815_;
v___y_769_ = v___x_792_;
v___y_770_ = v_bkt_x27_816_;
v___y_771_ = v___x_819_;
goto v___jp_767_;
}
else
{
v___y_768_ = v_buckets_x27_815_;
v___y_769_ = v___x_792_;
v___y_770_ = v_bkt_x27_816_;
v___y_771_ = v_size_774_;
goto v___jp_767_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName___redArg(lean_object* v_b_823_, lean_object* v_cur_824_){
_start:
{
lean_object* v___x_825_; uint8_t v___x_826_; 
v___x_825_ = lean_box(0);
v___x_826_ = lean_name_eq(v_cur_824_, v___x_825_);
if (v___x_826_ == 0)
{
lean_object* v_values_827_; lean_object* v_seen_828_; lean_object* v_children_829_; uint8_t v___x_830_; 
v_values_827_ = lean_ctor_get(v_b_823_, 0);
v_seen_828_ = lean_ctor_get(v_b_823_, 1);
v_children_829_ = lean_ctor_get(v_b_823_, 2);
v___x_830_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0___redArg(v_seen_828_, v_cur_824_);
if (v___x_830_ == 0)
{
lean_object* v___x_832_; uint8_t v_isShared_833_; uint8_t v_isSharedCheck_844_; 
lean_inc_ref(v_children_829_);
lean_inc_ref(v_seen_828_);
lean_inc_ref(v_values_827_);
v_isSharedCheck_844_ = !lean_is_exclusive(v_b_823_);
if (v_isSharedCheck_844_ == 0)
{
lean_object* v_unused_845_; lean_object* v_unused_846_; lean_object* v_unused_847_; 
v_unused_845_ = lean_ctor_get(v_b_823_, 2);
lean_dec(v_unused_845_);
v_unused_846_ = lean_ctor_get(v_b_823_, 1);
lean_dec(v_unused_846_);
v_unused_847_ = lean_ctor_get(v_b_823_, 0);
lean_dec(v_unused_847_);
v___x_832_ = v_b_823_;
v_isShared_833_ = v_isSharedCheck_844_;
goto v_resetjp_831_;
}
else
{
lean_dec(v_b_823_);
v___x_832_ = lean_box(0);
v_isShared_833_ = v_isSharedCheck_844_;
goto v_resetjp_831_;
}
v_resetjp_831_:
{
lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v___y_837_; 
v___x_834_ = lean_box(0);
lean_inc(v_cur_824_);
v___x_835_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1___redArg(v_seen_828_, v_cur_824_, v___x_834_);
if (lean_obj_tag(v_cur_824_) == 0)
{
v___y_837_ = v_cur_824_;
goto v___jp_836_;
}
else
{
lean_object* v_pre_843_; 
v_pre_843_ = lean_ctor_get(v_cur_824_, 0);
lean_inc(v_pre_843_);
v___y_837_ = v_pre_843_;
goto v___jp_836_;
}
v___jp_836_:
{
lean_object* v___x_838_; lean_object* v___x_840_; 
lean_inc(v___y_837_);
v___x_838_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2(v_cur_824_, v_children_829_, v___y_837_);
if (v_isShared_833_ == 0)
{
lean_ctor_set(v___x_832_, 2, v___x_838_);
lean_ctor_set(v___x_832_, 1, v___x_835_);
v___x_840_ = v___x_832_;
goto v_reusejp_839_;
}
else
{
lean_object* v_reuseFailAlloc_842_; 
v_reuseFailAlloc_842_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_842_, 0, v_values_827_);
lean_ctor_set(v_reuseFailAlloc_842_, 1, v___x_835_);
lean_ctor_set(v_reuseFailAlloc_842_, 2, v___x_838_);
v___x_840_ = v_reuseFailAlloc_842_;
goto v_reusejp_839_;
}
v_reusejp_839_:
{
v_b_823_ = v___x_840_;
v_cur_824_ = v___y_837_;
goto _start;
}
}
}
}
else
{
lean_dec(v_cur_824_);
return v_b_823_;
}
}
else
{
lean_dec(v_cur_824_);
return v_b_823_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName(lean_object* v_00_u03b1_848_, lean_object* v_b_849_, lean_object* v_cur_850_){
_start:
{
lean_object* v___x_851_; 
v___x_851_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName___redArg(v_b_849_, v_cur_850_);
return v___x_851_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0(lean_object* v_00_u03b2_852_, lean_object* v_m_853_, lean_object* v_a_854_){
_start:
{
uint8_t v___x_855_; 
v___x_855_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0___redArg(v_m_853_, v_a_854_);
return v___x_855_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0___boxed(lean_object* v_00_u03b2_856_, lean_object* v_m_857_, lean_object* v_a_858_){
_start:
{
uint8_t v_res_859_; lean_object* v_r_860_; 
v_res_859_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0(v_00_u03b2_856_, v_m_857_, v_a_858_);
lean_dec(v_a_858_);
lean_dec_ref(v_m_857_);
v_r_860_ = lean_box(v_res_859_);
return v_r_860_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1(lean_object* v_00_u03b2_861_, lean_object* v_m_862_, lean_object* v_a_863_, lean_object* v_b_864_){
_start:
{
lean_object* v___x_865_; 
v___x_865_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1___redArg(v_m_862_, v_a_863_, v_b_864_);
return v___x_865_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0(lean_object* v_00_u03b2_866_, lean_object* v_a_867_, lean_object* v_x_868_){
_start:
{
uint8_t v___x_869_; 
v___x_869_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg(v_a_867_, v_x_868_);
return v___x_869_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___boxed(lean_object* v_00_u03b2_870_, lean_object* v_a_871_, lean_object* v_x_872_){
_start:
{
uint8_t v_res_873_; lean_object* v_r_874_; 
v_res_873_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0(v_00_u03b2_870_, v_a_871_, v_x_872_);
lean_dec(v_x_872_);
lean_dec(v_a_871_);
v_r_874_ = lean_box(v_res_873_);
return v_r_874_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2(lean_object* v_00_u03b2_875_, lean_object* v_data_876_){
_start:
{
lean_object* v___x_877_; 
v___x_877_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2___redArg(v_data_876_);
return v___x_877_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_878_, lean_object* v_i_879_, lean_object* v_source_880_, lean_object* v_target_881_){
_start:
{
lean_object* v___x_882_; 
v___x_882_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3___redArg(v_i_879_, v_source_880_, v_target_881_);
return v___x_882_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3_spec__5(lean_object* v_00_u03b2_883_, lean_object* v_x_884_, lean_object* v_x_885_){
_start:
{
lean_object* v___x_886_; 
v___x_886_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3_spec__5___redArg(v_x_884_, v_x_885_);
return v___x_886_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___redArg(lean_object* v_a_887_, lean_object* v_x_888_){
_start:
{
if (!lean_is_scalar(v_x_888_))
{
lean_object* v_key_890_; lean_object* v_value_891_; lean_object* v_tail_892_; uint8_t v___x_893_; 
v_key_890_ = lean_ctor_get(v_x_888_, 0);
v_value_891_ = lean_ctor_get(v_x_888_, 1);
v_tail_892_ = lean_ctor_get(v_x_888_, 2);
v___x_893_ = lean_name_eq(v_key_890_, v_a_887_);
if (v___x_893_ == 0)
{
v_x_888_ = v_tail_892_;
goto _start;
}
else
{
lean_object* v___x_895_; 
lean_inc(v_value_891_);
v___x_895_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_895_, 0, v_value_891_);
return v___x_895_;
}
}
else
{
lean_object* v___x_889_; 
v___x_889_ = lean_box(0);
return v___x_889_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___redArg___boxed(lean_object* v_a_896_, lean_object* v_x_897_){
_start:
{
lean_object* v_res_898_; 
v_res_898_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___redArg(v_a_896_, v_x_897_);
lean_dec(v_x_897_);
lean_dec(v_a_896_);
return v_res_898_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg(lean_object* v_m_899_, lean_object* v_a_900_){
_start:
{
lean_object* v_buckets_901_; lean_object* v___x_902_; uint64_t v___y_904_; 
v_buckets_901_ = lean_ctor_get(v_m_899_, 1);
v___x_902_ = lean_array_get_size(v_buckets_901_);
if (lean_obj_tag(v_a_900_) == 0)
{
uint64_t v___x_918_; 
v___x_918_ = 1723ULL;
v___y_904_ = v___x_918_;
goto v___jp_903_;
}
else
{
uint64_t v_hash_919_; 
v_hash_919_ = lean_ctor_get_uint64(v_a_900_, sizeof(void*)*2);
v___y_904_ = v_hash_919_;
goto v___jp_903_;
}
v___jp_903_:
{
uint64_t v___x_905_; uint64_t v___x_906_; uint64_t v_fold_907_; uint64_t v___x_908_; uint64_t v___x_909_; uint64_t v___x_910_; size_t v___x_911_; size_t v___x_912_; size_t v___x_913_; size_t v___x_914_; size_t v___x_915_; lean_object* v___x_916_; lean_object* v___x_917_; 
v___x_905_ = 32ULL;
v___x_906_ = lean_uint64_shift_right(v___y_904_, v___x_905_);
v_fold_907_ = lean_uint64_xor(v___y_904_, v___x_906_);
v___x_908_ = 16ULL;
v___x_909_ = lean_uint64_shift_right(v_fold_907_, v___x_908_);
v___x_910_ = lean_uint64_xor(v_fold_907_, v___x_909_);
v___x_911_ = lean_uint64_to_usize(v___x_910_);
v___x_912_ = lean_usize_of_nat(v___x_902_);
v___x_913_ = ((size_t)1ULL);
v___x_914_ = lean_usize_sub(v___x_912_, v___x_913_);
v___x_915_ = lean_usize_land(v___x_911_, v___x_914_);
v___x_916_ = lean_array_uget_borrowed(v_buckets_901_, v___x_915_);
v___x_917_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___redArg(v_a_900_, v___x_916_);
return v___x_917_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg___boxed(lean_object* v_m_920_, lean_object* v_a_921_){
_start:
{
lean_object* v_res_922_; 
v_res_922_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg(v_m_920_, v_a_921_);
lean_dec(v_a_921_);
lean_dec_ref(v_m_920_);
return v_res_922_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3___redArg(lean_object* v_hi_923_, lean_object* v_pivot_924_, lean_object* v_as_925_, lean_object* v_i_926_, lean_object* v_k_927_){
_start:
{
uint64_t v___y_929_; uint64_t v___y_930_; uint64_t v___y_941_; lean_object* v___y_942_; uint64_t v___y_946_; lean_object* v___y_949_; uint8_t v___x_952_; 
v___x_952_ = lean_nat_dec_lt(v_k_927_, v_hi_923_);
if (v___x_952_ == 0)
{
lean_object* v___x_953_; lean_object* v___x_954_; 
lean_dec(v_k_927_);
v___x_953_ = lean_array_fswap(v_as_925_, v_i_926_, v_hi_923_);
v___x_954_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_954_, 0, v_i_926_);
lean_ctor_set(v___x_954_, 1, v___x_953_);
return v___x_954_;
}
else
{
lean_object* v___x_955_; lean_object* v_key_956_; 
v___x_955_ = lean_array_fget_borrowed(v_as_925_, v_k_927_);
v_key_956_ = lean_ctor_get(v___x_955_, 0);
lean_inc(v_key_956_);
v___y_949_ = v_key_956_;
goto v___jp_948_;
}
v___jp_928_:
{
uint8_t v___x_931_; 
v___x_931_ = lean_uint64_dec_lt(v___y_929_, v___y_930_);
if (v___x_931_ == 0)
{
lean_object* v___x_932_; lean_object* v___x_933_; 
v___x_932_ = lean_unsigned_to_nat(1u);
v___x_933_ = lean_nat_add(v_k_927_, v___x_932_);
lean_dec(v_k_927_);
v_k_927_ = v___x_933_;
goto _start;
}
else
{
lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; 
v___x_935_ = lean_array_fswap(v_as_925_, v_i_926_, v_k_927_);
v___x_936_ = lean_unsigned_to_nat(1u);
v___x_937_ = lean_nat_add(v_i_926_, v___x_936_);
lean_dec(v_i_926_);
v___x_938_ = lean_nat_add(v_k_927_, v___x_936_);
lean_dec(v_k_927_);
v_as_925_ = v___x_935_;
v_i_926_ = v___x_937_;
v_k_927_ = v___x_938_;
goto _start;
}
}
v___jp_940_:
{
if (lean_obj_tag(v___y_942_) == 0)
{
uint64_t v___x_943_; 
v___x_943_ = 1723ULL;
v___y_929_ = v___y_941_;
v___y_930_ = v___x_943_;
goto v___jp_928_;
}
else
{
uint64_t v_hash_944_; 
v_hash_944_ = lean_ctor_get_uint64(v___y_942_, sizeof(void*)*2);
v___y_929_ = v___y_941_;
v___y_930_ = v_hash_944_;
goto v___jp_928_;
}
}
v___jp_945_:
{
lean_object* v_key_947_; 
v_key_947_ = lean_ctor_get(v_pivot_924_, 0);
v___y_941_ = v___y_946_;
v___y_942_ = v_key_947_;
goto v___jp_940_;
}
v___jp_948_:
{
if (lean_obj_tag(v___y_949_) == 0)
{
uint64_t v___x_950_; 
v___x_950_ = 1723ULL;
v___y_946_ = v___x_950_;
goto v___jp_945_;
}
else
{
uint64_t v_hash_951_; 
v_hash_951_ = lean_ctor_get_uint64(v___y_949_, sizeof(void*)*2);
lean_dec(v___y_949_);
v___y_946_ = v_hash_951_;
goto v___jp_945_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3___redArg___boxed(lean_object* v_hi_957_, lean_object* v_pivot_958_, lean_object* v_as_959_, lean_object* v_i_960_, lean_object* v_k_961_){
_start:
{
lean_object* v_res_962_; 
v_res_962_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3___redArg(v_hi_957_, v_pivot_958_, v_as_959_, v_i_960_, v_k_961_);
lean_dec_ref(v_pivot_958_);
lean_dec(v_hi_957_);
return v_res_962_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg___lam__0(lean_object* v_c_u2081_963_, lean_object* v_c_u2082_964_){
_start:
{
uint64_t v___y_966_; lean_object* v___y_967_; uint64_t v___y_973_; lean_object* v___y_976_; lean_object* v_key_979_; 
v_key_979_ = lean_ctor_get(v_c_u2081_963_, 0);
v___y_976_ = v_key_979_;
goto v___jp_975_;
v___jp_965_:
{
if (lean_obj_tag(v___y_967_) == 0)
{
uint64_t v___x_968_; uint8_t v___x_969_; 
v___x_968_ = 1723ULL;
v___x_969_ = lean_uint64_dec_lt(v___y_966_, v___x_968_);
return v___x_969_;
}
else
{
uint64_t v_hash_970_; uint8_t v___x_971_; 
v_hash_970_ = lean_ctor_get_uint64(v___y_967_, sizeof(void*)*2);
v___x_971_ = lean_uint64_dec_lt(v___y_966_, v_hash_970_);
return v___x_971_;
}
}
v___jp_972_:
{
lean_object* v_key_974_; 
v_key_974_ = lean_ctor_get(v_c_u2082_964_, 0);
v___y_966_ = v___y_973_;
v___y_967_ = v_key_974_;
goto v___jp_965_;
}
v___jp_975_:
{
if (lean_obj_tag(v___y_976_) == 0)
{
uint64_t v___x_977_; 
v___x_977_ = 1723ULL;
v___y_973_ = v___x_977_;
goto v___jp_972_;
}
else
{
uint64_t v_hash_978_; 
v_hash_978_ = lean_ctor_get_uint64(v___y_976_, sizeof(void*)*2);
v___y_973_ = v_hash_978_;
goto v___jp_972_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg___lam__0___boxed(lean_object* v_c_u2081_980_, lean_object* v_c_u2082_981_){
_start:
{
uint8_t v_res_982_; lean_object* v_r_983_; 
v_res_982_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg___lam__0(v_c_u2081_980_, v_c_u2082_981_);
lean_dec_ref(v_c_u2082_981_);
lean_dec_ref(v_c_u2081_980_);
v_r_983_ = lean_box(v_res_982_);
return v_r_983_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg(lean_object* v_n_984_, lean_object* v_as_985_, lean_object* v_lo_986_, lean_object* v_hi_987_){
_start:
{
lean_object* v___y_989_; uint8_t v___x_999_; 
v___x_999_ = lean_nat_dec_lt(v_lo_986_, v_hi_987_);
if (v___x_999_ == 0)
{
lean_dec(v_lo_986_);
return v_as_985_;
}
else
{
lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v_mid_1002_; lean_object* v___y_1004_; lean_object* v___y_1010_; lean_object* v___x_1015_; lean_object* v___x_1016_; uint8_t v___x_1017_; 
v___x_1000_ = lean_nat_add(v_lo_986_, v_hi_987_);
v___x_1001_ = lean_unsigned_to_nat(1u);
v_mid_1002_ = lean_nat_shiftr(v___x_1000_, v___x_1001_);
lean_dec(v___x_1000_);
v___x_1015_ = lean_array_fget_borrowed(v_as_985_, v_mid_1002_);
v___x_1016_ = lean_array_fget_borrowed(v_as_985_, v_lo_986_);
v___x_1017_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg___lam__0(v___x_1015_, v___x_1016_);
if (v___x_1017_ == 0)
{
v___y_1010_ = v_as_985_;
goto v___jp_1009_;
}
else
{
lean_object* v___x_1018_; 
v___x_1018_ = lean_array_fswap(v_as_985_, v_lo_986_, v_mid_1002_);
v___y_1010_ = v___x_1018_;
goto v___jp_1009_;
}
v___jp_1003_:
{
lean_object* v___x_1005_; lean_object* v___x_1006_; uint8_t v___x_1007_; 
v___x_1005_ = lean_array_fget_borrowed(v___y_1004_, v_mid_1002_);
v___x_1006_ = lean_array_fget_borrowed(v___y_1004_, v_hi_987_);
v___x_1007_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg___lam__0(v___x_1005_, v___x_1006_);
if (v___x_1007_ == 0)
{
lean_dec(v_mid_1002_);
v___y_989_ = v___y_1004_;
goto v___jp_988_;
}
else
{
lean_object* v___x_1008_; 
v___x_1008_ = lean_array_fswap(v___y_1004_, v_mid_1002_, v_hi_987_);
lean_dec(v_mid_1002_);
v___y_989_ = v___x_1008_;
goto v___jp_988_;
}
}
v___jp_1009_:
{
lean_object* v___x_1011_; lean_object* v___x_1012_; uint8_t v___x_1013_; 
v___x_1011_ = lean_array_fget_borrowed(v___y_1010_, v_hi_987_);
v___x_1012_ = lean_array_fget_borrowed(v___y_1010_, v_lo_986_);
v___x_1013_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg___lam__0(v___x_1011_, v___x_1012_);
if (v___x_1013_ == 0)
{
v___y_1004_ = v___y_1010_;
goto v___jp_1003_;
}
else
{
lean_object* v___x_1014_; 
v___x_1014_ = lean_array_fswap(v___y_1010_, v_lo_986_, v_hi_987_);
v___y_1004_ = v___x_1014_;
goto v___jp_1003_;
}
}
}
v___jp_988_:
{
lean_object* v_pivot_990_; lean_object* v___x_991_; lean_object* v_fst_992_; lean_object* v_snd_993_; uint8_t v___x_994_; 
v_pivot_990_ = lean_array_fget(v___y_989_, v_hi_987_);
lean_inc_n(v_lo_986_, 2);
v___x_991_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3___redArg(v_hi_987_, v_pivot_990_, v___y_989_, v_lo_986_, v_lo_986_);
lean_dec(v_pivot_990_);
v_fst_992_ = lean_ctor_get(v___x_991_, 0);
lean_inc(v_fst_992_);
v_snd_993_ = lean_ctor_get(v___x_991_, 1);
lean_inc(v_snd_993_);
lean_dec_ref(v___x_991_);
v___x_994_ = lean_nat_dec_le(v_hi_987_, v_fst_992_);
if (v___x_994_ == 0)
{
lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___x_997_; 
v___x_995_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg(v_n_984_, v_snd_993_, v_lo_986_, v_fst_992_);
v___x_996_ = lean_unsigned_to_nat(1u);
v___x_997_ = lean_nat_add(v_fst_992_, v___x_996_);
lean_dec(v_fst_992_);
v_as_985_ = v___x_995_;
v_lo_986_ = v___x_997_;
goto _start;
}
else
{
lean_dec(v_fst_992_);
lean_dec(v_lo_986_);
return v_snd_993_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg___boxed(lean_object* v_n_1019_, lean_object* v_as_1020_, lean_object* v_lo_1021_, lean_object* v_hi_1022_){
_start:
{
lean_object* v_res_1023_; 
v_res_1023_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg(v_n_1019_, v_as_1020_, v_lo_1021_, v_hi_1022_);
lean_dec(v_hi_1022_);
lean_dec(v_n_1019_);
return v_res_1023_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg(lean_object* v_b_1024_, lean_object* v_key_1025_, lean_object* v_x_1026_){
_start:
{
lean_object* v_zero_1027_; uint8_t v_isZero_1028_; 
v_zero_1027_ = lean_unsigned_to_nat(0u);
v_isZero_1028_ = lean_nat_dec_eq(v_x_1026_, v_zero_1027_);
if (v_isZero_1028_ == 1)
{
lean_object* v_values_1029_; lean_object* v___x_1030_; lean_object* v___x_1031_; lean_object* v___x_1032_; 
v_values_1029_ = lean_ctor_get(v_b_1024_, 0);
v___x_1030_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg(v_values_1029_, v_key_1025_);
v___x_1031_ = ((lean_object*)(l_Lean_instInhabitedConstTrie___redArg___closed__0));
v___x_1032_ = l_Lean_ConstTrie_mk___redArg(v_key_1025_, v___x_1030_, v___x_1031_);
lean_dec(v___x_1030_);
return v___x_1032_;
}
else
{
lean_object* v_values_1033_; lean_object* v_children_1034_; lean_object* v___y_1036_; lean_object* v___y_1040_; lean_object* v___y_1041_; lean_object* v___y_1042_; lean_object* v___y_1043_; lean_object* v___y_1046_; lean_object* v___y_1047_; lean_object* v___y_1048_; lean_object* v___y_1049_; lean_object* v_one_1051_; lean_object* v_n_1052_; lean_object* v___y_1054_; lean_object* v___x_1062_; 
v_values_1033_ = lean_ctor_get(v_b_1024_, 0);
v_children_1034_ = lean_ctor_get(v_b_1024_, 2);
v_one_1051_ = lean_unsigned_to_nat(1u);
v_n_1052_ = lean_nat_sub(v_x_1026_, v_one_1051_);
v___x_1062_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg(v_children_1034_, v_key_1025_);
if (!lean_is_scalar(v___x_1062_))
{
lean_object* v_val_1064_; 
v_val_1064_ = lean_ctor_get(v___x_1062_, 0);
lean_inc(v_val_1064_);
lean_dec_ref_known(v___x_1062_, 1);
v___y_1054_ = v_val_1064_;
goto v___jp_1053_;
}
else
{
lean_object* v___x_1063_; 
v___x_1063_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4___lam__0___closed__0));
v___y_1054_ = v___x_1063_;
goto v___jp_1053_;
}
v___jp_1035_:
{
lean_object* v___x_1037_; lean_object* v___x_1038_; 
v___x_1037_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg(v_values_1033_, v_key_1025_);
v___x_1038_ = l_Lean_ConstTrie_mk___redArg(v_key_1025_, v___x_1037_, v___y_1036_);
lean_dec(v___x_1037_);
return v___x_1038_;
}
v___jp_1039_:
{
lean_object* v___x_1044_; 
v___x_1044_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg(v___y_1041_, v___y_1042_, v___y_1040_, v___y_1043_);
lean_dec(v___y_1043_);
lean_dec(v___y_1041_);
v___y_1036_ = v___x_1044_;
goto v___jp_1035_;
}
v___jp_1045_:
{
uint8_t v___x_1050_; 
v___x_1050_ = lean_nat_dec_le(v___y_1049_, v___y_1046_);
if (v___x_1050_ == 0)
{
lean_dec(v___y_1046_);
lean_inc(v___y_1049_);
v___y_1040_ = v___y_1049_;
v___y_1041_ = v___y_1047_;
v___y_1042_ = v___y_1048_;
v___y_1043_ = v___y_1049_;
goto v___jp_1039_;
}
else
{
v___y_1040_ = v___y_1049_;
v___y_1041_ = v___y_1047_;
v___y_1042_ = v___y_1048_;
v___y_1043_ = v___y_1046_;
goto v___jp_1039_;
}
}
v___jp_1053_:
{
size_t v_sz_1055_; size_t v___x_1056_; lean_object* v_children_1057_; lean_object* v___x_1058_; uint8_t v___x_1059_; 
v_sz_1055_ = lean_array_size(v___y_1054_);
v___x_1056_ = ((size_t)0ULL);
v_children_1057_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1___redArg(v_b_1024_, v_n_1052_, v_sz_1055_, v___x_1056_, v___y_1054_);
lean_dec(v_n_1052_);
v___x_1058_ = lean_array_get_size(v_children_1057_);
v___x_1059_ = lean_nat_dec_eq(v___x_1058_, v_zero_1027_);
if (v___x_1059_ == 0)
{
lean_object* v___x_1060_; uint8_t v___x_1061_; 
v___x_1060_ = lean_nat_sub(v___x_1058_, v_one_1051_);
v___x_1061_ = lean_nat_dec_le(v_zero_1027_, v___x_1060_);
if (v___x_1061_ == 0)
{
lean_inc(v___x_1060_);
v___y_1046_ = v___x_1060_;
v___y_1047_ = v___x_1058_;
v___y_1048_ = v_children_1057_;
v___y_1049_ = v___x_1060_;
goto v___jp_1045_;
}
else
{
v___y_1046_ = v___x_1060_;
v___y_1047_ = v___x_1058_;
v___y_1048_ = v_children_1057_;
v___y_1049_ = v_zero_1027_;
goto v___jp_1045_;
}
}
else
{
v___y_1036_ = v_children_1057_;
goto v___jp_1035_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1___redArg(lean_object* v_b_1065_, lean_object* v_n_1066_, size_t v_sz_1067_, size_t v_i_1068_, lean_object* v_bs_1069_){
_start:
{
uint8_t v___x_1070_; 
v___x_1070_ = lean_usize_dec_lt(v_i_1068_, v_sz_1067_);
if (v___x_1070_ == 0)
{
return v_bs_1069_;
}
else
{
lean_object* v_v_1071_; lean_object* v___x_1072_; lean_object* v_bs_x27_1073_; lean_object* v___x_1074_; size_t v___x_1075_; size_t v___x_1076_; lean_object* v___x_1077_; 
v_v_1071_ = lean_array_uget(v_bs_1069_, v_i_1068_);
v___x_1072_ = lean_unsigned_to_nat(0u);
v_bs_x27_1073_ = lean_array_uset(v_bs_1069_, v_i_1068_, v___x_1072_);
v___x_1074_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg(v_b_1065_, v_v_1071_, v_n_1066_);
v___x_1075_ = ((size_t)1ULL);
v___x_1076_ = lean_usize_add(v_i_1068_, v___x_1075_);
v___x_1077_ = lean_array_uset(v_bs_x27_1073_, v_i_1068_, v___x_1074_);
v_i_1068_ = v___x_1076_;
v_bs_1069_ = v___x_1077_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1___redArg___boxed(lean_object* v_b_1079_, lean_object* v_n_1080_, lean_object* v_sz_1081_, lean_object* v_i_1082_, lean_object* v_bs_1083_){
_start:
{
size_t v_sz_boxed_1084_; size_t v_i_boxed_1085_; lean_object* v_res_1086_; 
v_sz_boxed_1084_ = lean_unbox_usize(v_sz_1081_);
lean_dec(v_sz_1081_);
v_i_boxed_1085_ = lean_unbox_usize(v_i_1082_);
lean_dec(v_i_1082_);
v_res_1086_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1___redArg(v_b_1079_, v_n_1080_, v_sz_boxed_1084_, v_i_boxed_1085_, v_bs_1083_);
lean_dec(v_n_1080_);
lean_dec_ref(v_b_1079_);
return v_res_1086_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg___boxed(lean_object* v_b_1087_, lean_object* v_key_1088_, lean_object* v_x_1089_){
_start:
{
lean_object* v_res_1090_; 
v_res_1090_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg(v_b_1087_, v_key_1088_, v_x_1089_);
lean_dec(v_x_1089_);
lean_dec_ref(v_b_1087_);
return v_res_1090_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie(lean_object* v_00_u03b1_1091_, lean_object* v_b_1092_, lean_object* v_key_1093_, lean_object* v_x_1094_){
_start:
{
lean_object* v___x_1095_; 
v___x_1095_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg(v_b_1092_, v_key_1093_, v_x_1094_);
return v___x_1095_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___boxed(lean_object* v_00_u03b1_1096_, lean_object* v_b_1097_, lean_object* v_key_1098_, lean_object* v_x_1099_){
_start:
{
lean_object* v_res_1100_; 
v_res_1100_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie(v_00_u03b1_1096_, v_b_1097_, v_key_1098_, v_x_1099_);
lean_dec(v_x_1099_);
lean_dec_ref(v_b_1097_);
return v_res_1100_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0(lean_object* v_00_u03b2_1101_, lean_object* v_m_1102_, lean_object* v_a_1103_){
_start:
{
lean_object* v___x_1104_; 
v___x_1104_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg(v_m_1102_, v_a_1103_);
return v___x_1104_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___boxed(lean_object* v_00_u03b2_1105_, lean_object* v_m_1106_, lean_object* v_a_1107_){
_start:
{
lean_object* v_res_1108_; 
v_res_1108_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0(v_00_u03b2_1105_, v_m_1106_, v_a_1107_);
lean_dec(v_a_1107_);
lean_dec_ref(v_m_1106_);
return v_res_1108_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1(lean_object* v_00_u03b1_1109_, lean_object* v_b_1110_, lean_object* v_n_1111_, size_t v_sz_1112_, size_t v_i_1113_, lean_object* v_bs_1114_){
_start:
{
lean_object* v___x_1115_; 
v___x_1115_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1___redArg(v_b_1110_, v_n_1111_, v_sz_1112_, v_i_1113_, v_bs_1114_);
return v___x_1115_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1___boxed(lean_object* v_00_u03b1_1116_, lean_object* v_b_1117_, lean_object* v_n_1118_, lean_object* v_sz_1119_, lean_object* v_i_1120_, lean_object* v_bs_1121_){
_start:
{
size_t v_sz_boxed_1122_; size_t v_i_boxed_1123_; lean_object* v_res_1124_; 
v_sz_boxed_1122_ = lean_unbox_usize(v_sz_1119_);
lean_dec(v_sz_1119_);
v_i_boxed_1123_ = lean_unbox_usize(v_i_1120_);
lean_dec(v_i_1120_);
v_res_1124_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1(v_00_u03b1_1116_, v_b_1117_, v_n_1118_, v_sz_boxed_1122_, v_i_boxed_1123_, v_bs_1121_);
lean_dec(v_n_1118_);
lean_dec_ref(v_b_1117_);
return v_res_1124_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2(lean_object* v_00_u03b1_1125_, lean_object* v_n_1126_, lean_object* v_as_1127_, lean_object* v_lo_1128_, lean_object* v_hi_1129_, lean_object* v_w_1130_, lean_object* v_hlo_1131_, lean_object* v_hhi_1132_){
_start:
{
lean_object* v___x_1133_; 
v___x_1133_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg(v_n_1126_, v_as_1127_, v_lo_1128_, v_hi_1129_);
return v___x_1133_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___boxed(lean_object* v_00_u03b1_1134_, lean_object* v_n_1135_, lean_object* v_as_1136_, lean_object* v_lo_1137_, lean_object* v_hi_1138_, lean_object* v_w_1139_, lean_object* v_hlo_1140_, lean_object* v_hhi_1141_){
_start:
{
lean_object* v_res_1142_; 
v_res_1142_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2(v_00_u03b1_1134_, v_n_1135_, v_as_1136_, v_lo_1137_, v_hi_1138_, v_w_1139_, v_hlo_1140_, v_hhi_1141_);
lean_dec(v_hi_1138_);
lean_dec(v_n_1135_);
return v_res_1142_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0(lean_object* v_00_u03b2_1143_, lean_object* v_a_1144_, lean_object* v_x_1145_){
_start:
{
lean_object* v___x_1146_; 
v___x_1146_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___redArg(v_a_1144_, v_x_1145_);
return v___x_1146_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1147_, lean_object* v_a_1148_, lean_object* v_x_1149_){
_start:
{
lean_object* v_res_1150_; 
v_res_1150_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0(v_00_u03b2_1147_, v_a_1148_, v_x_1149_);
lean_dec(v_x_1149_);
lean_dec(v_a_1148_);
return v_res_1150_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3(lean_object* v_00_u03b1_1151_, lean_object* v_n_1152_, lean_object* v_lo_1153_, lean_object* v_hi_1154_, lean_object* v_hhi_1155_, lean_object* v_pivot_1156_, lean_object* v_as_1157_, lean_object* v_i_1158_, lean_object* v_k_1159_, lean_object* v_ilo_1160_, lean_object* v_ik_1161_, lean_object* v_w_1162_){
_start:
{
lean_object* v___x_1163_; 
v___x_1163_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3___redArg(v_hi_1154_, v_pivot_1156_, v_as_1157_, v_i_1158_, v_k_1159_);
return v___x_1163_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3___boxed(lean_object* v_00_u03b1_1164_, lean_object* v_n_1165_, lean_object* v_lo_1166_, lean_object* v_hi_1167_, lean_object* v_hhi_1168_, lean_object* v_pivot_1169_, lean_object* v_as_1170_, lean_object* v_i_1171_, lean_object* v_k_1172_, lean_object* v_ilo_1173_, lean_object* v_ik_1174_, lean_object* v_w_1175_){
_start:
{
lean_object* v_res_1176_; 
v_res_1176_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3(v_00_u03b1_1164_, v_n_1165_, v_lo_1166_, v_hi_1167_, v_hhi_1168_, v_pivot_1169_, v_as_1170_, v_i_1171_, v_k_1172_, v_ilo_1173_, v_ik_1174_, v_w_1175_);
lean_dec_ref(v_pivot_1169_);
lean_dec(v_hi_1167_);
lean_dec(v_lo_1166_);
lean_dec(v_n_1165_);
return v_res_1176_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound_spec__0(lean_object* v_as_1177_, size_t v_i_1178_, size_t v_stop_1179_, lean_object* v_b_1180_){
_start:
{
lean_object* v___y_1182_; uint8_t v___x_1186_; 
v___x_1186_ = lean_usize_dec_eq(v_i_1178_, v_stop_1179_);
if (v___x_1186_ == 0)
{
lean_object* v___x_1187_; lean_object* v___x_1188_; uint8_t v___x_1189_; 
v___x_1187_ = lean_array_uget_borrowed(v_as_1177_, v_i_1178_);
v___x_1188_ = l_Lean_Name_getNumParts(v___x_1187_);
v___x_1189_ = lean_nat_dec_le(v_b_1180_, v___x_1188_);
if (v___x_1189_ == 0)
{
lean_dec(v___x_1188_);
v___y_1182_ = v_b_1180_;
goto v___jp_1181_;
}
else
{
lean_dec(v_b_1180_);
v___y_1182_ = v___x_1188_;
goto v___jp_1181_;
}
}
else
{
return v_b_1180_;
}
v___jp_1181_:
{
size_t v___x_1183_; size_t v___x_1184_; 
v___x_1183_ = ((size_t)1ULL);
v___x_1184_ = lean_usize_add(v_i_1178_, v___x_1183_);
v_i_1178_ = v___x_1184_;
v_b_1180_ = v___y_1182_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound_spec__0___boxed(lean_object* v_as_1190_, lean_object* v_i_1191_, lean_object* v_stop_1192_, lean_object* v_b_1193_){
_start:
{
size_t v_i_boxed_1194_; size_t v_stop_boxed_1195_; lean_object* v_res_1196_; 
v_i_boxed_1194_ = lean_unbox_usize(v_i_1191_);
lean_dec(v_i_1191_);
v_stop_boxed_1195_ = lean_unbox_usize(v_stop_1192_);
lean_dec(v_stop_1192_);
v_res_1196_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound_spec__0(v_as_1190_, v_i_boxed_1194_, v_stop_boxed_1195_, v_b_1193_);
lean_dec_ref(v_as_1190_);
return v_res_1196_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound(lean_object* v_names_1197_){
_start:
{
lean_object* v___x_1198_; lean_object* v___x_1199_; uint8_t v___x_1200_; 
v___x_1198_ = lean_unsigned_to_nat(0u);
v___x_1199_ = lean_array_get_size(v_names_1197_);
v___x_1200_ = lean_nat_dec_lt(v___x_1198_, v___x_1199_);
if (v___x_1200_ == 0)
{
return v___x_1198_;
}
else
{
size_t v___x_1201_; size_t v___x_1202_; lean_object* v___x_1203_; 
v___x_1201_ = ((size_t)0ULL);
v___x_1202_ = lean_usize_of_nat(v___x_1199_);
v___x_1203_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound_spec__0(v_names_1197_, v___x_1201_, v___x_1202_, v___x_1198_);
return v___x_1203_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound___boxed(lean_object* v_names_1204_){
_start:
{
lean_object* v_res_1205_; 
v_res_1205_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound(v_names_1204_);
lean_dec_ref(v_names_1204_);
return v_res_1205_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0_spec__0___redArg(lean_object* v_a_1206_, lean_object* v_b_1207_, lean_object* v_x_1208_){
_start:
{
if (!lean_is_scalar(v_x_1208_))
{
lean_object* v_key_1209_; lean_object* v_value_1210_; lean_object* v_tail_1211_; lean_object* v___x_1213_; uint8_t v_isShared_1214_; uint8_t v_isSharedCheck_1223_; 
v_key_1209_ = lean_ctor_get(v_x_1208_, 0);
v_value_1210_ = lean_ctor_get(v_x_1208_, 1);
v_tail_1211_ = lean_ctor_get(v_x_1208_, 2);
v_isSharedCheck_1223_ = !lean_is_exclusive(v_x_1208_);
if (v_isSharedCheck_1223_ == 0)
{
v___x_1213_ = v_x_1208_;
v_isShared_1214_ = v_isSharedCheck_1223_;
goto v_resetjp_1212_;
}
else
{
lean_inc(v_tail_1211_);
lean_inc(v_value_1210_);
lean_inc(v_key_1209_);
lean_dec(v_x_1208_);
v___x_1213_ = lean_box(0);
v_isShared_1214_ = v_isSharedCheck_1223_;
goto v_resetjp_1212_;
}
v_resetjp_1212_:
{
uint8_t v___x_1215_; 
v___x_1215_ = lean_name_eq(v_key_1209_, v_a_1206_);
if (v___x_1215_ == 0)
{
lean_object* v___x_1216_; lean_object* v___x_1218_; 
v___x_1216_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0_spec__0___redArg(v_a_1206_, v_b_1207_, v_tail_1211_);
if (v_isShared_1214_ == 0)
{
lean_ctor_set(v___x_1213_, 2, v___x_1216_);
v___x_1218_ = v___x_1213_;
goto v_reusejp_1217_;
}
else
{
lean_object* v_reuseFailAlloc_1219_; 
v_reuseFailAlloc_1219_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1219_, 0, v_key_1209_);
lean_ctor_set(v_reuseFailAlloc_1219_, 1, v_value_1210_);
lean_ctor_set(v_reuseFailAlloc_1219_, 2, v___x_1216_);
v___x_1218_ = v_reuseFailAlloc_1219_;
goto v_reusejp_1217_;
}
v_reusejp_1217_:
{
return v___x_1218_;
}
}
else
{
lean_object* v___x_1221_; 
lean_dec(v_value_1210_);
lean_dec(v_key_1209_);
if (v_isShared_1214_ == 0)
{
lean_ctor_set(v___x_1213_, 1, v_b_1207_);
lean_ctor_set(v___x_1213_, 0, v_a_1206_);
v___x_1221_ = v___x_1213_;
goto v_reusejp_1220_;
}
else
{
lean_object* v_reuseFailAlloc_1222_; 
v_reuseFailAlloc_1222_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1222_, 0, v_a_1206_);
lean_ctor_set(v_reuseFailAlloc_1222_, 1, v_b_1207_);
lean_ctor_set(v_reuseFailAlloc_1222_, 2, v_tail_1211_);
v___x_1221_ = v_reuseFailAlloc_1222_;
goto v_reusejp_1220_;
}
v_reusejp_1220_:
{
return v___x_1221_;
}
}
}
}
else
{
lean_dec(v_b_1207_);
lean_dec(v_a_1206_);
return v_x_1208_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0___redArg(lean_object* v_m_1224_, lean_object* v_a_1225_, lean_object* v_b_1226_){
_start:
{
lean_object* v_size_1227_; lean_object* v_buckets_1228_; lean_object* v___x_1230_; uint8_t v_isShared_1231_; uint8_t v_isSharedCheck_1274_; 
v_size_1227_ = lean_ctor_get(v_m_1224_, 0);
v_buckets_1228_ = lean_ctor_get(v_m_1224_, 1);
v_isSharedCheck_1274_ = !lean_is_exclusive(v_m_1224_);
if (v_isSharedCheck_1274_ == 0)
{
v___x_1230_ = v_m_1224_;
v_isShared_1231_ = v_isSharedCheck_1274_;
goto v_resetjp_1229_;
}
else
{
lean_inc(v_buckets_1228_);
lean_inc(v_size_1227_);
lean_dec(v_m_1224_);
v___x_1230_ = lean_box(0);
v_isShared_1231_ = v_isSharedCheck_1274_;
goto v_resetjp_1229_;
}
v_resetjp_1229_:
{
lean_object* v___x_1232_; uint64_t v___y_1234_; 
v___x_1232_ = lean_array_get_size(v_buckets_1228_);
if (lean_obj_tag(v_a_1225_) == 0)
{
uint64_t v___x_1272_; 
v___x_1272_ = 1723ULL;
v___y_1234_ = v___x_1272_;
goto v___jp_1233_;
}
else
{
uint64_t v_hash_1273_; 
v_hash_1273_ = lean_ctor_get_uint64(v_a_1225_, sizeof(void*)*2);
v___y_1234_ = v_hash_1273_;
goto v___jp_1233_;
}
v___jp_1233_:
{
uint64_t v___x_1235_; uint64_t v___x_1236_; uint64_t v_fold_1237_; uint64_t v___x_1238_; uint64_t v___x_1239_; uint64_t v___x_1240_; size_t v___x_1241_; size_t v___x_1242_; size_t v___x_1243_; size_t v___x_1244_; size_t v___x_1245_; lean_object* v_bkt_1246_; uint8_t v___x_1247_; 
v___x_1235_ = 32ULL;
v___x_1236_ = lean_uint64_shift_right(v___y_1234_, v___x_1235_);
v_fold_1237_ = lean_uint64_xor(v___y_1234_, v___x_1236_);
v___x_1238_ = 16ULL;
v___x_1239_ = lean_uint64_shift_right(v_fold_1237_, v___x_1238_);
v___x_1240_ = lean_uint64_xor(v_fold_1237_, v___x_1239_);
v___x_1241_ = lean_uint64_to_usize(v___x_1240_);
v___x_1242_ = lean_usize_of_nat(v___x_1232_);
v___x_1243_ = ((size_t)1ULL);
v___x_1244_ = lean_usize_sub(v___x_1242_, v___x_1243_);
v___x_1245_ = lean_usize_land(v___x_1241_, v___x_1244_);
v_bkt_1246_ = lean_array_uget_borrowed(v_buckets_1228_, v___x_1245_);
v___x_1247_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg(v_a_1225_, v_bkt_1246_);
if (v___x_1247_ == 0)
{
lean_object* v___x_1248_; lean_object* v_size_x27_1249_; lean_object* v___x_1250_; lean_object* v_buckets_x27_1251_; lean_object* v___x_1252_; lean_object* v___x_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; uint8_t v___x_1257_; 
v___x_1248_ = lean_unsigned_to_nat(1u);
v_size_x27_1249_ = lean_nat_add(v_size_1227_, v___x_1248_);
lean_dec(v_size_1227_);
lean_inc(v_bkt_1246_);
v___x_1250_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1250_, 0, v_a_1225_);
lean_ctor_set(v___x_1250_, 1, v_b_1226_);
lean_ctor_set(v___x_1250_, 2, v_bkt_1246_);
v_buckets_x27_1251_ = lean_array_uset(v_buckets_1228_, v___x_1245_, v___x_1250_);
v___x_1252_ = lean_unsigned_to_nat(4u);
v___x_1253_ = lean_nat_mul(v_size_x27_1249_, v___x_1252_);
v___x_1254_ = lean_unsigned_to_nat(3u);
v___x_1255_ = lean_nat_div(v___x_1253_, v___x_1254_);
lean_dec(v___x_1253_);
v___x_1256_ = lean_array_get_size(v_buckets_x27_1251_);
v___x_1257_ = lean_nat_dec_le(v___x_1255_, v___x_1256_);
lean_dec(v___x_1255_);
if (v___x_1257_ == 0)
{
lean_object* v_val_1258_; lean_object* v___x_1260_; 
v_val_1258_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2___redArg(v_buckets_x27_1251_);
if (v_isShared_1231_ == 0)
{
lean_ctor_set(v___x_1230_, 1, v_val_1258_);
lean_ctor_set(v___x_1230_, 0, v_size_x27_1249_);
v___x_1260_ = v___x_1230_;
goto v_reusejp_1259_;
}
else
{
lean_object* v_reuseFailAlloc_1261_; 
v_reuseFailAlloc_1261_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1261_, 0, v_size_x27_1249_);
lean_ctor_set(v_reuseFailAlloc_1261_, 1, v_val_1258_);
v___x_1260_ = v_reuseFailAlloc_1261_;
goto v_reusejp_1259_;
}
v_reusejp_1259_:
{
return v___x_1260_;
}
}
else
{
lean_object* v___x_1263_; 
if (v_isShared_1231_ == 0)
{
lean_ctor_set(v___x_1230_, 1, v_buckets_x27_1251_);
lean_ctor_set(v___x_1230_, 0, v_size_x27_1249_);
v___x_1263_ = v___x_1230_;
goto v_reusejp_1262_;
}
else
{
lean_object* v_reuseFailAlloc_1264_; 
v_reuseFailAlloc_1264_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1264_, 0, v_size_x27_1249_);
lean_ctor_set(v_reuseFailAlloc_1264_, 1, v_buckets_x27_1251_);
v___x_1263_ = v_reuseFailAlloc_1264_;
goto v_reusejp_1262_;
}
v_reusejp_1262_:
{
return v___x_1263_;
}
}
}
else
{
lean_object* v___x_1265_; lean_object* v_buckets_x27_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1270_; 
lean_inc(v_bkt_1246_);
v___x_1265_ = lean_box(0);
v_buckets_x27_1266_ = lean_array_uset(v_buckets_1228_, v___x_1245_, v___x_1265_);
v___x_1267_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0_spec__0___redArg(v_a_1225_, v_b_1226_, v_bkt_1246_);
v___x_1268_ = lean_array_uset(v_buckets_x27_1266_, v___x_1245_, v___x_1267_);
if (v_isShared_1231_ == 0)
{
lean_ctor_set(v___x_1230_, 1, v___x_1268_);
v___x_1270_ = v___x_1230_;
goto v_reusejp_1269_;
}
else
{
lean_object* v_reuseFailAlloc_1271_; 
v_reuseFailAlloc_1271_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1271_, 0, v_size_1227_);
lean_ctor_set(v_reuseFailAlloc_1271_, 1, v___x_1268_);
v___x_1270_ = v_reuseFailAlloc_1271_;
goto v_reusejp_1269_;
}
v_reusejp_1269_:
{
return v___x_1270_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go___redArg(lean_object* v_names_1275_, lean_object* v_vals_1276_, lean_object* v_i_1277_, lean_object* v_b_1278_){
_start:
{
lean_object* v___x_1279_; uint8_t v___x_1280_; 
v___x_1279_ = lean_array_get_size(v_names_1275_);
v___x_1280_ = lean_nat_dec_lt(v_i_1277_, v___x_1279_);
if (v___x_1280_ == 0)
{
lean_dec(v_i_1277_);
return v_b_1278_;
}
else
{
lean_object* v___x_1281_; uint8_t v___x_1282_; 
v___x_1281_ = lean_array_get_size(v_vals_1276_);
v___x_1282_ = lean_nat_dec_lt(v_i_1277_, v___x_1281_);
if (v___x_1282_ == 0)
{
lean_dec(v_i_1277_);
return v_b_1278_;
}
else
{
lean_object* v_values_1283_; lean_object* v_seen_1284_; lean_object* v_children_1285_; lean_object* v___x_1287_; uint8_t v_isShared_1288_; uint8_t v_isSharedCheck_1299_; 
v_values_1283_ = lean_ctor_get(v_b_1278_, 0);
v_seen_1284_ = lean_ctor_get(v_b_1278_, 1);
v_children_1285_ = lean_ctor_get(v_b_1278_, 2);
v_isSharedCheck_1299_ = !lean_is_exclusive(v_b_1278_);
if (v_isSharedCheck_1299_ == 0)
{
v___x_1287_ = v_b_1278_;
v_isShared_1288_ = v_isSharedCheck_1299_;
goto v_resetjp_1286_;
}
else
{
lean_inc(v_children_1285_);
lean_inc(v_seen_1284_);
lean_inc(v_values_1283_);
lean_dec(v_b_1278_);
v___x_1287_ = lean_box(0);
v_isShared_1288_ = v_isSharedCheck_1299_;
goto v_resetjp_1286_;
}
v_resetjp_1286_:
{
lean_object* v___x_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; lean_object* v_b_1293_; 
v___x_1289_ = lean_array_fget_borrowed(v_names_1275_, v_i_1277_);
v___x_1290_ = lean_array_fget_borrowed(v_vals_1276_, v_i_1277_);
lean_inc(v___x_1290_);
lean_inc(v___x_1289_);
v___x_1291_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0___redArg(v_values_1283_, v___x_1289_, v___x_1290_);
if (v_isShared_1288_ == 0)
{
lean_ctor_set(v___x_1287_, 0, v___x_1291_);
v_b_1293_ = v___x_1287_;
goto v_reusejp_1292_;
}
else
{
lean_object* v_reuseFailAlloc_1298_; 
v_reuseFailAlloc_1298_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1298_, 0, v___x_1291_);
lean_ctor_set(v_reuseFailAlloc_1298_, 1, v_seen_1284_);
lean_ctor_set(v_reuseFailAlloc_1298_, 2, v_children_1285_);
v_b_1293_ = v_reuseFailAlloc_1298_;
goto v_reusejp_1292_;
}
v_reusejp_1292_:
{
lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; 
v___x_1294_ = lean_unsigned_to_nat(1u);
v___x_1295_ = lean_nat_add(v_i_1277_, v___x_1294_);
lean_dec(v_i_1277_);
lean_inc(v___x_1289_);
v___x_1296_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName___redArg(v_b_1293_, v___x_1289_);
v_i_1277_ = v___x_1295_;
v_b_1278_ = v___x_1296_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go___redArg___boxed(lean_object* v_names_1300_, lean_object* v_vals_1301_, lean_object* v_i_1302_, lean_object* v_b_1303_){
_start:
{
lean_object* v_res_1304_; 
v_res_1304_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go___redArg(v_names_1300_, v_vals_1301_, v_i_1302_, v_b_1303_);
lean_dec_ref(v_vals_1301_);
lean_dec_ref(v_names_1300_);
return v_res_1304_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go(lean_object* v_00_u03b1_1305_, lean_object* v_names_1306_, lean_object* v_vals_1307_, lean_object* v_i_1308_, lean_object* v_b_1309_){
_start:
{
lean_object* v___x_1310_; 
v___x_1310_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go___redArg(v_names_1306_, v_vals_1307_, v_i_1308_, v_b_1309_);
return v___x_1310_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go___boxed(lean_object* v_00_u03b1_1311_, lean_object* v_names_1312_, lean_object* v_vals_1313_, lean_object* v_i_1314_, lean_object* v_b_1315_){
_start:
{
lean_object* v_res_1316_; 
v_res_1316_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go(v_00_u03b1_1311_, v_names_1312_, v_vals_1313_, v_i_1314_, v_b_1315_);
lean_dec_ref(v_vals_1313_);
lean_dec_ref(v_names_1312_);
return v_res_1316_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0(lean_object* v_00_u03b2_1317_, lean_object* v_m_1318_, lean_object* v_a_1319_, lean_object* v_b_1320_){
_start:
{
lean_object* v___x_1321_; 
v___x_1321_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0___redArg(v_m_1318_, v_a_1319_, v_b_1320_);
return v___x_1321_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0_spec__0(lean_object* v_00_u03b2_1322_, lean_object* v_a_1323_, lean_object* v_b_1324_, lean_object* v_x_1325_){
_start:
{
lean_object* v___x_1326_; 
v___x_1326_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0_spec__0___redArg(v_a_1323_, v_b_1324_, v_x_1325_);
return v___x_1326_;
}
}
static lean_object* _init_l_Lean_ConstTrie_ofArrays___redArg___closed__0(void){
_start:
{
lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; 
v___x_1327_ = lean_box(0);
v___x_1328_ = lean_unsigned_to_nat(16u);
v___x_1329_ = lean_mk_array(v___x_1328_, v___x_1327_);
return v___x_1329_;
}
}
static lean_object* _init_l_Lean_ConstTrie_ofArrays___redArg___closed__1(void){
_start:
{
lean_object* v___x_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; 
v___x_1330_ = lean_obj_once(&l_Lean_ConstTrie_ofArrays___redArg___closed__0, &l_Lean_ConstTrie_ofArrays___redArg___closed__0_once, _init_l_Lean_ConstTrie_ofArrays___redArg___closed__0);
v___x_1331_ = lean_unsigned_to_nat(0u);
v___x_1332_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1332_, 0, v___x_1331_);
lean_ctor_set(v___x_1332_, 1, v___x_1330_);
return v___x_1332_;
}
}
static lean_object* _init_l_Lean_ConstTrie_ofArrays___redArg___closed__2(void){
_start:
{
lean_object* v___x_1333_; lean_object* v___x_1334_; 
v___x_1333_ = lean_obj_once(&l_Lean_ConstTrie_ofArrays___redArg___closed__1, &l_Lean_ConstTrie_ofArrays___redArg___closed__1_once, _init_l_Lean_ConstTrie_ofArrays___redArg___closed__1);
v___x_1334_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1334_, 0, v___x_1333_);
lean_ctor_set(v___x_1334_, 1, v___x_1333_);
lean_ctor_set(v___x_1334_, 2, v___x_1333_);
return v___x_1334_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofArrays___redArg(lean_object* v_names_1335_, lean_object* v_vals_1336_){
_start:
{
lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; lean_object* v___x_1341_; lean_object* v___x_1342_; 
v___x_1337_ = lean_unsigned_to_nat(0u);
v___x_1338_ = lean_obj_once(&l_Lean_ConstTrie_ofArrays___redArg___closed__2, &l_Lean_ConstTrie_ofArrays___redArg___closed__2_once, _init_l_Lean_ConstTrie_ofArrays___redArg___closed__2);
v___x_1339_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go___redArg(v_names_1335_, v_vals_1336_, v___x_1337_, v___x_1338_);
v___x_1340_ = lean_box(0);
v___x_1341_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound(v_names_1335_);
v___x_1342_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg(v___x_1339_, v___x_1340_, v___x_1341_);
lean_dec(v___x_1341_);
lean_dec_ref(v___x_1339_);
return v___x_1342_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofArrays___redArg___boxed(lean_object* v_names_1343_, lean_object* v_vals_1344_){
_start:
{
lean_object* v_res_1345_; 
v_res_1345_ = l_Lean_ConstTrie_ofArrays___redArg(v_names_1343_, v_vals_1344_);
lean_dec_ref(v_vals_1344_);
lean_dec_ref(v_names_1343_);
return v_res_1345_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofArrays(lean_object* v_00_u03b1_1346_, lean_object* v_names_1347_, lean_object* v_vals_1348_){
_start:
{
lean_object* v___x_1349_; 
v___x_1349_ = l_Lean_ConstTrie_ofArrays___redArg(v_names_1347_, v_vals_1348_);
return v___x_1349_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofArrays___boxed(lean_object* v_00_u03b1_1350_, lean_object* v_names_1351_, lean_object* v_vals_1352_){
_start:
{
lean_object* v_res_1353_; 
v_res_1353_ = l_Lean_ConstTrie_ofArrays(v_00_u03b1_1350_, v_names_1351_, v_vals_1352_);
lean_dec_ref(v_vals_1352_);
lean_dec_ref(v_names_1351_);
return v_res_1353_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_ofNames_spec__0(lean_object* v_as_1354_, size_t v_sz_1355_, size_t v_i_1356_, lean_object* v_b_1357_){
_start:
{
uint8_t v___x_1358_; 
v___x_1358_ = lean_usize_dec_lt(v_i_1356_, v_sz_1355_);
if (v___x_1358_ == 0)
{
return v_b_1357_;
}
else
{
lean_object* v_values_1359_; lean_object* v_seen_1360_; lean_object* v_children_1361_; lean_object* v___x_1363_; uint8_t v_isShared_1364_; uint8_t v_isSharedCheck_1375_; 
v_values_1359_ = lean_ctor_get(v_b_1357_, 0);
v_seen_1360_ = lean_ctor_get(v_b_1357_, 1);
v_children_1361_ = lean_ctor_get(v_b_1357_, 2);
v_isSharedCheck_1375_ = !lean_is_exclusive(v_b_1357_);
if (v_isSharedCheck_1375_ == 0)
{
v___x_1363_ = v_b_1357_;
v_isShared_1364_ = v_isSharedCheck_1375_;
goto v_resetjp_1362_;
}
else
{
lean_inc(v_children_1361_);
lean_inc(v_seen_1360_);
lean_inc(v_values_1359_);
lean_dec(v_b_1357_);
v___x_1363_ = lean_box(0);
v_isShared_1364_ = v_isSharedCheck_1375_;
goto v_resetjp_1362_;
}
v_resetjp_1362_:
{
lean_object* v_a_1365_; lean_object* v___x_1366_; lean_object* v___x_1367_; lean_object* v___x_1369_; 
v_a_1365_ = lean_array_uget_borrowed(v_as_1354_, v_i_1356_);
v___x_1366_ = lean_box(0);
lean_inc(v_a_1365_);
v___x_1367_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0___redArg(v_values_1359_, v_a_1365_, v___x_1366_);
if (v_isShared_1364_ == 0)
{
lean_ctor_set(v___x_1363_, 0, v___x_1367_);
v___x_1369_ = v___x_1363_;
goto v_reusejp_1368_;
}
else
{
lean_object* v_reuseFailAlloc_1374_; 
v_reuseFailAlloc_1374_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1374_, 0, v___x_1367_);
lean_ctor_set(v_reuseFailAlloc_1374_, 1, v_seen_1360_);
lean_ctor_set(v_reuseFailAlloc_1374_, 2, v_children_1361_);
v___x_1369_ = v_reuseFailAlloc_1374_;
goto v_reusejp_1368_;
}
v_reusejp_1368_:
{
lean_object* v___x_1370_; size_t v___x_1371_; size_t v___x_1372_; 
lean_inc(v_a_1365_);
v___x_1370_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName___redArg(v___x_1369_, v_a_1365_);
v___x_1371_ = ((size_t)1ULL);
v___x_1372_ = lean_usize_add(v_i_1356_, v___x_1371_);
v_i_1356_ = v___x_1372_;
v_b_1357_ = v___x_1370_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_ofNames_spec__0___boxed(lean_object* v_as_1376_, lean_object* v_sz_1377_, lean_object* v_i_1378_, lean_object* v_b_1379_){
_start:
{
size_t v_sz_boxed_1380_; size_t v_i_boxed_1381_; lean_object* v_res_1382_; 
v_sz_boxed_1380_ = lean_unbox_usize(v_sz_1377_);
lean_dec(v_sz_1377_);
v_i_boxed_1381_ = lean_unbox_usize(v_i_1378_);
lean_dec(v_i_1378_);
v_res_1382_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_ofNames_spec__0(v_as_1376_, v_sz_boxed_1380_, v_i_boxed_1381_, v_b_1379_);
lean_dec_ref(v_as_1376_);
return v_res_1382_;
}
}
static lean_object* _init_l_Lean_ConstTrie_ofNames___closed__0(void){
_start:
{
lean_object* v___x_1383_; lean_object* v_b_1384_; 
v___x_1383_ = lean_obj_once(&l_Lean_ConstTrie_ofArrays___redArg___closed__1, &l_Lean_ConstTrie_ofArrays___redArg___closed__1_once, _init_l_Lean_ConstTrie_ofArrays___redArg___closed__1);
v_b_1384_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_b_1384_, 0, v___x_1383_);
lean_ctor_set(v_b_1384_, 1, v___x_1383_);
lean_ctor_set(v_b_1384_, 2, v___x_1383_);
return v_b_1384_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofNames(lean_object* v_names_1385_){
_start:
{
lean_object* v_b_1386_; size_t v_sz_1387_; size_t v___x_1388_; lean_object* v___x_1389_; lean_object* v___x_1390_; lean_object* v___x_1391_; lean_object* v___x_1392_; 
v_b_1386_ = lean_obj_once(&l_Lean_ConstTrie_ofNames___closed__0, &l_Lean_ConstTrie_ofNames___closed__0_once, _init_l_Lean_ConstTrie_ofNames___closed__0);
v_sz_1387_ = lean_array_size(v_names_1385_);
v___x_1388_ = ((size_t)0ULL);
v___x_1389_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_ofNames_spec__0(v_names_1385_, v_sz_1387_, v___x_1388_, v_b_1386_);
v___x_1390_ = lean_box(0);
v___x_1391_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound(v_names_1385_);
v___x_1392_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg(v___x_1389_, v___x_1390_, v___x_1391_);
lean_dec(v___x_1391_);
lean_dec_ref(v___x_1389_);
return v___x_1392_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofNames___boxed(lean_object* v_names_1393_){
_start:
{
lean_object* v_res_1394_; 
v_res_1394_ = l_Lean_ConstTrie_ofNames(v_names_1393_);
lean_dec_ref(v_names_1393_);
return v_res_1394_;
}
}
static lean_object* _init_l___private_Lean_ConstTrie_0__Lean_LookupCacheImpl(void){
_start:
{
lean_object* v___x_1395_; 
v___x_1395_ = lean_box(0);
return v___x_1395_;
}
}
LEAN_EXPORT lean_object* l_Lean_LookupCache_new___boxed(lean_object* v_a_00___x40___internal___hyg_1397_){
_start:
{
lean_object* v_res_1398_; 
v_res_1398_ = lean_imported_consts_cache_new();
return v_res_1398_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorIdx___impl___redArg(lean_object* v_x_1399_){
_start:
{
lean_object* v___x_1400_; 
v___x_1400_ = lean_obj_tag_nat(v_x_1399_);
return v___x_1400_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorIdx___impl___redArg___boxed(lean_object* v_x_1401_){
_start:
{
lean_object* v_res_1402_; 
v_res_1402_ = l_Lean_ImportedTree_ctorIdx___impl___redArg(v_x_1401_);
lean_dec_ref(v_x_1401_);
return v_res_1402_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorIdx___impl(lean_object* v_00_u03b1_1403_, lean_object* v_x_1404_){
_start:
{
lean_object* v___x_1405_; 
v___x_1405_ = lean_obj_tag_nat(v_x_1404_);
return v___x_1405_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorIdx___impl___boxed(lean_object* v_00_u03b1_1406_, lean_object* v_x_1407_){
_start:
{
lean_object* v_res_1408_; 
v_res_1408_ = l_Lean_ImportedTree_ctorIdx___impl(v_00_u03b1_1406_, v_x_1407_);
lean_dec_ref(v_x_1407_);
return v_res_1408_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorElim___redArg(lean_object* v_t_1409_, lean_object* v_k_1410_){
_start:
{
if (lean_ptr_tag(v_t_1409_) == 0)
{
lean_object* v_modIdx_1411_; lean_object* v_tree_1412_; lean_object* v___x_1413_; 
v_modIdx_1411_ = lean_ctor_get(v_t_1409_, 0);
lean_inc(v_modIdx_1411_);
v_tree_1412_ = lean_ctor_get(v_t_1409_, 1);
lean_inc_ref(v_tree_1412_);
lean_dec_ref_known(v_t_1409_, 2);
v___x_1413_ = lean_apply_2(v_k_1410_, v_modIdx_1411_, v_tree_1412_);
return v___x_1413_;
}
else
{
lean_object* v_key_1414_; lean_object* v_entry_x3f_1415_; lean_object* v_children_1416_; lean_object* v___x_1417_; 
v_key_1414_ = lean_ctor_get(v_t_1409_, 0);
lean_inc(v_key_1414_);
v_entry_x3f_1415_ = lean_ctor_get(v_t_1409_, 1);
lean_inc(v_entry_x3f_1415_);
v_children_1416_ = lean_ctor_get(v_t_1409_, 2);
lean_inc_ref(v_children_1416_);
lean_dec_ref(v_t_1409_);
v___x_1417_ = lean_apply_3(v_k_1410_, v_key_1414_, v_entry_x3f_1415_, v_children_1416_);
return v___x_1417_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorElim(lean_object* v_00_u03b1_1418_, lean_object* v_motive__1_1419_, lean_object* v_ctorIdx_1420_, lean_object* v_t_1421_, lean_object* v_h_1422_, lean_object* v_k_1423_){
_start:
{
lean_object* v___x_1424_; 
v___x_1424_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1421_, v_k_1423_);
return v___x_1424_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorElim___boxed(lean_object* v_00_u03b1_1425_, lean_object* v_motive__1_1426_, lean_object* v_ctorIdx_1427_, lean_object* v_t_1428_, lean_object* v_h_1429_, lean_object* v_k_1430_){
_start:
{
lean_object* v_res_1431_; 
v_res_1431_ = l_Lean_ImportedTree_ctorElim(v_00_u03b1_1425_, v_motive__1_1426_, v_ctorIdx_1427_, v_t_1428_, v_h_1429_, v_k_1430_);
lean_dec(v_ctorIdx_1427_);
return v_res_1431_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_mod_elim___redArg(lean_object* v_t_1432_, lean_object* v_mod_1433_){
_start:
{
lean_object* v___x_1434_; 
v___x_1434_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1432_, v_mod_1433_);
return v___x_1434_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_mod_elim(lean_object* v_00_u03b1_1435_, lean_object* v_motive__1_1436_, lean_object* v_t_1437_, lean_object* v_h_1438_, lean_object* v_mod_1439_){
_start:
{
lean_object* v___x_1440_; 
v___x_1440_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1437_, v_mod_1439_);
return v___x_1440_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_merged_elim___redArg(lean_object* v_t_1441_, lean_object* v_merged_1442_){
_start:
{
lean_object* v___x_1443_; 
v___x_1443_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1441_, v_merged_1442_);
return v___x_1443_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_merged_elim(lean_object* v_00_u03b1_1444_, lean_object* v_motive__1_1445_, lean_object* v_t_1446_, lean_object* v_h_1447_, lean_object* v_merged_1448_){
_start:
{
lean_object* v___x_1449_; 
v___x_1449_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1446_, v_merged_1448_);
return v___x_1449_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_lazy_elim___redArg(lean_object* v_t_1450_, lean_object* v_lazy_1451_){
_start:
{
lean_object* v___x_1452_; 
v___x_1452_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1450_, v_lazy_1451_);
return v___x_1452_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_lazy_elim(lean_object* v_00_u03b1_1453_, lean_object* v_motive__1_1454_, lean_object* v_t_1455_, lean_object* v_h_1456_, lean_object* v_lazy_1457_){
_start:
{
lean_object* v___x_1458_; 
v___x_1458_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1455_, v_lazy_1457_);
return v___x_1458_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedTree___redArg(){
_start:
{
lean_object* v___x_1466_; 
v___x_1466_ = ((lean_object*)(l_Lean_instInhabitedImportedTree___redArg___closed__1));
return v___x_1466_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedTree___redArg___boxed(lean_object* v___dummy_1467_){
_start:
{
lean_object* v_res_1468_; 
v_res_1468_ = l_Lean_instInhabitedImportedTree___redArg();
return v_res_1468_;
}
}
static lean_object* _init_l_Lean_instInhabitedImportedTree___closed__0(void){
_start:
{
lean_object* v___x_1469_; 
v___x_1469_ = l_Lean_instInhabitedImportedTree___redArg();
return v___x_1469_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedTree(lean_object* v_00_u03b1_1470_){
_start:
{
lean_object* v___x_1471_; 
v___x_1471_ = lean_obj_once(&l_Lean_instInhabitedImportedTree___closed__0, &l_Lean_instInhabitedImportedTree___closed__0_once, _init_l_Lean_instInhabitedImportedTree___closed__0);
return v___x_1471_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedConsts___redArg(){
_start:
{
lean_object* v___x_1480_; 
v___x_1480_ = ((lean_object*)(l_Lean_instInhabitedImportedConsts___redArg___closed__1));
return v___x_1480_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedConsts___redArg___boxed(lean_object* v___dummy_1481_){
_start:
{
lean_object* v_res_1482_; 
v_res_1482_ = l_Lean_instInhabitedImportedConsts___redArg();
return v_res_1482_;
}
}
static lean_object* _init_l_Lean_instInhabitedImportedConsts___closed__0(void){
_start:
{
lean_object* v___x_1483_; 
v___x_1483_ = l_Lean_instInhabitedImportedConsts___redArg();
return v___x_1483_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedConsts(lean_object* v_00_u03b1_1484_){
_start:
{
lean_object* v___x_1485_; 
v___x_1485_ = lean_obj_once(&l_Lean_instInhabitedImportedConsts___closed__0, &l_Lean_instInhabitedImportedConsts___closed__0_once, _init_l_Lean_instInhabitedImportedConsts___closed__0);
return v___x_1485_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___redArg(lean_object* v_x_1486_){
_start:
{
if (lean_ptr_tag(v_x_1486_) == 0)
{
lean_object* v_tree_1487_; lean_object* v_key_1488_; 
v_tree_1487_ = lean_ctor_get(v_x_1486_, 1);
v_key_1488_ = lean_ctor_get(v_tree_1487_, 0);
lean_inc(v_key_1488_);
return v_key_1488_;
}
else
{
lean_object* v_key_1489_; 
v_key_1489_ = lean_ctor_get(v_x_1486_, 0);
lean_inc(v_key_1489_);
return v_key_1489_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___redArg___boxed(lean_object* v_x_1490_){
_start:
{
lean_object* v_res_1491_; 
v_res_1491_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___redArg(v_x_1490_);
lean_dec_ref(v_x_1490_);
return v_res_1491_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_key(lean_object* v_00_u03b1_1492_, lean_object* v_x_1493_){
_start:
{
lean_object* v___x_1494_; 
v___x_1494_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___redArg(v_x_1493_);
return v___x_1494_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___boxed(lean_object* v_00_u03b1_1495_, lean_object* v_x_1496_){
_start:
{
lean_object* v_res_1497_; 
v_res_1497_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_key(v_00_u03b1_1495_, v_x_1496_);
lean_dec_ref(v_x_1496_);
return v_res_1497_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0___redArg(lean_object* v_cs_1498_, uint64_t v_h_1499_, lean_object* v_lo_1500_, lean_object* v_hi_1501_){
_start:
{
uint8_t v___x_1502_; 
v___x_1502_ = lean_nat_dec_lt(v_lo_1500_, v_hi_1501_);
if (v___x_1502_ == 0)
{
lean_dec(v_hi_1501_);
return v_lo_1500_;
}
else
{
lean_object* v___x_1503_; lean_object* v___x_1504_; lean_object* v___x_1505_; lean_object* v_mid_1506_; uint64_t v___y_1508_; lean_object* v___x_1513_; lean_object* v___x_1514_; 
v___x_1503_ = lean_obj_once(&l_Lean_instInhabitedImportedTree___closed__0, &l_Lean_instInhabitedImportedTree___closed__0_once, _init_l_Lean_instInhabitedImportedTree___closed__0);
v___x_1504_ = lean_nat_add(v_lo_1500_, v_hi_1501_);
v___x_1505_ = lean_unsigned_to_nat(1u);
v_mid_1506_ = lean_nat_shiftr(v___x_1504_, v___x_1505_);
lean_dec(v___x_1504_);
v___x_1513_ = lean_array_get_borrowed(v___x_1503_, v_cs_1498_, v_mid_1506_);
v___x_1514_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___redArg(v___x_1513_);
if (lean_obj_tag(v___x_1514_) == 0)
{
uint64_t v___x_1515_; 
v___x_1515_ = 1723ULL;
v___y_1508_ = v___x_1515_;
goto v___jp_1507_;
}
else
{
uint64_t v_hash_1516_; 
v_hash_1516_ = lean_ctor_get_uint64(v___x_1514_, sizeof(void*)*2);
lean_dec(v___x_1514_);
v___y_1508_ = v_hash_1516_;
goto v___jp_1507_;
}
v___jp_1507_:
{
uint8_t v___x_1509_; 
v___x_1509_ = lean_uint64_dec_lt(v___y_1508_, v_h_1499_);
if (v___x_1509_ == 0)
{
lean_dec(v_hi_1501_);
v_hi_1501_ = v_mid_1506_;
goto _start;
}
else
{
lean_object* v___x_1511_; 
lean_dec(v_lo_1500_);
v___x_1511_ = lean_nat_add(v_mid_1506_, v___x_1505_);
lean_dec(v_mid_1506_);
v_lo_1500_ = v___x_1511_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0___redArg___boxed(lean_object* v_cs_1517_, lean_object* v_h_1518_, lean_object* v_lo_1519_, lean_object* v_hi_1520_){
_start:
{
uint64_t v_h_boxed_1521_; lean_object* v_res_1522_; 
v_h_boxed_1521_ = lean_unbox_uint64(v_h_1518_);
lean_dec_ref(v_h_1518_);
v_res_1522_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0___redArg(v_cs_1517_, v_h_boxed_1521_, v_lo_1519_, v_hi_1520_);
lean_dec_ref(v_cs_1517_);
return v_res_1522_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1___redArg(lean_object* v_cs_1523_, lean_object* v_k_1524_, uint64_t v_h_1525_, lean_object* v_j_1526_){
_start:
{
uint8_t v___y_1532_; lean_object* v___x_1534_; uint8_t v___x_1535_; 
v___x_1534_ = lean_array_get_size(v_cs_1523_);
v___x_1535_ = lean_nat_dec_lt(v_j_1526_, v___x_1534_);
if (v___x_1535_ == 0)
{
lean_object* v___x_1536_; 
lean_dec(v_j_1526_);
v___x_1536_ = lean_box(0);
return v___x_1536_;
}
else
{
lean_object* v___x_1537_; lean_object* v___x_1538_; lean_object* v_c_1539_; uint64_t v___y_1541_; 
v___x_1537_ = lean_obj_once(&l_Lean_instInhabitedImportedTree___closed__0, &l_Lean_instInhabitedImportedTree___closed__0_once, _init_l_Lean_instInhabitedImportedTree___closed__0);
v___x_1538_ = lean_array_get_borrowed(v___x_1537_, v_cs_1523_, v_j_1526_);
v_c_1539_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___redArg(v___x_1538_);
if (lean_obj_tag(v_c_1539_) == 0)
{
uint64_t v___x_1551_; 
v___x_1551_ = 1723ULL;
v___y_1541_ = v___x_1551_;
goto v___jp_1540_;
}
else
{
uint64_t v_hash_1552_; 
v_hash_1552_ = lean_ctor_get_uint64(v_c_1539_, sizeof(void*)*2);
v___y_1541_ = v_hash_1552_;
goto v___jp_1540_;
}
v___jp_1540_:
{
uint8_t v___x_1542_; 
v___x_1542_ = lean_uint64_dec_eq(v___y_1541_, v_h_1525_);
if (v___x_1542_ == 0)
{
lean_object* v___x_1543_; 
lean_dec(v_c_1539_);
lean_dec(v_j_1526_);
v___x_1543_ = lean_box(0);
return v___x_1543_;
}
else
{
switch(lean_obj_tag(v_c_1539_))
{
case 0:
{
if (lean_obj_tag(v_k_1524_) == 0)
{
lean_object* v___x_1544_; 
v___x_1544_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1544_, 0, v_j_1526_);
return v___x_1544_;
}
else
{
goto v___jp_1527_;
}
}
case 1:
{
if (lean_obj_tag(v_k_1524_) == 1)
{
lean_object* v_str_1545_; lean_object* v_str_1546_; uint8_t v___x_1547_; 
v_str_1545_ = lean_ctor_get(v_c_1539_, 1);
lean_inc_ref(v_str_1545_);
lean_dec_ref_known(v_c_1539_, 2);
v_str_1546_ = lean_ctor_get(v_k_1524_, 1);
v___x_1547_ = lean_string_dec_eq(v_str_1545_, v_str_1546_);
lean_dec_ref(v_str_1545_);
v___y_1532_ = v___x_1547_;
goto v___jp_1531_;
}
else
{
lean_dec_ref_known(v_c_1539_, 2);
goto v___jp_1527_;
}
}
default: 
{
if (lean_obj_tag(v_k_1524_) == 2)
{
lean_object* v_i_1548_; lean_object* v_i_1549_; uint8_t v___x_1550_; 
v_i_1548_ = lean_ctor_get(v_c_1539_, 1);
lean_inc(v_i_1548_);
lean_dec_ref_known(v_c_1539_, 2);
v_i_1549_ = lean_ctor_get(v_k_1524_, 1);
v___x_1550_ = lean_nat_dec_eq(v_i_1548_, v_i_1549_);
lean_dec(v_i_1548_);
v___y_1532_ = v___x_1550_;
goto v___jp_1531_;
}
else
{
lean_dec_ref_known(v_c_1539_, 2);
goto v___jp_1527_;
}
}
}
}
}
}
v___jp_1527_:
{
lean_object* v___x_1528_; lean_object* v___x_1529_; 
v___x_1528_ = lean_unsigned_to_nat(1u);
v___x_1529_ = lean_nat_add(v_j_1526_, v___x_1528_);
lean_dec(v_j_1526_);
v_j_1526_ = v___x_1529_;
goto _start;
}
v___jp_1531_:
{
if (v___y_1532_ == 0)
{
goto v___jp_1527_;
}
else
{
lean_object* v___x_1533_; 
v___x_1533_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1533_, 0, v_j_1526_);
return v___x_1533_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1___redArg___boxed(lean_object* v_cs_1553_, lean_object* v_k_1554_, lean_object* v_h_1555_, lean_object* v_j_1556_){
_start:
{
uint64_t v_h_boxed_1557_; lean_object* v_res_1558_; 
v_h_boxed_1557_ = lean_unbox_uint64(v_h_1555_);
lean_dec_ref(v_h_1555_);
v_res_1558_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1___redArg(v_cs_1553_, v_k_1554_, v_h_boxed_1557_, v_j_1556_);
lean_dec(v_k_1554_);
lean_dec_ref(v_cs_1553_);
return v_res_1558_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(lean_object* v_cs_1559_, lean_object* v_k_1560_){
_start:
{
uint64_t v___y_1562_; 
if (lean_obj_tag(v_k_1560_) == 0)
{
uint64_t v___x_1567_; 
v___x_1567_ = 1723ULL;
v___y_1562_ = v___x_1567_;
goto v___jp_1561_;
}
else
{
uint64_t v_hash_1568_; 
v_hash_1568_ = lean_ctor_get_uint64(v_k_1560_, sizeof(void*)*2);
v___y_1562_ = v_hash_1568_;
goto v___jp_1561_;
}
v___jp_1561_:
{
lean_object* v___x_1563_; lean_object* v___x_1564_; lean_object* v___x_1565_; lean_object* v___x_1566_; 
v___x_1563_ = lean_unsigned_to_nat(0u);
v___x_1564_ = lean_array_get_size(v_cs_1559_);
v___x_1565_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0___redArg(v_cs_1559_, v___y_1562_, v___x_1563_, v___x_1564_);
v___x_1566_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1___redArg(v_cs_1559_, v_k_1560_, v___y_1562_, v___x_1565_);
return v___x_1566_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg___boxed(lean_object* v_cs_1569_, lean_object* v_k_1570_){
_start:
{
lean_object* v_res_1571_; 
v_res_1571_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(v_cs_1569_, v_k_1570_);
lean_dec(v_k_1570_);
lean_dec_ref(v_cs_1569_);
return v_res_1571_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux___redArg(lean_object* v_x_1572_, lean_object* v_x_1573_, lean_object* v_x_1574_){
_start:
{
lean_object* v___x_1575_; lean_object* v___x_1576_; 
v___x_1575_ = lean_box(0);
v___x_1576_ = lean_obj_once(&l_Lean_instInhabitedImportedTree___closed__0, &l_Lean_instInhabitedImportedTree___closed__0_once, _init_l_Lean_instInhabitedImportedTree___closed__0);
switch(lean_ptr_tag(v_x_1572_))
{
case 0:
{
lean_object* v_tree_1577_; lean_object* v___x_1578_; 
v_tree_1577_ = lean_ctor_get(v_x_1572_, 1);
lean_inc_ref(v_tree_1577_);
lean_dec_ref_known(v_x_1572_, 2);
v___x_1578_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_findAux___redArg(v_tree_1577_, v_x_1573_, v_x_1574_);
lean_dec_ref(v_tree_1577_);
return v___x_1578_;
}
case 1:
{
lean_object* v_entry_x3f_1579_; lean_object* v_children_1580_; lean_object* v___x_1581_; uint8_t v___x_1582_; 
v_entry_x3f_1579_ = lean_ctor_get(v_x_1572_, 1);
lean_inc(v_entry_x3f_1579_);
v_children_1580_ = lean_ctor_get(v_x_1572_, 2);
lean_inc_ref(v_children_1580_);
lean_dec_ref_known(v_x_1572_, 3);
v___x_1581_ = lean_unsigned_to_nat(0u);
v___x_1582_ = lean_nat_dec_eq(v_x_1574_, v___x_1581_);
if (v___x_1582_ == 0)
{
lean_object* v___x_1583_; lean_object* v___x_1584_; lean_object* v___x_1585_; lean_object* v___x_1586_; 
lean_dec(v_entry_x3f_1579_);
v___x_1583_ = lean_unsigned_to_nat(1u);
v___x_1584_ = lean_nat_sub(v_x_1574_, v___x_1583_);
lean_dec(v_x_1574_);
v___x_1585_ = lean_array_get_borrowed(v___x_1575_, v_x_1573_, v___x_1584_);
v___x_1586_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(v_children_1580_, v___x_1585_);
if (!lean_is_scalar(v___x_1586_))
{
lean_object* v_val_1588_; lean_object* v___x_1589_; 
v_val_1588_ = lean_ctor_get(v___x_1586_, 0);
lean_inc(v_val_1588_);
lean_dec_ref_known(v___x_1586_, 1);
v___x_1589_ = lean_array_get(v___x_1576_, v_children_1580_, v_val_1588_);
lean_dec(v_val_1588_);
lean_dec_ref(v_children_1580_);
v_x_1572_ = v___x_1589_;
v_x_1574_ = v___x_1584_;
goto _start;
}
else
{
lean_object* v___x_1587_; 
lean_dec(v___x_1584_);
lean_dec_ref(v_children_1580_);
v___x_1587_ = lean_box(0);
return v___x_1587_;
}
}
else
{
lean_dec_ref(v_children_1580_);
lean_dec(v_x_1574_);
if (!lean_is_scalar(v_entry_x3f_1579_))
{
lean_object* v_val_1592_; lean_object* v___x_1594_; uint8_t v_isShared_1595_; uint8_t v_isSharedCheck_1600_; 
v_val_1592_ = lean_ctor_get(v_entry_x3f_1579_, 0);
v_isSharedCheck_1600_ = !lean_is_exclusive(v_entry_x3f_1579_);
if (v_isSharedCheck_1600_ == 0)
{
v___x_1594_ = v_entry_x3f_1579_;
v_isShared_1595_ = v_isSharedCheck_1600_;
goto v_resetjp_1593_;
}
else
{
lean_inc(v_val_1592_);
lean_dec(v_entry_x3f_1579_);
v___x_1594_ = lean_box(0);
v_isShared_1595_ = v_isSharedCheck_1600_;
goto v_resetjp_1593_;
}
v_resetjp_1593_:
{
lean_object* v_fst_1596_; lean_object* v___x_1598_; 
v_fst_1596_ = lean_ctor_get(v_val_1592_, 0);
lean_inc(v_fst_1596_);
lean_dec(v_val_1592_);
if (v_isShared_1595_ == 0)
{
lean_ctor_set(v___x_1594_, 0, v_fst_1596_);
v___x_1598_ = v___x_1594_;
goto v_reusejp_1597_;
}
else
{
lean_object* v_reuseFailAlloc_1599_; 
v_reuseFailAlloc_1599_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1599_, 0, v_fst_1596_);
v___x_1598_ = v_reuseFailAlloc_1599_;
goto v_reusejp_1597_;
}
v_reusejp_1597_:
{
return v___x_1598_;
}
}
}
else
{
lean_object* v___x_1591_; 
v___x_1591_ = lean_box(0);
return v___x_1591_;
}
}
}
default: 
{
lean_object* v_entry_x3f_1601_; lean_object* v_children_1602_; lean_object* v___x_1603_; uint8_t v___x_1604_; 
v_entry_x3f_1601_ = lean_ctor_get(v_x_1572_, 1);
lean_inc(v_entry_x3f_1601_);
v_children_1602_ = lean_ctor_get(v_x_1572_, 2);
lean_inc_ref(v_children_1602_);
lean_dec_ref_known(v_x_1572_, 3);
v___x_1603_ = lean_unsigned_to_nat(0u);
v___x_1604_ = lean_nat_dec_eq(v_x_1574_, v___x_1603_);
if (v___x_1604_ == 0)
{
lean_object* v_cs_1605_; lean_object* v___x_1606_; lean_object* v___x_1607_; lean_object* v___x_1608_; lean_object* v___x_1609_; 
lean_dec(v_entry_x3f_1601_);
v_cs_1605_ = lean_thunk_get_own(v_children_1602_);
lean_dec_ref(v_children_1602_);
v___x_1606_ = lean_unsigned_to_nat(1u);
v___x_1607_ = lean_nat_sub(v_x_1574_, v___x_1606_);
lean_dec(v_x_1574_);
v___x_1608_ = lean_array_get_borrowed(v___x_1575_, v_x_1573_, v___x_1607_);
v___x_1609_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(v_cs_1605_, v___x_1608_);
if (!lean_is_scalar(v___x_1609_))
{
lean_object* v_val_1611_; lean_object* v___x_1612_; 
v_val_1611_ = lean_ctor_get(v___x_1609_, 0);
lean_inc(v_val_1611_);
lean_dec_ref_known(v___x_1609_, 1);
v___x_1612_ = lean_array_get(v___x_1576_, v_cs_1605_, v_val_1611_);
lean_dec(v_val_1611_);
lean_dec(v_cs_1605_);
v_x_1572_ = v___x_1612_;
v_x_1574_ = v___x_1607_;
goto _start;
}
else
{
lean_object* v___x_1610_; 
lean_dec(v___x_1607_);
lean_dec(v_cs_1605_);
v___x_1610_ = lean_box(0);
return v___x_1610_;
}
}
else
{
lean_dec_ref(v_children_1602_);
lean_dec(v_x_1574_);
if (!lean_is_scalar(v_entry_x3f_1601_))
{
lean_object* v_val_1615_; lean_object* v___x_1617_; uint8_t v_isShared_1618_; uint8_t v_isSharedCheck_1623_; 
v_val_1615_ = lean_ctor_get(v_entry_x3f_1601_, 0);
v_isSharedCheck_1623_ = !lean_is_exclusive(v_entry_x3f_1601_);
if (v_isSharedCheck_1623_ == 0)
{
v___x_1617_ = v_entry_x3f_1601_;
v_isShared_1618_ = v_isSharedCheck_1623_;
goto v_resetjp_1616_;
}
else
{
lean_inc(v_val_1615_);
lean_dec(v_entry_x3f_1601_);
v___x_1617_ = lean_box(0);
v_isShared_1618_ = v_isSharedCheck_1623_;
goto v_resetjp_1616_;
}
v_resetjp_1616_:
{
lean_object* v_fst_1619_; lean_object* v___x_1621_; 
v_fst_1619_ = lean_ctor_get(v_val_1615_, 0);
lean_inc(v_fst_1619_);
lean_dec(v_val_1615_);
if (v_isShared_1618_ == 0)
{
lean_ctor_set(v___x_1617_, 0, v_fst_1619_);
v___x_1621_ = v___x_1617_;
goto v_reusejp_1620_;
}
else
{
lean_object* v_reuseFailAlloc_1622_; 
v_reuseFailAlloc_1622_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1622_, 0, v_fst_1619_);
v___x_1621_ = v_reuseFailAlloc_1622_;
goto v_reusejp_1620_;
}
v_reusejp_1620_:
{
return v___x_1621_;
}
}
}
else
{
lean_object* v___x_1614_; 
v___x_1614_ = lean_box(0);
return v___x_1614_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux___redArg___boxed(lean_object* v_x_1624_, lean_object* v_x_1625_, lean_object* v_x_1626_){
_start:
{
lean_object* v_res_1627_; 
v_res_1627_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux___redArg(v_x_1624_, v_x_1625_, v_x_1626_);
lean_dec_ref(v_x_1625_);
return v_res_1627_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux(lean_object* v_00_u03b1_1628_, lean_object* v_x_1629_, lean_object* v_x_1630_, lean_object* v_x_1631_){
_start:
{
lean_object* v___x_1632_; 
v___x_1632_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux___redArg(v_x_1629_, v_x_1630_, v_x_1631_);
return v___x_1632_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux___boxed(lean_object* v_00_u03b1_1633_, lean_object* v_x_1634_, lean_object* v_x_1635_, lean_object* v_x_1636_){
_start:
{
lean_object* v_res_1637_; 
v_res_1637_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux(v_00_u03b1_1633_, v_x_1634_, v_x_1635_, v_x_1636_);
lean_dec_ref(v_x_1635_);
return v_res_1637_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0(lean_object* v_00_u03b1_1638_, lean_object* v_cs_1639_, lean_object* v_k_1640_){
_start:
{
lean_object* v___x_1641_; 
v___x_1641_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(v_cs_1639_, v_k_1640_);
return v___x_1641_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___boxed(lean_object* v_00_u03b1_1642_, lean_object* v_cs_1643_, lean_object* v_k_1644_){
_start:
{
lean_object* v_res_1645_; 
v_res_1645_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0(v_00_u03b1_1642_, v_cs_1643_, v_k_1644_);
lean_dec(v_k_1644_);
lean_dec_ref(v_cs_1643_);
return v_res_1645_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0(lean_object* v_00_u03b1_1646_, lean_object* v_cs_1647_, uint64_t v_h_1648_, lean_object* v_lo_1649_, lean_object* v_hi_1650_){
_start:
{
lean_object* v___x_1651_; 
v___x_1651_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0___redArg(v_cs_1647_, v_h_1648_, v_lo_1649_, v_hi_1650_);
return v___x_1651_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1652_, lean_object* v_cs_1653_, lean_object* v_h_1654_, lean_object* v_lo_1655_, lean_object* v_hi_1656_){
_start:
{
uint64_t v_h_boxed_1657_; lean_object* v_res_1658_; 
v_h_boxed_1657_ = lean_unbox_uint64(v_h_1654_);
lean_dec_ref(v_h_1654_);
v_res_1658_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0(v_00_u03b1_1652_, v_cs_1653_, v_h_boxed_1657_, v_lo_1655_, v_hi_1656_);
lean_dec_ref(v_cs_1653_);
return v_res_1658_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1(lean_object* v_00_u03b1_1659_, lean_object* v_cs_1660_, lean_object* v_k_1661_, uint64_t v_h_1662_, lean_object* v_j_1663_){
_start:
{
lean_object* v___x_1664_; 
v___x_1664_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1___redArg(v_cs_1660_, v_k_1661_, v_h_1662_, v_j_1663_);
return v___x_1664_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1___boxed(lean_object* v_00_u03b1_1665_, lean_object* v_cs_1666_, lean_object* v_k_1667_, lean_object* v_h_1668_, lean_object* v_j_1669_){
_start:
{
uint64_t v_h_boxed_1670_; lean_object* v_res_1671_; 
v_h_boxed_1670_ = lean_unbox_uint64(v_h_1668_);
lean_dec_ref(v_h_1668_);
v_res_1671_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1(v_00_u03b1_1665_, v_cs_1666_, v_k_1667_, v_h_boxed_1670_, v_j_1669_);
lean_dec(v_k_1667_);
lean_dec_ref(v_cs_1666_);
return v_res_1671_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux___redArg(lean_object* v_x_1672_, lean_object* v_x_1673_, lean_object* v_x_1674_){
_start:
{
lean_object* v___x_1675_; lean_object* v___x_1676_; 
v___x_1675_ = lean_box(0);
v___x_1676_ = lean_obj_once(&l_Lean_instInhabitedImportedTree___closed__0, &l_Lean_instInhabitedImportedTree___closed__0_once, _init_l_Lean_instInhabitedImportedTree___closed__0);
switch(lean_ptr_tag(v_x_1672_))
{
case 0:
{
lean_object* v_modIdx_1677_; lean_object* v_tree_1678_; lean_object* v___x_1680_; uint8_t v_isShared_1681_; uint8_t v_isSharedCheck_1695_; 
v_modIdx_1677_ = lean_ctor_get(v_x_1672_, 0);
v_tree_1678_ = lean_ctor_get(v_x_1672_, 1);
v_isSharedCheck_1695_ = !lean_is_exclusive(v_x_1672_);
if (v_isSharedCheck_1695_ == 0)
{
v___x_1680_ = v_x_1672_;
v_isShared_1681_ = v_isSharedCheck_1695_;
goto v_resetjp_1679_;
}
else
{
lean_inc(v_tree_1678_);
lean_inc(v_modIdx_1677_);
lean_dec(v_x_1672_);
v___x_1680_ = lean_box(0);
v_isShared_1681_ = v_isSharedCheck_1695_;
goto v_resetjp_1679_;
}
v_resetjp_1679_:
{
lean_object* v___x_1682_; 
v___x_1682_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_findAux___redArg(v_tree_1678_, v_x_1673_, v_x_1674_);
lean_dec_ref(v_tree_1678_);
if (!lean_is_scalar(v___x_1682_))
{
lean_object* v_val_1684_; lean_object* v___x_1686_; uint8_t v_isShared_1687_; uint8_t v_isSharedCheck_1694_; 
v_val_1684_ = lean_ctor_get(v___x_1682_, 0);
v_isSharedCheck_1694_ = !lean_is_exclusive(v___x_1682_);
if (v_isSharedCheck_1694_ == 0)
{
v___x_1686_ = v___x_1682_;
v_isShared_1687_ = v_isSharedCheck_1694_;
goto v_resetjp_1685_;
}
else
{
lean_inc(v_val_1684_);
lean_dec(v___x_1682_);
v___x_1686_ = lean_box(0);
v_isShared_1687_ = v_isSharedCheck_1694_;
goto v_resetjp_1685_;
}
v_resetjp_1685_:
{
lean_object* v___x_1689_; 
if (v_isShared_1681_ == 0)
{
lean_ctor_set(v___x_1680_, 1, v_modIdx_1677_);
lean_ctor_set(v___x_1680_, 0, v_val_1684_);
v___x_1689_ = v___x_1680_;
goto v_reusejp_1688_;
}
else
{
lean_object* v_reuseFailAlloc_1693_; 
v_reuseFailAlloc_1693_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1693_, 0, v_val_1684_);
lean_ctor_set(v_reuseFailAlloc_1693_, 1, v_modIdx_1677_);
v___x_1689_ = v_reuseFailAlloc_1693_;
goto v_reusejp_1688_;
}
v_reusejp_1688_:
{
lean_object* v___x_1691_; 
if (v_isShared_1687_ == 0)
{
lean_ctor_set(v___x_1686_, 0, v___x_1689_);
v___x_1691_ = v___x_1686_;
goto v_reusejp_1690_;
}
else
{
lean_object* v_reuseFailAlloc_1692_; 
v_reuseFailAlloc_1692_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1692_, 0, v___x_1689_);
v___x_1691_ = v_reuseFailAlloc_1692_;
goto v_reusejp_1690_;
}
v_reusejp_1690_:
{
return v___x_1691_;
}
}
}
}
else
{
lean_object* v___x_1683_; 
lean_del_object(v___x_1680_);
lean_dec(v_modIdx_1677_);
v___x_1683_ = lean_box(0);
return v___x_1683_;
}
}
}
case 1:
{
lean_object* v_entry_x3f_1696_; lean_object* v_children_1697_; lean_object* v___x_1698_; uint8_t v___x_1699_; 
v_entry_x3f_1696_ = lean_ctor_get(v_x_1672_, 1);
lean_inc(v_entry_x3f_1696_);
v_children_1697_ = lean_ctor_get(v_x_1672_, 2);
lean_inc_ref(v_children_1697_);
lean_dec_ref_known(v_x_1672_, 3);
v___x_1698_ = lean_unsigned_to_nat(0u);
v___x_1699_ = lean_nat_dec_eq(v_x_1674_, v___x_1698_);
if (v___x_1699_ == 0)
{
lean_object* v___x_1700_; lean_object* v___x_1701_; lean_object* v___x_1702_; lean_object* v___x_1703_; 
lean_dec(v_entry_x3f_1696_);
v___x_1700_ = lean_unsigned_to_nat(1u);
v___x_1701_ = lean_nat_sub(v_x_1674_, v___x_1700_);
lean_dec(v_x_1674_);
v___x_1702_ = lean_array_get_borrowed(v___x_1675_, v_x_1673_, v___x_1701_);
v___x_1703_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(v_children_1697_, v___x_1702_);
if (!lean_is_scalar(v___x_1703_))
{
lean_object* v_val_1705_; lean_object* v___x_1706_; 
v_val_1705_ = lean_ctor_get(v___x_1703_, 0);
lean_inc(v_val_1705_);
lean_dec_ref_known(v___x_1703_, 1);
v___x_1706_ = lean_array_get(v___x_1676_, v_children_1697_, v_val_1705_);
lean_dec(v_val_1705_);
lean_dec_ref(v_children_1697_);
v_x_1672_ = v___x_1706_;
v_x_1674_ = v___x_1701_;
goto _start;
}
else
{
lean_object* v___x_1704_; 
lean_dec(v___x_1701_);
lean_dec_ref(v_children_1697_);
v___x_1704_ = lean_box(0);
return v___x_1704_;
}
}
else
{
lean_dec_ref(v_children_1697_);
lean_dec(v_x_1674_);
return v_entry_x3f_1696_;
}
}
default: 
{
lean_object* v_entry_x3f_1708_; lean_object* v_children_1709_; lean_object* v___x_1710_; uint8_t v___x_1711_; 
v_entry_x3f_1708_ = lean_ctor_get(v_x_1672_, 1);
lean_inc(v_entry_x3f_1708_);
v_children_1709_ = lean_ctor_get(v_x_1672_, 2);
lean_inc_ref(v_children_1709_);
lean_dec_ref_known(v_x_1672_, 3);
v___x_1710_ = lean_unsigned_to_nat(0u);
v___x_1711_ = lean_nat_dec_eq(v_x_1674_, v___x_1710_);
if (v___x_1711_ == 0)
{
lean_object* v_cs_1712_; lean_object* v___x_1713_; lean_object* v___x_1714_; lean_object* v___x_1715_; lean_object* v___x_1716_; 
lean_dec(v_entry_x3f_1708_);
v_cs_1712_ = lean_thunk_get_own(v_children_1709_);
lean_dec_ref(v_children_1709_);
v___x_1713_ = lean_unsigned_to_nat(1u);
v___x_1714_ = lean_nat_sub(v_x_1674_, v___x_1713_);
lean_dec(v_x_1674_);
v___x_1715_ = lean_array_get_borrowed(v___x_1675_, v_x_1673_, v___x_1714_);
v___x_1716_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(v_cs_1712_, v___x_1715_);
if (!lean_is_scalar(v___x_1716_))
{
lean_object* v_val_1718_; lean_object* v___x_1719_; 
v_val_1718_ = lean_ctor_get(v___x_1716_, 0);
lean_inc(v_val_1718_);
lean_dec_ref_known(v___x_1716_, 1);
v___x_1719_ = lean_array_get(v___x_1676_, v_cs_1712_, v_val_1718_);
lean_dec(v_val_1718_);
lean_dec(v_cs_1712_);
v_x_1672_ = v___x_1719_;
v_x_1674_ = v___x_1714_;
goto _start;
}
else
{
lean_object* v___x_1717_; 
lean_dec(v___x_1714_);
lean_dec(v_cs_1712_);
v___x_1717_ = lean_box(0);
return v___x_1717_;
}
}
else
{
lean_dec_ref(v_children_1709_);
lean_dec(v_x_1674_);
return v_entry_x3f_1708_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux___redArg___boxed(lean_object* v_x_1721_, lean_object* v_x_1722_, lean_object* v_x_1723_){
_start:
{
lean_object* v_res_1724_; 
v_res_1724_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux___redArg(v_x_1721_, v_x_1722_, v_x_1723_);
lean_dec_ref(v_x_1722_);
return v_res_1724_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux(lean_object* v_00_u03b1_1725_, lean_object* v_x_1726_, lean_object* v_x_1727_, lean_object* v_x_1728_){
_start:
{
lean_object* v___x_1729_; 
v___x_1729_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux___redArg(v_x_1726_, v_x_1727_, v_x_1728_);
return v___x_1729_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux___boxed(lean_object* v_00_u03b1_1730_, lean_object* v_x_1731_, lean_object* v_x_1732_, lean_object* v_x_1733_){
_start:
{
lean_object* v_res_1734_; 
v_res_1734_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux(v_00_u03b1_1730_, v_x_1731_, v_x_1732_, v_x_1733_);
lean_dec_ref(v_x_1732_);
return v_res_1734_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_empty___redArg(){
_start:
{
lean_object* v___x_1736_; 
v___x_1736_ = ((lean_object*)(l_Lean_instInhabitedImportedConsts___redArg___closed__1));
return v___x_1736_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_empty___redArg___boxed(lean_object* v___dummy_1737_){
_start:
{
lean_object* v_res_1738_; 
v_res_1738_ = l_Lean_ImportedConsts_empty___redArg();
return v_res_1738_;
}
}
static lean_object* _init_l_Lean_ImportedConsts_empty___closed__0(void){
_start:
{
lean_object* v___x_1739_; 
v___x_1739_ = l_Lean_ImportedConsts_empty___redArg();
return v___x_1739_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_empty(lean_object* v_00_u03b1_1740_){
_start:
{
lean_object* v___x_1741_; 
v___x_1741_ = lean_obj_once(&l_Lean_ImportedConsts_empty___closed__0, &l_Lean_ImportedConsts_empty___closed__0_once, _init_l_Lean_ImportedConsts_empty___closed__0);
return v___x_1741_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_withCache___redArg(lean_object* v_t_1742_){
_start:
{
lean_object* v___x_1744_; lean_object* v_tree_1745_; lean_object* v___x_1747_; uint8_t v_isShared_1748_; uint8_t v_isSharedCheck_1753_; 
v___x_1744_ = lean_imported_consts_cache_new();
v_tree_1745_ = lean_ctor_get(v_t_1742_, 1);
v_isSharedCheck_1753_ = !lean_is_exclusive(v_t_1742_);
if (v_isSharedCheck_1753_ == 0)
{
lean_object* v_unused_1754_; 
v_unused_1754_ = lean_ctor_get(v_t_1742_, 0);
lean_dec(v_unused_1754_);
v___x_1747_ = v_t_1742_;
v_isShared_1748_ = v_isSharedCheck_1753_;
goto v_resetjp_1746_;
}
else
{
lean_inc(v_tree_1745_);
lean_dec(v_t_1742_);
v___x_1747_ = lean_box(0);
v_isShared_1748_ = v_isSharedCheck_1753_;
goto v_resetjp_1746_;
}
v_resetjp_1746_:
{
lean_object* v___x_1749_; lean_object* v___x_1751_; 
v___x_1749_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1749_, 0, v___x_1744_);
if (v_isShared_1748_ == 0)
{
lean_ctor_set(v___x_1747_, 0, v___x_1749_);
v___x_1751_ = v___x_1747_;
goto v_reusejp_1750_;
}
else
{
lean_object* v_reuseFailAlloc_1752_; 
v_reuseFailAlloc_1752_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1752_, 0, v___x_1749_);
lean_ctor_set(v_reuseFailAlloc_1752_, 1, v_tree_1745_);
v___x_1751_ = v_reuseFailAlloc_1752_;
goto v_reusejp_1750_;
}
v_reusejp_1750_:
{
return v___x_1751_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_withCache___redArg___boxed(lean_object* v_t_1755_, lean_object* v_a_1756_){
_start:
{
lean_object* v_res_1757_; 
v_res_1757_ = l_Lean_ImportedConsts_withCache___redArg(v_t_1755_);
return v_res_1757_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_withCache(lean_object* v_00_u03b1_1758_, lean_object* v_t_1759_){
_start:
{
lean_object* v___x_1761_; 
v___x_1761_ = l_Lean_ImportedConsts_withCache___redArg(v_t_1759_);
return v___x_1761_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_withCache___boxed(lean_object* v_00_u03b1_1762_, lean_object* v_t_1763_, lean_object* v_a_1764_){
_start:
{
lean_object* v_res_1765_; 
v_res_1765_ = l_Lean_ImportedConsts_withCache(v_00_u03b1_1762_, v_t_1763_);
return v_res_1765_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findEntry_x3f___redArg(lean_object* v_t_1766_, lean_object* v_n_1767_){
_start:
{
lean_object* v_tree_1768_; lean_object* v___x_1769_; lean_object* v___x_1770_; lean_object* v_path_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; 
v_tree_1768_ = lean_ctor_get(v_t_1766_, 1);
lean_inc_ref(v_tree_1768_);
lean_dec_ref(v_t_1766_);
v___x_1769_ = lean_unsigned_to_nat(8u);
v___x_1770_ = lean_mk_empty_array_with_capacity(v___x_1769_);
v_path_1771_ = l___private_Lean_ConstTrie_0__Lean_prefixesOf(v_n_1767_, v___x_1770_);
v___x_1772_ = lean_array_get_size(v_path_1771_);
v___x_1773_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux___redArg(v_tree_1768_, v_path_1771_, v___x_1772_);
lean_dec_ref(v_path_1771_);
return v___x_1773_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findEntry_x3f(lean_object* v_00_u03b1_1774_, lean_object* v_t_1775_, lean_object* v_n_1776_){
_start:
{
lean_object* v___x_1777_; 
v___x_1777_ = l_Lean_ImportedConsts_findEntry_x3f___redArg(v_t_1775_, v_n_1776_);
return v___x_1777_;
}
}
LEAN_EXPORT lean_object* lean_imported_extra_consts_find_entry_core(lean_object* v_t_1778_, lean_object* v_n_1779_){
_start:
{
lean_object* v___x_1780_; 
v___x_1780_ = l_Lean_ImportedConsts_findEntry_x3f___redArg(v_t_1778_, v_n_1779_);
return v___x_1780_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_findExtraEntryCachedImpl___boxed(lean_object* v_cache_x3f_1784_, lean_object* v_t_1785_, lean_object* v_n_1786_){
_start:
{
lean_object* v_res_1787_; 
v_res_1787_ = lean_imported_extra_consts_find_entry_cached(v_cache_x3f_1784_, v_t_1785_, v_n_1786_);
lean_dec(v_n_1786_);
lean_dec_ref(v_t_1785_);
lean_dec(v_cache_x3f_1784_);
return v_res_1787_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findExtraEntryCached_x3f(lean_object* v_t_1788_, lean_object* v_n_1789_){
_start:
{
lean_object* v_cache_x3f_1790_; lean_object* v___x_1791_; 
v_cache_x3f_1790_ = lean_ctor_get(v_t_1788_, 0);
v___x_1791_ = lean_imported_extra_consts_find_entry_cached(v_cache_x3f_1790_, v_t_1788_, v_n_1789_);
return v___x_1791_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findExtraEntryCached_x3f___boxed(lean_object* v_t_1792_, lean_object* v_n_1793_){
_start:
{
lean_object* v_res_1794_; 
v_res_1794_ = l_Lean_ImportedConsts_findExtraEntryCached_x3f(v_t_1792_, v_n_1793_);
lean_dec(v_n_1793_);
lean_dec_ref(v_t_1792_);
return v_res_1794_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_findExtraModIdxCachedImpl___boxed(lean_object* v_cache_x3f_1798_, lean_object* v_t_1799_, lean_object* v_n_1800_){
_start:
{
lean_object* v_res_1801_; 
v_res_1801_ = lean_imported_extra_consts_find_mod_idx_cached(v_cache_x3f_1798_, v_t_1799_, v_n_1800_);
lean_dec(v_n_1800_);
lean_dec_ref(v_t_1799_);
lean_dec(v_cache_x3f_1798_);
return v_res_1801_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findExtraModIdxCached_x3f(lean_object* v_t_1802_, lean_object* v_n_1803_){
_start:
{
lean_object* v_cache_x3f_1804_; lean_object* v___x_1805_; lean_object* v_zero_1806_; uint8_t v_isZero_1807_; 
v_cache_x3f_1804_ = lean_ctor_get(v_t_1802_, 0);
v___x_1805_ = lean_imported_extra_consts_find_mod_idx_cached(v_cache_x3f_1804_, v_t_1802_, v_n_1803_);
v_zero_1806_ = lean_unsigned_to_nat(0u);
v_isZero_1807_ = lean_nat_dec_eq(v___x_1805_, v_zero_1806_);
if (v_isZero_1807_ == 1)
{
lean_object* v___x_1808_; 
lean_dec(v___x_1805_);
v___x_1808_ = lean_box(0);
return v___x_1808_;
}
else
{
lean_object* v_one_1809_; lean_object* v_n_1810_; lean_object* v___x_1811_; 
v_one_1809_ = lean_unsigned_to_nat(1u);
v_n_1810_ = lean_nat_sub(v___x_1805_, v_one_1809_);
lean_dec(v___x_1805_);
v___x_1811_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1811_, 0, v_n_1810_);
return v___x_1811_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findExtraModIdxCached_x3f___boxed(lean_object* v_t_1812_, lean_object* v_n_1813_){
_start:
{
lean_object* v_res_1814_; 
v_res_1814_ = l_Lean_ImportedConsts_findExtraModIdxCached_x3f(v_t_1812_, v_n_1813_);
lean_dec(v_n_1813_);
lean_dec_ref(v_t_1812_);
return v_res_1814_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_find_x3f___redArg(lean_object* v_t_1815_, lean_object* v_n_1816_){
_start:
{
lean_object* v_tree_1817_; lean_object* v___x_1818_; lean_object* v___x_1819_; lean_object* v_path_1820_; lean_object* v___x_1821_; lean_object* v___x_1822_; 
v_tree_1817_ = lean_ctor_get(v_t_1815_, 1);
lean_inc_ref(v_tree_1817_);
lean_dec_ref(v_t_1815_);
v___x_1818_ = lean_unsigned_to_nat(8u);
v___x_1819_ = lean_mk_empty_array_with_capacity(v___x_1818_);
v_path_1820_ = l___private_Lean_ConstTrie_0__Lean_prefixesOf(v_n_1816_, v___x_1819_);
v___x_1821_ = lean_array_get_size(v_path_1820_);
v___x_1822_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux___redArg(v_tree_1817_, v_path_1820_, v___x_1821_);
lean_dec_ref(v_path_1820_);
return v___x_1822_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_find_x3f(lean_object* v_00_u03b1_1823_, lean_object* v_t_1824_, lean_object* v_n_1825_){
_start:
{
lean_object* v___x_1826_; 
v___x_1826_ = l_Lean_ImportedConsts_find_x3f___redArg(v_t_1824_, v_n_1825_);
return v___x_1826_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_bucketCount(lean_object* v_total_1827_){
_start:
{
lean_object* v___x_1828_; lean_object* v___x_1829_; lean_object* v___x_1830_; lean_object* v___x_1831_; lean_object* v___x_1832_; 
v___x_1828_ = lean_unsigned_to_nat(1u);
v___x_1829_ = lean_nat_log2(v_total_1827_);
v___x_1830_ = lean_unsigned_to_nat(3u);
v___x_1831_ = lean_nat_add(v___x_1829_, v___x_1830_);
lean_dec(v___x_1829_);
v___x_1832_ = lean_nat_shiftl(v___x_1828_, v___x_1831_);
lean_dec(v___x_1831_);
return v___x_1832_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_bucketCount___boxed(lean_object* v_total_1833_){
_start:
{
lean_object* v_res_1834_; 
v_res_1834_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_bucketCount(v_total_1833_);
lean_dec(v_total_1833_);
return v_res_1834_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_bucketIdx(uint64_t v_hash_1835_, lean_object* v_n_1836_){
_start:
{
uint64_t v___x_1837_; uint64_t v___x_1838_; uint64_t v___x_1839_; uint64_t v___x_1840_; lean_object* v___x_1841_; 
v___x_1837_ = lean_uint64_of_nat(v_n_1836_);
v___x_1838_ = 1ULL;
v___x_1839_ = lean_uint64_sub(v___x_1837_, v___x_1838_);
v___x_1840_ = lean_uint64_land(v_hash_1835_, v___x_1839_);
v___x_1841_ = lean_uint64_to_nat(v___x_1840_);
return v___x_1841_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_bucketIdx___boxed(lean_object* v_hash_1842_, lean_object* v_n_1843_){
_start:
{
uint64_t v_hash_boxed_1844_; lean_object* v_res_1845_; 
v_hash_boxed_1844_ = lean_unbox_uint64(v_hash_1842_);
lean_dec_ref(v_hash_1842_);
v_res_1845_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_bucketIdx(v_hash_boxed_1844_, v_n_1843_);
lean_dec(v_n_1843_);
return v_res_1845_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_ConstTrie_0__Lean_ImportedConsts_updateMask(uint8_t v_old_1846_, uint8_t v_mask_1847_){
_start:
{
uint8_t v___x_1848_; uint8_t v___x_1849_; 
v___x_1848_ = 255;
v___x_1849_ = lean_uint8_dec_eq(v_old_1846_, v___x_1848_);
if (v___x_1849_ == 0)
{
uint8_t v___x_1850_; 
v___x_1850_ = lean_uint8_land(v_old_1846_, v_mask_1847_);
return v___x_1850_;
}
else
{
uint8_t v___x_1851_; uint8_t v___x_1852_; 
v___x_1851_ = 0;
v___x_1852_ = lean_uint8_dec_eq(v_mask_1847_, v___x_1851_);
if (v___x_1852_ == 0)
{
uint8_t v___x_1853_; 
v___x_1853_ = lean_uint8_land(v_old_1846_, v_mask_1847_);
return v___x_1853_;
}
else
{
uint8_t v___x_1854_; 
v___x_1854_ = 128;
return v___x_1854_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_updateMask___boxed(lean_object* v_old_1855_, lean_object* v_mask_1856_){
_start:
{
uint8_t v_old_boxed_1857_; uint8_t v_mask_boxed_1858_; uint8_t v_res_1859_; lean_object* v_r_1860_; 
v_old_boxed_1857_ = lean_unbox(v_old_1855_);
v_mask_boxed_1858_ = lean_unbox(v_mask_1856_);
v_res_1859_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_updateMask(v_old_boxed_1857_, v_mask_boxed_1858_);
v_r_1860_ = lean_box(v_res_1859_);
return v_r_1860_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_addMask___redArg(uint8_t v_mask_1861_, lean_object* v_masks_1862_, lean_object* v_c_1863_){
_start:
{
uint64_t v___y_1865_; lean_object* v___y_1885_; lean_object* v_key_1888_; 
v_key_1888_ = lean_ctor_get(v_c_1863_, 0);
v___y_1885_ = v_key_1888_;
goto v___jp_1884_;
v___jp_1864_:
{
lean_object* v___x_1866_; uint64_t v___x_1867_; uint64_t v___x_1868_; uint64_t v___x_1869_; uint64_t v___x_1870_; lean_object* v_i_1871_; uint8_t v___x_1872_; 
v___x_1866_ = lean_byte_array_size(v_masks_1862_);
v___x_1867_ = lean_uint64_of_nat(v___x_1866_);
v___x_1868_ = 1ULL;
v___x_1869_ = lean_uint64_sub(v___x_1867_, v___x_1868_);
v___x_1870_ = lean_uint64_land(v___y_1865_, v___x_1869_);
v_i_1871_ = lean_uint64_to_nat(v___x_1870_);
v___x_1872_ = lean_nat_dec_lt(v_i_1871_, v___x_1866_);
if (v___x_1872_ == 0)
{
lean_dec(v_i_1871_);
return v_masks_1862_;
}
else
{
uint8_t v___x_1873_; uint8_t v___x_1874_; uint8_t v___x_1875_; 
v___x_1873_ = lean_byte_array_fget(v_masks_1862_, v_i_1871_);
v___x_1874_ = 255;
v___x_1875_ = lean_uint8_dec_eq(v___x_1873_, v___x_1874_);
if (v___x_1875_ == 0)
{
uint8_t v___x_1876_; lean_object* v___x_1877_; 
v___x_1876_ = lean_uint8_land(v___x_1873_, v_mask_1861_);
v___x_1877_ = lean_byte_array_fset(v_masks_1862_, v_i_1871_, v___x_1876_);
lean_dec(v_i_1871_);
return v___x_1877_;
}
else
{
uint8_t v___x_1878_; uint8_t v___x_1879_; 
v___x_1878_ = 0;
v___x_1879_ = lean_uint8_dec_eq(v_mask_1861_, v___x_1878_);
if (v___x_1879_ == 0)
{
uint8_t v___x_1880_; lean_object* v___x_1881_; 
v___x_1880_ = lean_uint8_land(v___x_1873_, v_mask_1861_);
v___x_1881_ = lean_byte_array_fset(v_masks_1862_, v_i_1871_, v___x_1880_);
lean_dec(v_i_1871_);
return v___x_1881_;
}
else
{
uint8_t v___x_1882_; lean_object* v___x_1883_; 
v___x_1882_ = 128;
v___x_1883_ = lean_byte_array_fset(v_masks_1862_, v_i_1871_, v___x_1882_);
lean_dec(v_i_1871_);
return v___x_1883_;
}
}
}
}
v___jp_1884_:
{
if (lean_obj_tag(v___y_1885_) == 0)
{
uint64_t v___x_1886_; 
v___x_1886_ = 1723ULL;
v___y_1865_ = v___x_1886_;
goto v___jp_1864_;
}
else
{
uint64_t v_hash_1887_; 
v_hash_1887_ = lean_ctor_get_uint64(v___y_1885_, sizeof(void*)*2);
v___y_1865_ = v_hash_1887_;
goto v___jp_1864_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_addMask___redArg___boxed(lean_object* v_mask_1889_, lean_object* v_masks_1890_, lean_object* v_c_1891_){
_start:
{
uint8_t v_mask_boxed_1892_; lean_object* v_res_1893_; 
v_mask_boxed_1892_ = lean_unbox(v_mask_1889_);
v_res_1893_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_addMask___redArg(v_mask_boxed_1892_, v_masks_1890_, v_c_1891_);
lean_dec_ref(v_c_1891_);
return v_res_1893_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_addMask(lean_object* v_00_u03b1_1894_, uint8_t v_mask_1895_, lean_object* v_masks_1896_, lean_object* v_c_1897_){
_start:
{
uint64_t v___y_1899_; lean_object* v___y_1919_; lean_object* v_key_1922_; 
v_key_1922_ = lean_ctor_get(v_c_1897_, 0);
v___y_1919_ = v_key_1922_;
goto v___jp_1918_;
v___jp_1898_:
{
lean_object* v___x_1900_; uint64_t v___x_1901_; uint64_t v___x_1902_; uint64_t v___x_1903_; uint64_t v___x_1904_; lean_object* v_i_1905_; uint8_t v___x_1906_; 
v___x_1900_ = lean_byte_array_size(v_masks_1896_);
v___x_1901_ = lean_uint64_of_nat(v___x_1900_);
v___x_1902_ = 1ULL;
v___x_1903_ = lean_uint64_sub(v___x_1901_, v___x_1902_);
v___x_1904_ = lean_uint64_land(v___y_1899_, v___x_1903_);
v_i_1905_ = lean_uint64_to_nat(v___x_1904_);
v___x_1906_ = lean_nat_dec_lt(v_i_1905_, v___x_1900_);
if (v___x_1906_ == 0)
{
lean_dec(v_i_1905_);
return v_masks_1896_;
}
else
{
uint8_t v___x_1907_; uint8_t v___x_1908_; uint8_t v___x_1909_; 
v___x_1907_ = lean_byte_array_fget(v_masks_1896_, v_i_1905_);
v___x_1908_ = 255;
v___x_1909_ = lean_uint8_dec_eq(v___x_1907_, v___x_1908_);
if (v___x_1909_ == 0)
{
uint8_t v___x_1910_; lean_object* v___x_1911_; 
v___x_1910_ = lean_uint8_land(v___x_1907_, v_mask_1895_);
v___x_1911_ = lean_byte_array_fset(v_masks_1896_, v_i_1905_, v___x_1910_);
lean_dec(v_i_1905_);
return v___x_1911_;
}
else
{
uint8_t v___x_1912_; uint8_t v___x_1913_; 
v___x_1912_ = 0;
v___x_1913_ = lean_uint8_dec_eq(v_mask_1895_, v___x_1912_);
if (v___x_1913_ == 0)
{
uint8_t v___x_1914_; lean_object* v___x_1915_; 
v___x_1914_ = lean_uint8_land(v___x_1907_, v_mask_1895_);
v___x_1915_ = lean_byte_array_fset(v_masks_1896_, v_i_1905_, v___x_1914_);
lean_dec(v_i_1905_);
return v___x_1915_;
}
else
{
uint8_t v___x_1916_; lean_object* v___x_1917_; 
v___x_1916_ = 128;
v___x_1917_ = lean_byte_array_fset(v_masks_1896_, v_i_1905_, v___x_1916_);
lean_dec(v_i_1905_);
return v___x_1917_;
}
}
}
}
v___jp_1918_:
{
if (lean_obj_tag(v___y_1919_) == 0)
{
uint64_t v___x_1920_; 
v___x_1920_ = 1723ULL;
v___y_1899_ = v___x_1920_;
goto v___jp_1898_;
}
else
{
uint64_t v_hash_1921_; 
v_hash_1921_ = lean_ctor_get_uint64(v___y_1919_, sizeof(void*)*2);
v___y_1899_ = v_hash_1921_;
goto v___jp_1898_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_addMask___boxed(lean_object* v_00_u03b1_1923_, lean_object* v_mask_1924_, lean_object* v_masks_1925_, lean_object* v_c_1926_){
_start:
{
uint8_t v_mask_boxed_1927_; lean_object* v_res_1928_; 
v_mask_boxed_1927_ = lean_unbox(v_mask_1924_);
v_res_1928_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_addMask(v_00_u03b1_1923_, v_mask_boxed_1927_, v_masks_1925_, v_c_1926_);
lean_dec_ref(v_c_1926_);
return v_res_1928_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__0___redArg(uint8_t v___x_1929_, lean_object* v_as_1930_, size_t v_i_1931_, size_t v_stop_1932_, lean_object* v_b_1933_){
_start:
{
lean_object* v___y_1935_; uint64_t v___y_1940_; lean_object* v___y_1960_; uint8_t v___x_1963_; 
v___x_1963_ = lean_usize_dec_eq(v_i_1931_, v_stop_1932_);
if (v___x_1963_ == 0)
{
lean_object* v___x_1964_; lean_object* v_key_1965_; 
v___x_1964_ = lean_array_uget_borrowed(v_as_1930_, v_i_1931_);
v_key_1965_ = lean_ctor_get(v___x_1964_, 0);
v___y_1960_ = v_key_1965_;
goto v___jp_1959_;
}
else
{
return v_b_1933_;
}
v___jp_1934_:
{
size_t v___x_1936_; size_t v___x_1937_; 
v___x_1936_ = ((size_t)1ULL);
v___x_1937_ = lean_usize_add(v_i_1931_, v___x_1936_);
v_i_1931_ = v___x_1937_;
v_b_1933_ = v___y_1935_;
goto _start;
}
v___jp_1939_:
{
lean_object* v___x_1941_; uint64_t v___x_1942_; uint64_t v___x_1943_; uint64_t v___x_1944_; uint64_t v___x_1945_; lean_object* v_i_1946_; uint8_t v___x_1947_; 
v___x_1941_ = lean_byte_array_size(v_b_1933_);
v___x_1942_ = lean_uint64_of_nat(v___x_1941_);
v___x_1943_ = 1ULL;
v___x_1944_ = lean_uint64_sub(v___x_1942_, v___x_1943_);
v___x_1945_ = lean_uint64_land(v___y_1940_, v___x_1944_);
v_i_1946_ = lean_uint64_to_nat(v___x_1945_);
v___x_1947_ = lean_nat_dec_lt(v_i_1946_, v___x_1941_);
if (v___x_1947_ == 0)
{
lean_dec(v_i_1946_);
v___y_1935_ = v_b_1933_;
goto v___jp_1934_;
}
else
{
uint8_t v___x_1948_; uint8_t v___x_1949_; uint8_t v___x_1950_; 
v___x_1948_ = lean_byte_array_fget(v_b_1933_, v_i_1946_);
v___x_1949_ = 255;
v___x_1950_ = lean_uint8_dec_eq(v___x_1948_, v___x_1949_);
if (v___x_1950_ == 0)
{
uint8_t v___x_1951_; lean_object* v___x_1952_; 
v___x_1951_ = lean_uint8_land(v___x_1948_, v___x_1929_);
v___x_1952_ = lean_byte_array_fset(v_b_1933_, v_i_1946_, v___x_1951_);
lean_dec(v_i_1946_);
v___y_1935_ = v___x_1952_;
goto v___jp_1934_;
}
else
{
uint8_t v___x_1953_; uint8_t v___x_1954_; 
v___x_1953_ = 0;
v___x_1954_ = lean_uint8_dec_eq(v___x_1929_, v___x_1953_);
if (v___x_1954_ == 0)
{
uint8_t v___x_1955_; lean_object* v___x_1956_; 
v___x_1955_ = lean_uint8_land(v___x_1948_, v___x_1929_);
v___x_1956_ = lean_byte_array_fset(v_b_1933_, v_i_1946_, v___x_1955_);
lean_dec(v_i_1946_);
v___y_1935_ = v___x_1956_;
goto v___jp_1934_;
}
else
{
uint8_t v___x_1957_; lean_object* v___x_1958_; 
v___x_1957_ = 128;
v___x_1958_ = lean_byte_array_fset(v_b_1933_, v_i_1946_, v___x_1957_);
lean_dec(v_i_1946_);
v___y_1935_ = v___x_1958_;
goto v___jp_1934_;
}
}
}
}
v___jp_1959_:
{
if (lean_obj_tag(v___y_1960_) == 0)
{
uint64_t v___x_1961_; 
v___x_1961_ = 1723ULL;
v___y_1940_ = v___x_1961_;
goto v___jp_1939_;
}
else
{
uint64_t v_hash_1962_; 
v_hash_1962_ = lean_ctor_get_uint64(v___y_1960_, sizeof(void*)*2);
v___y_1940_ = v_hash_1962_;
goto v___jp_1939_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__0___redArg___boxed(lean_object* v___x_1966_, lean_object* v_as_1967_, lean_object* v_i_1968_, lean_object* v_stop_1969_, lean_object* v_b_1970_){
_start:
{
uint8_t v___x_514__boxed_1971_; size_t v_i_boxed_1972_; size_t v_stop_boxed_1973_; lean_object* v_res_1974_; 
v___x_514__boxed_1971_ = lean_unbox(v___x_1966_);
v_i_boxed_1972_ = lean_unbox_usize(v_i_1968_);
lean_dec(v_i_1968_);
v_stop_boxed_1973_ = lean_unbox_usize(v_stop_1969_);
lean_dec(v_stop_1969_);
v_res_1974_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__0___redArg(v___x_514__boxed_1971_, v_as_1967_, v_i_boxed_1972_, v_stop_boxed_1973_, v_b_1970_);
lean_dec_ref(v_as_1967_);
return v_res_1974_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__1___redArg(lean_object* v_covered_1977_, lean_object* v_as_1978_, size_t v_i_1979_, size_t v_stop_1980_, lean_object* v_b_1981_){
_start:
{
lean_object* v___y_1983_; uint8_t v___x_1987_; 
v___x_1987_ = lean_usize_dec_eq(v_i_1979_, v_stop_1980_);
if (v___x_1987_ == 0)
{
lean_object* v___x_1988_; lean_object* v_fst_1989_; lean_object* v_snd_1990_; lean_object* v___x_1991_; lean_object* v___x_1992_; uint64_t v___x_1993_; uint8_t v___x_1994_; uint8_t v___x_1995_; uint8_t v___x_1996_; lean_object* v___y_1998_; 
v___x_1988_ = lean_array_uget_borrowed(v_as_1978_, v_i_1979_);
v_fst_1989_ = lean_ctor_get(v___x_1988_, 0);
v_snd_1990_ = lean_ctor_get(v___x_1988_, 1);
v___x_1991_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__1___redArg___boxed__const__1));
v___x_1992_ = lean_array_get_borrowed(v___x_1991_, v_covered_1977_, v_fst_1989_);
v___x_1993_ = lean_unbox_uint64(v___x_1992_);
v___x_1994_ = lean_uint64_to_uint8(v___x_1993_);
v___x_1995_ = 127;
v___x_1996_ = lean_uint8_land(v___x_1994_, v___x_1995_);
switch(lean_obj_tag(v_snd_1990_))
{
case 0:
{
lean_object* v___x_2005_; 
v___x_2005_ = ((lean_object*)(l_Lean_instInhabitedConstTrie___redArg___closed__0));
v___y_1998_ = v___x_2005_;
goto v___jp_1997_;
}
case 1:
{
lean_object* v_children_2006_; 
v_children_2006_ = lean_ctor_get(v_snd_1990_, 1);
v___y_1998_ = v_children_2006_;
goto v___jp_1997_;
}
default: 
{
lean_object* v_children_2007_; 
v_children_2007_ = lean_ctor_get(v_snd_1990_, 2);
v___y_1998_ = v_children_2007_;
goto v___jp_1997_;
}
}
v___jp_1997_:
{
lean_object* v___x_1999_; lean_object* v___x_2000_; uint8_t v___x_2001_; 
v___x_1999_ = lean_unsigned_to_nat(0u);
v___x_2000_ = lean_array_get_size(v___y_1998_);
v___x_2001_ = lean_nat_dec_lt(v___x_1999_, v___x_2000_);
if (v___x_2001_ == 0)
{
v___y_1983_ = v_b_1981_;
goto v___jp_1982_;
}
else
{
size_t v___x_2002_; size_t v___x_2003_; lean_object* v___x_2004_; 
v___x_2002_ = ((size_t)0ULL);
v___x_2003_ = lean_usize_of_nat(v___x_2000_);
v___x_2004_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__0___redArg(v___x_1996_, v___y_1998_, v___x_2002_, v___x_2003_, v_b_1981_);
v___y_1983_ = v___x_2004_;
goto v___jp_1982_;
}
}
}
else
{
return v_b_1981_;
}
v___jp_1982_:
{
size_t v___x_1984_; size_t v___x_1985_; 
v___x_1984_ = ((size_t)1ULL);
v___x_1985_ = lean_usize_add(v_i_1979_, v___x_1984_);
v_i_1979_ = v___x_1985_;
v_b_1981_ = v___y_1983_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__1___redArg___boxed(lean_object* v_covered_2008_, lean_object* v_as_2009_, lean_object* v_i_2010_, lean_object* v_stop_2011_, lean_object* v_b_2012_){
_start:
{
size_t v_i_boxed_2013_; size_t v_stop_boxed_2014_; lean_object* v_res_2015_; 
v_i_boxed_2013_ = lean_unbox_usize(v_i_2010_);
lean_dec(v_i_2010_);
v_stop_boxed_2014_ = lean_unbox_usize(v_stop_2011_);
lean_dec(v_stop_2011_);
v_res_2015_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__1___redArg(v_covered_2008_, v_as_2009_, v_i_boxed_2013_, v_stop_boxed_2014_, v_b_2012_);
lean_dec_ref(v_as_2009_);
lean_dec_ref(v_covered_2008_);
return v_res_2015_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks___redArg(lean_object* v_cands_2016_, lean_object* v_covered_2017_, lean_object* v_n_2018_){
_start:
{
uint8_t v___x_2019_; lean_object* v___x_2020_; lean_object* v___x_2021_; lean_object* v___x_2022_; uint8_t v___x_2023_; 
v___x_2019_ = 255;
v___x_2020_ = lean_byte_array_replicate(v_n_2018_, v___x_2019_);
v___x_2021_ = lean_unsigned_to_nat(0u);
v___x_2022_ = lean_array_get_size(v_cands_2016_);
v___x_2023_ = lean_nat_dec_lt(v___x_2021_, v___x_2022_);
if (v___x_2023_ == 0)
{
return v___x_2020_;
}
else
{
size_t v___x_2024_; size_t v___x_2025_; lean_object* v___x_2026_; 
v___x_2024_ = ((size_t)0ULL);
v___x_2025_ = lean_usize_of_nat(v___x_2022_);
v___x_2026_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__1___redArg(v_covered_2017_, v_cands_2016_, v___x_2024_, v___x_2025_, v___x_2020_);
return v___x_2026_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks___redArg___boxed(lean_object* v_cands_2027_, lean_object* v_covered_2028_, lean_object* v_n_2029_){
_start:
{
lean_object* v_res_2030_; 
v_res_2030_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks___redArg(v_cands_2027_, v_covered_2028_, v_n_2029_);
lean_dec(v_n_2029_);
lean_dec_ref(v_covered_2028_);
lean_dec_ref(v_cands_2027_);
return v_res_2030_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks(lean_object* v_00_u03b1_2031_, lean_object* v_cands_2032_, lean_object* v_covered_2033_, lean_object* v_n_2034_){
_start:
{
lean_object* v___x_2035_; 
v___x_2035_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks___redArg(v_cands_2032_, v_covered_2033_, v_n_2034_);
return v___x_2035_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks___boxed(lean_object* v_00_u03b1_2036_, lean_object* v_cands_2037_, lean_object* v_covered_2038_, lean_object* v_n_2039_){
_start:
{
lean_object* v_res_2040_; 
v_res_2040_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks(v_00_u03b1_2036_, v_cands_2037_, v_covered_2038_, v_n_2039_);
lean_dec(v_n_2039_);
lean_dec_ref(v_covered_2038_);
lean_dec_ref(v_cands_2037_);
return v_res_2040_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__0(lean_object* v_00_u03b1_2041_, uint8_t v___x_2042_, lean_object* v_as_2043_, size_t v_i_2044_, size_t v_stop_2045_, lean_object* v_b_2046_){
_start:
{
lean_object* v___x_2047_; 
v___x_2047_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__0___redArg(v___x_2042_, v_as_2043_, v_i_2044_, v_stop_2045_, v_b_2046_);
return v___x_2047_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__0___boxed(lean_object* v_00_u03b1_2048_, lean_object* v___x_2049_, lean_object* v_as_2050_, lean_object* v_i_2051_, lean_object* v_stop_2052_, lean_object* v_b_2053_){
_start:
{
uint8_t v___x_662__boxed_2054_; size_t v_i_boxed_2055_; size_t v_stop_boxed_2056_; lean_object* v_res_2057_; 
v___x_662__boxed_2054_ = lean_unbox(v___x_2049_);
v_i_boxed_2055_ = lean_unbox_usize(v_i_2051_);
lean_dec(v_i_2051_);
v_stop_boxed_2056_ = lean_unbox_usize(v_stop_2052_);
lean_dec(v_stop_2052_);
v_res_2057_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__0(v_00_u03b1_2048_, v___x_662__boxed_2054_, v_as_2050_, v_i_boxed_2055_, v_stop_boxed_2056_, v_b_2053_);
lean_dec_ref(v_as_2050_);
return v_res_2057_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__1(lean_object* v_00_u03b1_2058_, lean_object* v_covered_2059_, lean_object* v_as_2060_, size_t v_i_2061_, size_t v_stop_2062_, lean_object* v_b_2063_){
_start:
{
lean_object* v___x_2064_; 
v___x_2064_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__1___redArg(v_covered_2059_, v_as_2060_, v_i_2061_, v_stop_2062_, v_b_2063_);
return v___x_2064_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__1___boxed(lean_object* v_00_u03b1_2065_, lean_object* v_covered_2066_, lean_object* v_as_2067_, lean_object* v_i_2068_, lean_object* v_stop_2069_, lean_object* v_b_2070_){
_start:
{
size_t v_i_boxed_2071_; size_t v_stop_boxed_2072_; lean_object* v_res_2073_; 
v_i_boxed_2071_ = lean_unbox_usize(v_i_2068_);
lean_dec(v_i_2068_);
v_stop_boxed_2072_ = lean_unbox_usize(v_stop_2069_);
lean_dec(v_stop_2069_);
v_res_2073_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__1(v_00_u03b1_2065_, v_covered_2066_, v_as_2067_, v_i_boxed_2071_, v_stop_boxed_2072_, v_b_2070_);
lean_dec_ref(v_as_2067_);
lean_dec_ref(v_covered_2066_);
return v_res_2073_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_ConstTrie_0__Lean_ImportedConsts_needsCheck(lean_object* v_masks_2074_, uint64_t v_hash_2075_){
_start:
{
uint8_t v___x_2076_; uint8_t v___x_2077_; 
v___x_2076_ = l_ByteArray_isEmpty(v_masks_2074_);
v___x_2077_ = 1;
if (v___x_2076_ == 0)
{
lean_object* v___x_2078_; uint64_t v___x_2079_; uint64_t v___x_2080_; uint64_t v___x_2081_; uint64_t v___x_2082_; lean_object* v_i_2083_; uint8_t v___x_2084_; 
v___x_2078_ = lean_byte_array_size(v_masks_2074_);
v___x_2079_ = lean_uint64_of_nat(v___x_2078_);
v___x_2080_ = 1ULL;
v___x_2081_ = lean_uint64_sub(v___x_2079_, v___x_2080_);
v___x_2082_ = lean_uint64_land(v_hash_2075_, v___x_2081_);
v_i_2083_ = lean_uint64_to_nat(v___x_2082_);
v___x_2084_ = lean_nat_dec_lt(v_i_2083_, v___x_2078_);
if (v___x_2084_ == 0)
{
lean_dec(v_i_2083_);
return v___x_2077_;
}
else
{
uint8_t v___x_2085_; uint8_t v___x_2086_; uint8_t v___x_2087_; 
v___x_2085_ = lean_byte_array_fget(v_masks_2074_, v_i_2083_);
lean_dec(v_i_2083_);
v___x_2086_ = 0;
v___x_2087_ = lean_uint8_dec_eq(v___x_2085_, v___x_2086_);
return v___x_2087_;
}
}
else
{
return v___x_2077_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_needsCheck___boxed(lean_object* v_masks_2088_, lean_object* v_hash_2089_){
_start:
{
uint64_t v_hash_boxed_2090_; uint8_t v_res_2091_; lean_object* v_r_2092_; 
v_hash_boxed_2090_ = lean_unbox_uint64(v_hash_2089_);
lean_dec_ref(v_hash_2089_);
v_res_2091_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_needsCheck(v_masks_2088_, v_hash_boxed_2090_);
lean_dec_ref(v_masks_2088_);
v_r_2092_ = lean_box(v_res_2091_);
return v_r_2092_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_masksFor___redArg(lean_object* v_cands_2093_, lean_object* v_covered_2094_, lean_object* v_total_2095_){
_start:
{
lean_object* v___x_2096_; lean_object* v___x_2097_; uint8_t v___x_2098_; 
v___x_2096_ = lean_array_get_size(v_covered_2094_);
v___x_2097_ = lean_unsigned_to_nat(0u);
v___x_2098_ = lean_nat_dec_eq(v___x_2096_, v___x_2097_);
if (v___x_2098_ == 0)
{
lean_object* v___x_2099_; uint8_t v___x_2100_; 
v___x_2099_ = lean_unsigned_to_nat(64u);
v___x_2100_ = lean_nat_dec_lt(v_total_2095_, v___x_2099_);
if (v___x_2100_ == 0)
{
lean_object* v___x_2101_; lean_object* v___x_2102_; lean_object* v___x_2103_; lean_object* v___x_2104_; lean_object* v___x_2105_; lean_object* v___x_2106_; 
v___x_2101_ = lean_unsigned_to_nat(1u);
v___x_2102_ = lean_nat_log2(v_total_2095_);
v___x_2103_ = lean_unsigned_to_nat(3u);
v___x_2104_ = lean_nat_add(v___x_2102_, v___x_2103_);
lean_dec(v___x_2102_);
v___x_2105_ = lean_nat_shiftl(v___x_2101_, v___x_2104_);
lean_dec(v___x_2104_);
v___x_2106_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks___redArg(v_cands_2093_, v_covered_2094_, v___x_2105_);
lean_dec(v___x_2105_);
return v___x_2106_;
}
else
{
lean_object* v___x_2107_; 
v___x_2107_ = l_ByteArray_empty;
return v___x_2107_;
}
}
else
{
lean_object* v___x_2108_; 
v___x_2108_ = l_ByteArray_empty;
return v___x_2108_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_masksFor___redArg___boxed(lean_object* v_cands_2109_, lean_object* v_covered_2110_, lean_object* v_total_2111_){
_start:
{
lean_object* v_res_2112_; 
v_res_2112_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_masksFor___redArg(v_cands_2109_, v_covered_2110_, v_total_2111_);
lean_dec(v_total_2111_);
lean_dec_ref(v_covered_2110_);
lean_dec_ref(v_cands_2109_);
return v_res_2112_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_masksFor(lean_object* v_00_u03b1_2113_, lean_object* v_cands_2114_, lean_object* v_covered_2115_, lean_object* v_total_2116_){
_start:
{
lean_object* v___x_2117_; lean_object* v___x_2118_; uint8_t v___x_2119_; 
v___x_2117_ = lean_array_get_size(v_covered_2115_);
v___x_2118_ = lean_unsigned_to_nat(0u);
v___x_2119_ = lean_nat_dec_eq(v___x_2117_, v___x_2118_);
if (v___x_2119_ == 0)
{
lean_object* v___x_2120_; uint8_t v___x_2121_; 
v___x_2120_ = lean_unsigned_to_nat(64u);
v___x_2121_ = lean_nat_dec_lt(v_total_2116_, v___x_2120_);
if (v___x_2121_ == 0)
{
lean_object* v___x_2122_; lean_object* v___x_2123_; lean_object* v___x_2124_; lean_object* v___x_2125_; lean_object* v___x_2126_; lean_object* v___x_2127_; 
v___x_2122_ = lean_unsigned_to_nat(1u);
v___x_2123_ = lean_nat_log2(v_total_2116_);
v___x_2124_ = lean_unsigned_to_nat(3u);
v___x_2125_ = lean_nat_add(v___x_2123_, v___x_2124_);
lean_dec(v___x_2123_);
v___x_2126_ = lean_nat_shiftl(v___x_2122_, v___x_2125_);
lean_dec(v___x_2125_);
v___x_2127_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks___redArg(v_cands_2114_, v_covered_2115_, v___x_2126_);
lean_dec(v___x_2126_);
return v___x_2127_;
}
else
{
lean_object* v___x_2128_; 
v___x_2128_ = l_ByteArray_empty;
return v___x_2128_;
}
}
else
{
lean_object* v___x_2129_; 
v___x_2129_ = l_ByteArray_empty;
return v___x_2129_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_masksFor___boxed(lean_object* v_00_u03b1_2130_, lean_object* v_cands_2131_, lean_object* v_covered_2132_, lean_object* v_total_2133_){
_start:
{
lean_object* v_res_2134_; 
v_res_2134_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_masksFor(v_00_u03b1_2130_, v_cands_2131_, v_covered_2132_, v_total_2133_);
lean_dec(v_total_2133_);
lean_dec_ref(v_covered_2132_);
lean_dec_ref(v_cands_2131_);
return v_res_2134_;
}
}
static lean_object* _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0(void){
_start:
{
lean_object* v___x_2135_; lean_object* v___x_2136_; lean_object* v___x_2137_; 
v___x_2135_ = lean_obj_once(&l_Lean_instInhabitedConstTrie___closed__0, &l_Lean_instInhabitedConstTrie___closed__0_once, _init_l_Lean_instInhabitedConstTrie___closed__0);
v___x_2136_ = lean_unsigned_to_nat(0u);
v___x_2137_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2137_, 0, v___x_2136_);
lean_ctor_set(v___x_2137_, 1, v___x_2135_);
return v___x_2137_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg(lean_object* v_single_2138_, lean_object* v_multi_2139_, lean_object* v_groups_2140_, lean_object* v_k_2141_, lean_object* v_s_2142_){
_start:
{
lean_object* v___x_2143_; uint8_t v___x_2144_; 
v___x_2143_ = lean_array_get_size(v_groups_2140_);
v___x_2144_ = lean_nat_dec_lt(v_k_2141_, v___x_2143_);
if (v___x_2144_ == 0)
{
lean_dec(v_k_2141_);
lean_dec(v_multi_2139_);
lean_dec(v_single_2138_);
return v_s_2142_;
}
else
{
lean_object* v_g_2145_; lean_object* v___x_2146_; lean_object* v___x_2147_; lean_object* v___x_2148_; uint8_t v___x_2149_; 
v_g_2145_ = lean_array_fget_borrowed(v_groups_2140_, v_k_2141_);
v___x_2146_ = lean_unsigned_to_nat(1u);
v___x_2147_ = lean_nat_add(v_k_2141_, v___x_2146_);
lean_dec(v_k_2141_);
v___x_2148_ = lean_array_get_size(v_g_2145_);
v___x_2149_ = lean_nat_dec_eq(v___x_2148_, v___x_2146_);
if (v___x_2149_ == 0)
{
lean_object* v___x_2150_; 
lean_inc(v_multi_2139_);
lean_inc(v_g_2145_);
v___x_2150_ = lean_apply_4(v_multi_2139_, v_s_2142_, v_g_2145_, lean_box(0), lean_box(0));
v_k_2141_ = v___x_2147_;
v_s_2142_ = v___x_2150_;
goto _start;
}
else
{
lean_object* v___x_2152_; lean_object* v___x_2153_; lean_object* v___x_2154_; lean_object* v_fst_2155_; lean_object* v_snd_2156_; lean_object* v___x_2157_; 
v___x_2152_ = lean_unsigned_to_nat(0u);
v___x_2153_ = lean_obj_once(&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0, &l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0_once, _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0);
v___x_2154_ = lean_array_get_borrowed(v___x_2153_, v_g_2145_, v___x_2152_);
v_fst_2155_ = lean_ctor_get(v___x_2154_, 0);
v_snd_2156_ = lean_ctor_get(v___x_2154_, 1);
lean_inc(v_single_2138_);
lean_inc(v_snd_2156_);
lean_inc(v_fst_2155_);
v___x_2157_ = lean_apply_3(v_single_2138_, v_s_2142_, v_fst_2155_, v_snd_2156_);
v_k_2141_ = v___x_2147_;
v_s_2142_ = v___x_2157_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___boxed(lean_object* v_single_2159_, lean_object* v_multi_2160_, lean_object* v_groups_2161_, lean_object* v_k_2162_, lean_object* v_s_2163_){
_start:
{
lean_object* v_res_2164_; 
v_res_2164_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg(v_single_2159_, v_multi_2160_, v_groups_2161_, v_k_2162_, v_s_2163_);
lean_dec_ref(v_groups_2161_);
return v_res_2164_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush(lean_object* v_00_u03b1_2165_, lean_object* v_00_u03c3_2166_, lean_object* v_cands_2167_, lean_object* v_single_2168_, lean_object* v_multi_2169_, lean_object* v_groups_2170_, lean_object* v_hgroups_2171_, lean_object* v_k_2172_, lean_object* v_s_2173_){
_start:
{
lean_object* v___x_2174_; 
v___x_2174_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg(v_single_2168_, v_multi_2169_, v_groups_2170_, v_k_2172_, v_s_2173_);
return v___x_2174_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___boxed(lean_object* v_00_u03b1_2175_, lean_object* v_00_u03c3_2176_, lean_object* v_cands_2177_, lean_object* v_single_2178_, lean_object* v_multi_2179_, lean_object* v_groups_2180_, lean_object* v_hgroups_2181_, lean_object* v_k_2182_, lean_object* v_s_2183_){
_start:
{
lean_object* v_res_2184_; 
v_res_2184_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush(v_00_u03b1_2175_, v_00_u03c3_2176_, v_cands_2177_, v_single_2178_, v_multi_2179_, v_groups_2180_, v_hgroups_2181_, v_k_2182_, v_s_2183_);
lean_dec_ref(v_groups_2180_);
lean_dec_ref(v_cands_2177_);
return v_res_2184_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___redArg(uint64_t v___x_2185_, uint64_t v_hash_u2080_2186_, lean_object* v_c_2187_, lean_object* v_as_2188_, lean_object* v_j_2189_){
_start:
{
uint8_t v___y_2195_; lean_object* v___x_2197_; uint8_t v___x_2198_; 
v___x_2197_ = lean_array_get_size(v_as_2188_);
v___x_2198_ = lean_nat_dec_lt(v_j_2189_, v___x_2197_);
if (v___x_2198_ == 0)
{
lean_object* v___x_2199_; 
lean_dec(v_j_2189_);
v___x_2199_ = lean_box(0);
return v___x_2199_;
}
else
{
lean_object* v___x_2200_; lean_object* v___x_2201_; lean_object* v___x_2202_; lean_object* v___x_2203_; lean_object* v_snd_2204_; uint8_t v___x_2205_; lean_object* v___y_2207_; lean_object* v___y_2208_; lean_object* v___y_2216_; lean_object* v_key_2218_; 
v___x_2200_ = lean_unsigned_to_nat(0u);
v___x_2201_ = lean_obj_once(&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0, &l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0_once, _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0);
v___x_2202_ = lean_array_fget_borrowed(v_as_2188_, v_j_2189_);
v___x_2203_ = lean_array_get_borrowed(v___x_2201_, v___x_2202_, v___x_2200_);
v_snd_2204_ = lean_ctor_get(v___x_2203_, 1);
v___x_2205_ = lean_uint64_dec_eq(v___x_2185_, v_hash_u2080_2186_);
v_key_2218_ = lean_ctor_get(v_snd_2204_, 0);
v___y_2216_ = v_key_2218_;
goto v___jp_2215_;
v___jp_2206_:
{
switch(lean_obj_tag(v___y_2207_))
{
case 0:
{
if (lean_obj_tag(v___y_2208_) == 0)
{
v___y_2195_ = v___x_2205_;
goto v___jp_2194_;
}
else
{
goto v___jp_2190_;
}
}
case 1:
{
if (lean_obj_tag(v___y_2208_) == 1)
{
lean_object* v_str_2209_; lean_object* v_str_2210_; uint8_t v___x_2211_; 
v_str_2209_ = lean_ctor_get(v___y_2207_, 1);
v_str_2210_ = lean_ctor_get(v___y_2208_, 1);
v___x_2211_ = lean_string_dec_eq(v_str_2209_, v_str_2210_);
v___y_2195_ = v___x_2211_;
goto v___jp_2194_;
}
else
{
goto v___jp_2190_;
}
}
default: 
{
if (lean_obj_tag(v___y_2208_) == 2)
{
lean_object* v_i_2212_; lean_object* v_i_2213_; uint8_t v___x_2214_; 
v_i_2212_ = lean_ctor_get(v___y_2207_, 1);
v_i_2213_ = lean_ctor_get(v___y_2208_, 1);
v___x_2214_ = lean_nat_dec_eq(v_i_2212_, v_i_2213_);
v___y_2195_ = v___x_2214_;
goto v___jp_2194_;
}
else
{
goto v___jp_2190_;
}
}
}
}
v___jp_2215_:
{
lean_object* v_key_2217_; 
v_key_2217_ = lean_ctor_get(v_c_2187_, 0);
v___y_2207_ = v___y_2216_;
v___y_2208_ = v_key_2217_;
goto v___jp_2206_;
}
}
v___jp_2190_:
{
lean_object* v___x_2191_; lean_object* v___x_2192_; 
v___x_2191_ = lean_unsigned_to_nat(1u);
v___x_2192_ = lean_nat_add(v_j_2189_, v___x_2191_);
lean_dec(v_j_2189_);
v_j_2189_ = v___x_2192_;
goto _start;
}
v___jp_2194_:
{
if (v___y_2195_ == 0)
{
goto v___jp_2190_;
}
else
{
lean_object* v___x_2196_; 
v___x_2196_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2196_, 0, v_j_2189_);
return v___x_2196_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___redArg___boxed(lean_object* v___x_2219_, lean_object* v_hash_u2080_2220_, lean_object* v_c_2221_, lean_object* v_as_2222_, lean_object* v_j_2223_){
_start:
{
uint64_t v___x_478__boxed_2224_; uint64_t v_hash_u2080_boxed_2225_; lean_object* v_res_2226_; 
v___x_478__boxed_2224_ = lean_unbox_uint64(v___x_2219_);
lean_dec_ref(v___x_2219_);
v_hash_u2080_boxed_2225_ = lean_unbox_uint64(v_hash_u2080_2220_);
lean_dec_ref(v_hash_u2080_2220_);
v_res_2226_ = l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___redArg(v___x_478__boxed_2224_, v_hash_u2080_boxed_2225_, v_c_2221_, v_as_2222_, v_j_2223_);
lean_dec_ref(v_as_2222_);
lean_dec_ref(v_c_2221_);
return v_res_2226_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(lean_object* v_sorted_2227_, uint64_t v_hash_u2080_2228_, lean_object* v_idx_2229_, lean_object* v_groups_2230_){
_start:
{
lean_object* v_val_2232_; lean_object* v___x_2236_; uint8_t v___x_2237_; 
v___x_2236_ = lean_array_get_size(v_sorted_2227_);
v___x_2237_ = lean_nat_dec_lt(v_idx_2229_, v___x_2236_);
if (v___x_2237_ == 0)
{
lean_object* v___x_2238_; 
v___x_2238_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2238_, 0, v_groups_2230_);
lean_ctor_set(v___x_2238_, 1, v_idx_2229_);
return v___x_2238_;
}
else
{
lean_object* v___x_2239_; uint64_t v_hash_2240_; lean_object* v_idx_2241_; lean_object* v_c_2242_; uint8_t v___x_2243_; 
v___x_2239_ = lean_array_fget_borrowed(v_sorted_2227_, v_idx_2229_);
v_hash_2240_ = lean_ctor_get_uint64(v___x_2239_, sizeof(void*)*2);
v_idx_2241_ = lean_ctor_get(v___x_2239_, 0);
v_c_2242_ = lean_ctor_get(v___x_2239_, 1);
v___x_2243_ = lean_uint64_dec_eq(v_hash_2240_, v_hash_u2080_2228_);
if (v___x_2243_ == 0)
{
lean_object* v___x_2244_; 
v___x_2244_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2244_, 0, v_groups_2230_);
lean_ctor_set(v___x_2244_, 1, v_idx_2229_);
return v___x_2244_;
}
else
{
lean_object* v___x_2245_; lean_object* v___x_2246_; 
v___x_2245_ = lean_unsigned_to_nat(0u);
v___x_2246_ = l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___redArg(v_hash_2240_, v_hash_u2080_2228_, v_c_2242_, v_groups_2230_, v___x_2245_);
if (!lean_is_scalar(v___x_2246_))
{
lean_object* v_val_2252_; lean_object* v___x_2253_; uint8_t v___x_2254_; 
v_val_2252_ = lean_ctor_get(v___x_2246_, 0);
lean_inc(v_val_2252_);
lean_dec_ref_known(v___x_2246_, 1);
v___x_2253_ = lean_array_get_size(v_groups_2230_);
v___x_2254_ = lean_nat_dec_lt(v_val_2252_, v___x_2253_);
if (v___x_2254_ == 0)
{
lean_dec(v_val_2252_);
v_val_2232_ = v_groups_2230_;
goto v___jp_2231_;
}
else
{
lean_object* v_xs_2255_; lean_object* v_v_2256_; lean_object* v___x_2257_; lean_object* v_xs_x27_2258_; lean_object* v___x_2259_; lean_object* v___x_2260_; lean_object* v___x_2261_; 
v_xs_2255_ = lean_ensure_exclusive_array(v_groups_2230_);
v_v_2256_ = lean_array_fget_borrowed(v_xs_2255_, v_val_2252_);
v___x_2257_ = lean_box(0);
v_xs_x27_2258_ = lean_array_fset_exclusive_no_dec(v_xs_2255_, v_val_2252_, v___x_2257_);
lean_inc_ref(v_c_2242_);
lean_inc(v_idx_2241_);
v___x_2259_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2259_, 0, v_idx_2241_);
lean_ctor_set(v___x_2259_, 1, v_c_2242_);
v___x_2260_ = lean_array_push(v_v_2256_, v___x_2259_);
v___x_2261_ = lean_array_fset(v_xs_x27_2258_, v_val_2252_, v___x_2260_);
lean_dec(v_val_2252_);
v_val_2232_ = v___x_2261_;
goto v___jp_2231_;
}
}
else
{
lean_object* v___x_2247_; lean_object* v___x_2248_; lean_object* v___x_2249_; lean_object* v___x_2250_; lean_object* v___x_2251_; 
lean_inc_ref(v_c_2242_);
lean_inc(v_idx_2241_);
v___x_2247_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2247_, 0, v_idx_2241_);
lean_ctor_set(v___x_2247_, 1, v_c_2242_);
v___x_2248_ = lean_unsigned_to_nat(1u);
v___x_2249_ = lean_mk_empty_array_with_capacity(v___x_2248_);
v___x_2250_ = lean_array_push(v___x_2249_, v___x_2247_);
v___x_2251_ = lean_array_push(v_groups_2230_, v___x_2250_);
v_val_2232_ = v___x_2251_;
goto v___jp_2231_;
}
}
}
v___jp_2231_:
{
lean_object* v___x_2233_; lean_object* v___x_2234_; 
v___x_2233_ = lean_unsigned_to_nat(1u);
v___x_2234_ = lean_nat_add(v_idx_2229_, v___x_2233_);
lean_dec(v_idx_2229_);
v_idx_2229_ = v___x_2234_;
v_groups_2230_ = v_val_2232_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg___boxed(lean_object* v_sorted_2262_, lean_object* v_hash_u2080_2263_, lean_object* v_idx_2264_, lean_object* v_groups_2265_){
_start:
{
uint64_t v_hash_u2080_boxed_2266_; lean_object* v_res_2267_; 
v_hash_u2080_boxed_2266_ = lean_unbox_uint64(v_hash_u2080_2263_);
lean_dec_ref(v_hash_u2080_2263_);
v_res_2267_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(v_sorted_2262_, v_hash_u2080_boxed_2266_, v_idx_2264_, v_groups_2265_);
lean_dec_ref(v_sorted_2262_);
return v_res_2267_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather(lean_object* v_00_u03b1_2268_, lean_object* v_cands_2269_, lean_object* v_sorted_2270_, uint64_t v_hash_u2080_2271_, lean_object* v_idx_2272_, lean_object* v_groups_2273_, lean_object* v_hgroups_2274_){
_start:
{
lean_object* v___x_2275_; 
v___x_2275_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(v_sorted_2270_, v_hash_u2080_2271_, v_idx_2272_, v_groups_2273_);
return v___x_2275_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___boxed(lean_object* v_00_u03b1_2276_, lean_object* v_cands_2277_, lean_object* v_sorted_2278_, lean_object* v_hash_u2080_2279_, lean_object* v_idx_2280_, lean_object* v_groups_2281_, lean_object* v_hgroups_2282_){
_start:
{
uint64_t v_hash_u2080_boxed_2283_; lean_object* v_res_2284_; 
v_hash_u2080_boxed_2283_ = lean_unbox_uint64(v_hash_u2080_2279_);
lean_dec_ref(v_hash_u2080_2279_);
v_res_2284_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather(v_00_u03b1_2276_, v_cands_2277_, v_sorted_2278_, v_hash_u2080_boxed_2283_, v_idx_2280_, v_groups_2281_, v_hgroups_2282_);
lean_dec_ref(v_sorted_2278_);
lean_dec_ref(v_cands_2277_);
return v_res_2284_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0(lean_object* v_00_u03b1_2285_, uint64_t v___x_2286_, uint64_t v_hash_u2080_2287_, lean_object* v_c_2288_, lean_object* v_as_2289_, lean_object* v_j_2290_){
_start:
{
lean_object* v___x_2291_; 
v___x_2291_ = l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___redArg(v___x_2286_, v_hash_u2080_2287_, v_c_2288_, v_as_2289_, v_j_2290_);
return v___x_2291_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___boxed(lean_object* v_00_u03b1_2292_, lean_object* v___x_2293_, lean_object* v_hash_u2080_2294_, lean_object* v_c_2295_, lean_object* v_as_2296_, lean_object* v_j_2297_){
_start:
{
uint64_t v___x_609__boxed_2298_; uint64_t v_hash_u2080_boxed_2299_; lean_object* v_res_2300_; 
v___x_609__boxed_2298_ = lean_unbox_uint64(v___x_2293_);
lean_dec_ref(v___x_2293_);
v_hash_u2080_boxed_2299_ = lean_unbox_uint64(v_hash_u2080_2294_);
lean_dec_ref(v_hash_u2080_2294_);
v_res_2300_ = l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0(v_00_u03b1_2292_, v___x_609__boxed_2298_, v_hash_u2080_boxed_2299_, v_c_2295_, v_as_2296_, v_j_2297_);
lean_dec_ref(v_as_2296_);
lean_dec_ref(v_c_2295_);
return v_res_2300_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(lean_object* v_single_2301_, lean_object* v_multi_2302_, lean_object* v_sorted_2303_, lean_object* v_idx_2304_, lean_object* v_s_2305_){
_start:
{
lean_object* v___x_2306_; uint8_t v___x_2307_; 
v___x_2306_ = lean_array_get_size(v_sorted_2303_);
v___x_2307_ = lean_nat_dec_lt(v_idx_2304_, v___x_2306_);
if (v___x_2307_ == 0)
{
lean_dec(v_idx_2304_);
lean_dec(v_multi_2302_);
lean_dec(v_single_2301_);
return v_s_2305_;
}
else
{
lean_object* v___x_2308_; uint64_t v_hash_2309_; lean_object* v_idx_2310_; lean_object* v_c_2311_; lean_object* v___x_2312_; lean_object* v_idx_2313_; uint8_t v___x_2314_; 
v___x_2308_ = lean_array_fget_borrowed(v_sorted_2303_, v_idx_2304_);
v_hash_2309_ = lean_ctor_get_uint64(v___x_2308_, sizeof(void*)*2);
v_idx_2310_ = lean_ctor_get(v___x_2308_, 0);
v_c_2311_ = lean_ctor_get(v___x_2308_, 1);
v___x_2312_ = lean_unsigned_to_nat(1u);
v_idx_2313_ = lean_nat_add(v_idx_2304_, v___x_2312_);
lean_dec(v_idx_2304_);
v___x_2314_ = lean_nat_dec_lt(v_idx_2313_, v___x_2306_);
if (v___x_2314_ == 0)
{
lean_object* v___x_2315_; 
lean_inc(v_single_2301_);
lean_inc_ref(v_c_2311_);
lean_inc(v_idx_2310_);
v___x_2315_ = lean_apply_3(v_single_2301_, v_s_2305_, v_idx_2310_, v_c_2311_);
v_idx_2304_ = v_idx_2313_;
v_s_2305_ = v___x_2315_;
goto _start;
}
else
{
lean_object* v___x_2317_; uint64_t v_hash_2318_; uint8_t v___x_2319_; 
v___x_2317_ = lean_array_fget_borrowed(v_sorted_2303_, v_idx_2313_);
v_hash_2318_ = lean_ctor_get_uint64(v___x_2317_, sizeof(void*)*2);
v___x_2319_ = lean_uint64_dec_eq(v_hash_2318_, v_hash_2309_);
if (v___x_2319_ == 0)
{
lean_object* v___x_2320_; 
lean_inc(v_single_2301_);
lean_inc_ref(v_c_2311_);
lean_inc(v_idx_2310_);
v___x_2320_ = lean_apply_3(v_single_2301_, v_s_2305_, v_idx_2310_, v_c_2311_);
v_idx_2304_ = v_idx_2313_;
v_s_2305_ = v___x_2320_;
goto _start;
}
else
{
lean_object* v___x_2322_; lean_object* v___x_2323_; lean_object* v___x_2324_; lean_object* v___x_2325_; lean_object* v_val_2326_; lean_object* v_fst_2327_; lean_object* v_snd_2328_; lean_object* v___x_2329_; lean_object* v___x_2330_; 
lean_inc_ref(v_c_2311_);
lean_inc(v_idx_2310_);
v___x_2322_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2322_, 0, v_idx_2310_);
lean_ctor_set(v___x_2322_, 1, v_c_2311_);
v___x_2323_ = lean_mk_empty_array_with_capacity(v___x_2312_);
lean_inc_ref(v___x_2323_);
v___x_2324_ = lean_array_push(v___x_2323_, v___x_2322_);
v___x_2325_ = lean_array_push(v___x_2323_, v___x_2324_);
v_val_2326_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(v_sorted_2303_, v_hash_2309_, v_idx_2313_, v___x_2325_);
v_fst_2327_ = lean_ctor_get(v_val_2326_, 0);
lean_inc(v_fst_2327_);
v_snd_2328_ = lean_ctor_get(v_val_2326_, 1);
lean_inc(v_snd_2328_);
lean_dec_ref(v_val_2326_);
v___x_2329_ = lean_unsigned_to_nat(0u);
lean_inc(v_multi_2302_);
lean_inc(v_single_2301_);
v___x_2330_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg(v_single_2301_, v_multi_2302_, v_fst_2327_, v___x_2329_, v_s_2305_);
lean_dec(v_fst_2327_);
v_idx_2304_ = v_snd_2328_;
v_s_2305_ = v___x_2330_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg___boxed(lean_object* v_single_2332_, lean_object* v_multi_2333_, lean_object* v_sorted_2334_, lean_object* v_idx_2335_, lean_object* v_s_2336_){
_start:
{
lean_object* v_res_2337_; 
v_res_2337_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2332_, v_multi_2333_, v_sorted_2334_, v_idx_2335_, v_s_2336_);
lean_dec_ref(v_sorted_2334_);
return v_res_2337_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go(lean_object* v_00_u03b1_2338_, lean_object* v_00_u03c3_2339_, lean_object* v_cands_2340_, lean_object* v_single_2341_, lean_object* v_multi_2342_, lean_object* v_sorted_2343_, lean_object* v_idx_2344_, lean_object* v_s_2345_){
_start:
{
lean_object* v___x_2346_; 
v___x_2346_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2341_, v_multi_2342_, v_sorted_2343_, v_idx_2344_, v_s_2345_);
return v___x_2346_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___boxed(lean_object* v_00_u03b1_2347_, lean_object* v_00_u03c3_2348_, lean_object* v_cands_2349_, lean_object* v_single_2350_, lean_object* v_multi_2351_, lean_object* v_sorted_2352_, lean_object* v_idx_2353_, lean_object* v_s_2354_){
_start:
{
lean_object* v_res_2355_; 
v_res_2355_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go(v_00_u03b1_2347_, v_00_u03c3_2348_, v_cands_2349_, v_single_2350_, v_multi_2351_, v_sorted_2352_, v_idx_2353_, v_s_2354_);
lean_dec_ref(v_sorted_2352_);
lean_dec_ref(v_cands_2349_);
return v_res_2355_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__0(lean_object* v_a_2356_, lean_object* v_x_2357_, lean_object* v___y_2358_){
_start:
{
lean_object* v___y_2360_; lean_object* v_snd_2364_; 
v_snd_2364_ = lean_ctor_get(v_a_2356_, 1);
switch(lean_obj_tag(v_snd_2364_))
{
case 0:
{
lean_object* v___x_2365_; 
v___x_2365_ = ((lean_object*)(l_Lean_instInhabitedConstTrie___redArg___closed__0));
v___y_2360_ = v___x_2365_;
goto v___jp_2359_;
}
case 1:
{
lean_object* v_children_2366_; 
v_children_2366_ = lean_ctor_get(v_snd_2364_, 1);
v___y_2360_ = v_children_2366_;
goto v___jp_2359_;
}
default: 
{
lean_object* v_children_2367_; 
v_children_2367_ = lean_ctor_get(v_snd_2364_, 2);
v___y_2360_ = v_children_2367_;
goto v___jp_2359_;
}
}
v___jp_2359_:
{
lean_object* v___x_2361_; lean_object* v___x_2362_; lean_object* v___x_2363_; 
v___x_2361_ = lean_array_get_size(v___y_2360_);
v___x_2362_ = lean_nat_add(v___y_2358_, v___x_2361_);
v___x_2363_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2363_, 0, v___x_2362_);
return v___x_2363_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__0___boxed(lean_object* v_a_2368_, lean_object* v_x_2369_, lean_object* v___y_2370_){
_start:
{
lean_object* v_res_2371_; 
v_res_2371_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__0(v_a_2368_, v_x_2369_, v___y_2370_);
lean_dec(v___y_2370_);
lean_dec_ref(v_a_2368_);
return v_res_2371_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__1(lean_object* v_a_2372_, lean_object* v_b_2373_){
_start:
{
uint64_t v_hash_2374_; lean_object* v_idx_2375_; uint64_t v_hash_2376_; lean_object* v_idx_2377_; uint8_t v___x_2378_; 
v_hash_2374_ = lean_ctor_get_uint64(v_a_2372_, sizeof(void*)*2);
v_idx_2375_ = lean_ctor_get(v_a_2372_, 0);
v_hash_2376_ = lean_ctor_get_uint64(v_b_2373_, sizeof(void*)*2);
v_idx_2377_ = lean_ctor_get(v_b_2373_, 0);
v___x_2378_ = lean_uint64_dec_lt(v_hash_2374_, v_hash_2376_);
if (v___x_2378_ == 0)
{
uint8_t v___x_2379_; 
v___x_2379_ = lean_uint64_dec_eq(v_hash_2374_, v_hash_2376_);
if (v___x_2379_ == 0)
{
return v___x_2379_;
}
else
{
uint8_t v___x_2380_; 
v___x_2380_ = lean_nat_dec_lt(v_idx_2375_, v_idx_2377_);
return v___x_2380_;
}
}
else
{
return v___x_2378_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__1___boxed(lean_object* v_a_2381_, lean_object* v_b_2382_){
_start:
{
uint8_t v_res_2383_; lean_object* v_r_2384_; 
v_res_2383_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__1(v_a_2381_, v_b_2382_);
lean_dec_ref(v_b_2382_);
lean_dec_ref(v_a_2381_);
v_r_2384_ = lean_box(v_res_2383_);
return v_r_2384_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__2(lean_object* v_fst_2385_, lean_object* v___y_2386_, lean_object* v_c_2387_, lean_object* v_h_x27_2388_, lean_object* v_____s_2389_){
_start:
{
uint64_t v___y_2391_; uint64_t v___y_2396_; lean_object* v___y_2410_; lean_object* v_key_2413_; 
v_key_2413_ = lean_ctor_get(v_c_2387_, 0);
lean_inc(v_key_2413_);
v___y_2410_ = v_key_2413_;
goto v___jp_2409_;
v___jp_2390_:
{
lean_object* v___x_2392_; lean_object* v___x_2393_; lean_object* v___x_2394_; 
v___x_2392_ = lean_alloc_ctor(0, 2, 8);
lean_ctor_set(v___x_2392_, 0, v_fst_2385_);
lean_ctor_set(v___x_2392_, 1, v_c_2387_);
lean_ctor_set_uint64(v___x_2392_, sizeof(void*)*2, v___y_2391_);
v___x_2393_ = lean_array_push(v_____s_2389_, v___x_2392_);
v___x_2394_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2394_, 0, v___x_2393_);
return v___x_2394_;
}
v___jp_2395_:
{
uint8_t v___x_2397_; 
v___x_2397_ = l_ByteArray_isEmpty(v___y_2386_);
if (v___x_2397_ == 0)
{
lean_object* v___x_2398_; uint64_t v___x_2399_; uint64_t v___x_2400_; uint64_t v___x_2401_; uint64_t v___x_2402_; lean_object* v_i_2403_; uint8_t v___x_2404_; 
v___x_2398_ = lean_byte_array_size(v___y_2386_);
v___x_2399_ = lean_uint64_of_nat(v___x_2398_);
v___x_2400_ = 1ULL;
v___x_2401_ = lean_uint64_sub(v___x_2399_, v___x_2400_);
v___x_2402_ = lean_uint64_land(v___y_2396_, v___x_2401_);
v_i_2403_ = lean_uint64_to_nat(v___x_2402_);
v___x_2404_ = lean_nat_dec_lt(v_i_2403_, v___x_2398_);
if (v___x_2404_ == 0)
{
lean_dec(v_i_2403_);
v___y_2391_ = v___y_2396_;
goto v___jp_2390_;
}
else
{
uint8_t v___x_2405_; uint8_t v___x_2406_; uint8_t v___x_2407_; 
v___x_2405_ = lean_byte_array_fget(v___y_2386_, v_i_2403_);
lean_dec(v_i_2403_);
v___x_2406_ = 0;
v___x_2407_ = lean_uint8_dec_eq(v___x_2405_, v___x_2406_);
if (v___x_2407_ == 0)
{
lean_object* v___x_2408_; 
lean_dec_ref(v_c_2387_);
lean_dec(v_fst_2385_);
v___x_2408_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2408_, 0, v_____s_2389_);
return v___x_2408_;
}
else
{
v___y_2391_ = v___y_2396_;
goto v___jp_2390_;
}
}
}
else
{
v___y_2391_ = v___y_2396_;
goto v___jp_2390_;
}
}
v___jp_2409_:
{
if (lean_obj_tag(v___y_2410_) == 0)
{
uint64_t v___x_2411_; 
v___x_2411_ = 1723ULL;
v___y_2396_ = v___x_2411_;
goto v___jp_2395_;
}
else
{
uint64_t v_hash_2412_; 
v_hash_2412_ = lean_ctor_get_uint64(v___y_2410_, sizeof(void*)*2);
lean_dec(v___y_2410_);
v___y_2396_ = v_hash_2412_;
goto v___jp_2395_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__2___boxed(lean_object* v_fst_2414_, lean_object* v___y_2415_, lean_object* v_c_2416_, lean_object* v_h_x27_2417_, lean_object* v_____s_2418_){
_start:
{
lean_object* v_res_2419_; 
v_res_2419_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__2(v_fst_2414_, v___y_2415_, v_c_2416_, v_h_x27_2417_, v_____s_2418_);
lean_dec_ref(v___y_2415_);
return v_res_2419_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3(lean_object* v___y_2420_, lean_object* v___x_2421_, size_t v___x_2422_, lean_object* v_total_2423_, lean_object* v_p_2424_, lean_object* v_h_2425_, lean_object* v_____s_2426_){
_start:
{
lean_object* v_fst_2427_; lean_object* v_snd_2428_; lean_object* v___f_2429_; lean_object* v___y_2431_; 
v_fst_2427_ = lean_ctor_get(v_p_2424_, 0);
lean_inc(v_fst_2427_);
v_snd_2428_ = lean_ctor_get(v_p_2424_, 1);
lean_inc(v_snd_2428_);
lean_dec_ref(v_p_2424_);
v___f_2429_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__2___boxed), 5, 2);
lean_closure_set(v___f_2429_, 0, v_fst_2427_);
lean_closure_set(v___f_2429_, 1, v___y_2420_);
switch(lean_obj_tag(v_snd_2428_))
{
case 0:
{
lean_object* v___x_2435_; 
lean_dec_ref_known(v_snd_2428_, 2);
v___x_2435_ = lean_mk_empty_array_with_capacity(v_total_2423_);
v___y_2431_ = v___x_2435_;
goto v___jp_2430_;
}
case 1:
{
lean_object* v_children_2436_; 
v_children_2436_ = lean_ctor_get(v_snd_2428_, 1);
lean_inc_ref(v_children_2436_);
lean_dec_ref_known(v_snd_2428_, 2);
v___y_2431_ = v_children_2436_;
goto v___jp_2430_;
}
default: 
{
lean_object* v_children_2437_; 
v_children_2437_ = lean_ctor_get(v_snd_2428_, 2);
lean_inc_ref(v_children_2437_);
lean_dec_ref_known(v_snd_2428_, 3);
v___y_2431_ = v_children_2437_;
goto v___jp_2430_;
}
}
v___jp_2430_:
{
size_t v_sz_2432_; lean_object* v___x_2433_; lean_object* v___x_2434_; 
v_sz_2432_ = lean_array_size(v___y_2431_);
v___x_2433_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2421_, v___y_2431_, v___f_2429_, v_sz_2432_, v___x_2422_, v_____s_2426_);
v___x_2434_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2434_, 0, v___x_2433_);
return v___x_2434_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3___boxed(lean_object* v___y_2438_, lean_object* v___x_2439_, lean_object* v___x_2440_, lean_object* v_total_2441_, lean_object* v_p_2442_, lean_object* v_h_2443_, lean_object* v_____s_2444_){
_start:
{
size_t v___x_950__boxed_2445_; lean_object* v_res_2446_; 
v___x_950__boxed_2445_ = lean_unbox_usize(v___x_2440_);
lean_dec(v___x_2440_);
v_res_2446_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3(v___y_2438_, v___x_2439_, v___x_950__boxed_2445_, v_total_2441_, v_p_2442_, v_h_2443_, v_____s_2444_);
lean_dec(v_total_2441_);
return v_res_2446_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg(lean_object* v_cands_2470_, lean_object* v_init_2471_, lean_object* v_single_2472_, lean_object* v_multi_2473_, lean_object* v_covered_2474_){
_start:
{
lean_object* v___f_2475_; lean_object* v___f_2476_; lean_object* v___x_2477_; lean_object* v_total_2478_; lean_object* v___y_2480_; lean_object* v___y_2481_; lean_object* v___y_2482_; lean_object* v___y_2483_; lean_object* v___y_2487_; lean_object* v___y_2488_; lean_object* v___y_2489_; lean_object* v___y_2490_; size_t v_sz_2492_; size_t v___x_2493_; lean_object* v___x_2494_; lean_object* v___y_2496_; lean_object* v___x_2507_; uint8_t v___x_2508_; 
v___f_2475_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__0));
v___f_2476_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__1));
v___x_2477_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__11));
v_total_2478_ = lean_unsigned_to_nat(0u);
v_sz_2492_ = lean_array_size(v_cands_2470_);
v___x_2493_ = ((size_t)0ULL);
lean_inc_ref(v_cands_2470_);
v___x_2494_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2477_, v_cands_2470_, v___f_2475_, v_sz_2492_, v___x_2493_, v_total_2478_);
v___x_2507_ = lean_array_get_size(v_covered_2474_);
v___x_2508_ = lean_nat_dec_eq(v___x_2507_, v_total_2478_);
if (v___x_2508_ == 0)
{
lean_object* v___x_2509_; uint8_t v___x_2510_; 
v___x_2509_ = lean_unsigned_to_nat(64u);
v___x_2510_ = lean_nat_dec_lt(v___x_2494_, v___x_2509_);
if (v___x_2510_ == 0)
{
lean_object* v___x_2511_; lean_object* v___x_2512_; lean_object* v___x_2513_; lean_object* v___x_2514_; lean_object* v___x_2515_; lean_object* v___x_2516_; 
v___x_2511_ = lean_unsigned_to_nat(1u);
v___x_2512_ = lean_nat_log2(v___x_2494_);
v___x_2513_ = lean_unsigned_to_nat(3u);
v___x_2514_ = lean_nat_add(v___x_2512_, v___x_2513_);
lean_dec(v___x_2512_);
v___x_2515_ = lean_nat_shiftl(v___x_2511_, v___x_2514_);
lean_dec(v___x_2514_);
v___x_2516_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks___redArg(v_cands_2470_, v_covered_2474_, v___x_2515_);
lean_dec(v___x_2515_);
v___y_2496_ = v___x_2516_;
goto v___jp_2495_;
}
else
{
lean_object* v___x_2517_; 
v___x_2517_ = l_ByteArray_empty;
v___y_2496_ = v___x_2517_;
goto v___jp_2495_;
}
}
else
{
lean_object* v___x_2518_; 
v___x_2518_ = l_ByteArray_empty;
v___y_2496_ = v___x_2518_;
goto v___jp_2495_;
}
v___jp_2479_:
{
lean_object* v___x_2484_; lean_object* v___x_2485_; 
v___x_2484_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_2476_, v___y_2481_, v___y_2480_, v___y_2482_, v___y_2483_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_2483_);
lean_dec(v___y_2481_);
v___x_2485_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2472_, v_multi_2473_, v___x_2484_, v_total_2478_, v_init_2471_);
lean_dec_ref(v___x_2484_);
return v___x_2485_;
}
v___jp_2486_:
{
uint8_t v___x_2491_; 
v___x_2491_ = lean_nat_dec_le(v___y_2490_, v___y_2488_);
if (v___x_2491_ == 0)
{
lean_dec(v___y_2488_);
lean_inc(v___y_2490_);
v___y_2480_ = v___y_2487_;
v___y_2481_ = v___y_2489_;
v___y_2482_ = v___y_2490_;
v___y_2483_ = v___y_2490_;
goto v___jp_2479_;
}
else
{
v___y_2480_ = v___y_2487_;
v___y_2481_ = v___y_2489_;
v___y_2482_ = v___y_2490_;
v___y_2483_ = v___y_2488_;
goto v___jp_2479_;
}
}
v___jp_2495_:
{
lean_object* v___x_2497_; lean_object* v___f_2498_; lean_object* v___x_2499_; lean_object* v___x_2500_; lean_object* v___x_2501_; uint8_t v___x_2502_; 
v___x_2497_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___boxed__const__1));
v___f_2498_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3___boxed), 7, 4);
lean_closure_set(v___f_2498_, 0, v___y_2496_);
lean_closure_set(v___f_2498_, 1, v___x_2477_);
lean_closure_set(v___f_2498_, 2, v___x_2497_);
lean_closure_set(v___f_2498_, 3, v_total_2478_);
v___x_2499_ = lean_mk_empty_array_with_capacity(v___x_2494_);
lean_dec(v___x_2494_);
v___x_2500_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2477_, v_cands_2470_, v___f_2498_, v_sz_2492_, v___x_2493_, v___x_2499_);
v___x_2501_ = lean_array_get_size(v___x_2500_);
v___x_2502_ = lean_nat_dec_eq(v___x_2501_, v_total_2478_);
if (v___x_2502_ == 0)
{
lean_object* v___x_2503_; lean_object* v___x_2504_; uint8_t v___x_2505_; 
v___x_2503_ = lean_unsigned_to_nat(1u);
v___x_2504_ = lean_nat_sub(v___x_2501_, v___x_2503_);
v___x_2505_ = lean_nat_dec_le(v_total_2478_, v___x_2504_);
if (v___x_2505_ == 0)
{
lean_inc(v___x_2504_);
v___y_2487_ = v___x_2500_;
v___y_2488_ = v___x_2504_;
v___y_2489_ = v___x_2501_;
v___y_2490_ = v___x_2504_;
goto v___jp_2486_;
}
else
{
v___y_2487_ = v___x_2500_;
v___y_2488_ = v___x_2504_;
v___y_2489_ = v___x_2501_;
v___y_2490_ = v_total_2478_;
goto v___jp_2486_;
}
}
else
{
lean_object* v___x_2506_; 
v___x_2506_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2472_, v_multi_2473_, v___x_2500_, v_total_2478_, v_init_2471_);
lean_dec(v___x_2500_);
return v___x_2506_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___boxed(lean_object* v_cands_2519_, lean_object* v_init_2520_, lean_object* v_single_2521_, lean_object* v_multi_2522_, lean_object* v_covered_2523_){
_start:
{
lean_object* v_res_2524_; 
v_res_2524_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg(v_cands_2519_, v_init_2520_, v_single_2521_, v_multi_2522_, v_covered_2523_);
lean_dec_ref(v_covered_2523_);
return v_res_2524_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups(lean_object* v_00_u03b1_2525_, lean_object* v_00_u03c3_2526_, lean_object* v_cands_2527_, lean_object* v_init_2528_, lean_object* v_single_2529_, lean_object* v_multi_2530_, lean_object* v_covered_2531_){
_start:
{
lean_object* v___f_2532_; lean_object* v___f_2533_; lean_object* v___x_2534_; lean_object* v_total_2535_; lean_object* v___y_2537_; lean_object* v___y_2538_; lean_object* v___y_2539_; lean_object* v___y_2540_; lean_object* v___y_2544_; lean_object* v___y_2545_; lean_object* v___y_2546_; lean_object* v___y_2547_; size_t v_sz_2549_; size_t v___x_2550_; lean_object* v___x_2551_; lean_object* v___y_2553_; lean_object* v___x_2564_; uint8_t v___x_2565_; 
v___f_2532_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__0));
v___f_2533_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__1));
v___x_2534_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__11));
v_total_2535_ = lean_unsigned_to_nat(0u);
v_sz_2549_ = lean_array_size(v_cands_2527_);
v___x_2550_ = ((size_t)0ULL);
lean_inc_ref(v_cands_2527_);
v___x_2551_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2534_, v_cands_2527_, v___f_2532_, v_sz_2549_, v___x_2550_, v_total_2535_);
v___x_2564_ = lean_array_get_size(v_covered_2531_);
v___x_2565_ = lean_nat_dec_eq(v___x_2564_, v_total_2535_);
if (v___x_2565_ == 0)
{
lean_object* v___x_2566_; uint8_t v___x_2567_; 
v___x_2566_ = lean_unsigned_to_nat(64u);
v___x_2567_ = lean_nat_dec_lt(v___x_2551_, v___x_2566_);
if (v___x_2567_ == 0)
{
lean_object* v___x_2568_; lean_object* v___x_2569_; lean_object* v___x_2570_; lean_object* v___x_2571_; lean_object* v___x_2572_; lean_object* v___x_2573_; 
v___x_2568_ = lean_unsigned_to_nat(1u);
v___x_2569_ = lean_nat_log2(v___x_2551_);
v___x_2570_ = lean_unsigned_to_nat(3u);
v___x_2571_ = lean_nat_add(v___x_2569_, v___x_2570_);
lean_dec(v___x_2569_);
v___x_2572_ = lean_nat_shiftl(v___x_2568_, v___x_2571_);
lean_dec(v___x_2571_);
v___x_2573_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks___redArg(v_cands_2527_, v_covered_2531_, v___x_2572_);
lean_dec(v___x_2572_);
v___y_2553_ = v___x_2573_;
goto v___jp_2552_;
}
else
{
lean_object* v___x_2574_; 
v___x_2574_ = l_ByteArray_empty;
v___y_2553_ = v___x_2574_;
goto v___jp_2552_;
}
}
else
{
lean_object* v___x_2575_; 
v___x_2575_ = l_ByteArray_empty;
v___y_2553_ = v___x_2575_;
goto v___jp_2552_;
}
v___jp_2536_:
{
lean_object* v___x_2541_; lean_object* v___x_2542_; 
v___x_2541_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_2533_, v___y_2538_, v___y_2537_, v___y_2539_, v___y_2540_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_2540_);
lean_dec(v___y_2538_);
v___x_2542_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2529_, v_multi_2530_, v___x_2541_, v_total_2535_, v_init_2528_);
lean_dec_ref(v___x_2541_);
return v___x_2542_;
}
v___jp_2543_:
{
uint8_t v___x_2548_; 
v___x_2548_ = lean_nat_dec_le(v___y_2547_, v___y_2545_);
if (v___x_2548_ == 0)
{
lean_dec(v___y_2545_);
lean_inc(v___y_2547_);
v___y_2537_ = v___y_2544_;
v___y_2538_ = v___y_2546_;
v___y_2539_ = v___y_2547_;
v___y_2540_ = v___y_2547_;
goto v___jp_2536_;
}
else
{
v___y_2537_ = v___y_2544_;
v___y_2538_ = v___y_2546_;
v___y_2539_ = v___y_2547_;
v___y_2540_ = v___y_2545_;
goto v___jp_2536_;
}
}
v___jp_2552_:
{
lean_object* v___x_2554_; lean_object* v___f_2555_; lean_object* v___x_2556_; lean_object* v___x_2557_; lean_object* v___x_2558_; uint8_t v___x_2559_; 
v___x_2554_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___boxed__const__1));
v___f_2555_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3___boxed), 7, 4);
lean_closure_set(v___f_2555_, 0, v___y_2553_);
lean_closure_set(v___f_2555_, 1, v___x_2534_);
lean_closure_set(v___f_2555_, 2, v___x_2554_);
lean_closure_set(v___f_2555_, 3, v_total_2535_);
v___x_2556_ = lean_mk_empty_array_with_capacity(v___x_2551_);
lean_dec(v___x_2551_);
v___x_2557_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2534_, v_cands_2527_, v___f_2555_, v_sz_2549_, v___x_2550_, v___x_2556_);
v___x_2558_ = lean_array_get_size(v___x_2557_);
v___x_2559_ = lean_nat_dec_eq(v___x_2558_, v_total_2535_);
if (v___x_2559_ == 0)
{
lean_object* v___x_2560_; lean_object* v___x_2561_; uint8_t v___x_2562_; 
v___x_2560_ = lean_unsigned_to_nat(1u);
v___x_2561_ = lean_nat_sub(v___x_2558_, v___x_2560_);
v___x_2562_ = lean_nat_dec_le(v_total_2535_, v___x_2561_);
if (v___x_2562_ == 0)
{
lean_inc(v___x_2561_);
v___y_2544_ = v___x_2557_;
v___y_2545_ = v___x_2561_;
v___y_2546_ = v___x_2558_;
v___y_2547_ = v___x_2561_;
goto v___jp_2543_;
}
else
{
v___y_2544_ = v___x_2557_;
v___y_2545_ = v___x_2561_;
v___y_2546_ = v___x_2558_;
v___y_2547_ = v_total_2535_;
goto v___jp_2543_;
}
}
else
{
lean_object* v___x_2563_; 
v___x_2563_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2529_, v_multi_2530_, v___x_2557_, v_total_2535_, v_init_2528_);
lean_dec(v___x_2557_);
return v___x_2563_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___boxed(lean_object* v_00_u03b1_2576_, lean_object* v_00_u03c3_2577_, lean_object* v_cands_2578_, lean_object* v_init_2579_, lean_object* v_single_2580_, lean_object* v_multi_2581_, lean_object* v_covered_2582_){
_start:
{
lean_object* v_res_2583_; 
v_res_2583_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups(v_00_u03b1_2576_, v_00_u03c3_2577_, v_cands_2578_, v_init_2579_, v_single_2580_, v_multi_2581_, v_covered_2582_);
lean_dec_ref(v_covered_2582_);
return v_res_2583_;
}
}
LEAN_EXPORT uint64_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg(lean_object* v_covered_2584_, lean_object* v_as_2585_, size_t v_sz_2586_, size_t v_i_2587_, uint64_t v_b_2588_){
_start:
{
uint8_t v___x_2589_; 
v___x_2589_ = lean_usize_dec_lt(v_i_2587_, v_sz_2586_);
if (v___x_2589_ == 0)
{
return v_b_2588_;
}
else
{
lean_object* v_a_2590_; lean_object* v_fst_2591_; lean_object* v___x_2592_; lean_object* v___x_2593_; uint64_t v___x_2594_; uint64_t v___x_2595_; size_t v___x_2596_; size_t v___x_2597_; 
v_a_2590_ = lean_array_uget_borrowed(v_as_2585_, v_i_2587_);
v_fst_2591_ = lean_ctor_get(v_a_2590_, 0);
v___x_2592_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__1___redArg___boxed__const__1));
v___x_2593_ = lean_array_get_borrowed(v___x_2592_, v_covered_2584_, v_fst_2591_);
v___x_2594_ = lean_unbox_uint64(v___x_2593_);
v___x_2595_ = lean_uint64_land(v_b_2588_, v___x_2594_);
v___x_2596_ = ((size_t)1ULL);
v___x_2597_ = lean_usize_add(v_i_2587_, v___x_2596_);
v_i_2587_ = v___x_2597_;
v_b_2588_ = v___x_2595_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg___boxed(lean_object* v_covered_2599_, lean_object* v_as_2600_, lean_object* v_sz_2601_, lean_object* v_i_2602_, lean_object* v_b_2603_){
_start:
{
size_t v_sz_boxed_2604_; size_t v_i_boxed_2605_; uint64_t v_b_boxed_2606_; uint64_t v_res_2607_; lean_object* v_r_2608_; 
v_sz_boxed_2604_ = lean_unbox_usize(v_sz_2601_);
lean_dec(v_sz_2601_);
v_i_boxed_2605_ = lean_unbox_usize(v_i_2602_);
lean_dec(v_i_2602_);
v_b_boxed_2606_ = lean_unbox_uint64(v_b_2603_);
lean_dec_ref(v_b_2603_);
v_res_2607_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg(v_covered_2599_, v_as_2600_, v_sz_boxed_2604_, v_i_boxed_2605_, v_b_boxed_2606_);
lean_dec_ref(v_as_2600_);
lean_dec_ref(v_covered_2599_);
v_r_2608_ = lean_box_uint64(v_res_2607_);
return v_r_2608_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg(lean_object* v_p_2609_, lean_object* v___y_2610_, lean_object* v_as_2611_, size_t v_sz_2612_, size_t v_i_2613_, lean_object* v_b_2614_){
_start:
{
lean_object* v_a_2616_; uint8_t v___x_2620_; 
v___x_2620_ = lean_usize_dec_lt(v_i_2613_, v_sz_2612_);
if (v___x_2620_ == 0)
{
return v_b_2614_;
}
else
{
lean_object* v_a_2621_; uint64_t v___y_2623_; uint64_t v___y_2628_; lean_object* v___y_2641_; lean_object* v_key_2644_; 
v_a_2621_ = lean_array_uget_borrowed(v_as_2611_, v_i_2613_);
v_key_2644_ = lean_ctor_get(v_a_2621_, 0);
v___y_2641_ = v_key_2644_;
goto v___jp_2640_;
v___jp_2622_:
{
lean_object* v_fst_2624_; lean_object* v___x_2625_; lean_object* v___x_2626_; 
v_fst_2624_ = lean_ctor_get(v_p_2609_, 0);
lean_inc(v_a_2621_);
lean_inc(v_fst_2624_);
v___x_2625_ = lean_alloc_ctor(0, 2, 8);
lean_ctor_set(v___x_2625_, 0, v_fst_2624_);
lean_ctor_set(v___x_2625_, 1, v_a_2621_);
lean_ctor_set_uint64(v___x_2625_, sizeof(void*)*2, v___y_2623_);
v___x_2626_ = lean_array_push(v_b_2614_, v___x_2625_);
v_a_2616_ = v___x_2626_;
goto v___jp_2615_;
}
v___jp_2627_:
{
uint8_t v___x_2629_; 
v___x_2629_ = l_ByteArray_isEmpty(v___y_2610_);
if (v___x_2629_ == 0)
{
lean_object* v___x_2630_; uint64_t v___x_2631_; uint64_t v___x_2632_; uint64_t v___x_2633_; uint64_t v___x_2634_; lean_object* v_i_2635_; uint8_t v___x_2636_; 
v___x_2630_ = lean_byte_array_size(v___y_2610_);
v___x_2631_ = lean_uint64_of_nat(v___x_2630_);
v___x_2632_ = 1ULL;
v___x_2633_ = lean_uint64_sub(v___x_2631_, v___x_2632_);
v___x_2634_ = lean_uint64_land(v___y_2628_, v___x_2633_);
v_i_2635_ = lean_uint64_to_nat(v___x_2634_);
v___x_2636_ = lean_nat_dec_lt(v_i_2635_, v___x_2630_);
if (v___x_2636_ == 0)
{
lean_dec(v_i_2635_);
v___y_2623_ = v___y_2628_;
goto v___jp_2622_;
}
else
{
uint8_t v___x_2637_; uint8_t v___x_2638_; uint8_t v___x_2639_; 
v___x_2637_ = lean_byte_array_fget(v___y_2610_, v_i_2635_);
lean_dec(v_i_2635_);
v___x_2638_ = 0;
v___x_2639_ = lean_uint8_dec_eq(v___x_2637_, v___x_2638_);
if (v___x_2639_ == 0)
{
v_a_2616_ = v_b_2614_;
goto v___jp_2615_;
}
else
{
v___y_2623_ = v___y_2628_;
goto v___jp_2622_;
}
}
}
else
{
v___y_2623_ = v___y_2628_;
goto v___jp_2622_;
}
}
v___jp_2640_:
{
if (lean_obj_tag(v___y_2641_) == 0)
{
uint64_t v___x_2642_; 
v___x_2642_ = 1723ULL;
v___y_2628_ = v___x_2642_;
goto v___jp_2627_;
}
else
{
uint64_t v_hash_2643_; 
v_hash_2643_ = lean_ctor_get_uint64(v___y_2641_, sizeof(void*)*2);
v___y_2628_ = v_hash_2643_;
goto v___jp_2627_;
}
}
}
v___jp_2615_:
{
size_t v___x_2617_; size_t v___x_2618_; 
v___x_2617_ = ((size_t)1ULL);
v___x_2618_ = lean_usize_add(v_i_2613_, v___x_2617_);
v_i_2613_ = v___x_2618_;
v_b_2614_ = v_a_2616_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg___boxed(lean_object* v_p_2645_, lean_object* v___y_2646_, lean_object* v_as_2647_, lean_object* v_sz_2648_, lean_object* v_i_2649_, lean_object* v_b_2650_){
_start:
{
size_t v_sz_boxed_2651_; size_t v_i_boxed_2652_; lean_object* v_res_2653_; 
v_sz_boxed_2651_ = lean_unbox_usize(v_sz_2648_);
lean_dec(v_sz_2648_);
v_i_boxed_2652_ = lean_unbox_usize(v_i_2649_);
lean_dec(v_i_2649_);
v_res_2653_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg(v_p_2645_, v___y_2646_, v_as_2647_, v_sz_boxed_2651_, v_i_boxed_2652_, v_b_2650_);
lean_dec_ref(v_as_2647_);
lean_dec_ref(v___y_2646_);
lean_dec_ref(v_p_2645_);
return v_res_2653_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg(lean_object* v_cands_2654_, lean_object* v___y_2655_, lean_object* v_as_2656_, size_t v_sz_2657_, size_t v_i_2658_, lean_object* v_b_2659_){
_start:
{
uint8_t v___x_2660_; 
v___x_2660_ = lean_usize_dec_lt(v_i_2658_, v_sz_2657_);
if (v___x_2660_ == 0)
{
return v_b_2659_;
}
else
{
lean_object* v_a_2661_; lean_object* v_snd_2662_; size_t v___x_2663_; lean_object* v___y_2665_; 
v_a_2661_ = lean_array_uget_borrowed(v_as_2656_, v_i_2658_);
v_snd_2662_ = lean_ctor_get(v_a_2661_, 1);
v___x_2663_ = ((size_t)0ULL);
switch(lean_obj_tag(v_snd_2662_))
{
case 0:
{
lean_object* v___x_2671_; 
v___x_2671_ = ((lean_object*)(l_Lean_instInhabitedConstTrie___redArg___closed__0));
v___y_2665_ = v___x_2671_;
goto v___jp_2664_;
}
case 1:
{
lean_object* v_children_2672_; 
v_children_2672_ = lean_ctor_get(v_snd_2662_, 1);
v___y_2665_ = v_children_2672_;
goto v___jp_2664_;
}
default: 
{
lean_object* v_children_2673_; 
v_children_2673_ = lean_ctor_get(v_snd_2662_, 2);
v___y_2665_ = v_children_2673_;
goto v___jp_2664_;
}
}
v___jp_2664_:
{
size_t v_sz_2666_; lean_object* v___x_2667_; size_t v___x_2668_; size_t v___x_2669_; 
v_sz_2666_ = lean_array_size(v___y_2665_);
v___x_2667_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg(v_a_2661_, v___y_2655_, v___y_2665_, v_sz_2666_, v___x_2663_, v_b_2659_);
v___x_2668_ = ((size_t)1ULL);
v___x_2669_ = lean_usize_add(v_i_2658_, v___x_2668_);
v_i_2658_ = v___x_2669_;
v_b_2659_ = v___x_2667_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg___boxed(lean_object* v_cands_2674_, lean_object* v___y_2675_, lean_object* v_as_2676_, lean_object* v_sz_2677_, lean_object* v_i_2678_, lean_object* v_b_2679_){
_start:
{
size_t v_sz_boxed_2680_; size_t v_i_boxed_2681_; lean_object* v_res_2682_; 
v_sz_boxed_2680_ = lean_unbox_usize(v_sz_2677_);
lean_dec(v_sz_2677_);
v_i_boxed_2681_ = lean_unbox_usize(v_i_2678_);
lean_dec(v_i_2678_);
v_res_2682_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg(v_cands_2674_, v___y_2675_, v_as_2676_, v_sz_boxed_2680_, v_i_boxed_2681_, v_b_2679_);
lean_dec_ref(v_as_2676_);
lean_dec_ref(v___y_2675_);
lean_dec_ref(v_cands_2674_);
return v_res_2682_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___redArg(lean_object* v_as_2683_, size_t v_i_2684_, size_t v_stop_2685_, lean_object* v_b_2686_){
_start:
{
lean_object* v___y_2688_; uint8_t v___x_2692_; 
v___x_2692_ = lean_usize_dec_eq(v_i_2684_, v_stop_2685_);
if (v___x_2692_ == 0)
{
lean_object* v___x_2693_; lean_object* v_fst_2694_; lean_object* v_snd_2695_; lean_object* v___x_2697_; uint8_t v_isShared_2698_; uint8_t v_isSharedCheck_2706_; 
v___x_2693_ = lean_array_uget(v_as_2683_, v_i_2684_);
v_fst_2694_ = lean_ctor_get(v___x_2693_, 0);
v_snd_2695_ = lean_ctor_get(v___x_2693_, 1);
v_isSharedCheck_2706_ = !lean_is_exclusive(v___x_2693_);
if (v_isSharedCheck_2706_ == 0)
{
v___x_2697_ = v___x_2693_;
v_isShared_2698_ = v_isSharedCheck_2706_;
goto v_resetjp_2696_;
}
else
{
lean_inc(v_snd_2695_);
lean_inc(v_fst_2694_);
lean_dec(v___x_2693_);
v___x_2697_ = lean_box(0);
v_isShared_2698_ = v_isSharedCheck_2706_;
goto v_resetjp_2696_;
}
v_resetjp_2696_:
{
lean_object* v_val_2700_; 
if (lean_obj_tag(v_snd_2695_) == 1)
{
lean_dec_ref_known(v_snd_2695_, 2);
lean_del_object(v___x_2697_);
lean_dec(v_fst_2694_);
v___y_2688_ = v_b_2686_;
goto v___jp_2687_;
}
else
{
lean_object* v_val_2705_; 
v_val_2705_ = lean_ctor_get(v_snd_2695_, 1);
lean_inc(v_val_2705_);
lean_dec(v_snd_2695_);
v_val_2700_ = v_val_2705_;
goto v___jp_2699_;
}
v___jp_2699_:
{
lean_object* v___x_2702_; 
if (v_isShared_2698_ == 0)
{
lean_ctor_set(v___x_2697_, 1, v_fst_2694_);
lean_ctor_set(v___x_2697_, 0, v_val_2700_);
v___x_2702_ = v___x_2697_;
goto v_reusejp_2701_;
}
else
{
lean_object* v_reuseFailAlloc_2704_; 
v_reuseFailAlloc_2704_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2704_, 0, v_val_2700_);
lean_ctor_set(v_reuseFailAlloc_2704_, 1, v_fst_2694_);
v___x_2702_ = v_reuseFailAlloc_2704_;
goto v_reusejp_2701_;
}
v_reusejp_2701_:
{
lean_object* v___x_2703_; 
v___x_2703_ = lean_array_push(v_b_2686_, v___x_2702_);
v___y_2688_ = v___x_2703_;
goto v___jp_2687_;
}
}
}
}
else
{
return v_b_2686_;
}
v___jp_2687_:
{
size_t v___x_2689_; size_t v___x_2690_; 
v___x_2689_ = ((size_t)1ULL);
v___x_2690_ = lean_usize_add(v_i_2684_, v___x_2689_);
v_i_2684_ = v___x_2690_;
v_b_2686_ = v___y_2688_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___redArg___boxed(lean_object* v_as_2707_, lean_object* v_i_2708_, lean_object* v_stop_2709_, lean_object* v_b_2710_){
_start:
{
size_t v_i_boxed_2711_; size_t v_stop_boxed_2712_; lean_object* v_res_2713_; 
v_i_boxed_2711_ = lean_unbox_usize(v_i_2708_);
lean_dec(v_i_2708_);
v_stop_boxed_2712_ = lean_unbox_usize(v_stop_2709_);
lean_dec(v_stop_2709_);
v_res_2713_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___redArg(v_as_2707_, v_i_boxed_2711_, v_stop_boxed_2712_, v_b_2710_);
lean_dec_ref(v_as_2707_);
return v_res_2713_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg(lean_object* v_as_2716_, lean_object* v_start_2717_, lean_object* v_stop_2718_){
_start:
{
lean_object* v___x_2719_; uint8_t v___x_2720_; 
v___x_2719_ = ((lean_object*)(l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg___closed__0));
v___x_2720_ = lean_nat_dec_lt(v_start_2717_, v_stop_2718_);
if (v___x_2720_ == 0)
{
return v___x_2719_;
}
else
{
lean_object* v___x_2721_; uint8_t v___x_2722_; 
v___x_2721_ = lean_array_get_size(v_as_2716_);
v___x_2722_ = lean_nat_dec_le(v_stop_2718_, v___x_2721_);
if (v___x_2722_ == 0)
{
uint8_t v___x_2723_; 
v___x_2723_ = lean_nat_dec_lt(v_start_2717_, v___x_2721_);
if (v___x_2723_ == 0)
{
return v___x_2719_;
}
else
{
size_t v___x_2724_; size_t v___x_2725_; lean_object* v___x_2726_; 
v___x_2724_ = lean_usize_of_nat(v_start_2717_);
v___x_2725_ = lean_usize_of_nat(v___x_2721_);
v___x_2726_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___redArg(v_as_2716_, v___x_2724_, v___x_2725_, v___x_2719_);
return v___x_2726_;
}
}
else
{
size_t v___x_2727_; size_t v___x_2728_; lean_object* v___x_2729_; 
v___x_2727_ = lean_usize_of_nat(v_start_2717_);
v___x_2728_ = lean_usize_of_nat(v_stop_2718_);
v___x_2729_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___redArg(v_as_2716_, v___x_2727_, v___x_2728_, v___x_2719_);
return v___x_2729_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg___boxed(lean_object* v_as_2730_, lean_object* v_start_2731_, lean_object* v_stop_2732_){
_start:
{
lean_object* v_res_2733_; 
v_res_2733_ = l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg(v_as_2730_, v_start_2731_, v_stop_2732_);
lean_dec(v_stop_2732_);
lean_dec(v_start_2731_);
lean_dec_ref(v_as_2730_);
return v_res_2733_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg(lean_object* v_as_2734_, size_t v_sz_2735_, size_t v_i_2736_, lean_object* v_b_2737_){
_start:
{
lean_object* v___y_2739_; uint8_t v___x_2745_; 
v___x_2745_ = lean_usize_dec_lt(v_i_2736_, v_sz_2735_);
if (v___x_2745_ == 0)
{
return v_b_2737_;
}
else
{
lean_object* v_a_2746_; lean_object* v_snd_2747_; 
v_a_2746_ = lean_array_uget_borrowed(v_as_2734_, v_i_2736_);
v_snd_2747_ = lean_ctor_get(v_a_2746_, 1);
switch(lean_obj_tag(v_snd_2747_))
{
case 0:
{
lean_object* v___x_2748_; 
v___x_2748_ = ((lean_object*)(l_Lean_instInhabitedConstTrie___redArg___closed__0));
v___y_2739_ = v___x_2748_;
goto v___jp_2738_;
}
case 1:
{
lean_object* v_children_2749_; 
v_children_2749_ = lean_ctor_get(v_snd_2747_, 1);
v___y_2739_ = v_children_2749_;
goto v___jp_2738_;
}
default: 
{
lean_object* v_children_2750_; 
v_children_2750_ = lean_ctor_get(v_snd_2747_, 2);
v___y_2739_ = v_children_2750_;
goto v___jp_2738_;
}
}
}
v___jp_2738_:
{
lean_object* v___x_2740_; lean_object* v___x_2741_; size_t v___x_2742_; size_t v___x_2743_; 
v___x_2740_ = lean_array_get_size(v___y_2739_);
v___x_2741_ = lean_nat_add(v_b_2737_, v___x_2740_);
lean_dec(v_b_2737_);
v___x_2742_ = ((size_t)1ULL);
v___x_2743_ = lean_usize_add(v_i_2736_, v___x_2742_);
v_i_2736_ = v___x_2743_;
v_b_2737_ = v___x_2741_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg___boxed(lean_object* v_as_2751_, lean_object* v_sz_2752_, lean_object* v_i_2753_, lean_object* v_b_2754_){
_start:
{
size_t v_sz_boxed_2755_; size_t v_i_boxed_2756_; lean_object* v_res_2757_; 
v_sz_boxed_2755_ = lean_unbox_usize(v_sz_2752_);
lean_dec(v_sz_2752_);
v_i_boxed_2756_ = lean_unbox_usize(v_i_2753_);
lean_dec(v_i_2753_);
v_res_2757_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg(v_as_2751_, v_sz_boxed_2755_, v_i_boxed_2756_, v_b_2754_);
lean_dec_ref(v_as_2751_);
return v_res_2757_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___redArg(lean_object* v_hi_2758_, lean_object* v_pivot_2759_, lean_object* v_as_2760_, lean_object* v_i_2761_, lean_object* v_k_2762_){
_start:
{
uint8_t v___x_2773_; 
v___x_2773_ = lean_nat_dec_lt(v_k_2762_, v_hi_2758_);
if (v___x_2773_ == 0)
{
lean_object* v___x_2774_; lean_object* v___x_2775_; 
lean_dec(v_k_2762_);
v___x_2774_ = lean_array_fswap(v_as_2760_, v_i_2761_, v_hi_2758_);
v___x_2775_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2775_, 0, v_i_2761_);
lean_ctor_set(v___x_2775_, 1, v___x_2774_);
return v___x_2775_;
}
else
{
lean_object* v___x_2776_; uint64_t v_hash_2777_; lean_object* v_idx_2778_; uint64_t v_hash_2779_; lean_object* v_idx_2780_; uint8_t v___x_2781_; 
v___x_2776_ = lean_array_fget_borrowed(v_as_2760_, v_k_2762_);
v_hash_2777_ = lean_ctor_get_uint64(v___x_2776_, sizeof(void*)*2);
v_idx_2778_ = lean_ctor_get(v___x_2776_, 0);
v_hash_2779_ = lean_ctor_get_uint64(v_pivot_2759_, sizeof(void*)*2);
v_idx_2780_ = lean_ctor_get(v_pivot_2759_, 0);
v___x_2781_ = lean_uint64_dec_lt(v_hash_2777_, v_hash_2779_);
if (v___x_2781_ == 0)
{
uint8_t v___x_2782_; 
v___x_2782_ = lean_uint64_dec_eq(v_hash_2777_, v_hash_2779_);
if (v___x_2782_ == 0)
{
goto v___jp_2769_;
}
else
{
uint8_t v___x_2783_; 
v___x_2783_ = lean_nat_dec_lt(v_idx_2778_, v_idx_2780_);
if (v___x_2783_ == 0)
{
goto v___jp_2769_;
}
else
{
goto v___jp_2763_;
}
}
}
else
{
goto v___jp_2763_;
}
}
v___jp_2763_:
{
lean_object* v___x_2764_; lean_object* v___x_2765_; lean_object* v___x_2766_; lean_object* v___x_2767_; 
v___x_2764_ = lean_array_fswap(v_as_2760_, v_i_2761_, v_k_2762_);
v___x_2765_ = lean_unsigned_to_nat(1u);
v___x_2766_ = lean_nat_add(v_i_2761_, v___x_2765_);
lean_dec(v_i_2761_);
v___x_2767_ = lean_nat_add(v_k_2762_, v___x_2765_);
lean_dec(v_k_2762_);
v_as_2760_ = v___x_2764_;
v_i_2761_ = v___x_2766_;
v_k_2762_ = v___x_2767_;
goto _start;
}
v___jp_2769_:
{
lean_object* v___x_2770_; lean_object* v___x_2771_; 
v___x_2770_ = lean_unsigned_to_nat(1u);
v___x_2771_ = lean_nat_add(v_k_2762_, v___x_2770_);
lean_dec(v_k_2762_);
v_k_2762_ = v___x_2771_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___redArg___boxed(lean_object* v_hi_2784_, lean_object* v_pivot_2785_, lean_object* v_as_2786_, lean_object* v_i_2787_, lean_object* v_k_2788_){
_start:
{
lean_object* v_res_2789_; 
v_res_2789_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___redArg(v_hi_2784_, v_pivot_2785_, v_as_2786_, v_i_2787_, v_k_2788_);
lean_dec_ref(v_pivot_2785_);
lean_dec(v_hi_2784_);
return v_res_2789_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(lean_object* v_n_2790_, lean_object* v_as_2791_, lean_object* v_lo_2792_, lean_object* v_hi_2793_){
_start:
{
lean_object* v___y_2795_; uint8_t v___x_2805_; 
v___x_2805_ = lean_nat_dec_lt(v_lo_2792_, v_hi_2793_);
if (v___x_2805_ == 0)
{
lean_dec(v_lo_2792_);
return v_as_2791_;
}
else
{
lean_object* v___x_2806_; lean_object* v___x_2807_; lean_object* v_mid_2808_; lean_object* v___y_2810_; lean_object* v___y_2816_; lean_object* v___x_2821_; lean_object* v___x_2822_; uint8_t v___x_2823_; 
v___x_2806_ = lean_nat_add(v_lo_2792_, v_hi_2793_);
v___x_2807_ = lean_unsigned_to_nat(1u);
v_mid_2808_ = lean_nat_shiftr(v___x_2806_, v___x_2807_);
lean_dec(v___x_2806_);
v___x_2821_ = lean_array_fget_borrowed(v_as_2791_, v_mid_2808_);
v___x_2822_ = lean_array_fget_borrowed(v_as_2791_, v_lo_2792_);
v___x_2823_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__1(v___x_2821_, v___x_2822_);
if (v___x_2823_ == 0)
{
v___y_2816_ = v_as_2791_;
goto v___jp_2815_;
}
else
{
lean_object* v___x_2824_; 
v___x_2824_ = lean_array_fswap(v_as_2791_, v_lo_2792_, v_mid_2808_);
v___y_2816_ = v___x_2824_;
goto v___jp_2815_;
}
v___jp_2809_:
{
lean_object* v___x_2811_; lean_object* v___x_2812_; uint8_t v___x_2813_; 
v___x_2811_ = lean_array_fget_borrowed(v___y_2810_, v_mid_2808_);
v___x_2812_ = lean_array_fget_borrowed(v___y_2810_, v_hi_2793_);
v___x_2813_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__1(v___x_2811_, v___x_2812_);
if (v___x_2813_ == 0)
{
lean_dec(v_mid_2808_);
v___y_2795_ = v___y_2810_;
goto v___jp_2794_;
}
else
{
lean_object* v___x_2814_; 
v___x_2814_ = lean_array_fswap(v___y_2810_, v_mid_2808_, v_hi_2793_);
lean_dec(v_mid_2808_);
v___y_2795_ = v___x_2814_;
goto v___jp_2794_;
}
}
v___jp_2815_:
{
lean_object* v___x_2817_; lean_object* v___x_2818_; uint8_t v___x_2819_; 
v___x_2817_ = lean_array_fget_borrowed(v___y_2816_, v_hi_2793_);
v___x_2818_ = lean_array_fget_borrowed(v___y_2816_, v_lo_2792_);
v___x_2819_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__1(v___x_2817_, v___x_2818_);
if (v___x_2819_ == 0)
{
v___y_2810_ = v___y_2816_;
goto v___jp_2809_;
}
else
{
lean_object* v___x_2820_; 
v___x_2820_ = lean_array_fswap(v___y_2816_, v_lo_2792_, v_hi_2793_);
v___y_2810_ = v___x_2820_;
goto v___jp_2809_;
}
}
}
v___jp_2794_:
{
lean_object* v_pivot_2796_; lean_object* v___x_2797_; lean_object* v_fst_2798_; lean_object* v_snd_2799_; uint8_t v___x_2800_; 
v_pivot_2796_ = lean_array_fget(v___y_2795_, v_hi_2793_);
lean_inc_n(v_lo_2792_, 2);
v___x_2797_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___redArg(v_hi_2793_, v_pivot_2796_, v___y_2795_, v_lo_2792_, v_lo_2792_);
lean_dec(v_pivot_2796_);
v_fst_2798_ = lean_ctor_get(v___x_2797_, 0);
lean_inc(v_fst_2798_);
v_snd_2799_ = lean_ctor_get(v___x_2797_, 1);
lean_inc(v_snd_2799_);
lean_dec_ref(v___x_2797_);
v___x_2800_ = lean_nat_dec_le(v_hi_2793_, v_fst_2798_);
if (v___x_2800_ == 0)
{
lean_object* v___x_2801_; lean_object* v___x_2802_; lean_object* v___x_2803_; 
v___x_2801_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(v_n_2790_, v_snd_2799_, v_lo_2792_, v_fst_2798_);
v___x_2802_ = lean_unsigned_to_nat(1u);
v___x_2803_ = lean_nat_add(v_fst_2798_, v___x_2802_);
lean_dec(v_fst_2798_);
v_as_2791_ = v___x_2801_;
v_lo_2792_ = v___x_2803_;
goto _start;
}
else
{
lean_dec(v_fst_2798_);
lean_dec(v_lo_2792_);
return v_snd_2799_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg___boxed(lean_object* v_n_2825_, lean_object* v_as_2826_, lean_object* v_lo_2827_, lean_object* v_hi_2828_){
_start:
{
lean_object* v_res_2829_; 
v_res_2829_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(v_n_2825_, v_as_2826_, v_lo_2827_, v_hi_2828_);
lean_dec(v_hi_2828_);
lean_dec(v_n_2825_);
return v_res_2829_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg(lean_object* v_covered_2830_, lean_object* v_cands_2831_, lean_object* v_sorted_2832_, lean_object* v_idx_2833_, lean_object* v_s_2834_){
_start:
{
lean_object* v___x_2835_; uint8_t v___x_2836_; 
v___x_2835_ = lean_array_get_size(v_sorted_2832_);
v___x_2836_ = lean_nat_dec_lt(v_idx_2833_, v___x_2835_);
if (v___x_2836_ == 0)
{
lean_dec(v_idx_2833_);
return v_s_2834_;
}
else
{
lean_object* v___x_2837_; uint64_t v_hash_2838_; lean_object* v_idx_2839_; lean_object* v_c_2840_; lean_object* v___x_2841_; lean_object* v_idx_2842_; uint8_t v___x_2843_; 
v___x_2837_ = lean_array_fget_borrowed(v_sorted_2832_, v_idx_2833_);
v_hash_2838_ = lean_ctor_get_uint64(v___x_2837_, sizeof(void*)*2);
v_idx_2839_ = lean_ctor_get(v___x_2837_, 0);
v_c_2840_ = lean_ctor_get(v___x_2837_, 1);
v___x_2841_ = lean_unsigned_to_nat(1u);
v_idx_2842_ = lean_nat_add(v_idx_2833_, v___x_2841_);
lean_dec(v_idx_2833_);
v___x_2843_ = lean_nat_dec_lt(v_idx_2842_, v___x_2835_);
if (v___x_2843_ == 0)
{
v_idx_2833_ = v_idx_2842_;
goto _start;
}
else
{
lean_object* v___x_2845_; uint64_t v_hash_2846_; uint8_t v___x_2847_; 
v___x_2845_ = lean_array_fget_borrowed(v_sorted_2832_, v_idx_2842_);
v_hash_2846_ = lean_ctor_get_uint64(v___x_2845_, sizeof(void*)*2);
v___x_2847_ = lean_uint64_dec_eq(v_hash_2846_, v_hash_2838_);
if (v___x_2847_ == 0)
{
v_idx_2833_ = v_idx_2842_;
goto _start;
}
else
{
lean_object* v___x_2849_; lean_object* v___x_2850_; lean_object* v___x_2851_; lean_object* v___x_2852_; lean_object* v_val_2853_; lean_object* v_fst_2854_; lean_object* v_snd_2855_; lean_object* v___x_2856_; lean_object* v___x_2857_; 
lean_inc_ref(v_c_2840_);
lean_inc(v_idx_2839_);
v___x_2849_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2849_, 0, v_idx_2839_);
lean_ctor_set(v___x_2849_, 1, v_c_2840_);
v___x_2850_ = lean_mk_empty_array_with_capacity(v___x_2841_);
lean_inc_ref(v___x_2850_);
v___x_2851_ = lean_array_push(v___x_2850_, v___x_2849_);
v___x_2852_ = lean_array_push(v___x_2850_, v___x_2851_);
v_val_2853_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(v_sorted_2832_, v_hash_2838_, v_idx_2842_, v___x_2852_);
v_fst_2854_ = lean_ctor_get(v_val_2853_, 0);
lean_inc(v_fst_2854_);
v_snd_2855_ = lean_ctor_get(v_val_2853_, 1);
lean_inc(v_snd_2855_);
lean_dec_ref(v_val_2853_);
v___x_2856_ = lean_unsigned_to_nat(0u);
v___x_2857_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5___redArg(v_covered_2830_, v_fst_2854_, v___x_2856_, v_s_2834_);
lean_dec(v_fst_2854_);
v_idx_2833_ = v_snd_2855_;
v_s_2834_ = v___x_2857_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg(lean_object* v_covered_2859_, lean_object* v_key_2860_, lean_object* v_cands_2861_, lean_object* v_acc_2862_){
_start:
{
lean_object* v___y_2864_; lean_object* v___y_2865_; lean_object* v___y_2866_; lean_object* v___y_2867_; lean_object* v___y_2868_; lean_object* v___y_2869_; lean_object* v___y_2873_; lean_object* v___y_2874_; lean_object* v___y_2875_; lean_object* v___y_2876_; lean_object* v___y_2877_; lean_object* v___y_2878_; lean_object* v___y_2881_; size_t v___y_2882_; lean_object* v___y_2883_; lean_object* v___y_2884_; size_t v___y_2885_; lean_object* v___y_2886_; lean_object* v___y_2896_; lean_object* v_acc_2897_; lean_object* v___x_2922_; lean_object* v___x_2923_; uint8_t v___x_2924_; 
v___x_2922_ = lean_array_get_size(v_covered_2859_);
v___x_2923_ = lean_unsigned_to_nat(0u);
v___x_2924_ = lean_nat_dec_eq(v___x_2922_, v___x_2923_);
if (v___x_2924_ == 0)
{
uint64_t v_common_2925_; size_t v_sz_2926_; size_t v___x_2927_; uint64_t v___x_2928_; uint64_t v___x_2929_; uint8_t v___x_2930_; 
v_common_2925_ = 18446744073709551615ULL;
v_sz_2926_ = lean_array_size(v_cands_2861_);
v___x_2927_ = ((size_t)0ULL);
v___x_2928_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg(v_covered_2859_, v_cands_2861_, v_sz_2926_, v___x_2927_, v_common_2925_);
v___x_2929_ = 0ULL;
v___x_2930_ = lean_uint64_dec_eq(v___x_2928_, v___x_2929_);
if (v___x_2930_ == 0)
{
lean_dec(v_key_2860_);
return v_acc_2862_;
}
else
{
goto v___jp_2913_;
}
}
else
{
goto v___jp_2913_;
}
v___jp_2863_:
{
lean_object* v___x_2870_; lean_object* v___x_2871_; 
v___x_2870_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(v___y_2864_, v___y_2865_, v___y_2866_, v___y_2869_);
lean_dec(v___y_2869_);
lean_dec(v___y_2864_);
v___x_2871_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg(v_covered_2859_, v_cands_2861_, v___x_2870_, v___y_2868_, v___y_2867_);
lean_dec_ref(v___x_2870_);
return v___x_2871_;
}
v___jp_2872_:
{
uint8_t v___x_2879_; 
v___x_2879_ = lean_nat_dec_le(v___y_2878_, v___y_2875_);
if (v___x_2879_ == 0)
{
lean_dec(v___y_2875_);
lean_inc(v___y_2878_);
v___y_2864_ = v___y_2873_;
v___y_2865_ = v___y_2874_;
v___y_2866_ = v___y_2878_;
v___y_2867_ = v___y_2877_;
v___y_2868_ = v___y_2876_;
v___y_2869_ = v___y_2878_;
goto v___jp_2863_;
}
else
{
v___y_2864_ = v___y_2873_;
v___y_2865_ = v___y_2874_;
v___y_2866_ = v___y_2878_;
v___y_2867_ = v___y_2877_;
v___y_2868_ = v___y_2876_;
v___y_2869_ = v___y_2875_;
goto v___jp_2863_;
}
}
v___jp_2880_:
{
lean_object* v___x_2887_; lean_object* v___x_2888_; lean_object* v___x_2889_; uint8_t v___x_2890_; 
v___x_2887_ = lean_mk_empty_array_with_capacity(v___y_2881_);
lean_dec(v___y_2881_);
v___x_2888_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg(v_cands_2861_, v___y_2886_, v_cands_2861_, v___y_2885_, v___y_2882_, v___x_2887_);
lean_dec_ref(v___y_2886_);
v___x_2889_ = lean_array_get_size(v___x_2888_);
v___x_2890_ = lean_nat_dec_eq(v___x_2889_, v___y_2884_);
if (v___x_2890_ == 0)
{
lean_object* v___x_2891_; lean_object* v___x_2892_; uint8_t v___x_2893_; 
v___x_2891_ = lean_unsigned_to_nat(1u);
v___x_2892_ = lean_nat_sub(v___x_2889_, v___x_2891_);
v___x_2893_ = lean_nat_dec_le(v___y_2884_, v___x_2892_);
if (v___x_2893_ == 0)
{
lean_inc(v___x_2892_);
v___y_2873_ = v___x_2889_;
v___y_2874_ = v___x_2888_;
v___y_2875_ = v___x_2892_;
v___y_2876_ = v___y_2884_;
v___y_2877_ = v___y_2883_;
v___y_2878_ = v___x_2892_;
goto v___jp_2872_;
}
else
{
lean_inc(v___y_2884_);
v___y_2873_ = v___x_2889_;
v___y_2874_ = v___x_2888_;
v___y_2875_ = v___x_2892_;
v___y_2876_ = v___y_2884_;
v___y_2877_ = v___y_2883_;
v___y_2878_ = v___y_2884_;
goto v___jp_2872_;
}
}
else
{
lean_object* v___x_2894_; 
v___x_2894_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg(v_covered_2859_, v_cands_2861_, v___x_2888_, v___y_2884_, v___y_2883_);
lean_dec_ref(v___x_2888_);
return v___x_2894_;
}
}
v___jp_2895_:
{
size_t v_sz_2898_; size_t v___x_2899_; lean_object* v___x_2900_; lean_object* v___x_2901_; uint8_t v___x_2902_; 
v_sz_2898_ = lean_array_size(v_cands_2861_);
v___x_2899_ = ((size_t)0ULL);
lean_inc(v___y_2896_);
v___x_2900_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg(v_cands_2861_, v_sz_2898_, v___x_2899_, v___y_2896_);
v___x_2901_ = lean_array_get_size(v_covered_2859_);
v___x_2902_ = lean_nat_dec_eq(v___x_2901_, v___y_2896_);
if (v___x_2902_ == 0)
{
lean_object* v___x_2903_; uint8_t v___x_2904_; 
v___x_2903_ = lean_unsigned_to_nat(64u);
v___x_2904_ = lean_nat_dec_lt(v___x_2900_, v___x_2903_);
if (v___x_2904_ == 0)
{
lean_object* v___x_2905_; lean_object* v___x_2906_; lean_object* v___x_2907_; lean_object* v___x_2908_; lean_object* v___x_2909_; lean_object* v___x_2910_; 
v___x_2905_ = lean_unsigned_to_nat(1u);
v___x_2906_ = lean_nat_log2(v___x_2900_);
v___x_2907_ = lean_unsigned_to_nat(3u);
v___x_2908_ = lean_nat_add(v___x_2906_, v___x_2907_);
lean_dec(v___x_2906_);
v___x_2909_ = lean_nat_shiftl(v___x_2905_, v___x_2908_);
lean_dec(v___x_2908_);
v___x_2910_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks___redArg(v_cands_2861_, v_covered_2859_, v___x_2909_);
lean_dec(v___x_2909_);
v___y_2881_ = v___x_2900_;
v___y_2882_ = v___x_2899_;
v___y_2883_ = v_acc_2897_;
v___y_2884_ = v___y_2896_;
v___y_2885_ = v_sz_2898_;
v___y_2886_ = v___x_2910_;
goto v___jp_2880_;
}
else
{
lean_object* v___x_2911_; 
v___x_2911_ = l_ByteArray_empty;
v___y_2881_ = v___x_2900_;
v___y_2882_ = v___x_2899_;
v___y_2883_ = v_acc_2897_;
v___y_2884_ = v___y_2896_;
v___y_2885_ = v_sz_2898_;
v___y_2886_ = v___x_2911_;
goto v___jp_2880_;
}
}
else
{
lean_object* v___x_2912_; 
v___x_2912_ = l_ByteArray_empty;
v___y_2881_ = v___x_2900_;
v___y_2882_ = v___x_2899_;
v___y_2883_ = v_acc_2897_;
v___y_2884_ = v___y_2896_;
v___y_2885_ = v_sz_2898_;
v___y_2886_ = v___x_2912_;
goto v___jp_2880_;
}
}
v___jp_2913_:
{
lean_object* v___x_2914_; lean_object* v___x_2915_; lean_object* v_entries_2916_; lean_object* v___x_2917_; lean_object* v___x_2918_; uint8_t v___x_2919_; 
v___x_2914_ = lean_unsigned_to_nat(0u);
v___x_2915_ = lean_array_get_size(v_cands_2861_);
v_entries_2916_ = l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg(v_cands_2861_, v___x_2914_, v___x_2915_);
v___x_2917_ = lean_unsigned_to_nat(1u);
v___x_2918_ = lean_array_get_size(v_entries_2916_);
v___x_2919_ = lean_nat_dec_lt(v___x_2917_, v___x_2918_);
if (v___x_2919_ == 0)
{
lean_dec_ref(v_entries_2916_);
lean_dec(v_key_2860_);
v___y_2896_ = v___x_2914_;
v_acc_2897_ = v_acc_2862_;
goto v___jp_2895_;
}
else
{
lean_object* v___x_2920_; lean_object* v_acc_2921_; 
v___x_2920_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2920_, 0, v_key_2860_);
lean_ctor_set(v___x_2920_, 1, v_entries_2916_);
v_acc_2921_ = lean_array_push(v_acc_2862_, v___x_2920_);
v___y_2896_ = v___x_2914_;
v_acc_2897_ = v_acc_2921_;
goto v___jp_2895_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5___redArg(lean_object* v_covered_2931_, lean_object* v_groups_2932_, lean_object* v_k_2933_, lean_object* v_s_2934_){
_start:
{
lean_object* v___x_2935_; uint8_t v___x_2936_; 
v___x_2935_ = lean_array_get_size(v_groups_2932_);
v___x_2936_ = lean_nat_dec_lt(v_k_2933_, v___x_2935_);
if (v___x_2936_ == 0)
{
lean_dec(v_k_2933_);
return v_s_2934_;
}
else
{
lean_object* v_g_2937_; lean_object* v___x_2938_; lean_object* v___x_2939_; lean_object* v___x_2940_; uint8_t v___x_2941_; 
v_g_2937_ = lean_array_fget_borrowed(v_groups_2932_, v_k_2933_);
v___x_2938_ = lean_unsigned_to_nat(1u);
v___x_2939_ = lean_nat_add(v_k_2933_, v___x_2938_);
lean_dec(v_k_2933_);
v___x_2940_ = lean_array_get_size(v_g_2937_);
v___x_2941_ = lean_nat_dec_eq(v___x_2940_, v___x_2938_);
if (v___x_2941_ == 0)
{
lean_object* v___x_2942_; lean_object* v___x_2943_; lean_object* v___x_2944_; lean_object* v_snd_2945_; lean_object* v_key_2946_; lean_object* v___x_2947_; 
v___x_2942_ = lean_unsigned_to_nat(0u);
v___x_2943_ = lean_obj_once(&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0, &l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0_once, _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0);
v___x_2944_ = lean_array_get_borrowed(v___x_2943_, v_g_2937_, v___x_2942_);
v_snd_2945_ = lean_ctor_get(v___x_2944_, 1);
v_key_2946_ = lean_ctor_get(v_snd_2945_, 0);
lean_inc(v_key_2946_);
v___x_2947_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg(v_covered_2931_, v_key_2946_, v_g_2937_, v_s_2934_);
v_k_2933_ = v___x_2939_;
v_s_2934_ = v___x_2947_;
goto _start;
}
else
{
v_k_2933_ = v___x_2939_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5___redArg___boxed(lean_object* v_covered_2950_, lean_object* v_groups_2951_, lean_object* v_k_2952_, lean_object* v_s_2953_){
_start:
{
lean_object* v_res_2954_; 
v_res_2954_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5___redArg(v_covered_2950_, v_groups_2951_, v_k_2952_, v_s_2953_);
lean_dec_ref(v_groups_2951_);
lean_dec_ref(v_covered_2950_);
return v_res_2954_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg___boxed(lean_object* v_covered_2955_, lean_object* v_cands_2956_, lean_object* v_sorted_2957_, lean_object* v_idx_2958_, lean_object* v_s_2959_){
_start:
{
lean_object* v_res_2960_; 
v_res_2960_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg(v_covered_2955_, v_cands_2956_, v_sorted_2957_, v_idx_2958_, v_s_2959_);
lean_dec_ref(v_sorted_2957_);
lean_dec_ref(v_cands_2956_);
lean_dec_ref(v_covered_2955_);
return v_res_2960_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg___boxed(lean_object* v_covered_2961_, lean_object* v_key_2962_, lean_object* v_cands_2963_, lean_object* v_acc_2964_){
_start:
{
lean_object* v_res_2965_; 
v_res_2965_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg(v_covered_2961_, v_key_2962_, v_cands_2963_, v_acc_2964_);
lean_dec_ref(v_cands_2963_);
lean_dec_ref(v_covered_2961_);
return v_res_2965_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux(lean_object* v_00_u03b1_2966_, lean_object* v_covered_2967_, lean_object* v_key_2968_, lean_object* v_cands_2969_, lean_object* v_acc_2970_){
_start:
{
lean_object* v___x_2971_; 
v___x_2971_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg(v_covered_2967_, v_key_2968_, v_cands_2969_, v_acc_2970_);
return v___x_2971_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___boxed(lean_object* v_00_u03b1_2972_, lean_object* v_covered_2973_, lean_object* v_key_2974_, lean_object* v_cands_2975_, lean_object* v_acc_2976_){
_start:
{
lean_object* v_res_2977_; 
v_res_2977_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux(v_00_u03b1_2972_, v_covered_2973_, v_key_2974_, v_cands_2975_, v_acc_2976_);
lean_dec_ref(v_cands_2975_);
lean_dec_ref(v_covered_2973_);
return v_res_2977_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0(lean_object* v_00_u03b1_2978_, lean_object* v_as_2979_, size_t v_sz_2980_, size_t v_i_2981_, lean_object* v_b_2982_){
_start:
{
lean_object* v___x_2983_; 
v___x_2983_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg(v_as_2979_, v_sz_2980_, v_i_2981_, v_b_2982_);
return v___x_2983_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___boxed(lean_object* v_00_u03b1_2984_, lean_object* v_as_2985_, lean_object* v_sz_2986_, lean_object* v_i_2987_, lean_object* v_b_2988_){
_start:
{
size_t v_sz_boxed_2989_; size_t v_i_boxed_2990_; lean_object* v_res_2991_; 
v_sz_boxed_2989_ = lean_unbox_usize(v_sz_2986_);
lean_dec(v_sz_2986_);
v_i_boxed_2990_ = lean_unbox_usize(v_i_2987_);
lean_dec(v_i_2987_);
v_res_2991_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0(v_00_u03b1_2984_, v_as_2985_, v_sz_boxed_2989_, v_i_boxed_2990_, v_b_2988_);
lean_dec_ref(v_as_2985_);
return v_res_2991_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1(lean_object* v_00_u03b1_2992_, lean_object* v_p_2993_, lean_object* v_cands_2994_, lean_object* v___y_2995_, lean_object* v_as_2996_, size_t v_sz_2997_, size_t v_i_2998_, lean_object* v_b_2999_){
_start:
{
lean_object* v___x_3000_; 
v___x_3000_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg(v_p_2993_, v___y_2995_, v_as_2996_, v_sz_2997_, v_i_2998_, v_b_2999_);
return v___x_3000_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___boxed(lean_object* v_00_u03b1_3001_, lean_object* v_p_3002_, lean_object* v_cands_3003_, lean_object* v___y_3004_, lean_object* v_as_3005_, lean_object* v_sz_3006_, lean_object* v_i_3007_, lean_object* v_b_3008_){
_start:
{
size_t v_sz_boxed_3009_; size_t v_i_boxed_3010_; lean_object* v_res_3011_; 
v_sz_boxed_3009_ = lean_unbox_usize(v_sz_3006_);
lean_dec(v_sz_3006_);
v_i_boxed_3010_ = lean_unbox_usize(v_i_3007_);
lean_dec(v_i_3007_);
v_res_3011_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1(v_00_u03b1_3001_, v_p_3002_, v_cands_3003_, v___y_3004_, v_as_3005_, v_sz_boxed_3009_, v_i_boxed_3010_, v_b_3008_);
lean_dec_ref(v_as_3005_);
lean_dec_ref(v___y_3004_);
lean_dec_ref(v_cands_3003_);
lean_dec_ref(v_p_3002_);
return v_res_3011_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2(lean_object* v_00_u03b1_3012_, lean_object* v_cands_3013_, lean_object* v___y_3014_, lean_object* v_as_3015_, size_t v_sz_3016_, size_t v_i_3017_, lean_object* v_b_3018_){
_start:
{
lean_object* v___x_3019_; 
v___x_3019_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg(v_cands_3013_, v___y_3014_, v_as_3015_, v_sz_3016_, v_i_3017_, v_b_3018_);
return v___x_3019_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___boxed(lean_object* v_00_u03b1_3020_, lean_object* v_cands_3021_, lean_object* v___y_3022_, lean_object* v_as_3023_, lean_object* v_sz_3024_, lean_object* v_i_3025_, lean_object* v_b_3026_){
_start:
{
size_t v_sz_boxed_3027_; size_t v_i_boxed_3028_; lean_object* v_res_3029_; 
v_sz_boxed_3027_ = lean_unbox_usize(v_sz_3024_);
lean_dec(v_sz_3024_);
v_i_boxed_3028_ = lean_unbox_usize(v_i_3025_);
lean_dec(v_i_3025_);
v_res_3029_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2(v_00_u03b1_3020_, v_cands_3021_, v___y_3022_, v_as_3023_, v_sz_boxed_3027_, v_i_boxed_3028_, v_b_3026_);
lean_dec_ref(v_as_3023_);
lean_dec_ref(v___y_3022_);
lean_dec_ref(v_cands_3021_);
return v_res_3029_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3(lean_object* v_00_u03b1_3030_, lean_object* v_n_3031_, lean_object* v_as_3032_, lean_object* v_lo_3033_, lean_object* v_hi_3034_, lean_object* v_w_3035_, lean_object* v_hlo_3036_, lean_object* v_hhi_3037_){
_start:
{
lean_object* v___x_3038_; 
v___x_3038_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(v_n_3031_, v_as_3032_, v_lo_3033_, v_hi_3034_);
return v___x_3038_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___boxed(lean_object* v_00_u03b1_3039_, lean_object* v_n_3040_, lean_object* v_as_3041_, lean_object* v_lo_3042_, lean_object* v_hi_3043_, lean_object* v_w_3044_, lean_object* v_hlo_3045_, lean_object* v_hhi_3046_){
_start:
{
lean_object* v_res_3047_; 
v_res_3047_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3(v_00_u03b1_3039_, v_n_3040_, v_as_3041_, v_lo_3042_, v_hi_3043_, v_w_3044_, v_hlo_3045_, v_hhi_3046_);
lean_dec(v_hi_3043_);
lean_dec(v_n_3040_);
return v_res_3047_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4(lean_object* v_00_u03b1_3048_, lean_object* v_covered_3049_, lean_object* v_cands_3050_, lean_object* v_sorted_3051_, lean_object* v_idx_3052_, lean_object* v_s_3053_){
_start:
{
lean_object* v___x_3054_; 
v___x_3054_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg(v_covered_3049_, v_cands_3050_, v_sorted_3051_, v_idx_3052_, v_s_3053_);
return v___x_3054_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___boxed(lean_object* v_00_u03b1_3055_, lean_object* v_covered_3056_, lean_object* v_cands_3057_, lean_object* v_sorted_3058_, lean_object* v_idx_3059_, lean_object* v_s_3060_){
_start:
{
lean_object* v_res_3061_; 
v_res_3061_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4(v_00_u03b1_3055_, v_covered_3056_, v_cands_3057_, v_sorted_3058_, v_idx_3059_, v_s_3060_);
lean_dec_ref(v_sorted_3058_);
lean_dec_ref(v_cands_3057_);
lean_dec_ref(v_covered_3056_);
return v_res_3061_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5(lean_object* v_00_u03b1_3062_, lean_object* v_as_3063_, lean_object* v_start_3064_, lean_object* v_stop_3065_){
_start:
{
lean_object* v___x_3066_; 
v___x_3066_ = l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg(v_as_3063_, v_start_3064_, v_stop_3065_);
return v___x_3066_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___boxed(lean_object* v_00_u03b1_3067_, lean_object* v_as_3068_, lean_object* v_start_3069_, lean_object* v_stop_3070_){
_start:
{
lean_object* v_res_3071_; 
v_res_3071_ = l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5(v_00_u03b1_3067_, v_as_3068_, v_start_3069_, v_stop_3070_);
lean_dec(v_stop_3070_);
lean_dec(v_start_3069_);
lean_dec_ref(v_as_3068_);
return v_res_3071_;
}
}
LEAN_EXPORT uint64_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6(lean_object* v_00_u03b1_3072_, lean_object* v_covered_3073_, lean_object* v_as_3074_, size_t v_sz_3075_, size_t v_i_3076_, uint64_t v_b_3077_){
_start:
{
uint64_t v___x_3078_; 
v___x_3078_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg(v_covered_3073_, v_as_3074_, v_sz_3075_, v_i_3076_, v_b_3077_);
return v___x_3078_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___boxed(lean_object* v_00_u03b1_3079_, lean_object* v_covered_3080_, lean_object* v_as_3081_, lean_object* v_sz_3082_, lean_object* v_i_3083_, lean_object* v_b_3084_){
_start:
{
size_t v_sz_boxed_3085_; size_t v_i_boxed_3086_; uint64_t v_b_boxed_3087_; uint64_t v_res_3088_; lean_object* v_r_3089_; 
v_sz_boxed_3085_ = lean_unbox_usize(v_sz_3082_);
lean_dec(v_sz_3082_);
v_i_boxed_3086_ = lean_unbox_usize(v_i_3083_);
lean_dec(v_i_3083_);
v_b_boxed_3087_ = lean_unbox_uint64(v_b_3084_);
lean_dec_ref(v_b_3084_);
v_res_3088_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6(v_00_u03b1_3079_, v_covered_3080_, v_as_3081_, v_sz_boxed_3085_, v_i_boxed_3086_, v_b_boxed_3087_);
lean_dec_ref(v_as_3081_);
lean_dec_ref(v_covered_3080_);
v_r_3089_ = lean_box_uint64(v_res_3088_);
return v_r_3089_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3(lean_object* v_00_u03b1_3090_, lean_object* v_n_3091_, lean_object* v_lo_3092_, lean_object* v_hi_3093_, lean_object* v_hhi_3094_, lean_object* v_pivot_3095_, lean_object* v_as_3096_, lean_object* v_i_3097_, lean_object* v_k_3098_, lean_object* v_ilo_3099_, lean_object* v_ik_3100_, lean_object* v_w_3101_){
_start:
{
lean_object* v___x_3102_; 
v___x_3102_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___redArg(v_hi_3093_, v_pivot_3095_, v_as_3096_, v_i_3097_, v_k_3098_);
return v___x_3102_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___boxed(lean_object* v_00_u03b1_3103_, lean_object* v_n_3104_, lean_object* v_lo_3105_, lean_object* v_hi_3106_, lean_object* v_hhi_3107_, lean_object* v_pivot_3108_, lean_object* v_as_3109_, lean_object* v_i_3110_, lean_object* v_k_3111_, lean_object* v_ilo_3112_, lean_object* v_ik_3113_, lean_object* v_w_3114_){
_start:
{
lean_object* v_res_3115_; 
v_res_3115_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3(v_00_u03b1_3103_, v_n_3104_, v_lo_3105_, v_hi_3106_, v_hhi_3107_, v_pivot_3108_, v_as_3109_, v_i_3110_, v_k_3111_, v_ilo_3112_, v_ik_3113_, v_w_3114_);
lean_dec_ref(v_pivot_3108_);
lean_dec(v_hi_3106_);
lean_dec(v_lo_3105_);
lean_dec(v_n_3104_);
return v_res_3115_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5(lean_object* v_00_u03b1_3116_, lean_object* v_covered_3117_, lean_object* v_cands_3118_, lean_object* v_groups_3119_, lean_object* v_hgroups_3120_, lean_object* v_k_3121_, lean_object* v_s_3122_){
_start:
{
lean_object* v___x_3123_; 
v___x_3123_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5___redArg(v_covered_3117_, v_groups_3119_, v_k_3121_, v_s_3122_);
return v___x_3123_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5___boxed(lean_object* v_00_u03b1_3124_, lean_object* v_covered_3125_, lean_object* v_cands_3126_, lean_object* v_groups_3127_, lean_object* v_hgroups_3128_, lean_object* v_k_3129_, lean_object* v_s_3130_){
_start:
{
lean_object* v_res_3131_; 
v_res_3131_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5(v_00_u03b1_3124_, v_covered_3125_, v_cands_3126_, v_groups_3127_, v_hgroups_3128_, v_k_3129_, v_s_3130_);
lean_dec_ref(v_groups_3127_);
lean_dec_ref(v_cands_3126_);
lean_dec_ref(v_covered_3125_);
return v_res_3131_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7(lean_object* v_00_u03b1_3132_, lean_object* v_as_3133_, size_t v_i_3134_, size_t v_stop_3135_, lean_object* v_b_3136_){
_start:
{
lean_object* v___x_3137_; 
v___x_3137_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___redArg(v_as_3133_, v_i_3134_, v_stop_3135_, v_b_3136_);
return v___x_3137_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___boxed(lean_object* v_00_u03b1_3138_, lean_object* v_as_3139_, lean_object* v_i_3140_, lean_object* v_stop_3141_, lean_object* v_b_3142_){
_start:
{
size_t v_i_boxed_3143_; size_t v_stop_boxed_3144_; lean_object* v_res_3145_; 
v_i_boxed_3143_ = lean_unbox_usize(v_i_3140_);
lean_dec(v_i_3140_);
v_stop_boxed_3144_ = lean_unbox_usize(v_stop_3141_);
lean_dec(v_stop_3141_);
v_res_3145_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7(v_00_u03b1_3138_, v_as_3139_, v_i_boxed_3143_, v_stop_boxed_3144_, v_b_3142_);
lean_dec_ref(v_as_3139_);
return v_res_3145_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_collectDuplicates___redArg(lean_object* v_trees_3148_, lean_object* v_covered_3149_){
_start:
{
lean_object* v___x_3150_; lean_object* v___x_3151_; uint8_t v___x_3152_; 
v___x_3150_ = lean_array_get_size(v_trees_3148_);
v___x_3151_ = lean_unsigned_to_nat(2u);
v___x_3152_ = lean_nat_dec_lt(v___x_3150_, v___x_3151_);
if (v___x_3152_ == 0)
{
lean_object* v___x_3153_; lean_object* v___x_3154_; lean_object* v___x_3155_; 
v___x_3153_ = lean_box(0);
v___x_3154_ = ((lean_object*)(l_Lean_ImportedConsts_collectDuplicates___redArg___closed__0));
v___x_3155_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg(v_covered_3149_, v___x_3153_, v_trees_3148_, v___x_3154_);
return v___x_3155_;
}
else
{
lean_object* v___x_3156_; 
v___x_3156_ = ((lean_object*)(l_Lean_ImportedConsts_collectDuplicates___redArg___closed__0));
return v___x_3156_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_collectDuplicates___redArg___boxed(lean_object* v_trees_3157_, lean_object* v_covered_3158_){
_start:
{
lean_object* v_res_3159_; 
v_res_3159_ = l_Lean_ImportedConsts_collectDuplicates___redArg(v_trees_3157_, v_covered_3158_);
lean_dec_ref(v_covered_3158_);
lean_dec_ref(v_trees_3157_);
return v_res_3159_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_collectDuplicates(lean_object* v_00_u03b1_3160_, lean_object* v_trees_3161_, lean_object* v_covered_3162_){
_start:
{
lean_object* v___x_3163_; 
v___x_3163_ = l_Lean_ImportedConsts_collectDuplicates___redArg(v_trees_3161_, v_covered_3162_);
return v___x_3163_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_collectDuplicates___boxed(lean_object* v_00_u03b1_3164_, lean_object* v_trees_3165_, lean_object* v_covered_3166_){
_start:
{
lean_object* v_res_3167_; 
v_res_3167_ = l_Lean_ImportedConsts_collectDuplicates(v_00_u03b1_3164_, v_trees_3165_, v_covered_3166_);
lean_dec_ref(v_covered_3166_);
lean_dec_ref(v_trees_3165_);
return v_res_3167_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg___lam__0(lean_object* v_cs_3168_, lean_object* v_i_3169_, lean_object* v_c_3170_){
_start:
{
lean_object* v___x_3171_; lean_object* v___x_3172_; 
v___x_3171_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3171_, 0, v_i_3169_);
lean_ctor_set(v___x_3171_, 1, v_c_3170_);
v___x_3172_ = lean_array_push(v_cs_3168_, v___x_3171_);
return v___x_3172_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg___lam__0___boxed(lean_object* v_resolve_3173_, lean_object* v_cands_3174_, lean_object* v_x_3175_){
_start:
{
lean_object* v_res_3176_; 
v_res_3176_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg___lam__0(v_resolve_3173_, v_cands_3174_, v_x_3175_);
lean_dec_ref(v_cands_3174_);
return v_res_3176_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg(lean_object* v_resolve_3177_, lean_object* v_key_3178_, lean_object* v_cands_3179_){
_start:
{
lean_object* v___x_3180_; lean_object* v___x_3181_; uint8_t v___x_3182_; 
v___x_3180_ = lean_array_get_size(v_cands_3179_);
v___x_3181_ = lean_unsigned_to_nat(1u);
v___x_3182_ = lean_nat_dec_eq(v___x_3180_, v___x_3181_);
if (v___x_3182_ == 0)
{
lean_object* v___f_3183_; lean_object* v___y_3185_; lean_object* v___x_3188_; lean_object* v_entries_3189_; lean_object* v___x_3190_; lean_object* v___x_3191_; uint8_t v___x_3192_; 
lean_inc_ref(v_cands_3179_);
lean_inc_ref(v_resolve_3177_);
v___f_3183_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3183_, 0, v_resolve_3177_);
lean_closure_set(v___f_3183_, 1, v_cands_3179_);
v___x_3188_ = lean_unsigned_to_nat(0u);
v_entries_3189_ = l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg(v_cands_3179_, v___x_3188_, v___x_3180_);
lean_dec_ref(v_cands_3179_);
v___x_3190_ = lean_array_get_size(v_entries_3189_);
v___x_3191_ = lean_unsigned_to_nat(2u);
v___x_3192_ = lean_nat_dec_lt(v___x_3190_, v___x_3191_);
if (v___x_3192_ == 0)
{
lean_object* v___x_3193_; 
v___x_3193_ = lean_apply_1(v_resolve_3177_, v_entries_3189_);
v___y_3185_ = v___x_3193_;
goto v___jp_3184_;
}
else
{
uint8_t v___x_3194_; 
lean_dec_ref(v_resolve_3177_);
v___x_3194_ = lean_nat_dec_lt(v___x_3188_, v___x_3190_);
if (v___x_3194_ == 0)
{
lean_object* v___x_3195_; 
lean_dec_ref(v_entries_3189_);
v___x_3195_ = lean_box(0);
v___y_3185_ = v___x_3195_;
goto v___jp_3184_;
}
else
{
lean_object* v___x_3196_; lean_object* v___x_3197_; 
v___x_3196_ = lean_array_fget(v_entries_3189_, v___x_3188_);
lean_dec_ref(v_entries_3189_);
v___x_3197_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3197_, 0, v___x_3196_);
v___y_3185_ = v___x_3197_;
goto v___jp_3184_;
}
}
v___jp_3184_:
{
lean_object* v___x_3186_; lean_object* v___x_3187_; 
v___x_3186_ = lean_mk_thunk(v___f_3183_);
v___x_3187_ = lean_alloc_ctor(2, 3, 0);
lean_ctor_set(v___x_3187_, 0, v_key_3178_);
lean_ctor_set(v___x_3187_, 1, v___y_3185_);
lean_ctor_set(v___x_3187_, 2, v___x_3186_);
return v___x_3187_;
}
}
else
{
lean_object* v___x_3198_; lean_object* v___x_3199_; lean_object* v___x_3200_; lean_object* v_fst_3201_; lean_object* v_snd_3202_; lean_object* v___x_3204_; uint8_t v_isShared_3205_; uint8_t v_isSharedCheck_3209_; 
lean_dec(v_key_3178_);
lean_dec_ref(v_resolve_3177_);
v___x_3198_ = lean_unsigned_to_nat(0u);
v___x_3199_ = lean_obj_once(&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0, &l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0_once, _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0);
v___x_3200_ = lean_array_get(v___x_3199_, v_cands_3179_, v___x_3198_);
lean_dec_ref(v_cands_3179_);
v_fst_3201_ = lean_ctor_get(v___x_3200_, 0);
v_snd_3202_ = lean_ctor_get(v___x_3200_, 1);
v_isSharedCheck_3209_ = !lean_is_exclusive(v___x_3200_);
if (v_isSharedCheck_3209_ == 0)
{
v___x_3204_ = v___x_3200_;
v_isShared_3205_ = v_isSharedCheck_3209_;
goto v_resetjp_3203_;
}
else
{
lean_inc(v_snd_3202_);
lean_inc(v_fst_3201_);
lean_dec(v___x_3200_);
v___x_3204_ = lean_box(0);
v_isShared_3205_ = v_isSharedCheck_3209_;
goto v_resetjp_3203_;
}
v_resetjp_3203_:
{
lean_object* v___x_3207_; 
if (v_isShared_3205_ == 0)
{
v___x_3207_ = v___x_3204_;
goto v_reusejp_3206_;
}
else
{
lean_object* v_reuseFailAlloc_3208_; 
v_reuseFailAlloc_3208_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3208_, 0, v_fst_3201_);
lean_ctor_set(v_reuseFailAlloc_3208_, 1, v_snd_3202_);
v___x_3207_ = v_reuseFailAlloc_3208_;
goto v_reusejp_3206_;
}
v_reusejp_3206_:
{
return v___x_3207_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___redArg(lean_object* v_resolve_3210_, lean_object* v_groups_3211_, lean_object* v_k_3212_, lean_object* v_s_3213_){
_start:
{
lean_object* v___x_3214_; uint8_t v___x_3215_; 
v___x_3214_ = lean_array_get_size(v_groups_3211_);
v___x_3215_ = lean_nat_dec_lt(v_k_3212_, v___x_3214_);
if (v___x_3215_ == 0)
{
lean_dec(v_k_3212_);
lean_dec_ref(v_resolve_3210_);
return v_s_3213_;
}
else
{
lean_object* v___x_3216_; lean_object* v___x_3217_; lean_object* v_g_3218_; lean_object* v___x_3219_; lean_object* v___x_3220_; lean_object* v___y_3222_; lean_object* v___x_3226_; uint8_t v___x_3227_; 
v___x_3216_ = lean_unsigned_to_nat(0u);
v___x_3217_ = lean_obj_once(&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0, &l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0_once, _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0);
v_g_3218_ = lean_array_fget_borrowed(v_groups_3211_, v_k_3212_);
v___x_3219_ = lean_unsigned_to_nat(1u);
v___x_3220_ = lean_nat_add(v_k_3212_, v___x_3219_);
lean_dec(v_k_3212_);
v___x_3226_ = lean_array_get_size(v_g_3218_);
v___x_3227_ = lean_nat_dec_eq(v___x_3226_, v___x_3219_);
if (v___x_3227_ == 0)
{
lean_object* v___x_3228_; lean_object* v_snd_3229_; lean_object* v_key_3230_; 
v___x_3228_ = lean_array_get_borrowed(v___x_3217_, v_g_3218_, v___x_3216_);
v_snd_3229_ = lean_ctor_get(v___x_3228_, 1);
v_key_3230_ = lean_ctor_get(v_snd_3229_, 0);
lean_inc(v_key_3230_);
v___y_3222_ = v_key_3230_;
goto v___jp_3221_;
}
else
{
lean_object* v___x_3231_; lean_object* v_fst_3232_; lean_object* v_snd_3233_; lean_object* v___x_3235_; uint8_t v_isShared_3236_; uint8_t v_isSharedCheck_3242_; 
v___x_3231_ = lean_array_get(v___x_3217_, v_g_3218_, v___x_3216_);
v_fst_3232_ = lean_ctor_get(v___x_3231_, 0);
v_snd_3233_ = lean_ctor_get(v___x_3231_, 1);
v_isSharedCheck_3242_ = !lean_is_exclusive(v___x_3231_);
if (v_isSharedCheck_3242_ == 0)
{
v___x_3235_ = v___x_3231_;
v_isShared_3236_ = v_isSharedCheck_3242_;
goto v_resetjp_3234_;
}
else
{
lean_inc(v_snd_3233_);
lean_inc(v_fst_3232_);
lean_dec(v___x_3231_);
v___x_3235_ = lean_box(0);
v_isShared_3236_ = v_isSharedCheck_3242_;
goto v_resetjp_3234_;
}
v_resetjp_3234_:
{
lean_object* v___x_3238_; 
if (v_isShared_3236_ == 0)
{
v___x_3238_ = v___x_3235_;
goto v_reusejp_3237_;
}
else
{
lean_object* v_reuseFailAlloc_3241_; 
v_reuseFailAlloc_3241_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3241_, 0, v_fst_3232_);
lean_ctor_set(v_reuseFailAlloc_3241_, 1, v_snd_3233_);
v___x_3238_ = v_reuseFailAlloc_3241_;
goto v_reusejp_3237_;
}
v_reusejp_3237_:
{
lean_object* v___x_3239_; 
v___x_3239_ = lean_array_push(v_s_3213_, v___x_3238_);
v_k_3212_ = v___x_3220_;
v_s_3213_ = v___x_3239_;
goto _start;
}
}
}
v___jp_3221_:
{
lean_object* v___x_3223_; lean_object* v___x_3224_; 
lean_inc(v_g_3218_);
lean_inc_ref(v_resolve_3210_);
v___x_3223_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg(v_resolve_3210_, v___y_3222_, v_g_3218_);
v___x_3224_ = lean_array_push(v_s_3213_, v___x_3223_);
v_k_3212_ = v___x_3220_;
v_s_3213_ = v___x_3224_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg(lean_object* v_resolve_3243_, lean_object* v_cands_3244_, lean_object* v_sorted_3245_, lean_object* v_idx_3246_, lean_object* v_s_3247_){
_start:
{
lean_object* v___x_3248_; uint8_t v___x_3249_; 
v___x_3248_ = lean_array_get_size(v_sorted_3245_);
v___x_3249_ = lean_nat_dec_lt(v_idx_3246_, v___x_3248_);
if (v___x_3249_ == 0)
{
lean_dec(v_idx_3246_);
lean_dec_ref(v_resolve_3243_);
return v_s_3247_;
}
else
{
lean_object* v___x_3250_; uint64_t v_hash_3251_; lean_object* v_idx_3252_; lean_object* v_c_3253_; lean_object* v___x_3254_; lean_object* v_idx_3255_; uint8_t v___x_3256_; 
v___x_3250_ = lean_array_fget_borrowed(v_sorted_3245_, v_idx_3246_);
v_hash_3251_ = lean_ctor_get_uint64(v___x_3250_, sizeof(void*)*2);
v_idx_3252_ = lean_ctor_get(v___x_3250_, 0);
v_c_3253_ = lean_ctor_get(v___x_3250_, 1);
v___x_3254_ = lean_unsigned_to_nat(1u);
v_idx_3255_ = lean_nat_add(v_idx_3246_, v___x_3254_);
lean_dec(v_idx_3246_);
v___x_3256_ = lean_nat_dec_lt(v_idx_3255_, v___x_3248_);
if (v___x_3256_ == 0)
{
lean_object* v___x_3257_; 
lean_inc_ref(v_c_3253_);
lean_inc(v_idx_3252_);
v___x_3257_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg___lam__0(v_s_3247_, v_idx_3252_, v_c_3253_);
v_idx_3246_ = v_idx_3255_;
v_s_3247_ = v___x_3257_;
goto _start;
}
else
{
lean_object* v___x_3259_; uint64_t v_hash_3260_; uint8_t v___x_3261_; 
v___x_3259_ = lean_array_fget_borrowed(v_sorted_3245_, v_idx_3255_);
v_hash_3260_ = lean_ctor_get_uint64(v___x_3259_, sizeof(void*)*2);
v___x_3261_ = lean_uint64_dec_eq(v_hash_3260_, v_hash_3251_);
if (v___x_3261_ == 0)
{
lean_object* v___x_3262_; 
lean_inc_ref(v_c_3253_);
lean_inc(v_idx_3252_);
v___x_3262_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg___lam__0(v_s_3247_, v_idx_3252_, v_c_3253_);
v_idx_3246_ = v_idx_3255_;
v_s_3247_ = v___x_3262_;
goto _start;
}
else
{
lean_object* v___x_3264_; lean_object* v___x_3265_; lean_object* v___x_3266_; lean_object* v___x_3267_; lean_object* v_val_3268_; lean_object* v_fst_3269_; lean_object* v_snd_3270_; lean_object* v___x_3271_; lean_object* v___x_3272_; 
lean_inc_ref(v_c_3253_);
lean_inc(v_idx_3252_);
v___x_3264_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3264_, 0, v_idx_3252_);
lean_ctor_set(v___x_3264_, 1, v_c_3253_);
v___x_3265_ = lean_mk_empty_array_with_capacity(v___x_3254_);
lean_inc_ref(v___x_3265_);
v___x_3266_ = lean_array_push(v___x_3265_, v___x_3264_);
v___x_3267_ = lean_array_push(v___x_3265_, v___x_3266_);
v_val_3268_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(v_sorted_3245_, v_hash_3251_, v_idx_3255_, v___x_3267_);
v_fst_3269_ = lean_ctor_get(v_val_3268_, 0);
lean_inc(v_fst_3269_);
v_snd_3270_ = lean_ctor_get(v_val_3268_, 1);
lean_inc(v_snd_3270_);
lean_dec_ref(v_val_3268_);
v___x_3271_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_resolve_3243_);
v___x_3272_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___redArg(v_resolve_3243_, v_fst_3269_, v___x_3271_, v_s_3247_);
lean_dec(v_fst_3269_);
v_idx_3246_ = v_snd_3270_;
v_s_3247_ = v___x_3272_;
goto _start;
}
}
}
}
}
static lean_object* _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg___closed__0(void){
_start:
{
lean_object* v___x_3274_; lean_object* v___x_3275_; 
v___x_3274_ = ((lean_object*)(l_Lean_instInhabitedImportedTree___redArg___closed__0));
v___x_3275_ = lean_array_get_size(v___x_3274_);
return v___x_3275_;
}
}
static uint8_t _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg___closed__1(void){
_start:
{
lean_object* v___x_3276_; lean_object* v___x_3277_; uint8_t v___x_3278_; 
v___x_3276_ = lean_unsigned_to_nat(0u);
v___x_3277_ = lean_obj_once(&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg___closed__0, &l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg___closed__0_once, _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg___closed__0);
v___x_3278_ = lean_nat_dec_eq(v___x_3277_, v___x_3276_);
return v___x_3278_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg(lean_object* v_resolve_3279_, lean_object* v_cands_3280_){
_start:
{
lean_object* v___x_3281_; lean_object* v___x_3282_; lean_object* v___y_3284_; lean_object* v___y_3285_; lean_object* v___y_3286_; lean_object* v___y_3287_; lean_object* v___y_3291_; lean_object* v___y_3292_; lean_object* v___y_3293_; lean_object* v___y_3294_; size_t v_sz_3296_; size_t v___x_3297_; lean_object* v___x_3298_; lean_object* v___y_3300_; uint8_t v___x_3309_; 
v___x_3281_ = lean_unsigned_to_nat(0u);
v___x_3282_ = ((lean_object*)(l_Lean_instInhabitedImportedTree___redArg___closed__0));
v_sz_3296_ = lean_array_size(v_cands_3280_);
v___x_3297_ = ((size_t)0ULL);
v___x_3298_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg(v_cands_3280_, v_sz_3296_, v___x_3297_, v___x_3281_);
v___x_3309_ = lean_uint8_once(&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg___closed__1, &l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg___closed__1_once, _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg___closed__1);
if (v___x_3309_ == 0)
{
lean_object* v___x_3310_; uint8_t v___x_3311_; 
v___x_3310_ = lean_unsigned_to_nat(64u);
v___x_3311_ = lean_nat_dec_lt(v___x_3298_, v___x_3310_);
if (v___x_3311_ == 0)
{
lean_object* v___x_3312_; lean_object* v___x_3313_; lean_object* v___x_3314_; lean_object* v___x_3315_; lean_object* v___x_3316_; lean_object* v___x_3317_; 
v___x_3312_ = lean_unsigned_to_nat(1u);
v___x_3313_ = lean_nat_log2(v___x_3298_);
v___x_3314_ = lean_unsigned_to_nat(3u);
v___x_3315_ = lean_nat_add(v___x_3313_, v___x_3314_);
lean_dec(v___x_3313_);
v___x_3316_ = lean_nat_shiftl(v___x_3312_, v___x_3315_);
lean_dec(v___x_3315_);
v___x_3317_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks___redArg(v_cands_3280_, v___x_3282_, v___x_3316_);
lean_dec(v___x_3316_);
v___y_3300_ = v___x_3317_;
goto v___jp_3299_;
}
else
{
lean_object* v___x_3318_; 
v___x_3318_ = l_ByteArray_empty;
v___y_3300_ = v___x_3318_;
goto v___jp_3299_;
}
}
else
{
lean_object* v___x_3319_; 
v___x_3319_ = l_ByteArray_empty;
v___y_3300_ = v___x_3319_;
goto v___jp_3299_;
}
v___jp_3283_:
{
lean_object* v___x_3288_; lean_object* v___x_3289_; 
v___x_3288_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(v___y_3286_, v___y_3285_, v___y_3284_, v___y_3287_);
lean_dec(v___y_3287_);
lean_dec(v___y_3286_);
v___x_3289_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg(v_resolve_3279_, v_cands_3280_, v___x_3288_, v___x_3281_, v___x_3282_);
lean_dec_ref(v___x_3288_);
return v___x_3289_;
}
v___jp_3290_:
{
uint8_t v___x_3295_; 
v___x_3295_ = lean_nat_dec_le(v___y_3294_, v___y_3291_);
if (v___x_3295_ == 0)
{
lean_dec(v___y_3291_);
lean_inc(v___y_3294_);
v___y_3284_ = v___y_3294_;
v___y_3285_ = v___y_3292_;
v___y_3286_ = v___y_3293_;
v___y_3287_ = v___y_3294_;
goto v___jp_3283_;
}
else
{
v___y_3284_ = v___y_3294_;
v___y_3285_ = v___y_3292_;
v___y_3286_ = v___y_3293_;
v___y_3287_ = v___y_3291_;
goto v___jp_3283_;
}
}
v___jp_3299_:
{
lean_object* v___x_3301_; lean_object* v___x_3302_; lean_object* v___x_3303_; uint8_t v___x_3304_; 
v___x_3301_ = lean_mk_empty_array_with_capacity(v___x_3298_);
lean_dec(v___x_3298_);
v___x_3302_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg(v_cands_3280_, v___y_3300_, v_cands_3280_, v_sz_3296_, v___x_3297_, v___x_3301_);
lean_dec_ref(v___y_3300_);
v___x_3303_ = lean_array_get_size(v___x_3302_);
v___x_3304_ = lean_nat_dec_eq(v___x_3303_, v___x_3281_);
if (v___x_3304_ == 0)
{
lean_object* v___x_3305_; lean_object* v___x_3306_; uint8_t v___x_3307_; 
v___x_3305_ = lean_unsigned_to_nat(1u);
v___x_3306_ = lean_nat_sub(v___x_3303_, v___x_3305_);
v___x_3307_ = lean_nat_dec_le(v___x_3281_, v___x_3306_);
if (v___x_3307_ == 0)
{
lean_inc(v___x_3306_);
v___y_3291_ = v___x_3306_;
v___y_3292_ = v___x_3302_;
v___y_3293_ = v___x_3303_;
v___y_3294_ = v___x_3306_;
goto v___jp_3290_;
}
else
{
v___y_3291_ = v___x_3306_;
v___y_3292_ = v___x_3302_;
v___y_3293_ = v___x_3303_;
v___y_3294_ = v___x_3281_;
goto v___jp_3290_;
}
}
else
{
lean_object* v___x_3308_; 
v___x_3308_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg(v_resolve_3279_, v_cands_3280_, v___x_3302_, v___x_3281_, v___x_3282_);
lean_dec_ref(v___x_3302_);
return v___x_3308_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg___lam__0(lean_object* v_resolve_3320_, lean_object* v_cands_3321_, lean_object* v_x_3322_){
_start:
{
lean_object* v___x_3323_; 
v___x_3323_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg(v_resolve_3320_, v_cands_3321_);
return v___x_3323_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg___boxed(lean_object* v_resolve_3324_, lean_object* v_cands_3325_, lean_object* v_sorted_3326_, lean_object* v_idx_3327_, lean_object* v_s_3328_){
_start:
{
lean_object* v_res_3329_; 
v_res_3329_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg(v_resolve_3324_, v_cands_3325_, v_sorted_3326_, v_idx_3327_, v_s_3328_);
lean_dec_ref(v_sorted_3326_);
lean_dec_ref(v_cands_3325_);
return v_res_3329_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___redArg___boxed(lean_object* v_resolve_3330_, lean_object* v_groups_3331_, lean_object* v_k_3332_, lean_object* v_s_3333_){
_start:
{
lean_object* v_res_3334_; 
v_res_3334_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___redArg(v_resolve_3330_, v_groups_3331_, v_k_3332_, v_s_3333_);
lean_dec_ref(v_groups_3331_);
return v_res_3334_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg___boxed(lean_object* v_resolve_3335_, lean_object* v_cands_3336_){
_start:
{
lean_object* v_res_3337_; 
v_res_3337_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg(v_resolve_3335_, v_cands_3336_);
lean_dec_ref(v_cands_3336_);
return v_res_3337_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy(lean_object* v_00_u03b1_3338_, lean_object* v_resolve_3339_, lean_object* v_cands_3340_){
_start:
{
lean_object* v___x_3341_; 
v___x_3341_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg(v_resolve_3339_, v_cands_3340_);
return v___x_3341_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___boxed(lean_object* v_00_u03b1_3342_, lean_object* v_resolve_3343_, lean_object* v_cands_3344_){
_start:
{
lean_object* v_res_3345_; 
v_res_3345_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy(v_00_u03b1_3342_, v_resolve_3343_, v_cands_3344_);
lean_dec_ref(v_cands_3344_);
return v_res_3345_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy(lean_object* v_00_u03b1_3346_, lean_object* v_resolve_3347_, lean_object* v_key_3348_, lean_object* v_cands_3349_){
_start:
{
lean_object* v___x_3350_; 
v___x_3350_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg(v_resolve_3347_, v_key_3348_, v_cands_3349_);
return v___x_3350_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0(lean_object* v_00_u03b1_3351_, lean_object* v_resolve_3352_, lean_object* v_cands_3353_, lean_object* v_sorted_3354_, lean_object* v_idx_3355_, lean_object* v_s_3356_){
_start:
{
lean_object* v___x_3357_; 
v___x_3357_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg(v_resolve_3352_, v_cands_3353_, v_sorted_3354_, v_idx_3355_, v_s_3356_);
return v___x_3357_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___boxed(lean_object* v_00_u03b1_3358_, lean_object* v_resolve_3359_, lean_object* v_cands_3360_, lean_object* v_sorted_3361_, lean_object* v_idx_3362_, lean_object* v_s_3363_){
_start:
{
lean_object* v_res_3364_; 
v_res_3364_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0(v_00_u03b1_3358_, v_resolve_3359_, v_cands_3360_, v_sorted_3361_, v_idx_3362_, v_s_3363_);
lean_dec_ref(v_sorted_3361_);
lean_dec_ref(v_cands_3360_);
return v_res_3364_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0(lean_object* v_00_u03b1_3365_, lean_object* v_resolve_3366_, lean_object* v_cands_3367_, lean_object* v_groups_3368_, lean_object* v_hgroups_3369_, lean_object* v_k_3370_, lean_object* v_s_3371_){
_start:
{
lean_object* v___x_3372_; 
v___x_3372_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___redArg(v_resolve_3366_, v_groups_3368_, v_k_3370_, v_s_3371_);
return v___x_3372_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___boxed(lean_object* v_00_u03b1_3373_, lean_object* v_resolve_3374_, lean_object* v_cands_3375_, lean_object* v_groups_3376_, lean_object* v_hgroups_3377_, lean_object* v_k_3378_, lean_object* v_s_3379_){
_start:
{
lean_object* v_res_3380_; 
v_res_3380_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0(v_00_u03b1_3373_, v_resolve_3374_, v_cands_3375_, v_groups_3376_, v_hgroups_3377_, v_k_3378_, v_s_3379_);
lean_dec_ref(v_groups_3376_);
lean_dec_ref(v_cands_3375_);
return v_res_3380_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_mergeModuleTreesLazy___redArg(lean_object* v_trees_3381_, lean_object* v_resolve_3382_){
_start:
{
lean_object* v___x_3383_; lean_object* v___x_3384_; lean_object* v___x_3385_; lean_object* v___x_3386_; 
v___x_3383_ = lean_box(0);
v___x_3384_ = lean_box(0);
v___x_3385_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg(v_resolve_3382_, v___x_3384_, v_trees_3381_);
v___x_3386_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3386_, 0, v___x_3383_);
lean_ctor_set(v___x_3386_, 1, v___x_3385_);
return v___x_3386_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_mergeModuleTreesLazy(lean_object* v_00_u03b1_3387_, lean_object* v_trees_3388_, lean_object* v_resolve_3389_){
_start:
{
lean_object* v___x_3390_; 
v___x_3390_ = l_Lean_ImportedConsts_mergeModuleTreesLazy___redArg(v_trees_3388_, v_resolve_3389_);
return v___x_3390_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___redArg(lean_object* v_n_3392_, lean_object* v_f_3393_, lean_object* v_a_3394_){
_start:
{
switch(lean_ptr_tag(v_a_3394_))
{
case 0:
{
lean_dec_ref(v_f_3393_);
return v_a_3394_;
}
case 1:
{
lean_object* v_key_3395_; lean_object* v_entry_x3f_3396_; lean_object* v_children_3397_; lean_object* v___x_3398_; lean_object* v___x_3399_; lean_object* v___x_3400_; 
v_key_3395_ = lean_ctor_get(v_a_3394_, 0);
v_entry_x3f_3396_ = lean_ctor_get(v_a_3394_, 1);
v_children_3397_ = lean_ctor_get(v_a_3394_, 2);
v___x_3398_ = lean_obj_once(&l_Lean_instInhabitedImportedTree___closed__0, &l_Lean_instInhabitedImportedTree___closed__0_once, _init_l_Lean_instInhabitedImportedTree___closed__0);
v___x_3399_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___redArg___closed__0));
v___x_3400_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___redArg(v___x_3398_, v_children_3397_, v___x_3399_, v_n_3392_);
if (!lean_is_scalar(v___x_3400_))
{
lean_object* v_val_3401_; lean_object* v___x_3402_; uint8_t v___x_3403_; 
v_val_3401_ = lean_ctor_get(v___x_3400_, 0);
lean_inc(v_val_3401_);
lean_dec_ref_known(v___x_3400_, 1);
v___x_3402_ = lean_array_get_size(v_children_3397_);
v___x_3403_ = lean_nat_dec_lt(v_val_3401_, v___x_3402_);
if (v___x_3403_ == 0)
{
lean_dec(v_val_3401_);
lean_dec_ref(v_f_3393_);
return v_a_3394_;
}
else
{
lean_object* v___x_3405_; uint8_t v_isShared_3406_; uint8_t v_isSharedCheck_3416_; 
lean_inc_ref(v_children_3397_);
lean_inc(v_entry_x3f_3396_);
lean_inc(v_key_3395_);
v_isSharedCheck_3416_ = !lean_is_exclusive(v_a_3394_);
if (v_isSharedCheck_3416_ == 0)
{
lean_object* v_unused_3417_; lean_object* v_unused_3418_; lean_object* v_unused_3419_; 
v_unused_3417_ = lean_ctor_get(v_a_3394_, 2);
lean_dec(v_unused_3417_);
v_unused_3418_ = lean_ctor_get(v_a_3394_, 1);
lean_dec(v_unused_3418_);
v_unused_3419_ = lean_ctor_get(v_a_3394_, 0);
lean_dec(v_unused_3419_);
v___x_3405_ = v_a_3394_;
v_isShared_3406_ = v_isSharedCheck_3416_;
goto v_resetjp_3404_;
}
else
{
lean_dec(v_a_3394_);
v___x_3405_ = lean_box(0);
v_isShared_3406_ = v_isSharedCheck_3416_;
goto v_resetjp_3404_;
}
v_resetjp_3404_:
{
lean_object* v_xs_3407_; lean_object* v_v_3408_; lean_object* v___x_3409_; lean_object* v_xs_x27_3410_; lean_object* v___x_3411_; lean_object* v___x_3412_; lean_object* v___x_3414_; 
v_xs_3407_ = lean_ensure_exclusive_array(v_children_3397_);
v_v_3408_ = lean_array_fget_borrowed(v_xs_3407_, v_val_3401_);
v___x_3409_ = lean_box(0);
v_xs_x27_3410_ = lean_array_fset_exclusive_no_dec(v_xs_3407_, v_val_3401_, v___x_3409_);
v___x_3411_ = lean_apply_1(v_f_3393_, v_v_3408_);
v___x_3412_ = lean_array_fset(v_xs_x27_3410_, v_val_3401_, v___x_3411_);
lean_dec(v_val_3401_);
if (v_isShared_3406_ == 0)
{
lean_ctor_set(v___x_3405_, 2, v___x_3412_);
v___x_3414_ = v___x_3405_;
goto v_reusejp_3413_;
}
else
{
lean_object* v_reuseFailAlloc_3415_; 
v_reuseFailAlloc_3415_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3415_, 0, v_key_3395_);
lean_ctor_set(v_reuseFailAlloc_3415_, 1, v_entry_x3f_3396_);
lean_ctor_set(v_reuseFailAlloc_3415_, 2, v___x_3412_);
v___x_3414_ = v_reuseFailAlloc_3415_;
goto v_reusejp_3413_;
}
v_reusejp_3413_:
{
return v___x_3414_;
}
}
}
}
else
{
lean_dec_ref(v_f_3393_);
return v_a_3394_;
}
}
default: 
{
lean_object* v_key_3420_; lean_object* v_entry_x3f_3421_; lean_object* v_children_3422_; lean_object* v___x_3424_; uint8_t v_isShared_3425_; uint8_t v_isSharedCheck_3431_; 
v_key_3420_ = lean_ctor_get(v_a_3394_, 0);
v_entry_x3f_3421_ = lean_ctor_get(v_a_3394_, 1);
v_children_3422_ = lean_ctor_get(v_a_3394_, 2);
v_isSharedCheck_3431_ = !lean_is_exclusive(v_a_3394_);
if (v_isSharedCheck_3431_ == 0)
{
v___x_3424_ = v_a_3394_;
v_isShared_3425_ = v_isSharedCheck_3431_;
goto v_resetjp_3423_;
}
else
{
lean_inc(v_children_3422_);
lean_inc(v_entry_x3f_3421_);
lean_inc(v_key_3420_);
lean_dec(v_a_3394_);
v___x_3424_ = lean_box(0);
v_isShared_3425_ = v_isSharedCheck_3431_;
goto v_resetjp_3423_;
}
v_resetjp_3423_:
{
lean_object* v___x_3426_; lean_object* v___x_3428_; 
v___x_3426_ = lean_thunk_get_own(v_children_3422_);
lean_dec_ref(v_children_3422_);
if (v_isShared_3425_ == 0)
{
lean_ctor_set_tag(v___x_3424_, 1);
lean_ctor_set(v___x_3424_, 2, v___x_3426_);
v___x_3428_ = v___x_3424_;
goto v_reusejp_3427_;
}
else
{
lean_object* v_reuseFailAlloc_3430_; 
v_reuseFailAlloc_3430_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3430_, 0, v_key_3420_);
lean_ctor_set(v_reuseFailAlloc_3430_, 1, v_entry_x3f_3421_);
lean_ctor_set(v_reuseFailAlloc_3430_, 2, v___x_3426_);
v___x_3428_ = v_reuseFailAlloc_3430_;
goto v_reusejp_3427_;
}
v_reusejp_3427_:
{
v_a_3394_ = v___x_3428_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___redArg___boxed(lean_object* v_n_3432_, lean_object* v_f_3433_, lean_object* v_a_3434_){
_start:
{
lean_object* v_res_3435_; 
v_res_3435_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___redArg(v_n_3432_, v_f_3433_, v_a_3434_);
lean_dec(v_n_3432_);
return v_res_3435_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild(lean_object* v_00_u03b1_3436_, lean_object* v_n_3437_, lean_object* v_f_3438_, lean_object* v_a_3439_){
_start:
{
lean_object* v___x_3440_; 
v___x_3440_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___redArg(v_n_3437_, v_f_3438_, v_a_3439_);
return v___x_3440_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___boxed(lean_object* v_00_u03b1_3441_, lean_object* v_n_3442_, lean_object* v_f_3443_, lean_object* v_a_3444_){
_start:
{
lean_object* v_res_3445_; 
v_res_3445_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild(v_00_u03b1_3441_, v_n_3442_, v_f_3443_, v_a_3444_);
lean_dec(v_n_3442_);
return v_res_3445_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt___redArg(lean_object* v_t_3446_, lean_object* v_n_3447_, lean_object* v_f_3448_){
_start:
{
if (lean_obj_tag(v_n_3447_) == 0)
{
lean_object* v___x_3449_; 
v___x_3449_ = lean_apply_1(v_f_3448_, v_t_3446_);
return v___x_3449_;
}
else
{
lean_object* v_pre_3450_; lean_object* v___x_3451_; 
v_pre_3450_ = lean_ctor_get(v_n_3447_, 0);
lean_inc(v_pre_3450_);
v___x_3451_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___boxed), 4, 3);
lean_closure_set(v___x_3451_, 0, lean_box(0));
lean_closure_set(v___x_3451_, 1, v_n_3447_);
lean_closure_set(v___x_3451_, 2, v_f_3448_);
v_n_3447_ = v_pre_3450_;
v_f_3448_ = v___x_3451_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt(lean_object* v_00_u03b1_3453_, lean_object* v_t_3454_, lean_object* v_n_3455_, lean_object* v_f_3456_){
_start:
{
lean_object* v___x_3457_; 
v___x_3457_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt___redArg(v_t_3454_, v_n_3455_, v_f_3456_);
return v___x_3457_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__2(lean_object* v___f_3458_, lean_object* v_____x_3459_){
_start:
{
lean_object* v___x_3460_; lean_object* v___x_3461_; 
v___x_3460_ = lean_box(0);
v___x_3461_ = lean_apply_2(v___f_3458_, v___x_3460_, v_____x_3459_);
return v___x_3461_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4(lean_object* v_toApplicative_3462_, lean_object* v_children_3463_, lean_object* v_inst_3464_, lean_object* v___f_3465_, lean_object* v_____r_3466_, lean_object* v_s_3467_){
_start:
{
lean_object* v_toPure_3468_; lean_object* v___x_3469_; lean_object* v___x_3470_; lean_object* v___x_3471_; uint8_t v___x_3472_; 
v_toPure_3468_ = lean_ctor_get(v_toApplicative_3462_, 1);
lean_inc(v_toPure_3468_);
lean_dec_ref(v_toApplicative_3462_);
v___x_3469_ = lean_thunk_get_own(v_children_3463_);
v___x_3470_ = lean_unsigned_to_nat(0u);
v___x_3471_ = lean_array_get_size(v___x_3469_);
v___x_3472_ = lean_nat_dec_lt(v___x_3470_, v___x_3471_);
if (v___x_3472_ == 0)
{
lean_object* v___x_3473_; 
lean_dec(v___x_3469_);
lean_dec(v___f_3465_);
lean_dec_ref(v_inst_3464_);
v___x_3473_ = lean_apply_2(v_toPure_3468_, lean_box(0), v_s_3467_);
return v___x_3473_;
}
else
{
size_t v___x_3474_; size_t v___x_3475_; lean_object* v___x_3476_; 
lean_dec(v_toPure_3468_);
v___x_3474_ = ((size_t)0ULL);
v___x_3475_ = lean_usize_of_nat(v___x_3471_);
v___x_3476_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_3464_, v___f_3465_, v___x_3469_, v___x_3474_, v___x_3475_, v_s_3467_);
return v___x_3476_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4___boxed(lean_object* v_toApplicative_3477_, lean_object* v_children_3478_, lean_object* v_inst_3479_, lean_object* v___f_3480_, lean_object* v_____r_3481_, lean_object* v_s_3482_){
_start:
{
lean_object* v_res_3483_; 
v_res_3483_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4(v_toApplicative_3477_, v_children_3478_, v_inst_3479_, v___f_3480_, v_____r_3481_, v_s_3482_);
lean_dec_ref(v_children_3478_);
return v_res_3483_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__1(lean_object* v_toApplicative_3484_, lean_object* v_children_3485_, lean_object* v_inst_3486_, lean_object* v___f_3487_, lean_object* v_____r_3488_, lean_object* v_s_3489_){
_start:
{
lean_object* v_toPure_3490_; lean_object* v___x_3491_; lean_object* v___x_3492_; uint8_t v___x_3493_; 
v_toPure_3490_ = lean_ctor_get(v_toApplicative_3484_, 1);
lean_inc(v_toPure_3490_);
lean_dec_ref(v_toApplicative_3484_);
v___x_3491_ = lean_unsigned_to_nat(0u);
v___x_3492_ = lean_array_get_size(v_children_3485_);
v___x_3493_ = lean_nat_dec_lt(v___x_3491_, v___x_3492_);
if (v___x_3493_ == 0)
{
lean_object* v___x_3494_; 
lean_dec(v___f_3487_);
lean_dec_ref(v_inst_3486_);
lean_dec_ref(v_children_3485_);
v___x_3494_ = lean_apply_2(v_toPure_3490_, lean_box(0), v_s_3489_);
return v___x_3494_;
}
else
{
size_t v___x_3495_; size_t v___x_3496_; lean_object* v___x_3497_; 
lean_dec(v_toPure_3490_);
v___x_3495_ = ((size_t)0ULL);
v___x_3496_ = lean_usize_of_nat(v___x_3492_);
v___x_3497_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_3486_, v___f_3487_, v_children_3485_, v___x_3495_, v___x_3496_, v_s_3489_);
return v___x_3497_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg(lean_object* v_inst_3498_, lean_object* v_t_3499_, lean_object* v_f_3500_, lean_object* v_init_3501_){
_start:
{
switch(lean_ptr_tag(v_t_3499_))
{
case 0:
{
lean_object* v_tree_3502_; lean_object* v___x_3503_; 
v_tree_3502_ = lean_ctor_get(v_t_3499_, 1);
lean_inc_ref(v_tree_3502_);
lean_dec_ref_known(v_t_3499_, 2);
v___x_3503_ = l_Lean_ConstTrie_foldlM___redArg(v_inst_3498_, v_tree_3502_, v_f_3500_, v_init_3501_);
return v___x_3503_;
}
case 1:
{
lean_object* v_toApplicative_3504_; lean_object* v_toBind_3505_; lean_object* v_key_3506_; lean_object* v_entry_x3f_3507_; lean_object* v_children_3508_; lean_object* v___f_3509_; lean_object* v___f_3510_; 
v_toApplicative_3504_ = lean_ctor_get(v_inst_3498_, 0);
lean_inc_ref_n(v_toApplicative_3504_, 2);
v_toBind_3505_ = lean_ctor_get(v_inst_3498_, 1);
v_key_3506_ = lean_ctor_get(v_t_3499_, 0);
lean_inc(v_key_3506_);
v_entry_x3f_3507_ = lean_ctor_get(v_t_3499_, 1);
lean_inc(v_entry_x3f_3507_);
v_children_3508_ = lean_ctor_get(v_t_3499_, 2);
lean_inc_ref_n(v_children_3508_, 2);
lean_dec_ref_known(v_t_3499_, 3);
lean_inc(v_f_3500_);
lean_inc_ref_n(v_inst_3498_, 2);
v___f_3509_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__0), 4, 2);
lean_closure_set(v___f_3509_, 0, v_inst_3498_);
lean_closure_set(v___f_3509_, 1, v_f_3500_);
lean_inc_ref(v___f_3509_);
v___f_3510_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__1), 6, 4);
lean_closure_set(v___f_3510_, 0, v_toApplicative_3504_);
lean_closure_set(v___f_3510_, 1, v_children_3508_);
lean_closure_set(v___f_3510_, 2, v_inst_3498_);
lean_closure_set(v___f_3510_, 3, v___f_3509_);
if (lean_obj_tag(v_entry_x3f_3507_) == 1)
{
lean_object* v_val_3511_; lean_object* v_fst_3512_; lean_object* v___f_3513_; lean_object* v___x_3514_; lean_object* v___x_3515_; 
lean_inc(v_toBind_3505_);
lean_dec_ref(v___f_3509_);
lean_dec_ref(v_children_3508_);
lean_dec_ref(v_toApplicative_3504_);
lean_dec_ref(v_inst_3498_);
v_val_3511_ = lean_ctor_get(v_entry_x3f_3507_, 0);
lean_inc(v_val_3511_);
lean_dec_ref_known(v_entry_x3f_3507_, 1);
v_fst_3512_ = lean_ctor_get(v_val_3511_, 0);
lean_inc(v_fst_3512_);
lean_dec(v_val_3511_);
v___f_3513_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__2), 2, 1);
lean_closure_set(v___f_3513_, 0, v___f_3510_);
v___x_3514_ = lean_apply_3(v_f_3500_, v_init_3501_, v_key_3506_, v_fst_3512_);
v___x_3515_ = lean_apply_4(v_toBind_3505_, lean_box(0), lean_box(0), v___x_3514_, v___f_3513_);
return v___x_3515_;
}
else
{
lean_object* v___x_3516_; lean_object* v___x_3517_; 
lean_dec_ref(v___f_3510_);
lean_dec(v_entry_x3f_3507_);
lean_dec(v_key_3506_);
lean_dec(v_f_3500_);
v___x_3516_ = lean_box(0);
v___x_3517_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__1(v_toApplicative_3504_, v_children_3508_, v_inst_3498_, v___f_3509_, v___x_3516_, v_init_3501_);
return v___x_3517_;
}
}
default: 
{
lean_object* v_toApplicative_3518_; lean_object* v_toBind_3519_; lean_object* v_key_3520_; lean_object* v_entry_x3f_3521_; lean_object* v_children_3522_; lean_object* v___f_3523_; lean_object* v___f_3524_; 
v_toApplicative_3518_ = lean_ctor_get(v_inst_3498_, 0);
lean_inc_ref_n(v_toApplicative_3518_, 2);
v_toBind_3519_ = lean_ctor_get(v_inst_3498_, 1);
v_key_3520_ = lean_ctor_get(v_t_3499_, 0);
lean_inc(v_key_3520_);
v_entry_x3f_3521_ = lean_ctor_get(v_t_3499_, 1);
lean_inc(v_entry_x3f_3521_);
v_children_3522_ = lean_ctor_get(v_t_3499_, 2);
lean_inc_ref_n(v_children_3522_, 2);
lean_dec_ref_known(v_t_3499_, 3);
lean_inc(v_f_3500_);
lean_inc_ref_n(v_inst_3498_, 2);
v___f_3523_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__0), 4, 2);
lean_closure_set(v___f_3523_, 0, v_inst_3498_);
lean_closure_set(v___f_3523_, 1, v_f_3500_);
lean_inc_ref(v___f_3523_);
v___f_3524_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4___boxed), 6, 4);
lean_closure_set(v___f_3524_, 0, v_toApplicative_3518_);
lean_closure_set(v___f_3524_, 1, v_children_3522_);
lean_closure_set(v___f_3524_, 2, v_inst_3498_);
lean_closure_set(v___f_3524_, 3, v___f_3523_);
if (lean_obj_tag(v_entry_x3f_3521_) == 1)
{
lean_object* v_val_3525_; lean_object* v_fst_3526_; lean_object* v___f_3527_; lean_object* v___x_3528_; lean_object* v___x_3529_; 
lean_inc(v_toBind_3519_);
lean_dec_ref(v___f_3523_);
lean_dec_ref(v_children_3522_);
lean_dec_ref(v_toApplicative_3518_);
lean_dec_ref(v_inst_3498_);
v_val_3525_ = lean_ctor_get(v_entry_x3f_3521_, 0);
lean_inc(v_val_3525_);
lean_dec_ref_known(v_entry_x3f_3521_, 1);
v_fst_3526_ = lean_ctor_get(v_val_3525_, 0);
lean_inc(v_fst_3526_);
lean_dec(v_val_3525_);
v___f_3527_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__2), 2, 1);
lean_closure_set(v___f_3527_, 0, v___f_3524_);
v___x_3528_ = lean_apply_3(v_f_3500_, v_init_3501_, v_key_3520_, v_fst_3526_);
v___x_3529_ = lean_apply_4(v_toBind_3519_, lean_box(0), lean_box(0), v___x_3528_, v___f_3527_);
return v___x_3529_;
}
else
{
lean_object* v___x_3530_; lean_object* v___x_3531_; 
lean_dec_ref(v___f_3524_);
lean_dec(v_entry_x3f_3521_);
lean_dec(v_key_3520_);
lean_dec(v_f_3500_);
v___x_3530_ = lean_box(0);
v___x_3531_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4(v_toApplicative_3518_, v_children_3522_, v_inst_3498_, v___f_3523_, v___x_3530_, v_init_3501_);
lean_dec_ref(v_children_3522_);
return v___x_3531_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__0(lean_object* v_inst_3532_, lean_object* v_f_3533_, lean_object* v_s_3534_, lean_object* v_c_3535_){
_start:
{
lean_object* v___x_3536_; 
v___x_3536_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg(v_inst_3532_, v_c_3535_, v_f_3533_, v_s_3534_);
return v___x_3536_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM(lean_object* v_m_3537_, lean_object* v_00_u03b1_3538_, lean_object* v_00_u03c3_3539_, lean_object* v_inst_3540_, lean_object* v_t_3541_, lean_object* v_f_3542_, lean_object* v_init_3543_){
_start:
{
lean_object* v___x_3544_; 
v___x_3544_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg(v_inst_3540_, v_t_3541_, v_f_3542_, v_init_3543_);
return v___x_3544_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg___lam__0(lean_object* v_modIdx_3545_, lean_object* v_f_3546_, lean_object* v_s_3547_, lean_object* v_n_3548_, lean_object* v_v_3549_){
_start:
{
lean_object* v___x_3550_; lean_object* v___x_3551_; 
v___x_3550_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3550_, 0, v_v_3549_);
lean_ctor_set(v___x_3550_, 1, v_modIdx_3545_);
v___x_3551_ = lean_apply_3(v_f_3546_, v_s_3547_, v_n_3548_, v___x_3550_);
return v___x_3551_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg(lean_object* v_inst_3552_, lean_object* v_t_3553_, lean_object* v_f_3554_, lean_object* v_init_3555_){
_start:
{
switch(lean_ptr_tag(v_t_3553_))
{
case 0:
{
lean_object* v_modIdx_3556_; lean_object* v_tree_3557_; lean_object* v___f_3558_; lean_object* v___x_3559_; 
v_modIdx_3556_ = lean_ctor_get(v_t_3553_, 0);
lean_inc(v_modIdx_3556_);
v_tree_3557_ = lean_ctor_get(v_t_3553_, 1);
lean_inc_ref(v_tree_3557_);
lean_dec_ref_known(v_t_3553_, 2);
v___f_3558_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg___lam__0), 5, 2);
lean_closure_set(v___f_3558_, 0, v_modIdx_3556_);
lean_closure_set(v___f_3558_, 1, v_f_3554_);
v___x_3559_ = l_Lean_ConstTrie_foldlM___redArg(v_inst_3552_, v_tree_3557_, v___f_3558_, v_init_3555_);
return v___x_3559_;
}
case 1:
{
lean_object* v_toApplicative_3560_; lean_object* v_toBind_3561_; lean_object* v_key_3562_; lean_object* v_entry_x3f_3563_; lean_object* v_children_3564_; lean_object* v___f_3565_; lean_object* v___f_3566_; 
v_toApplicative_3560_ = lean_ctor_get(v_inst_3552_, 0);
lean_inc_ref_n(v_toApplicative_3560_, 2);
v_toBind_3561_ = lean_ctor_get(v_inst_3552_, 1);
v_key_3562_ = lean_ctor_get(v_t_3553_, 0);
lean_inc(v_key_3562_);
v_entry_x3f_3563_ = lean_ctor_get(v_t_3553_, 1);
lean_inc(v_entry_x3f_3563_);
v_children_3564_ = lean_ctor_get(v_t_3553_, 2);
lean_inc_ref_n(v_children_3564_, 2);
lean_dec_ref_known(v_t_3553_, 3);
lean_inc(v_f_3554_);
lean_inc_ref_n(v_inst_3552_, 2);
v___f_3565_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg___lam__1), 4, 2);
lean_closure_set(v___f_3565_, 0, v_inst_3552_);
lean_closure_set(v___f_3565_, 1, v_f_3554_);
lean_inc_ref(v___f_3565_);
v___f_3566_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__1), 6, 4);
lean_closure_set(v___f_3566_, 0, v_toApplicative_3560_);
lean_closure_set(v___f_3566_, 1, v_children_3564_);
lean_closure_set(v___f_3566_, 2, v_inst_3552_);
lean_closure_set(v___f_3566_, 3, v___f_3565_);
if (lean_obj_tag(v_entry_x3f_3563_) == 1)
{
lean_object* v_val_3567_; lean_object* v___f_3568_; lean_object* v___x_3569_; lean_object* v___x_3570_; 
lean_inc(v_toBind_3561_);
lean_dec_ref(v___f_3565_);
lean_dec_ref(v_children_3564_);
lean_dec_ref(v_toApplicative_3560_);
lean_dec_ref(v_inst_3552_);
v_val_3567_ = lean_ctor_get(v_entry_x3f_3563_, 0);
lean_inc(v_val_3567_);
lean_dec_ref_known(v_entry_x3f_3563_, 1);
v___f_3568_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__2), 2, 1);
lean_closure_set(v___f_3568_, 0, v___f_3566_);
v___x_3569_ = lean_apply_3(v_f_3554_, v_init_3555_, v_key_3562_, v_val_3567_);
v___x_3570_ = lean_apply_4(v_toBind_3561_, lean_box(0), lean_box(0), v___x_3569_, v___f_3568_);
return v___x_3570_;
}
else
{
lean_object* v___x_3571_; lean_object* v___x_3572_; 
lean_dec_ref(v___f_3566_);
lean_dec(v_entry_x3f_3563_);
lean_dec(v_key_3562_);
lean_dec(v_f_3554_);
v___x_3571_ = lean_box(0);
v___x_3572_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__1(v_toApplicative_3560_, v_children_3564_, v_inst_3552_, v___f_3565_, v___x_3571_, v_init_3555_);
return v___x_3572_;
}
}
default: 
{
lean_object* v_toApplicative_3573_; lean_object* v_toBind_3574_; lean_object* v_key_3575_; lean_object* v_entry_x3f_3576_; lean_object* v_children_3577_; lean_object* v___f_3578_; lean_object* v___f_3579_; 
v_toApplicative_3573_ = lean_ctor_get(v_inst_3552_, 0);
lean_inc_ref_n(v_toApplicative_3573_, 2);
v_toBind_3574_ = lean_ctor_get(v_inst_3552_, 1);
v_key_3575_ = lean_ctor_get(v_t_3553_, 0);
lean_inc(v_key_3575_);
v_entry_x3f_3576_ = lean_ctor_get(v_t_3553_, 1);
lean_inc(v_entry_x3f_3576_);
v_children_3577_ = lean_ctor_get(v_t_3553_, 2);
lean_inc_ref_n(v_children_3577_, 2);
lean_dec_ref_known(v_t_3553_, 3);
lean_inc(v_f_3554_);
lean_inc_ref_n(v_inst_3552_, 2);
v___f_3578_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg___lam__1), 4, 2);
lean_closure_set(v___f_3578_, 0, v_inst_3552_);
lean_closure_set(v___f_3578_, 1, v_f_3554_);
lean_inc_ref(v___f_3578_);
v___f_3579_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4___boxed), 6, 4);
lean_closure_set(v___f_3579_, 0, v_toApplicative_3573_);
lean_closure_set(v___f_3579_, 1, v_children_3577_);
lean_closure_set(v___f_3579_, 2, v_inst_3552_);
lean_closure_set(v___f_3579_, 3, v___f_3578_);
if (lean_obj_tag(v_entry_x3f_3576_) == 1)
{
lean_object* v_val_3580_; lean_object* v___f_3581_; lean_object* v___x_3582_; lean_object* v___x_3583_; 
lean_inc(v_toBind_3574_);
lean_dec_ref(v___f_3578_);
lean_dec_ref(v_children_3577_);
lean_dec_ref(v_toApplicative_3573_);
lean_dec_ref(v_inst_3552_);
v_val_3580_ = lean_ctor_get(v_entry_x3f_3576_, 0);
lean_inc(v_val_3580_);
lean_dec_ref_known(v_entry_x3f_3576_, 1);
v___f_3581_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__2), 2, 1);
lean_closure_set(v___f_3581_, 0, v___f_3579_);
v___x_3582_ = lean_apply_3(v_f_3554_, v_init_3555_, v_key_3575_, v_val_3580_);
v___x_3583_ = lean_apply_4(v_toBind_3574_, lean_box(0), lean_box(0), v___x_3582_, v___f_3581_);
return v___x_3583_;
}
else
{
lean_object* v___x_3584_; lean_object* v___x_3585_; 
lean_dec_ref(v___f_3579_);
lean_dec(v_entry_x3f_3576_);
lean_dec(v_key_3575_);
lean_dec(v_f_3554_);
v___x_3584_ = lean_box(0);
v___x_3585_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4(v_toApplicative_3573_, v_children_3577_, v_inst_3552_, v___f_3578_, v___x_3584_, v_init_3555_);
lean_dec_ref(v_children_3577_);
return v___x_3585_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg___lam__1(lean_object* v_inst_3586_, lean_object* v_f_3587_, lean_object* v_s_3588_, lean_object* v_c_3589_){
_start:
{
lean_object* v___x_3590_; 
v___x_3590_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg(v_inst_3586_, v_c_3589_, v_f_3587_, v_s_3588_);
return v___x_3590_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM(lean_object* v_m_3591_, lean_object* v_00_u03b1_3592_, lean_object* v_00_u03c3_3593_, lean_object* v_inst_3594_, lean_object* v_t_3595_, lean_object* v_f_3596_, lean_object* v_init_3597_){
_start:
{
lean_object* v___x_3598_; 
v___x_3598_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg(v_inst_3594_, v_t_3595_, v_f_3596_, v_init_3597_);
return v___x_3598_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_modifyAt___redArg(lean_object* v_t_3599_, lean_object* v_n_3600_, lean_object* v_f_3601_){
_start:
{
lean_object* v_tree_3602_; lean_object* v___x_3604_; uint8_t v_isShared_3605_; uint8_t v_isSharedCheck_3611_; 
v_tree_3602_ = lean_ctor_get(v_t_3599_, 1);
v_isSharedCheck_3611_ = !lean_is_exclusive(v_t_3599_);
if (v_isSharedCheck_3611_ == 0)
{
lean_object* v_unused_3612_; 
v_unused_3612_ = lean_ctor_get(v_t_3599_, 0);
lean_dec(v_unused_3612_);
v___x_3604_ = v_t_3599_;
v_isShared_3605_ = v_isSharedCheck_3611_;
goto v_resetjp_3603_;
}
else
{
lean_inc(v_tree_3602_);
lean_dec(v_t_3599_);
v___x_3604_ = lean_box(0);
v_isShared_3605_ = v_isSharedCheck_3611_;
goto v_resetjp_3603_;
}
v_resetjp_3603_:
{
lean_object* v___x_3606_; lean_object* v___x_3607_; lean_object* v___x_3609_; 
v___x_3606_ = lean_box(0);
v___x_3607_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt___redArg(v_tree_3602_, v_n_3600_, v_f_3601_);
if (v_isShared_3605_ == 0)
{
lean_ctor_set(v___x_3604_, 1, v___x_3607_);
lean_ctor_set(v___x_3604_, 0, v___x_3606_);
v___x_3609_ = v___x_3604_;
goto v_reusejp_3608_;
}
else
{
lean_object* v_reuseFailAlloc_3610_; 
v_reuseFailAlloc_3610_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3610_, 0, v___x_3606_);
lean_ctor_set(v_reuseFailAlloc_3610_, 1, v___x_3607_);
v___x_3609_ = v_reuseFailAlloc_3610_;
goto v_reusejp_3608_;
}
v_reusejp_3608_:
{
return v___x_3609_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_modifyAt(lean_object* v_00_u03b1_3613_, lean_object* v_t_3614_, lean_object* v_n_3615_, lean_object* v_f_3616_){
_start:
{
lean_object* v___x_3617_; 
v___x_3617_ = l_Lean_ImportedConsts_modifyAt___redArg(v_t_3614_, v_n_3615_, v_f_3616_);
return v___x_3617_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___redArg(lean_object* v_inst_3618_, lean_object* v_t_3619_, lean_object* v_f_3620_, lean_object* v_init_3621_){
_start:
{
lean_object* v_tree_3622_; lean_object* v___x_3623_; 
v_tree_3622_ = lean_ctor_get(v_t_3619_, 1);
lean_inc_ref(v_tree_3622_);
lean_dec_ref(v_t_3619_);
v___x_3623_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg(v_inst_3618_, v_tree_3622_, v_f_3620_, v_init_3621_);
return v___x_3623_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM(lean_object* v_m_3624_, lean_object* v_00_u03b1_3625_, lean_object* v_00_u03c3_3626_, lean_object* v_inst_3627_, lean_object* v_t_3628_, lean_object* v_f_3629_, lean_object* v_init_3630_){
_start:
{
lean_object* v___x_3631_; 
v___x_3631_ = l_Lean_ImportedConsts_foldlM___redArg(v_inst_3627_, v_t_3628_, v_f_3629_, v_init_3630_);
return v___x_3631_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___redArg(lean_object* v_t_3632_, lean_object* v_f_3633_, lean_object* v_init_3634_){
_start:
{
switch(lean_ptr_tag(v_t_3632_))
{
case 0:
{
lean_object* v_key_3635_; lean_object* v_val_3636_; lean_object* v___x_3637_; 
v_key_3635_ = lean_ctor_get(v_t_3632_, 0);
lean_inc(v_key_3635_);
v_val_3636_ = lean_ctor_get(v_t_3632_, 1);
lean_inc(v_val_3636_);
lean_dec_ref_known(v_t_3632_, 2);
v___x_3637_ = lean_apply_3(v_f_3633_, v_init_3634_, v_key_3635_, v_val_3636_);
return v___x_3637_;
}
case 1:
{
lean_object* v_children_3638_; lean_object* v___x_3639_; lean_object* v___x_3640_; uint8_t v___x_3641_; 
v_children_3638_ = lean_ctor_get(v_t_3632_, 1);
lean_inc_ref(v_children_3638_);
lean_dec_ref_known(v_t_3632_, 2);
v___x_3639_ = lean_unsigned_to_nat(0u);
v___x_3640_ = lean_array_get_size(v_children_3638_);
v___x_3641_ = lean_nat_dec_lt(v___x_3639_, v___x_3640_);
if (v___x_3641_ == 0)
{
lean_dec_ref(v_children_3638_);
lean_dec(v_f_3633_);
return v_init_3634_;
}
else
{
size_t v___x_3642_; size_t v___x_3643_; lean_object* v___x_3644_; 
v___x_3642_ = ((size_t)0ULL);
v___x_3643_ = lean_usize_of_nat(v___x_3640_);
v___x_3644_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg(v_f_3633_, v_children_3638_, v___x_3642_, v___x_3643_, v_init_3634_);
lean_dec_ref(v_children_3638_);
return v___x_3644_;
}
}
default: 
{
lean_object* v_key_3645_; lean_object* v_val_3646_; lean_object* v_children_3647_; lean_object* v___x_3648_; lean_object* v___x_3649_; lean_object* v___x_3650_; uint8_t v___x_3651_; 
v_key_3645_ = lean_ctor_get(v_t_3632_, 0);
lean_inc(v_key_3645_);
v_val_3646_ = lean_ctor_get(v_t_3632_, 1);
lean_inc(v_val_3646_);
v_children_3647_ = lean_ctor_get(v_t_3632_, 2);
lean_inc_ref(v_children_3647_);
lean_dec_ref_known(v_t_3632_, 3);
lean_inc(v_f_3633_);
v___x_3648_ = lean_apply_3(v_f_3633_, v_init_3634_, v_key_3645_, v_val_3646_);
v___x_3649_ = lean_unsigned_to_nat(0u);
v___x_3650_ = lean_array_get_size(v_children_3647_);
v___x_3651_ = lean_nat_dec_lt(v___x_3649_, v___x_3650_);
if (v___x_3651_ == 0)
{
lean_dec_ref(v_children_3647_);
lean_dec(v_f_3633_);
return v___x_3648_;
}
else
{
size_t v___x_3652_; size_t v___x_3653_; lean_object* v___x_3654_; 
v___x_3652_ = ((size_t)0ULL);
v___x_3653_ = lean_usize_of_nat(v___x_3650_);
v___x_3654_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg(v_f_3633_, v_children_3647_, v___x_3652_, v___x_3653_, v___x_3648_);
lean_dec_ref(v_children_3647_);
return v___x_3654_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_f_3655_, lean_object* v_as_3656_, size_t v_i_3657_, size_t v_stop_3658_, lean_object* v_b_3659_){
_start:
{
uint8_t v___x_3660_; 
v___x_3660_ = lean_usize_dec_eq(v_i_3657_, v_stop_3658_);
if (v___x_3660_ == 0)
{
lean_object* v___x_3661_; lean_object* v___x_3662_; size_t v___x_3663_; size_t v___x_3664_; 
v___x_3661_ = lean_array_uget_borrowed(v_as_3656_, v_i_3657_);
lean_inc(v_f_3655_);
lean_inc(v___x_3661_);
v___x_3662_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___redArg(v___x_3661_, v_f_3655_, v_b_3659_);
v___x_3663_ = ((size_t)1ULL);
v___x_3664_ = lean_usize_add(v_i_3657_, v___x_3663_);
v_i_3657_ = v___x_3664_;
v_b_3659_ = v___x_3662_;
goto _start;
}
else
{
lean_dec(v_f_3655_);
return v_b_3659_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_f_3666_, lean_object* v_as_3667_, lean_object* v_i_3668_, lean_object* v_stop_3669_, lean_object* v_b_3670_){
_start:
{
size_t v_i_boxed_3671_; size_t v_stop_boxed_3672_; lean_object* v_res_3673_; 
v_i_boxed_3671_ = lean_unbox_usize(v_i_3668_);
lean_dec(v_i_3668_);
v_stop_boxed_3672_ = lean_unbox_usize(v_stop_3669_);
lean_dec(v_stop_3669_);
v_res_3673_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg(v_f_3666_, v_as_3667_, v_i_boxed_3671_, v_stop_boxed_3672_, v_b_3670_);
lean_dec_ref(v_as_3667_);
return v_res_3673_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___redArg(lean_object* v_t_3674_, lean_object* v_f_3675_, lean_object* v_init_3676_){
_start:
{
switch(lean_ptr_tag(v_t_3674_))
{
case 0:
{
lean_object* v_tree_3677_; lean_object* v___x_3678_; 
v_tree_3677_ = lean_ctor_get(v_t_3674_, 1);
lean_inc_ref(v_tree_3677_);
lean_dec_ref_known(v_t_3674_, 2);
v___x_3678_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___redArg(v_tree_3677_, v_f_3675_, v_init_3676_);
return v___x_3678_;
}
case 1:
{
lean_object* v_key_3679_; lean_object* v_entry_x3f_3680_; lean_object* v_children_3681_; lean_object* v_s_3683_; 
v_key_3679_ = lean_ctor_get(v_t_3674_, 0);
lean_inc(v_key_3679_);
v_entry_x3f_3680_ = lean_ctor_get(v_t_3674_, 1);
lean_inc(v_entry_x3f_3680_);
v_children_3681_ = lean_ctor_get(v_t_3674_, 2);
lean_inc_ref(v_children_3681_);
lean_dec_ref_known(v_t_3674_, 3);
if (lean_obj_tag(v_entry_x3f_3680_) == 1)
{
lean_object* v_val_3690_; lean_object* v_fst_3691_; lean_object* v___x_3692_; 
v_val_3690_ = lean_ctor_get(v_entry_x3f_3680_, 0);
lean_inc(v_val_3690_);
lean_dec_ref_known(v_entry_x3f_3680_, 1);
v_fst_3691_ = lean_ctor_get(v_val_3690_, 0);
lean_inc(v_fst_3691_);
lean_dec(v_val_3690_);
lean_inc(v_f_3675_);
v___x_3692_ = lean_apply_3(v_f_3675_, v_init_3676_, v_key_3679_, v_fst_3691_);
v_s_3683_ = v___x_3692_;
goto v___jp_3682_;
}
else
{
lean_dec(v_entry_x3f_3680_);
lean_dec(v_key_3679_);
v_s_3683_ = v_init_3676_;
goto v___jp_3682_;
}
v___jp_3682_:
{
lean_object* v___x_3684_; lean_object* v___x_3685_; uint8_t v___x_3686_; 
v___x_3684_ = lean_unsigned_to_nat(0u);
v___x_3685_ = lean_array_get_size(v_children_3681_);
v___x_3686_ = lean_nat_dec_lt(v___x_3684_, v___x_3685_);
if (v___x_3686_ == 0)
{
lean_dec_ref(v_children_3681_);
lean_dec(v_f_3675_);
return v_s_3683_;
}
else
{
size_t v___x_3687_; size_t v___x_3688_; lean_object* v___x_3689_; 
v___x_3687_ = ((size_t)0ULL);
v___x_3688_ = lean_usize_of_nat(v___x_3685_);
v___x_3689_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg(v_f_3675_, v_children_3681_, v___x_3687_, v___x_3688_, v_s_3683_);
lean_dec_ref(v_children_3681_);
return v___x_3689_;
}
}
}
default: 
{
lean_object* v_key_3693_; lean_object* v_entry_x3f_3694_; lean_object* v_children_3695_; lean_object* v_s_3697_; 
v_key_3693_ = lean_ctor_get(v_t_3674_, 0);
lean_inc(v_key_3693_);
v_entry_x3f_3694_ = lean_ctor_get(v_t_3674_, 1);
lean_inc(v_entry_x3f_3694_);
v_children_3695_ = lean_ctor_get(v_t_3674_, 2);
lean_inc_ref(v_children_3695_);
lean_dec_ref_known(v_t_3674_, 3);
if (lean_obj_tag(v_entry_x3f_3694_) == 1)
{
lean_object* v_val_3705_; lean_object* v_fst_3706_; lean_object* v___x_3707_; 
v_val_3705_ = lean_ctor_get(v_entry_x3f_3694_, 0);
lean_inc(v_val_3705_);
lean_dec_ref_known(v_entry_x3f_3694_, 1);
v_fst_3706_ = lean_ctor_get(v_val_3705_, 0);
lean_inc(v_fst_3706_);
lean_dec(v_val_3705_);
lean_inc(v_f_3675_);
v___x_3707_ = lean_apply_3(v_f_3675_, v_init_3676_, v_key_3693_, v_fst_3706_);
v_s_3697_ = v___x_3707_;
goto v___jp_3696_;
}
else
{
lean_dec(v_entry_x3f_3694_);
lean_dec(v_key_3693_);
v_s_3697_ = v_init_3676_;
goto v___jp_3696_;
}
v___jp_3696_:
{
lean_object* v___x_3698_; lean_object* v___x_3699_; lean_object* v___x_3700_; uint8_t v___x_3701_; 
v___x_3698_ = lean_thunk_get_own(v_children_3695_);
lean_dec_ref(v_children_3695_);
v___x_3699_ = lean_unsigned_to_nat(0u);
v___x_3700_ = lean_array_get_size(v___x_3698_);
v___x_3701_ = lean_nat_dec_lt(v___x_3699_, v___x_3700_);
if (v___x_3701_ == 0)
{
lean_dec(v___x_3698_);
lean_dec(v_f_3675_);
return v_s_3697_;
}
else
{
size_t v___x_3702_; size_t v___x_3703_; lean_object* v___x_3704_; 
v___x_3702_ = ((size_t)0ULL);
v___x_3703_ = lean_usize_of_nat(v___x_3700_);
v___x_3704_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg(v_f_3675_, v___x_3698_, v___x_3702_, v___x_3703_, v_s_3697_);
lean_dec(v___x_3698_);
return v___x_3704_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg(lean_object* v_f_3708_, lean_object* v_as_3709_, size_t v_i_3710_, size_t v_stop_3711_, lean_object* v_b_3712_){
_start:
{
uint8_t v___x_3713_; 
v___x_3713_ = lean_usize_dec_eq(v_i_3710_, v_stop_3711_);
if (v___x_3713_ == 0)
{
lean_object* v___x_3714_; lean_object* v___x_3715_; size_t v___x_3716_; size_t v___x_3717_; 
v___x_3714_ = lean_array_uget_borrowed(v_as_3709_, v_i_3710_);
lean_inc(v_f_3708_);
lean_inc(v___x_3714_);
v___x_3715_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___redArg(v___x_3714_, v_f_3708_, v_b_3712_);
v___x_3716_ = ((size_t)1ULL);
v___x_3717_ = lean_usize_add(v_i_3710_, v___x_3716_);
v_i_3710_ = v___x_3717_;
v_b_3712_ = v___x_3715_;
goto _start;
}
else
{
lean_dec(v_f_3708_);
return v_b_3712_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_f_3719_, lean_object* v_as_3720_, lean_object* v_i_3721_, lean_object* v_stop_3722_, lean_object* v_b_3723_){
_start:
{
size_t v_i_boxed_3724_; size_t v_stop_boxed_3725_; lean_object* v_res_3726_; 
v_i_boxed_3724_ = lean_unbox_usize(v_i_3721_);
lean_dec(v_i_3721_);
v_stop_boxed_3725_ = lean_unbox_usize(v_stop_3722_);
lean_dec(v_stop_3722_);
v_res_3726_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg(v_f_3719_, v_as_3720_, v_i_boxed_3724_, v_stop_boxed_3725_, v_b_3723_);
lean_dec_ref(v_as_3720_);
return v_res_3726_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(lean_object* v_t_3727_, lean_object* v_f_3728_, lean_object* v_init_3729_){
_start:
{
lean_object* v_tree_3730_; lean_object* v___x_3731_; 
v_tree_3730_ = lean_ctor_get(v_t_3727_, 1);
lean_inc_ref(v_tree_3730_);
lean_dec_ref(v_t_3727_);
v___x_3731_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___redArg(v_tree_3730_, v_f_3728_, v_init_3729_);
return v___x_3731_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldl___redArg(lean_object* v_t_3732_, lean_object* v_f_3733_, lean_object* v_init_3734_){
_start:
{
lean_object* v___x_3735_; 
v___x_3735_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(v_t_3732_, v_f_3733_, v_init_3734_);
return v___x_3735_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldl(lean_object* v_00_u03b1_3736_, lean_object* v_00_u03c3_3737_, lean_object* v_t_3738_, lean_object* v_f_3739_, lean_object* v_init_3740_){
_start:
{
lean_object* v___x_3741_; 
v___x_3741_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(v_t_3738_, v_f_3739_, v_init_3740_);
return v___x_3741_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0(lean_object* v_00_u03b1_3742_, lean_object* v_00_u03c3_3743_, lean_object* v_t_3744_, lean_object* v_f_3745_, lean_object* v_init_3746_){
_start:
{
lean_object* v___x_3747_; 
v___x_3747_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(v_t_3744_, v_f_3745_, v_init_3746_);
return v___x_3747_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0(lean_object* v_00_u03b1_3748_, lean_object* v_00_u03c3_3749_, lean_object* v_t_3750_, lean_object* v_f_3751_, lean_object* v_init_3752_){
_start:
{
lean_object* v___x_3753_; 
v___x_3753_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___redArg(v_t_3750_, v_f_3751_, v_init_3752_);
return v___x_3753_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_3754_, lean_object* v_00_u03c3_3755_, lean_object* v_t_3756_, lean_object* v_f_3757_, lean_object* v_init_3758_){
_start:
{
lean_object* v___x_3759_; 
v___x_3759_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___redArg(v_t_3756_, v_f_3757_, v_init_3758_);
return v___x_3759_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_3760_, lean_object* v_00_u03c3_3761_, lean_object* v_f_3762_, lean_object* v_as_3763_, size_t v_i_3764_, size_t v_stop_3765_, lean_object* v_b_3766_){
_start:
{
lean_object* v___x_3767_; 
v___x_3767_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg(v_f_3762_, v_as_3763_, v_i_3764_, v_stop_3765_, v_b_3766_);
return v___x_3767_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_3768_, lean_object* v_00_u03c3_3769_, lean_object* v_f_3770_, lean_object* v_as_3771_, lean_object* v_i_3772_, lean_object* v_stop_3773_, lean_object* v_b_3774_){
_start:
{
size_t v_i_boxed_3775_; size_t v_stop_boxed_3776_; lean_object* v_res_3777_; 
v_i_boxed_3775_ = lean_unbox_usize(v_i_3772_);
lean_dec(v_i_3772_);
v_stop_boxed_3776_ = lean_unbox_usize(v_stop_3773_);
lean_dec(v_stop_3773_);
v_res_3777_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2(v_00_u03b1_3768_, v_00_u03c3_3769_, v_f_3770_, v_as_3771_, v_i_boxed_3775_, v_stop_boxed_3776_, v_b_3774_);
lean_dec_ref(v_as_3771_);
return v_res_3777_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_3778_, lean_object* v_00_u03c3_3779_, lean_object* v_f_3780_, lean_object* v_as_3781_, size_t v_i_3782_, size_t v_stop_3783_, lean_object* v_b_3784_){
_start:
{
lean_object* v___x_3785_; 
v___x_3785_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg(v_f_3780_, v_as_3781_, v_i_3782_, v_stop_3783_, v_b_3784_);
return v___x_3785_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_3786_, lean_object* v_00_u03c3_3787_, lean_object* v_f_3788_, lean_object* v_as_3789_, lean_object* v_i_3790_, lean_object* v_stop_3791_, lean_object* v_b_3792_){
_start:
{
size_t v_i_boxed_3793_; size_t v_stop_boxed_3794_; lean_object* v_res_3795_; 
v_i_boxed_3793_ = lean_unbox_usize(v_i_3790_);
lean_dec(v_i_3790_);
v_stop_boxed_3794_ = lean_unbox_usize(v_stop_3791_);
lean_dec(v_stop_3791_);
v_res_3795_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_3786_, v_00_u03c3_3787_, v_f_3788_, v_as_3789_, v_i_boxed_3793_, v_stop_boxed_3794_, v_b_3792_);
lean_dec_ref(v_as_3789_);
return v_res_3795_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlEntriesM___redArg(lean_object* v_inst_3796_, lean_object* v_t_3797_, lean_object* v_f_3798_, lean_object* v_init_3799_){
_start:
{
lean_object* v_tree_3800_; lean_object* v___x_3801_; 
v_tree_3800_ = lean_ctor_get(v_t_3797_, 1);
lean_inc_ref(v_tree_3800_);
lean_dec_ref(v_t_3797_);
v___x_3801_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg(v_inst_3796_, v_tree_3800_, v_f_3798_, v_init_3799_);
return v___x_3801_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlEntriesM(lean_object* v_m_3802_, lean_object* v_00_u03b1_3803_, lean_object* v_00_u03c3_3804_, lean_object* v_inst_3805_, lean_object* v_t_3806_, lean_object* v_f_3807_, lean_object* v_init_3808_){
_start:
{
lean_object* v___x_3809_; 
v___x_3809_ = l_Lean_ImportedConsts_foldlEntriesM___redArg(v_inst_3805_, v_t_3806_, v_f_3807_, v_init_3808_);
return v___x_3809_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___redArg___lam__0(lean_object* v_f_3810_, lean_object* v_x_3811_, lean_object* v_n_3812_, lean_object* v_v_3813_){
_start:
{
lean_object* v___x_3814_; 
v___x_3814_ = lean_apply_2(v_f_3810_, v_n_3812_, v_v_3813_);
return v___x_3814_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___redArg(lean_object* v_inst_3815_, lean_object* v_t_3816_, lean_object* v_f_3817_){
_start:
{
lean_object* v___f_3818_; lean_object* v___x_3819_; lean_object* v___x_3820_; 
v___f_3818_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_forM___redArg___lam__0), 4, 1);
lean_closure_set(v___f_3818_, 0, v_f_3817_);
v___x_3819_ = lean_box(0);
v___x_3820_ = l_Lean_ImportedConsts_foldlM___redArg(v_inst_3815_, v_t_3816_, v___f_3818_, v___x_3819_);
return v___x_3820_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM(lean_object* v_m_3821_, lean_object* v_00_u03b1_3822_, lean_object* v_inst_3823_, lean_object* v_t_3824_, lean_object* v_f_3825_){
_start:
{
lean_object* v___x_3826_; 
v___x_3826_ = l_Lean_ImportedConsts_forM___redArg(v_inst_3823_, v_t_3824_, v_f_3825_);
return v___x_3826_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___lam__0(lean_object* v_n_3827_, lean_object* v_x_3828_, lean_object* v_x_3829_){
_start:
{
lean_object* v___x_3830_; lean_object* v___x_3831_; 
v___x_3830_ = lean_unsigned_to_nat(1u);
v___x_3831_ = lean_nat_add(v_n_3827_, v___x_3830_);
return v___x_3831_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___lam__0___boxed(lean_object* v_n_3832_, lean_object* v_x_3833_, lean_object* v_x_3834_){
_start:
{
lean_object* v_res_3835_; 
v_res_3835_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___lam__0(v_n_3832_, v_x_3833_, v_x_3834_);
lean_dec(v_x_3834_);
lean_dec(v_x_3833_);
lean_dec(v_n_3832_);
return v_res_3835_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___lam__0(lean_object* v_n_3836_, lean_object* v_x_3837_, lean_object* v_x_3838_){
_start:
{
lean_object* v___x_3839_; lean_object* v___x_3840_; 
v___x_3839_ = lean_unsigned_to_nat(1u);
v___x_3840_ = lean_nat_add(v_n_3836_, v___x_3839_);
return v___x_3840_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___lam__0___boxed(lean_object* v_n_3841_, lean_object* v_x_3842_, lean_object* v_x_3843_){
_start:
{
lean_object* v_res_3844_; 
v_res_3844_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___lam__0(v_n_3841_, v_x_3842_, v_x_3843_);
lean_dec(v_x_3843_);
lean_dec(v_x_3842_);
lean_dec(v_n_3841_);
return v_res_3844_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg(lean_object* v_t_3845_, lean_object* v_init_3846_){
_start:
{
switch(lean_ptr_tag(v_t_3845_))
{
case 0:
{
lean_object* v_key_3847_; lean_object* v_val_3848_; lean_object* v___x_3849_; 
v_key_3847_ = lean_ctor_get(v_t_3845_, 0);
v_val_3848_ = lean_ctor_get(v_t_3845_, 1);
v___x_3849_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___lam__0(v_init_3846_, v_key_3847_, v_val_3848_);
lean_dec(v_init_3846_);
return v___x_3849_;
}
case 1:
{
lean_object* v_children_3850_; lean_object* v___x_3851_; lean_object* v___x_3852_; uint8_t v___x_3853_; 
v_children_3850_ = lean_ctor_get(v_t_3845_, 1);
v___x_3851_ = lean_unsigned_to_nat(0u);
v___x_3852_ = lean_array_get_size(v_children_3850_);
v___x_3853_ = lean_nat_dec_lt(v___x_3851_, v___x_3852_);
if (v___x_3853_ == 0)
{
return v_init_3846_;
}
else
{
size_t v___x_3854_; size_t v___x_3855_; lean_object* v___x_3856_; 
v___x_3854_ = ((size_t)0ULL);
v___x_3855_ = lean_usize_of_nat(v___x_3852_);
v___x_3856_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg(v_children_3850_, v___x_3854_, v___x_3855_, v_init_3846_);
return v___x_3856_;
}
}
default: 
{
lean_object* v_key_3857_; lean_object* v_val_3858_; lean_object* v_children_3859_; lean_object* v___x_3860_; lean_object* v___x_3861_; lean_object* v___x_3862_; uint8_t v___x_3863_; 
v_key_3857_ = lean_ctor_get(v_t_3845_, 0);
v_val_3858_ = lean_ctor_get(v_t_3845_, 1);
v_children_3859_ = lean_ctor_get(v_t_3845_, 2);
v___x_3860_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___lam__0(v_init_3846_, v_key_3857_, v_val_3858_);
lean_dec(v_init_3846_);
v___x_3861_ = lean_unsigned_to_nat(0u);
v___x_3862_ = lean_array_get_size(v_children_3859_);
v___x_3863_ = lean_nat_dec_lt(v___x_3861_, v___x_3862_);
if (v___x_3863_ == 0)
{
return v___x_3860_;
}
else
{
size_t v___x_3864_; size_t v___x_3865_; lean_object* v___x_3866_; 
v___x_3864_ = ((size_t)0ULL);
v___x_3865_ = lean_usize_of_nat(v___x_3862_);
v___x_3866_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg(v_children_3859_, v___x_3864_, v___x_3865_, v___x_3860_);
return v___x_3866_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_as_3867_, size_t v_i_3868_, size_t v_stop_3869_, lean_object* v_b_3870_){
_start:
{
uint8_t v___x_3871_; 
v___x_3871_ = lean_usize_dec_eq(v_i_3868_, v_stop_3869_);
if (v___x_3871_ == 0)
{
lean_object* v___x_3872_; lean_object* v___x_3873_; size_t v___x_3874_; size_t v___x_3875_; 
v___x_3872_ = lean_array_uget_borrowed(v_as_3867_, v_i_3868_);
v___x_3873_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg(v___x_3872_, v_b_3870_);
v___x_3874_ = ((size_t)1ULL);
v___x_3875_ = lean_usize_add(v_i_3868_, v___x_3874_);
v_i_3868_ = v___x_3875_;
v_b_3870_ = v___x_3873_;
goto _start;
}
else
{
return v_b_3870_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_as_3877_, lean_object* v_i_3878_, lean_object* v_stop_3879_, lean_object* v_b_3880_){
_start:
{
size_t v_i_boxed_3881_; size_t v_stop_boxed_3882_; lean_object* v_res_3883_; 
v_i_boxed_3881_ = lean_unbox_usize(v_i_3878_);
lean_dec(v_i_3878_);
v_stop_boxed_3882_ = lean_unbox_usize(v_stop_3879_);
lean_dec(v_stop_3879_);
v_res_3883_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg(v_as_3877_, v_i_boxed_3881_, v_stop_boxed_3882_, v_b_3880_);
lean_dec_ref(v_as_3877_);
return v_res_3883_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_t_3884_, lean_object* v_init_3885_){
_start:
{
lean_object* v_res_3886_; 
v_res_3886_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg(v_t_3884_, v_init_3885_);
lean_dec_ref(v_t_3884_);
return v_res_3886_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg(lean_object* v_t_3887_, lean_object* v_init_3888_){
_start:
{
switch(lean_ptr_tag(v_t_3887_))
{
case 0:
{
lean_object* v_tree_3889_; lean_object* v___x_3890_; 
v_tree_3889_ = lean_ctor_get(v_t_3887_, 1);
v___x_3890_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg(v_tree_3889_, v_init_3888_);
return v___x_3890_;
}
case 1:
{
lean_object* v_key_3891_; lean_object* v_entry_x3f_3892_; lean_object* v_children_3893_; lean_object* v_s_3895_; 
v_key_3891_ = lean_ctor_get(v_t_3887_, 0);
v_entry_x3f_3892_ = lean_ctor_get(v_t_3887_, 1);
v_children_3893_ = lean_ctor_get(v_t_3887_, 2);
if (lean_obj_tag(v_entry_x3f_3892_) == 1)
{
lean_object* v_val_3902_; lean_object* v_fst_3903_; lean_object* v___x_3904_; 
v_val_3902_ = lean_ctor_get(v_entry_x3f_3892_, 0);
v_fst_3903_ = lean_ctor_get(v_val_3902_, 0);
v___x_3904_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___lam__0(v_init_3888_, v_key_3891_, v_fst_3903_);
lean_dec(v_init_3888_);
v_s_3895_ = v___x_3904_;
goto v___jp_3894_;
}
else
{
v_s_3895_ = v_init_3888_;
goto v___jp_3894_;
}
v___jp_3894_:
{
lean_object* v___x_3896_; lean_object* v___x_3897_; uint8_t v___x_3898_; 
v___x_3896_ = lean_unsigned_to_nat(0u);
v___x_3897_ = lean_array_get_size(v_children_3893_);
v___x_3898_ = lean_nat_dec_lt(v___x_3896_, v___x_3897_);
if (v___x_3898_ == 0)
{
return v_s_3895_;
}
else
{
size_t v___x_3899_; size_t v___x_3900_; lean_object* v___x_3901_; 
v___x_3899_ = ((size_t)0ULL);
v___x_3900_ = lean_usize_of_nat(v___x_3897_);
v___x_3901_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg(v_children_3893_, v___x_3899_, v___x_3900_, v_s_3895_);
return v___x_3901_;
}
}
}
default: 
{
lean_object* v_key_3905_; lean_object* v_entry_x3f_3906_; lean_object* v_children_3907_; lean_object* v_s_3909_; 
v_key_3905_ = lean_ctor_get(v_t_3887_, 0);
v_entry_x3f_3906_ = lean_ctor_get(v_t_3887_, 1);
v_children_3907_ = lean_ctor_get(v_t_3887_, 2);
if (lean_obj_tag(v_entry_x3f_3906_) == 1)
{
lean_object* v_val_3917_; lean_object* v_fst_3918_; lean_object* v___x_3919_; 
v_val_3917_ = lean_ctor_get(v_entry_x3f_3906_, 0);
v_fst_3918_ = lean_ctor_get(v_val_3917_, 0);
v___x_3919_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___lam__0(v_init_3888_, v_key_3905_, v_fst_3918_);
lean_dec(v_init_3888_);
v_s_3909_ = v___x_3919_;
goto v___jp_3908_;
}
else
{
v_s_3909_ = v_init_3888_;
goto v___jp_3908_;
}
v___jp_3908_:
{
lean_object* v___x_3910_; lean_object* v___x_3911_; lean_object* v___x_3912_; uint8_t v___x_3913_; 
v___x_3910_ = lean_thunk_get_own(v_children_3907_);
v___x_3911_ = lean_unsigned_to_nat(0u);
v___x_3912_ = lean_array_get_size(v___x_3910_);
v___x_3913_ = lean_nat_dec_lt(v___x_3911_, v___x_3912_);
if (v___x_3913_ == 0)
{
lean_dec(v___x_3910_);
return v_s_3909_;
}
else
{
size_t v___x_3914_; size_t v___x_3915_; lean_object* v___x_3916_; 
v___x_3914_ = ((size_t)0ULL);
v___x_3915_ = lean_usize_of_nat(v___x_3912_);
v___x_3916_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg(v___x_3910_, v___x_3914_, v___x_3915_, v_s_3909_);
lean_dec(v___x_3910_);
return v___x_3916_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg(lean_object* v_as_3920_, size_t v_i_3921_, size_t v_stop_3922_, lean_object* v_b_3923_){
_start:
{
uint8_t v___x_3924_; 
v___x_3924_ = lean_usize_dec_eq(v_i_3921_, v_stop_3922_);
if (v___x_3924_ == 0)
{
lean_object* v___x_3925_; lean_object* v___x_3926_; size_t v___x_3927_; size_t v___x_3928_; 
v___x_3925_ = lean_array_uget_borrowed(v_as_3920_, v_i_3921_);
v___x_3926_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg(v___x_3925_, v_b_3923_);
v___x_3927_ = ((size_t)1ULL);
v___x_3928_ = lean_usize_add(v_i_3921_, v___x_3927_);
v_i_3921_ = v___x_3928_;
v_b_3923_ = v___x_3926_;
goto _start;
}
else
{
return v_b_3923_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_as_3930_, lean_object* v_i_3931_, lean_object* v_stop_3932_, lean_object* v_b_3933_){
_start:
{
size_t v_i_boxed_3934_; size_t v_stop_boxed_3935_; lean_object* v_res_3936_; 
v_i_boxed_3934_ = lean_unbox_usize(v_i_3931_);
lean_dec(v_i_3931_);
v_stop_boxed_3935_ = lean_unbox_usize(v_stop_3932_);
lean_dec(v_stop_3932_);
v_res_3936_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg(v_as_3930_, v_i_boxed_3934_, v_stop_boxed_3935_, v_b_3933_);
lean_dec_ref(v_as_3930_);
return v_res_3936_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___boxed(lean_object* v_t_3937_, lean_object* v_init_3938_){
_start:
{
lean_object* v_res_3939_; 
v_res_3939_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg(v_t_3937_, v_init_3938_);
lean_dec_ref(v_t_3937_);
return v_res_3939_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___redArg(lean_object* v_t_3940_, lean_object* v_init_3941_){
_start:
{
lean_object* v_tree_3942_; lean_object* v___x_3943_; 
v_tree_3942_ = lean_ctor_get(v_t_3940_, 1);
v___x_3943_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg(v_tree_3942_, v_init_3941_);
return v___x_3943_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___redArg___boxed(lean_object* v_t_3944_, lean_object* v_init_3945_){
_start:
{
lean_object* v_res_3946_; 
v_res_3946_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___redArg(v_t_3944_, v_init_3945_);
lean_dec_ref(v_t_3944_);
return v_res_3946_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_size___redArg(lean_object* v_t_3947_){
_start:
{
lean_object* v___x_3948_; lean_object* v___x_3949_; 
v___x_3948_ = lean_unsigned_to_nat(0u);
v___x_3949_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___redArg(v_t_3947_, v___x_3948_);
return v___x_3949_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_size___redArg___boxed(lean_object* v_t_3950_){
_start:
{
lean_object* v_res_3951_; 
v_res_3951_ = l_Lean_ImportedConsts_size___redArg(v_t_3950_);
lean_dec_ref(v_t_3950_);
return v_res_3951_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_size(lean_object* v_00_u03b1_3952_, lean_object* v_t_3953_){
_start:
{
lean_object* v___x_3954_; 
v___x_3954_ = l_Lean_ImportedConsts_size___redArg(v_t_3953_);
return v___x_3954_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_size___boxed(lean_object* v_00_u03b1_3955_, lean_object* v_t_3956_){
_start:
{
lean_object* v_res_3957_; 
v_res_3957_ = l_Lean_ImportedConsts_size(v_00_u03b1_3955_, v_t_3956_);
lean_dec_ref(v_t_3956_);
return v_res_3957_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0(lean_object* v_00_u03b1_3958_, lean_object* v_t_3959_, lean_object* v_init_3960_){
_start:
{
lean_object* v___x_3961_; 
v___x_3961_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___redArg(v_t_3959_, v_init_3960_);
return v___x_3961_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___boxed(lean_object* v_00_u03b1_3962_, lean_object* v_t_3963_, lean_object* v_init_3964_){
_start:
{
lean_object* v_res_3965_; 
v_res_3965_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0(v_00_u03b1_3962_, v_t_3963_, v_init_3964_);
lean_dec_ref(v_t_3963_);
return v_res_3965_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0(lean_object* v_00_u03b1_3966_, lean_object* v_t_3967_, lean_object* v_init_3968_){
_start:
{
lean_object* v___x_3969_; 
v___x_3969_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg(v_t_3967_, v_init_3968_);
return v___x_3969_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___boxed(lean_object* v_00_u03b1_3970_, lean_object* v_t_3971_, lean_object* v_init_3972_){
_start:
{
lean_object* v_res_3973_; 
v_res_3973_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0(v_00_u03b1_3970_, v_t_3971_, v_init_3972_);
lean_dec_ref(v_t_3971_);
return v_res_3973_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_3974_, lean_object* v_t_3975_, lean_object* v_init_3976_){
_start:
{
lean_object* v___x_3977_; 
v___x_3977_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg(v_t_3975_, v_init_3976_);
return v___x_3977_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_3978_, lean_object* v_t_3979_, lean_object* v_init_3980_){
_start:
{
lean_object* v_res_3981_; 
v_res_3981_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1(v_00_u03b1_3978_, v_t_3979_, v_init_3980_);
lean_dec_ref(v_t_3979_);
return v_res_3981_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_3982_, lean_object* v_as_3983_, size_t v_i_3984_, size_t v_stop_3985_, lean_object* v_b_3986_){
_start:
{
lean_object* v___x_3987_; 
v___x_3987_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg(v_as_3983_, v_i_3984_, v_stop_3985_, v_b_3986_);
return v___x_3987_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_3988_, lean_object* v_as_3989_, lean_object* v_i_3990_, lean_object* v_stop_3991_, lean_object* v_b_3992_){
_start:
{
size_t v_i_boxed_3993_; size_t v_stop_boxed_3994_; lean_object* v_res_3995_; 
v_i_boxed_3993_ = lean_unbox_usize(v_i_3990_);
lean_dec(v_i_3990_);
v_stop_boxed_3994_ = lean_unbox_usize(v_stop_3991_);
lean_dec(v_stop_3991_);
v_res_3995_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2(v_00_u03b1_3988_, v_as_3989_, v_i_boxed_3993_, v_stop_boxed_3994_, v_b_3992_);
lean_dec_ref(v_as_3989_);
return v_res_3995_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_3996_, lean_object* v_as_3997_, size_t v_i_3998_, size_t v_stop_3999_, lean_object* v_b_4000_){
_start:
{
lean_object* v___x_4001_; 
v___x_4001_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg(v_as_3997_, v_i_3998_, v_stop_3999_, v_b_4000_);
return v___x_4001_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_4002_, lean_object* v_as_4003_, lean_object* v_i_4004_, lean_object* v_stop_4005_, lean_object* v_b_4006_){
_start:
{
size_t v_i_boxed_4007_; size_t v_stop_boxed_4008_; lean_object* v_res_4009_; 
v_i_boxed_4007_ = lean_unbox_usize(v_i_4004_);
lean_dec(v_i_4004_);
v_stop_boxed_4008_ = lean_unbox_usize(v_stop_4005_);
lean_dec(v_stop_4005_);
v_res_4009_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_4002_, v_as_4003_, v_i_boxed_4007_, v_stop_boxed_4008_, v_b_4006_);
lean_dec_ref(v_as_4003_);
return v_res_4009_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_fold___redArg(lean_object* v_t_4010_, lean_object* v_f_4011_, lean_object* v_init_4012_){
_start:
{
lean_object* v___x_4013_; 
v___x_4013_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(v_t_4010_, v_f_4011_, v_init_4012_);
return v___x_4013_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_fold(lean_object* v_00_u03b1_4014_, lean_object* v_00_u03c3_4015_, lean_object* v_t_4016_, lean_object* v_f_4017_, lean_object* v_init_4018_){
_start:
{
lean_object* v___x_4019_; 
v___x_4019_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(v_t_4016_, v_f_4017_, v_init_4018_);
return v___x_4019_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldM___redArg(lean_object* v_inst_4020_, lean_object* v_t_4021_, lean_object* v_f_4022_, lean_object* v_init_4023_){
_start:
{
lean_object* v___x_4024_; 
v___x_4024_ = l_Lean_ImportedConsts_foldlM___redArg(v_inst_4020_, v_t_4021_, v_f_4022_, v_init_4023_);
return v___x_4024_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldM(lean_object* v_m_4025_, lean_object* v_00_u03b1_4026_, lean_object* v_00_u03c3_4027_, lean_object* v_inst_4028_, lean_object* v_t_4029_, lean_object* v_f_4030_, lean_object* v_init_4031_){
_start:
{
lean_object* v___x_4032_; 
v___x_4032_ = l_Lean_ImportedConsts_foldlM___redArg(v_inst_4028_, v_t_4029_, v_f_4030_, v_init_4031_);
return v___x_4032_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg___lam__0(lean_object* v_l_4033_, lean_object* v_n_4034_, lean_object* v_v_4035_){
_start:
{
lean_object* v___x_4036_; lean_object* v___x_4037_; 
v___x_4036_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4036_, 0, v_n_4034_);
lean_ctor_set(v___x_4036_, 1, v_v_4035_);
v___x_4037_ = lean_array_push(v_l_4033_, v___x_4036_);
return v___x_4037_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg___lam__0(lean_object* v_l_4038_, lean_object* v_n_4039_, lean_object* v_v_4040_){
_start:
{
lean_object* v___x_4041_; lean_object* v___x_4042_; 
v___x_4041_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4041_, 0, v_n_4039_);
lean_ctor_set(v___x_4041_, 1, v_v_4040_);
v___x_4042_ = lean_array_push(v_l_4038_, v___x_4041_);
return v___x_4042_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg(lean_object* v_t_4043_, lean_object* v_init_4044_){
_start:
{
switch(lean_ptr_tag(v_t_4043_))
{
case 0:
{
lean_object* v_key_4045_; lean_object* v_val_4046_; lean_object* v___x_4047_; 
v_key_4045_ = lean_ctor_get(v_t_4043_, 0);
lean_inc(v_key_4045_);
v_val_4046_ = lean_ctor_get(v_t_4043_, 1);
lean_inc(v_val_4046_);
lean_dec_ref_known(v_t_4043_, 2);
v___x_4047_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg___lam__0(v_init_4044_, v_key_4045_, v_val_4046_);
return v___x_4047_;
}
case 1:
{
lean_object* v_children_4048_; lean_object* v___x_4049_; lean_object* v___x_4050_; uint8_t v___x_4051_; 
v_children_4048_ = lean_ctor_get(v_t_4043_, 1);
lean_inc_ref(v_children_4048_);
lean_dec_ref_known(v_t_4043_, 2);
v___x_4049_ = lean_unsigned_to_nat(0u);
v___x_4050_ = lean_array_get_size(v_children_4048_);
v___x_4051_ = lean_nat_dec_lt(v___x_4049_, v___x_4050_);
if (v___x_4051_ == 0)
{
lean_dec_ref(v_children_4048_);
return v_init_4044_;
}
else
{
size_t v___x_4052_; size_t v___x_4053_; lean_object* v___x_4054_; 
v___x_4052_ = ((size_t)0ULL);
v___x_4053_ = lean_usize_of_nat(v___x_4050_);
v___x_4054_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg(v_children_4048_, v___x_4052_, v___x_4053_, v_init_4044_);
lean_dec_ref(v_children_4048_);
return v___x_4054_;
}
}
default: 
{
lean_object* v_key_4055_; lean_object* v_val_4056_; lean_object* v_children_4057_; lean_object* v___x_4058_; lean_object* v___x_4059_; lean_object* v___x_4060_; uint8_t v___x_4061_; 
v_key_4055_ = lean_ctor_get(v_t_4043_, 0);
lean_inc(v_key_4055_);
v_val_4056_ = lean_ctor_get(v_t_4043_, 1);
lean_inc(v_val_4056_);
v_children_4057_ = lean_ctor_get(v_t_4043_, 2);
lean_inc_ref(v_children_4057_);
lean_dec_ref_known(v_t_4043_, 3);
v___x_4058_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg___lam__0(v_init_4044_, v_key_4055_, v_val_4056_);
v___x_4059_ = lean_unsigned_to_nat(0u);
v___x_4060_ = lean_array_get_size(v_children_4057_);
v___x_4061_ = lean_nat_dec_lt(v___x_4059_, v___x_4060_);
if (v___x_4061_ == 0)
{
lean_dec_ref(v_children_4057_);
return v___x_4058_;
}
else
{
size_t v___x_4062_; size_t v___x_4063_; lean_object* v___x_4064_; 
v___x_4062_ = ((size_t)0ULL);
v___x_4063_ = lean_usize_of_nat(v___x_4060_);
v___x_4064_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg(v_children_4057_, v___x_4062_, v___x_4063_, v___x_4058_);
lean_dec_ref(v_children_4057_);
return v___x_4064_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_as_4065_, size_t v_i_4066_, size_t v_stop_4067_, lean_object* v_b_4068_){
_start:
{
uint8_t v___x_4069_; 
v___x_4069_ = lean_usize_dec_eq(v_i_4066_, v_stop_4067_);
if (v___x_4069_ == 0)
{
lean_object* v___x_4070_; lean_object* v___x_4071_; size_t v___x_4072_; size_t v___x_4073_; 
v___x_4070_ = lean_array_uget_borrowed(v_as_4065_, v_i_4066_);
lean_inc(v___x_4070_);
v___x_4071_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg(v___x_4070_, v_b_4068_);
v___x_4072_ = ((size_t)1ULL);
v___x_4073_ = lean_usize_add(v_i_4066_, v___x_4072_);
v_i_4066_ = v___x_4073_;
v_b_4068_ = v___x_4071_;
goto _start;
}
else
{
return v_b_4068_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_as_4075_, lean_object* v_i_4076_, lean_object* v_stop_4077_, lean_object* v_b_4078_){
_start:
{
size_t v_i_boxed_4079_; size_t v_stop_boxed_4080_; lean_object* v_res_4081_; 
v_i_boxed_4079_ = lean_unbox_usize(v_i_4076_);
lean_dec(v_i_4076_);
v_stop_boxed_4080_ = lean_unbox_usize(v_stop_4077_);
lean_dec(v_stop_4077_);
v_res_4081_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg(v_as_4075_, v_i_boxed_4079_, v_stop_boxed_4080_, v_b_4078_);
lean_dec_ref(v_as_4075_);
return v_res_4081_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg(lean_object* v_t_4082_, lean_object* v_init_4083_){
_start:
{
switch(lean_ptr_tag(v_t_4082_))
{
case 0:
{
lean_object* v_tree_4084_; lean_object* v___x_4085_; 
v_tree_4084_ = lean_ctor_get(v_t_4082_, 1);
lean_inc_ref(v_tree_4084_);
lean_dec_ref_known(v_t_4082_, 2);
v___x_4085_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg(v_tree_4084_, v_init_4083_);
return v___x_4085_;
}
case 1:
{
lean_object* v_key_4086_; lean_object* v_entry_x3f_4087_; lean_object* v_children_4088_; lean_object* v_s_4090_; 
v_key_4086_ = lean_ctor_get(v_t_4082_, 0);
lean_inc(v_key_4086_);
v_entry_x3f_4087_ = lean_ctor_get(v_t_4082_, 1);
lean_inc(v_entry_x3f_4087_);
v_children_4088_ = lean_ctor_get(v_t_4082_, 2);
lean_inc_ref(v_children_4088_);
lean_dec_ref_known(v_t_4082_, 3);
if (lean_obj_tag(v_entry_x3f_4087_) == 1)
{
lean_object* v_val_4097_; lean_object* v_fst_4098_; lean_object* v___x_4099_; 
v_val_4097_ = lean_ctor_get(v_entry_x3f_4087_, 0);
lean_inc(v_val_4097_);
lean_dec_ref_known(v_entry_x3f_4087_, 1);
v_fst_4098_ = lean_ctor_get(v_val_4097_, 0);
lean_inc(v_fst_4098_);
lean_dec(v_val_4097_);
v___x_4099_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg___lam__0(v_init_4083_, v_key_4086_, v_fst_4098_);
v_s_4090_ = v___x_4099_;
goto v___jp_4089_;
}
else
{
lean_dec(v_entry_x3f_4087_);
lean_dec(v_key_4086_);
v_s_4090_ = v_init_4083_;
goto v___jp_4089_;
}
v___jp_4089_:
{
lean_object* v___x_4091_; lean_object* v___x_4092_; uint8_t v___x_4093_; 
v___x_4091_ = lean_unsigned_to_nat(0u);
v___x_4092_ = lean_array_get_size(v_children_4088_);
v___x_4093_ = lean_nat_dec_lt(v___x_4091_, v___x_4092_);
if (v___x_4093_ == 0)
{
lean_dec_ref(v_children_4088_);
return v_s_4090_;
}
else
{
size_t v___x_4094_; size_t v___x_4095_; lean_object* v___x_4096_; 
v___x_4094_ = ((size_t)0ULL);
v___x_4095_ = lean_usize_of_nat(v___x_4092_);
v___x_4096_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg(v_children_4088_, v___x_4094_, v___x_4095_, v_s_4090_);
lean_dec_ref(v_children_4088_);
return v___x_4096_;
}
}
}
default: 
{
lean_object* v_key_4100_; lean_object* v_entry_x3f_4101_; lean_object* v_children_4102_; lean_object* v_s_4104_; 
v_key_4100_ = lean_ctor_get(v_t_4082_, 0);
lean_inc(v_key_4100_);
v_entry_x3f_4101_ = lean_ctor_get(v_t_4082_, 1);
lean_inc(v_entry_x3f_4101_);
v_children_4102_ = lean_ctor_get(v_t_4082_, 2);
lean_inc_ref(v_children_4102_);
lean_dec_ref_known(v_t_4082_, 3);
if (lean_obj_tag(v_entry_x3f_4101_) == 1)
{
lean_object* v_val_4112_; lean_object* v_fst_4113_; lean_object* v___x_4114_; 
v_val_4112_ = lean_ctor_get(v_entry_x3f_4101_, 0);
lean_inc(v_val_4112_);
lean_dec_ref_known(v_entry_x3f_4101_, 1);
v_fst_4113_ = lean_ctor_get(v_val_4112_, 0);
lean_inc(v_fst_4113_);
lean_dec(v_val_4112_);
v___x_4114_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg___lam__0(v_init_4083_, v_key_4100_, v_fst_4113_);
v_s_4104_ = v___x_4114_;
goto v___jp_4103_;
}
else
{
lean_dec(v_entry_x3f_4101_);
lean_dec(v_key_4100_);
v_s_4104_ = v_init_4083_;
goto v___jp_4103_;
}
v___jp_4103_:
{
lean_object* v___x_4105_; lean_object* v___x_4106_; lean_object* v___x_4107_; uint8_t v___x_4108_; 
v___x_4105_ = lean_thunk_get_own(v_children_4102_);
lean_dec_ref(v_children_4102_);
v___x_4106_ = lean_unsigned_to_nat(0u);
v___x_4107_ = lean_array_get_size(v___x_4105_);
v___x_4108_ = lean_nat_dec_lt(v___x_4106_, v___x_4107_);
if (v___x_4108_ == 0)
{
lean_dec(v___x_4105_);
return v_s_4104_;
}
else
{
size_t v___x_4109_; size_t v___x_4110_; lean_object* v___x_4111_; 
v___x_4109_ = ((size_t)0ULL);
v___x_4110_ = lean_usize_of_nat(v___x_4107_);
v___x_4111_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg(v___x_4105_, v___x_4109_, v___x_4110_, v_s_4104_);
lean_dec(v___x_4105_);
return v___x_4111_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg(lean_object* v_as_4115_, size_t v_i_4116_, size_t v_stop_4117_, lean_object* v_b_4118_){
_start:
{
uint8_t v___x_4119_; 
v___x_4119_ = lean_usize_dec_eq(v_i_4116_, v_stop_4117_);
if (v___x_4119_ == 0)
{
lean_object* v___x_4120_; lean_object* v___x_4121_; size_t v___x_4122_; size_t v___x_4123_; 
v___x_4120_ = lean_array_uget_borrowed(v_as_4115_, v_i_4116_);
lean_inc(v___x_4120_);
v___x_4121_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg(v___x_4120_, v_b_4118_);
v___x_4122_ = ((size_t)1ULL);
v___x_4123_ = lean_usize_add(v_i_4116_, v___x_4122_);
v_i_4116_ = v___x_4123_;
v_b_4118_ = v___x_4121_;
goto _start;
}
else
{
return v_b_4118_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_as_4125_, lean_object* v_i_4126_, lean_object* v_stop_4127_, lean_object* v_b_4128_){
_start:
{
size_t v_i_boxed_4129_; size_t v_stop_boxed_4130_; lean_object* v_res_4131_; 
v_i_boxed_4129_ = lean_unbox_usize(v_i_4126_);
lean_dec(v_i_4126_);
v_stop_boxed_4130_ = lean_unbox_usize(v_stop_4127_);
lean_dec(v_stop_4127_);
v_res_4131_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg(v_as_4125_, v_i_boxed_4129_, v_stop_boxed_4130_, v_b_4128_);
lean_dec_ref(v_as_4125_);
return v_res_4131_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0___redArg(lean_object* v_t_4132_, lean_object* v_init_4133_){
_start:
{
lean_object* v_tree_4134_; lean_object* v___x_4135_; 
v_tree_4134_ = lean_ctor_get(v_t_4132_, 1);
lean_inc_ref(v_tree_4134_);
lean_dec_ref(v_t_4132_);
v___x_4135_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg(v_tree_4134_, v_init_4133_);
return v___x_4135_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_toArray___redArg(lean_object* v_t_4138_){
_start:
{
lean_object* v___x_4139_; lean_object* v___x_4140_; 
v___x_4139_ = ((lean_object*)(l_Lean_ImportedConsts_toArray___redArg___closed__0));
v___x_4140_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0___redArg(v_t_4138_, v___x_4139_);
return v___x_4140_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_toArray(lean_object* v_00_u03b1_4141_, lean_object* v_t_4142_){
_start:
{
lean_object* v___x_4143_; 
v___x_4143_ = l_Lean_ImportedConsts_toArray___redArg(v_t_4142_);
return v___x_4143_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0(lean_object* v_00_u03b1_4144_, lean_object* v_t_4145_, lean_object* v_init_4146_){
_start:
{
lean_object* v___x_4147_; 
v___x_4147_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0___redArg(v_t_4145_, v_init_4146_);
return v___x_4147_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0(lean_object* v_00_u03b1_4148_, lean_object* v_t_4149_, lean_object* v_init_4150_){
_start:
{
lean_object* v___x_4151_; 
v___x_4151_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg(v_t_4149_, v_init_4150_);
return v___x_4151_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_4152_, lean_object* v_t_4153_, lean_object* v_init_4154_){
_start:
{
lean_object* v___x_4155_; 
v___x_4155_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg(v_t_4153_, v_init_4154_);
return v___x_4155_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_4156_, lean_object* v_as_4157_, size_t v_i_4158_, size_t v_stop_4159_, lean_object* v_b_4160_){
_start:
{
lean_object* v___x_4161_; 
v___x_4161_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg(v_as_4157_, v_i_4158_, v_stop_4159_, v_b_4160_);
return v___x_4161_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_4162_, lean_object* v_as_4163_, lean_object* v_i_4164_, lean_object* v_stop_4165_, lean_object* v_b_4166_){
_start:
{
size_t v_i_boxed_4167_; size_t v_stop_boxed_4168_; lean_object* v_res_4169_; 
v_i_boxed_4167_ = lean_unbox_usize(v_i_4164_);
lean_dec(v_i_4164_);
v_stop_boxed_4168_ = lean_unbox_usize(v_stop_4165_);
lean_dec(v_stop_4165_);
v_res_4169_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2(v_00_u03b1_4162_, v_as_4163_, v_i_boxed_4167_, v_stop_boxed_4168_, v_b_4166_);
lean_dec_ref(v_as_4163_);
return v_res_4169_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_4170_, lean_object* v_as_4171_, size_t v_i_4172_, size_t v_stop_4173_, lean_object* v_b_4174_){
_start:
{
lean_object* v___x_4175_; 
v___x_4175_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg(v_as_4171_, v_i_4172_, v_stop_4173_, v_b_4174_);
return v___x_4175_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_4176_, lean_object* v_as_4177_, lean_object* v_i_4178_, lean_object* v_stop_4179_, lean_object* v_b_4180_){
_start:
{
size_t v_i_boxed_4181_; size_t v_stop_boxed_4182_; lean_object* v_res_4183_; 
v_i_boxed_4181_ = lean_unbox_usize(v_i_4178_);
lean_dec(v_i_4178_);
v_stop_boxed_4182_ = lean_unbox_usize(v_stop_4179_);
lean_dec(v_stop_4179_);
v_res_4183_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_4176_, v_as_4177_, v_i_boxed_4181_, v_stop_boxed_4182_, v_b_4180_);
lean_dec_ref(v_as_4177_);
return v_res_4183_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1___redArg(lean_object* v_t_4184_, lean_object* v_init_4185_){
_start:
{
switch(lean_ptr_tag(v_t_4184_))
{
case 0:
{
lean_object* v_val_4186_; lean_object* v___x_4188_; uint8_t v_isShared_4189_; uint8_t v_isSharedCheck_4193_; 
v_val_4186_ = lean_ctor_get(v_t_4184_, 1);
v_isSharedCheck_4193_ = !lean_is_exclusive(v_t_4184_);
if (v_isSharedCheck_4193_ == 0)
{
lean_object* v_unused_4194_; 
v_unused_4194_ = lean_ctor_get(v_t_4184_, 0);
lean_dec(v_unused_4194_);
v___x_4188_ = v_t_4184_;
v_isShared_4189_ = v_isSharedCheck_4193_;
goto v_resetjp_4187_;
}
else
{
lean_inc(v_val_4186_);
lean_dec(v_t_4184_);
v___x_4188_ = lean_box(0);
v_isShared_4189_ = v_isSharedCheck_4193_;
goto v_resetjp_4187_;
}
v_resetjp_4187_:
{
lean_object* v___x_4191_; 
if (v_isShared_4189_ == 0)
{
lean_ctor_set_tag(v___x_4188_, 1);
lean_ctor_set(v___x_4188_, 1, v_init_4185_);
lean_ctor_set(v___x_4188_, 0, v_val_4186_);
v___x_4191_ = v___x_4188_;
goto v_reusejp_4190_;
}
else
{
lean_object* v_reuseFailAlloc_4192_; 
v_reuseFailAlloc_4192_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4192_, 0, v_val_4186_);
lean_ctor_set(v_reuseFailAlloc_4192_, 1, v_init_4185_);
v___x_4191_ = v_reuseFailAlloc_4192_;
goto v_reusejp_4190_;
}
v_reusejp_4190_:
{
return v___x_4191_;
}
}
}
case 1:
{
lean_object* v_children_4195_; lean_object* v___x_4196_; lean_object* v___x_4197_; uint8_t v___x_4198_; 
v_children_4195_ = lean_ctor_get(v_t_4184_, 1);
lean_inc_ref(v_children_4195_);
lean_dec_ref_known(v_t_4184_, 2);
v___x_4196_ = lean_unsigned_to_nat(0u);
v___x_4197_ = lean_array_get_size(v_children_4195_);
v___x_4198_ = lean_nat_dec_lt(v___x_4196_, v___x_4197_);
if (v___x_4198_ == 0)
{
lean_dec_ref(v_children_4195_);
return v_init_4185_;
}
else
{
size_t v___x_4199_; size_t v___x_4200_; lean_object* v___x_4201_; 
v___x_4199_ = ((size_t)0ULL);
v___x_4200_ = lean_usize_of_nat(v___x_4197_);
v___x_4201_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg(v_children_4195_, v___x_4199_, v___x_4200_, v_init_4185_);
lean_dec_ref(v_children_4195_);
return v___x_4201_;
}
}
default: 
{
lean_object* v_val_4202_; lean_object* v_children_4203_; lean_object* v___x_4204_; lean_object* v___x_4205_; lean_object* v___x_4206_; uint8_t v___x_4207_; 
v_val_4202_ = lean_ctor_get(v_t_4184_, 1);
lean_inc(v_val_4202_);
v_children_4203_ = lean_ctor_get(v_t_4184_, 2);
lean_inc_ref(v_children_4203_);
lean_dec_ref_known(v_t_4184_, 3);
v___x_4204_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4204_, 0, v_val_4202_);
lean_ctor_set(v___x_4204_, 1, v_init_4185_);
v___x_4205_ = lean_unsigned_to_nat(0u);
v___x_4206_ = lean_array_get_size(v_children_4203_);
v___x_4207_ = lean_nat_dec_lt(v___x_4205_, v___x_4206_);
if (v___x_4207_ == 0)
{
lean_dec_ref(v_children_4203_);
return v___x_4204_;
}
else
{
size_t v___x_4208_; size_t v___x_4209_; lean_object* v___x_4210_; 
v___x_4208_ = ((size_t)0ULL);
v___x_4209_ = lean_usize_of_nat(v___x_4206_);
v___x_4210_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg(v_children_4203_, v___x_4208_, v___x_4209_, v___x_4204_);
lean_dec_ref(v_children_4203_);
return v___x_4210_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_as_4211_, size_t v_i_4212_, size_t v_stop_4213_, lean_object* v_b_4214_){
_start:
{
uint8_t v___x_4215_; 
v___x_4215_ = lean_usize_dec_eq(v_i_4212_, v_stop_4213_);
if (v___x_4215_ == 0)
{
lean_object* v___x_4216_; lean_object* v___x_4217_; size_t v___x_4218_; size_t v___x_4219_; 
v___x_4216_ = lean_array_uget_borrowed(v_as_4211_, v_i_4212_);
lean_inc(v___x_4216_);
v___x_4217_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1___redArg(v___x_4216_, v_b_4214_);
v___x_4218_ = ((size_t)1ULL);
v___x_4219_ = lean_usize_add(v_i_4212_, v___x_4218_);
v_i_4212_ = v___x_4219_;
v_b_4214_ = v___x_4217_;
goto _start;
}
else
{
return v_b_4214_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_as_4221_, lean_object* v_i_4222_, lean_object* v_stop_4223_, lean_object* v_b_4224_){
_start:
{
size_t v_i_boxed_4225_; size_t v_stop_boxed_4226_; lean_object* v_res_4227_; 
v_i_boxed_4225_ = lean_unbox_usize(v_i_4222_);
lean_dec(v_i_4222_);
v_stop_boxed_4226_ = lean_unbox_usize(v_stop_4223_);
lean_dec(v_stop_4223_);
v_res_4227_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg(v_as_4221_, v_i_boxed_4225_, v_stop_boxed_4226_, v_b_4224_);
lean_dec_ref(v_as_4221_);
return v_res_4227_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0___redArg(lean_object* v_t_4228_, lean_object* v_init_4229_){
_start:
{
switch(lean_ptr_tag(v_t_4228_))
{
case 0:
{
lean_object* v_tree_4230_; lean_object* v___x_4231_; 
v_tree_4230_ = lean_ctor_get(v_t_4228_, 1);
lean_inc_ref(v_tree_4230_);
lean_dec_ref_known(v_t_4228_, 2);
v___x_4231_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1___redArg(v_tree_4230_, v_init_4229_);
return v___x_4231_;
}
case 1:
{
lean_object* v_entry_x3f_4232_; lean_object* v_children_4233_; lean_object* v_s_4235_; 
v_entry_x3f_4232_ = lean_ctor_get(v_t_4228_, 1);
lean_inc(v_entry_x3f_4232_);
v_children_4233_ = lean_ctor_get(v_t_4228_, 2);
lean_inc_ref(v_children_4233_);
lean_dec_ref_known(v_t_4228_, 3);
if (lean_obj_tag(v_entry_x3f_4232_) == 1)
{
lean_object* v_val_4242_; lean_object* v_fst_4243_; lean_object* v___x_4245_; uint8_t v_isShared_4246_; uint8_t v_isSharedCheck_4250_; 
v_val_4242_ = lean_ctor_get(v_entry_x3f_4232_, 0);
lean_inc(v_val_4242_);
lean_dec_ref_known(v_entry_x3f_4232_, 1);
v_fst_4243_ = lean_ctor_get(v_val_4242_, 0);
v_isSharedCheck_4250_ = !lean_is_exclusive(v_val_4242_);
if (v_isSharedCheck_4250_ == 0)
{
lean_object* v_unused_4251_; 
v_unused_4251_ = lean_ctor_get(v_val_4242_, 1);
lean_dec(v_unused_4251_);
v___x_4245_ = v_val_4242_;
v_isShared_4246_ = v_isSharedCheck_4250_;
goto v_resetjp_4244_;
}
else
{
lean_inc(v_fst_4243_);
lean_dec(v_val_4242_);
v___x_4245_ = lean_box(0);
v_isShared_4246_ = v_isSharedCheck_4250_;
goto v_resetjp_4244_;
}
v_resetjp_4244_:
{
lean_object* v___x_4248_; 
if (v_isShared_4246_ == 0)
{
lean_ctor_set_tag(v___x_4245_, 1);
lean_ctor_set(v___x_4245_, 1, v_init_4229_);
v___x_4248_ = v___x_4245_;
goto v_reusejp_4247_;
}
else
{
lean_object* v_reuseFailAlloc_4249_; 
v_reuseFailAlloc_4249_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4249_, 0, v_fst_4243_);
lean_ctor_set(v_reuseFailAlloc_4249_, 1, v_init_4229_);
v___x_4248_ = v_reuseFailAlloc_4249_;
goto v_reusejp_4247_;
}
v_reusejp_4247_:
{
v_s_4235_ = v___x_4248_;
goto v___jp_4234_;
}
}
}
else
{
lean_dec(v_entry_x3f_4232_);
v_s_4235_ = v_init_4229_;
goto v___jp_4234_;
}
v___jp_4234_:
{
lean_object* v___x_4236_; lean_object* v___x_4237_; uint8_t v___x_4238_; 
v___x_4236_ = lean_unsigned_to_nat(0u);
v___x_4237_ = lean_array_get_size(v_children_4233_);
v___x_4238_ = lean_nat_dec_lt(v___x_4236_, v___x_4237_);
if (v___x_4238_ == 0)
{
lean_dec_ref(v_children_4233_);
return v_s_4235_;
}
else
{
size_t v___x_4239_; size_t v___x_4240_; lean_object* v___x_4241_; 
v___x_4239_ = ((size_t)0ULL);
v___x_4240_ = lean_usize_of_nat(v___x_4237_);
v___x_4241_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg(v_children_4233_, v___x_4239_, v___x_4240_, v_s_4235_);
lean_dec_ref(v_children_4233_);
return v___x_4241_;
}
}
}
default: 
{
lean_object* v_entry_x3f_4252_; lean_object* v_children_4253_; lean_object* v_s_4255_; 
v_entry_x3f_4252_ = lean_ctor_get(v_t_4228_, 1);
lean_inc(v_entry_x3f_4252_);
v_children_4253_ = lean_ctor_get(v_t_4228_, 2);
lean_inc_ref(v_children_4253_);
lean_dec_ref_known(v_t_4228_, 3);
if (lean_obj_tag(v_entry_x3f_4252_) == 1)
{
lean_object* v_val_4263_; lean_object* v_fst_4264_; lean_object* v___x_4266_; uint8_t v_isShared_4267_; uint8_t v_isSharedCheck_4271_; 
v_val_4263_ = lean_ctor_get(v_entry_x3f_4252_, 0);
lean_inc(v_val_4263_);
lean_dec_ref_known(v_entry_x3f_4252_, 1);
v_fst_4264_ = lean_ctor_get(v_val_4263_, 0);
v_isSharedCheck_4271_ = !lean_is_exclusive(v_val_4263_);
if (v_isSharedCheck_4271_ == 0)
{
lean_object* v_unused_4272_; 
v_unused_4272_ = lean_ctor_get(v_val_4263_, 1);
lean_dec(v_unused_4272_);
v___x_4266_ = v_val_4263_;
v_isShared_4267_ = v_isSharedCheck_4271_;
goto v_resetjp_4265_;
}
else
{
lean_inc(v_fst_4264_);
lean_dec(v_val_4263_);
v___x_4266_ = lean_box(0);
v_isShared_4267_ = v_isSharedCheck_4271_;
goto v_resetjp_4265_;
}
v_resetjp_4265_:
{
lean_object* v___x_4269_; 
if (v_isShared_4267_ == 0)
{
lean_ctor_set_tag(v___x_4266_, 1);
lean_ctor_set(v___x_4266_, 1, v_init_4229_);
v___x_4269_ = v___x_4266_;
goto v_reusejp_4268_;
}
else
{
lean_object* v_reuseFailAlloc_4270_; 
v_reuseFailAlloc_4270_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4270_, 0, v_fst_4264_);
lean_ctor_set(v_reuseFailAlloc_4270_, 1, v_init_4229_);
v___x_4269_ = v_reuseFailAlloc_4270_;
goto v_reusejp_4268_;
}
v_reusejp_4268_:
{
v_s_4255_ = v___x_4269_;
goto v___jp_4254_;
}
}
}
else
{
lean_dec(v_entry_x3f_4252_);
v_s_4255_ = v_init_4229_;
goto v___jp_4254_;
}
v___jp_4254_:
{
lean_object* v___x_4256_; lean_object* v___x_4257_; lean_object* v___x_4258_; uint8_t v___x_4259_; 
v___x_4256_ = lean_thunk_get_own(v_children_4253_);
lean_dec_ref(v_children_4253_);
v___x_4257_ = lean_unsigned_to_nat(0u);
v___x_4258_ = lean_array_get_size(v___x_4256_);
v___x_4259_ = lean_nat_dec_lt(v___x_4257_, v___x_4258_);
if (v___x_4259_ == 0)
{
lean_dec(v___x_4256_);
return v_s_4255_;
}
else
{
size_t v___x_4260_; size_t v___x_4261_; lean_object* v___x_4262_; 
v___x_4260_ = ((size_t)0ULL);
v___x_4261_ = lean_usize_of_nat(v___x_4258_);
v___x_4262_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg(v___x_4256_, v___x_4260_, v___x_4261_, v_s_4255_);
lean_dec(v___x_4256_);
return v___x_4262_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg(lean_object* v_as_4273_, size_t v_i_4274_, size_t v_stop_4275_, lean_object* v_b_4276_){
_start:
{
uint8_t v___x_4277_; 
v___x_4277_ = lean_usize_dec_eq(v_i_4274_, v_stop_4275_);
if (v___x_4277_ == 0)
{
lean_object* v___x_4278_; lean_object* v___x_4279_; size_t v___x_4280_; size_t v___x_4281_; 
v___x_4278_ = lean_array_uget_borrowed(v_as_4273_, v_i_4274_);
lean_inc(v___x_4278_);
v___x_4279_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0___redArg(v___x_4278_, v_b_4276_);
v___x_4280_ = ((size_t)1ULL);
v___x_4281_ = lean_usize_add(v_i_4274_, v___x_4280_);
v_i_4274_ = v___x_4281_;
v_b_4276_ = v___x_4279_;
goto _start;
}
else
{
return v_b_4276_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_as_4283_, lean_object* v_i_4284_, lean_object* v_stop_4285_, lean_object* v_b_4286_){
_start:
{
size_t v_i_boxed_4287_; size_t v_stop_boxed_4288_; lean_object* v_res_4289_; 
v_i_boxed_4287_ = lean_unbox_usize(v_i_4284_);
lean_dec(v_i_4284_);
v_stop_boxed_4288_ = lean_unbox_usize(v_stop_4285_);
lean_dec(v_stop_4285_);
v_res_4289_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg(v_as_4283_, v_i_boxed_4287_, v_stop_boxed_4288_, v_b_4286_);
lean_dec_ref(v_as_4283_);
return v_res_4289_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0___redArg(lean_object* v_t_4290_, lean_object* v_init_4291_){
_start:
{
lean_object* v_tree_4292_; lean_object* v___x_4293_; 
v_tree_4292_ = lean_ctor_get(v_t_4290_, 1);
lean_inc_ref(v_tree_4292_);
lean_dec_ref(v_t_4290_);
v___x_4293_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0___redArg(v_tree_4292_, v_init_4291_);
return v___x_4293_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_values___redArg(lean_object* v_t_4294_){
_start:
{
lean_object* v___x_4295_; lean_object* v___x_4296_; 
v___x_4295_ = lean_box(0);
v___x_4296_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0___redArg(v_t_4294_, v___x_4295_);
return v___x_4296_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_values(lean_object* v_00_u03b1_4297_, lean_object* v_t_4298_){
_start:
{
lean_object* v___x_4299_; 
v___x_4299_ = l_Lean_ImportedConsts_values___redArg(v_t_4298_);
return v___x_4299_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0(lean_object* v_00_u03b1_4300_, lean_object* v_t_4301_, lean_object* v_init_4302_){
_start:
{
lean_object* v___x_4303_; 
v___x_4303_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0___redArg(v_t_4301_, v_init_4302_);
return v___x_4303_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0(lean_object* v_00_u03b1_4304_, lean_object* v_t_4305_, lean_object* v_init_4306_){
_start:
{
lean_object* v___x_4307_; 
v___x_4307_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0___redArg(v_t_4305_, v_init_4306_);
return v___x_4307_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_4308_, lean_object* v_t_4309_, lean_object* v_init_4310_){
_start:
{
lean_object* v___x_4311_; 
v___x_4311_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1___redArg(v_t_4309_, v_init_4310_);
return v___x_4311_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_4312_, lean_object* v_as_4313_, size_t v_i_4314_, size_t v_stop_4315_, lean_object* v_b_4316_){
_start:
{
lean_object* v___x_4317_; 
v___x_4317_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg(v_as_4313_, v_i_4314_, v_stop_4315_, v_b_4316_);
return v___x_4317_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_4318_, lean_object* v_as_4319_, lean_object* v_i_4320_, lean_object* v_stop_4321_, lean_object* v_b_4322_){
_start:
{
size_t v_i_boxed_4323_; size_t v_stop_boxed_4324_; lean_object* v_res_4325_; 
v_i_boxed_4323_ = lean_unbox_usize(v_i_4320_);
lean_dec(v_i_4320_);
v_stop_boxed_4324_ = lean_unbox_usize(v_stop_4321_);
lean_dec(v_stop_4321_);
v_res_4325_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2(v_00_u03b1_4318_, v_as_4319_, v_i_boxed_4323_, v_stop_boxed_4324_, v_b_4322_);
lean_dec_ref(v_as_4319_);
return v_res_4325_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_4326_, lean_object* v_as_4327_, size_t v_i_4328_, size_t v_stop_4329_, lean_object* v_b_4330_){
_start:
{
lean_object* v___x_4331_; 
v___x_4331_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg(v_as_4327_, v_i_4328_, v_stop_4329_, v_b_4330_);
return v___x_4331_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_4332_, lean_object* v_as_4333_, lean_object* v_i_4334_, lean_object* v_stop_4335_, lean_object* v_b_4336_){
_start:
{
size_t v_i_boxed_4337_; size_t v_stop_boxed_4338_; lean_object* v_res_4339_; 
v_i_boxed_4337_ = lean_unbox_usize(v_i_4334_);
lean_dec(v_i_4334_);
v_stop_boxed_4338_ = lean_unbox_usize(v_stop_4335_);
lean_dec(v_stop_4335_);
v_res_4339_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_4332_, v_as_4333_, v_i_boxed_4337_, v_stop_boxed_4338_, v_b_4336_);
lean_dec_ref(v_as_4333_);
return v_res_4339_;
}
}
static lean_object* _init_l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_4343_; lean_object* v___x_4344_; lean_object* v___x_4345_; lean_object* v___x_4346_; lean_object* v___x_4347_; lean_object* v___x_4348_; 
v___x_4343_ = ((lean_object*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__2));
v___x_4344_ = lean_unsigned_to_nat(14u);
v___x_4345_ = lean_unsigned_to_nat(22u);
v___x_4346_ = ((lean_object*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__1));
v___x_4347_ = ((lean_object*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__0));
v___x_4348_ = l_mkPanicMessageWithDecl(v___x_4347_, v___x_4346_, v___x_4345_, v___x_4344_, v___x_4343_);
return v___x_4348_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0(lean_object* v_inst_4349_, lean_object* v_t_4350_, lean_object* v_n_4351_, lean_object* v_x_4352_){
_start:
{
lean_object* v___x_4353_; 
v___x_4353_ = l_Lean_ImportedConsts_find_x3f___redArg(v_t_4350_, v_n_4351_);
if (!lean_is_scalar(v___x_4353_))
{
lean_object* v_val_4356_; 
v_val_4356_ = lean_ctor_get(v___x_4353_, 0);
lean_inc(v_val_4356_);
lean_dec_ref_known(v___x_4353_, 1);
return v_val_4356_;
}
else
{
lean_object* v___x_4354_; lean_object* v___x_4355_; 
v___x_4354_ = lean_obj_once(&l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__3, &l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__3_once, _init_l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__3);
v___x_4355_ = l_panic___redArg(v_inst_4349_, v___x_4354_);
return v___x_4355_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___boxed(lean_object* v_inst_4357_, lean_object* v_t_4358_, lean_object* v_n_4359_, lean_object* v_x_4360_){
_start:
{
lean_object* v_res_4361_; 
v_res_4361_ = l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0(v_inst_4357_, v_t_4358_, v_n_4359_, v_x_4360_);
lean_dec(v_inst_4357_);
return v_res_4361_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__1(lean_object* v_inst_4362_, lean_object* v_xs_4363_, lean_object* v_i_4364_){
_start:
{
lean_object* v___x_4365_; 
v___x_4365_ = l_Lean_ImportedConsts_find_x3f___redArg(v_xs_4363_, v_i_4364_);
if (!lean_is_scalar(v___x_4365_))
{
lean_object* v_val_4367_; 
v_val_4367_ = lean_ctor_get(v___x_4365_, 0);
lean_inc(v_val_4367_);
lean_dec_ref_known(v___x_4365_, 1);
return v_val_4367_;
}
else
{
lean_object* v___x_4366_; 
v___x_4366_ = l_outOfBounds___redArg(v_inst_4362_);
return v___x_4366_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__1___boxed(lean_object* v_inst_4368_, lean_object* v_xs_4369_, lean_object* v_i_4370_){
_start:
{
lean_object* v_res_4371_; 
v_res_4371_ = l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__1(v_inst_4368_, v_xs_4369_, v_i_4370_);
lean_dec(v_inst_4368_);
return v_res_4371_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg(lean_object* v_inst_4374_){
_start:
{
lean_object* v___f_4375_; lean_object* v___f_4376_; lean_object* v___f_4377_; lean_object* v___x_4378_; 
v___f_4375_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_4375_, 0, v_inst_4374_);
v___f_4376_ = ((lean_object*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___closed__0));
v___f_4377_ = ((lean_object*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___closed__1));
v___x_4378_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4378_, 0, v___f_4375_);
lean_ctor_set(v___x_4378_, 1, v___f_4376_);
lean_ctor_set(v___x_4378_, 2, v___f_4377_);
return v___x_4378_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited(lean_object* v_00_u03b1_4379_, lean_object* v_inst_4380_){
_start:
{
lean_object* v___x_4381_; 
v___x_4381_ = l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg(v_inst_4380_);
return v___x_4381_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg___lam__0(lean_object* v_f_4382_, lean_object* v_n_4383_, lean_object* v_v_4384_){
_start:
{
lean_object* v___x_4385_; lean_object* v___x_4386_; 
v___x_4385_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4385_, 0, v_n_4383_);
lean_ctor_set(v___x_4385_, 1, v_v_4384_);
v___x_4386_ = lean_apply_1(v_f_4382_, v___x_4385_);
return v___x_4386_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg___lam__1(lean_object* v_inst_4387_, lean_object* v_t_4388_, lean_object* v_f_4389_){
_start:
{
lean_object* v___f_4390_; lean_object* v___x_4391_; 
v___f_4390_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg___lam__0), 3, 1);
lean_closure_set(v___f_4390_, 0, v_f_4389_);
v___x_4391_ = l_Lean_ImportedConsts_forM___redArg(v_inst_4387_, v_t_4388_, v___f_4390_);
return v___x_4391_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg(lean_object* v_inst_4392_){
_start:
{
lean_object* v___f_4393_; 
v___f_4393_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg___lam__1), 3, 1);
lean_closure_set(v___f_4393_, 0, v_inst_4392_);
return v___f_4393_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForMProdNameOfMonad(lean_object* v_m_4394_, lean_object* v_00_u03b1_4395_, lean_object* v_inst_4396_){
_start:
{
lean_object* v___f_4397_; 
v___f_4397_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg___lam__1), 3, 1);
lean_closure_set(v___f_4397_, 0, v_inst_4396_);
return v___f_4397_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__0(lean_object* v_toPure_4398_, lean_object* v_____do__lift_4399_){
_start:
{
if (lean_ptr_tag(v_____do__lift_4399_) == 0)
{
lean_object* v_a_4400_; lean_object* v___x_4401_; 
v_a_4400_ = lean_ctor_get(v_____do__lift_4399_, 0);
lean_inc(v_a_4400_);
lean_dec_ref_known(v_____do__lift_4399_, 1);
v___x_4401_ = lean_apply_2(v_toPure_4398_, lean_box(0), v_a_4400_);
return v___x_4401_;
}
else
{
lean_object* v_a_4402_; lean_object* v_snd_4403_; lean_object* v___x_4404_; 
v_a_4402_ = lean_ctor_get(v_____do__lift_4399_, 0);
lean_inc(v_a_4402_);
lean_dec_ref_known(v_____do__lift_4399_, 1);
v_snd_4403_ = lean_ctor_get(v_a_4402_, 1);
lean_inc(v_snd_4403_);
lean_dec(v_a_4402_);
v___x_4404_ = lean_apply_2(v_toPure_4398_, lean_box(0), v_snd_4403_);
return v___x_4404_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__1(lean_object* v_toPure_4405_, lean_object* v_____do__lift_4406_){
_start:
{
if (lean_ptr_tag(v_____do__lift_4406_) == 0)
{
lean_object* v_a_4407_; lean_object* v___x_4409_; uint8_t v_isShared_4410_; uint8_t v_isSharedCheck_4415_; 
v_a_4407_ = lean_ctor_get(v_____do__lift_4406_, 0);
v_isSharedCheck_4415_ = !lean_is_exclusive(v_____do__lift_4406_);
if (v_isSharedCheck_4415_ == 0)
{
v___x_4409_ = v_____do__lift_4406_;
v_isShared_4410_ = v_isSharedCheck_4415_;
goto v_resetjp_4408_;
}
else
{
lean_inc(v_a_4407_);
lean_dec(v_____do__lift_4406_);
v___x_4409_ = lean_box(0);
v_isShared_4410_ = v_isSharedCheck_4415_;
goto v_resetjp_4408_;
}
v_resetjp_4408_:
{
lean_object* v___x_4412_; 
if (v_isShared_4410_ == 0)
{
v___x_4412_ = v___x_4409_;
goto v_reusejp_4411_;
}
else
{
lean_object* v_reuseFailAlloc_4414_; 
v_reuseFailAlloc_4414_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4414_, 0, v_a_4407_);
v___x_4412_ = v_reuseFailAlloc_4414_;
goto v_reusejp_4411_;
}
v_reusejp_4411_:
{
lean_object* v___x_4413_; 
v___x_4413_ = lean_apply_2(v_toPure_4405_, lean_box(0), v___x_4412_);
return v___x_4413_;
}
}
}
else
{
lean_object* v_a_4416_; lean_object* v___x_4418_; uint8_t v_isShared_4419_; uint8_t v_isSharedCheck_4426_; 
v_a_4416_ = lean_ctor_get(v_____do__lift_4406_, 0);
v_isSharedCheck_4426_ = !lean_is_exclusive(v_____do__lift_4406_);
if (v_isSharedCheck_4426_ == 0)
{
v___x_4418_ = v_____do__lift_4406_;
v_isShared_4419_ = v_isSharedCheck_4426_;
goto v_resetjp_4417_;
}
else
{
lean_inc(v_a_4416_);
lean_dec(v_____do__lift_4406_);
v___x_4418_ = lean_box(0);
v_isShared_4419_ = v_isSharedCheck_4426_;
goto v_resetjp_4417_;
}
v_resetjp_4417_:
{
lean_object* v___x_4420_; lean_object* v___x_4421_; lean_object* v___x_4423_; 
v___x_4420_ = lean_box(0);
v___x_4421_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4421_, 0, v___x_4420_);
lean_ctor_set(v___x_4421_, 1, v_a_4416_);
if (v_isShared_4419_ == 0)
{
lean_ctor_set(v___x_4418_, 0, v___x_4421_);
v___x_4423_ = v___x_4418_;
goto v_reusejp_4422_;
}
else
{
lean_object* v_reuseFailAlloc_4425_; 
v_reuseFailAlloc_4425_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4425_, 0, v___x_4421_);
v___x_4423_ = v_reuseFailAlloc_4425_;
goto v_reusejp_4422_;
}
v_reusejp_4422_:
{
lean_object* v___x_4424_; 
v___x_4424_ = lean_apply_2(v_toPure_4405_, lean_box(0), v___x_4423_);
return v___x_4424_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__2(lean_object* v___y_4427_, lean_object* v_toBind_4428_, lean_object* v___f_4429_, lean_object* v_n_4430_, lean_object* v_v_4431_, lean_object* v___y_4432_){
_start:
{
lean_object* v___x_4433_; lean_object* v___x_4434_; lean_object* v___x_4435_; 
v___x_4433_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4433_, 0, v_n_4430_);
lean_ctor_set(v___x_4433_, 1, v_v_4431_);
v___x_4434_ = lean_apply_2(v___y_4427_, v___x_4433_, v___y_4432_);
v___x_4435_ = lean_apply_4(v_toBind_4428_, lean_box(0), lean_box(0), v___x_4434_, v___f_4429_);
return v___x_4435_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__3(lean_object* v_inst_4436_, lean_object* v_00_u03b2_4437_, lean_object* v___y_4438_, lean_object* v___y_4439_, lean_object* v___y_4440_){
_start:
{
lean_object* v___f_4441_; lean_object* v___f_4442_; lean_object* v___f_4443_; lean_object* v___f_4444_; lean_object* v___x_4445_; lean_object* v___x_4446_; lean_object* v___x_4447_; lean_object* v___x_4448_; lean_object* v___x_4449_; lean_object* v___x_4450_; lean_object* v___f_4451_; lean_object* v___f_4452_; lean_object* v___f_4453_; lean_object* v___f_4454_; lean_object* v___x_4455_; lean_object* v___x_4456_; lean_object* v___x_4457_; lean_object* v___x_4458_; lean_object* v___x_4459_; lean_object* v___x_4460_; lean_object* v_toApplicative_4461_; lean_object* v_toBind_4462_; lean_object* v_toPure_4463_; lean_object* v___f_4464_; lean_object* v___f_4465_; lean_object* v___f_4466_; lean_object* v___x_138__overap_4467_; lean_object* v___x_4468_; lean_object* v___x_4469_; 
lean_inc_ref_n(v_inst_4436_, 7);
v___f_4441_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__1), 5, 1);
lean_closure_set(v___f_4441_, 0, v_inst_4436_);
v___f_4442_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__4), 5, 1);
lean_closure_set(v___f_4442_, 0, v_inst_4436_);
v___f_4443_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__7), 5, 1);
lean_closure_set(v___f_4443_, 0, v_inst_4436_);
v___f_4444_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__9), 5, 1);
lean_closure_set(v___f_4444_, 0, v_inst_4436_);
v___x_4445_ = lean_alloc_closure((void*)(l_ExceptT_map), 7, 3);
lean_closure_set(v___x_4445_, 0, lean_box(0));
lean_closure_set(v___x_4445_, 1, lean_box(0));
lean_closure_set(v___x_4445_, 2, v_inst_4436_);
v___x_4446_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4446_, 0, v___x_4445_);
lean_ctor_set(v___x_4446_, 1, v___f_4441_);
v___x_4447_ = lean_alloc_closure((void*)(l_ExceptT_pure), 5, 3);
lean_closure_set(v___x_4447_, 0, lean_box(0));
lean_closure_set(v___x_4447_, 1, lean_box(0));
lean_closure_set(v___x_4447_, 2, v_inst_4436_);
v___x_4448_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4448_, 0, v___x_4446_);
lean_ctor_set(v___x_4448_, 1, v___x_4447_);
lean_ctor_set(v___x_4448_, 2, v___f_4442_);
lean_ctor_set(v___x_4448_, 3, v___f_4443_);
lean_ctor_set(v___x_4448_, 4, v___f_4444_);
v___x_4449_ = lean_alloc_closure((void*)(l_ExceptT_bind), 7, 3);
lean_closure_set(v___x_4449_, 0, lean_box(0));
lean_closure_set(v___x_4449_, 1, lean_box(0));
lean_closure_set(v___x_4449_, 2, v_inst_4436_);
v___x_4450_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4450_, 0, v___x_4448_);
lean_ctor_set(v___x_4450_, 1, v___x_4449_);
lean_inc_ref_n(v___x_4450_, 6);
v___f_4451_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_4451_, 0, v___x_4450_);
v___f_4452_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_4452_, 0, v___x_4450_);
v___f_4453_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_4453_, 0, v___x_4450_);
v___f_4454_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_4454_, 0, v___x_4450_);
v___x_4455_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_4455_, 0, lean_box(0));
lean_closure_set(v___x_4455_, 1, lean_box(0));
lean_closure_set(v___x_4455_, 2, v___x_4450_);
v___x_4456_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4456_, 0, v___x_4455_);
lean_ctor_set(v___x_4456_, 1, v___f_4451_);
v___x_4457_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_4457_, 0, lean_box(0));
lean_closure_set(v___x_4457_, 1, lean_box(0));
lean_closure_set(v___x_4457_, 2, v___x_4450_);
v___x_4458_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4458_, 0, v___x_4456_);
lean_ctor_set(v___x_4458_, 1, v___x_4457_);
lean_ctor_set(v___x_4458_, 2, v___f_4452_);
lean_ctor_set(v___x_4458_, 3, v___f_4453_);
lean_ctor_set(v___x_4458_, 4, v___f_4454_);
v___x_4459_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_4459_, 0, lean_box(0));
lean_closure_set(v___x_4459_, 1, lean_box(0));
lean_closure_set(v___x_4459_, 2, v___x_4450_);
v___x_4460_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4460_, 0, v___x_4458_);
lean_ctor_set(v___x_4460_, 1, v___x_4459_);
v_toApplicative_4461_ = lean_ctor_get(v_inst_4436_, 0);
lean_inc_ref(v_toApplicative_4461_);
v_toBind_4462_ = lean_ctor_get(v_inst_4436_, 1);
lean_inc_n(v_toBind_4462_, 2);
lean_dec_ref(v_inst_4436_);
v_toPure_4463_ = lean_ctor_get(v_toApplicative_4461_, 1);
lean_inc_n(v_toPure_4463_, 2);
lean_dec_ref(v_toApplicative_4461_);
v___f_4464_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__0), 2, 1);
lean_closure_set(v___f_4464_, 0, v_toPure_4463_);
v___f_4465_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__1), 2, 1);
lean_closure_set(v___f_4465_, 0, v_toPure_4463_);
v___f_4466_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__2), 6, 3);
lean_closure_set(v___f_4466_, 0, v___y_4440_);
lean_closure_set(v___f_4466_, 1, v_toBind_4462_);
lean_closure_set(v___f_4466_, 2, v___f_4465_);
v___x_138__overap_4467_ = l_Lean_ImportedConsts_forM___redArg(v___x_4460_, v___y_4438_, v___f_4466_);
v___x_4468_ = lean_apply_1(v___x_138__overap_4467_, v___y_4439_);
v___x_4469_ = lean_apply_4(v_toBind_4462_, lean_box(0), lean_box(0), v___x_4468_, v___f_4464_);
return v___x_4469_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg(lean_object* v_inst_4470_){
_start:
{
lean_object* v___f_4471_; 
v___f_4471_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__3), 5, 1);
lean_closure_set(v___f_4471_, 0, v_inst_4470_);
return v___f_4471_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad(lean_object* v_m_4472_, lean_object* v_00_u03b1_4473_, lean_object* v_inst_4474_){
_start:
{
lean_object* v___f_4475_; 
v___f_4475_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__3), 5, 1);
lean_closure_set(v___f_4475_, 0, v_inst_4474_);
return v___f_4475_;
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
