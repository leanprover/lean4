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
uint8_t lean_uint64_dec_lt(uint64_t, uint64_t);
uint8_t lean_uint64_dec_eq(uint64_t, uint64_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uswap(lean_object*, size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_byte_array_replicate(lean_object*, uint8_t);
uint8_t lean_uint64_to_uint8(uint64_t);
extern lean_object* l_ByteArray_empty;
lean_object* lean_mk_thunk(lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_fget(lean_object*, lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* l_Lean_Name_getNumParts(lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT uint8_t l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg___closed__0 = (const lean_object*)&l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg___closed__0_value;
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2(lean_object*, lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__6___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg___closed__0 = (const lean_object*)&l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4(lean_object*, lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint64_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6(lean_object*, lean_object*, lean_object*, size_t, size_t, uint64_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__6(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
case 2:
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
default: LEAN_UNREACHABLE();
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
case 2:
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
default: LEAN_UNREACHABLE();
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
case 2:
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
default: LEAN_UNREACHABLE();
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
case 2:
{
lean_object* v_children_254_; 
v_children_254_ = lean_ctor_get(v_x_251_, 2);
lean_inc_ref(v_children_254_);
return v_children_254_;
}
default: LEAN_UNREACHABLE();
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
case 2:
{
lean_object* v_children_261_; 
v_children_261_ = lean_ctor_get(v_x_258_, 2);
lean_inc_ref(v_children_261_);
return v_children_261_;
}
default: LEAN_UNREACHABLE();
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
case 2:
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
default: LEAN_UNREACHABLE();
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
case 2:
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
default: LEAN_UNREACHABLE();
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
case 2:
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
default: LEAN_UNREACHABLE();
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
lean_object* v___y_768_; lean_object* v___y_769_; size_t v___y_770_; lean_object* v___y_771_; lean_object* v_size_774_; lean_object* v_buckets_775_; lean_object* v___x_777_; uint8_t v_isShared_778_; uint8_t v_isSharedCheck_822_; 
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
v___x_772_ = lean_array_uset(v___y_768_, v___y_770_, v___y_769_);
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
v___y_769_ = v_bkt_x27_816_;
v___y_770_ = v___x_792_;
v___y_771_ = v___x_819_;
goto v___jp_767_;
}
else
{
v___y_768_ = v_buckets_x27_815_;
v___y_769_ = v_bkt_x27_816_;
v___y_770_ = v___x_792_;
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
LEAN_EXPORT uint8_t l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg___lam__0(lean_object* v_c_u2081_887_, lean_object* v_c_u2082_888_){
_start:
{
uint64_t v___y_890_; lean_object* v___y_891_; uint64_t v___y_897_; lean_object* v___y_900_; lean_object* v_key_903_; 
v_key_903_ = lean_ctor_get(v_c_u2081_887_, 0);
v___y_900_ = v_key_903_;
goto v___jp_899_;
v___jp_889_:
{
if (lean_obj_tag(v___y_891_) == 0)
{
uint64_t v___x_892_; uint8_t v___x_893_; 
v___x_892_ = 1723ULL;
v___x_893_ = lean_uint64_dec_lt(v___y_890_, v___x_892_);
return v___x_893_;
}
else
{
uint64_t v_hash_894_; uint8_t v___x_895_; 
v_hash_894_ = lean_ctor_get_uint64(v___y_891_, sizeof(void*)*2);
v___x_895_ = lean_uint64_dec_lt(v___y_890_, v_hash_894_);
return v___x_895_;
}
}
v___jp_896_:
{
lean_object* v_key_898_; 
v_key_898_ = lean_ctor_get(v_c_u2082_888_, 0);
v___y_890_ = v___y_897_;
v___y_891_ = v_key_898_;
goto v___jp_889_;
}
v___jp_899_:
{
if (lean_obj_tag(v___y_900_) == 0)
{
uint64_t v___x_901_; 
v___x_901_ = 1723ULL;
v___y_897_ = v___x_901_;
goto v___jp_896_;
}
else
{
uint64_t v_hash_902_; 
v_hash_902_ = lean_ctor_get_uint64(v___y_900_, sizeof(void*)*2);
v___y_897_ = v_hash_902_;
goto v___jp_896_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg___lam__0___boxed(lean_object* v_c_u2081_904_, lean_object* v_c_u2082_905_){
_start:
{
uint8_t v_res_906_; lean_object* v_r_907_; 
v_res_906_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg___lam__0(v_c_u2081_904_, v_c_u2082_905_);
lean_dec_ref(v_c_u2082_905_);
lean_dec_ref(v_c_u2081_904_);
v_r_907_ = lean_box(v_res_906_);
return v_r_907_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg(lean_object* v_as_908_, size_t v_lo_909_, size_t v_hi_910_, size_t v_i_911_, size_t v_k_912_){
_start:
{
uint8_t v___x_913_; 
v___x_913_ = lean_usize_dec_lt(v_k_912_, v_hi_910_);
if (v___x_913_ == 0)
{
uint8_t v___x_914_; 
v___x_914_ = lean_usize_dec_eq(v_lo_909_, v_hi_910_);
if (v___x_914_ == 0)
{
lean_object* v_as_915_; uint8_t v___x_916_; 
v_as_915_ = lean_array_uswap(v_as_908_, v_i_911_, v_hi_910_);
v___x_916_ = lean_usize_dec_le(v_hi_910_, v_i_911_);
if (v___x_916_ == 0)
{
lean_object* v___x_917_; size_t v___x_918_; size_t v___x_919_; 
v___x_917_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg(v_as_915_, v_lo_909_, v_i_911_, v_lo_909_, v_lo_909_);
v___x_918_ = ((size_t)1ULL);
v___x_919_ = lean_usize_add(v_i_911_, v___x_918_);
v_as_908_ = v___x_917_;
v_lo_909_ = v___x_919_;
v_i_911_ = v___x_919_;
v_k_912_ = v___x_919_;
goto _start;
}
else
{
return v_as_915_;
}
}
else
{
return v_as_908_;
}
}
else
{
lean_object* v___y_922_; uint8_t v___x_934_; 
v___x_934_ = lean_usize_dec_eq(v_k_912_, v_lo_909_);
if (v___x_934_ == 0)
{
v___y_922_ = v_as_908_;
goto v___jp_921_;
}
else
{
size_t v___x_935_; size_t v___x_936_; size_t v___x_937_; size_t v_mid_938_; lean_object* v___y_940_; lean_object* v___y_946_; lean_object* v___x_951_; lean_object* v___x_952_; uint8_t v___x_953_; 
v___x_935_ = lean_usize_sub(v_hi_910_, v_lo_909_);
v___x_936_ = ((size_t)1ULL);
v___x_937_ = lean_usize_shift_right(v___x_935_, v___x_936_);
v_mid_938_ = lean_usize_add(v_lo_909_, v___x_937_);
v___x_951_ = lean_array_uget_borrowed(v_as_908_, v_mid_938_);
v___x_952_ = lean_array_uget_borrowed(v_as_908_, v_lo_909_);
v___x_953_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg___lam__0(v___x_951_, v___x_952_);
if (v___x_953_ == 0)
{
v___y_946_ = v_as_908_;
goto v___jp_945_;
}
else
{
lean_object* v___x_954_; 
v___x_954_ = lean_array_uswap(v_as_908_, v_lo_909_, v_mid_938_);
v___y_946_ = v___x_954_;
goto v___jp_945_;
}
v___jp_939_:
{
lean_object* v___x_941_; lean_object* v___x_942_; uint8_t v___x_943_; 
v___x_941_ = lean_array_uget_borrowed(v___y_940_, v_mid_938_);
v___x_942_ = lean_array_uget_borrowed(v___y_940_, v_hi_910_);
v___x_943_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg___lam__0(v___x_941_, v___x_942_);
if (v___x_943_ == 0)
{
v___y_922_ = v___y_940_;
goto v___jp_921_;
}
else
{
lean_object* v___x_944_; 
v___x_944_ = lean_array_uswap(v___y_940_, v_mid_938_, v_hi_910_);
v___y_922_ = v___x_944_;
goto v___jp_921_;
}
}
v___jp_945_:
{
lean_object* v___x_947_; lean_object* v___x_948_; uint8_t v___x_949_; 
v___x_947_ = lean_array_uget_borrowed(v___y_946_, v_hi_910_);
v___x_948_ = lean_array_uget_borrowed(v___y_946_, v_lo_909_);
v___x_949_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg___lam__0(v___x_947_, v___x_948_);
if (v___x_949_ == 0)
{
v___y_940_ = v___y_946_;
goto v___jp_939_;
}
else
{
lean_object* v___x_950_; 
v___x_950_ = lean_array_uswap(v___y_946_, v_lo_909_, v_hi_910_);
v___y_940_ = v___x_950_;
goto v___jp_939_;
}
}
}
v___jp_921_:
{
lean_object* v___x_923_; lean_object* v___x_924_; uint8_t v___x_925_; 
v___x_923_ = lean_array_uget_borrowed(v___y_922_, v_k_912_);
v___x_924_ = lean_array_uget_borrowed(v___y_922_, v_hi_910_);
v___x_925_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg___lam__0(v___x_923_, v___x_924_);
if (v___x_925_ == 0)
{
size_t v___x_926_; size_t v___x_927_; 
v___x_926_ = ((size_t)1ULL);
v___x_927_ = lean_usize_add(v_k_912_, v___x_926_);
v_as_908_ = v___y_922_;
v_k_912_ = v___x_927_;
goto _start;
}
else
{
lean_object* v___x_929_; size_t v___x_930_; size_t v___x_931_; size_t v___x_932_; 
v___x_929_ = lean_array_uswap(v___y_922_, v_i_911_, v_k_912_);
v___x_930_ = ((size_t)1ULL);
v___x_931_ = lean_usize_add(v_i_911_, v___x_930_);
v___x_932_ = lean_usize_add(v_k_912_, v___x_930_);
v_as_908_ = v___x_929_;
v_i_911_ = v___x_931_;
v_k_912_ = v___x_932_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg___boxed(lean_object* v_as_955_, lean_object* v_lo_956_, lean_object* v_hi_957_, lean_object* v_i_958_, lean_object* v_k_959_){
_start:
{
size_t v_lo_boxed_960_; size_t v_hi_boxed_961_; size_t v_i_boxed_962_; size_t v_k_boxed_963_; lean_object* v_res_964_; 
v_lo_boxed_960_ = lean_unbox_usize(v_lo_956_);
lean_dec(v_lo_956_);
v_hi_boxed_961_ = lean_unbox_usize(v_hi_957_);
lean_dec(v_hi_957_);
v_i_boxed_962_ = lean_unbox_usize(v_i_958_);
lean_dec(v_i_958_);
v_k_boxed_963_ = lean_unbox_usize(v_k_959_);
lean_dec(v_k_959_);
v_res_964_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg(v_as_955_, v_lo_boxed_960_, v_hi_boxed_961_, v_i_boxed_962_, v_k_boxed_963_);
return v_res_964_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___redArg(lean_object* v_a_965_, lean_object* v_x_966_){
_start:
{
if (!lean_is_scalar(v_x_966_))
{
lean_object* v_key_968_; lean_object* v_value_969_; lean_object* v_tail_970_; uint8_t v___x_971_; 
v_key_968_ = lean_ctor_get(v_x_966_, 0);
v_value_969_ = lean_ctor_get(v_x_966_, 1);
v_tail_970_ = lean_ctor_get(v_x_966_, 2);
v___x_971_ = lean_name_eq(v_key_968_, v_a_965_);
if (v___x_971_ == 0)
{
v_x_966_ = v_tail_970_;
goto _start;
}
else
{
lean_object* v___x_973_; 
lean_inc(v_value_969_);
v___x_973_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_973_, 0, v_value_969_);
return v___x_973_;
}
}
else
{
lean_object* v___x_967_; 
v___x_967_ = lean_box(0);
return v___x_967_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___redArg___boxed(lean_object* v_a_974_, lean_object* v_x_975_){
_start:
{
lean_object* v_res_976_; 
v_res_976_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___redArg(v_a_974_, v_x_975_);
lean_dec(v_x_975_);
lean_dec(v_a_974_);
return v_res_976_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg(lean_object* v_m_977_, lean_object* v_a_978_){
_start:
{
lean_object* v_buckets_979_; lean_object* v___x_980_; uint64_t v___y_982_; 
v_buckets_979_ = lean_ctor_get(v_m_977_, 1);
v___x_980_ = lean_array_get_size(v_buckets_979_);
if (lean_obj_tag(v_a_978_) == 0)
{
uint64_t v___x_996_; 
v___x_996_ = 1723ULL;
v___y_982_ = v___x_996_;
goto v___jp_981_;
}
else
{
uint64_t v_hash_997_; 
v_hash_997_ = lean_ctor_get_uint64(v_a_978_, sizeof(void*)*2);
v___y_982_ = v_hash_997_;
goto v___jp_981_;
}
v___jp_981_:
{
uint64_t v___x_983_; uint64_t v___x_984_; uint64_t v_fold_985_; uint64_t v___x_986_; uint64_t v___x_987_; uint64_t v___x_988_; size_t v___x_989_; size_t v___x_990_; size_t v___x_991_; size_t v___x_992_; size_t v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; 
v___x_983_ = 32ULL;
v___x_984_ = lean_uint64_shift_right(v___y_982_, v___x_983_);
v_fold_985_ = lean_uint64_xor(v___y_982_, v___x_984_);
v___x_986_ = 16ULL;
v___x_987_ = lean_uint64_shift_right(v_fold_985_, v___x_986_);
v___x_988_ = lean_uint64_xor(v_fold_985_, v___x_987_);
v___x_989_ = lean_uint64_to_usize(v___x_988_);
v___x_990_ = lean_usize_of_nat(v___x_980_);
v___x_991_ = ((size_t)1ULL);
v___x_992_ = lean_usize_sub(v___x_990_, v___x_991_);
v___x_993_ = lean_usize_land(v___x_989_, v___x_992_);
v___x_994_ = lean_array_uget_borrowed(v_buckets_979_, v___x_993_);
v___x_995_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___redArg(v_a_978_, v___x_994_);
return v___x_995_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg___boxed(lean_object* v_m_998_, lean_object* v_a_999_){
_start:
{
lean_object* v_res_1000_; 
v_res_1000_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg(v_m_998_, v_a_999_);
lean_dec(v_a_999_);
lean_dec_ref(v_m_998_);
return v_res_1000_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg(lean_object* v_b_1002_, lean_object* v_key_1003_, lean_object* v_x_1004_){
_start:
{
lean_object* v_zero_1005_; uint8_t v_isZero_1006_; 
v_zero_1005_ = lean_unsigned_to_nat(0u);
v_isZero_1006_ = lean_nat_dec_eq(v_x_1004_, v_zero_1005_);
if (v_isZero_1006_ == 1)
{
lean_object* v_values_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; 
v_values_1007_ = lean_ctor_get(v_b_1002_, 0);
v___x_1008_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg(v_values_1007_, v_key_1003_);
v___x_1009_ = ((lean_object*)(l_Lean_instInhabitedConstTrie___redArg___closed__0));
v___x_1010_ = l_Lean_ConstTrie_mk___redArg(v_key_1003_, v___x_1008_, v___x_1009_);
lean_dec(v___x_1008_);
return v___x_1010_;
}
else
{
lean_object* v_values_1011_; lean_object* v_children_1012_; lean_object* v___y_1014_; lean_object* v___f_1017_; lean_object* v___y_1019_; lean_object* v___y_1020_; lean_object* v___y_1021_; lean_object* v___y_1022_; lean_object* v___y_1031_; lean_object* v___y_1032_; lean_object* v___y_1033_; lean_object* v___y_1034_; lean_object* v_one_1036_; lean_object* v_n_1037_; lean_object* v___y_1039_; lean_object* v___x_1047_; 
v_values_1011_ = lean_ctor_get(v_b_1002_, 0);
v_children_1012_ = lean_ctor_get(v_b_1002_, 2);
v___f_1017_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg___closed__0));
v_one_1036_ = lean_unsigned_to_nat(1u);
v_n_1037_ = lean_nat_sub(v_x_1004_, v_one_1036_);
v___x_1047_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg(v_children_1012_, v_key_1003_);
if (!lean_is_scalar(v___x_1047_))
{
lean_object* v_val_1049_; 
v_val_1049_ = lean_ctor_get(v___x_1047_, 0);
lean_inc(v_val_1049_);
lean_dec_ref_known(v___x_1047_, 1);
v___y_1039_ = v_val_1049_;
goto v___jp_1038_;
}
else
{
lean_object* v___x_1048_; 
v___x_1048_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4___lam__0___closed__0));
v___y_1039_ = v___x_1048_;
goto v___jp_1038_;
}
v___jp_1013_:
{
lean_object* v___x_1015_; lean_object* v___x_1016_; 
v___x_1015_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg(v_values_1011_, v_key_1003_);
v___x_1016_ = l_Lean_ConstTrie_mk___redArg(v_key_1003_, v___x_1015_, v___y_1014_);
lean_dec(v___x_1015_);
return v___x_1016_;
}
v___jp_1018_:
{
size_t v___x_1023_; lean_object* v___x_1024_; uint8_t v___x_1025_; 
v___x_1023_ = lean_usize_of_nat(v___y_1021_);
v___x_1024_ = lean_usize_to_nat(v___x_1023_);
v___x_1025_ = lean_nat_dec_eq(v___x_1024_, v___y_1021_);
lean_dec(v___x_1024_);
if (v___x_1025_ == 0)
{
lean_object* v___x_1026_; 
v___x_1026_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_1017_, v___y_1021_, v___y_1020_, v___y_1019_, v___y_1022_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_1022_);
lean_dec(v___y_1021_);
v___y_1014_ = v___x_1026_;
goto v___jp_1013_;
}
else
{
size_t v_lo_1027_; size_t v_hi_1028_; lean_object* v___x_1029_; 
lean_dec(v___y_1021_);
v_lo_1027_ = lean_usize_of_nat(v___y_1019_);
lean_dec(v___y_1019_);
v_hi_1028_ = lean_usize_of_nat(v___y_1022_);
lean_dec(v___y_1022_);
v___x_1029_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg(v___y_1020_, v_lo_1027_, v_hi_1028_, v_lo_1027_, v_lo_1027_);
v___y_1014_ = v___x_1029_;
goto v___jp_1013_;
}
}
v___jp_1030_:
{
uint8_t v___x_1035_; 
v___x_1035_ = lean_nat_dec_le(v___y_1034_, v___y_1031_);
if (v___x_1035_ == 0)
{
lean_dec(v___y_1031_);
lean_inc(v___y_1034_);
v___y_1019_ = v___y_1034_;
v___y_1020_ = v___y_1032_;
v___y_1021_ = v___y_1033_;
v___y_1022_ = v___y_1034_;
goto v___jp_1018_;
}
else
{
v___y_1019_ = v___y_1034_;
v___y_1020_ = v___y_1032_;
v___y_1021_ = v___y_1033_;
v___y_1022_ = v___y_1031_;
goto v___jp_1018_;
}
}
v___jp_1038_:
{
size_t v_sz_1040_; size_t v___x_1041_; lean_object* v_children_1042_; lean_object* v___x_1043_; uint8_t v___x_1044_; 
v_sz_1040_ = lean_array_size(v___y_1039_);
v___x_1041_ = ((size_t)0ULL);
v_children_1042_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1___redArg(v_b_1002_, v_n_1037_, v_sz_1040_, v___x_1041_, v___y_1039_);
lean_dec(v_n_1037_);
v___x_1043_ = lean_array_get_size(v_children_1042_);
v___x_1044_ = lean_nat_dec_eq(v___x_1043_, v_zero_1005_);
if (v___x_1044_ == 0)
{
lean_object* v___x_1045_; uint8_t v___x_1046_; 
v___x_1045_ = lean_nat_sub(v___x_1043_, v_one_1036_);
v___x_1046_ = lean_nat_dec_le(v_zero_1005_, v___x_1045_);
if (v___x_1046_ == 0)
{
lean_inc(v___x_1045_);
v___y_1031_ = v___x_1045_;
v___y_1032_ = v_children_1042_;
v___y_1033_ = v___x_1043_;
v___y_1034_ = v___x_1045_;
goto v___jp_1030_;
}
else
{
v___y_1031_ = v___x_1045_;
v___y_1032_ = v_children_1042_;
v___y_1033_ = v___x_1043_;
v___y_1034_ = v_zero_1005_;
goto v___jp_1030_;
}
}
else
{
v___y_1014_ = v_children_1042_;
goto v___jp_1013_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1___redArg(lean_object* v_b_1050_, lean_object* v_n_1051_, size_t v_sz_1052_, size_t v_i_1053_, lean_object* v_bs_1054_){
_start:
{
uint8_t v___x_1055_; 
v___x_1055_ = lean_usize_dec_lt(v_i_1053_, v_sz_1052_);
if (v___x_1055_ == 0)
{
return v_bs_1054_;
}
else
{
lean_object* v_v_1056_; lean_object* v___x_1057_; lean_object* v_bs_x27_1058_; lean_object* v___x_1059_; size_t v___x_1060_; size_t v___x_1061_; lean_object* v___x_1062_; 
v_v_1056_ = lean_array_uget(v_bs_1054_, v_i_1053_);
v___x_1057_ = lean_unsigned_to_nat(0u);
v_bs_x27_1058_ = lean_array_uset(v_bs_1054_, v_i_1053_, v___x_1057_);
v___x_1059_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg(v_b_1050_, v_v_1056_, v_n_1051_);
v___x_1060_ = ((size_t)1ULL);
v___x_1061_ = lean_usize_add(v_i_1053_, v___x_1060_);
v___x_1062_ = lean_array_uset(v_bs_x27_1058_, v_i_1053_, v___x_1059_);
v_i_1053_ = v___x_1061_;
v_bs_1054_ = v___x_1062_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1___redArg___boxed(lean_object* v_b_1064_, lean_object* v_n_1065_, lean_object* v_sz_1066_, lean_object* v_i_1067_, lean_object* v_bs_1068_){
_start:
{
size_t v_sz_boxed_1069_; size_t v_i_boxed_1070_; lean_object* v_res_1071_; 
v_sz_boxed_1069_ = lean_unbox_usize(v_sz_1066_);
lean_dec(v_sz_1066_);
v_i_boxed_1070_ = lean_unbox_usize(v_i_1067_);
lean_dec(v_i_1067_);
v_res_1071_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1___redArg(v_b_1064_, v_n_1065_, v_sz_boxed_1069_, v_i_boxed_1070_, v_bs_1068_);
lean_dec(v_n_1065_);
lean_dec_ref(v_b_1064_);
return v_res_1071_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg___boxed(lean_object* v_b_1072_, lean_object* v_key_1073_, lean_object* v_x_1074_){
_start:
{
lean_object* v_res_1075_; 
v_res_1075_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg(v_b_1072_, v_key_1073_, v_x_1074_);
lean_dec(v_x_1074_);
lean_dec_ref(v_b_1072_);
return v_res_1075_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie(lean_object* v_00_u03b1_1076_, lean_object* v_b_1077_, lean_object* v_key_1078_, lean_object* v_x_1079_){
_start:
{
lean_object* v___x_1080_; 
v___x_1080_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg(v_b_1077_, v_key_1078_, v_x_1079_);
return v___x_1080_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___boxed(lean_object* v_00_u03b1_1081_, lean_object* v_b_1082_, lean_object* v_key_1083_, lean_object* v_x_1084_){
_start:
{
lean_object* v_res_1085_; 
v_res_1085_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie(v_00_u03b1_1081_, v_b_1082_, v_key_1083_, v_x_1084_);
lean_dec(v_x_1084_);
lean_dec_ref(v_b_1082_);
return v_res_1085_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0(lean_object* v_00_u03b2_1086_, lean_object* v_m_1087_, lean_object* v_a_1088_){
_start:
{
lean_object* v___x_1089_; 
v___x_1089_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg(v_m_1087_, v_a_1088_);
return v___x_1089_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___boxed(lean_object* v_00_u03b2_1090_, lean_object* v_m_1091_, lean_object* v_a_1092_){
_start:
{
lean_object* v_res_1093_; 
v_res_1093_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0(v_00_u03b2_1090_, v_m_1091_, v_a_1092_);
lean_dec(v_a_1092_);
lean_dec_ref(v_m_1091_);
return v_res_1093_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1(lean_object* v_00_u03b1_1094_, lean_object* v_b_1095_, lean_object* v_n_1096_, size_t v_sz_1097_, size_t v_i_1098_, lean_object* v_bs_1099_){
_start:
{
lean_object* v___x_1100_; 
v___x_1100_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1___redArg(v_b_1095_, v_n_1096_, v_sz_1097_, v_i_1098_, v_bs_1099_);
return v___x_1100_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1___boxed(lean_object* v_00_u03b1_1101_, lean_object* v_b_1102_, lean_object* v_n_1103_, lean_object* v_sz_1104_, lean_object* v_i_1105_, lean_object* v_bs_1106_){
_start:
{
size_t v_sz_boxed_1107_; size_t v_i_boxed_1108_; lean_object* v_res_1109_; 
v_sz_boxed_1107_ = lean_unbox_usize(v_sz_1104_);
lean_dec(v_sz_1104_);
v_i_boxed_1108_ = lean_unbox_usize(v_i_1105_);
lean_dec(v_i_1105_);
v_res_1109_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1(v_00_u03b1_1101_, v_b_1102_, v_n_1103_, v_sz_boxed_1107_, v_i_boxed_1108_, v_bs_1106_);
lean_dec(v_n_1103_);
lean_dec_ref(v_b_1102_);
return v_res_1109_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2(lean_object* v_00_u03b1_1110_, lean_object* v_n_1111_, lean_object* v_as_1112_, size_t v_lo_1113_, size_t v_hi_1114_, size_t v_i_1115_, size_t v_k_1116_, lean_object* v_hli_1117_, lean_object* v_hik_1118_, lean_object* v_hkh_1119_, lean_object* v_hhn_1120_){
_start:
{
lean_object* v___x_1121_; 
v___x_1121_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg(v_as_1112_, v_lo_1113_, v_hi_1114_, v_i_1115_, v_k_1116_);
return v___x_1121_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___boxed(lean_object* v_00_u03b1_1122_, lean_object* v_n_1123_, lean_object* v_as_1124_, lean_object* v_lo_1125_, lean_object* v_hi_1126_, lean_object* v_i_1127_, lean_object* v_k_1128_, lean_object* v_hli_1129_, lean_object* v_hik_1130_, lean_object* v_hkh_1131_, lean_object* v_hhn_1132_){
_start:
{
size_t v_lo_boxed_1133_; size_t v_hi_boxed_1134_; size_t v_i_boxed_1135_; size_t v_k_boxed_1136_; lean_object* v_res_1137_; 
v_lo_boxed_1133_ = lean_unbox_usize(v_lo_1125_);
lean_dec(v_lo_1125_);
v_hi_boxed_1134_ = lean_unbox_usize(v_hi_1126_);
lean_dec(v_hi_1126_);
v_i_boxed_1135_ = lean_unbox_usize(v_i_1127_);
lean_dec(v_i_1127_);
v_k_boxed_1136_ = lean_unbox_usize(v_k_1128_);
lean_dec(v_k_1128_);
v_res_1137_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2(v_00_u03b1_1122_, v_n_1123_, v_as_1124_, v_lo_boxed_1133_, v_hi_boxed_1134_, v_i_boxed_1135_, v_k_boxed_1136_, v_hli_1129_, v_hik_1130_, v_hkh_1131_, v_hhn_1132_);
lean_dec(v_n_1123_);
return v_res_1137_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0(lean_object* v_00_u03b2_1138_, lean_object* v_a_1139_, lean_object* v_x_1140_){
_start:
{
lean_object* v___x_1141_; 
v___x_1141_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___redArg(v_a_1139_, v_x_1140_);
return v___x_1141_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1142_, lean_object* v_a_1143_, lean_object* v_x_1144_){
_start:
{
lean_object* v_res_1145_; 
v_res_1145_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0(v_00_u03b2_1142_, v_a_1143_, v_x_1144_);
lean_dec(v_x_1144_);
lean_dec(v_a_1143_);
return v_res_1145_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound_spec__0(lean_object* v_as_1146_, size_t v_i_1147_, size_t v_stop_1148_, lean_object* v_b_1149_){
_start:
{
lean_object* v___y_1151_; uint8_t v___x_1155_; 
v___x_1155_ = lean_usize_dec_eq(v_i_1147_, v_stop_1148_);
if (v___x_1155_ == 0)
{
lean_object* v___x_1156_; lean_object* v___x_1157_; uint8_t v___x_1158_; 
v___x_1156_ = lean_array_uget_borrowed(v_as_1146_, v_i_1147_);
v___x_1157_ = l_Lean_Name_getNumParts(v___x_1156_);
v___x_1158_ = lean_nat_dec_le(v_b_1149_, v___x_1157_);
if (v___x_1158_ == 0)
{
lean_dec(v___x_1157_);
v___y_1151_ = v_b_1149_;
goto v___jp_1150_;
}
else
{
lean_dec(v_b_1149_);
v___y_1151_ = v___x_1157_;
goto v___jp_1150_;
}
}
else
{
return v_b_1149_;
}
v___jp_1150_:
{
size_t v___x_1152_; size_t v___x_1153_; 
v___x_1152_ = ((size_t)1ULL);
v___x_1153_ = lean_usize_add(v_i_1147_, v___x_1152_);
v_i_1147_ = v___x_1153_;
v_b_1149_ = v___y_1151_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound_spec__0___boxed(lean_object* v_as_1159_, lean_object* v_i_1160_, lean_object* v_stop_1161_, lean_object* v_b_1162_){
_start:
{
size_t v_i_boxed_1163_; size_t v_stop_boxed_1164_; lean_object* v_res_1165_; 
v_i_boxed_1163_ = lean_unbox_usize(v_i_1160_);
lean_dec(v_i_1160_);
v_stop_boxed_1164_ = lean_unbox_usize(v_stop_1161_);
lean_dec(v_stop_1161_);
v_res_1165_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound_spec__0(v_as_1159_, v_i_boxed_1163_, v_stop_boxed_1164_, v_b_1162_);
lean_dec_ref(v_as_1159_);
return v_res_1165_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound(lean_object* v_names_1166_){
_start:
{
lean_object* v___x_1167_; lean_object* v___x_1168_; uint8_t v___x_1169_; 
v___x_1167_ = lean_unsigned_to_nat(0u);
v___x_1168_ = lean_array_get_size(v_names_1166_);
v___x_1169_ = lean_nat_dec_lt(v___x_1167_, v___x_1168_);
if (v___x_1169_ == 0)
{
return v___x_1167_;
}
else
{
size_t v___x_1170_; size_t v___x_1171_; lean_object* v___x_1172_; 
v___x_1170_ = ((size_t)0ULL);
v___x_1171_ = lean_usize_of_nat(v___x_1168_);
v___x_1172_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound_spec__0(v_names_1166_, v___x_1170_, v___x_1171_, v___x_1167_);
return v___x_1172_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound___boxed(lean_object* v_names_1173_){
_start:
{
lean_object* v_res_1174_; 
v_res_1174_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound(v_names_1173_);
lean_dec_ref(v_names_1173_);
return v_res_1174_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0_spec__0___redArg(lean_object* v_a_1175_, lean_object* v_b_1176_, lean_object* v_x_1177_){
_start:
{
if (!lean_is_scalar(v_x_1177_))
{
lean_object* v_key_1178_; lean_object* v_value_1179_; lean_object* v_tail_1180_; lean_object* v___x_1182_; uint8_t v_isShared_1183_; uint8_t v_isSharedCheck_1192_; 
v_key_1178_ = lean_ctor_get(v_x_1177_, 0);
v_value_1179_ = lean_ctor_get(v_x_1177_, 1);
v_tail_1180_ = lean_ctor_get(v_x_1177_, 2);
v_isSharedCheck_1192_ = !lean_is_exclusive(v_x_1177_);
if (v_isSharedCheck_1192_ == 0)
{
v___x_1182_ = v_x_1177_;
v_isShared_1183_ = v_isSharedCheck_1192_;
goto v_resetjp_1181_;
}
else
{
lean_inc(v_tail_1180_);
lean_inc(v_value_1179_);
lean_inc(v_key_1178_);
lean_dec(v_x_1177_);
v___x_1182_ = lean_box(0);
v_isShared_1183_ = v_isSharedCheck_1192_;
goto v_resetjp_1181_;
}
v_resetjp_1181_:
{
uint8_t v___x_1184_; 
v___x_1184_ = lean_name_eq(v_key_1178_, v_a_1175_);
if (v___x_1184_ == 0)
{
lean_object* v___x_1185_; lean_object* v___x_1187_; 
v___x_1185_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0_spec__0___redArg(v_a_1175_, v_b_1176_, v_tail_1180_);
if (v_isShared_1183_ == 0)
{
lean_ctor_set(v___x_1182_, 2, v___x_1185_);
v___x_1187_ = v___x_1182_;
goto v_reusejp_1186_;
}
else
{
lean_object* v_reuseFailAlloc_1188_; 
v_reuseFailAlloc_1188_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1188_, 0, v_key_1178_);
lean_ctor_set(v_reuseFailAlloc_1188_, 1, v_value_1179_);
lean_ctor_set(v_reuseFailAlloc_1188_, 2, v___x_1185_);
v___x_1187_ = v_reuseFailAlloc_1188_;
goto v_reusejp_1186_;
}
v_reusejp_1186_:
{
return v___x_1187_;
}
}
else
{
lean_object* v___x_1190_; 
lean_dec(v_value_1179_);
lean_dec(v_key_1178_);
if (v_isShared_1183_ == 0)
{
lean_ctor_set(v___x_1182_, 1, v_b_1176_);
lean_ctor_set(v___x_1182_, 0, v_a_1175_);
v___x_1190_ = v___x_1182_;
goto v_reusejp_1189_;
}
else
{
lean_object* v_reuseFailAlloc_1191_; 
v_reuseFailAlloc_1191_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1191_, 0, v_a_1175_);
lean_ctor_set(v_reuseFailAlloc_1191_, 1, v_b_1176_);
lean_ctor_set(v_reuseFailAlloc_1191_, 2, v_tail_1180_);
v___x_1190_ = v_reuseFailAlloc_1191_;
goto v_reusejp_1189_;
}
v_reusejp_1189_:
{
return v___x_1190_;
}
}
}
}
else
{
lean_dec(v_b_1176_);
lean_dec(v_a_1175_);
return v_x_1177_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0___redArg(lean_object* v_m_1193_, lean_object* v_a_1194_, lean_object* v_b_1195_){
_start:
{
lean_object* v_size_1196_; lean_object* v_buckets_1197_; lean_object* v___x_1199_; uint8_t v_isShared_1200_; uint8_t v_isSharedCheck_1243_; 
v_size_1196_ = lean_ctor_get(v_m_1193_, 0);
v_buckets_1197_ = lean_ctor_get(v_m_1193_, 1);
v_isSharedCheck_1243_ = !lean_is_exclusive(v_m_1193_);
if (v_isSharedCheck_1243_ == 0)
{
v___x_1199_ = v_m_1193_;
v_isShared_1200_ = v_isSharedCheck_1243_;
goto v_resetjp_1198_;
}
else
{
lean_inc(v_buckets_1197_);
lean_inc(v_size_1196_);
lean_dec(v_m_1193_);
v___x_1199_ = lean_box(0);
v_isShared_1200_ = v_isSharedCheck_1243_;
goto v_resetjp_1198_;
}
v_resetjp_1198_:
{
lean_object* v___x_1201_; uint64_t v___y_1203_; 
v___x_1201_ = lean_array_get_size(v_buckets_1197_);
if (lean_obj_tag(v_a_1194_) == 0)
{
uint64_t v___x_1241_; 
v___x_1241_ = 1723ULL;
v___y_1203_ = v___x_1241_;
goto v___jp_1202_;
}
else
{
uint64_t v_hash_1242_; 
v_hash_1242_ = lean_ctor_get_uint64(v_a_1194_, sizeof(void*)*2);
v___y_1203_ = v_hash_1242_;
goto v___jp_1202_;
}
v___jp_1202_:
{
uint64_t v___x_1204_; uint64_t v___x_1205_; uint64_t v_fold_1206_; uint64_t v___x_1207_; uint64_t v___x_1208_; uint64_t v___x_1209_; size_t v___x_1210_; size_t v___x_1211_; size_t v___x_1212_; size_t v___x_1213_; size_t v___x_1214_; lean_object* v_bkt_1215_; uint8_t v___x_1216_; 
v___x_1204_ = 32ULL;
v___x_1205_ = lean_uint64_shift_right(v___y_1203_, v___x_1204_);
v_fold_1206_ = lean_uint64_xor(v___y_1203_, v___x_1205_);
v___x_1207_ = 16ULL;
v___x_1208_ = lean_uint64_shift_right(v_fold_1206_, v___x_1207_);
v___x_1209_ = lean_uint64_xor(v_fold_1206_, v___x_1208_);
v___x_1210_ = lean_uint64_to_usize(v___x_1209_);
v___x_1211_ = lean_usize_of_nat(v___x_1201_);
v___x_1212_ = ((size_t)1ULL);
v___x_1213_ = lean_usize_sub(v___x_1211_, v___x_1212_);
v___x_1214_ = lean_usize_land(v___x_1210_, v___x_1213_);
v_bkt_1215_ = lean_array_uget_borrowed(v_buckets_1197_, v___x_1214_);
v___x_1216_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg(v_a_1194_, v_bkt_1215_);
if (v___x_1216_ == 0)
{
lean_object* v___x_1217_; lean_object* v_size_x27_1218_; lean_object* v___x_1219_; lean_object* v_buckets_x27_1220_; lean_object* v___x_1221_; lean_object* v___x_1222_; lean_object* v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; uint8_t v___x_1226_; 
v___x_1217_ = lean_unsigned_to_nat(1u);
v_size_x27_1218_ = lean_nat_add(v_size_1196_, v___x_1217_);
lean_dec(v_size_1196_);
lean_inc(v_bkt_1215_);
v___x_1219_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1219_, 0, v_a_1194_);
lean_ctor_set(v___x_1219_, 1, v_b_1195_);
lean_ctor_set(v___x_1219_, 2, v_bkt_1215_);
v_buckets_x27_1220_ = lean_array_uset(v_buckets_1197_, v___x_1214_, v___x_1219_);
v___x_1221_ = lean_unsigned_to_nat(4u);
v___x_1222_ = lean_nat_mul(v_size_x27_1218_, v___x_1221_);
v___x_1223_ = lean_unsigned_to_nat(3u);
v___x_1224_ = lean_nat_div(v___x_1222_, v___x_1223_);
lean_dec(v___x_1222_);
v___x_1225_ = lean_array_get_size(v_buckets_x27_1220_);
v___x_1226_ = lean_nat_dec_le(v___x_1224_, v___x_1225_);
lean_dec(v___x_1224_);
if (v___x_1226_ == 0)
{
lean_object* v_val_1227_; lean_object* v___x_1229_; 
v_val_1227_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2___redArg(v_buckets_x27_1220_);
if (v_isShared_1200_ == 0)
{
lean_ctor_set(v___x_1199_, 1, v_val_1227_);
lean_ctor_set(v___x_1199_, 0, v_size_x27_1218_);
v___x_1229_ = v___x_1199_;
goto v_reusejp_1228_;
}
else
{
lean_object* v_reuseFailAlloc_1230_; 
v_reuseFailAlloc_1230_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1230_, 0, v_size_x27_1218_);
lean_ctor_set(v_reuseFailAlloc_1230_, 1, v_val_1227_);
v___x_1229_ = v_reuseFailAlloc_1230_;
goto v_reusejp_1228_;
}
v_reusejp_1228_:
{
return v___x_1229_;
}
}
else
{
lean_object* v___x_1232_; 
if (v_isShared_1200_ == 0)
{
lean_ctor_set(v___x_1199_, 1, v_buckets_x27_1220_);
lean_ctor_set(v___x_1199_, 0, v_size_x27_1218_);
v___x_1232_ = v___x_1199_;
goto v_reusejp_1231_;
}
else
{
lean_object* v_reuseFailAlloc_1233_; 
v_reuseFailAlloc_1233_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1233_, 0, v_size_x27_1218_);
lean_ctor_set(v_reuseFailAlloc_1233_, 1, v_buckets_x27_1220_);
v___x_1232_ = v_reuseFailAlloc_1233_;
goto v_reusejp_1231_;
}
v_reusejp_1231_:
{
return v___x_1232_;
}
}
}
else
{
lean_object* v___x_1234_; lean_object* v_buckets_x27_1235_; lean_object* v___x_1236_; lean_object* v___x_1237_; lean_object* v___x_1239_; 
lean_inc(v_bkt_1215_);
v___x_1234_ = lean_box(0);
v_buckets_x27_1235_ = lean_array_uset(v_buckets_1197_, v___x_1214_, v___x_1234_);
v___x_1236_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0_spec__0___redArg(v_a_1194_, v_b_1195_, v_bkt_1215_);
v___x_1237_ = lean_array_uset(v_buckets_x27_1235_, v___x_1214_, v___x_1236_);
if (v_isShared_1200_ == 0)
{
lean_ctor_set(v___x_1199_, 1, v___x_1237_);
v___x_1239_ = v___x_1199_;
goto v_reusejp_1238_;
}
else
{
lean_object* v_reuseFailAlloc_1240_; 
v_reuseFailAlloc_1240_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1240_, 0, v_size_1196_);
lean_ctor_set(v_reuseFailAlloc_1240_, 1, v___x_1237_);
v___x_1239_ = v_reuseFailAlloc_1240_;
goto v_reusejp_1238_;
}
v_reusejp_1238_:
{
return v___x_1239_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go___redArg(lean_object* v_names_1244_, lean_object* v_vals_1245_, lean_object* v_i_1246_, lean_object* v_b_1247_){
_start:
{
lean_object* v___x_1248_; uint8_t v___x_1249_; 
v___x_1248_ = lean_array_get_size(v_names_1244_);
v___x_1249_ = lean_nat_dec_lt(v_i_1246_, v___x_1248_);
if (v___x_1249_ == 0)
{
lean_dec(v_i_1246_);
return v_b_1247_;
}
else
{
lean_object* v___x_1250_; uint8_t v___x_1251_; 
v___x_1250_ = lean_array_get_size(v_vals_1245_);
v___x_1251_ = lean_nat_dec_lt(v_i_1246_, v___x_1250_);
if (v___x_1251_ == 0)
{
lean_dec(v_i_1246_);
return v_b_1247_;
}
else
{
lean_object* v_values_1252_; lean_object* v_seen_1253_; lean_object* v_children_1254_; lean_object* v___x_1256_; uint8_t v_isShared_1257_; uint8_t v_isSharedCheck_1268_; 
v_values_1252_ = lean_ctor_get(v_b_1247_, 0);
v_seen_1253_ = lean_ctor_get(v_b_1247_, 1);
v_children_1254_ = lean_ctor_get(v_b_1247_, 2);
v_isSharedCheck_1268_ = !lean_is_exclusive(v_b_1247_);
if (v_isSharedCheck_1268_ == 0)
{
v___x_1256_ = v_b_1247_;
v_isShared_1257_ = v_isSharedCheck_1268_;
goto v_resetjp_1255_;
}
else
{
lean_inc(v_children_1254_);
lean_inc(v_seen_1253_);
lean_inc(v_values_1252_);
lean_dec(v_b_1247_);
v___x_1256_ = lean_box(0);
v_isShared_1257_ = v_isSharedCheck_1268_;
goto v_resetjp_1255_;
}
v_resetjp_1255_:
{
lean_object* v___x_1258_; lean_object* v___x_1259_; lean_object* v___x_1260_; lean_object* v_b_1262_; 
v___x_1258_ = lean_array_fget_borrowed(v_names_1244_, v_i_1246_);
v___x_1259_ = lean_array_fget_borrowed(v_vals_1245_, v_i_1246_);
lean_inc(v___x_1259_);
lean_inc(v___x_1258_);
v___x_1260_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0___redArg(v_values_1252_, v___x_1258_, v___x_1259_);
if (v_isShared_1257_ == 0)
{
lean_ctor_set(v___x_1256_, 0, v___x_1260_);
v_b_1262_ = v___x_1256_;
goto v_reusejp_1261_;
}
else
{
lean_object* v_reuseFailAlloc_1267_; 
v_reuseFailAlloc_1267_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1267_, 0, v___x_1260_);
lean_ctor_set(v_reuseFailAlloc_1267_, 1, v_seen_1253_);
lean_ctor_set(v_reuseFailAlloc_1267_, 2, v_children_1254_);
v_b_1262_ = v_reuseFailAlloc_1267_;
goto v_reusejp_1261_;
}
v_reusejp_1261_:
{
lean_object* v___x_1263_; lean_object* v___x_1264_; lean_object* v___x_1265_; 
v___x_1263_ = lean_unsigned_to_nat(1u);
v___x_1264_ = lean_nat_add(v_i_1246_, v___x_1263_);
lean_dec(v_i_1246_);
lean_inc(v___x_1258_);
v___x_1265_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName___redArg(v_b_1262_, v___x_1258_);
v_i_1246_ = v___x_1264_;
v_b_1247_ = v___x_1265_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go___redArg___boxed(lean_object* v_names_1269_, lean_object* v_vals_1270_, lean_object* v_i_1271_, lean_object* v_b_1272_){
_start:
{
lean_object* v_res_1273_; 
v_res_1273_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go___redArg(v_names_1269_, v_vals_1270_, v_i_1271_, v_b_1272_);
lean_dec_ref(v_vals_1270_);
lean_dec_ref(v_names_1269_);
return v_res_1273_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go(lean_object* v_00_u03b1_1274_, lean_object* v_names_1275_, lean_object* v_vals_1276_, lean_object* v_i_1277_, lean_object* v_b_1278_){
_start:
{
lean_object* v___x_1279_; 
v___x_1279_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go___redArg(v_names_1275_, v_vals_1276_, v_i_1277_, v_b_1278_);
return v___x_1279_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go___boxed(lean_object* v_00_u03b1_1280_, lean_object* v_names_1281_, lean_object* v_vals_1282_, lean_object* v_i_1283_, lean_object* v_b_1284_){
_start:
{
lean_object* v_res_1285_; 
v_res_1285_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go(v_00_u03b1_1280_, v_names_1281_, v_vals_1282_, v_i_1283_, v_b_1284_);
lean_dec_ref(v_vals_1282_);
lean_dec_ref(v_names_1281_);
return v_res_1285_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0(lean_object* v_00_u03b2_1286_, lean_object* v_m_1287_, lean_object* v_a_1288_, lean_object* v_b_1289_){
_start:
{
lean_object* v___x_1290_; 
v___x_1290_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0___redArg(v_m_1287_, v_a_1288_, v_b_1289_);
return v___x_1290_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0_spec__0(lean_object* v_00_u03b2_1291_, lean_object* v_a_1292_, lean_object* v_b_1293_, lean_object* v_x_1294_){
_start:
{
lean_object* v___x_1295_; 
v___x_1295_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0_spec__0___redArg(v_a_1292_, v_b_1293_, v_x_1294_);
return v___x_1295_;
}
}
static lean_object* _init_l_Lean_ConstTrie_ofArrays___redArg___closed__0(void){
_start:
{
lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; 
v___x_1296_ = lean_box(0);
v___x_1297_ = lean_unsigned_to_nat(16u);
v___x_1298_ = lean_mk_array(v___x_1297_, v___x_1296_);
return v___x_1298_;
}
}
static lean_object* _init_l_Lean_ConstTrie_ofArrays___redArg___closed__1(void){
_start:
{
lean_object* v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; 
v___x_1299_ = lean_obj_once(&l_Lean_ConstTrie_ofArrays___redArg___closed__0, &l_Lean_ConstTrie_ofArrays___redArg___closed__0_once, _init_l_Lean_ConstTrie_ofArrays___redArg___closed__0);
v___x_1300_ = lean_unsigned_to_nat(0u);
v___x_1301_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1301_, 0, v___x_1300_);
lean_ctor_set(v___x_1301_, 1, v___x_1299_);
return v___x_1301_;
}
}
static lean_object* _init_l_Lean_ConstTrie_ofArrays___redArg___closed__2(void){
_start:
{
lean_object* v___x_1302_; lean_object* v___x_1303_; 
v___x_1302_ = lean_obj_once(&l_Lean_ConstTrie_ofArrays___redArg___closed__1, &l_Lean_ConstTrie_ofArrays___redArg___closed__1_once, _init_l_Lean_ConstTrie_ofArrays___redArg___closed__1);
v___x_1303_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1303_, 0, v___x_1302_);
lean_ctor_set(v___x_1303_, 1, v___x_1302_);
lean_ctor_set(v___x_1303_, 2, v___x_1302_);
return v___x_1303_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofArrays___redArg(lean_object* v_names_1304_, lean_object* v_vals_1305_){
_start:
{
lean_object* v___x_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___x_1310_; lean_object* v___x_1311_; 
v___x_1306_ = lean_unsigned_to_nat(0u);
v___x_1307_ = lean_obj_once(&l_Lean_ConstTrie_ofArrays___redArg___closed__2, &l_Lean_ConstTrie_ofArrays___redArg___closed__2_once, _init_l_Lean_ConstTrie_ofArrays___redArg___closed__2);
v___x_1308_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go___redArg(v_names_1304_, v_vals_1305_, v___x_1306_, v___x_1307_);
v___x_1309_ = lean_box(0);
v___x_1310_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound(v_names_1304_);
v___x_1311_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg(v___x_1308_, v___x_1309_, v___x_1310_);
lean_dec(v___x_1310_);
lean_dec_ref(v___x_1308_);
return v___x_1311_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofArrays___redArg___boxed(lean_object* v_names_1312_, lean_object* v_vals_1313_){
_start:
{
lean_object* v_res_1314_; 
v_res_1314_ = l_Lean_ConstTrie_ofArrays___redArg(v_names_1312_, v_vals_1313_);
lean_dec_ref(v_vals_1313_);
lean_dec_ref(v_names_1312_);
return v_res_1314_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofArrays(lean_object* v_00_u03b1_1315_, lean_object* v_names_1316_, lean_object* v_vals_1317_){
_start:
{
lean_object* v___x_1318_; 
v___x_1318_ = l_Lean_ConstTrie_ofArrays___redArg(v_names_1316_, v_vals_1317_);
return v___x_1318_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofArrays___boxed(lean_object* v_00_u03b1_1319_, lean_object* v_names_1320_, lean_object* v_vals_1321_){
_start:
{
lean_object* v_res_1322_; 
v_res_1322_ = l_Lean_ConstTrie_ofArrays(v_00_u03b1_1319_, v_names_1320_, v_vals_1321_);
lean_dec_ref(v_vals_1321_);
lean_dec_ref(v_names_1320_);
return v_res_1322_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_ofNames_spec__0(lean_object* v_as_1323_, size_t v_sz_1324_, size_t v_i_1325_, lean_object* v_b_1326_){
_start:
{
uint8_t v___x_1327_; 
v___x_1327_ = lean_usize_dec_lt(v_i_1325_, v_sz_1324_);
if (v___x_1327_ == 0)
{
return v_b_1326_;
}
else
{
lean_object* v_values_1328_; lean_object* v_seen_1329_; lean_object* v_children_1330_; lean_object* v___x_1332_; uint8_t v_isShared_1333_; uint8_t v_isSharedCheck_1344_; 
v_values_1328_ = lean_ctor_get(v_b_1326_, 0);
v_seen_1329_ = lean_ctor_get(v_b_1326_, 1);
v_children_1330_ = lean_ctor_get(v_b_1326_, 2);
v_isSharedCheck_1344_ = !lean_is_exclusive(v_b_1326_);
if (v_isSharedCheck_1344_ == 0)
{
v___x_1332_ = v_b_1326_;
v_isShared_1333_ = v_isSharedCheck_1344_;
goto v_resetjp_1331_;
}
else
{
lean_inc(v_children_1330_);
lean_inc(v_seen_1329_);
lean_inc(v_values_1328_);
lean_dec(v_b_1326_);
v___x_1332_ = lean_box(0);
v_isShared_1333_ = v_isSharedCheck_1344_;
goto v_resetjp_1331_;
}
v_resetjp_1331_:
{
lean_object* v_a_1334_; lean_object* v___x_1335_; lean_object* v___x_1336_; lean_object* v___x_1338_; 
v_a_1334_ = lean_array_uget_borrowed(v_as_1323_, v_i_1325_);
v___x_1335_ = lean_box(0);
lean_inc(v_a_1334_);
v___x_1336_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0___redArg(v_values_1328_, v_a_1334_, v___x_1335_);
if (v_isShared_1333_ == 0)
{
lean_ctor_set(v___x_1332_, 0, v___x_1336_);
v___x_1338_ = v___x_1332_;
goto v_reusejp_1337_;
}
else
{
lean_object* v_reuseFailAlloc_1343_; 
v_reuseFailAlloc_1343_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1343_, 0, v___x_1336_);
lean_ctor_set(v_reuseFailAlloc_1343_, 1, v_seen_1329_);
lean_ctor_set(v_reuseFailAlloc_1343_, 2, v_children_1330_);
v___x_1338_ = v_reuseFailAlloc_1343_;
goto v_reusejp_1337_;
}
v_reusejp_1337_:
{
lean_object* v___x_1339_; size_t v___x_1340_; size_t v___x_1341_; 
lean_inc(v_a_1334_);
v___x_1339_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName___redArg(v___x_1338_, v_a_1334_);
v___x_1340_ = ((size_t)1ULL);
v___x_1341_ = lean_usize_add(v_i_1325_, v___x_1340_);
v_i_1325_ = v___x_1341_;
v_b_1326_ = v___x_1339_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_ofNames_spec__0___boxed(lean_object* v_as_1345_, lean_object* v_sz_1346_, lean_object* v_i_1347_, lean_object* v_b_1348_){
_start:
{
size_t v_sz_boxed_1349_; size_t v_i_boxed_1350_; lean_object* v_res_1351_; 
v_sz_boxed_1349_ = lean_unbox_usize(v_sz_1346_);
lean_dec(v_sz_1346_);
v_i_boxed_1350_ = lean_unbox_usize(v_i_1347_);
lean_dec(v_i_1347_);
v_res_1351_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_ofNames_spec__0(v_as_1345_, v_sz_boxed_1349_, v_i_boxed_1350_, v_b_1348_);
lean_dec_ref(v_as_1345_);
return v_res_1351_;
}
}
static lean_object* _init_l_Lean_ConstTrie_ofNames___closed__0(void){
_start:
{
lean_object* v___x_1352_; lean_object* v_b_1353_; 
v___x_1352_ = lean_obj_once(&l_Lean_ConstTrie_ofArrays___redArg___closed__1, &l_Lean_ConstTrie_ofArrays___redArg___closed__1_once, _init_l_Lean_ConstTrie_ofArrays___redArg___closed__1);
v_b_1353_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_b_1353_, 0, v___x_1352_);
lean_ctor_set(v_b_1353_, 1, v___x_1352_);
lean_ctor_set(v_b_1353_, 2, v___x_1352_);
return v_b_1353_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofNames(lean_object* v_names_1354_){
_start:
{
lean_object* v_b_1355_; size_t v_sz_1356_; size_t v___x_1357_; lean_object* v___x_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; 
v_b_1355_ = lean_obj_once(&l_Lean_ConstTrie_ofNames___closed__0, &l_Lean_ConstTrie_ofNames___closed__0_once, _init_l_Lean_ConstTrie_ofNames___closed__0);
v_sz_1356_ = lean_array_size(v_names_1354_);
v___x_1357_ = ((size_t)0ULL);
v___x_1358_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_ofNames_spec__0(v_names_1354_, v_sz_1356_, v___x_1357_, v_b_1355_);
v___x_1359_ = lean_box(0);
v___x_1360_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound(v_names_1354_);
v___x_1361_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg(v___x_1358_, v___x_1359_, v___x_1360_);
lean_dec(v___x_1360_);
lean_dec_ref(v___x_1358_);
return v___x_1361_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofNames___boxed(lean_object* v_names_1362_){
_start:
{
lean_object* v_res_1363_; 
v_res_1363_ = l_Lean_ConstTrie_ofNames(v_names_1362_);
lean_dec_ref(v_names_1362_);
return v_res_1363_;
}
}
static lean_object* _init_l___private_Lean_ConstTrie_0__Lean_LookupCacheImpl(void){
_start:
{
lean_object* v___x_1364_; 
v___x_1364_ = lean_box(0);
return v___x_1364_;
}
}
LEAN_EXPORT lean_object* l_Lean_LookupCache_new___boxed(lean_object* v_a_00___x40___internal___hyg_1366_){
_start:
{
lean_object* v_res_1367_; 
v_res_1367_ = lean_imported_consts_cache_new();
return v_res_1367_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorIdx___impl___redArg(lean_object* v_x_1368_){
_start:
{
lean_object* v___x_1369_; 
v___x_1369_ = lean_obj_tag_nat(v_x_1368_);
return v___x_1369_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorIdx___impl___redArg___boxed(lean_object* v_x_1370_){
_start:
{
lean_object* v_res_1371_; 
v_res_1371_ = l_Lean_ImportedTree_ctorIdx___impl___redArg(v_x_1370_);
lean_dec_ref(v_x_1370_);
return v_res_1371_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorIdx___impl(lean_object* v_00_u03b1_1372_, lean_object* v_x_1373_){
_start:
{
lean_object* v___x_1374_; 
v___x_1374_ = lean_obj_tag_nat(v_x_1373_);
return v___x_1374_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorIdx___impl___boxed(lean_object* v_00_u03b1_1375_, lean_object* v_x_1376_){
_start:
{
lean_object* v_res_1377_; 
v_res_1377_ = l_Lean_ImportedTree_ctorIdx___impl(v_00_u03b1_1375_, v_x_1376_);
lean_dec_ref(v_x_1376_);
return v_res_1377_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorElim___redArg(lean_object* v_t_1378_, lean_object* v_k_1379_){
_start:
{
if (lean_ptr_tag(v_t_1378_) == 0)
{
lean_object* v_modIdx_1380_; lean_object* v_tree_1381_; lean_object* v___x_1382_; 
v_modIdx_1380_ = lean_ctor_get(v_t_1378_, 0);
lean_inc(v_modIdx_1380_);
v_tree_1381_ = lean_ctor_get(v_t_1378_, 1);
lean_inc_ref(v_tree_1381_);
lean_dec_ref_known(v_t_1378_, 2);
v___x_1382_ = lean_apply_2(v_k_1379_, v_modIdx_1380_, v_tree_1381_);
return v___x_1382_;
}
else
{
lean_object* v_key_1383_; lean_object* v_entry_x3f_1384_; lean_object* v_children_1385_; lean_object* v___x_1386_; 
v_key_1383_ = lean_ctor_get(v_t_1378_, 0);
lean_inc(v_key_1383_);
v_entry_x3f_1384_ = lean_ctor_get(v_t_1378_, 1);
lean_inc(v_entry_x3f_1384_);
v_children_1385_ = lean_ctor_get(v_t_1378_, 2);
lean_inc_ref(v_children_1385_);
lean_dec_ref(v_t_1378_);
v___x_1386_ = lean_apply_3(v_k_1379_, v_key_1383_, v_entry_x3f_1384_, v_children_1385_);
return v___x_1386_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorElim(lean_object* v_00_u03b1_1387_, lean_object* v_motive__1_1388_, lean_object* v_ctorIdx_1389_, lean_object* v_t_1390_, lean_object* v_h_1391_, lean_object* v_k_1392_){
_start:
{
lean_object* v___x_1393_; 
v___x_1393_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1390_, v_k_1392_);
return v___x_1393_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorElim___boxed(lean_object* v_00_u03b1_1394_, lean_object* v_motive__1_1395_, lean_object* v_ctorIdx_1396_, lean_object* v_t_1397_, lean_object* v_h_1398_, lean_object* v_k_1399_){
_start:
{
lean_object* v_res_1400_; 
v_res_1400_ = l_Lean_ImportedTree_ctorElim(v_00_u03b1_1394_, v_motive__1_1395_, v_ctorIdx_1396_, v_t_1397_, v_h_1398_, v_k_1399_);
lean_dec(v_ctorIdx_1396_);
return v_res_1400_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_mod_elim___redArg(lean_object* v_t_1401_, lean_object* v_mod_1402_){
_start:
{
lean_object* v___x_1403_; 
v___x_1403_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1401_, v_mod_1402_);
return v___x_1403_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_mod_elim(lean_object* v_00_u03b1_1404_, lean_object* v_motive__1_1405_, lean_object* v_t_1406_, lean_object* v_h_1407_, lean_object* v_mod_1408_){
_start:
{
lean_object* v___x_1409_; 
v___x_1409_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1406_, v_mod_1408_);
return v___x_1409_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_merged_elim___redArg(lean_object* v_t_1410_, lean_object* v_merged_1411_){
_start:
{
lean_object* v___x_1412_; 
v___x_1412_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1410_, v_merged_1411_);
return v___x_1412_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_merged_elim(lean_object* v_00_u03b1_1413_, lean_object* v_motive__1_1414_, lean_object* v_t_1415_, lean_object* v_h_1416_, lean_object* v_merged_1417_){
_start:
{
lean_object* v___x_1418_; 
v___x_1418_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1415_, v_merged_1417_);
return v___x_1418_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_lazy_elim___redArg(lean_object* v_t_1419_, lean_object* v_lazy_1420_){
_start:
{
lean_object* v___x_1421_; 
v___x_1421_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1419_, v_lazy_1420_);
return v___x_1421_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_lazy_elim(lean_object* v_00_u03b1_1422_, lean_object* v_motive__1_1423_, lean_object* v_t_1424_, lean_object* v_h_1425_, lean_object* v_lazy_1426_){
_start:
{
lean_object* v___x_1427_; 
v___x_1427_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1424_, v_lazy_1426_);
return v___x_1427_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedTree___redArg(){
_start:
{
lean_object* v___x_1435_; 
v___x_1435_ = ((lean_object*)(l_Lean_instInhabitedImportedTree___redArg___closed__1));
return v___x_1435_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedTree___redArg___boxed(lean_object* v___dummy_1436_){
_start:
{
lean_object* v_res_1437_; 
v_res_1437_ = l_Lean_instInhabitedImportedTree___redArg();
return v_res_1437_;
}
}
static lean_object* _init_l_Lean_instInhabitedImportedTree___closed__0(void){
_start:
{
lean_object* v___x_1438_; 
v___x_1438_ = l_Lean_instInhabitedImportedTree___redArg();
return v___x_1438_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedTree(lean_object* v_00_u03b1_1439_){
_start:
{
lean_object* v___x_1440_; 
v___x_1440_ = lean_obj_once(&l_Lean_instInhabitedImportedTree___closed__0, &l_Lean_instInhabitedImportedTree___closed__0_once, _init_l_Lean_instInhabitedImportedTree___closed__0);
return v___x_1440_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedConsts___redArg(){
_start:
{
lean_object* v___x_1449_; 
v___x_1449_ = ((lean_object*)(l_Lean_instInhabitedImportedConsts___redArg___closed__1));
return v___x_1449_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedConsts___redArg___boxed(lean_object* v___dummy_1450_){
_start:
{
lean_object* v_res_1451_; 
v_res_1451_ = l_Lean_instInhabitedImportedConsts___redArg();
return v_res_1451_;
}
}
static lean_object* _init_l_Lean_instInhabitedImportedConsts___closed__0(void){
_start:
{
lean_object* v___x_1452_; 
v___x_1452_ = l_Lean_instInhabitedImportedConsts___redArg();
return v___x_1452_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedConsts(lean_object* v_00_u03b1_1453_){
_start:
{
lean_object* v___x_1454_; 
v___x_1454_ = lean_obj_once(&l_Lean_instInhabitedImportedConsts___closed__0, &l_Lean_instInhabitedImportedConsts___closed__0_once, _init_l_Lean_instInhabitedImportedConsts___closed__0);
return v___x_1454_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___redArg(lean_object* v_x_1455_){
_start:
{
if (lean_ptr_tag(v_x_1455_) == 0)
{
lean_object* v_tree_1456_; lean_object* v_key_1457_; 
v_tree_1456_ = lean_ctor_get(v_x_1455_, 1);
v_key_1457_ = lean_ctor_get(v_tree_1456_, 0);
lean_inc(v_key_1457_);
return v_key_1457_;
}
else
{
lean_object* v_key_1458_; 
v_key_1458_ = lean_ctor_get(v_x_1455_, 0);
lean_inc(v_key_1458_);
return v_key_1458_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___redArg___boxed(lean_object* v_x_1459_){
_start:
{
lean_object* v_res_1460_; 
v_res_1460_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___redArg(v_x_1459_);
lean_dec_ref(v_x_1459_);
return v_res_1460_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_key(lean_object* v_00_u03b1_1461_, lean_object* v_x_1462_){
_start:
{
lean_object* v___x_1463_; 
v___x_1463_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___redArg(v_x_1462_);
return v___x_1463_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___boxed(lean_object* v_00_u03b1_1464_, lean_object* v_x_1465_){
_start:
{
lean_object* v_res_1466_; 
v_res_1466_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_key(v_00_u03b1_1464_, v_x_1465_);
lean_dec_ref(v_x_1465_);
return v_res_1466_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0___redArg(lean_object* v_cs_1467_, uint64_t v_h_1468_, lean_object* v_lo_1469_, lean_object* v_hi_1470_){
_start:
{
uint8_t v___x_1471_; 
v___x_1471_ = lean_nat_dec_lt(v_lo_1469_, v_hi_1470_);
if (v___x_1471_ == 0)
{
lean_dec(v_hi_1470_);
return v_lo_1469_;
}
else
{
lean_object* v___x_1472_; lean_object* v___x_1473_; lean_object* v___x_1474_; lean_object* v_mid_1475_; uint64_t v___y_1477_; lean_object* v___x_1482_; lean_object* v___x_1483_; 
v___x_1472_ = lean_obj_once(&l_Lean_instInhabitedImportedTree___closed__0, &l_Lean_instInhabitedImportedTree___closed__0_once, _init_l_Lean_instInhabitedImportedTree___closed__0);
v___x_1473_ = lean_nat_add(v_lo_1469_, v_hi_1470_);
v___x_1474_ = lean_unsigned_to_nat(1u);
v_mid_1475_ = lean_nat_shiftr(v___x_1473_, v___x_1474_);
lean_dec(v___x_1473_);
v___x_1482_ = lean_array_get_borrowed(v___x_1472_, v_cs_1467_, v_mid_1475_);
v___x_1483_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___redArg(v___x_1482_);
if (lean_obj_tag(v___x_1483_) == 0)
{
uint64_t v___x_1484_; 
v___x_1484_ = 1723ULL;
v___y_1477_ = v___x_1484_;
goto v___jp_1476_;
}
else
{
uint64_t v_hash_1485_; 
v_hash_1485_ = lean_ctor_get_uint64(v___x_1483_, sizeof(void*)*2);
lean_dec(v___x_1483_);
v___y_1477_ = v_hash_1485_;
goto v___jp_1476_;
}
v___jp_1476_:
{
uint8_t v___x_1478_; 
v___x_1478_ = lean_uint64_dec_lt(v___y_1477_, v_h_1468_);
if (v___x_1478_ == 0)
{
lean_dec(v_hi_1470_);
v_hi_1470_ = v_mid_1475_;
goto _start;
}
else
{
lean_object* v___x_1480_; 
lean_dec(v_lo_1469_);
v___x_1480_ = lean_nat_add(v_mid_1475_, v___x_1474_);
lean_dec(v_mid_1475_);
v_lo_1469_ = v___x_1480_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0___redArg___boxed(lean_object* v_cs_1486_, lean_object* v_h_1487_, lean_object* v_lo_1488_, lean_object* v_hi_1489_){
_start:
{
uint64_t v_h_boxed_1490_; lean_object* v_res_1491_; 
v_h_boxed_1490_ = lean_unbox_uint64(v_h_1487_);
lean_dec_ref(v_h_1487_);
v_res_1491_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0___redArg(v_cs_1486_, v_h_boxed_1490_, v_lo_1488_, v_hi_1489_);
lean_dec_ref(v_cs_1486_);
return v_res_1491_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1___redArg(lean_object* v_cs_1492_, lean_object* v_k_1493_, uint64_t v_h_1494_, lean_object* v_j_1495_){
_start:
{
uint8_t v___y_1501_; lean_object* v___x_1503_; uint8_t v___x_1504_; 
v___x_1503_ = lean_array_get_size(v_cs_1492_);
v___x_1504_ = lean_nat_dec_lt(v_j_1495_, v___x_1503_);
if (v___x_1504_ == 0)
{
lean_object* v___x_1505_; 
lean_dec(v_j_1495_);
v___x_1505_ = lean_box(0);
return v___x_1505_;
}
else
{
lean_object* v___x_1506_; lean_object* v___x_1507_; lean_object* v_c_1508_; uint64_t v___y_1510_; 
v___x_1506_ = lean_obj_once(&l_Lean_instInhabitedImportedTree___closed__0, &l_Lean_instInhabitedImportedTree___closed__0_once, _init_l_Lean_instInhabitedImportedTree___closed__0);
v___x_1507_ = lean_array_get_borrowed(v___x_1506_, v_cs_1492_, v_j_1495_);
v_c_1508_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___redArg(v___x_1507_);
if (lean_obj_tag(v_c_1508_) == 0)
{
uint64_t v___x_1520_; 
v___x_1520_ = 1723ULL;
v___y_1510_ = v___x_1520_;
goto v___jp_1509_;
}
else
{
uint64_t v_hash_1521_; 
v_hash_1521_ = lean_ctor_get_uint64(v_c_1508_, sizeof(void*)*2);
v___y_1510_ = v_hash_1521_;
goto v___jp_1509_;
}
v___jp_1509_:
{
uint8_t v___x_1511_; 
v___x_1511_ = lean_uint64_dec_eq(v___y_1510_, v_h_1494_);
if (v___x_1511_ == 0)
{
lean_object* v___x_1512_; 
lean_dec(v_c_1508_);
lean_dec(v_j_1495_);
v___x_1512_ = lean_box(0);
return v___x_1512_;
}
else
{
switch(lean_obj_tag(v_c_1508_))
{
case 0:
{
if (lean_obj_tag(v_k_1493_) == 0)
{
lean_object* v___x_1513_; 
v___x_1513_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1513_, 0, v_j_1495_);
return v___x_1513_;
}
else
{
goto v___jp_1496_;
}
}
case 1:
{
if (lean_obj_tag(v_k_1493_) == 1)
{
lean_object* v_str_1514_; lean_object* v_str_1515_; uint8_t v___x_1516_; 
v_str_1514_ = lean_ctor_get(v_c_1508_, 1);
lean_inc_ref(v_str_1514_);
lean_dec_ref_known(v_c_1508_, 2);
v_str_1515_ = lean_ctor_get(v_k_1493_, 1);
v___x_1516_ = lean_string_dec_eq(v_str_1514_, v_str_1515_);
lean_dec_ref(v_str_1514_);
v___y_1501_ = v___x_1516_;
goto v___jp_1500_;
}
else
{
lean_dec_ref_known(v_c_1508_, 2);
goto v___jp_1496_;
}
}
case 2:
{
if (lean_obj_tag(v_k_1493_) == 2)
{
lean_object* v_i_1517_; lean_object* v_i_1518_; uint8_t v___x_1519_; 
v_i_1517_ = lean_ctor_get(v_c_1508_, 1);
lean_inc(v_i_1517_);
lean_dec_ref_known(v_c_1508_, 2);
v_i_1518_ = lean_ctor_get(v_k_1493_, 1);
v___x_1519_ = lean_nat_dec_eq(v_i_1517_, v_i_1518_);
lean_dec(v_i_1517_);
v___y_1501_ = v___x_1519_;
goto v___jp_1500_;
}
else
{
lean_dec_ref_known(v_c_1508_, 2);
goto v___jp_1496_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
}
v___jp_1496_:
{
lean_object* v___x_1497_; lean_object* v___x_1498_; 
v___x_1497_ = lean_unsigned_to_nat(1u);
v___x_1498_ = lean_nat_add(v_j_1495_, v___x_1497_);
lean_dec(v_j_1495_);
v_j_1495_ = v___x_1498_;
goto _start;
}
v___jp_1500_:
{
if (v___y_1501_ == 0)
{
goto v___jp_1496_;
}
else
{
lean_object* v___x_1502_; 
v___x_1502_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1502_, 0, v_j_1495_);
return v___x_1502_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1___redArg___boxed(lean_object* v_cs_1522_, lean_object* v_k_1523_, lean_object* v_h_1524_, lean_object* v_j_1525_){
_start:
{
uint64_t v_h_boxed_1526_; lean_object* v_res_1527_; 
v_h_boxed_1526_ = lean_unbox_uint64(v_h_1524_);
lean_dec_ref(v_h_1524_);
v_res_1527_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1___redArg(v_cs_1522_, v_k_1523_, v_h_boxed_1526_, v_j_1525_);
lean_dec(v_k_1523_);
lean_dec_ref(v_cs_1522_);
return v_res_1527_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(lean_object* v_cs_1528_, lean_object* v_k_1529_){
_start:
{
uint64_t v___y_1531_; 
if (lean_obj_tag(v_k_1529_) == 0)
{
uint64_t v___x_1536_; 
v___x_1536_ = 1723ULL;
v___y_1531_ = v___x_1536_;
goto v___jp_1530_;
}
else
{
uint64_t v_hash_1537_; 
v_hash_1537_ = lean_ctor_get_uint64(v_k_1529_, sizeof(void*)*2);
v___y_1531_ = v_hash_1537_;
goto v___jp_1530_;
}
v___jp_1530_:
{
lean_object* v___x_1532_; lean_object* v___x_1533_; lean_object* v___x_1534_; lean_object* v___x_1535_; 
v___x_1532_ = lean_unsigned_to_nat(0u);
v___x_1533_ = lean_array_get_size(v_cs_1528_);
v___x_1534_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0___redArg(v_cs_1528_, v___y_1531_, v___x_1532_, v___x_1533_);
v___x_1535_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1___redArg(v_cs_1528_, v_k_1529_, v___y_1531_, v___x_1534_);
return v___x_1535_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg___boxed(lean_object* v_cs_1538_, lean_object* v_k_1539_){
_start:
{
lean_object* v_res_1540_; 
v_res_1540_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(v_cs_1538_, v_k_1539_);
lean_dec(v_k_1539_);
lean_dec_ref(v_cs_1538_);
return v_res_1540_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux___redArg(lean_object* v_x_1541_, lean_object* v_x_1542_, lean_object* v_x_1543_){
_start:
{
lean_object* v___x_1544_; lean_object* v___x_1545_; 
v___x_1544_ = lean_box(0);
v___x_1545_ = lean_obj_once(&l_Lean_instInhabitedImportedTree___closed__0, &l_Lean_instInhabitedImportedTree___closed__0_once, _init_l_Lean_instInhabitedImportedTree___closed__0);
switch(lean_ptr_tag(v_x_1541_))
{
case 0:
{
lean_object* v_tree_1546_; lean_object* v___x_1547_; 
v_tree_1546_ = lean_ctor_get(v_x_1541_, 1);
lean_inc_ref(v_tree_1546_);
lean_dec_ref_known(v_x_1541_, 2);
v___x_1547_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_findAux___redArg(v_tree_1546_, v_x_1542_, v_x_1543_);
lean_dec_ref(v_tree_1546_);
return v___x_1547_;
}
case 1:
{
lean_object* v_entry_x3f_1548_; lean_object* v_children_1549_; lean_object* v___x_1550_; uint8_t v___x_1551_; 
v_entry_x3f_1548_ = lean_ctor_get(v_x_1541_, 1);
lean_inc(v_entry_x3f_1548_);
v_children_1549_ = lean_ctor_get(v_x_1541_, 2);
lean_inc_ref(v_children_1549_);
lean_dec_ref_known(v_x_1541_, 3);
v___x_1550_ = lean_unsigned_to_nat(0u);
v___x_1551_ = lean_nat_dec_eq(v_x_1543_, v___x_1550_);
if (v___x_1551_ == 0)
{
lean_object* v___x_1552_; lean_object* v___x_1553_; lean_object* v___x_1554_; lean_object* v___x_1555_; 
lean_dec(v_entry_x3f_1548_);
v___x_1552_ = lean_unsigned_to_nat(1u);
v___x_1553_ = lean_nat_sub(v_x_1543_, v___x_1552_);
lean_dec(v_x_1543_);
v___x_1554_ = lean_array_get_borrowed(v___x_1544_, v_x_1542_, v___x_1553_);
v___x_1555_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(v_children_1549_, v___x_1554_);
if (!lean_is_scalar(v___x_1555_))
{
lean_object* v_val_1557_; lean_object* v___x_1558_; 
v_val_1557_ = lean_ctor_get(v___x_1555_, 0);
lean_inc(v_val_1557_);
lean_dec_ref_known(v___x_1555_, 1);
v___x_1558_ = lean_array_get(v___x_1545_, v_children_1549_, v_val_1557_);
lean_dec(v_val_1557_);
lean_dec_ref(v_children_1549_);
v_x_1541_ = v___x_1558_;
v_x_1543_ = v___x_1553_;
goto _start;
}
else
{
lean_object* v___x_1556_; 
lean_dec(v___x_1553_);
lean_dec_ref(v_children_1549_);
v___x_1556_ = lean_box(0);
return v___x_1556_;
}
}
else
{
lean_dec_ref(v_children_1549_);
lean_dec(v_x_1543_);
if (!lean_is_scalar(v_entry_x3f_1548_))
{
lean_object* v_val_1561_; lean_object* v___x_1563_; uint8_t v_isShared_1564_; uint8_t v_isSharedCheck_1569_; 
v_val_1561_ = lean_ctor_get(v_entry_x3f_1548_, 0);
v_isSharedCheck_1569_ = !lean_is_exclusive(v_entry_x3f_1548_);
if (v_isSharedCheck_1569_ == 0)
{
v___x_1563_ = v_entry_x3f_1548_;
v_isShared_1564_ = v_isSharedCheck_1569_;
goto v_resetjp_1562_;
}
else
{
lean_inc(v_val_1561_);
lean_dec(v_entry_x3f_1548_);
v___x_1563_ = lean_box(0);
v_isShared_1564_ = v_isSharedCheck_1569_;
goto v_resetjp_1562_;
}
v_resetjp_1562_:
{
lean_object* v_fst_1565_; lean_object* v___x_1567_; 
v_fst_1565_ = lean_ctor_get(v_val_1561_, 0);
lean_inc(v_fst_1565_);
lean_dec(v_val_1561_);
if (v_isShared_1564_ == 0)
{
lean_ctor_set(v___x_1563_, 0, v_fst_1565_);
v___x_1567_ = v___x_1563_;
goto v_reusejp_1566_;
}
else
{
lean_object* v_reuseFailAlloc_1568_; 
v_reuseFailAlloc_1568_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1568_, 0, v_fst_1565_);
v___x_1567_ = v_reuseFailAlloc_1568_;
goto v_reusejp_1566_;
}
v_reusejp_1566_:
{
return v___x_1567_;
}
}
}
else
{
lean_object* v___x_1560_; 
v___x_1560_ = lean_box(0);
return v___x_1560_;
}
}
}
case 2:
{
lean_object* v_entry_x3f_1570_; lean_object* v_children_1571_; lean_object* v___x_1572_; uint8_t v___x_1573_; 
v_entry_x3f_1570_ = lean_ctor_get(v_x_1541_, 1);
lean_inc(v_entry_x3f_1570_);
v_children_1571_ = lean_ctor_get(v_x_1541_, 2);
lean_inc_ref(v_children_1571_);
lean_dec_ref_known(v_x_1541_, 3);
v___x_1572_ = lean_unsigned_to_nat(0u);
v___x_1573_ = lean_nat_dec_eq(v_x_1543_, v___x_1572_);
if (v___x_1573_ == 0)
{
lean_object* v_cs_1574_; lean_object* v___x_1575_; lean_object* v___x_1576_; lean_object* v___x_1577_; lean_object* v___x_1578_; 
lean_dec(v_entry_x3f_1570_);
v_cs_1574_ = lean_thunk_get_own(v_children_1571_);
lean_dec_ref(v_children_1571_);
v___x_1575_ = lean_unsigned_to_nat(1u);
v___x_1576_ = lean_nat_sub(v_x_1543_, v___x_1575_);
lean_dec(v_x_1543_);
v___x_1577_ = lean_array_get_borrowed(v___x_1544_, v_x_1542_, v___x_1576_);
v___x_1578_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(v_cs_1574_, v___x_1577_);
if (!lean_is_scalar(v___x_1578_))
{
lean_object* v_val_1580_; lean_object* v___x_1581_; 
v_val_1580_ = lean_ctor_get(v___x_1578_, 0);
lean_inc(v_val_1580_);
lean_dec_ref_known(v___x_1578_, 1);
v___x_1581_ = lean_array_get(v___x_1545_, v_cs_1574_, v_val_1580_);
lean_dec(v_val_1580_);
lean_dec(v_cs_1574_);
v_x_1541_ = v___x_1581_;
v_x_1543_ = v___x_1576_;
goto _start;
}
else
{
lean_object* v___x_1579_; 
lean_dec(v___x_1576_);
lean_dec(v_cs_1574_);
v___x_1579_ = lean_box(0);
return v___x_1579_;
}
}
else
{
lean_dec_ref(v_children_1571_);
lean_dec(v_x_1543_);
if (!lean_is_scalar(v_entry_x3f_1570_))
{
lean_object* v_val_1584_; lean_object* v___x_1586_; uint8_t v_isShared_1587_; uint8_t v_isSharedCheck_1592_; 
v_val_1584_ = lean_ctor_get(v_entry_x3f_1570_, 0);
v_isSharedCheck_1592_ = !lean_is_exclusive(v_entry_x3f_1570_);
if (v_isSharedCheck_1592_ == 0)
{
v___x_1586_ = v_entry_x3f_1570_;
v_isShared_1587_ = v_isSharedCheck_1592_;
goto v_resetjp_1585_;
}
else
{
lean_inc(v_val_1584_);
lean_dec(v_entry_x3f_1570_);
v___x_1586_ = lean_box(0);
v_isShared_1587_ = v_isSharedCheck_1592_;
goto v_resetjp_1585_;
}
v_resetjp_1585_:
{
lean_object* v_fst_1588_; lean_object* v___x_1590_; 
v_fst_1588_ = lean_ctor_get(v_val_1584_, 0);
lean_inc(v_fst_1588_);
lean_dec(v_val_1584_);
if (v_isShared_1587_ == 0)
{
lean_ctor_set(v___x_1586_, 0, v_fst_1588_);
v___x_1590_ = v___x_1586_;
goto v_reusejp_1589_;
}
else
{
lean_object* v_reuseFailAlloc_1591_; 
v_reuseFailAlloc_1591_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1591_, 0, v_fst_1588_);
v___x_1590_ = v_reuseFailAlloc_1591_;
goto v_reusejp_1589_;
}
v_reusejp_1589_:
{
return v___x_1590_;
}
}
}
else
{
lean_object* v___x_1583_; 
v___x_1583_ = lean_box(0);
return v___x_1583_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux___redArg___boxed(lean_object* v_x_1593_, lean_object* v_x_1594_, lean_object* v_x_1595_){
_start:
{
lean_object* v_res_1596_; 
v_res_1596_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux___redArg(v_x_1593_, v_x_1594_, v_x_1595_);
lean_dec_ref(v_x_1594_);
return v_res_1596_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux(lean_object* v_00_u03b1_1597_, lean_object* v_x_1598_, lean_object* v_x_1599_, lean_object* v_x_1600_){
_start:
{
lean_object* v___x_1601_; 
v___x_1601_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux___redArg(v_x_1598_, v_x_1599_, v_x_1600_);
return v___x_1601_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux___boxed(lean_object* v_00_u03b1_1602_, lean_object* v_x_1603_, lean_object* v_x_1604_, lean_object* v_x_1605_){
_start:
{
lean_object* v_res_1606_; 
v_res_1606_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux(v_00_u03b1_1602_, v_x_1603_, v_x_1604_, v_x_1605_);
lean_dec_ref(v_x_1604_);
return v_res_1606_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0(lean_object* v_00_u03b1_1607_, lean_object* v_cs_1608_, lean_object* v_k_1609_){
_start:
{
lean_object* v___x_1610_; 
v___x_1610_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(v_cs_1608_, v_k_1609_);
return v___x_1610_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___boxed(lean_object* v_00_u03b1_1611_, lean_object* v_cs_1612_, lean_object* v_k_1613_){
_start:
{
lean_object* v_res_1614_; 
v_res_1614_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0(v_00_u03b1_1611_, v_cs_1612_, v_k_1613_);
lean_dec(v_k_1613_);
lean_dec_ref(v_cs_1612_);
return v_res_1614_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0(lean_object* v_00_u03b1_1615_, lean_object* v_cs_1616_, uint64_t v_h_1617_, lean_object* v_lo_1618_, lean_object* v_hi_1619_){
_start:
{
lean_object* v___x_1620_; 
v___x_1620_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0___redArg(v_cs_1616_, v_h_1617_, v_lo_1618_, v_hi_1619_);
return v___x_1620_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1621_, lean_object* v_cs_1622_, lean_object* v_h_1623_, lean_object* v_lo_1624_, lean_object* v_hi_1625_){
_start:
{
uint64_t v_h_boxed_1626_; lean_object* v_res_1627_; 
v_h_boxed_1626_ = lean_unbox_uint64(v_h_1623_);
lean_dec_ref(v_h_1623_);
v_res_1627_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0(v_00_u03b1_1621_, v_cs_1622_, v_h_boxed_1626_, v_lo_1624_, v_hi_1625_);
lean_dec_ref(v_cs_1622_);
return v_res_1627_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1(lean_object* v_00_u03b1_1628_, lean_object* v_cs_1629_, lean_object* v_k_1630_, uint64_t v_h_1631_, lean_object* v_j_1632_){
_start:
{
lean_object* v___x_1633_; 
v___x_1633_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1___redArg(v_cs_1629_, v_k_1630_, v_h_1631_, v_j_1632_);
return v___x_1633_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1___boxed(lean_object* v_00_u03b1_1634_, lean_object* v_cs_1635_, lean_object* v_k_1636_, lean_object* v_h_1637_, lean_object* v_j_1638_){
_start:
{
uint64_t v_h_boxed_1639_; lean_object* v_res_1640_; 
v_h_boxed_1639_ = lean_unbox_uint64(v_h_1637_);
lean_dec_ref(v_h_1637_);
v_res_1640_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1(v_00_u03b1_1634_, v_cs_1635_, v_k_1636_, v_h_boxed_1639_, v_j_1638_);
lean_dec(v_k_1636_);
lean_dec_ref(v_cs_1635_);
return v_res_1640_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux___redArg(lean_object* v_x_1641_, lean_object* v_x_1642_, lean_object* v_x_1643_){
_start:
{
lean_object* v___x_1644_; lean_object* v___x_1645_; 
v___x_1644_ = lean_box(0);
v___x_1645_ = lean_obj_once(&l_Lean_instInhabitedImportedTree___closed__0, &l_Lean_instInhabitedImportedTree___closed__0_once, _init_l_Lean_instInhabitedImportedTree___closed__0);
switch(lean_ptr_tag(v_x_1641_))
{
case 0:
{
lean_object* v_modIdx_1646_; lean_object* v_tree_1647_; lean_object* v___x_1649_; uint8_t v_isShared_1650_; uint8_t v_isSharedCheck_1664_; 
v_modIdx_1646_ = lean_ctor_get(v_x_1641_, 0);
v_tree_1647_ = lean_ctor_get(v_x_1641_, 1);
v_isSharedCheck_1664_ = !lean_is_exclusive(v_x_1641_);
if (v_isSharedCheck_1664_ == 0)
{
v___x_1649_ = v_x_1641_;
v_isShared_1650_ = v_isSharedCheck_1664_;
goto v_resetjp_1648_;
}
else
{
lean_inc(v_tree_1647_);
lean_inc(v_modIdx_1646_);
lean_dec(v_x_1641_);
v___x_1649_ = lean_box(0);
v_isShared_1650_ = v_isSharedCheck_1664_;
goto v_resetjp_1648_;
}
v_resetjp_1648_:
{
lean_object* v___x_1651_; 
v___x_1651_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_findAux___redArg(v_tree_1647_, v_x_1642_, v_x_1643_);
lean_dec_ref(v_tree_1647_);
if (!lean_is_scalar(v___x_1651_))
{
lean_object* v_val_1653_; lean_object* v___x_1655_; uint8_t v_isShared_1656_; uint8_t v_isSharedCheck_1663_; 
v_val_1653_ = lean_ctor_get(v___x_1651_, 0);
v_isSharedCheck_1663_ = !lean_is_exclusive(v___x_1651_);
if (v_isSharedCheck_1663_ == 0)
{
v___x_1655_ = v___x_1651_;
v_isShared_1656_ = v_isSharedCheck_1663_;
goto v_resetjp_1654_;
}
else
{
lean_inc(v_val_1653_);
lean_dec(v___x_1651_);
v___x_1655_ = lean_box(0);
v_isShared_1656_ = v_isSharedCheck_1663_;
goto v_resetjp_1654_;
}
v_resetjp_1654_:
{
lean_object* v___x_1658_; 
if (v_isShared_1650_ == 0)
{
lean_ctor_set(v___x_1649_, 1, v_modIdx_1646_);
lean_ctor_set(v___x_1649_, 0, v_val_1653_);
v___x_1658_ = v___x_1649_;
goto v_reusejp_1657_;
}
else
{
lean_object* v_reuseFailAlloc_1662_; 
v_reuseFailAlloc_1662_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1662_, 0, v_val_1653_);
lean_ctor_set(v_reuseFailAlloc_1662_, 1, v_modIdx_1646_);
v___x_1658_ = v_reuseFailAlloc_1662_;
goto v_reusejp_1657_;
}
v_reusejp_1657_:
{
lean_object* v___x_1660_; 
if (v_isShared_1656_ == 0)
{
lean_ctor_set(v___x_1655_, 0, v___x_1658_);
v___x_1660_ = v___x_1655_;
goto v_reusejp_1659_;
}
else
{
lean_object* v_reuseFailAlloc_1661_; 
v_reuseFailAlloc_1661_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1661_, 0, v___x_1658_);
v___x_1660_ = v_reuseFailAlloc_1661_;
goto v_reusejp_1659_;
}
v_reusejp_1659_:
{
return v___x_1660_;
}
}
}
}
else
{
lean_object* v___x_1652_; 
lean_del_object(v___x_1649_);
lean_dec(v_modIdx_1646_);
v___x_1652_ = lean_box(0);
return v___x_1652_;
}
}
}
case 1:
{
lean_object* v_entry_x3f_1665_; lean_object* v_children_1666_; lean_object* v___x_1667_; uint8_t v___x_1668_; 
v_entry_x3f_1665_ = lean_ctor_get(v_x_1641_, 1);
lean_inc(v_entry_x3f_1665_);
v_children_1666_ = lean_ctor_get(v_x_1641_, 2);
lean_inc_ref(v_children_1666_);
lean_dec_ref_known(v_x_1641_, 3);
v___x_1667_ = lean_unsigned_to_nat(0u);
v___x_1668_ = lean_nat_dec_eq(v_x_1643_, v___x_1667_);
if (v___x_1668_ == 0)
{
lean_object* v___x_1669_; lean_object* v___x_1670_; lean_object* v___x_1671_; lean_object* v___x_1672_; 
lean_dec(v_entry_x3f_1665_);
v___x_1669_ = lean_unsigned_to_nat(1u);
v___x_1670_ = lean_nat_sub(v_x_1643_, v___x_1669_);
lean_dec(v_x_1643_);
v___x_1671_ = lean_array_get_borrowed(v___x_1644_, v_x_1642_, v___x_1670_);
v___x_1672_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(v_children_1666_, v___x_1671_);
if (!lean_is_scalar(v___x_1672_))
{
lean_object* v_val_1674_; lean_object* v___x_1675_; 
v_val_1674_ = lean_ctor_get(v___x_1672_, 0);
lean_inc(v_val_1674_);
lean_dec_ref_known(v___x_1672_, 1);
v___x_1675_ = lean_array_get(v___x_1645_, v_children_1666_, v_val_1674_);
lean_dec(v_val_1674_);
lean_dec_ref(v_children_1666_);
v_x_1641_ = v___x_1675_;
v_x_1643_ = v___x_1670_;
goto _start;
}
else
{
lean_object* v___x_1673_; 
lean_dec(v___x_1670_);
lean_dec_ref(v_children_1666_);
v___x_1673_ = lean_box(0);
return v___x_1673_;
}
}
else
{
lean_dec_ref(v_children_1666_);
lean_dec(v_x_1643_);
return v_entry_x3f_1665_;
}
}
case 2:
{
lean_object* v_entry_x3f_1677_; lean_object* v_children_1678_; lean_object* v___x_1679_; uint8_t v___x_1680_; 
v_entry_x3f_1677_ = lean_ctor_get(v_x_1641_, 1);
lean_inc(v_entry_x3f_1677_);
v_children_1678_ = lean_ctor_get(v_x_1641_, 2);
lean_inc_ref(v_children_1678_);
lean_dec_ref_known(v_x_1641_, 3);
v___x_1679_ = lean_unsigned_to_nat(0u);
v___x_1680_ = lean_nat_dec_eq(v_x_1643_, v___x_1679_);
if (v___x_1680_ == 0)
{
lean_object* v_cs_1681_; lean_object* v___x_1682_; lean_object* v___x_1683_; lean_object* v___x_1684_; lean_object* v___x_1685_; 
lean_dec(v_entry_x3f_1677_);
v_cs_1681_ = lean_thunk_get_own(v_children_1678_);
lean_dec_ref(v_children_1678_);
v___x_1682_ = lean_unsigned_to_nat(1u);
v___x_1683_ = lean_nat_sub(v_x_1643_, v___x_1682_);
lean_dec(v_x_1643_);
v___x_1684_ = lean_array_get_borrowed(v___x_1644_, v_x_1642_, v___x_1683_);
v___x_1685_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(v_cs_1681_, v___x_1684_);
if (!lean_is_scalar(v___x_1685_))
{
lean_object* v_val_1687_; lean_object* v___x_1688_; 
v_val_1687_ = lean_ctor_get(v___x_1685_, 0);
lean_inc(v_val_1687_);
lean_dec_ref_known(v___x_1685_, 1);
v___x_1688_ = lean_array_get(v___x_1645_, v_cs_1681_, v_val_1687_);
lean_dec(v_val_1687_);
lean_dec(v_cs_1681_);
v_x_1641_ = v___x_1688_;
v_x_1643_ = v___x_1683_;
goto _start;
}
else
{
lean_object* v___x_1686_; 
lean_dec(v___x_1683_);
lean_dec(v_cs_1681_);
v___x_1686_ = lean_box(0);
return v___x_1686_;
}
}
else
{
lean_dec_ref(v_children_1678_);
lean_dec(v_x_1643_);
return v_entry_x3f_1677_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux___redArg___boxed(lean_object* v_x_1690_, lean_object* v_x_1691_, lean_object* v_x_1692_){
_start:
{
lean_object* v_res_1693_; 
v_res_1693_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux___redArg(v_x_1690_, v_x_1691_, v_x_1692_);
lean_dec_ref(v_x_1691_);
return v_res_1693_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux(lean_object* v_00_u03b1_1694_, lean_object* v_x_1695_, lean_object* v_x_1696_, lean_object* v_x_1697_){
_start:
{
lean_object* v___x_1698_; 
v___x_1698_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux___redArg(v_x_1695_, v_x_1696_, v_x_1697_);
return v___x_1698_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux___boxed(lean_object* v_00_u03b1_1699_, lean_object* v_x_1700_, lean_object* v_x_1701_, lean_object* v_x_1702_){
_start:
{
lean_object* v_res_1703_; 
v_res_1703_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux(v_00_u03b1_1699_, v_x_1700_, v_x_1701_, v_x_1702_);
lean_dec_ref(v_x_1701_);
return v_res_1703_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_empty___redArg(){
_start:
{
lean_object* v___x_1705_; 
v___x_1705_ = ((lean_object*)(l_Lean_instInhabitedImportedConsts___redArg___closed__1));
return v___x_1705_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_empty___redArg___boxed(lean_object* v___dummy_1706_){
_start:
{
lean_object* v_res_1707_; 
v_res_1707_ = l_Lean_ImportedConsts_empty___redArg();
return v_res_1707_;
}
}
static lean_object* _init_l_Lean_ImportedConsts_empty___closed__0(void){
_start:
{
lean_object* v___x_1708_; 
v___x_1708_ = l_Lean_ImportedConsts_empty___redArg();
return v___x_1708_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_empty(lean_object* v_00_u03b1_1709_){
_start:
{
lean_object* v___x_1710_; 
v___x_1710_ = lean_obj_once(&l_Lean_ImportedConsts_empty___closed__0, &l_Lean_ImportedConsts_empty___closed__0_once, _init_l_Lean_ImportedConsts_empty___closed__0);
return v___x_1710_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_withCache___redArg(lean_object* v_t_1711_){
_start:
{
lean_object* v___x_1713_; lean_object* v_tree_1714_; lean_object* v___x_1716_; uint8_t v_isShared_1717_; uint8_t v_isSharedCheck_1722_; 
v___x_1713_ = lean_imported_consts_cache_new();
v_tree_1714_ = lean_ctor_get(v_t_1711_, 1);
v_isSharedCheck_1722_ = !lean_is_exclusive(v_t_1711_);
if (v_isSharedCheck_1722_ == 0)
{
lean_object* v_unused_1723_; 
v_unused_1723_ = lean_ctor_get(v_t_1711_, 0);
lean_dec(v_unused_1723_);
v___x_1716_ = v_t_1711_;
v_isShared_1717_ = v_isSharedCheck_1722_;
goto v_resetjp_1715_;
}
else
{
lean_inc(v_tree_1714_);
lean_dec(v_t_1711_);
v___x_1716_ = lean_box(0);
v_isShared_1717_ = v_isSharedCheck_1722_;
goto v_resetjp_1715_;
}
v_resetjp_1715_:
{
lean_object* v___x_1718_; lean_object* v___x_1720_; 
v___x_1718_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1718_, 0, v___x_1713_);
if (v_isShared_1717_ == 0)
{
lean_ctor_set(v___x_1716_, 0, v___x_1718_);
v___x_1720_ = v___x_1716_;
goto v_reusejp_1719_;
}
else
{
lean_object* v_reuseFailAlloc_1721_; 
v_reuseFailAlloc_1721_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1721_, 0, v___x_1718_);
lean_ctor_set(v_reuseFailAlloc_1721_, 1, v_tree_1714_);
v___x_1720_ = v_reuseFailAlloc_1721_;
goto v_reusejp_1719_;
}
v_reusejp_1719_:
{
return v___x_1720_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_withCache___redArg___boxed(lean_object* v_t_1724_, lean_object* v_a_1725_){
_start:
{
lean_object* v_res_1726_; 
v_res_1726_ = l_Lean_ImportedConsts_withCache___redArg(v_t_1724_);
return v_res_1726_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_withCache(lean_object* v_00_u03b1_1727_, lean_object* v_t_1728_){
_start:
{
lean_object* v___x_1730_; 
v___x_1730_ = l_Lean_ImportedConsts_withCache___redArg(v_t_1728_);
return v___x_1730_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_withCache___boxed(lean_object* v_00_u03b1_1731_, lean_object* v_t_1732_, lean_object* v_a_1733_){
_start:
{
lean_object* v_res_1734_; 
v_res_1734_ = l_Lean_ImportedConsts_withCache(v_00_u03b1_1731_, v_t_1732_);
return v_res_1734_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findEntry_x3f___redArg(lean_object* v_t_1735_, lean_object* v_n_1736_){
_start:
{
lean_object* v_tree_1737_; lean_object* v___x_1738_; lean_object* v___x_1739_; lean_object* v_path_1740_; lean_object* v___x_1741_; lean_object* v___x_1742_; 
v_tree_1737_ = lean_ctor_get(v_t_1735_, 1);
lean_inc_ref(v_tree_1737_);
lean_dec_ref(v_t_1735_);
v___x_1738_ = lean_unsigned_to_nat(8u);
v___x_1739_ = lean_mk_empty_array_with_capacity(v___x_1738_);
v_path_1740_ = l___private_Lean_ConstTrie_0__Lean_prefixesOf(v_n_1736_, v___x_1739_);
v___x_1741_ = lean_array_get_size(v_path_1740_);
v___x_1742_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux___redArg(v_tree_1737_, v_path_1740_, v___x_1741_);
lean_dec_ref(v_path_1740_);
return v___x_1742_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findEntry_x3f(lean_object* v_00_u03b1_1743_, lean_object* v_t_1744_, lean_object* v_n_1745_){
_start:
{
lean_object* v___x_1746_; 
v___x_1746_ = l_Lean_ImportedConsts_findEntry_x3f___redArg(v_t_1744_, v_n_1745_);
return v___x_1746_;
}
}
LEAN_EXPORT lean_object* lean_imported_extra_consts_find_entry_core(lean_object* v_t_1747_, lean_object* v_n_1748_){
_start:
{
lean_object* v___x_1749_; 
v___x_1749_ = l_Lean_ImportedConsts_findEntry_x3f___redArg(v_t_1747_, v_n_1748_);
return v___x_1749_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_findExtraEntryCachedImpl___boxed(lean_object* v_cache_x3f_1753_, lean_object* v_t_1754_, lean_object* v_n_1755_){
_start:
{
lean_object* v_res_1756_; 
v_res_1756_ = lean_imported_extra_consts_find_entry_cached(v_cache_x3f_1753_, v_t_1754_, v_n_1755_);
lean_dec(v_n_1755_);
lean_dec_ref(v_t_1754_);
lean_dec(v_cache_x3f_1753_);
return v_res_1756_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findExtraEntryCached_x3f(lean_object* v_t_1757_, lean_object* v_n_1758_){
_start:
{
lean_object* v_cache_x3f_1759_; lean_object* v___x_1760_; 
v_cache_x3f_1759_ = lean_ctor_get(v_t_1757_, 0);
v___x_1760_ = lean_imported_extra_consts_find_entry_cached(v_cache_x3f_1759_, v_t_1757_, v_n_1758_);
return v___x_1760_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findExtraEntryCached_x3f___boxed(lean_object* v_t_1761_, lean_object* v_n_1762_){
_start:
{
lean_object* v_res_1763_; 
v_res_1763_ = l_Lean_ImportedConsts_findExtraEntryCached_x3f(v_t_1761_, v_n_1762_);
lean_dec(v_n_1762_);
lean_dec_ref(v_t_1761_);
return v_res_1763_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_findExtraModIdxCachedImpl___boxed(lean_object* v_cache_x3f_1767_, lean_object* v_t_1768_, lean_object* v_n_1769_){
_start:
{
lean_object* v_res_1770_; 
v_res_1770_ = lean_imported_extra_consts_find_mod_idx_cached(v_cache_x3f_1767_, v_t_1768_, v_n_1769_);
lean_dec(v_n_1769_);
lean_dec_ref(v_t_1768_);
lean_dec(v_cache_x3f_1767_);
return v_res_1770_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findExtraModIdxCached_x3f(lean_object* v_t_1771_, lean_object* v_n_1772_){
_start:
{
lean_object* v_cache_x3f_1773_; lean_object* v___x_1774_; lean_object* v_zero_1775_; uint8_t v_isZero_1776_; 
v_cache_x3f_1773_ = lean_ctor_get(v_t_1771_, 0);
v___x_1774_ = lean_imported_extra_consts_find_mod_idx_cached(v_cache_x3f_1773_, v_t_1771_, v_n_1772_);
v_zero_1775_ = lean_unsigned_to_nat(0u);
v_isZero_1776_ = lean_nat_dec_eq(v___x_1774_, v_zero_1775_);
if (v_isZero_1776_ == 1)
{
lean_object* v___x_1777_; 
lean_dec(v___x_1774_);
v___x_1777_ = lean_box(0);
return v___x_1777_;
}
else
{
lean_object* v_one_1778_; lean_object* v_n_1779_; lean_object* v___x_1780_; 
v_one_1778_ = lean_unsigned_to_nat(1u);
v_n_1779_ = lean_nat_sub(v___x_1774_, v_one_1778_);
lean_dec(v___x_1774_);
v___x_1780_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1780_, 0, v_n_1779_);
return v___x_1780_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findExtraModIdxCached_x3f___boxed(lean_object* v_t_1781_, lean_object* v_n_1782_){
_start:
{
lean_object* v_res_1783_; 
v_res_1783_ = l_Lean_ImportedConsts_findExtraModIdxCached_x3f(v_t_1781_, v_n_1782_);
lean_dec(v_n_1782_);
lean_dec_ref(v_t_1781_);
return v_res_1783_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_find_x3f___redArg(lean_object* v_t_1784_, lean_object* v_n_1785_){
_start:
{
lean_object* v_tree_1786_; lean_object* v___x_1787_; lean_object* v___x_1788_; lean_object* v_path_1789_; lean_object* v___x_1790_; lean_object* v___x_1791_; 
v_tree_1786_ = lean_ctor_get(v_t_1784_, 1);
lean_inc_ref(v_tree_1786_);
lean_dec_ref(v_t_1784_);
v___x_1787_ = lean_unsigned_to_nat(8u);
v___x_1788_ = lean_mk_empty_array_with_capacity(v___x_1787_);
v_path_1789_ = l___private_Lean_ConstTrie_0__Lean_prefixesOf(v_n_1785_, v___x_1788_);
v___x_1790_ = lean_array_get_size(v_path_1789_);
v___x_1791_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux___redArg(v_tree_1786_, v_path_1789_, v___x_1790_);
lean_dec_ref(v_path_1789_);
return v___x_1791_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_find_x3f(lean_object* v_00_u03b1_1792_, lean_object* v_t_1793_, lean_object* v_n_1794_){
_start:
{
lean_object* v___x_1795_; 
v___x_1795_ = l_Lean_ImportedConsts_find_x3f___redArg(v_t_1793_, v_n_1794_);
return v___x_1795_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_bucketCount(lean_object* v_total_1796_){
_start:
{
lean_object* v___x_1797_; lean_object* v___x_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; lean_object* v___x_1801_; 
v___x_1797_ = lean_unsigned_to_nat(1u);
v___x_1798_ = lean_nat_log2(v_total_1796_);
v___x_1799_ = lean_unsigned_to_nat(3u);
v___x_1800_ = lean_nat_add(v___x_1798_, v___x_1799_);
lean_dec(v___x_1798_);
v___x_1801_ = lean_nat_shiftl(v___x_1797_, v___x_1800_);
lean_dec(v___x_1800_);
return v___x_1801_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_bucketCount___boxed(lean_object* v_total_1802_){
_start:
{
lean_object* v_res_1803_; 
v_res_1803_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_bucketCount(v_total_1802_);
lean_dec(v_total_1802_);
return v_res_1803_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_bucketIdx(uint64_t v_hash_1804_, lean_object* v_n_1805_){
_start:
{
uint64_t v___x_1806_; uint64_t v___x_1807_; uint64_t v___x_1808_; uint64_t v___x_1809_; lean_object* v___x_1810_; 
v___x_1806_ = lean_uint64_of_nat(v_n_1805_);
v___x_1807_ = 1ULL;
v___x_1808_ = lean_uint64_sub(v___x_1806_, v___x_1807_);
v___x_1809_ = lean_uint64_land(v_hash_1804_, v___x_1808_);
v___x_1810_ = lean_uint64_to_nat(v___x_1809_);
return v___x_1810_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_bucketIdx___boxed(lean_object* v_hash_1811_, lean_object* v_n_1812_){
_start:
{
uint64_t v_hash_boxed_1813_; lean_object* v_res_1814_; 
v_hash_boxed_1813_ = lean_unbox_uint64(v_hash_1811_);
lean_dec_ref(v_hash_1811_);
v_res_1814_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_bucketIdx(v_hash_boxed_1813_, v_n_1812_);
lean_dec(v_n_1812_);
return v_res_1814_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_ConstTrie_0__Lean_ImportedConsts_updateMask(uint8_t v_old_1815_, uint8_t v_mask_1816_){
_start:
{
uint8_t v___x_1817_; uint8_t v___x_1818_; 
v___x_1817_ = 255;
v___x_1818_ = lean_uint8_dec_eq(v_old_1815_, v___x_1817_);
if (v___x_1818_ == 0)
{
uint8_t v___x_1819_; 
v___x_1819_ = lean_uint8_land(v_old_1815_, v_mask_1816_);
return v___x_1819_;
}
else
{
uint8_t v___x_1820_; uint8_t v___x_1821_; 
v___x_1820_ = 0;
v___x_1821_ = lean_uint8_dec_eq(v_mask_1816_, v___x_1820_);
if (v___x_1821_ == 0)
{
uint8_t v___x_1822_; 
v___x_1822_ = lean_uint8_land(v_old_1815_, v_mask_1816_);
return v___x_1822_;
}
else
{
uint8_t v___x_1823_; 
v___x_1823_ = 128;
return v___x_1823_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_updateMask___boxed(lean_object* v_old_1824_, lean_object* v_mask_1825_){
_start:
{
uint8_t v_old_boxed_1826_; uint8_t v_mask_boxed_1827_; uint8_t v_res_1828_; lean_object* v_r_1829_; 
v_old_boxed_1826_ = lean_unbox(v_old_1824_);
v_mask_boxed_1827_ = lean_unbox(v_mask_1825_);
v_res_1828_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_updateMask(v_old_boxed_1826_, v_mask_boxed_1827_);
v_r_1829_ = lean_box(v_res_1828_);
return v_r_1829_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_addMask___redArg(uint8_t v_mask_1830_, lean_object* v_masks_1831_, lean_object* v_c_1832_){
_start:
{
uint64_t v___y_1834_; lean_object* v___y_1854_; lean_object* v_key_1857_; 
v_key_1857_ = lean_ctor_get(v_c_1832_, 0);
v___y_1854_ = v_key_1857_;
goto v___jp_1853_;
v___jp_1833_:
{
lean_object* v___x_1835_; uint64_t v___x_1836_; uint64_t v___x_1837_; uint64_t v___x_1838_; uint64_t v___x_1839_; lean_object* v_i_1840_; uint8_t v___x_1841_; 
v___x_1835_ = lean_byte_array_size(v_masks_1831_);
v___x_1836_ = lean_uint64_of_nat(v___x_1835_);
v___x_1837_ = 1ULL;
v___x_1838_ = lean_uint64_sub(v___x_1836_, v___x_1837_);
v___x_1839_ = lean_uint64_land(v___y_1834_, v___x_1838_);
v_i_1840_ = lean_uint64_to_nat(v___x_1839_);
v___x_1841_ = lean_nat_dec_lt(v_i_1840_, v___x_1835_);
if (v___x_1841_ == 0)
{
lean_dec(v_i_1840_);
return v_masks_1831_;
}
else
{
uint8_t v___x_1842_; uint8_t v___x_1843_; uint8_t v___x_1844_; 
v___x_1842_ = lean_byte_array_fget(v_masks_1831_, v_i_1840_);
v___x_1843_ = 255;
v___x_1844_ = lean_uint8_dec_eq(v___x_1842_, v___x_1843_);
if (v___x_1844_ == 0)
{
uint8_t v___x_1845_; lean_object* v___x_1846_; 
v___x_1845_ = lean_uint8_land(v___x_1842_, v_mask_1830_);
v___x_1846_ = lean_byte_array_fset(v_masks_1831_, v_i_1840_, v___x_1845_);
lean_dec(v_i_1840_);
return v___x_1846_;
}
else
{
uint8_t v___x_1847_; uint8_t v___x_1848_; 
v___x_1847_ = 0;
v___x_1848_ = lean_uint8_dec_eq(v_mask_1830_, v___x_1847_);
if (v___x_1848_ == 0)
{
uint8_t v___x_1849_; lean_object* v___x_1850_; 
v___x_1849_ = lean_uint8_land(v___x_1842_, v_mask_1830_);
v___x_1850_ = lean_byte_array_fset(v_masks_1831_, v_i_1840_, v___x_1849_);
lean_dec(v_i_1840_);
return v___x_1850_;
}
else
{
uint8_t v___x_1851_; lean_object* v___x_1852_; 
v___x_1851_ = 128;
v___x_1852_ = lean_byte_array_fset(v_masks_1831_, v_i_1840_, v___x_1851_);
lean_dec(v_i_1840_);
return v___x_1852_;
}
}
}
}
v___jp_1853_:
{
if (lean_obj_tag(v___y_1854_) == 0)
{
uint64_t v___x_1855_; 
v___x_1855_ = 1723ULL;
v___y_1834_ = v___x_1855_;
goto v___jp_1833_;
}
else
{
uint64_t v_hash_1856_; 
v_hash_1856_ = lean_ctor_get_uint64(v___y_1854_, sizeof(void*)*2);
v___y_1834_ = v_hash_1856_;
goto v___jp_1833_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_addMask___redArg___boxed(lean_object* v_mask_1858_, lean_object* v_masks_1859_, lean_object* v_c_1860_){
_start:
{
uint8_t v_mask_boxed_1861_; lean_object* v_res_1862_; 
v_mask_boxed_1861_ = lean_unbox(v_mask_1858_);
v_res_1862_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_addMask___redArg(v_mask_boxed_1861_, v_masks_1859_, v_c_1860_);
lean_dec_ref(v_c_1860_);
return v_res_1862_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_addMask(lean_object* v_00_u03b1_1863_, uint8_t v_mask_1864_, lean_object* v_masks_1865_, lean_object* v_c_1866_){
_start:
{
uint64_t v___y_1868_; lean_object* v___y_1888_; lean_object* v_key_1891_; 
v_key_1891_ = lean_ctor_get(v_c_1866_, 0);
v___y_1888_ = v_key_1891_;
goto v___jp_1887_;
v___jp_1867_:
{
lean_object* v___x_1869_; uint64_t v___x_1870_; uint64_t v___x_1871_; uint64_t v___x_1872_; uint64_t v___x_1873_; lean_object* v_i_1874_; uint8_t v___x_1875_; 
v___x_1869_ = lean_byte_array_size(v_masks_1865_);
v___x_1870_ = lean_uint64_of_nat(v___x_1869_);
v___x_1871_ = 1ULL;
v___x_1872_ = lean_uint64_sub(v___x_1870_, v___x_1871_);
v___x_1873_ = lean_uint64_land(v___y_1868_, v___x_1872_);
v_i_1874_ = lean_uint64_to_nat(v___x_1873_);
v___x_1875_ = lean_nat_dec_lt(v_i_1874_, v___x_1869_);
if (v___x_1875_ == 0)
{
lean_dec(v_i_1874_);
return v_masks_1865_;
}
else
{
uint8_t v___x_1876_; uint8_t v___x_1877_; uint8_t v___x_1878_; 
v___x_1876_ = lean_byte_array_fget(v_masks_1865_, v_i_1874_);
v___x_1877_ = 255;
v___x_1878_ = lean_uint8_dec_eq(v___x_1876_, v___x_1877_);
if (v___x_1878_ == 0)
{
uint8_t v___x_1879_; lean_object* v___x_1880_; 
v___x_1879_ = lean_uint8_land(v___x_1876_, v_mask_1864_);
v___x_1880_ = lean_byte_array_fset(v_masks_1865_, v_i_1874_, v___x_1879_);
lean_dec(v_i_1874_);
return v___x_1880_;
}
else
{
uint8_t v___x_1881_; uint8_t v___x_1882_; 
v___x_1881_ = 0;
v___x_1882_ = lean_uint8_dec_eq(v_mask_1864_, v___x_1881_);
if (v___x_1882_ == 0)
{
uint8_t v___x_1883_; lean_object* v___x_1884_; 
v___x_1883_ = lean_uint8_land(v___x_1876_, v_mask_1864_);
v___x_1884_ = lean_byte_array_fset(v_masks_1865_, v_i_1874_, v___x_1883_);
lean_dec(v_i_1874_);
return v___x_1884_;
}
else
{
uint8_t v___x_1885_; lean_object* v___x_1886_; 
v___x_1885_ = 128;
v___x_1886_ = lean_byte_array_fset(v_masks_1865_, v_i_1874_, v___x_1885_);
lean_dec(v_i_1874_);
return v___x_1886_;
}
}
}
}
v___jp_1887_:
{
if (lean_obj_tag(v___y_1888_) == 0)
{
uint64_t v___x_1889_; 
v___x_1889_ = 1723ULL;
v___y_1868_ = v___x_1889_;
goto v___jp_1867_;
}
else
{
uint64_t v_hash_1890_; 
v_hash_1890_ = lean_ctor_get_uint64(v___y_1888_, sizeof(void*)*2);
v___y_1868_ = v_hash_1890_;
goto v___jp_1867_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_addMask___boxed(lean_object* v_00_u03b1_1892_, lean_object* v_mask_1893_, lean_object* v_masks_1894_, lean_object* v_c_1895_){
_start:
{
uint8_t v_mask_boxed_1896_; lean_object* v_res_1897_; 
v_mask_boxed_1896_ = lean_unbox(v_mask_1893_);
v_res_1897_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_addMask(v_00_u03b1_1892_, v_mask_boxed_1896_, v_masks_1894_, v_c_1895_);
lean_dec_ref(v_c_1895_);
return v_res_1897_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__0___redArg(uint8_t v___x_1898_, lean_object* v_as_1899_, size_t v_i_1900_, size_t v_stop_1901_, lean_object* v_b_1902_){
_start:
{
lean_object* v___y_1904_; uint64_t v___y_1909_; lean_object* v___y_1929_; uint8_t v___x_1932_; 
v___x_1932_ = lean_usize_dec_eq(v_i_1900_, v_stop_1901_);
if (v___x_1932_ == 0)
{
lean_object* v___x_1933_; lean_object* v_key_1934_; 
v___x_1933_ = lean_array_uget_borrowed(v_as_1899_, v_i_1900_);
v_key_1934_ = lean_ctor_get(v___x_1933_, 0);
v___y_1929_ = v_key_1934_;
goto v___jp_1928_;
}
else
{
return v_b_1902_;
}
v___jp_1903_:
{
size_t v___x_1905_; size_t v___x_1906_; 
v___x_1905_ = ((size_t)1ULL);
v___x_1906_ = lean_usize_add(v_i_1900_, v___x_1905_);
v_i_1900_ = v___x_1906_;
v_b_1902_ = v___y_1904_;
goto _start;
}
v___jp_1908_:
{
lean_object* v___x_1910_; uint64_t v___x_1911_; uint64_t v___x_1912_; uint64_t v___x_1913_; uint64_t v___x_1914_; lean_object* v_i_1915_; uint8_t v___x_1916_; 
v___x_1910_ = lean_byte_array_size(v_b_1902_);
v___x_1911_ = lean_uint64_of_nat(v___x_1910_);
v___x_1912_ = 1ULL;
v___x_1913_ = lean_uint64_sub(v___x_1911_, v___x_1912_);
v___x_1914_ = lean_uint64_land(v___y_1909_, v___x_1913_);
v_i_1915_ = lean_uint64_to_nat(v___x_1914_);
v___x_1916_ = lean_nat_dec_lt(v_i_1915_, v___x_1910_);
if (v___x_1916_ == 0)
{
lean_dec(v_i_1915_);
v___y_1904_ = v_b_1902_;
goto v___jp_1903_;
}
else
{
uint8_t v___x_1917_; uint8_t v___x_1918_; uint8_t v___x_1919_; 
v___x_1917_ = lean_byte_array_fget(v_b_1902_, v_i_1915_);
v___x_1918_ = 255;
v___x_1919_ = lean_uint8_dec_eq(v___x_1917_, v___x_1918_);
if (v___x_1919_ == 0)
{
uint8_t v___x_1920_; lean_object* v___x_1921_; 
v___x_1920_ = lean_uint8_land(v___x_1917_, v___x_1898_);
v___x_1921_ = lean_byte_array_fset(v_b_1902_, v_i_1915_, v___x_1920_);
lean_dec(v_i_1915_);
v___y_1904_ = v___x_1921_;
goto v___jp_1903_;
}
else
{
uint8_t v___x_1922_; uint8_t v___x_1923_; 
v___x_1922_ = 0;
v___x_1923_ = lean_uint8_dec_eq(v___x_1898_, v___x_1922_);
if (v___x_1923_ == 0)
{
uint8_t v___x_1924_; lean_object* v___x_1925_; 
v___x_1924_ = lean_uint8_land(v___x_1917_, v___x_1898_);
v___x_1925_ = lean_byte_array_fset(v_b_1902_, v_i_1915_, v___x_1924_);
lean_dec(v_i_1915_);
v___y_1904_ = v___x_1925_;
goto v___jp_1903_;
}
else
{
uint8_t v___x_1926_; lean_object* v___x_1927_; 
v___x_1926_ = 128;
v___x_1927_ = lean_byte_array_fset(v_b_1902_, v_i_1915_, v___x_1926_);
lean_dec(v_i_1915_);
v___y_1904_ = v___x_1927_;
goto v___jp_1903_;
}
}
}
}
v___jp_1928_:
{
if (lean_obj_tag(v___y_1929_) == 0)
{
uint64_t v___x_1930_; 
v___x_1930_ = 1723ULL;
v___y_1909_ = v___x_1930_;
goto v___jp_1908_;
}
else
{
uint64_t v_hash_1931_; 
v_hash_1931_ = lean_ctor_get_uint64(v___y_1929_, sizeof(void*)*2);
v___y_1909_ = v_hash_1931_;
goto v___jp_1908_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__0___redArg___boxed(lean_object* v___x_1935_, lean_object* v_as_1936_, lean_object* v_i_1937_, lean_object* v_stop_1938_, lean_object* v_b_1939_){
_start:
{
uint8_t v___x_514__boxed_1940_; size_t v_i_boxed_1941_; size_t v_stop_boxed_1942_; lean_object* v_res_1943_; 
v___x_514__boxed_1940_ = lean_unbox(v___x_1935_);
v_i_boxed_1941_ = lean_unbox_usize(v_i_1937_);
lean_dec(v_i_1937_);
v_stop_boxed_1942_ = lean_unbox_usize(v_stop_1938_);
lean_dec(v_stop_1938_);
v_res_1943_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__0___redArg(v___x_514__boxed_1940_, v_as_1936_, v_i_boxed_1941_, v_stop_boxed_1942_, v_b_1939_);
lean_dec_ref(v_as_1936_);
return v_res_1943_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__1___redArg(lean_object* v_covered_1946_, lean_object* v_as_1947_, size_t v_i_1948_, size_t v_stop_1949_, lean_object* v_b_1950_){
_start:
{
lean_object* v___y_1952_; uint8_t v___x_1956_; 
v___x_1956_ = lean_usize_dec_eq(v_i_1948_, v_stop_1949_);
if (v___x_1956_ == 0)
{
lean_object* v___x_1957_; lean_object* v_fst_1958_; lean_object* v_snd_1959_; lean_object* v___x_1960_; lean_object* v___x_1961_; uint64_t v___x_1962_; uint8_t v___x_1963_; uint8_t v___x_1964_; uint8_t v___x_1965_; lean_object* v___y_1967_; 
v___x_1957_ = lean_array_uget_borrowed(v_as_1947_, v_i_1948_);
v_fst_1958_ = lean_ctor_get(v___x_1957_, 0);
v_snd_1959_ = lean_ctor_get(v___x_1957_, 1);
v___x_1960_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__1___redArg___boxed__const__1));
v___x_1961_ = lean_array_get_borrowed(v___x_1960_, v_covered_1946_, v_fst_1958_);
v___x_1962_ = lean_unbox_uint64(v___x_1961_);
v___x_1963_ = lean_uint64_to_uint8(v___x_1962_);
v___x_1964_ = 127;
v___x_1965_ = lean_uint8_land(v___x_1963_, v___x_1964_);
switch(lean_obj_tag(v_snd_1959_))
{
case 0:
{
lean_object* v___x_1974_; 
v___x_1974_ = ((lean_object*)(l_Lean_instInhabitedConstTrie___redArg___closed__0));
v___y_1967_ = v___x_1974_;
goto v___jp_1966_;
}
case 1:
{
lean_object* v_children_1975_; 
v_children_1975_ = lean_ctor_get(v_snd_1959_, 1);
v___y_1967_ = v_children_1975_;
goto v___jp_1966_;
}
case 2:
{
lean_object* v_children_1976_; 
v_children_1976_ = lean_ctor_get(v_snd_1959_, 2);
v___y_1967_ = v_children_1976_;
goto v___jp_1966_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1966_:
{
lean_object* v___x_1968_; lean_object* v___x_1969_; uint8_t v___x_1970_; 
v___x_1968_ = lean_unsigned_to_nat(0u);
v___x_1969_ = lean_array_get_size(v___y_1967_);
v___x_1970_ = lean_nat_dec_lt(v___x_1968_, v___x_1969_);
if (v___x_1970_ == 0)
{
v___y_1952_ = v_b_1950_;
goto v___jp_1951_;
}
else
{
size_t v___x_1971_; size_t v___x_1972_; lean_object* v___x_1973_; 
v___x_1971_ = ((size_t)0ULL);
v___x_1972_ = lean_usize_of_nat(v___x_1969_);
v___x_1973_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__0___redArg(v___x_1965_, v___y_1967_, v___x_1971_, v___x_1972_, v_b_1950_);
v___y_1952_ = v___x_1973_;
goto v___jp_1951_;
}
}
}
else
{
return v_b_1950_;
}
v___jp_1951_:
{
size_t v___x_1953_; size_t v___x_1954_; 
v___x_1953_ = ((size_t)1ULL);
v___x_1954_ = lean_usize_add(v_i_1948_, v___x_1953_);
v_i_1948_ = v___x_1954_;
v_b_1950_ = v___y_1952_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__1___redArg___boxed(lean_object* v_covered_1977_, lean_object* v_as_1978_, lean_object* v_i_1979_, lean_object* v_stop_1980_, lean_object* v_b_1981_){
_start:
{
size_t v_i_boxed_1982_; size_t v_stop_boxed_1983_; lean_object* v_res_1984_; 
v_i_boxed_1982_ = lean_unbox_usize(v_i_1979_);
lean_dec(v_i_1979_);
v_stop_boxed_1983_ = lean_unbox_usize(v_stop_1980_);
lean_dec(v_stop_1980_);
v_res_1984_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__1___redArg(v_covered_1977_, v_as_1978_, v_i_boxed_1982_, v_stop_boxed_1983_, v_b_1981_);
lean_dec_ref(v_as_1978_);
lean_dec_ref(v_covered_1977_);
return v_res_1984_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks___redArg(lean_object* v_cands_1985_, lean_object* v_covered_1986_, lean_object* v_n_1987_){
_start:
{
uint8_t v___x_1988_; lean_object* v___x_1989_; lean_object* v___x_1990_; lean_object* v___x_1991_; uint8_t v___x_1992_; 
v___x_1988_ = 255;
v___x_1989_ = lean_byte_array_replicate(v_n_1987_, v___x_1988_);
v___x_1990_ = lean_unsigned_to_nat(0u);
v___x_1991_ = lean_array_get_size(v_cands_1985_);
v___x_1992_ = lean_nat_dec_lt(v___x_1990_, v___x_1991_);
if (v___x_1992_ == 0)
{
return v___x_1989_;
}
else
{
size_t v___x_1993_; size_t v___x_1994_; lean_object* v___x_1995_; 
v___x_1993_ = ((size_t)0ULL);
v___x_1994_ = lean_usize_of_nat(v___x_1991_);
v___x_1995_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__1___redArg(v_covered_1986_, v_cands_1985_, v___x_1993_, v___x_1994_, v___x_1989_);
return v___x_1995_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks___redArg___boxed(lean_object* v_cands_1996_, lean_object* v_covered_1997_, lean_object* v_n_1998_){
_start:
{
lean_object* v_res_1999_; 
v_res_1999_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks___redArg(v_cands_1996_, v_covered_1997_, v_n_1998_);
lean_dec(v_n_1998_);
lean_dec_ref(v_covered_1997_);
lean_dec_ref(v_cands_1996_);
return v_res_1999_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks(lean_object* v_00_u03b1_2000_, lean_object* v_cands_2001_, lean_object* v_covered_2002_, lean_object* v_n_2003_){
_start:
{
lean_object* v___x_2004_; 
v___x_2004_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks___redArg(v_cands_2001_, v_covered_2002_, v_n_2003_);
return v___x_2004_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks___boxed(lean_object* v_00_u03b1_2005_, lean_object* v_cands_2006_, lean_object* v_covered_2007_, lean_object* v_n_2008_){
_start:
{
lean_object* v_res_2009_; 
v_res_2009_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks(v_00_u03b1_2005_, v_cands_2006_, v_covered_2007_, v_n_2008_);
lean_dec(v_n_2008_);
lean_dec_ref(v_covered_2007_);
lean_dec_ref(v_cands_2006_);
return v_res_2009_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__0(lean_object* v_00_u03b1_2010_, uint8_t v___x_2011_, lean_object* v_as_2012_, size_t v_i_2013_, size_t v_stop_2014_, lean_object* v_b_2015_){
_start:
{
lean_object* v___x_2016_; 
v___x_2016_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__0___redArg(v___x_2011_, v_as_2012_, v_i_2013_, v_stop_2014_, v_b_2015_);
return v___x_2016_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__0___boxed(lean_object* v_00_u03b1_2017_, lean_object* v___x_2018_, lean_object* v_as_2019_, lean_object* v_i_2020_, lean_object* v_stop_2021_, lean_object* v_b_2022_){
_start:
{
uint8_t v___x_662__boxed_2023_; size_t v_i_boxed_2024_; size_t v_stop_boxed_2025_; lean_object* v_res_2026_; 
v___x_662__boxed_2023_ = lean_unbox(v___x_2018_);
v_i_boxed_2024_ = lean_unbox_usize(v_i_2020_);
lean_dec(v_i_2020_);
v_stop_boxed_2025_ = lean_unbox_usize(v_stop_2021_);
lean_dec(v_stop_2021_);
v_res_2026_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__0(v_00_u03b1_2017_, v___x_662__boxed_2023_, v_as_2019_, v_i_boxed_2024_, v_stop_boxed_2025_, v_b_2022_);
lean_dec_ref(v_as_2019_);
return v_res_2026_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__1(lean_object* v_00_u03b1_2027_, lean_object* v_covered_2028_, lean_object* v_as_2029_, size_t v_i_2030_, size_t v_stop_2031_, lean_object* v_b_2032_){
_start:
{
lean_object* v___x_2033_; 
v___x_2033_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__1___redArg(v_covered_2028_, v_as_2029_, v_i_2030_, v_stop_2031_, v_b_2032_);
return v___x_2033_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__1___boxed(lean_object* v_00_u03b1_2034_, lean_object* v_covered_2035_, lean_object* v_as_2036_, lean_object* v_i_2037_, lean_object* v_stop_2038_, lean_object* v_b_2039_){
_start:
{
size_t v_i_boxed_2040_; size_t v_stop_boxed_2041_; lean_object* v_res_2042_; 
v_i_boxed_2040_ = lean_unbox_usize(v_i_2037_);
lean_dec(v_i_2037_);
v_stop_boxed_2041_ = lean_unbox_usize(v_stop_2038_);
lean_dec(v_stop_2038_);
v_res_2042_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__1(v_00_u03b1_2034_, v_covered_2035_, v_as_2036_, v_i_boxed_2040_, v_stop_boxed_2041_, v_b_2039_);
lean_dec_ref(v_as_2036_);
lean_dec_ref(v_covered_2035_);
return v_res_2042_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_ConstTrie_0__Lean_ImportedConsts_needsCheck(lean_object* v_masks_2043_, uint64_t v_hash_2044_){
_start:
{
uint8_t v___x_2045_; uint8_t v___x_2046_; 
v___x_2045_ = l_ByteArray_isEmpty(v_masks_2043_);
v___x_2046_ = 1;
if (v___x_2045_ == 0)
{
lean_object* v___x_2047_; uint64_t v___x_2048_; uint64_t v___x_2049_; uint64_t v___x_2050_; uint64_t v___x_2051_; lean_object* v_i_2052_; uint8_t v___x_2053_; 
v___x_2047_ = lean_byte_array_size(v_masks_2043_);
v___x_2048_ = lean_uint64_of_nat(v___x_2047_);
v___x_2049_ = 1ULL;
v___x_2050_ = lean_uint64_sub(v___x_2048_, v___x_2049_);
v___x_2051_ = lean_uint64_land(v_hash_2044_, v___x_2050_);
v_i_2052_ = lean_uint64_to_nat(v___x_2051_);
v___x_2053_ = lean_nat_dec_lt(v_i_2052_, v___x_2047_);
if (v___x_2053_ == 0)
{
lean_dec(v_i_2052_);
return v___x_2046_;
}
else
{
uint8_t v___x_2054_; uint8_t v___x_2055_; uint8_t v___x_2056_; 
v___x_2054_ = lean_byte_array_fget(v_masks_2043_, v_i_2052_);
lean_dec(v_i_2052_);
v___x_2055_ = 0;
v___x_2056_ = lean_uint8_dec_eq(v___x_2054_, v___x_2055_);
return v___x_2056_;
}
}
else
{
return v___x_2046_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_needsCheck___boxed(lean_object* v_masks_2057_, lean_object* v_hash_2058_){
_start:
{
uint64_t v_hash_boxed_2059_; uint8_t v_res_2060_; lean_object* v_r_2061_; 
v_hash_boxed_2059_ = lean_unbox_uint64(v_hash_2058_);
lean_dec_ref(v_hash_2058_);
v_res_2060_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_needsCheck(v_masks_2057_, v_hash_boxed_2059_);
lean_dec_ref(v_masks_2057_);
v_r_2061_ = lean_box(v_res_2060_);
return v_r_2061_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_masksFor___redArg(lean_object* v_cands_2062_, lean_object* v_covered_2063_, lean_object* v_total_2064_){
_start:
{
lean_object* v___x_2065_; lean_object* v___x_2066_; uint8_t v___x_2067_; 
v___x_2065_ = lean_array_get_size(v_covered_2063_);
v___x_2066_ = lean_unsigned_to_nat(0u);
v___x_2067_ = lean_nat_dec_eq(v___x_2065_, v___x_2066_);
if (v___x_2067_ == 0)
{
lean_object* v___x_2068_; uint8_t v___x_2069_; 
v___x_2068_ = lean_unsigned_to_nat(64u);
v___x_2069_ = lean_nat_dec_lt(v_total_2064_, v___x_2068_);
if (v___x_2069_ == 0)
{
lean_object* v___x_2070_; lean_object* v___x_2071_; lean_object* v___x_2072_; lean_object* v___x_2073_; lean_object* v___x_2074_; lean_object* v___x_2075_; 
v___x_2070_ = lean_unsigned_to_nat(1u);
v___x_2071_ = lean_nat_log2(v_total_2064_);
v___x_2072_ = lean_unsigned_to_nat(3u);
v___x_2073_ = lean_nat_add(v___x_2071_, v___x_2072_);
lean_dec(v___x_2071_);
v___x_2074_ = lean_nat_shiftl(v___x_2070_, v___x_2073_);
lean_dec(v___x_2073_);
v___x_2075_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks___redArg(v_cands_2062_, v_covered_2063_, v___x_2074_);
lean_dec(v___x_2074_);
return v___x_2075_;
}
else
{
lean_object* v___x_2076_; 
v___x_2076_ = l_ByteArray_empty;
return v___x_2076_;
}
}
else
{
lean_object* v___x_2077_; 
v___x_2077_ = l_ByteArray_empty;
return v___x_2077_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_masksFor___redArg___boxed(lean_object* v_cands_2078_, lean_object* v_covered_2079_, lean_object* v_total_2080_){
_start:
{
lean_object* v_res_2081_; 
v_res_2081_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_masksFor___redArg(v_cands_2078_, v_covered_2079_, v_total_2080_);
lean_dec(v_total_2080_);
lean_dec_ref(v_covered_2079_);
lean_dec_ref(v_cands_2078_);
return v_res_2081_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_masksFor(lean_object* v_00_u03b1_2082_, lean_object* v_cands_2083_, lean_object* v_covered_2084_, lean_object* v_total_2085_){
_start:
{
lean_object* v___x_2086_; lean_object* v___x_2087_; uint8_t v___x_2088_; 
v___x_2086_ = lean_array_get_size(v_covered_2084_);
v___x_2087_ = lean_unsigned_to_nat(0u);
v___x_2088_ = lean_nat_dec_eq(v___x_2086_, v___x_2087_);
if (v___x_2088_ == 0)
{
lean_object* v___x_2089_; uint8_t v___x_2090_; 
v___x_2089_ = lean_unsigned_to_nat(64u);
v___x_2090_ = lean_nat_dec_lt(v_total_2085_, v___x_2089_);
if (v___x_2090_ == 0)
{
lean_object* v___x_2091_; lean_object* v___x_2092_; lean_object* v___x_2093_; lean_object* v___x_2094_; lean_object* v___x_2095_; lean_object* v___x_2096_; 
v___x_2091_ = lean_unsigned_to_nat(1u);
v___x_2092_ = lean_nat_log2(v_total_2085_);
v___x_2093_ = lean_unsigned_to_nat(3u);
v___x_2094_ = lean_nat_add(v___x_2092_, v___x_2093_);
lean_dec(v___x_2092_);
v___x_2095_ = lean_nat_shiftl(v___x_2091_, v___x_2094_);
lean_dec(v___x_2094_);
v___x_2096_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks___redArg(v_cands_2083_, v_covered_2084_, v___x_2095_);
lean_dec(v___x_2095_);
return v___x_2096_;
}
else
{
lean_object* v___x_2097_; 
v___x_2097_ = l_ByteArray_empty;
return v___x_2097_;
}
}
else
{
lean_object* v___x_2098_; 
v___x_2098_ = l_ByteArray_empty;
return v___x_2098_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_masksFor___boxed(lean_object* v_00_u03b1_2099_, lean_object* v_cands_2100_, lean_object* v_covered_2101_, lean_object* v_total_2102_){
_start:
{
lean_object* v_res_2103_; 
v_res_2103_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_masksFor(v_00_u03b1_2099_, v_cands_2100_, v_covered_2101_, v_total_2102_);
lean_dec(v_total_2102_);
lean_dec_ref(v_covered_2101_);
lean_dec_ref(v_cands_2100_);
return v_res_2103_;
}
}
static lean_object* _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0(void){
_start:
{
lean_object* v___x_2104_; lean_object* v___x_2105_; lean_object* v___x_2106_; 
v___x_2104_ = lean_obj_once(&l_Lean_instInhabitedConstTrie___closed__0, &l_Lean_instInhabitedConstTrie___closed__0_once, _init_l_Lean_instInhabitedConstTrie___closed__0);
v___x_2105_ = lean_unsigned_to_nat(0u);
v___x_2106_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2106_, 0, v___x_2105_);
lean_ctor_set(v___x_2106_, 1, v___x_2104_);
return v___x_2106_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg(lean_object* v_single_2107_, lean_object* v_multi_2108_, lean_object* v_groups_2109_, lean_object* v_k_2110_, lean_object* v_s_2111_){
_start:
{
lean_object* v___x_2112_; uint8_t v___x_2113_; 
v___x_2112_ = lean_array_get_size(v_groups_2109_);
v___x_2113_ = lean_nat_dec_lt(v_k_2110_, v___x_2112_);
if (v___x_2113_ == 0)
{
lean_dec(v_k_2110_);
lean_dec(v_multi_2108_);
lean_dec(v_single_2107_);
return v_s_2111_;
}
else
{
lean_object* v_g_2114_; lean_object* v___x_2115_; lean_object* v___x_2116_; lean_object* v___x_2117_; uint8_t v___x_2118_; 
v_g_2114_ = lean_array_fget_borrowed(v_groups_2109_, v_k_2110_);
v___x_2115_ = lean_unsigned_to_nat(1u);
v___x_2116_ = lean_nat_add(v_k_2110_, v___x_2115_);
lean_dec(v_k_2110_);
v___x_2117_ = lean_array_get_size(v_g_2114_);
v___x_2118_ = lean_nat_dec_eq(v___x_2117_, v___x_2115_);
if (v___x_2118_ == 0)
{
lean_object* v___x_2119_; 
lean_inc(v_multi_2108_);
lean_inc(v_g_2114_);
v___x_2119_ = lean_apply_4(v_multi_2108_, v_s_2111_, v_g_2114_, lean_box(0), lean_box(0));
v_k_2110_ = v___x_2116_;
v_s_2111_ = v___x_2119_;
goto _start;
}
else
{
lean_object* v___x_2121_; lean_object* v___x_2122_; lean_object* v___x_2123_; lean_object* v_fst_2124_; lean_object* v_snd_2125_; lean_object* v___x_2126_; 
v___x_2121_ = lean_unsigned_to_nat(0u);
v___x_2122_ = lean_obj_once(&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0, &l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0_once, _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0);
v___x_2123_ = lean_array_get_borrowed(v___x_2122_, v_g_2114_, v___x_2121_);
v_fst_2124_ = lean_ctor_get(v___x_2123_, 0);
v_snd_2125_ = lean_ctor_get(v___x_2123_, 1);
lean_inc(v_single_2107_);
lean_inc(v_snd_2125_);
lean_inc(v_fst_2124_);
v___x_2126_ = lean_apply_3(v_single_2107_, v_s_2111_, v_fst_2124_, v_snd_2125_);
v_k_2110_ = v___x_2116_;
v_s_2111_ = v___x_2126_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___boxed(lean_object* v_single_2128_, lean_object* v_multi_2129_, lean_object* v_groups_2130_, lean_object* v_k_2131_, lean_object* v_s_2132_){
_start:
{
lean_object* v_res_2133_; 
v_res_2133_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg(v_single_2128_, v_multi_2129_, v_groups_2130_, v_k_2131_, v_s_2132_);
lean_dec_ref(v_groups_2130_);
return v_res_2133_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush(lean_object* v_00_u03b1_2134_, lean_object* v_00_u03c3_2135_, lean_object* v_cands_2136_, lean_object* v_single_2137_, lean_object* v_multi_2138_, lean_object* v_groups_2139_, lean_object* v_hgroups_2140_, lean_object* v_k_2141_, lean_object* v_s_2142_){
_start:
{
lean_object* v___x_2143_; 
v___x_2143_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg(v_single_2137_, v_multi_2138_, v_groups_2139_, v_k_2141_, v_s_2142_);
return v___x_2143_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___boxed(lean_object* v_00_u03b1_2144_, lean_object* v_00_u03c3_2145_, lean_object* v_cands_2146_, lean_object* v_single_2147_, lean_object* v_multi_2148_, lean_object* v_groups_2149_, lean_object* v_hgroups_2150_, lean_object* v_k_2151_, lean_object* v_s_2152_){
_start:
{
lean_object* v_res_2153_; 
v_res_2153_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush(v_00_u03b1_2144_, v_00_u03c3_2145_, v_cands_2146_, v_single_2147_, v_multi_2148_, v_groups_2149_, v_hgroups_2150_, v_k_2151_, v_s_2152_);
lean_dec_ref(v_groups_2149_);
lean_dec_ref(v_cands_2146_);
return v_res_2153_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___redArg(uint64_t v___x_2154_, uint64_t v_hash_u2080_2155_, lean_object* v_c_2156_, lean_object* v_as_2157_, lean_object* v_j_2158_){
_start:
{
uint8_t v___y_2164_; lean_object* v___x_2166_; uint8_t v___x_2167_; 
v___x_2166_ = lean_array_get_size(v_as_2157_);
v___x_2167_ = lean_nat_dec_lt(v_j_2158_, v___x_2166_);
if (v___x_2167_ == 0)
{
lean_object* v___x_2168_; 
lean_dec(v_j_2158_);
v___x_2168_ = lean_box(0);
return v___x_2168_;
}
else
{
lean_object* v___x_2169_; lean_object* v___x_2170_; lean_object* v___x_2171_; lean_object* v___x_2172_; lean_object* v_snd_2173_; uint8_t v___x_2174_; lean_object* v___y_2176_; lean_object* v___y_2177_; lean_object* v___y_2185_; lean_object* v_key_2187_; 
v___x_2169_ = lean_unsigned_to_nat(0u);
v___x_2170_ = lean_obj_once(&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0, &l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0_once, _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0);
v___x_2171_ = lean_array_fget_borrowed(v_as_2157_, v_j_2158_);
v___x_2172_ = lean_array_get_borrowed(v___x_2170_, v___x_2171_, v___x_2169_);
v_snd_2173_ = lean_ctor_get(v___x_2172_, 1);
v___x_2174_ = lean_uint64_dec_eq(v___x_2154_, v_hash_u2080_2155_);
v_key_2187_ = lean_ctor_get(v_snd_2173_, 0);
v___y_2185_ = v_key_2187_;
goto v___jp_2184_;
v___jp_2175_:
{
switch(lean_obj_tag(v___y_2176_))
{
case 0:
{
if (lean_obj_tag(v___y_2177_) == 0)
{
v___y_2164_ = v___x_2174_;
goto v___jp_2163_;
}
else
{
goto v___jp_2159_;
}
}
case 1:
{
if (lean_obj_tag(v___y_2177_) == 1)
{
lean_object* v_str_2178_; lean_object* v_str_2179_; uint8_t v___x_2180_; 
v_str_2178_ = lean_ctor_get(v___y_2176_, 1);
v_str_2179_ = lean_ctor_get(v___y_2177_, 1);
v___x_2180_ = lean_string_dec_eq(v_str_2178_, v_str_2179_);
v___y_2164_ = v___x_2180_;
goto v___jp_2163_;
}
else
{
goto v___jp_2159_;
}
}
case 2:
{
if (lean_obj_tag(v___y_2177_) == 2)
{
lean_object* v_i_2181_; lean_object* v_i_2182_; uint8_t v___x_2183_; 
v_i_2181_ = lean_ctor_get(v___y_2176_, 1);
v_i_2182_ = lean_ctor_get(v___y_2177_, 1);
v___x_2183_ = lean_nat_dec_eq(v_i_2181_, v_i_2182_);
v___y_2164_ = v___x_2183_;
goto v___jp_2163_;
}
else
{
goto v___jp_2159_;
}
}
default: LEAN_UNREACHABLE();
}
}
v___jp_2184_:
{
lean_object* v_key_2186_; 
v_key_2186_ = lean_ctor_get(v_c_2156_, 0);
v___y_2176_ = v___y_2185_;
v___y_2177_ = v_key_2186_;
goto v___jp_2175_;
}
}
v___jp_2159_:
{
lean_object* v___x_2160_; lean_object* v___x_2161_; 
v___x_2160_ = lean_unsigned_to_nat(1u);
v___x_2161_ = lean_nat_add(v_j_2158_, v___x_2160_);
lean_dec(v_j_2158_);
v_j_2158_ = v___x_2161_;
goto _start;
}
v___jp_2163_:
{
if (v___y_2164_ == 0)
{
goto v___jp_2159_;
}
else
{
lean_object* v___x_2165_; 
v___x_2165_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2165_, 0, v_j_2158_);
return v___x_2165_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___redArg___boxed(lean_object* v___x_2188_, lean_object* v_hash_u2080_2189_, lean_object* v_c_2190_, lean_object* v_as_2191_, lean_object* v_j_2192_){
_start:
{
uint64_t v___x_478__boxed_2193_; uint64_t v_hash_u2080_boxed_2194_; lean_object* v_res_2195_; 
v___x_478__boxed_2193_ = lean_unbox_uint64(v___x_2188_);
lean_dec_ref(v___x_2188_);
v_hash_u2080_boxed_2194_ = lean_unbox_uint64(v_hash_u2080_2189_);
lean_dec_ref(v_hash_u2080_2189_);
v_res_2195_ = l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___redArg(v___x_478__boxed_2193_, v_hash_u2080_boxed_2194_, v_c_2190_, v_as_2191_, v_j_2192_);
lean_dec_ref(v_as_2191_);
lean_dec_ref(v_c_2190_);
return v_res_2195_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(lean_object* v_sorted_2196_, uint64_t v_hash_u2080_2197_, lean_object* v_idx_2198_, lean_object* v_groups_2199_){
_start:
{
lean_object* v_val_2201_; lean_object* v___x_2205_; uint8_t v___x_2206_; 
v___x_2205_ = lean_array_get_size(v_sorted_2196_);
v___x_2206_ = lean_nat_dec_lt(v_idx_2198_, v___x_2205_);
if (v___x_2206_ == 0)
{
lean_object* v___x_2207_; 
v___x_2207_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2207_, 0, v_groups_2199_);
lean_ctor_set(v___x_2207_, 1, v_idx_2198_);
return v___x_2207_;
}
else
{
lean_object* v___x_2208_; uint64_t v_hash_2209_; lean_object* v_idx_2210_; lean_object* v_c_2211_; uint8_t v___x_2212_; 
v___x_2208_ = lean_array_fget_borrowed(v_sorted_2196_, v_idx_2198_);
v_hash_2209_ = lean_ctor_get_uint64(v___x_2208_, sizeof(void*)*2);
v_idx_2210_ = lean_ctor_get(v___x_2208_, 0);
v_c_2211_ = lean_ctor_get(v___x_2208_, 1);
v___x_2212_ = lean_uint64_dec_eq(v_hash_2209_, v_hash_u2080_2197_);
if (v___x_2212_ == 0)
{
lean_object* v___x_2213_; 
v___x_2213_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2213_, 0, v_groups_2199_);
lean_ctor_set(v___x_2213_, 1, v_idx_2198_);
return v___x_2213_;
}
else
{
lean_object* v___x_2214_; lean_object* v___x_2215_; 
v___x_2214_ = lean_unsigned_to_nat(0u);
v___x_2215_ = l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___redArg(v_hash_2209_, v_hash_u2080_2197_, v_c_2211_, v_groups_2199_, v___x_2214_);
if (!lean_is_scalar(v___x_2215_))
{
lean_object* v_val_2221_; lean_object* v___x_2222_; uint8_t v___x_2223_; 
v_val_2221_ = lean_ctor_get(v___x_2215_, 0);
lean_inc(v_val_2221_);
lean_dec_ref_known(v___x_2215_, 1);
v___x_2222_ = lean_array_get_size(v_groups_2199_);
v___x_2223_ = lean_nat_dec_lt(v_val_2221_, v___x_2222_);
if (v___x_2223_ == 0)
{
lean_dec(v_val_2221_);
v_val_2201_ = v_groups_2199_;
goto v___jp_2200_;
}
else
{
lean_object* v_xs_2224_; lean_object* v_v_2225_; lean_object* v___x_2226_; lean_object* v_xs_x27_2227_; lean_object* v___x_2228_; lean_object* v___x_2229_; lean_object* v___x_2230_; 
v_xs_2224_ = lean_ensure_exclusive_array(v_groups_2199_);
v_v_2225_ = lean_array_fget_borrowed(v_xs_2224_, v_val_2221_);
v___x_2226_ = lean_box(0);
v_xs_x27_2227_ = lean_array_fset_exclusive_no_dec(v_xs_2224_, v_val_2221_, v___x_2226_);
lean_inc_ref(v_c_2211_);
lean_inc(v_idx_2210_);
v___x_2228_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2228_, 0, v_idx_2210_);
lean_ctor_set(v___x_2228_, 1, v_c_2211_);
v___x_2229_ = lean_array_push(v_v_2225_, v___x_2228_);
v___x_2230_ = lean_array_fset(v_xs_x27_2227_, v_val_2221_, v___x_2229_);
lean_dec(v_val_2221_);
v_val_2201_ = v___x_2230_;
goto v___jp_2200_;
}
}
else
{
lean_object* v___x_2216_; lean_object* v___x_2217_; lean_object* v___x_2218_; lean_object* v___x_2219_; lean_object* v___x_2220_; 
lean_inc_ref(v_c_2211_);
lean_inc(v_idx_2210_);
v___x_2216_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2216_, 0, v_idx_2210_);
lean_ctor_set(v___x_2216_, 1, v_c_2211_);
v___x_2217_ = lean_unsigned_to_nat(1u);
v___x_2218_ = lean_mk_empty_array_with_capacity(v___x_2217_);
v___x_2219_ = lean_array_push(v___x_2218_, v___x_2216_);
v___x_2220_ = lean_array_push(v_groups_2199_, v___x_2219_);
v_val_2201_ = v___x_2220_;
goto v___jp_2200_;
}
}
}
v___jp_2200_:
{
lean_object* v___x_2202_; lean_object* v___x_2203_; 
v___x_2202_ = lean_unsigned_to_nat(1u);
v___x_2203_ = lean_nat_add(v_idx_2198_, v___x_2202_);
lean_dec(v_idx_2198_);
v_idx_2198_ = v___x_2203_;
v_groups_2199_ = v_val_2201_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg___boxed(lean_object* v_sorted_2231_, lean_object* v_hash_u2080_2232_, lean_object* v_idx_2233_, lean_object* v_groups_2234_){
_start:
{
uint64_t v_hash_u2080_boxed_2235_; lean_object* v_res_2236_; 
v_hash_u2080_boxed_2235_ = lean_unbox_uint64(v_hash_u2080_2232_);
lean_dec_ref(v_hash_u2080_2232_);
v_res_2236_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(v_sorted_2231_, v_hash_u2080_boxed_2235_, v_idx_2233_, v_groups_2234_);
lean_dec_ref(v_sorted_2231_);
return v_res_2236_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather(lean_object* v_00_u03b1_2237_, lean_object* v_cands_2238_, lean_object* v_sorted_2239_, uint64_t v_hash_u2080_2240_, lean_object* v_idx_2241_, lean_object* v_groups_2242_, lean_object* v_hgroups_2243_){
_start:
{
lean_object* v___x_2244_; 
v___x_2244_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(v_sorted_2239_, v_hash_u2080_2240_, v_idx_2241_, v_groups_2242_);
return v___x_2244_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___boxed(lean_object* v_00_u03b1_2245_, lean_object* v_cands_2246_, lean_object* v_sorted_2247_, lean_object* v_hash_u2080_2248_, lean_object* v_idx_2249_, lean_object* v_groups_2250_, lean_object* v_hgroups_2251_){
_start:
{
uint64_t v_hash_u2080_boxed_2252_; lean_object* v_res_2253_; 
v_hash_u2080_boxed_2252_ = lean_unbox_uint64(v_hash_u2080_2248_);
lean_dec_ref(v_hash_u2080_2248_);
v_res_2253_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather(v_00_u03b1_2245_, v_cands_2246_, v_sorted_2247_, v_hash_u2080_boxed_2252_, v_idx_2249_, v_groups_2250_, v_hgroups_2251_);
lean_dec_ref(v_sorted_2247_);
lean_dec_ref(v_cands_2246_);
return v_res_2253_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0(lean_object* v_00_u03b1_2254_, uint64_t v___x_2255_, uint64_t v_hash_u2080_2256_, lean_object* v_c_2257_, lean_object* v_as_2258_, lean_object* v_j_2259_){
_start:
{
lean_object* v___x_2260_; 
v___x_2260_ = l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___redArg(v___x_2255_, v_hash_u2080_2256_, v_c_2257_, v_as_2258_, v_j_2259_);
return v___x_2260_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___boxed(lean_object* v_00_u03b1_2261_, lean_object* v___x_2262_, lean_object* v_hash_u2080_2263_, lean_object* v_c_2264_, lean_object* v_as_2265_, lean_object* v_j_2266_){
_start:
{
uint64_t v___x_609__boxed_2267_; uint64_t v_hash_u2080_boxed_2268_; lean_object* v_res_2269_; 
v___x_609__boxed_2267_ = lean_unbox_uint64(v___x_2262_);
lean_dec_ref(v___x_2262_);
v_hash_u2080_boxed_2268_ = lean_unbox_uint64(v_hash_u2080_2263_);
lean_dec_ref(v_hash_u2080_2263_);
v_res_2269_ = l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0(v_00_u03b1_2261_, v___x_609__boxed_2267_, v_hash_u2080_boxed_2268_, v_c_2264_, v_as_2265_, v_j_2266_);
lean_dec_ref(v_as_2265_);
lean_dec_ref(v_c_2264_);
return v_res_2269_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(lean_object* v_single_2270_, lean_object* v_multi_2271_, lean_object* v_sorted_2272_, lean_object* v_idx_2273_, lean_object* v_s_2274_){
_start:
{
lean_object* v___x_2275_; uint8_t v___x_2276_; 
v___x_2275_ = lean_array_get_size(v_sorted_2272_);
v___x_2276_ = lean_nat_dec_lt(v_idx_2273_, v___x_2275_);
if (v___x_2276_ == 0)
{
lean_dec(v_idx_2273_);
lean_dec(v_multi_2271_);
lean_dec(v_single_2270_);
return v_s_2274_;
}
else
{
lean_object* v___x_2277_; uint64_t v_hash_2278_; lean_object* v_idx_2279_; lean_object* v_c_2280_; lean_object* v___x_2281_; lean_object* v_idx_2282_; uint8_t v___x_2283_; 
v___x_2277_ = lean_array_fget_borrowed(v_sorted_2272_, v_idx_2273_);
v_hash_2278_ = lean_ctor_get_uint64(v___x_2277_, sizeof(void*)*2);
v_idx_2279_ = lean_ctor_get(v___x_2277_, 0);
v_c_2280_ = lean_ctor_get(v___x_2277_, 1);
v___x_2281_ = lean_unsigned_to_nat(1u);
v_idx_2282_ = lean_nat_add(v_idx_2273_, v___x_2281_);
lean_dec(v_idx_2273_);
v___x_2283_ = lean_nat_dec_lt(v_idx_2282_, v___x_2275_);
if (v___x_2283_ == 0)
{
lean_object* v___x_2284_; 
lean_inc(v_single_2270_);
lean_inc_ref(v_c_2280_);
lean_inc(v_idx_2279_);
v___x_2284_ = lean_apply_3(v_single_2270_, v_s_2274_, v_idx_2279_, v_c_2280_);
v_idx_2273_ = v_idx_2282_;
v_s_2274_ = v___x_2284_;
goto _start;
}
else
{
lean_object* v___x_2286_; uint64_t v_hash_2287_; uint8_t v___x_2288_; 
v___x_2286_ = lean_array_fget_borrowed(v_sorted_2272_, v_idx_2282_);
v_hash_2287_ = lean_ctor_get_uint64(v___x_2286_, sizeof(void*)*2);
v___x_2288_ = lean_uint64_dec_eq(v_hash_2287_, v_hash_2278_);
if (v___x_2288_ == 0)
{
lean_object* v___x_2289_; 
lean_inc(v_single_2270_);
lean_inc_ref(v_c_2280_);
lean_inc(v_idx_2279_);
v___x_2289_ = lean_apply_3(v_single_2270_, v_s_2274_, v_idx_2279_, v_c_2280_);
v_idx_2273_ = v_idx_2282_;
v_s_2274_ = v___x_2289_;
goto _start;
}
else
{
lean_object* v___x_2291_; lean_object* v___x_2292_; lean_object* v___x_2293_; lean_object* v___x_2294_; lean_object* v_val_2295_; lean_object* v_fst_2296_; lean_object* v_snd_2297_; lean_object* v___x_2298_; lean_object* v___x_2299_; 
lean_inc_ref(v_c_2280_);
lean_inc(v_idx_2279_);
v___x_2291_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2291_, 0, v_idx_2279_);
lean_ctor_set(v___x_2291_, 1, v_c_2280_);
v___x_2292_ = lean_mk_empty_array_with_capacity(v___x_2281_);
lean_inc_ref(v___x_2292_);
v___x_2293_ = lean_array_push(v___x_2292_, v___x_2291_);
v___x_2294_ = lean_array_push(v___x_2292_, v___x_2293_);
v_val_2295_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(v_sorted_2272_, v_hash_2278_, v_idx_2282_, v___x_2294_);
v_fst_2296_ = lean_ctor_get(v_val_2295_, 0);
lean_inc(v_fst_2296_);
v_snd_2297_ = lean_ctor_get(v_val_2295_, 1);
lean_inc(v_snd_2297_);
lean_dec_ref(v_val_2295_);
v___x_2298_ = lean_unsigned_to_nat(0u);
lean_inc(v_multi_2271_);
lean_inc(v_single_2270_);
v___x_2299_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg(v_single_2270_, v_multi_2271_, v_fst_2296_, v___x_2298_, v_s_2274_);
lean_dec(v_fst_2296_);
v_idx_2273_ = v_snd_2297_;
v_s_2274_ = v___x_2299_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg___boxed(lean_object* v_single_2301_, lean_object* v_multi_2302_, lean_object* v_sorted_2303_, lean_object* v_idx_2304_, lean_object* v_s_2305_){
_start:
{
lean_object* v_res_2306_; 
v_res_2306_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2301_, v_multi_2302_, v_sorted_2303_, v_idx_2304_, v_s_2305_);
lean_dec_ref(v_sorted_2303_);
return v_res_2306_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go(lean_object* v_00_u03b1_2307_, lean_object* v_00_u03c3_2308_, lean_object* v_cands_2309_, lean_object* v_single_2310_, lean_object* v_multi_2311_, lean_object* v_sorted_2312_, lean_object* v_idx_2313_, lean_object* v_s_2314_){
_start:
{
lean_object* v___x_2315_; 
v___x_2315_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2310_, v_multi_2311_, v_sorted_2312_, v_idx_2313_, v_s_2314_);
return v___x_2315_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___boxed(lean_object* v_00_u03b1_2316_, lean_object* v_00_u03c3_2317_, lean_object* v_cands_2318_, lean_object* v_single_2319_, lean_object* v_multi_2320_, lean_object* v_sorted_2321_, lean_object* v_idx_2322_, lean_object* v_s_2323_){
_start:
{
lean_object* v_res_2324_; 
v_res_2324_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go(v_00_u03b1_2316_, v_00_u03c3_2317_, v_cands_2318_, v_single_2319_, v_multi_2320_, v_sorted_2321_, v_idx_2322_, v_s_2323_);
lean_dec_ref(v_sorted_2321_);
lean_dec_ref(v_cands_2318_);
return v_res_2324_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__0(lean_object* v_a_2325_, lean_object* v_x_2326_, lean_object* v___y_2327_){
_start:
{
lean_object* v___y_2329_; lean_object* v_snd_2333_; 
v_snd_2333_ = lean_ctor_get(v_a_2325_, 1);
switch(lean_obj_tag(v_snd_2333_))
{
case 0:
{
lean_object* v___x_2334_; 
v___x_2334_ = ((lean_object*)(l_Lean_instInhabitedConstTrie___redArg___closed__0));
v___y_2329_ = v___x_2334_;
goto v___jp_2328_;
}
case 1:
{
lean_object* v_children_2335_; 
v_children_2335_ = lean_ctor_get(v_snd_2333_, 1);
v___y_2329_ = v_children_2335_;
goto v___jp_2328_;
}
case 2:
{
lean_object* v_children_2336_; 
v_children_2336_ = lean_ctor_get(v_snd_2333_, 2);
v___y_2329_ = v_children_2336_;
goto v___jp_2328_;
}
default: LEAN_UNREACHABLE();
}
v___jp_2328_:
{
lean_object* v___x_2330_; lean_object* v___x_2331_; lean_object* v___x_2332_; 
v___x_2330_ = lean_array_get_size(v___y_2329_);
v___x_2331_ = lean_nat_add(v___y_2327_, v___x_2330_);
v___x_2332_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2332_, 0, v___x_2331_);
return v___x_2332_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__0___boxed(lean_object* v_a_2337_, lean_object* v_x_2338_, lean_object* v___y_2339_){
_start:
{
lean_object* v_res_2340_; 
v_res_2340_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__0(v_a_2337_, v_x_2338_, v___y_2339_);
lean_dec(v___y_2339_);
lean_dec_ref(v_a_2337_);
return v_res_2340_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__1(lean_object* v_a_2341_, lean_object* v_b_2342_){
_start:
{
uint64_t v_hash_2343_; lean_object* v_idx_2344_; uint64_t v_hash_2345_; lean_object* v_idx_2346_; uint8_t v___x_2347_; 
v_hash_2343_ = lean_ctor_get_uint64(v_a_2341_, sizeof(void*)*2);
v_idx_2344_ = lean_ctor_get(v_a_2341_, 0);
v_hash_2345_ = lean_ctor_get_uint64(v_b_2342_, sizeof(void*)*2);
v_idx_2346_ = lean_ctor_get(v_b_2342_, 0);
v___x_2347_ = lean_uint64_dec_lt(v_hash_2343_, v_hash_2345_);
if (v___x_2347_ == 0)
{
uint8_t v___x_2348_; 
v___x_2348_ = lean_uint64_dec_eq(v_hash_2343_, v_hash_2345_);
if (v___x_2348_ == 0)
{
return v___x_2348_;
}
else
{
uint8_t v___x_2349_; 
v___x_2349_ = lean_nat_dec_lt(v_idx_2344_, v_idx_2346_);
return v___x_2349_;
}
}
else
{
return v___x_2347_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__1___boxed(lean_object* v_a_2350_, lean_object* v_b_2351_){
_start:
{
uint8_t v_res_2352_; lean_object* v_r_2353_; 
v_res_2352_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__1(v_a_2350_, v_b_2351_);
lean_dec_ref(v_b_2351_);
lean_dec_ref(v_a_2350_);
v_r_2353_ = lean_box(v_res_2352_);
return v_r_2353_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__2(lean_object* v_fst_2354_, lean_object* v___y_2355_, lean_object* v_c_2356_, lean_object* v_h_x27_2357_, lean_object* v_____s_2358_){
_start:
{
uint64_t v___y_2360_; uint64_t v___y_2365_; lean_object* v___y_2379_; lean_object* v_key_2382_; 
v_key_2382_ = lean_ctor_get(v_c_2356_, 0);
lean_inc(v_key_2382_);
v___y_2379_ = v_key_2382_;
goto v___jp_2378_;
v___jp_2359_:
{
lean_object* v___x_2361_; lean_object* v___x_2362_; lean_object* v___x_2363_; 
v___x_2361_ = lean_alloc_ctor(0, 2, 8);
lean_ctor_set(v___x_2361_, 0, v_fst_2354_);
lean_ctor_set(v___x_2361_, 1, v_c_2356_);
lean_ctor_set_uint64(v___x_2361_, sizeof(void*)*2, v___y_2360_);
v___x_2362_ = lean_array_push(v_____s_2358_, v___x_2361_);
v___x_2363_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2363_, 0, v___x_2362_);
return v___x_2363_;
}
v___jp_2364_:
{
uint8_t v___x_2366_; 
v___x_2366_ = l_ByteArray_isEmpty(v___y_2355_);
if (v___x_2366_ == 0)
{
lean_object* v___x_2367_; uint64_t v___x_2368_; uint64_t v___x_2369_; uint64_t v___x_2370_; uint64_t v___x_2371_; lean_object* v_i_2372_; uint8_t v___x_2373_; 
v___x_2367_ = lean_byte_array_size(v___y_2355_);
v___x_2368_ = lean_uint64_of_nat(v___x_2367_);
v___x_2369_ = 1ULL;
v___x_2370_ = lean_uint64_sub(v___x_2368_, v___x_2369_);
v___x_2371_ = lean_uint64_land(v___y_2365_, v___x_2370_);
v_i_2372_ = lean_uint64_to_nat(v___x_2371_);
v___x_2373_ = lean_nat_dec_lt(v_i_2372_, v___x_2367_);
if (v___x_2373_ == 0)
{
lean_dec(v_i_2372_);
v___y_2360_ = v___y_2365_;
goto v___jp_2359_;
}
else
{
uint8_t v___x_2374_; uint8_t v___x_2375_; uint8_t v___x_2376_; 
v___x_2374_ = lean_byte_array_fget(v___y_2355_, v_i_2372_);
lean_dec(v_i_2372_);
v___x_2375_ = 0;
v___x_2376_ = lean_uint8_dec_eq(v___x_2374_, v___x_2375_);
if (v___x_2376_ == 0)
{
lean_object* v___x_2377_; 
lean_dec_ref(v_c_2356_);
lean_dec(v_fst_2354_);
v___x_2377_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2377_, 0, v_____s_2358_);
return v___x_2377_;
}
else
{
v___y_2360_ = v___y_2365_;
goto v___jp_2359_;
}
}
}
else
{
v___y_2360_ = v___y_2365_;
goto v___jp_2359_;
}
}
v___jp_2378_:
{
if (lean_obj_tag(v___y_2379_) == 0)
{
uint64_t v___x_2380_; 
v___x_2380_ = 1723ULL;
v___y_2365_ = v___x_2380_;
goto v___jp_2364_;
}
else
{
uint64_t v_hash_2381_; 
v_hash_2381_ = lean_ctor_get_uint64(v___y_2379_, sizeof(void*)*2);
lean_dec(v___y_2379_);
v___y_2365_ = v_hash_2381_;
goto v___jp_2364_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__2___boxed(lean_object* v_fst_2383_, lean_object* v___y_2384_, lean_object* v_c_2385_, lean_object* v_h_x27_2386_, lean_object* v_____s_2387_){
_start:
{
lean_object* v_res_2388_; 
v_res_2388_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__2(v_fst_2383_, v___y_2384_, v_c_2385_, v_h_x27_2386_, v_____s_2387_);
lean_dec_ref(v___y_2384_);
return v_res_2388_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3(lean_object* v___y_2389_, lean_object* v___x_2390_, size_t v___x_2391_, lean_object* v_total_2392_, lean_object* v_p_2393_, lean_object* v_h_2394_, lean_object* v_____s_2395_){
_start:
{
lean_object* v_fst_2396_; lean_object* v_snd_2397_; lean_object* v___f_2398_; lean_object* v___y_2400_; 
v_fst_2396_ = lean_ctor_get(v_p_2393_, 0);
lean_inc(v_fst_2396_);
v_snd_2397_ = lean_ctor_get(v_p_2393_, 1);
lean_inc(v_snd_2397_);
lean_dec_ref(v_p_2393_);
v___f_2398_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__2___boxed), 5, 2);
lean_closure_set(v___f_2398_, 0, v_fst_2396_);
lean_closure_set(v___f_2398_, 1, v___y_2389_);
switch(lean_obj_tag(v_snd_2397_))
{
case 0:
{
lean_object* v___x_2404_; 
lean_dec_ref_known(v_snd_2397_, 2);
v___x_2404_ = lean_mk_empty_array_with_capacity(v_total_2392_);
v___y_2400_ = v___x_2404_;
goto v___jp_2399_;
}
case 1:
{
lean_object* v_children_2405_; 
v_children_2405_ = lean_ctor_get(v_snd_2397_, 1);
lean_inc_ref(v_children_2405_);
lean_dec_ref_known(v_snd_2397_, 2);
v___y_2400_ = v_children_2405_;
goto v___jp_2399_;
}
case 2:
{
lean_object* v_children_2406_; 
v_children_2406_ = lean_ctor_get(v_snd_2397_, 2);
lean_inc_ref(v_children_2406_);
lean_dec_ref_known(v_snd_2397_, 3);
v___y_2400_ = v_children_2406_;
goto v___jp_2399_;
}
default: LEAN_UNREACHABLE();
}
v___jp_2399_:
{
size_t v_sz_2401_; lean_object* v___x_2402_; lean_object* v___x_2403_; 
v_sz_2401_ = lean_array_size(v___y_2400_);
v___x_2402_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2390_, v___y_2400_, v___f_2398_, v_sz_2401_, v___x_2391_, v_____s_2395_);
v___x_2403_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2403_, 0, v___x_2402_);
return v___x_2403_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3___boxed(lean_object* v___y_2407_, lean_object* v___x_2408_, lean_object* v___x_2409_, lean_object* v_total_2410_, lean_object* v_p_2411_, lean_object* v_h_2412_, lean_object* v_____s_2413_){
_start:
{
size_t v___x_985__boxed_2414_; lean_object* v_res_2415_; 
v___x_985__boxed_2414_ = lean_unbox_usize(v___x_2409_);
lean_dec(v___x_2409_);
v_res_2415_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3(v___y_2407_, v___x_2408_, v___x_985__boxed_2414_, v_total_2410_, v_p_2411_, v_h_2412_, v_____s_2413_);
lean_dec(v_total_2410_);
return v_res_2415_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg(lean_object* v_cands_2439_, lean_object* v_init_2440_, lean_object* v_single_2441_, lean_object* v_multi_2442_, lean_object* v_covered_2443_){
_start:
{
lean_object* v___f_2444_; lean_object* v___f_2445_; lean_object* v___x_2446_; lean_object* v_total_2447_; lean_object* v___y_2449_; lean_object* v___y_2450_; lean_object* v___y_2451_; lean_object* v___y_2452_; lean_object* v___y_2463_; lean_object* v___y_2464_; lean_object* v___y_2465_; lean_object* v___y_2466_; size_t v_sz_2468_; size_t v___x_2469_; lean_object* v___x_2470_; lean_object* v___y_2472_; lean_object* v___x_2483_; uint8_t v___x_2484_; 
v___f_2444_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__0));
v___f_2445_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__1));
v___x_2446_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__11));
v_total_2447_ = lean_unsigned_to_nat(0u);
v_sz_2468_ = lean_array_size(v_cands_2439_);
v___x_2469_ = ((size_t)0ULL);
lean_inc_ref(v_cands_2439_);
v___x_2470_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2446_, v_cands_2439_, v___f_2444_, v_sz_2468_, v___x_2469_, v_total_2447_);
v___x_2483_ = lean_array_get_size(v_covered_2443_);
v___x_2484_ = lean_nat_dec_eq(v___x_2483_, v_total_2447_);
if (v___x_2484_ == 0)
{
lean_object* v___x_2485_; uint8_t v___x_2486_; 
v___x_2485_ = lean_unsigned_to_nat(64u);
v___x_2486_ = lean_nat_dec_lt(v___x_2470_, v___x_2485_);
if (v___x_2486_ == 0)
{
lean_object* v___x_2487_; lean_object* v___x_2488_; lean_object* v___x_2489_; lean_object* v___x_2490_; lean_object* v___x_2491_; lean_object* v___x_2492_; 
v___x_2487_ = lean_unsigned_to_nat(1u);
v___x_2488_ = lean_nat_log2(v___x_2470_);
v___x_2489_ = lean_unsigned_to_nat(3u);
v___x_2490_ = lean_nat_add(v___x_2488_, v___x_2489_);
lean_dec(v___x_2488_);
v___x_2491_ = lean_nat_shiftl(v___x_2487_, v___x_2490_);
lean_dec(v___x_2490_);
v___x_2492_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks___redArg(v_cands_2439_, v_covered_2443_, v___x_2491_);
lean_dec(v___x_2491_);
v___y_2472_ = v___x_2492_;
goto v___jp_2471_;
}
else
{
lean_object* v___x_2493_; 
v___x_2493_ = l_ByteArray_empty;
v___y_2472_ = v___x_2493_;
goto v___jp_2471_;
}
}
else
{
lean_object* v___x_2494_; 
v___x_2494_ = l_ByteArray_empty;
v___y_2472_ = v___x_2494_;
goto v___jp_2471_;
}
v___jp_2448_:
{
size_t v___x_2453_; lean_object* v___x_2454_; uint8_t v___x_2455_; 
v___x_2453_ = lean_usize_of_nat(v___y_2449_);
v___x_2454_ = lean_usize_to_nat(v___x_2453_);
v___x_2455_ = lean_nat_dec_eq(v___x_2454_, v___y_2449_);
lean_dec(v___x_2454_);
if (v___x_2455_ == 0)
{
lean_object* v___x_2456_; lean_object* v___x_2457_; 
v___x_2456_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_2445_, v___y_2449_, v___y_2451_, v___y_2450_, v___y_2452_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_2452_);
lean_dec(v___y_2449_);
v___x_2457_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2441_, v_multi_2442_, v___x_2456_, v_total_2447_, v_init_2440_);
lean_dec_ref(v___x_2456_);
return v___x_2457_;
}
else
{
size_t v_lo_2458_; size_t v_hi_2459_; lean_object* v___x_2460_; lean_object* v___x_2461_; 
v_lo_2458_ = lean_usize_of_nat(v___y_2450_);
lean_dec(v___y_2450_);
v_hi_2459_ = lean_usize_of_nat(v___y_2452_);
lean_dec(v___y_2452_);
v___x_2460_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort(lean_box(0), v___f_2445_, v___y_2449_, v___y_2451_, v_lo_2458_, v_hi_2459_, v_lo_2458_, v_lo_2458_, lean_box(0), lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_2449_);
v___x_2461_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2441_, v_multi_2442_, v___x_2460_, v_total_2447_, v_init_2440_);
lean_dec_ref(v___x_2460_);
return v___x_2461_;
}
}
v___jp_2462_:
{
uint8_t v___x_2467_; 
v___x_2467_ = lean_nat_dec_le(v___y_2466_, v___y_2464_);
if (v___x_2467_ == 0)
{
lean_dec(v___y_2464_);
lean_inc(v___y_2466_);
v___y_2449_ = v___y_2463_;
v___y_2450_ = v___y_2466_;
v___y_2451_ = v___y_2465_;
v___y_2452_ = v___y_2466_;
goto v___jp_2448_;
}
else
{
v___y_2449_ = v___y_2463_;
v___y_2450_ = v___y_2466_;
v___y_2451_ = v___y_2465_;
v___y_2452_ = v___y_2464_;
goto v___jp_2448_;
}
}
v___jp_2471_:
{
lean_object* v___x_2473_; lean_object* v___f_2474_; lean_object* v___x_2475_; lean_object* v___x_2476_; lean_object* v___x_2477_; uint8_t v___x_2478_; 
v___x_2473_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___boxed__const__1));
v___f_2474_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3___boxed), 7, 4);
lean_closure_set(v___f_2474_, 0, v___y_2472_);
lean_closure_set(v___f_2474_, 1, v___x_2446_);
lean_closure_set(v___f_2474_, 2, v___x_2473_);
lean_closure_set(v___f_2474_, 3, v_total_2447_);
v___x_2475_ = lean_mk_empty_array_with_capacity(v___x_2470_);
lean_dec(v___x_2470_);
v___x_2476_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2446_, v_cands_2439_, v___f_2474_, v_sz_2468_, v___x_2469_, v___x_2475_);
v___x_2477_ = lean_array_get_size(v___x_2476_);
v___x_2478_ = lean_nat_dec_eq(v___x_2477_, v_total_2447_);
if (v___x_2478_ == 0)
{
lean_object* v___x_2479_; lean_object* v___x_2480_; uint8_t v___x_2481_; 
v___x_2479_ = lean_unsigned_to_nat(1u);
v___x_2480_ = lean_nat_sub(v___x_2477_, v___x_2479_);
v___x_2481_ = lean_nat_dec_le(v_total_2447_, v___x_2480_);
if (v___x_2481_ == 0)
{
lean_inc(v___x_2480_);
v___y_2463_ = v___x_2477_;
v___y_2464_ = v___x_2480_;
v___y_2465_ = v___x_2476_;
v___y_2466_ = v___x_2480_;
goto v___jp_2462_;
}
else
{
v___y_2463_ = v___x_2477_;
v___y_2464_ = v___x_2480_;
v___y_2465_ = v___x_2476_;
v___y_2466_ = v_total_2447_;
goto v___jp_2462_;
}
}
else
{
lean_object* v___x_2482_; 
v___x_2482_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2441_, v_multi_2442_, v___x_2476_, v_total_2447_, v_init_2440_);
lean_dec(v___x_2476_);
return v___x_2482_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___boxed(lean_object* v_cands_2495_, lean_object* v_init_2496_, lean_object* v_single_2497_, lean_object* v_multi_2498_, lean_object* v_covered_2499_){
_start:
{
lean_object* v_res_2500_; 
v_res_2500_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg(v_cands_2495_, v_init_2496_, v_single_2497_, v_multi_2498_, v_covered_2499_);
lean_dec_ref(v_covered_2499_);
return v_res_2500_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups(lean_object* v_00_u03b1_2501_, lean_object* v_00_u03c3_2502_, lean_object* v_cands_2503_, lean_object* v_init_2504_, lean_object* v_single_2505_, lean_object* v_multi_2506_, lean_object* v_covered_2507_){
_start:
{
lean_object* v___f_2508_; lean_object* v___f_2509_; lean_object* v___x_2510_; lean_object* v_total_2511_; lean_object* v___y_2513_; lean_object* v___y_2514_; lean_object* v___y_2515_; lean_object* v___y_2516_; lean_object* v___y_2527_; lean_object* v___y_2528_; lean_object* v___y_2529_; lean_object* v___y_2530_; size_t v_sz_2532_; size_t v___x_2533_; lean_object* v___x_2534_; lean_object* v___y_2536_; lean_object* v___x_2547_; uint8_t v___x_2548_; 
v___f_2508_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__0));
v___f_2509_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__1));
v___x_2510_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__11));
v_total_2511_ = lean_unsigned_to_nat(0u);
v_sz_2532_ = lean_array_size(v_cands_2503_);
v___x_2533_ = ((size_t)0ULL);
lean_inc_ref(v_cands_2503_);
v___x_2534_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2510_, v_cands_2503_, v___f_2508_, v_sz_2532_, v___x_2533_, v_total_2511_);
v___x_2547_ = lean_array_get_size(v_covered_2507_);
v___x_2548_ = lean_nat_dec_eq(v___x_2547_, v_total_2511_);
if (v___x_2548_ == 0)
{
lean_object* v___x_2549_; uint8_t v___x_2550_; 
v___x_2549_ = lean_unsigned_to_nat(64u);
v___x_2550_ = lean_nat_dec_lt(v___x_2534_, v___x_2549_);
if (v___x_2550_ == 0)
{
lean_object* v___x_2551_; lean_object* v___x_2552_; lean_object* v___x_2553_; lean_object* v___x_2554_; lean_object* v___x_2555_; lean_object* v___x_2556_; 
v___x_2551_ = lean_unsigned_to_nat(1u);
v___x_2552_ = lean_nat_log2(v___x_2534_);
v___x_2553_ = lean_unsigned_to_nat(3u);
v___x_2554_ = lean_nat_add(v___x_2552_, v___x_2553_);
lean_dec(v___x_2552_);
v___x_2555_ = lean_nat_shiftl(v___x_2551_, v___x_2554_);
lean_dec(v___x_2554_);
v___x_2556_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks___redArg(v_cands_2503_, v_covered_2507_, v___x_2555_);
lean_dec(v___x_2555_);
v___y_2536_ = v___x_2556_;
goto v___jp_2535_;
}
else
{
lean_object* v___x_2557_; 
v___x_2557_ = l_ByteArray_empty;
v___y_2536_ = v___x_2557_;
goto v___jp_2535_;
}
}
else
{
lean_object* v___x_2558_; 
v___x_2558_ = l_ByteArray_empty;
v___y_2536_ = v___x_2558_;
goto v___jp_2535_;
}
v___jp_2512_:
{
size_t v___x_2517_; lean_object* v___x_2518_; uint8_t v___x_2519_; 
v___x_2517_ = lean_usize_of_nat(v___y_2513_);
v___x_2518_ = lean_usize_to_nat(v___x_2517_);
v___x_2519_ = lean_nat_dec_eq(v___x_2518_, v___y_2513_);
lean_dec(v___x_2518_);
if (v___x_2519_ == 0)
{
lean_object* v___x_2520_; lean_object* v___x_2521_; 
v___x_2520_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_2509_, v___y_2513_, v___y_2515_, v___y_2514_, v___y_2516_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_2516_);
lean_dec(v___y_2513_);
v___x_2521_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2505_, v_multi_2506_, v___x_2520_, v_total_2511_, v_init_2504_);
lean_dec_ref(v___x_2520_);
return v___x_2521_;
}
else
{
size_t v_lo_2522_; size_t v_hi_2523_; lean_object* v___x_2524_; lean_object* v___x_2525_; 
v_lo_2522_ = lean_usize_of_nat(v___y_2514_);
lean_dec(v___y_2514_);
v_hi_2523_ = lean_usize_of_nat(v___y_2516_);
lean_dec(v___y_2516_);
v___x_2524_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort(lean_box(0), v___f_2509_, v___y_2513_, v___y_2515_, v_lo_2522_, v_hi_2523_, v_lo_2522_, v_lo_2522_, lean_box(0), lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_2513_);
v___x_2525_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2505_, v_multi_2506_, v___x_2524_, v_total_2511_, v_init_2504_);
lean_dec_ref(v___x_2524_);
return v___x_2525_;
}
}
v___jp_2526_:
{
uint8_t v___x_2531_; 
v___x_2531_ = lean_nat_dec_le(v___y_2530_, v___y_2528_);
if (v___x_2531_ == 0)
{
lean_dec(v___y_2528_);
lean_inc(v___y_2530_);
v___y_2513_ = v___y_2527_;
v___y_2514_ = v___y_2530_;
v___y_2515_ = v___y_2529_;
v___y_2516_ = v___y_2530_;
goto v___jp_2512_;
}
else
{
v___y_2513_ = v___y_2527_;
v___y_2514_ = v___y_2530_;
v___y_2515_ = v___y_2529_;
v___y_2516_ = v___y_2528_;
goto v___jp_2512_;
}
}
v___jp_2535_:
{
lean_object* v___x_2537_; lean_object* v___f_2538_; lean_object* v___x_2539_; lean_object* v___x_2540_; lean_object* v___x_2541_; uint8_t v___x_2542_; 
v___x_2537_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___boxed__const__1));
v___f_2538_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3___boxed), 7, 4);
lean_closure_set(v___f_2538_, 0, v___y_2536_);
lean_closure_set(v___f_2538_, 1, v___x_2510_);
lean_closure_set(v___f_2538_, 2, v___x_2537_);
lean_closure_set(v___f_2538_, 3, v_total_2511_);
v___x_2539_ = lean_mk_empty_array_with_capacity(v___x_2534_);
lean_dec(v___x_2534_);
v___x_2540_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2510_, v_cands_2503_, v___f_2538_, v_sz_2532_, v___x_2533_, v___x_2539_);
v___x_2541_ = lean_array_get_size(v___x_2540_);
v___x_2542_ = lean_nat_dec_eq(v___x_2541_, v_total_2511_);
if (v___x_2542_ == 0)
{
lean_object* v___x_2543_; lean_object* v___x_2544_; uint8_t v___x_2545_; 
v___x_2543_ = lean_unsigned_to_nat(1u);
v___x_2544_ = lean_nat_sub(v___x_2541_, v___x_2543_);
v___x_2545_ = lean_nat_dec_le(v_total_2511_, v___x_2544_);
if (v___x_2545_ == 0)
{
lean_inc(v___x_2544_);
v___y_2527_ = v___x_2541_;
v___y_2528_ = v___x_2544_;
v___y_2529_ = v___x_2540_;
v___y_2530_ = v___x_2544_;
goto v___jp_2526_;
}
else
{
v___y_2527_ = v___x_2541_;
v___y_2528_ = v___x_2544_;
v___y_2529_ = v___x_2540_;
v___y_2530_ = v_total_2511_;
goto v___jp_2526_;
}
}
else
{
lean_object* v___x_2546_; 
v___x_2546_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2505_, v_multi_2506_, v___x_2540_, v_total_2511_, v_init_2504_);
lean_dec(v___x_2540_);
return v___x_2546_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___boxed(lean_object* v_00_u03b1_2559_, lean_object* v_00_u03c3_2560_, lean_object* v_cands_2561_, lean_object* v_init_2562_, lean_object* v_single_2563_, lean_object* v_multi_2564_, lean_object* v_covered_2565_){
_start:
{
lean_object* v_res_2566_; 
v_res_2566_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups(v_00_u03b1_2559_, v_00_u03c3_2560_, v_cands_2561_, v_init_2562_, v_single_2563_, v_multi_2564_, v_covered_2565_);
lean_dec_ref(v_covered_2565_);
return v_res_2566_;
}
}
LEAN_EXPORT uint64_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg(lean_object* v_covered_2567_, lean_object* v_as_2568_, size_t v_sz_2569_, size_t v_i_2570_, uint64_t v_b_2571_){
_start:
{
uint8_t v___x_2572_; 
v___x_2572_ = lean_usize_dec_lt(v_i_2570_, v_sz_2569_);
if (v___x_2572_ == 0)
{
return v_b_2571_;
}
else
{
lean_object* v_a_2573_; lean_object* v_fst_2574_; lean_object* v___x_2575_; lean_object* v___x_2576_; uint64_t v___x_2577_; uint64_t v___x_2578_; size_t v___x_2579_; size_t v___x_2580_; 
v_a_2573_ = lean_array_uget_borrowed(v_as_2568_, v_i_2570_);
v_fst_2574_ = lean_ctor_get(v_a_2573_, 0);
v___x_2575_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks_spec__1___redArg___boxed__const__1));
v___x_2576_ = lean_array_get_borrowed(v___x_2575_, v_covered_2567_, v_fst_2574_);
v___x_2577_ = lean_unbox_uint64(v___x_2576_);
v___x_2578_ = lean_uint64_land(v_b_2571_, v___x_2577_);
v___x_2579_ = ((size_t)1ULL);
v___x_2580_ = lean_usize_add(v_i_2570_, v___x_2579_);
v_i_2570_ = v___x_2580_;
v_b_2571_ = v___x_2578_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg___boxed(lean_object* v_covered_2582_, lean_object* v_as_2583_, lean_object* v_sz_2584_, lean_object* v_i_2585_, lean_object* v_b_2586_){
_start:
{
size_t v_sz_boxed_2587_; size_t v_i_boxed_2588_; uint64_t v_b_boxed_2589_; uint64_t v_res_2590_; lean_object* v_r_2591_; 
v_sz_boxed_2587_ = lean_unbox_usize(v_sz_2584_);
lean_dec(v_sz_2584_);
v_i_boxed_2588_ = lean_unbox_usize(v_i_2585_);
lean_dec(v_i_2585_);
v_b_boxed_2589_ = lean_unbox_uint64(v_b_2586_);
lean_dec_ref(v_b_2586_);
v_res_2590_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg(v_covered_2582_, v_as_2583_, v_sz_boxed_2587_, v_i_boxed_2588_, v_b_boxed_2589_);
lean_dec_ref(v_as_2583_);
lean_dec_ref(v_covered_2582_);
v_r_2591_ = lean_box_uint64(v_res_2590_);
return v_r_2591_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg(lean_object* v_p_2592_, lean_object* v___y_2593_, lean_object* v_as_2594_, size_t v_sz_2595_, size_t v_i_2596_, lean_object* v_b_2597_){
_start:
{
lean_object* v_a_2599_; uint8_t v___x_2603_; 
v___x_2603_ = lean_usize_dec_lt(v_i_2596_, v_sz_2595_);
if (v___x_2603_ == 0)
{
return v_b_2597_;
}
else
{
lean_object* v_a_2604_; uint64_t v___y_2606_; uint64_t v___y_2611_; lean_object* v___y_2624_; lean_object* v_key_2627_; 
v_a_2604_ = lean_array_uget_borrowed(v_as_2594_, v_i_2596_);
v_key_2627_ = lean_ctor_get(v_a_2604_, 0);
v___y_2624_ = v_key_2627_;
goto v___jp_2623_;
v___jp_2605_:
{
lean_object* v_fst_2607_; lean_object* v___x_2608_; lean_object* v___x_2609_; 
v_fst_2607_ = lean_ctor_get(v_p_2592_, 0);
lean_inc(v_a_2604_);
lean_inc(v_fst_2607_);
v___x_2608_ = lean_alloc_ctor(0, 2, 8);
lean_ctor_set(v___x_2608_, 0, v_fst_2607_);
lean_ctor_set(v___x_2608_, 1, v_a_2604_);
lean_ctor_set_uint64(v___x_2608_, sizeof(void*)*2, v___y_2606_);
v___x_2609_ = lean_array_push(v_b_2597_, v___x_2608_);
v_a_2599_ = v___x_2609_;
goto v___jp_2598_;
}
v___jp_2610_:
{
uint8_t v___x_2612_; 
v___x_2612_ = l_ByteArray_isEmpty(v___y_2593_);
if (v___x_2612_ == 0)
{
lean_object* v___x_2613_; uint64_t v___x_2614_; uint64_t v___x_2615_; uint64_t v___x_2616_; uint64_t v___x_2617_; lean_object* v_i_2618_; uint8_t v___x_2619_; 
v___x_2613_ = lean_byte_array_size(v___y_2593_);
v___x_2614_ = lean_uint64_of_nat(v___x_2613_);
v___x_2615_ = 1ULL;
v___x_2616_ = lean_uint64_sub(v___x_2614_, v___x_2615_);
v___x_2617_ = lean_uint64_land(v___y_2611_, v___x_2616_);
v_i_2618_ = lean_uint64_to_nat(v___x_2617_);
v___x_2619_ = lean_nat_dec_lt(v_i_2618_, v___x_2613_);
if (v___x_2619_ == 0)
{
lean_dec(v_i_2618_);
v___y_2606_ = v___y_2611_;
goto v___jp_2605_;
}
else
{
uint8_t v___x_2620_; uint8_t v___x_2621_; uint8_t v___x_2622_; 
v___x_2620_ = lean_byte_array_fget(v___y_2593_, v_i_2618_);
lean_dec(v_i_2618_);
v___x_2621_ = 0;
v___x_2622_ = lean_uint8_dec_eq(v___x_2620_, v___x_2621_);
if (v___x_2622_ == 0)
{
v_a_2599_ = v_b_2597_;
goto v___jp_2598_;
}
else
{
v___y_2606_ = v___y_2611_;
goto v___jp_2605_;
}
}
}
else
{
v___y_2606_ = v___y_2611_;
goto v___jp_2605_;
}
}
v___jp_2623_:
{
if (lean_obj_tag(v___y_2624_) == 0)
{
uint64_t v___x_2625_; 
v___x_2625_ = 1723ULL;
v___y_2611_ = v___x_2625_;
goto v___jp_2610_;
}
else
{
uint64_t v_hash_2626_; 
v_hash_2626_ = lean_ctor_get_uint64(v___y_2624_, sizeof(void*)*2);
v___y_2611_ = v_hash_2626_;
goto v___jp_2610_;
}
}
}
v___jp_2598_:
{
size_t v___x_2600_; size_t v___x_2601_; 
v___x_2600_ = ((size_t)1ULL);
v___x_2601_ = lean_usize_add(v_i_2596_, v___x_2600_);
v_i_2596_ = v___x_2601_;
v_b_2597_ = v_a_2599_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg___boxed(lean_object* v_p_2628_, lean_object* v___y_2629_, lean_object* v_as_2630_, lean_object* v_sz_2631_, lean_object* v_i_2632_, lean_object* v_b_2633_){
_start:
{
size_t v_sz_boxed_2634_; size_t v_i_boxed_2635_; lean_object* v_res_2636_; 
v_sz_boxed_2634_ = lean_unbox_usize(v_sz_2631_);
lean_dec(v_sz_2631_);
v_i_boxed_2635_ = lean_unbox_usize(v_i_2632_);
lean_dec(v_i_2632_);
v_res_2636_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg(v_p_2628_, v___y_2629_, v_as_2630_, v_sz_boxed_2634_, v_i_boxed_2635_, v_b_2633_);
lean_dec_ref(v_as_2630_);
lean_dec_ref(v___y_2629_);
lean_dec_ref(v_p_2628_);
return v_res_2636_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg(lean_object* v_cands_2637_, lean_object* v___y_2638_, lean_object* v_as_2639_, size_t v_sz_2640_, size_t v_i_2641_, lean_object* v_b_2642_){
_start:
{
uint8_t v___x_2643_; 
v___x_2643_ = lean_usize_dec_lt(v_i_2641_, v_sz_2640_);
if (v___x_2643_ == 0)
{
return v_b_2642_;
}
else
{
lean_object* v_a_2644_; lean_object* v_snd_2645_; size_t v___x_2646_; lean_object* v___y_2648_; 
v_a_2644_ = lean_array_uget_borrowed(v_as_2639_, v_i_2641_);
v_snd_2645_ = lean_ctor_get(v_a_2644_, 1);
v___x_2646_ = ((size_t)0ULL);
switch(lean_obj_tag(v_snd_2645_))
{
case 0:
{
lean_object* v___x_2654_; 
v___x_2654_ = ((lean_object*)(l_Lean_instInhabitedConstTrie___redArg___closed__0));
v___y_2648_ = v___x_2654_;
goto v___jp_2647_;
}
case 1:
{
lean_object* v_children_2655_; 
v_children_2655_ = lean_ctor_get(v_snd_2645_, 1);
v___y_2648_ = v_children_2655_;
goto v___jp_2647_;
}
case 2:
{
lean_object* v_children_2656_; 
v_children_2656_ = lean_ctor_get(v_snd_2645_, 2);
v___y_2648_ = v_children_2656_;
goto v___jp_2647_;
}
default: LEAN_UNREACHABLE();
}
v___jp_2647_:
{
size_t v_sz_2649_; lean_object* v___x_2650_; size_t v___x_2651_; size_t v___x_2652_; 
v_sz_2649_ = lean_array_size(v___y_2648_);
v___x_2650_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg(v_a_2644_, v___y_2638_, v___y_2648_, v_sz_2649_, v___x_2646_, v_b_2642_);
v___x_2651_ = ((size_t)1ULL);
v___x_2652_ = lean_usize_add(v_i_2641_, v___x_2651_);
v_i_2641_ = v___x_2652_;
v_b_2642_ = v___x_2650_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg___boxed(lean_object* v_cands_2657_, lean_object* v___y_2658_, lean_object* v_as_2659_, lean_object* v_sz_2660_, lean_object* v_i_2661_, lean_object* v_b_2662_){
_start:
{
size_t v_sz_boxed_2663_; size_t v_i_boxed_2664_; lean_object* v_res_2665_; 
v_sz_boxed_2663_ = lean_unbox_usize(v_sz_2660_);
lean_dec(v_sz_2660_);
v_i_boxed_2664_ = lean_unbox_usize(v_i_2661_);
lean_dec(v_i_2661_);
v_res_2665_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg(v_cands_2657_, v___y_2658_, v_as_2659_, v_sz_boxed_2663_, v_i_boxed_2664_, v_b_2662_);
lean_dec_ref(v_as_2659_);
lean_dec_ref(v___y_2658_);
lean_dec_ref(v_cands_2657_);
return v_res_2665_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__6___redArg(lean_object* v_as_2666_, size_t v_i_2667_, size_t v_stop_2668_, lean_object* v_b_2669_){
_start:
{
lean_object* v___y_2671_; uint8_t v___x_2675_; 
v___x_2675_ = lean_usize_dec_eq(v_i_2667_, v_stop_2668_);
if (v___x_2675_ == 0)
{
lean_object* v___x_2676_; lean_object* v_fst_2677_; lean_object* v_snd_2678_; lean_object* v___x_2680_; uint8_t v_isShared_2681_; uint8_t v_isSharedCheck_2689_; 
v___x_2676_ = lean_array_uget(v_as_2666_, v_i_2667_);
v_fst_2677_ = lean_ctor_get(v___x_2676_, 0);
v_snd_2678_ = lean_ctor_get(v___x_2676_, 1);
v_isSharedCheck_2689_ = !lean_is_exclusive(v___x_2676_);
if (v_isSharedCheck_2689_ == 0)
{
v___x_2680_ = v___x_2676_;
v_isShared_2681_ = v_isSharedCheck_2689_;
goto v_resetjp_2679_;
}
else
{
lean_inc(v_snd_2678_);
lean_inc(v_fst_2677_);
lean_dec(v___x_2676_);
v___x_2680_ = lean_box(0);
v_isShared_2681_ = v_isSharedCheck_2689_;
goto v_resetjp_2679_;
}
v_resetjp_2679_:
{
lean_object* v_val_2683_; 
if (lean_obj_tag(v_snd_2678_) == 1)
{
lean_dec_ref_known(v_snd_2678_, 2);
lean_del_object(v___x_2680_);
lean_dec(v_fst_2677_);
v___y_2671_ = v_b_2669_;
goto v___jp_2670_;
}
else
{
lean_object* v_val_2688_; 
v_val_2688_ = lean_ctor_get(v_snd_2678_, 1);
lean_inc(v_val_2688_);
lean_dec(v_snd_2678_);
v_val_2683_ = v_val_2688_;
goto v___jp_2682_;
}
v___jp_2682_:
{
lean_object* v___x_2685_; 
if (v_isShared_2681_ == 0)
{
lean_ctor_set(v___x_2680_, 1, v_fst_2677_);
lean_ctor_set(v___x_2680_, 0, v_val_2683_);
v___x_2685_ = v___x_2680_;
goto v_reusejp_2684_;
}
else
{
lean_object* v_reuseFailAlloc_2687_; 
v_reuseFailAlloc_2687_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2687_, 0, v_val_2683_);
lean_ctor_set(v_reuseFailAlloc_2687_, 1, v_fst_2677_);
v___x_2685_ = v_reuseFailAlloc_2687_;
goto v_reusejp_2684_;
}
v_reusejp_2684_:
{
lean_object* v___x_2686_; 
v___x_2686_ = lean_array_push(v_b_2669_, v___x_2685_);
v___y_2671_ = v___x_2686_;
goto v___jp_2670_;
}
}
}
}
else
{
return v_b_2669_;
}
v___jp_2670_:
{
size_t v___x_2672_; size_t v___x_2673_; 
v___x_2672_ = ((size_t)1ULL);
v___x_2673_ = lean_usize_add(v_i_2667_, v___x_2672_);
v_i_2667_ = v___x_2673_;
v_b_2669_ = v___y_2671_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__6___redArg___boxed(lean_object* v_as_2690_, lean_object* v_i_2691_, lean_object* v_stop_2692_, lean_object* v_b_2693_){
_start:
{
size_t v_i_boxed_2694_; size_t v_stop_boxed_2695_; lean_object* v_res_2696_; 
v_i_boxed_2694_ = lean_unbox_usize(v_i_2691_);
lean_dec(v_i_2691_);
v_stop_boxed_2695_ = lean_unbox_usize(v_stop_2692_);
lean_dec(v_stop_2692_);
v_res_2696_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__6___redArg(v_as_2690_, v_i_boxed_2694_, v_stop_boxed_2695_, v_b_2693_);
lean_dec_ref(v_as_2690_);
return v_res_2696_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg(lean_object* v_as_2699_, lean_object* v_start_2700_, lean_object* v_stop_2701_){
_start:
{
lean_object* v___x_2702_; uint8_t v___x_2703_; 
v___x_2702_ = ((lean_object*)(l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg___closed__0));
v___x_2703_ = lean_nat_dec_lt(v_start_2700_, v_stop_2701_);
if (v___x_2703_ == 0)
{
return v___x_2702_;
}
else
{
lean_object* v___x_2704_; uint8_t v___x_2705_; 
v___x_2704_ = lean_array_get_size(v_as_2699_);
v___x_2705_ = lean_nat_dec_le(v_stop_2701_, v___x_2704_);
if (v___x_2705_ == 0)
{
uint8_t v___x_2706_; 
v___x_2706_ = lean_nat_dec_lt(v_start_2700_, v___x_2704_);
if (v___x_2706_ == 0)
{
return v___x_2702_;
}
else
{
size_t v___x_2707_; size_t v___x_2708_; lean_object* v___x_2709_; 
v___x_2707_ = lean_usize_of_nat(v_start_2700_);
v___x_2708_ = lean_usize_of_nat(v___x_2704_);
v___x_2709_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__6___redArg(v_as_2699_, v___x_2707_, v___x_2708_, v___x_2702_);
return v___x_2709_;
}
}
else
{
size_t v___x_2710_; size_t v___x_2711_; lean_object* v___x_2712_; 
v___x_2710_ = lean_usize_of_nat(v_start_2700_);
v___x_2711_ = lean_usize_of_nat(v_stop_2701_);
v___x_2712_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__6___redArg(v_as_2699_, v___x_2710_, v___x_2711_, v___x_2702_);
return v___x_2712_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg___boxed(lean_object* v_as_2713_, lean_object* v_start_2714_, lean_object* v_stop_2715_){
_start:
{
lean_object* v_res_2716_; 
v_res_2716_ = l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg(v_as_2713_, v_start_2714_, v_stop_2715_);
lean_dec(v_stop_2715_);
lean_dec(v_start_2714_);
lean_dec_ref(v_as_2713_);
return v_res_2716_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg(lean_object* v_as_2717_, size_t v_sz_2718_, size_t v_i_2719_, lean_object* v_b_2720_){
_start:
{
lean_object* v___y_2722_; uint8_t v___x_2728_; 
v___x_2728_ = lean_usize_dec_lt(v_i_2719_, v_sz_2718_);
if (v___x_2728_ == 0)
{
return v_b_2720_;
}
else
{
lean_object* v_a_2729_; lean_object* v_snd_2730_; 
v_a_2729_ = lean_array_uget_borrowed(v_as_2717_, v_i_2719_);
v_snd_2730_ = lean_ctor_get(v_a_2729_, 1);
switch(lean_obj_tag(v_snd_2730_))
{
case 0:
{
lean_object* v___x_2731_; 
v___x_2731_ = ((lean_object*)(l_Lean_instInhabitedConstTrie___redArg___closed__0));
v___y_2722_ = v___x_2731_;
goto v___jp_2721_;
}
case 1:
{
lean_object* v_children_2732_; 
v_children_2732_ = lean_ctor_get(v_snd_2730_, 1);
v___y_2722_ = v_children_2732_;
goto v___jp_2721_;
}
case 2:
{
lean_object* v_children_2733_; 
v_children_2733_ = lean_ctor_get(v_snd_2730_, 2);
v___y_2722_ = v_children_2733_;
goto v___jp_2721_;
}
default: LEAN_UNREACHABLE();
}
}
v___jp_2721_:
{
lean_object* v___x_2723_; lean_object* v___x_2724_; size_t v___x_2725_; size_t v___x_2726_; 
v___x_2723_ = lean_array_get_size(v___y_2722_);
v___x_2724_ = lean_nat_add(v_b_2720_, v___x_2723_);
lean_dec(v_b_2720_);
v___x_2725_ = ((size_t)1ULL);
v___x_2726_ = lean_usize_add(v_i_2719_, v___x_2725_);
v_i_2719_ = v___x_2726_;
v_b_2720_ = v___x_2724_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg___boxed(lean_object* v_as_2734_, lean_object* v_sz_2735_, lean_object* v_i_2736_, lean_object* v_b_2737_){
_start:
{
size_t v_sz_boxed_2738_; size_t v_i_boxed_2739_; lean_object* v_res_2740_; 
v_sz_boxed_2738_ = lean_unbox_usize(v_sz_2735_);
lean_dec(v_sz_2735_);
v_i_boxed_2739_ = lean_unbox_usize(v_i_2736_);
lean_dec(v_i_2736_);
v_res_2740_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg(v_as_2734_, v_sz_boxed_2738_, v_i_boxed_2739_, v_b_2737_);
lean_dec_ref(v_as_2734_);
return v_res_2740_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg(lean_object* v_as_2741_, size_t v_lo_2742_, size_t v_hi_2743_, size_t v_i_2744_, size_t v_k_2745_){
_start:
{
uint8_t v___x_2746_; 
v___x_2746_ = lean_usize_dec_lt(v_k_2745_, v_hi_2743_);
if (v___x_2746_ == 0)
{
uint8_t v___x_2747_; 
v___x_2747_ = lean_usize_dec_eq(v_lo_2742_, v_hi_2743_);
if (v___x_2747_ == 0)
{
lean_object* v_as_2748_; uint8_t v___x_2749_; 
v_as_2748_ = lean_array_uswap(v_as_2741_, v_i_2744_, v_hi_2743_);
v___x_2749_ = lean_usize_dec_le(v_hi_2743_, v_i_2744_);
if (v___x_2749_ == 0)
{
lean_object* v___x_2750_; size_t v___x_2751_; size_t v___x_2752_; 
v___x_2750_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg(v_as_2748_, v_lo_2742_, v_i_2744_, v_lo_2742_, v_lo_2742_);
v___x_2751_ = ((size_t)1ULL);
v___x_2752_ = lean_usize_add(v_i_2744_, v___x_2751_);
v_as_2741_ = v___x_2750_;
v_lo_2742_ = v___x_2752_;
v_i_2744_ = v___x_2752_;
v_k_2745_ = v___x_2752_;
goto _start;
}
else
{
return v_as_2748_;
}
}
else
{
return v_as_2741_;
}
}
else
{
lean_object* v___y_2755_; uint8_t v___x_2767_; 
v___x_2767_ = lean_usize_dec_eq(v_k_2745_, v_lo_2742_);
if (v___x_2767_ == 0)
{
v___y_2755_ = v_as_2741_;
goto v___jp_2754_;
}
else
{
size_t v___x_2768_; size_t v___x_2769_; size_t v___x_2770_; size_t v_mid_2771_; lean_object* v___y_2773_; lean_object* v___y_2779_; lean_object* v___x_2784_; lean_object* v___x_2785_; uint8_t v___x_2786_; 
v___x_2768_ = lean_usize_sub(v_hi_2743_, v_lo_2742_);
v___x_2769_ = ((size_t)1ULL);
v___x_2770_ = lean_usize_shift_right(v___x_2768_, v___x_2769_);
v_mid_2771_ = lean_usize_add(v_lo_2742_, v___x_2770_);
v___x_2784_ = lean_array_uget_borrowed(v_as_2741_, v_mid_2771_);
v___x_2785_ = lean_array_uget_borrowed(v_as_2741_, v_lo_2742_);
v___x_2786_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__1(v___x_2784_, v___x_2785_);
if (v___x_2786_ == 0)
{
v___y_2779_ = v_as_2741_;
goto v___jp_2778_;
}
else
{
lean_object* v___x_2787_; 
v___x_2787_ = lean_array_uswap(v_as_2741_, v_lo_2742_, v_mid_2771_);
v___y_2779_ = v___x_2787_;
goto v___jp_2778_;
}
v___jp_2772_:
{
lean_object* v___x_2774_; lean_object* v___x_2775_; uint8_t v___x_2776_; 
v___x_2774_ = lean_array_uget_borrowed(v___y_2773_, v_mid_2771_);
v___x_2775_ = lean_array_uget_borrowed(v___y_2773_, v_hi_2743_);
v___x_2776_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__1(v___x_2774_, v___x_2775_);
if (v___x_2776_ == 0)
{
v___y_2755_ = v___y_2773_;
goto v___jp_2754_;
}
else
{
lean_object* v___x_2777_; 
v___x_2777_ = lean_array_uswap(v___y_2773_, v_mid_2771_, v_hi_2743_);
v___y_2755_ = v___x_2777_;
goto v___jp_2754_;
}
}
v___jp_2778_:
{
lean_object* v___x_2780_; lean_object* v___x_2781_; uint8_t v___x_2782_; 
v___x_2780_ = lean_array_uget_borrowed(v___y_2779_, v_hi_2743_);
v___x_2781_ = lean_array_uget_borrowed(v___y_2779_, v_lo_2742_);
v___x_2782_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__1(v___x_2780_, v___x_2781_);
if (v___x_2782_ == 0)
{
v___y_2773_ = v___y_2779_;
goto v___jp_2772_;
}
else
{
lean_object* v___x_2783_; 
v___x_2783_ = lean_array_uswap(v___y_2779_, v_lo_2742_, v_hi_2743_);
v___y_2773_ = v___x_2783_;
goto v___jp_2772_;
}
}
}
v___jp_2754_:
{
lean_object* v___x_2756_; lean_object* v___x_2757_; uint8_t v___x_2758_; 
v___x_2756_ = lean_array_uget_borrowed(v___y_2755_, v_k_2745_);
v___x_2757_ = lean_array_uget_borrowed(v___y_2755_, v_hi_2743_);
v___x_2758_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__1(v___x_2756_, v___x_2757_);
if (v___x_2758_ == 0)
{
size_t v___x_2759_; size_t v___x_2760_; 
v___x_2759_ = ((size_t)1ULL);
v___x_2760_ = lean_usize_add(v_k_2745_, v___x_2759_);
v_as_2741_ = v___y_2755_;
v_k_2745_ = v___x_2760_;
goto _start;
}
else
{
lean_object* v___x_2762_; size_t v___x_2763_; size_t v___x_2764_; size_t v___x_2765_; 
v___x_2762_ = lean_array_uswap(v___y_2755_, v_i_2744_, v_k_2745_);
v___x_2763_ = ((size_t)1ULL);
v___x_2764_ = lean_usize_add(v_i_2744_, v___x_2763_);
v___x_2765_ = lean_usize_add(v_k_2745_, v___x_2763_);
v_as_2741_ = v___x_2762_;
v_i_2744_ = v___x_2764_;
v_k_2745_ = v___x_2765_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg___boxed(lean_object* v_as_2788_, lean_object* v_lo_2789_, lean_object* v_hi_2790_, lean_object* v_i_2791_, lean_object* v_k_2792_){
_start:
{
size_t v_lo_boxed_2793_; size_t v_hi_boxed_2794_; size_t v_i_boxed_2795_; size_t v_k_boxed_2796_; lean_object* v_res_2797_; 
v_lo_boxed_2793_ = lean_unbox_usize(v_lo_2789_);
lean_dec(v_lo_2789_);
v_hi_boxed_2794_ = lean_unbox_usize(v_hi_2790_);
lean_dec(v_hi_2790_);
v_i_boxed_2795_ = lean_unbox_usize(v_i_2791_);
lean_dec(v_i_2791_);
v_k_boxed_2796_ = lean_unbox_usize(v_k_2792_);
lean_dec(v_k_2792_);
v_res_2797_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg(v_as_2788_, v_lo_boxed_2793_, v_hi_boxed_2794_, v_i_boxed_2795_, v_k_boxed_2796_);
return v_res_2797_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(lean_object* v_covered_2798_, lean_object* v_cands_2799_, lean_object* v_sorted_2800_, lean_object* v_idx_2801_, lean_object* v_s_2802_){
_start:
{
lean_object* v___x_2803_; uint8_t v___x_2804_; 
v___x_2803_ = lean_array_get_size(v_sorted_2800_);
v___x_2804_ = lean_nat_dec_lt(v_idx_2801_, v___x_2803_);
if (v___x_2804_ == 0)
{
lean_dec(v_idx_2801_);
return v_s_2802_;
}
else
{
lean_object* v___x_2805_; uint64_t v_hash_2806_; lean_object* v_idx_2807_; lean_object* v_c_2808_; lean_object* v___x_2809_; lean_object* v_idx_2810_; uint8_t v___x_2811_; 
v___x_2805_ = lean_array_fget_borrowed(v_sorted_2800_, v_idx_2801_);
v_hash_2806_ = lean_ctor_get_uint64(v___x_2805_, sizeof(void*)*2);
v_idx_2807_ = lean_ctor_get(v___x_2805_, 0);
v_c_2808_ = lean_ctor_get(v___x_2805_, 1);
v___x_2809_ = lean_unsigned_to_nat(1u);
v_idx_2810_ = lean_nat_add(v_idx_2801_, v___x_2809_);
lean_dec(v_idx_2801_);
v___x_2811_ = lean_nat_dec_lt(v_idx_2810_, v___x_2803_);
if (v___x_2811_ == 0)
{
v_idx_2801_ = v_idx_2810_;
goto _start;
}
else
{
lean_object* v___x_2813_; uint64_t v_hash_2814_; uint8_t v___x_2815_; 
v___x_2813_ = lean_array_fget_borrowed(v_sorted_2800_, v_idx_2810_);
v_hash_2814_ = lean_ctor_get_uint64(v___x_2813_, sizeof(void*)*2);
v___x_2815_ = lean_uint64_dec_eq(v_hash_2814_, v_hash_2806_);
if (v___x_2815_ == 0)
{
v_idx_2801_ = v_idx_2810_;
goto _start;
}
else
{
lean_object* v___x_2817_; lean_object* v___x_2818_; lean_object* v___x_2819_; lean_object* v___x_2820_; lean_object* v_val_2821_; lean_object* v_fst_2822_; lean_object* v_snd_2823_; lean_object* v___x_2824_; lean_object* v___x_2825_; 
lean_inc_ref(v_c_2808_);
lean_inc(v_idx_2807_);
v___x_2817_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2817_, 0, v_idx_2807_);
lean_ctor_set(v___x_2817_, 1, v_c_2808_);
v___x_2818_ = lean_mk_empty_array_with_capacity(v___x_2809_);
lean_inc_ref(v___x_2818_);
v___x_2819_ = lean_array_push(v___x_2818_, v___x_2817_);
v___x_2820_ = lean_array_push(v___x_2818_, v___x_2819_);
v_val_2821_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(v_sorted_2800_, v_hash_2806_, v_idx_2810_, v___x_2820_);
v_fst_2822_ = lean_ctor_get(v_val_2821_, 0);
lean_inc(v_fst_2822_);
v_snd_2823_ = lean_ctor_get(v_val_2821_, 1);
lean_inc(v_snd_2823_);
lean_dec_ref(v_val_2821_);
v___x_2824_ = lean_unsigned_to_nat(0u);
v___x_2825_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___redArg(v_covered_2798_, v_fst_2822_, v___x_2824_, v_s_2802_);
lean_dec(v_fst_2822_);
v_idx_2801_ = v_snd_2823_;
v_s_2802_ = v___x_2825_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg(lean_object* v_covered_2827_, lean_object* v_key_2828_, lean_object* v_cands_2829_, lean_object* v_acc_2830_){
_start:
{
lean_object* v___f_2831_; lean_object* v___y_2833_; lean_object* v___y_2834_; lean_object* v___y_2835_; lean_object* v___y_2836_; lean_object* v___y_2837_; lean_object* v___y_2838_; lean_object* v___y_2849_; lean_object* v___y_2850_; lean_object* v___y_2851_; lean_object* v___y_2852_; lean_object* v___y_2853_; lean_object* v___y_2854_; size_t v___y_2857_; lean_object* v___y_2858_; size_t v___y_2859_; lean_object* v___y_2860_; lean_object* v___y_2861_; lean_object* v___y_2862_; lean_object* v___y_2872_; lean_object* v_acc_2873_; lean_object* v___x_2898_; lean_object* v___x_2899_; uint8_t v___x_2900_; 
v___f_2831_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__1));
v___x_2898_ = lean_array_get_size(v_covered_2827_);
v___x_2899_ = lean_unsigned_to_nat(0u);
v___x_2900_ = lean_nat_dec_eq(v___x_2898_, v___x_2899_);
if (v___x_2900_ == 0)
{
uint64_t v_common_2901_; size_t v_sz_2902_; size_t v___x_2903_; uint64_t v___x_2904_; uint64_t v___x_2905_; uint8_t v___x_2906_; 
v_common_2901_ = 18446744073709551615ULL;
v_sz_2902_ = lean_array_size(v_cands_2829_);
v___x_2903_ = ((size_t)0ULL);
v___x_2904_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg(v_covered_2827_, v_cands_2829_, v_sz_2902_, v___x_2903_, v_common_2901_);
v___x_2905_ = 0ULL;
v___x_2906_ = lean_uint64_dec_eq(v___x_2904_, v___x_2905_);
if (v___x_2906_ == 0)
{
lean_dec(v_key_2828_);
return v_acc_2830_;
}
else
{
goto v___jp_2889_;
}
}
else
{
goto v___jp_2889_;
}
v___jp_2832_:
{
size_t v___x_2839_; lean_object* v___x_2840_; uint8_t v___x_2841_; 
v___x_2839_ = lean_usize_of_nat(v___y_2833_);
v___x_2840_ = lean_usize_to_nat(v___x_2839_);
v___x_2841_ = lean_nat_dec_eq(v___x_2840_, v___y_2833_);
lean_dec(v___x_2840_);
if (v___x_2841_ == 0)
{
lean_object* v___x_2842_; lean_object* v___x_2843_; 
v___x_2842_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_2831_, v___y_2833_, v___y_2835_, v___y_2834_, v___y_2838_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_2838_);
lean_dec(v___y_2833_);
v___x_2843_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(v_covered_2827_, v_cands_2829_, v___x_2842_, v___y_2837_, v___y_2836_);
lean_dec_ref(v___x_2842_);
return v___x_2843_;
}
else
{
size_t v_lo_2844_; size_t v_hi_2845_; lean_object* v___x_2846_; lean_object* v___x_2847_; 
lean_dec(v___y_2833_);
v_lo_2844_ = lean_usize_of_nat(v___y_2834_);
lean_dec(v___y_2834_);
v_hi_2845_ = lean_usize_of_nat(v___y_2838_);
lean_dec(v___y_2838_);
v___x_2846_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg(v___y_2835_, v_lo_2844_, v_hi_2845_, v_lo_2844_, v_lo_2844_);
v___x_2847_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(v_covered_2827_, v_cands_2829_, v___x_2846_, v___y_2837_, v___y_2836_);
lean_dec_ref(v___x_2846_);
return v___x_2847_;
}
}
v___jp_2848_:
{
uint8_t v___x_2855_; 
v___x_2855_ = lean_nat_dec_le(v___y_2854_, v___y_2851_);
if (v___x_2855_ == 0)
{
lean_dec(v___y_2851_);
lean_inc(v___y_2854_);
v___y_2833_ = v___y_2849_;
v___y_2834_ = v___y_2854_;
v___y_2835_ = v___y_2850_;
v___y_2836_ = v___y_2852_;
v___y_2837_ = v___y_2853_;
v___y_2838_ = v___y_2854_;
goto v___jp_2832_;
}
else
{
v___y_2833_ = v___y_2849_;
v___y_2834_ = v___y_2854_;
v___y_2835_ = v___y_2850_;
v___y_2836_ = v___y_2852_;
v___y_2837_ = v___y_2853_;
v___y_2838_ = v___y_2851_;
goto v___jp_2832_;
}
}
v___jp_2856_:
{
lean_object* v___x_2863_; lean_object* v___x_2864_; lean_object* v___x_2865_; uint8_t v___x_2866_; 
v___x_2863_ = lean_mk_empty_array_with_capacity(v___y_2858_);
lean_dec(v___y_2858_);
v___x_2864_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg(v_cands_2829_, v___y_2862_, v_cands_2829_, v___y_2859_, v___y_2857_, v___x_2863_);
lean_dec_ref(v___y_2862_);
v___x_2865_ = lean_array_get_size(v___x_2864_);
v___x_2866_ = lean_nat_dec_eq(v___x_2865_, v___y_2861_);
if (v___x_2866_ == 0)
{
lean_object* v___x_2867_; lean_object* v___x_2868_; uint8_t v___x_2869_; 
v___x_2867_ = lean_unsigned_to_nat(1u);
v___x_2868_ = lean_nat_sub(v___x_2865_, v___x_2867_);
v___x_2869_ = lean_nat_dec_le(v___y_2861_, v___x_2868_);
if (v___x_2869_ == 0)
{
lean_inc(v___x_2868_);
v___y_2849_ = v___x_2865_;
v___y_2850_ = v___x_2864_;
v___y_2851_ = v___x_2868_;
v___y_2852_ = v___y_2860_;
v___y_2853_ = v___y_2861_;
v___y_2854_ = v___x_2868_;
goto v___jp_2848_;
}
else
{
lean_inc(v___y_2861_);
v___y_2849_ = v___x_2865_;
v___y_2850_ = v___x_2864_;
v___y_2851_ = v___x_2868_;
v___y_2852_ = v___y_2860_;
v___y_2853_ = v___y_2861_;
v___y_2854_ = v___y_2861_;
goto v___jp_2848_;
}
}
else
{
lean_object* v___x_2870_; 
v___x_2870_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(v_covered_2827_, v_cands_2829_, v___x_2864_, v___y_2861_, v___y_2860_);
lean_dec_ref(v___x_2864_);
return v___x_2870_;
}
}
v___jp_2871_:
{
size_t v_sz_2874_; size_t v___x_2875_; lean_object* v___x_2876_; lean_object* v___x_2877_; uint8_t v___x_2878_; 
v_sz_2874_ = lean_array_size(v_cands_2829_);
v___x_2875_ = ((size_t)0ULL);
lean_inc(v___y_2872_);
v___x_2876_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg(v_cands_2829_, v_sz_2874_, v___x_2875_, v___y_2872_);
v___x_2877_ = lean_array_get_size(v_covered_2827_);
v___x_2878_ = lean_nat_dec_eq(v___x_2877_, v___y_2872_);
if (v___x_2878_ == 0)
{
lean_object* v___x_2879_; uint8_t v___x_2880_; 
v___x_2879_ = lean_unsigned_to_nat(64u);
v___x_2880_ = lean_nat_dec_lt(v___x_2876_, v___x_2879_);
if (v___x_2880_ == 0)
{
lean_object* v___x_2881_; lean_object* v___x_2882_; lean_object* v___x_2883_; lean_object* v___x_2884_; lean_object* v___x_2885_; lean_object* v___x_2886_; 
v___x_2881_ = lean_unsigned_to_nat(1u);
v___x_2882_ = lean_nat_log2(v___x_2876_);
v___x_2883_ = lean_unsigned_to_nat(3u);
v___x_2884_ = lean_nat_add(v___x_2882_, v___x_2883_);
lean_dec(v___x_2882_);
v___x_2885_ = lean_nat_shiftl(v___x_2881_, v___x_2884_);
lean_dec(v___x_2884_);
v___x_2886_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks___redArg(v_cands_2829_, v_covered_2827_, v___x_2885_);
lean_dec(v___x_2885_);
v___y_2857_ = v___x_2875_;
v___y_2858_ = v___x_2876_;
v___y_2859_ = v_sz_2874_;
v___y_2860_ = v_acc_2873_;
v___y_2861_ = v___y_2872_;
v___y_2862_ = v___x_2886_;
goto v___jp_2856_;
}
else
{
lean_object* v___x_2887_; 
v___x_2887_ = l_ByteArray_empty;
v___y_2857_ = v___x_2875_;
v___y_2858_ = v___x_2876_;
v___y_2859_ = v_sz_2874_;
v___y_2860_ = v_acc_2873_;
v___y_2861_ = v___y_2872_;
v___y_2862_ = v___x_2887_;
goto v___jp_2856_;
}
}
else
{
lean_object* v___x_2888_; 
v___x_2888_ = l_ByteArray_empty;
v___y_2857_ = v___x_2875_;
v___y_2858_ = v___x_2876_;
v___y_2859_ = v_sz_2874_;
v___y_2860_ = v_acc_2873_;
v___y_2861_ = v___y_2872_;
v___y_2862_ = v___x_2888_;
goto v___jp_2856_;
}
}
v___jp_2889_:
{
lean_object* v___x_2890_; lean_object* v___x_2891_; lean_object* v_entries_2892_; lean_object* v___x_2893_; lean_object* v___x_2894_; uint8_t v___x_2895_; 
v___x_2890_ = lean_unsigned_to_nat(0u);
v___x_2891_ = lean_array_get_size(v_cands_2829_);
v_entries_2892_ = l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg(v_cands_2829_, v___x_2890_, v___x_2891_);
v___x_2893_ = lean_unsigned_to_nat(1u);
v___x_2894_ = lean_array_get_size(v_entries_2892_);
v___x_2895_ = lean_nat_dec_lt(v___x_2893_, v___x_2894_);
if (v___x_2895_ == 0)
{
lean_dec_ref(v_entries_2892_);
lean_dec(v_key_2828_);
v___y_2872_ = v___x_2890_;
v_acc_2873_ = v_acc_2830_;
goto v___jp_2871_;
}
else
{
lean_object* v___x_2896_; lean_object* v_acc_2897_; 
v___x_2896_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2896_, 0, v_key_2828_);
lean_ctor_set(v___x_2896_, 1, v_entries_2892_);
v_acc_2897_ = lean_array_push(v_acc_2830_, v___x_2896_);
v___y_2872_ = v___x_2890_;
v_acc_2873_ = v_acc_2897_;
goto v___jp_2871_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___redArg(lean_object* v_covered_2907_, lean_object* v_groups_2908_, lean_object* v_k_2909_, lean_object* v_s_2910_){
_start:
{
lean_object* v___x_2911_; uint8_t v___x_2912_; 
v___x_2911_ = lean_array_get_size(v_groups_2908_);
v___x_2912_ = lean_nat_dec_lt(v_k_2909_, v___x_2911_);
if (v___x_2912_ == 0)
{
lean_dec(v_k_2909_);
return v_s_2910_;
}
else
{
lean_object* v_g_2913_; lean_object* v___x_2914_; lean_object* v___x_2915_; lean_object* v___x_2916_; uint8_t v___x_2917_; 
v_g_2913_ = lean_array_fget_borrowed(v_groups_2908_, v_k_2909_);
v___x_2914_ = lean_unsigned_to_nat(1u);
v___x_2915_ = lean_nat_add(v_k_2909_, v___x_2914_);
lean_dec(v_k_2909_);
v___x_2916_ = lean_array_get_size(v_g_2913_);
v___x_2917_ = lean_nat_dec_eq(v___x_2916_, v___x_2914_);
if (v___x_2917_ == 0)
{
lean_object* v___x_2918_; lean_object* v___x_2919_; lean_object* v___x_2920_; lean_object* v_snd_2921_; lean_object* v_key_2922_; lean_object* v___x_2923_; 
v___x_2918_ = lean_unsigned_to_nat(0u);
v___x_2919_ = lean_obj_once(&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0, &l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0_once, _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0);
v___x_2920_ = lean_array_get_borrowed(v___x_2919_, v_g_2913_, v___x_2918_);
v_snd_2921_ = lean_ctor_get(v___x_2920_, 1);
v_key_2922_ = lean_ctor_get(v_snd_2921_, 0);
lean_inc(v_key_2922_);
v___x_2923_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg(v_covered_2907_, v_key_2922_, v_g_2913_, v_s_2910_);
v_k_2909_ = v___x_2915_;
v_s_2910_ = v___x_2923_;
goto _start;
}
else
{
v_k_2909_ = v___x_2915_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___redArg___boxed(lean_object* v_covered_2926_, lean_object* v_groups_2927_, lean_object* v_k_2928_, lean_object* v_s_2929_){
_start:
{
lean_object* v_res_2930_; 
v_res_2930_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___redArg(v_covered_2926_, v_groups_2927_, v_k_2928_, v_s_2929_);
lean_dec_ref(v_groups_2927_);
lean_dec_ref(v_covered_2926_);
return v_res_2930_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg___boxed(lean_object* v_covered_2931_, lean_object* v_cands_2932_, lean_object* v_sorted_2933_, lean_object* v_idx_2934_, lean_object* v_s_2935_){
_start:
{
lean_object* v_res_2936_; 
v_res_2936_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(v_covered_2931_, v_cands_2932_, v_sorted_2933_, v_idx_2934_, v_s_2935_);
lean_dec_ref(v_sorted_2933_);
lean_dec_ref(v_cands_2932_);
lean_dec_ref(v_covered_2931_);
return v_res_2936_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg___boxed(lean_object* v_covered_2937_, lean_object* v_key_2938_, lean_object* v_cands_2939_, lean_object* v_acc_2940_){
_start:
{
lean_object* v_res_2941_; 
v_res_2941_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg(v_covered_2937_, v_key_2938_, v_cands_2939_, v_acc_2940_);
lean_dec_ref(v_cands_2939_);
lean_dec_ref(v_covered_2937_);
return v_res_2941_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux(lean_object* v_00_u03b1_2942_, lean_object* v_covered_2943_, lean_object* v_key_2944_, lean_object* v_cands_2945_, lean_object* v_acc_2946_){
_start:
{
lean_object* v___x_2947_; 
v___x_2947_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg(v_covered_2943_, v_key_2944_, v_cands_2945_, v_acc_2946_);
return v___x_2947_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___boxed(lean_object* v_00_u03b1_2948_, lean_object* v_covered_2949_, lean_object* v_key_2950_, lean_object* v_cands_2951_, lean_object* v_acc_2952_){
_start:
{
lean_object* v_res_2953_; 
v_res_2953_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux(v_00_u03b1_2948_, v_covered_2949_, v_key_2950_, v_cands_2951_, v_acc_2952_);
lean_dec_ref(v_cands_2951_);
lean_dec_ref(v_covered_2949_);
return v_res_2953_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0(lean_object* v_00_u03b1_2954_, lean_object* v_as_2955_, size_t v_sz_2956_, size_t v_i_2957_, lean_object* v_b_2958_){
_start:
{
lean_object* v___x_2959_; 
v___x_2959_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg(v_as_2955_, v_sz_2956_, v_i_2957_, v_b_2958_);
return v___x_2959_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___boxed(lean_object* v_00_u03b1_2960_, lean_object* v_as_2961_, lean_object* v_sz_2962_, lean_object* v_i_2963_, lean_object* v_b_2964_){
_start:
{
size_t v_sz_boxed_2965_; size_t v_i_boxed_2966_; lean_object* v_res_2967_; 
v_sz_boxed_2965_ = lean_unbox_usize(v_sz_2962_);
lean_dec(v_sz_2962_);
v_i_boxed_2966_ = lean_unbox_usize(v_i_2963_);
lean_dec(v_i_2963_);
v_res_2967_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0(v_00_u03b1_2960_, v_as_2961_, v_sz_boxed_2965_, v_i_boxed_2966_, v_b_2964_);
lean_dec_ref(v_as_2961_);
return v_res_2967_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1(lean_object* v_00_u03b1_2968_, lean_object* v_p_2969_, lean_object* v_cands_2970_, lean_object* v___y_2971_, lean_object* v_as_2972_, size_t v_sz_2973_, size_t v_i_2974_, lean_object* v_b_2975_){
_start:
{
lean_object* v___x_2976_; 
v___x_2976_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg(v_p_2969_, v___y_2971_, v_as_2972_, v_sz_2973_, v_i_2974_, v_b_2975_);
return v___x_2976_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___boxed(lean_object* v_00_u03b1_2977_, lean_object* v_p_2978_, lean_object* v_cands_2979_, lean_object* v___y_2980_, lean_object* v_as_2981_, lean_object* v_sz_2982_, lean_object* v_i_2983_, lean_object* v_b_2984_){
_start:
{
size_t v_sz_boxed_2985_; size_t v_i_boxed_2986_; lean_object* v_res_2987_; 
v_sz_boxed_2985_ = lean_unbox_usize(v_sz_2982_);
lean_dec(v_sz_2982_);
v_i_boxed_2986_ = lean_unbox_usize(v_i_2983_);
lean_dec(v_i_2983_);
v_res_2987_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1(v_00_u03b1_2977_, v_p_2978_, v_cands_2979_, v___y_2980_, v_as_2981_, v_sz_boxed_2985_, v_i_boxed_2986_, v_b_2984_);
lean_dec_ref(v_as_2981_);
lean_dec_ref(v___y_2980_);
lean_dec_ref(v_cands_2979_);
lean_dec_ref(v_p_2978_);
return v_res_2987_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2(lean_object* v_00_u03b1_2988_, lean_object* v_cands_2989_, lean_object* v___y_2990_, lean_object* v_as_2991_, size_t v_sz_2992_, size_t v_i_2993_, lean_object* v_b_2994_){
_start:
{
lean_object* v___x_2995_; 
v___x_2995_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg(v_cands_2989_, v___y_2990_, v_as_2991_, v_sz_2992_, v_i_2993_, v_b_2994_);
return v___x_2995_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___boxed(lean_object* v_00_u03b1_2996_, lean_object* v_cands_2997_, lean_object* v___y_2998_, lean_object* v_as_2999_, lean_object* v_sz_3000_, lean_object* v_i_3001_, lean_object* v_b_3002_){
_start:
{
size_t v_sz_boxed_3003_; size_t v_i_boxed_3004_; lean_object* v_res_3005_; 
v_sz_boxed_3003_ = lean_unbox_usize(v_sz_3000_);
lean_dec(v_sz_3000_);
v_i_boxed_3004_ = lean_unbox_usize(v_i_3001_);
lean_dec(v_i_3001_);
v_res_3005_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2(v_00_u03b1_2996_, v_cands_2997_, v___y_2998_, v_as_2999_, v_sz_boxed_3003_, v_i_boxed_3004_, v_b_3002_);
lean_dec_ref(v_as_2999_);
lean_dec_ref(v___y_2998_);
lean_dec_ref(v_cands_2997_);
return v_res_3005_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3(lean_object* v_00_u03b1_3006_, lean_object* v_covered_3007_, lean_object* v_cands_3008_, lean_object* v_sorted_3009_, lean_object* v_idx_3010_, lean_object* v_s_3011_){
_start:
{
lean_object* v___x_3012_; 
v___x_3012_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(v_covered_3007_, v_cands_3008_, v_sorted_3009_, v_idx_3010_, v_s_3011_);
return v___x_3012_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___boxed(lean_object* v_00_u03b1_3013_, lean_object* v_covered_3014_, lean_object* v_cands_3015_, lean_object* v_sorted_3016_, lean_object* v_idx_3017_, lean_object* v_s_3018_){
_start:
{
lean_object* v_res_3019_; 
v_res_3019_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3(v_00_u03b1_3013_, v_covered_3014_, v_cands_3015_, v_sorted_3016_, v_idx_3017_, v_s_3018_);
lean_dec_ref(v_sorted_3016_);
lean_dec_ref(v_cands_3015_);
lean_dec_ref(v_covered_3014_);
return v_res_3019_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4(lean_object* v_00_u03b1_3020_, lean_object* v_n_3021_, lean_object* v_as_3022_, size_t v_lo_3023_, size_t v_hi_3024_, size_t v_i_3025_, size_t v_k_3026_, lean_object* v_hli_3027_, lean_object* v_hik_3028_, lean_object* v_hkh_3029_, lean_object* v_hhn_3030_){
_start:
{
lean_object* v___x_3031_; 
v___x_3031_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg(v_as_3022_, v_lo_3023_, v_hi_3024_, v_i_3025_, v_k_3026_);
return v___x_3031_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___boxed(lean_object* v_00_u03b1_3032_, lean_object* v_n_3033_, lean_object* v_as_3034_, lean_object* v_lo_3035_, lean_object* v_hi_3036_, lean_object* v_i_3037_, lean_object* v_k_3038_, lean_object* v_hli_3039_, lean_object* v_hik_3040_, lean_object* v_hkh_3041_, lean_object* v_hhn_3042_){
_start:
{
size_t v_lo_boxed_3043_; size_t v_hi_boxed_3044_; size_t v_i_boxed_3045_; size_t v_k_boxed_3046_; lean_object* v_res_3047_; 
v_lo_boxed_3043_ = lean_unbox_usize(v_lo_3035_);
lean_dec(v_lo_3035_);
v_hi_boxed_3044_ = lean_unbox_usize(v_hi_3036_);
lean_dec(v_hi_3036_);
v_i_boxed_3045_ = lean_unbox_usize(v_i_3037_);
lean_dec(v_i_3037_);
v_k_boxed_3046_ = lean_unbox_usize(v_k_3038_);
lean_dec(v_k_3038_);
v_res_3047_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4(v_00_u03b1_3032_, v_n_3033_, v_as_3034_, v_lo_boxed_3043_, v_hi_boxed_3044_, v_i_boxed_3045_, v_k_boxed_3046_, v_hli_3039_, v_hik_3040_, v_hkh_3041_, v_hhn_3042_);
lean_dec(v_n_3033_);
return v_res_3047_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5(lean_object* v_00_u03b1_3048_, lean_object* v_as_3049_, lean_object* v_start_3050_, lean_object* v_stop_3051_){
_start:
{
lean_object* v___x_3052_; 
v___x_3052_ = l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg(v_as_3049_, v_start_3050_, v_stop_3051_);
return v___x_3052_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___boxed(lean_object* v_00_u03b1_3053_, lean_object* v_as_3054_, lean_object* v_start_3055_, lean_object* v_stop_3056_){
_start:
{
lean_object* v_res_3057_; 
v_res_3057_ = l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5(v_00_u03b1_3053_, v_as_3054_, v_start_3055_, v_stop_3056_);
lean_dec(v_stop_3056_);
lean_dec(v_start_3055_);
lean_dec_ref(v_as_3054_);
return v_res_3057_;
}
}
LEAN_EXPORT uint64_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6(lean_object* v_00_u03b1_3058_, lean_object* v_covered_3059_, lean_object* v_as_3060_, size_t v_sz_3061_, size_t v_i_3062_, uint64_t v_b_3063_){
_start:
{
uint64_t v___x_3064_; 
v___x_3064_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg(v_covered_3059_, v_as_3060_, v_sz_3061_, v_i_3062_, v_b_3063_);
return v___x_3064_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___boxed(lean_object* v_00_u03b1_3065_, lean_object* v_covered_3066_, lean_object* v_as_3067_, lean_object* v_sz_3068_, lean_object* v_i_3069_, lean_object* v_b_3070_){
_start:
{
size_t v_sz_boxed_3071_; size_t v_i_boxed_3072_; uint64_t v_b_boxed_3073_; uint64_t v_res_3074_; lean_object* v_r_3075_; 
v_sz_boxed_3071_ = lean_unbox_usize(v_sz_3068_);
lean_dec(v_sz_3068_);
v_i_boxed_3072_ = lean_unbox_usize(v_i_3069_);
lean_dec(v_i_3069_);
v_b_boxed_3073_ = lean_unbox_uint64(v_b_3070_);
lean_dec_ref(v_b_3070_);
v_res_3074_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6(v_00_u03b1_3065_, v_covered_3066_, v_as_3067_, v_sz_boxed_3071_, v_i_boxed_3072_, v_b_boxed_3073_);
lean_dec_ref(v_as_3067_);
lean_dec_ref(v_covered_3066_);
v_r_3075_ = lean_box_uint64(v_res_3074_);
return v_r_3075_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3(lean_object* v_00_u03b1_3076_, lean_object* v_covered_3077_, lean_object* v_cands_3078_, lean_object* v_groups_3079_, lean_object* v_hgroups_3080_, lean_object* v_k_3081_, lean_object* v_s_3082_){
_start:
{
lean_object* v___x_3083_; 
v___x_3083_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___redArg(v_covered_3077_, v_groups_3079_, v_k_3081_, v_s_3082_);
return v___x_3083_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___boxed(lean_object* v_00_u03b1_3084_, lean_object* v_covered_3085_, lean_object* v_cands_3086_, lean_object* v_groups_3087_, lean_object* v_hgroups_3088_, lean_object* v_k_3089_, lean_object* v_s_3090_){
_start:
{
lean_object* v_res_3091_; 
v_res_3091_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3(v_00_u03b1_3084_, v_covered_3085_, v_cands_3086_, v_groups_3087_, v_hgroups_3088_, v_k_3089_, v_s_3090_);
lean_dec_ref(v_groups_3087_);
lean_dec_ref(v_cands_3086_);
lean_dec_ref(v_covered_3085_);
return v_res_3091_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__6(lean_object* v_00_u03b1_3092_, lean_object* v_as_3093_, size_t v_i_3094_, size_t v_stop_3095_, lean_object* v_b_3096_){
_start:
{
lean_object* v___x_3097_; 
v___x_3097_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__6___redArg(v_as_3093_, v_i_3094_, v_stop_3095_, v_b_3096_);
return v___x_3097_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__6___boxed(lean_object* v_00_u03b1_3098_, lean_object* v_as_3099_, lean_object* v_i_3100_, lean_object* v_stop_3101_, lean_object* v_b_3102_){
_start:
{
size_t v_i_boxed_3103_; size_t v_stop_boxed_3104_; lean_object* v_res_3105_; 
v_i_boxed_3103_ = lean_unbox_usize(v_i_3100_);
lean_dec(v_i_3100_);
v_stop_boxed_3104_ = lean_unbox_usize(v_stop_3101_);
lean_dec(v_stop_3101_);
v_res_3105_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__6(v_00_u03b1_3098_, v_as_3099_, v_i_boxed_3103_, v_stop_boxed_3104_, v_b_3102_);
lean_dec_ref(v_as_3099_);
return v_res_3105_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_collectDuplicates___redArg(lean_object* v_trees_3108_, lean_object* v_covered_3109_){
_start:
{
lean_object* v___x_3110_; lean_object* v___x_3111_; uint8_t v___x_3112_; 
v___x_3110_ = lean_array_get_size(v_trees_3108_);
v___x_3111_ = lean_unsigned_to_nat(2u);
v___x_3112_ = lean_nat_dec_lt(v___x_3110_, v___x_3111_);
if (v___x_3112_ == 0)
{
lean_object* v___x_3113_; lean_object* v___x_3114_; lean_object* v___x_3115_; 
v___x_3113_ = lean_box(0);
v___x_3114_ = ((lean_object*)(l_Lean_ImportedConsts_collectDuplicates___redArg___closed__0));
v___x_3115_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg(v_covered_3109_, v___x_3113_, v_trees_3108_, v___x_3114_);
return v___x_3115_;
}
else
{
lean_object* v___x_3116_; 
v___x_3116_ = ((lean_object*)(l_Lean_ImportedConsts_collectDuplicates___redArg___closed__0));
return v___x_3116_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_collectDuplicates___redArg___boxed(lean_object* v_trees_3117_, lean_object* v_covered_3118_){
_start:
{
lean_object* v_res_3119_; 
v_res_3119_ = l_Lean_ImportedConsts_collectDuplicates___redArg(v_trees_3117_, v_covered_3118_);
lean_dec_ref(v_covered_3118_);
lean_dec_ref(v_trees_3117_);
return v_res_3119_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_collectDuplicates(lean_object* v_00_u03b1_3120_, lean_object* v_trees_3121_, lean_object* v_covered_3122_){
_start:
{
lean_object* v___x_3123_; 
v___x_3123_ = l_Lean_ImportedConsts_collectDuplicates___redArg(v_trees_3121_, v_covered_3122_);
return v___x_3123_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_collectDuplicates___boxed(lean_object* v_00_u03b1_3124_, lean_object* v_trees_3125_, lean_object* v_covered_3126_){
_start:
{
lean_object* v_res_3127_; 
v_res_3127_ = l_Lean_ImportedConsts_collectDuplicates(v_00_u03b1_3124_, v_trees_3125_, v_covered_3126_);
lean_dec_ref(v_covered_3126_);
lean_dec_ref(v_trees_3125_);
return v_res_3127_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg___lam__0(lean_object* v_cs_3128_, lean_object* v_i_3129_, lean_object* v_c_3130_){
_start:
{
lean_object* v___x_3131_; lean_object* v___x_3132_; 
v___x_3131_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3131_, 0, v_i_3129_);
lean_ctor_set(v___x_3131_, 1, v_c_3130_);
v___x_3132_ = lean_array_push(v_cs_3128_, v___x_3131_);
return v___x_3132_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg___lam__0___boxed(lean_object* v_resolve_3133_, lean_object* v_cands_3134_, lean_object* v_x_3135_){
_start:
{
lean_object* v_res_3136_; 
v_res_3136_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg___lam__0(v_resolve_3133_, v_cands_3134_, v_x_3135_);
lean_dec_ref(v_cands_3134_);
return v_res_3136_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg(lean_object* v_resolve_3137_, lean_object* v_key_3138_, lean_object* v_cands_3139_){
_start:
{
lean_object* v___x_3140_; lean_object* v___x_3141_; uint8_t v___x_3142_; 
v___x_3140_ = lean_array_get_size(v_cands_3139_);
v___x_3141_ = lean_unsigned_to_nat(1u);
v___x_3142_ = lean_nat_dec_eq(v___x_3140_, v___x_3141_);
if (v___x_3142_ == 0)
{
lean_object* v___f_3143_; lean_object* v___y_3145_; lean_object* v___x_3148_; lean_object* v_entries_3149_; lean_object* v___x_3150_; lean_object* v___x_3151_; uint8_t v___x_3152_; 
lean_inc_ref(v_cands_3139_);
lean_inc_ref(v_resolve_3137_);
v___f_3143_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3143_, 0, v_resolve_3137_);
lean_closure_set(v___f_3143_, 1, v_cands_3139_);
v___x_3148_ = lean_unsigned_to_nat(0u);
v_entries_3149_ = l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg(v_cands_3139_, v___x_3148_, v___x_3140_);
lean_dec_ref(v_cands_3139_);
v___x_3150_ = lean_array_get_size(v_entries_3149_);
v___x_3151_ = lean_unsigned_to_nat(2u);
v___x_3152_ = lean_nat_dec_lt(v___x_3150_, v___x_3151_);
if (v___x_3152_ == 0)
{
lean_object* v___x_3153_; 
v___x_3153_ = lean_apply_1(v_resolve_3137_, v_entries_3149_);
v___y_3145_ = v___x_3153_;
goto v___jp_3144_;
}
else
{
uint8_t v___x_3154_; 
lean_dec_ref(v_resolve_3137_);
v___x_3154_ = lean_nat_dec_lt(v___x_3148_, v___x_3150_);
if (v___x_3154_ == 0)
{
lean_object* v___x_3155_; 
lean_dec_ref(v_entries_3149_);
v___x_3155_ = lean_box(0);
v___y_3145_ = v___x_3155_;
goto v___jp_3144_;
}
else
{
lean_object* v___x_3156_; lean_object* v___x_3157_; 
v___x_3156_ = lean_array_fget(v_entries_3149_, v___x_3148_);
lean_dec_ref(v_entries_3149_);
v___x_3157_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3157_, 0, v___x_3156_);
v___y_3145_ = v___x_3157_;
goto v___jp_3144_;
}
}
v___jp_3144_:
{
lean_object* v___x_3146_; lean_object* v___x_3147_; 
v___x_3146_ = lean_mk_thunk(v___f_3143_);
v___x_3147_ = lean_alloc_ctor(2, 3, 0);
lean_ctor_set(v___x_3147_, 0, v_key_3138_);
lean_ctor_set(v___x_3147_, 1, v___y_3145_);
lean_ctor_set(v___x_3147_, 2, v___x_3146_);
return v___x_3147_;
}
}
else
{
lean_object* v___x_3158_; lean_object* v___x_3159_; lean_object* v___x_3160_; lean_object* v_fst_3161_; lean_object* v_snd_3162_; lean_object* v___x_3164_; uint8_t v_isShared_3165_; uint8_t v_isSharedCheck_3169_; 
lean_dec(v_key_3138_);
lean_dec_ref(v_resolve_3137_);
v___x_3158_ = lean_unsigned_to_nat(0u);
v___x_3159_ = lean_obj_once(&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0, &l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0_once, _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0);
v___x_3160_ = lean_array_get(v___x_3159_, v_cands_3139_, v___x_3158_);
lean_dec_ref(v_cands_3139_);
v_fst_3161_ = lean_ctor_get(v___x_3160_, 0);
v_snd_3162_ = lean_ctor_get(v___x_3160_, 1);
v_isSharedCheck_3169_ = !lean_is_exclusive(v___x_3160_);
if (v_isSharedCheck_3169_ == 0)
{
v___x_3164_ = v___x_3160_;
v_isShared_3165_ = v_isSharedCheck_3169_;
goto v_resetjp_3163_;
}
else
{
lean_inc(v_snd_3162_);
lean_inc(v_fst_3161_);
lean_dec(v___x_3160_);
v___x_3164_ = lean_box(0);
v_isShared_3165_ = v_isSharedCheck_3169_;
goto v_resetjp_3163_;
}
v_resetjp_3163_:
{
lean_object* v___x_3167_; 
if (v_isShared_3165_ == 0)
{
v___x_3167_ = v___x_3164_;
goto v_reusejp_3166_;
}
else
{
lean_object* v_reuseFailAlloc_3168_; 
v_reuseFailAlloc_3168_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3168_, 0, v_fst_3161_);
lean_ctor_set(v_reuseFailAlloc_3168_, 1, v_snd_3162_);
v___x_3167_ = v_reuseFailAlloc_3168_;
goto v_reusejp_3166_;
}
v_reusejp_3166_:
{
return v___x_3167_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___redArg(lean_object* v_resolve_3170_, lean_object* v_groups_3171_, lean_object* v_k_3172_, lean_object* v_s_3173_){
_start:
{
lean_object* v___x_3174_; uint8_t v___x_3175_; 
v___x_3174_ = lean_array_get_size(v_groups_3171_);
v___x_3175_ = lean_nat_dec_lt(v_k_3172_, v___x_3174_);
if (v___x_3175_ == 0)
{
lean_dec(v_k_3172_);
lean_dec_ref(v_resolve_3170_);
return v_s_3173_;
}
else
{
lean_object* v___x_3176_; lean_object* v___x_3177_; lean_object* v_g_3178_; lean_object* v___x_3179_; lean_object* v___x_3180_; lean_object* v___y_3182_; lean_object* v___x_3186_; uint8_t v___x_3187_; 
v___x_3176_ = lean_unsigned_to_nat(0u);
v___x_3177_ = lean_obj_once(&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0, &l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0_once, _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0);
v_g_3178_ = lean_array_fget_borrowed(v_groups_3171_, v_k_3172_);
v___x_3179_ = lean_unsigned_to_nat(1u);
v___x_3180_ = lean_nat_add(v_k_3172_, v___x_3179_);
lean_dec(v_k_3172_);
v___x_3186_ = lean_array_get_size(v_g_3178_);
v___x_3187_ = lean_nat_dec_eq(v___x_3186_, v___x_3179_);
if (v___x_3187_ == 0)
{
lean_object* v___x_3188_; lean_object* v_snd_3189_; lean_object* v_key_3190_; 
v___x_3188_ = lean_array_get_borrowed(v___x_3177_, v_g_3178_, v___x_3176_);
v_snd_3189_ = lean_ctor_get(v___x_3188_, 1);
v_key_3190_ = lean_ctor_get(v_snd_3189_, 0);
lean_inc(v_key_3190_);
v___y_3182_ = v_key_3190_;
goto v___jp_3181_;
}
else
{
lean_object* v___x_3191_; lean_object* v_fst_3192_; lean_object* v_snd_3193_; lean_object* v___x_3195_; uint8_t v_isShared_3196_; uint8_t v_isSharedCheck_3202_; 
v___x_3191_ = lean_array_get(v___x_3177_, v_g_3178_, v___x_3176_);
v_fst_3192_ = lean_ctor_get(v___x_3191_, 0);
v_snd_3193_ = lean_ctor_get(v___x_3191_, 1);
v_isSharedCheck_3202_ = !lean_is_exclusive(v___x_3191_);
if (v_isSharedCheck_3202_ == 0)
{
v___x_3195_ = v___x_3191_;
v_isShared_3196_ = v_isSharedCheck_3202_;
goto v_resetjp_3194_;
}
else
{
lean_inc(v_snd_3193_);
lean_inc(v_fst_3192_);
lean_dec(v___x_3191_);
v___x_3195_ = lean_box(0);
v_isShared_3196_ = v_isSharedCheck_3202_;
goto v_resetjp_3194_;
}
v_resetjp_3194_:
{
lean_object* v___x_3198_; 
if (v_isShared_3196_ == 0)
{
v___x_3198_ = v___x_3195_;
goto v_reusejp_3197_;
}
else
{
lean_object* v_reuseFailAlloc_3201_; 
v_reuseFailAlloc_3201_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3201_, 0, v_fst_3192_);
lean_ctor_set(v_reuseFailAlloc_3201_, 1, v_snd_3193_);
v___x_3198_ = v_reuseFailAlloc_3201_;
goto v_reusejp_3197_;
}
v_reusejp_3197_:
{
lean_object* v___x_3199_; 
v___x_3199_ = lean_array_push(v_s_3173_, v___x_3198_);
v_k_3172_ = v___x_3180_;
v_s_3173_ = v___x_3199_;
goto _start;
}
}
}
v___jp_3181_:
{
lean_object* v___x_3183_; lean_object* v___x_3184_; 
lean_inc(v_g_3178_);
lean_inc_ref(v_resolve_3170_);
v___x_3183_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg(v_resolve_3170_, v___y_3182_, v_g_3178_);
v___x_3184_ = lean_array_push(v_s_3173_, v___x_3183_);
v_k_3172_ = v___x_3180_;
v_s_3173_ = v___x_3184_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg(lean_object* v_resolve_3203_, lean_object* v_cands_3204_, lean_object* v_sorted_3205_, lean_object* v_idx_3206_, lean_object* v_s_3207_){
_start:
{
lean_object* v___x_3208_; uint8_t v___x_3209_; 
v___x_3208_ = lean_array_get_size(v_sorted_3205_);
v___x_3209_ = lean_nat_dec_lt(v_idx_3206_, v___x_3208_);
if (v___x_3209_ == 0)
{
lean_dec(v_idx_3206_);
lean_dec_ref(v_resolve_3203_);
return v_s_3207_;
}
else
{
lean_object* v___x_3210_; uint64_t v_hash_3211_; lean_object* v_idx_3212_; lean_object* v_c_3213_; lean_object* v___x_3214_; lean_object* v_idx_3215_; uint8_t v___x_3216_; 
v___x_3210_ = lean_array_fget_borrowed(v_sorted_3205_, v_idx_3206_);
v_hash_3211_ = lean_ctor_get_uint64(v___x_3210_, sizeof(void*)*2);
v_idx_3212_ = lean_ctor_get(v___x_3210_, 0);
v_c_3213_ = lean_ctor_get(v___x_3210_, 1);
v___x_3214_ = lean_unsigned_to_nat(1u);
v_idx_3215_ = lean_nat_add(v_idx_3206_, v___x_3214_);
lean_dec(v_idx_3206_);
v___x_3216_ = lean_nat_dec_lt(v_idx_3215_, v___x_3208_);
if (v___x_3216_ == 0)
{
lean_object* v___x_3217_; 
lean_inc_ref(v_c_3213_);
lean_inc(v_idx_3212_);
v___x_3217_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg___lam__0(v_s_3207_, v_idx_3212_, v_c_3213_);
v_idx_3206_ = v_idx_3215_;
v_s_3207_ = v___x_3217_;
goto _start;
}
else
{
lean_object* v___x_3219_; uint64_t v_hash_3220_; uint8_t v___x_3221_; 
v___x_3219_ = lean_array_fget_borrowed(v_sorted_3205_, v_idx_3215_);
v_hash_3220_ = lean_ctor_get_uint64(v___x_3219_, sizeof(void*)*2);
v___x_3221_ = lean_uint64_dec_eq(v_hash_3220_, v_hash_3211_);
if (v___x_3221_ == 0)
{
lean_object* v___x_3222_; 
lean_inc_ref(v_c_3213_);
lean_inc(v_idx_3212_);
v___x_3222_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg___lam__0(v_s_3207_, v_idx_3212_, v_c_3213_);
v_idx_3206_ = v_idx_3215_;
v_s_3207_ = v___x_3222_;
goto _start;
}
else
{
lean_object* v___x_3224_; lean_object* v___x_3225_; lean_object* v___x_3226_; lean_object* v___x_3227_; lean_object* v_val_3228_; lean_object* v_fst_3229_; lean_object* v_snd_3230_; lean_object* v___x_3231_; lean_object* v___x_3232_; 
lean_inc_ref(v_c_3213_);
lean_inc(v_idx_3212_);
v___x_3224_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3224_, 0, v_idx_3212_);
lean_ctor_set(v___x_3224_, 1, v_c_3213_);
v___x_3225_ = lean_mk_empty_array_with_capacity(v___x_3214_);
lean_inc_ref(v___x_3225_);
v___x_3226_ = lean_array_push(v___x_3225_, v___x_3224_);
v___x_3227_ = lean_array_push(v___x_3225_, v___x_3226_);
v_val_3228_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(v_sorted_3205_, v_hash_3211_, v_idx_3215_, v___x_3227_);
v_fst_3229_ = lean_ctor_get(v_val_3228_, 0);
lean_inc(v_fst_3229_);
v_snd_3230_ = lean_ctor_get(v_val_3228_, 1);
lean_inc(v_snd_3230_);
lean_dec_ref(v_val_3228_);
v___x_3231_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_resolve_3203_);
v___x_3232_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___redArg(v_resolve_3203_, v_fst_3229_, v___x_3231_, v_s_3207_);
lean_dec(v_fst_3229_);
v_idx_3206_ = v_snd_3230_;
v_s_3207_ = v___x_3232_;
goto _start;
}
}
}
}
}
static lean_object* _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg___closed__0(void){
_start:
{
lean_object* v___x_3234_; lean_object* v___x_3235_; 
v___x_3234_ = ((lean_object*)(l_Lean_instInhabitedImportedTree___redArg___closed__0));
v___x_3235_ = lean_array_get_size(v___x_3234_);
return v___x_3235_;
}
}
static uint8_t _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg___closed__1(void){
_start:
{
lean_object* v___x_3236_; lean_object* v___x_3237_; uint8_t v___x_3238_; 
v___x_3236_ = lean_unsigned_to_nat(0u);
v___x_3237_ = lean_obj_once(&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg___closed__0, &l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg___closed__0_once, _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg___closed__0);
v___x_3238_ = lean_nat_dec_eq(v___x_3237_, v___x_3236_);
return v___x_3238_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg(lean_object* v_resolve_3239_, lean_object* v_cands_3240_){
_start:
{
lean_object* v___f_3241_; lean_object* v___x_3242_; lean_object* v___x_3243_; lean_object* v___y_3245_; lean_object* v___y_3246_; lean_object* v___y_3247_; lean_object* v___y_3248_; lean_object* v___y_3259_; lean_object* v___y_3260_; lean_object* v___y_3261_; lean_object* v___y_3262_; size_t v_sz_3264_; size_t v___x_3265_; lean_object* v___x_3266_; lean_object* v___y_3268_; uint8_t v___x_3277_; 
v___f_3241_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__1));
v___x_3242_ = lean_unsigned_to_nat(0u);
v___x_3243_ = ((lean_object*)(l_Lean_instInhabitedImportedTree___redArg___closed__0));
v_sz_3264_ = lean_array_size(v_cands_3240_);
v___x_3265_ = ((size_t)0ULL);
v___x_3266_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg(v_cands_3240_, v_sz_3264_, v___x_3265_, v___x_3242_);
v___x_3277_ = lean_uint8_once(&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg___closed__1, &l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg___closed__1_once, _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg___closed__1);
if (v___x_3277_ == 0)
{
lean_object* v___x_3278_; uint8_t v___x_3279_; 
v___x_3278_ = lean_unsigned_to_nat(64u);
v___x_3279_ = lean_nat_dec_lt(v___x_3266_, v___x_3278_);
if (v___x_3279_ == 0)
{
lean_object* v___x_3280_; lean_object* v___x_3281_; lean_object* v___x_3282_; lean_object* v___x_3283_; lean_object* v___x_3284_; lean_object* v___x_3285_; 
v___x_3280_ = lean_unsigned_to_nat(1u);
v___x_3281_ = lean_nat_log2(v___x_3266_);
v___x_3282_ = lean_unsigned_to_nat(3u);
v___x_3283_ = lean_nat_add(v___x_3281_, v___x_3282_);
lean_dec(v___x_3281_);
v___x_3284_ = lean_nat_shiftl(v___x_3280_, v___x_3283_);
lean_dec(v___x_3283_);
v___x_3285_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_childMasks___redArg(v_cands_3240_, v___x_3243_, v___x_3284_);
lean_dec(v___x_3284_);
v___y_3268_ = v___x_3285_;
goto v___jp_3267_;
}
else
{
lean_object* v___x_3286_; 
v___x_3286_ = l_ByteArray_empty;
v___y_3268_ = v___x_3286_;
goto v___jp_3267_;
}
}
else
{
lean_object* v___x_3287_; 
v___x_3287_ = l_ByteArray_empty;
v___y_3268_ = v___x_3287_;
goto v___jp_3267_;
}
v___jp_3244_:
{
size_t v___x_3249_; lean_object* v___x_3250_; uint8_t v___x_3251_; 
v___x_3249_ = lean_usize_of_nat(v___y_3246_);
v___x_3250_ = lean_usize_to_nat(v___x_3249_);
v___x_3251_ = lean_nat_dec_eq(v___x_3250_, v___y_3246_);
lean_dec(v___x_3250_);
if (v___x_3251_ == 0)
{
lean_object* v___x_3252_; lean_object* v___x_3253_; 
v___x_3252_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_3241_, v___y_3246_, v___y_3245_, v___y_3247_, v___y_3248_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_3248_);
lean_dec(v___y_3246_);
v___x_3253_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg(v_resolve_3239_, v_cands_3240_, v___x_3252_, v___x_3242_, v___x_3243_);
lean_dec_ref(v___x_3252_);
return v___x_3253_;
}
else
{
size_t v_lo_3254_; size_t v_hi_3255_; lean_object* v___x_3256_; lean_object* v___x_3257_; 
lean_dec(v___y_3246_);
v_lo_3254_ = lean_usize_of_nat(v___y_3247_);
lean_dec(v___y_3247_);
v_hi_3255_ = lean_usize_of_nat(v___y_3248_);
lean_dec(v___y_3248_);
v___x_3256_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg(v___y_3245_, v_lo_3254_, v_hi_3255_, v_lo_3254_, v_lo_3254_);
v___x_3257_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg(v_resolve_3239_, v_cands_3240_, v___x_3256_, v___x_3242_, v___x_3243_);
lean_dec_ref(v___x_3256_);
return v___x_3257_;
}
}
v___jp_3258_:
{
uint8_t v___x_3263_; 
v___x_3263_ = lean_nat_dec_le(v___y_3262_, v___y_3261_);
if (v___x_3263_ == 0)
{
lean_dec(v___y_3261_);
lean_inc(v___y_3262_);
v___y_3245_ = v___y_3259_;
v___y_3246_ = v___y_3260_;
v___y_3247_ = v___y_3262_;
v___y_3248_ = v___y_3262_;
goto v___jp_3244_;
}
else
{
v___y_3245_ = v___y_3259_;
v___y_3246_ = v___y_3260_;
v___y_3247_ = v___y_3262_;
v___y_3248_ = v___y_3261_;
goto v___jp_3244_;
}
}
v___jp_3267_:
{
lean_object* v___x_3269_; lean_object* v___x_3270_; lean_object* v___x_3271_; uint8_t v___x_3272_; 
v___x_3269_ = lean_mk_empty_array_with_capacity(v___x_3266_);
lean_dec(v___x_3266_);
v___x_3270_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg(v_cands_3240_, v___y_3268_, v_cands_3240_, v_sz_3264_, v___x_3265_, v___x_3269_);
lean_dec_ref(v___y_3268_);
v___x_3271_ = lean_array_get_size(v___x_3270_);
v___x_3272_ = lean_nat_dec_eq(v___x_3271_, v___x_3242_);
if (v___x_3272_ == 0)
{
lean_object* v___x_3273_; lean_object* v___x_3274_; uint8_t v___x_3275_; 
v___x_3273_ = lean_unsigned_to_nat(1u);
v___x_3274_ = lean_nat_sub(v___x_3271_, v___x_3273_);
v___x_3275_ = lean_nat_dec_le(v___x_3242_, v___x_3274_);
if (v___x_3275_ == 0)
{
lean_inc(v___x_3274_);
v___y_3259_ = v___x_3270_;
v___y_3260_ = v___x_3271_;
v___y_3261_ = v___x_3274_;
v___y_3262_ = v___x_3274_;
goto v___jp_3258_;
}
else
{
v___y_3259_ = v___x_3270_;
v___y_3260_ = v___x_3271_;
v___y_3261_ = v___x_3274_;
v___y_3262_ = v___x_3242_;
goto v___jp_3258_;
}
}
else
{
lean_object* v___x_3276_; 
v___x_3276_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg(v_resolve_3239_, v_cands_3240_, v___x_3270_, v___x_3242_, v___x_3243_);
lean_dec_ref(v___x_3270_);
return v___x_3276_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg___lam__0(lean_object* v_resolve_3288_, lean_object* v_cands_3289_, lean_object* v_x_3290_){
_start:
{
lean_object* v___x_3291_; 
v___x_3291_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg(v_resolve_3288_, v_cands_3289_);
return v___x_3291_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg___boxed(lean_object* v_resolve_3292_, lean_object* v_cands_3293_, lean_object* v_sorted_3294_, lean_object* v_idx_3295_, lean_object* v_s_3296_){
_start:
{
lean_object* v_res_3297_; 
v_res_3297_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg(v_resolve_3292_, v_cands_3293_, v_sorted_3294_, v_idx_3295_, v_s_3296_);
lean_dec_ref(v_sorted_3294_);
lean_dec_ref(v_cands_3293_);
return v_res_3297_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___redArg___boxed(lean_object* v_resolve_3298_, lean_object* v_groups_3299_, lean_object* v_k_3300_, lean_object* v_s_3301_){
_start:
{
lean_object* v_res_3302_; 
v_res_3302_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___redArg(v_resolve_3298_, v_groups_3299_, v_k_3300_, v_s_3301_);
lean_dec_ref(v_groups_3299_);
return v_res_3302_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg___boxed(lean_object* v_resolve_3303_, lean_object* v_cands_3304_){
_start:
{
lean_object* v_res_3305_; 
v_res_3305_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg(v_resolve_3303_, v_cands_3304_);
lean_dec_ref(v_cands_3304_);
return v_res_3305_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy(lean_object* v_00_u03b1_3306_, lean_object* v_resolve_3307_, lean_object* v_cands_3308_){
_start:
{
lean_object* v___x_3309_; 
v___x_3309_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg(v_resolve_3307_, v_cands_3308_);
return v___x_3309_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___boxed(lean_object* v_00_u03b1_3310_, lean_object* v_resolve_3311_, lean_object* v_cands_3312_){
_start:
{
lean_object* v_res_3313_; 
v_res_3313_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy(v_00_u03b1_3310_, v_resolve_3311_, v_cands_3312_);
lean_dec_ref(v_cands_3312_);
return v_res_3313_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy(lean_object* v_00_u03b1_3314_, lean_object* v_resolve_3315_, lean_object* v_key_3316_, lean_object* v_cands_3317_){
_start:
{
lean_object* v___x_3318_; 
v___x_3318_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg(v_resolve_3315_, v_key_3316_, v_cands_3317_);
return v___x_3318_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0(lean_object* v_00_u03b1_3319_, lean_object* v_resolve_3320_, lean_object* v_cands_3321_, lean_object* v_sorted_3322_, lean_object* v_idx_3323_, lean_object* v_s_3324_){
_start:
{
lean_object* v___x_3325_; 
v___x_3325_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg(v_resolve_3320_, v_cands_3321_, v_sorted_3322_, v_idx_3323_, v_s_3324_);
return v___x_3325_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___boxed(lean_object* v_00_u03b1_3326_, lean_object* v_resolve_3327_, lean_object* v_cands_3328_, lean_object* v_sorted_3329_, lean_object* v_idx_3330_, lean_object* v_s_3331_){
_start:
{
lean_object* v_res_3332_; 
v_res_3332_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0(v_00_u03b1_3326_, v_resolve_3327_, v_cands_3328_, v_sorted_3329_, v_idx_3330_, v_s_3331_);
lean_dec_ref(v_sorted_3329_);
lean_dec_ref(v_cands_3328_);
return v_res_3332_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0(lean_object* v_00_u03b1_3333_, lean_object* v_resolve_3334_, lean_object* v_cands_3335_, lean_object* v_groups_3336_, lean_object* v_hgroups_3337_, lean_object* v_k_3338_, lean_object* v_s_3339_){
_start:
{
lean_object* v___x_3340_; 
v___x_3340_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___redArg(v_resolve_3334_, v_groups_3336_, v_k_3338_, v_s_3339_);
return v___x_3340_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___boxed(lean_object* v_00_u03b1_3341_, lean_object* v_resolve_3342_, lean_object* v_cands_3343_, lean_object* v_groups_3344_, lean_object* v_hgroups_3345_, lean_object* v_k_3346_, lean_object* v_s_3347_){
_start:
{
lean_object* v_res_3348_; 
v_res_3348_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0(v_00_u03b1_3341_, v_resolve_3342_, v_cands_3343_, v_groups_3344_, v_hgroups_3345_, v_k_3346_, v_s_3347_);
lean_dec_ref(v_groups_3344_);
lean_dec_ref(v_cands_3343_);
return v_res_3348_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_mergeModuleTreesLazy___redArg(lean_object* v_trees_3349_, lean_object* v_resolve_3350_){
_start:
{
lean_object* v___x_3351_; lean_object* v___x_3352_; lean_object* v___x_3353_; lean_object* v___x_3354_; 
v___x_3351_ = lean_box(0);
v___x_3352_ = lean_box(0);
v___x_3353_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg(v_resolve_3350_, v___x_3352_, v_trees_3349_);
v___x_3354_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3354_, 0, v___x_3351_);
lean_ctor_set(v___x_3354_, 1, v___x_3353_);
return v___x_3354_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_mergeModuleTreesLazy(lean_object* v_00_u03b1_3355_, lean_object* v_trees_3356_, lean_object* v_resolve_3357_){
_start:
{
lean_object* v___x_3358_; 
v___x_3358_ = l_Lean_ImportedConsts_mergeModuleTreesLazy___redArg(v_trees_3356_, v_resolve_3357_);
return v___x_3358_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___redArg(lean_object* v_n_3360_, lean_object* v_f_3361_, lean_object* v_a_3362_){
_start:
{
switch(lean_ptr_tag(v_a_3362_))
{
case 0:
{
lean_dec_ref(v_f_3361_);
return v_a_3362_;
}
case 1:
{
lean_object* v_key_3363_; lean_object* v_entry_x3f_3364_; lean_object* v_children_3365_; lean_object* v___x_3366_; lean_object* v___x_3367_; lean_object* v___x_3368_; 
v_key_3363_ = lean_ctor_get(v_a_3362_, 0);
v_entry_x3f_3364_ = lean_ctor_get(v_a_3362_, 1);
v_children_3365_ = lean_ctor_get(v_a_3362_, 2);
v___x_3366_ = lean_obj_once(&l_Lean_instInhabitedImportedTree___closed__0, &l_Lean_instInhabitedImportedTree___closed__0_once, _init_l_Lean_instInhabitedImportedTree___closed__0);
v___x_3367_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___redArg___closed__0));
v___x_3368_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___redArg(v___x_3366_, v_children_3365_, v___x_3367_, v_n_3360_);
if (!lean_is_scalar(v___x_3368_))
{
lean_object* v_val_3369_; lean_object* v___x_3370_; uint8_t v___x_3371_; 
v_val_3369_ = lean_ctor_get(v___x_3368_, 0);
lean_inc(v_val_3369_);
lean_dec_ref_known(v___x_3368_, 1);
v___x_3370_ = lean_array_get_size(v_children_3365_);
v___x_3371_ = lean_nat_dec_lt(v_val_3369_, v___x_3370_);
if (v___x_3371_ == 0)
{
lean_dec(v_val_3369_);
lean_dec_ref(v_f_3361_);
return v_a_3362_;
}
else
{
lean_object* v___x_3373_; uint8_t v_isShared_3374_; uint8_t v_isSharedCheck_3384_; 
lean_inc_ref(v_children_3365_);
lean_inc(v_entry_x3f_3364_);
lean_inc(v_key_3363_);
v_isSharedCheck_3384_ = !lean_is_exclusive(v_a_3362_);
if (v_isSharedCheck_3384_ == 0)
{
lean_object* v_unused_3385_; lean_object* v_unused_3386_; lean_object* v_unused_3387_; 
v_unused_3385_ = lean_ctor_get(v_a_3362_, 2);
lean_dec(v_unused_3385_);
v_unused_3386_ = lean_ctor_get(v_a_3362_, 1);
lean_dec(v_unused_3386_);
v_unused_3387_ = lean_ctor_get(v_a_3362_, 0);
lean_dec(v_unused_3387_);
v___x_3373_ = v_a_3362_;
v_isShared_3374_ = v_isSharedCheck_3384_;
goto v_resetjp_3372_;
}
else
{
lean_dec(v_a_3362_);
v___x_3373_ = lean_box(0);
v_isShared_3374_ = v_isSharedCheck_3384_;
goto v_resetjp_3372_;
}
v_resetjp_3372_:
{
lean_object* v_xs_3375_; lean_object* v_v_3376_; lean_object* v___x_3377_; lean_object* v_xs_x27_3378_; lean_object* v___x_3379_; lean_object* v___x_3380_; lean_object* v___x_3382_; 
v_xs_3375_ = lean_ensure_exclusive_array(v_children_3365_);
v_v_3376_ = lean_array_fget_borrowed(v_xs_3375_, v_val_3369_);
v___x_3377_ = lean_box(0);
v_xs_x27_3378_ = lean_array_fset_exclusive_no_dec(v_xs_3375_, v_val_3369_, v___x_3377_);
v___x_3379_ = lean_apply_1(v_f_3361_, v_v_3376_);
v___x_3380_ = lean_array_fset(v_xs_x27_3378_, v_val_3369_, v___x_3379_);
lean_dec(v_val_3369_);
if (v_isShared_3374_ == 0)
{
lean_ctor_set(v___x_3373_, 2, v___x_3380_);
v___x_3382_ = v___x_3373_;
goto v_reusejp_3381_;
}
else
{
lean_object* v_reuseFailAlloc_3383_; 
v_reuseFailAlloc_3383_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3383_, 0, v_key_3363_);
lean_ctor_set(v_reuseFailAlloc_3383_, 1, v_entry_x3f_3364_);
lean_ctor_set(v_reuseFailAlloc_3383_, 2, v___x_3380_);
v___x_3382_ = v_reuseFailAlloc_3383_;
goto v_reusejp_3381_;
}
v_reusejp_3381_:
{
return v___x_3382_;
}
}
}
}
else
{
lean_dec_ref(v_f_3361_);
return v_a_3362_;
}
}
case 2:
{
lean_object* v_key_3388_; lean_object* v_entry_x3f_3389_; lean_object* v_children_3390_; lean_object* v___x_3392_; uint8_t v_isShared_3393_; uint8_t v_isSharedCheck_3399_; 
v_key_3388_ = lean_ctor_get(v_a_3362_, 0);
v_entry_x3f_3389_ = lean_ctor_get(v_a_3362_, 1);
v_children_3390_ = lean_ctor_get(v_a_3362_, 2);
v_isSharedCheck_3399_ = !lean_is_exclusive(v_a_3362_);
if (v_isSharedCheck_3399_ == 0)
{
v___x_3392_ = v_a_3362_;
v_isShared_3393_ = v_isSharedCheck_3399_;
goto v_resetjp_3391_;
}
else
{
lean_inc(v_children_3390_);
lean_inc(v_entry_x3f_3389_);
lean_inc(v_key_3388_);
lean_dec(v_a_3362_);
v___x_3392_ = lean_box(0);
v_isShared_3393_ = v_isSharedCheck_3399_;
goto v_resetjp_3391_;
}
v_resetjp_3391_:
{
lean_object* v___x_3394_; lean_object* v___x_3396_; 
v___x_3394_ = lean_thunk_get_own(v_children_3390_);
lean_dec_ref(v_children_3390_);
if (v_isShared_3393_ == 0)
{
lean_ctor_set_tag(v___x_3392_, 1);
lean_ctor_set(v___x_3392_, 2, v___x_3394_);
v___x_3396_ = v___x_3392_;
goto v_reusejp_3395_;
}
else
{
lean_object* v_reuseFailAlloc_3398_; 
v_reuseFailAlloc_3398_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3398_, 0, v_key_3388_);
lean_ctor_set(v_reuseFailAlloc_3398_, 1, v_entry_x3f_3389_);
lean_ctor_set(v_reuseFailAlloc_3398_, 2, v___x_3394_);
v___x_3396_ = v_reuseFailAlloc_3398_;
goto v_reusejp_3395_;
}
v_reusejp_3395_:
{
v_a_3362_ = v___x_3396_;
goto _start;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___redArg___boxed(lean_object* v_n_3400_, lean_object* v_f_3401_, lean_object* v_a_3402_){
_start:
{
lean_object* v_res_3403_; 
v_res_3403_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___redArg(v_n_3400_, v_f_3401_, v_a_3402_);
lean_dec(v_n_3400_);
return v_res_3403_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild(lean_object* v_00_u03b1_3404_, lean_object* v_n_3405_, lean_object* v_f_3406_, lean_object* v_a_3407_){
_start:
{
lean_object* v___x_3408_; 
v___x_3408_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___redArg(v_n_3405_, v_f_3406_, v_a_3407_);
return v___x_3408_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___boxed(lean_object* v_00_u03b1_3409_, lean_object* v_n_3410_, lean_object* v_f_3411_, lean_object* v_a_3412_){
_start:
{
lean_object* v_res_3413_; 
v_res_3413_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild(v_00_u03b1_3409_, v_n_3410_, v_f_3411_, v_a_3412_);
lean_dec(v_n_3410_);
return v_res_3413_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt___redArg(lean_object* v_t_3414_, lean_object* v_n_3415_, lean_object* v_f_3416_){
_start:
{
if (lean_obj_tag(v_n_3415_) == 0)
{
lean_object* v___x_3417_; 
v___x_3417_ = lean_apply_1(v_f_3416_, v_t_3414_);
return v___x_3417_;
}
else
{
lean_object* v_pre_3418_; lean_object* v___x_3419_; 
v_pre_3418_ = lean_ctor_get(v_n_3415_, 0);
lean_inc(v_pre_3418_);
v___x_3419_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___boxed), 4, 3);
lean_closure_set(v___x_3419_, 0, lean_box(0));
lean_closure_set(v___x_3419_, 1, v_n_3415_);
lean_closure_set(v___x_3419_, 2, v_f_3416_);
v_n_3415_ = v_pre_3418_;
v_f_3416_ = v___x_3419_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt(lean_object* v_00_u03b1_3421_, lean_object* v_t_3422_, lean_object* v_n_3423_, lean_object* v_f_3424_){
_start:
{
lean_object* v___x_3425_; 
v___x_3425_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt___redArg(v_t_3422_, v_n_3423_, v_f_3424_);
return v___x_3425_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__2(lean_object* v___f_3426_, lean_object* v_____x_3427_){
_start:
{
lean_object* v___x_3428_; lean_object* v___x_3429_; 
v___x_3428_ = lean_box(0);
v___x_3429_ = lean_apply_2(v___f_3426_, v___x_3428_, v_____x_3427_);
return v___x_3429_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4(lean_object* v_toApplicative_3430_, lean_object* v_children_3431_, lean_object* v_inst_3432_, lean_object* v___f_3433_, lean_object* v_____r_3434_, lean_object* v_s_3435_){
_start:
{
lean_object* v_toPure_3436_; lean_object* v___x_3437_; lean_object* v___x_3438_; lean_object* v___x_3439_; uint8_t v___x_3440_; 
v_toPure_3436_ = lean_ctor_get(v_toApplicative_3430_, 1);
lean_inc(v_toPure_3436_);
lean_dec_ref(v_toApplicative_3430_);
v___x_3437_ = lean_thunk_get_own(v_children_3431_);
v___x_3438_ = lean_unsigned_to_nat(0u);
v___x_3439_ = lean_array_get_size(v___x_3437_);
v___x_3440_ = lean_nat_dec_lt(v___x_3438_, v___x_3439_);
if (v___x_3440_ == 0)
{
lean_object* v___x_3441_; 
lean_dec(v___x_3437_);
lean_dec(v___f_3433_);
lean_dec_ref(v_inst_3432_);
v___x_3441_ = lean_apply_2(v_toPure_3436_, lean_box(0), v_s_3435_);
return v___x_3441_;
}
else
{
size_t v___x_3442_; size_t v___x_3443_; lean_object* v___x_3444_; 
lean_dec(v_toPure_3436_);
v___x_3442_ = ((size_t)0ULL);
v___x_3443_ = lean_usize_of_nat(v___x_3439_);
v___x_3444_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_3432_, v___f_3433_, v___x_3437_, v___x_3442_, v___x_3443_, v_s_3435_);
return v___x_3444_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4___boxed(lean_object* v_toApplicative_3445_, lean_object* v_children_3446_, lean_object* v_inst_3447_, lean_object* v___f_3448_, lean_object* v_____r_3449_, lean_object* v_s_3450_){
_start:
{
lean_object* v_res_3451_; 
v_res_3451_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4(v_toApplicative_3445_, v_children_3446_, v_inst_3447_, v___f_3448_, v_____r_3449_, v_s_3450_);
lean_dec_ref(v_children_3446_);
return v_res_3451_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__1(lean_object* v_toApplicative_3452_, lean_object* v_children_3453_, lean_object* v_inst_3454_, lean_object* v___f_3455_, lean_object* v_____r_3456_, lean_object* v_s_3457_){
_start:
{
lean_object* v_toPure_3458_; lean_object* v___x_3459_; lean_object* v___x_3460_; uint8_t v___x_3461_; 
v_toPure_3458_ = lean_ctor_get(v_toApplicative_3452_, 1);
lean_inc(v_toPure_3458_);
lean_dec_ref(v_toApplicative_3452_);
v___x_3459_ = lean_unsigned_to_nat(0u);
v___x_3460_ = lean_array_get_size(v_children_3453_);
v___x_3461_ = lean_nat_dec_lt(v___x_3459_, v___x_3460_);
if (v___x_3461_ == 0)
{
lean_object* v___x_3462_; 
lean_dec(v___f_3455_);
lean_dec_ref(v_inst_3454_);
lean_dec_ref(v_children_3453_);
v___x_3462_ = lean_apply_2(v_toPure_3458_, lean_box(0), v_s_3457_);
return v___x_3462_;
}
else
{
size_t v___x_3463_; size_t v___x_3464_; lean_object* v___x_3465_; 
lean_dec(v_toPure_3458_);
v___x_3463_ = ((size_t)0ULL);
v___x_3464_ = lean_usize_of_nat(v___x_3460_);
v___x_3465_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_3454_, v___f_3455_, v_children_3453_, v___x_3463_, v___x_3464_, v_s_3457_);
return v___x_3465_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg(lean_object* v_inst_3466_, lean_object* v_t_3467_, lean_object* v_f_3468_, lean_object* v_init_3469_){
_start:
{
switch(lean_ptr_tag(v_t_3467_))
{
case 0:
{
lean_object* v_tree_3470_; lean_object* v___x_3471_; 
v_tree_3470_ = lean_ctor_get(v_t_3467_, 1);
lean_inc_ref(v_tree_3470_);
lean_dec_ref_known(v_t_3467_, 2);
v___x_3471_ = l_Lean_ConstTrie_foldlM___redArg(v_inst_3466_, v_tree_3470_, v_f_3468_, v_init_3469_);
return v___x_3471_;
}
case 1:
{
lean_object* v_toApplicative_3472_; lean_object* v_toBind_3473_; lean_object* v_key_3474_; lean_object* v_entry_x3f_3475_; lean_object* v_children_3476_; lean_object* v___f_3477_; lean_object* v___f_3478_; 
v_toApplicative_3472_ = lean_ctor_get(v_inst_3466_, 0);
lean_inc_ref_n(v_toApplicative_3472_, 2);
v_toBind_3473_ = lean_ctor_get(v_inst_3466_, 1);
v_key_3474_ = lean_ctor_get(v_t_3467_, 0);
lean_inc(v_key_3474_);
v_entry_x3f_3475_ = lean_ctor_get(v_t_3467_, 1);
lean_inc(v_entry_x3f_3475_);
v_children_3476_ = lean_ctor_get(v_t_3467_, 2);
lean_inc_ref_n(v_children_3476_, 2);
lean_dec_ref_known(v_t_3467_, 3);
lean_inc(v_f_3468_);
lean_inc_ref_n(v_inst_3466_, 2);
v___f_3477_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__0), 4, 2);
lean_closure_set(v___f_3477_, 0, v_inst_3466_);
lean_closure_set(v___f_3477_, 1, v_f_3468_);
lean_inc_ref(v___f_3477_);
v___f_3478_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__1), 6, 4);
lean_closure_set(v___f_3478_, 0, v_toApplicative_3472_);
lean_closure_set(v___f_3478_, 1, v_children_3476_);
lean_closure_set(v___f_3478_, 2, v_inst_3466_);
lean_closure_set(v___f_3478_, 3, v___f_3477_);
if (lean_obj_tag(v_entry_x3f_3475_) == 1)
{
lean_object* v_val_3479_; lean_object* v_fst_3480_; lean_object* v___f_3481_; lean_object* v___x_3482_; lean_object* v___x_3483_; 
lean_inc(v_toBind_3473_);
lean_dec_ref(v___f_3477_);
lean_dec_ref(v_children_3476_);
lean_dec_ref(v_toApplicative_3472_);
lean_dec_ref(v_inst_3466_);
v_val_3479_ = lean_ctor_get(v_entry_x3f_3475_, 0);
lean_inc(v_val_3479_);
lean_dec_ref_known(v_entry_x3f_3475_, 1);
v_fst_3480_ = lean_ctor_get(v_val_3479_, 0);
lean_inc(v_fst_3480_);
lean_dec(v_val_3479_);
v___f_3481_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__2), 2, 1);
lean_closure_set(v___f_3481_, 0, v___f_3478_);
v___x_3482_ = lean_apply_3(v_f_3468_, v_init_3469_, v_key_3474_, v_fst_3480_);
v___x_3483_ = lean_apply_4(v_toBind_3473_, lean_box(0), lean_box(0), v___x_3482_, v___f_3481_);
return v___x_3483_;
}
else
{
lean_object* v___x_3484_; lean_object* v___x_3485_; 
lean_dec_ref(v___f_3478_);
lean_dec(v_entry_x3f_3475_);
lean_dec(v_key_3474_);
lean_dec(v_f_3468_);
v___x_3484_ = lean_box(0);
v___x_3485_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__1(v_toApplicative_3472_, v_children_3476_, v_inst_3466_, v___f_3477_, v___x_3484_, v_init_3469_);
return v___x_3485_;
}
}
case 2:
{
lean_object* v_toApplicative_3486_; lean_object* v_toBind_3487_; lean_object* v_key_3488_; lean_object* v_entry_x3f_3489_; lean_object* v_children_3490_; lean_object* v___f_3491_; lean_object* v___f_3492_; 
v_toApplicative_3486_ = lean_ctor_get(v_inst_3466_, 0);
lean_inc_ref_n(v_toApplicative_3486_, 2);
v_toBind_3487_ = lean_ctor_get(v_inst_3466_, 1);
v_key_3488_ = lean_ctor_get(v_t_3467_, 0);
lean_inc(v_key_3488_);
v_entry_x3f_3489_ = lean_ctor_get(v_t_3467_, 1);
lean_inc(v_entry_x3f_3489_);
v_children_3490_ = lean_ctor_get(v_t_3467_, 2);
lean_inc_ref_n(v_children_3490_, 2);
lean_dec_ref_known(v_t_3467_, 3);
lean_inc(v_f_3468_);
lean_inc_ref_n(v_inst_3466_, 2);
v___f_3491_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__0), 4, 2);
lean_closure_set(v___f_3491_, 0, v_inst_3466_);
lean_closure_set(v___f_3491_, 1, v_f_3468_);
lean_inc_ref(v___f_3491_);
v___f_3492_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4___boxed), 6, 4);
lean_closure_set(v___f_3492_, 0, v_toApplicative_3486_);
lean_closure_set(v___f_3492_, 1, v_children_3490_);
lean_closure_set(v___f_3492_, 2, v_inst_3466_);
lean_closure_set(v___f_3492_, 3, v___f_3491_);
if (lean_obj_tag(v_entry_x3f_3489_) == 1)
{
lean_object* v_val_3493_; lean_object* v_fst_3494_; lean_object* v___f_3495_; lean_object* v___x_3496_; lean_object* v___x_3497_; 
lean_inc(v_toBind_3487_);
lean_dec_ref(v___f_3491_);
lean_dec_ref(v_children_3490_);
lean_dec_ref(v_toApplicative_3486_);
lean_dec_ref(v_inst_3466_);
v_val_3493_ = lean_ctor_get(v_entry_x3f_3489_, 0);
lean_inc(v_val_3493_);
lean_dec_ref_known(v_entry_x3f_3489_, 1);
v_fst_3494_ = lean_ctor_get(v_val_3493_, 0);
lean_inc(v_fst_3494_);
lean_dec(v_val_3493_);
v___f_3495_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__2), 2, 1);
lean_closure_set(v___f_3495_, 0, v___f_3492_);
v___x_3496_ = lean_apply_3(v_f_3468_, v_init_3469_, v_key_3488_, v_fst_3494_);
v___x_3497_ = lean_apply_4(v_toBind_3487_, lean_box(0), lean_box(0), v___x_3496_, v___f_3495_);
return v___x_3497_;
}
else
{
lean_object* v___x_3498_; lean_object* v___x_3499_; 
lean_dec_ref(v___f_3492_);
lean_dec(v_entry_x3f_3489_);
lean_dec(v_key_3488_);
lean_dec(v_f_3468_);
v___x_3498_ = lean_box(0);
v___x_3499_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4(v_toApplicative_3486_, v_children_3490_, v_inst_3466_, v___f_3491_, v___x_3498_, v_init_3469_);
lean_dec_ref(v_children_3490_);
return v___x_3499_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__0(lean_object* v_inst_3500_, lean_object* v_f_3501_, lean_object* v_s_3502_, lean_object* v_c_3503_){
_start:
{
lean_object* v___x_3504_; 
v___x_3504_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg(v_inst_3500_, v_c_3503_, v_f_3501_, v_s_3502_);
return v___x_3504_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM(lean_object* v_m_3505_, lean_object* v_00_u03b1_3506_, lean_object* v_00_u03c3_3507_, lean_object* v_inst_3508_, lean_object* v_t_3509_, lean_object* v_f_3510_, lean_object* v_init_3511_){
_start:
{
lean_object* v___x_3512_; 
v___x_3512_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg(v_inst_3508_, v_t_3509_, v_f_3510_, v_init_3511_);
return v___x_3512_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg___lam__0(lean_object* v_modIdx_3513_, lean_object* v_f_3514_, lean_object* v_s_3515_, lean_object* v_n_3516_, lean_object* v_v_3517_){
_start:
{
lean_object* v___x_3518_; lean_object* v___x_3519_; 
v___x_3518_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3518_, 0, v_v_3517_);
lean_ctor_set(v___x_3518_, 1, v_modIdx_3513_);
v___x_3519_ = lean_apply_3(v_f_3514_, v_s_3515_, v_n_3516_, v___x_3518_);
return v___x_3519_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg(lean_object* v_inst_3520_, lean_object* v_t_3521_, lean_object* v_f_3522_, lean_object* v_init_3523_){
_start:
{
switch(lean_ptr_tag(v_t_3521_))
{
case 0:
{
lean_object* v_modIdx_3524_; lean_object* v_tree_3525_; lean_object* v___f_3526_; lean_object* v___x_3527_; 
v_modIdx_3524_ = lean_ctor_get(v_t_3521_, 0);
lean_inc(v_modIdx_3524_);
v_tree_3525_ = lean_ctor_get(v_t_3521_, 1);
lean_inc_ref(v_tree_3525_);
lean_dec_ref_known(v_t_3521_, 2);
v___f_3526_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg___lam__0), 5, 2);
lean_closure_set(v___f_3526_, 0, v_modIdx_3524_);
lean_closure_set(v___f_3526_, 1, v_f_3522_);
v___x_3527_ = l_Lean_ConstTrie_foldlM___redArg(v_inst_3520_, v_tree_3525_, v___f_3526_, v_init_3523_);
return v___x_3527_;
}
case 1:
{
lean_object* v_toApplicative_3528_; lean_object* v_toBind_3529_; lean_object* v_key_3530_; lean_object* v_entry_x3f_3531_; lean_object* v_children_3532_; lean_object* v___f_3533_; lean_object* v___f_3534_; 
v_toApplicative_3528_ = lean_ctor_get(v_inst_3520_, 0);
lean_inc_ref_n(v_toApplicative_3528_, 2);
v_toBind_3529_ = lean_ctor_get(v_inst_3520_, 1);
v_key_3530_ = lean_ctor_get(v_t_3521_, 0);
lean_inc(v_key_3530_);
v_entry_x3f_3531_ = lean_ctor_get(v_t_3521_, 1);
lean_inc(v_entry_x3f_3531_);
v_children_3532_ = lean_ctor_get(v_t_3521_, 2);
lean_inc_ref_n(v_children_3532_, 2);
lean_dec_ref_known(v_t_3521_, 3);
lean_inc(v_f_3522_);
lean_inc_ref_n(v_inst_3520_, 2);
v___f_3533_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg___lam__1), 4, 2);
lean_closure_set(v___f_3533_, 0, v_inst_3520_);
lean_closure_set(v___f_3533_, 1, v_f_3522_);
lean_inc_ref(v___f_3533_);
v___f_3534_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__1), 6, 4);
lean_closure_set(v___f_3534_, 0, v_toApplicative_3528_);
lean_closure_set(v___f_3534_, 1, v_children_3532_);
lean_closure_set(v___f_3534_, 2, v_inst_3520_);
lean_closure_set(v___f_3534_, 3, v___f_3533_);
if (lean_obj_tag(v_entry_x3f_3531_) == 1)
{
lean_object* v_val_3535_; lean_object* v___f_3536_; lean_object* v___x_3537_; lean_object* v___x_3538_; 
lean_inc(v_toBind_3529_);
lean_dec_ref(v___f_3533_);
lean_dec_ref(v_children_3532_);
lean_dec_ref(v_toApplicative_3528_);
lean_dec_ref(v_inst_3520_);
v_val_3535_ = lean_ctor_get(v_entry_x3f_3531_, 0);
lean_inc(v_val_3535_);
lean_dec_ref_known(v_entry_x3f_3531_, 1);
v___f_3536_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__2), 2, 1);
lean_closure_set(v___f_3536_, 0, v___f_3534_);
v___x_3537_ = lean_apply_3(v_f_3522_, v_init_3523_, v_key_3530_, v_val_3535_);
v___x_3538_ = lean_apply_4(v_toBind_3529_, lean_box(0), lean_box(0), v___x_3537_, v___f_3536_);
return v___x_3538_;
}
else
{
lean_object* v___x_3539_; lean_object* v___x_3540_; 
lean_dec_ref(v___f_3534_);
lean_dec(v_entry_x3f_3531_);
lean_dec(v_key_3530_);
lean_dec(v_f_3522_);
v___x_3539_ = lean_box(0);
v___x_3540_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__1(v_toApplicative_3528_, v_children_3532_, v_inst_3520_, v___f_3533_, v___x_3539_, v_init_3523_);
return v___x_3540_;
}
}
case 2:
{
lean_object* v_toApplicative_3541_; lean_object* v_toBind_3542_; lean_object* v_key_3543_; lean_object* v_entry_x3f_3544_; lean_object* v_children_3545_; lean_object* v___f_3546_; lean_object* v___f_3547_; 
v_toApplicative_3541_ = lean_ctor_get(v_inst_3520_, 0);
lean_inc_ref_n(v_toApplicative_3541_, 2);
v_toBind_3542_ = lean_ctor_get(v_inst_3520_, 1);
v_key_3543_ = lean_ctor_get(v_t_3521_, 0);
lean_inc(v_key_3543_);
v_entry_x3f_3544_ = lean_ctor_get(v_t_3521_, 1);
lean_inc(v_entry_x3f_3544_);
v_children_3545_ = lean_ctor_get(v_t_3521_, 2);
lean_inc_ref_n(v_children_3545_, 2);
lean_dec_ref_known(v_t_3521_, 3);
lean_inc(v_f_3522_);
lean_inc_ref_n(v_inst_3520_, 2);
v___f_3546_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg___lam__1), 4, 2);
lean_closure_set(v___f_3546_, 0, v_inst_3520_);
lean_closure_set(v___f_3546_, 1, v_f_3522_);
lean_inc_ref(v___f_3546_);
v___f_3547_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4___boxed), 6, 4);
lean_closure_set(v___f_3547_, 0, v_toApplicative_3541_);
lean_closure_set(v___f_3547_, 1, v_children_3545_);
lean_closure_set(v___f_3547_, 2, v_inst_3520_);
lean_closure_set(v___f_3547_, 3, v___f_3546_);
if (lean_obj_tag(v_entry_x3f_3544_) == 1)
{
lean_object* v_val_3548_; lean_object* v___f_3549_; lean_object* v___x_3550_; lean_object* v___x_3551_; 
lean_inc(v_toBind_3542_);
lean_dec_ref(v___f_3546_);
lean_dec_ref(v_children_3545_);
lean_dec_ref(v_toApplicative_3541_);
lean_dec_ref(v_inst_3520_);
v_val_3548_ = lean_ctor_get(v_entry_x3f_3544_, 0);
lean_inc(v_val_3548_);
lean_dec_ref_known(v_entry_x3f_3544_, 1);
v___f_3549_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__2), 2, 1);
lean_closure_set(v___f_3549_, 0, v___f_3547_);
v___x_3550_ = lean_apply_3(v_f_3522_, v_init_3523_, v_key_3543_, v_val_3548_);
v___x_3551_ = lean_apply_4(v_toBind_3542_, lean_box(0), lean_box(0), v___x_3550_, v___f_3549_);
return v___x_3551_;
}
else
{
lean_object* v___x_3552_; lean_object* v___x_3553_; 
lean_dec_ref(v___f_3547_);
lean_dec(v_entry_x3f_3544_);
lean_dec(v_key_3543_);
lean_dec(v_f_3522_);
v___x_3552_ = lean_box(0);
v___x_3553_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4(v_toApplicative_3541_, v_children_3545_, v_inst_3520_, v___f_3546_, v___x_3552_, v_init_3523_);
lean_dec_ref(v_children_3545_);
return v___x_3553_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg___lam__1(lean_object* v_inst_3554_, lean_object* v_f_3555_, lean_object* v_s_3556_, lean_object* v_c_3557_){
_start:
{
lean_object* v___x_3558_; 
v___x_3558_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg(v_inst_3554_, v_c_3557_, v_f_3555_, v_s_3556_);
return v___x_3558_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM(lean_object* v_m_3559_, lean_object* v_00_u03b1_3560_, lean_object* v_00_u03c3_3561_, lean_object* v_inst_3562_, lean_object* v_t_3563_, lean_object* v_f_3564_, lean_object* v_init_3565_){
_start:
{
lean_object* v___x_3566_; 
v___x_3566_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg(v_inst_3562_, v_t_3563_, v_f_3564_, v_init_3565_);
return v___x_3566_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_modifyAt___redArg(lean_object* v_t_3567_, lean_object* v_n_3568_, lean_object* v_f_3569_){
_start:
{
lean_object* v_tree_3570_; lean_object* v___x_3572_; uint8_t v_isShared_3573_; uint8_t v_isSharedCheck_3579_; 
v_tree_3570_ = lean_ctor_get(v_t_3567_, 1);
v_isSharedCheck_3579_ = !lean_is_exclusive(v_t_3567_);
if (v_isSharedCheck_3579_ == 0)
{
lean_object* v_unused_3580_; 
v_unused_3580_ = lean_ctor_get(v_t_3567_, 0);
lean_dec(v_unused_3580_);
v___x_3572_ = v_t_3567_;
v_isShared_3573_ = v_isSharedCheck_3579_;
goto v_resetjp_3571_;
}
else
{
lean_inc(v_tree_3570_);
lean_dec(v_t_3567_);
v___x_3572_ = lean_box(0);
v_isShared_3573_ = v_isSharedCheck_3579_;
goto v_resetjp_3571_;
}
v_resetjp_3571_:
{
lean_object* v___x_3574_; lean_object* v___x_3575_; lean_object* v___x_3577_; 
v___x_3574_ = lean_box(0);
v___x_3575_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt___redArg(v_tree_3570_, v_n_3568_, v_f_3569_);
if (v_isShared_3573_ == 0)
{
lean_ctor_set(v___x_3572_, 1, v___x_3575_);
lean_ctor_set(v___x_3572_, 0, v___x_3574_);
v___x_3577_ = v___x_3572_;
goto v_reusejp_3576_;
}
else
{
lean_object* v_reuseFailAlloc_3578_; 
v_reuseFailAlloc_3578_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3578_, 0, v___x_3574_);
lean_ctor_set(v_reuseFailAlloc_3578_, 1, v___x_3575_);
v___x_3577_ = v_reuseFailAlloc_3578_;
goto v_reusejp_3576_;
}
v_reusejp_3576_:
{
return v___x_3577_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_modifyAt(lean_object* v_00_u03b1_3581_, lean_object* v_t_3582_, lean_object* v_n_3583_, lean_object* v_f_3584_){
_start:
{
lean_object* v___x_3585_; 
v___x_3585_ = l_Lean_ImportedConsts_modifyAt___redArg(v_t_3582_, v_n_3583_, v_f_3584_);
return v___x_3585_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___redArg(lean_object* v_inst_3586_, lean_object* v_t_3587_, lean_object* v_f_3588_, lean_object* v_init_3589_){
_start:
{
lean_object* v_tree_3590_; lean_object* v___x_3591_; 
v_tree_3590_ = lean_ctor_get(v_t_3587_, 1);
lean_inc_ref(v_tree_3590_);
lean_dec_ref(v_t_3587_);
v___x_3591_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg(v_inst_3586_, v_tree_3590_, v_f_3588_, v_init_3589_);
return v___x_3591_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM(lean_object* v_m_3592_, lean_object* v_00_u03b1_3593_, lean_object* v_00_u03c3_3594_, lean_object* v_inst_3595_, lean_object* v_t_3596_, lean_object* v_f_3597_, lean_object* v_init_3598_){
_start:
{
lean_object* v___x_3599_; 
v___x_3599_ = l_Lean_ImportedConsts_foldlM___redArg(v_inst_3595_, v_t_3596_, v_f_3597_, v_init_3598_);
return v___x_3599_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___redArg(lean_object* v_t_3600_, lean_object* v_f_3601_, lean_object* v_init_3602_){
_start:
{
switch(lean_ptr_tag(v_t_3600_))
{
case 0:
{
lean_object* v_key_3603_; lean_object* v_val_3604_; lean_object* v___x_3605_; 
v_key_3603_ = lean_ctor_get(v_t_3600_, 0);
lean_inc(v_key_3603_);
v_val_3604_ = lean_ctor_get(v_t_3600_, 1);
lean_inc(v_val_3604_);
lean_dec_ref_known(v_t_3600_, 2);
v___x_3605_ = lean_apply_3(v_f_3601_, v_init_3602_, v_key_3603_, v_val_3604_);
return v___x_3605_;
}
case 1:
{
lean_object* v_children_3606_; lean_object* v___x_3607_; lean_object* v___x_3608_; uint8_t v___x_3609_; 
v_children_3606_ = lean_ctor_get(v_t_3600_, 1);
lean_inc_ref(v_children_3606_);
lean_dec_ref_known(v_t_3600_, 2);
v___x_3607_ = lean_unsigned_to_nat(0u);
v___x_3608_ = lean_array_get_size(v_children_3606_);
v___x_3609_ = lean_nat_dec_lt(v___x_3607_, v___x_3608_);
if (v___x_3609_ == 0)
{
lean_dec_ref(v_children_3606_);
lean_dec(v_f_3601_);
return v_init_3602_;
}
else
{
size_t v___x_3610_; size_t v___x_3611_; lean_object* v___x_3612_; 
v___x_3610_ = ((size_t)0ULL);
v___x_3611_ = lean_usize_of_nat(v___x_3608_);
v___x_3612_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg(v_f_3601_, v_children_3606_, v___x_3610_, v___x_3611_, v_init_3602_);
lean_dec_ref(v_children_3606_);
return v___x_3612_;
}
}
case 2:
{
lean_object* v_key_3613_; lean_object* v_val_3614_; lean_object* v_children_3615_; lean_object* v___x_3616_; lean_object* v___x_3617_; lean_object* v___x_3618_; uint8_t v___x_3619_; 
v_key_3613_ = lean_ctor_get(v_t_3600_, 0);
lean_inc(v_key_3613_);
v_val_3614_ = lean_ctor_get(v_t_3600_, 1);
lean_inc(v_val_3614_);
v_children_3615_ = lean_ctor_get(v_t_3600_, 2);
lean_inc_ref(v_children_3615_);
lean_dec_ref_known(v_t_3600_, 3);
lean_inc(v_f_3601_);
v___x_3616_ = lean_apply_3(v_f_3601_, v_init_3602_, v_key_3613_, v_val_3614_);
v___x_3617_ = lean_unsigned_to_nat(0u);
v___x_3618_ = lean_array_get_size(v_children_3615_);
v___x_3619_ = lean_nat_dec_lt(v___x_3617_, v___x_3618_);
if (v___x_3619_ == 0)
{
lean_dec_ref(v_children_3615_);
lean_dec(v_f_3601_);
return v___x_3616_;
}
else
{
size_t v___x_3620_; size_t v___x_3621_; lean_object* v___x_3622_; 
v___x_3620_ = ((size_t)0ULL);
v___x_3621_ = lean_usize_of_nat(v___x_3618_);
v___x_3622_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg(v_f_3601_, v_children_3615_, v___x_3620_, v___x_3621_, v___x_3616_);
lean_dec_ref(v_children_3615_);
return v___x_3622_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_f_3623_, lean_object* v_as_3624_, size_t v_i_3625_, size_t v_stop_3626_, lean_object* v_b_3627_){
_start:
{
uint8_t v___x_3628_; 
v___x_3628_ = lean_usize_dec_eq(v_i_3625_, v_stop_3626_);
if (v___x_3628_ == 0)
{
lean_object* v___x_3629_; lean_object* v___x_3630_; size_t v___x_3631_; size_t v___x_3632_; 
v___x_3629_ = lean_array_uget_borrowed(v_as_3624_, v_i_3625_);
lean_inc(v_f_3623_);
lean_inc(v___x_3629_);
v___x_3630_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___redArg(v___x_3629_, v_f_3623_, v_b_3627_);
v___x_3631_ = ((size_t)1ULL);
v___x_3632_ = lean_usize_add(v_i_3625_, v___x_3631_);
v_i_3625_ = v___x_3632_;
v_b_3627_ = v___x_3630_;
goto _start;
}
else
{
lean_dec(v_f_3623_);
return v_b_3627_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_f_3634_, lean_object* v_as_3635_, lean_object* v_i_3636_, lean_object* v_stop_3637_, lean_object* v_b_3638_){
_start:
{
size_t v_i_boxed_3639_; size_t v_stop_boxed_3640_; lean_object* v_res_3641_; 
v_i_boxed_3639_ = lean_unbox_usize(v_i_3636_);
lean_dec(v_i_3636_);
v_stop_boxed_3640_ = lean_unbox_usize(v_stop_3637_);
lean_dec(v_stop_3637_);
v_res_3641_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg(v_f_3634_, v_as_3635_, v_i_boxed_3639_, v_stop_boxed_3640_, v_b_3638_);
lean_dec_ref(v_as_3635_);
return v_res_3641_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___redArg(lean_object* v_t_3642_, lean_object* v_f_3643_, lean_object* v_init_3644_){
_start:
{
switch(lean_ptr_tag(v_t_3642_))
{
case 0:
{
lean_object* v_tree_3645_; lean_object* v___x_3646_; 
v_tree_3645_ = lean_ctor_get(v_t_3642_, 1);
lean_inc_ref(v_tree_3645_);
lean_dec_ref_known(v_t_3642_, 2);
v___x_3646_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___redArg(v_tree_3645_, v_f_3643_, v_init_3644_);
return v___x_3646_;
}
case 1:
{
lean_object* v_key_3647_; lean_object* v_entry_x3f_3648_; lean_object* v_children_3649_; lean_object* v_s_3651_; 
v_key_3647_ = lean_ctor_get(v_t_3642_, 0);
lean_inc(v_key_3647_);
v_entry_x3f_3648_ = lean_ctor_get(v_t_3642_, 1);
lean_inc(v_entry_x3f_3648_);
v_children_3649_ = lean_ctor_get(v_t_3642_, 2);
lean_inc_ref(v_children_3649_);
lean_dec_ref_known(v_t_3642_, 3);
if (lean_obj_tag(v_entry_x3f_3648_) == 1)
{
lean_object* v_val_3658_; lean_object* v_fst_3659_; lean_object* v___x_3660_; 
v_val_3658_ = lean_ctor_get(v_entry_x3f_3648_, 0);
lean_inc(v_val_3658_);
lean_dec_ref_known(v_entry_x3f_3648_, 1);
v_fst_3659_ = lean_ctor_get(v_val_3658_, 0);
lean_inc(v_fst_3659_);
lean_dec(v_val_3658_);
lean_inc(v_f_3643_);
v___x_3660_ = lean_apply_3(v_f_3643_, v_init_3644_, v_key_3647_, v_fst_3659_);
v_s_3651_ = v___x_3660_;
goto v___jp_3650_;
}
else
{
lean_dec(v_entry_x3f_3648_);
lean_dec(v_key_3647_);
v_s_3651_ = v_init_3644_;
goto v___jp_3650_;
}
v___jp_3650_:
{
lean_object* v___x_3652_; lean_object* v___x_3653_; uint8_t v___x_3654_; 
v___x_3652_ = lean_unsigned_to_nat(0u);
v___x_3653_ = lean_array_get_size(v_children_3649_);
v___x_3654_ = lean_nat_dec_lt(v___x_3652_, v___x_3653_);
if (v___x_3654_ == 0)
{
lean_dec_ref(v_children_3649_);
lean_dec(v_f_3643_);
return v_s_3651_;
}
else
{
size_t v___x_3655_; size_t v___x_3656_; lean_object* v___x_3657_; 
v___x_3655_ = ((size_t)0ULL);
v___x_3656_ = lean_usize_of_nat(v___x_3653_);
v___x_3657_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg(v_f_3643_, v_children_3649_, v___x_3655_, v___x_3656_, v_s_3651_);
lean_dec_ref(v_children_3649_);
return v___x_3657_;
}
}
}
case 2:
{
lean_object* v_key_3661_; lean_object* v_entry_x3f_3662_; lean_object* v_children_3663_; lean_object* v_s_3665_; 
v_key_3661_ = lean_ctor_get(v_t_3642_, 0);
lean_inc(v_key_3661_);
v_entry_x3f_3662_ = lean_ctor_get(v_t_3642_, 1);
lean_inc(v_entry_x3f_3662_);
v_children_3663_ = lean_ctor_get(v_t_3642_, 2);
lean_inc_ref(v_children_3663_);
lean_dec_ref_known(v_t_3642_, 3);
if (lean_obj_tag(v_entry_x3f_3662_) == 1)
{
lean_object* v_val_3673_; lean_object* v_fst_3674_; lean_object* v___x_3675_; 
v_val_3673_ = lean_ctor_get(v_entry_x3f_3662_, 0);
lean_inc(v_val_3673_);
lean_dec_ref_known(v_entry_x3f_3662_, 1);
v_fst_3674_ = lean_ctor_get(v_val_3673_, 0);
lean_inc(v_fst_3674_);
lean_dec(v_val_3673_);
lean_inc(v_f_3643_);
v___x_3675_ = lean_apply_3(v_f_3643_, v_init_3644_, v_key_3661_, v_fst_3674_);
v_s_3665_ = v___x_3675_;
goto v___jp_3664_;
}
else
{
lean_dec(v_entry_x3f_3662_);
lean_dec(v_key_3661_);
v_s_3665_ = v_init_3644_;
goto v___jp_3664_;
}
v___jp_3664_:
{
lean_object* v___x_3666_; lean_object* v___x_3667_; lean_object* v___x_3668_; uint8_t v___x_3669_; 
v___x_3666_ = lean_thunk_get_own(v_children_3663_);
lean_dec_ref(v_children_3663_);
v___x_3667_ = lean_unsigned_to_nat(0u);
v___x_3668_ = lean_array_get_size(v___x_3666_);
v___x_3669_ = lean_nat_dec_lt(v___x_3667_, v___x_3668_);
if (v___x_3669_ == 0)
{
lean_dec(v___x_3666_);
lean_dec(v_f_3643_);
return v_s_3665_;
}
else
{
size_t v___x_3670_; size_t v___x_3671_; lean_object* v___x_3672_; 
v___x_3670_ = ((size_t)0ULL);
v___x_3671_ = lean_usize_of_nat(v___x_3668_);
v___x_3672_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg(v_f_3643_, v___x_3666_, v___x_3670_, v___x_3671_, v_s_3665_);
lean_dec(v___x_3666_);
return v___x_3672_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg(lean_object* v_f_3676_, lean_object* v_as_3677_, size_t v_i_3678_, size_t v_stop_3679_, lean_object* v_b_3680_){
_start:
{
uint8_t v___x_3681_; 
v___x_3681_ = lean_usize_dec_eq(v_i_3678_, v_stop_3679_);
if (v___x_3681_ == 0)
{
lean_object* v___x_3682_; lean_object* v___x_3683_; size_t v___x_3684_; size_t v___x_3685_; 
v___x_3682_ = lean_array_uget_borrowed(v_as_3677_, v_i_3678_);
lean_inc(v_f_3676_);
lean_inc(v___x_3682_);
v___x_3683_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___redArg(v___x_3682_, v_f_3676_, v_b_3680_);
v___x_3684_ = ((size_t)1ULL);
v___x_3685_ = lean_usize_add(v_i_3678_, v___x_3684_);
v_i_3678_ = v___x_3685_;
v_b_3680_ = v___x_3683_;
goto _start;
}
else
{
lean_dec(v_f_3676_);
return v_b_3680_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_f_3687_, lean_object* v_as_3688_, lean_object* v_i_3689_, lean_object* v_stop_3690_, lean_object* v_b_3691_){
_start:
{
size_t v_i_boxed_3692_; size_t v_stop_boxed_3693_; lean_object* v_res_3694_; 
v_i_boxed_3692_ = lean_unbox_usize(v_i_3689_);
lean_dec(v_i_3689_);
v_stop_boxed_3693_ = lean_unbox_usize(v_stop_3690_);
lean_dec(v_stop_3690_);
v_res_3694_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg(v_f_3687_, v_as_3688_, v_i_boxed_3692_, v_stop_boxed_3693_, v_b_3691_);
lean_dec_ref(v_as_3688_);
return v_res_3694_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(lean_object* v_t_3695_, lean_object* v_f_3696_, lean_object* v_init_3697_){
_start:
{
lean_object* v_tree_3698_; lean_object* v___x_3699_; 
v_tree_3698_ = lean_ctor_get(v_t_3695_, 1);
lean_inc_ref(v_tree_3698_);
lean_dec_ref(v_t_3695_);
v___x_3699_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___redArg(v_tree_3698_, v_f_3696_, v_init_3697_);
return v___x_3699_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldl___redArg(lean_object* v_t_3700_, lean_object* v_f_3701_, lean_object* v_init_3702_){
_start:
{
lean_object* v___x_3703_; 
v___x_3703_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(v_t_3700_, v_f_3701_, v_init_3702_);
return v___x_3703_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldl(lean_object* v_00_u03b1_3704_, lean_object* v_00_u03c3_3705_, lean_object* v_t_3706_, lean_object* v_f_3707_, lean_object* v_init_3708_){
_start:
{
lean_object* v___x_3709_; 
v___x_3709_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(v_t_3706_, v_f_3707_, v_init_3708_);
return v___x_3709_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0(lean_object* v_00_u03b1_3710_, lean_object* v_00_u03c3_3711_, lean_object* v_t_3712_, lean_object* v_f_3713_, lean_object* v_init_3714_){
_start:
{
lean_object* v___x_3715_; 
v___x_3715_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(v_t_3712_, v_f_3713_, v_init_3714_);
return v___x_3715_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0(lean_object* v_00_u03b1_3716_, lean_object* v_00_u03c3_3717_, lean_object* v_t_3718_, lean_object* v_f_3719_, lean_object* v_init_3720_){
_start:
{
lean_object* v___x_3721_; 
v___x_3721_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___redArg(v_t_3718_, v_f_3719_, v_init_3720_);
return v___x_3721_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_3722_, lean_object* v_00_u03c3_3723_, lean_object* v_t_3724_, lean_object* v_f_3725_, lean_object* v_init_3726_){
_start:
{
lean_object* v___x_3727_; 
v___x_3727_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___redArg(v_t_3724_, v_f_3725_, v_init_3726_);
return v___x_3727_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_3728_, lean_object* v_00_u03c3_3729_, lean_object* v_f_3730_, lean_object* v_as_3731_, size_t v_i_3732_, size_t v_stop_3733_, lean_object* v_b_3734_){
_start:
{
lean_object* v___x_3735_; 
v___x_3735_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg(v_f_3730_, v_as_3731_, v_i_3732_, v_stop_3733_, v_b_3734_);
return v___x_3735_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_3736_, lean_object* v_00_u03c3_3737_, lean_object* v_f_3738_, lean_object* v_as_3739_, lean_object* v_i_3740_, lean_object* v_stop_3741_, lean_object* v_b_3742_){
_start:
{
size_t v_i_boxed_3743_; size_t v_stop_boxed_3744_; lean_object* v_res_3745_; 
v_i_boxed_3743_ = lean_unbox_usize(v_i_3740_);
lean_dec(v_i_3740_);
v_stop_boxed_3744_ = lean_unbox_usize(v_stop_3741_);
lean_dec(v_stop_3741_);
v_res_3745_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2(v_00_u03b1_3736_, v_00_u03c3_3737_, v_f_3738_, v_as_3739_, v_i_boxed_3743_, v_stop_boxed_3744_, v_b_3742_);
lean_dec_ref(v_as_3739_);
return v_res_3745_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_3746_, lean_object* v_00_u03c3_3747_, lean_object* v_f_3748_, lean_object* v_as_3749_, size_t v_i_3750_, size_t v_stop_3751_, lean_object* v_b_3752_){
_start:
{
lean_object* v___x_3753_; 
v___x_3753_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg(v_f_3748_, v_as_3749_, v_i_3750_, v_stop_3751_, v_b_3752_);
return v___x_3753_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_3754_, lean_object* v_00_u03c3_3755_, lean_object* v_f_3756_, lean_object* v_as_3757_, lean_object* v_i_3758_, lean_object* v_stop_3759_, lean_object* v_b_3760_){
_start:
{
size_t v_i_boxed_3761_; size_t v_stop_boxed_3762_; lean_object* v_res_3763_; 
v_i_boxed_3761_ = lean_unbox_usize(v_i_3758_);
lean_dec(v_i_3758_);
v_stop_boxed_3762_ = lean_unbox_usize(v_stop_3759_);
lean_dec(v_stop_3759_);
v_res_3763_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_3754_, v_00_u03c3_3755_, v_f_3756_, v_as_3757_, v_i_boxed_3761_, v_stop_boxed_3762_, v_b_3760_);
lean_dec_ref(v_as_3757_);
return v_res_3763_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlEntriesM___redArg(lean_object* v_inst_3764_, lean_object* v_t_3765_, lean_object* v_f_3766_, lean_object* v_init_3767_){
_start:
{
lean_object* v_tree_3768_; lean_object* v___x_3769_; 
v_tree_3768_ = lean_ctor_get(v_t_3765_, 1);
lean_inc_ref(v_tree_3768_);
lean_dec_ref(v_t_3765_);
v___x_3769_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg(v_inst_3764_, v_tree_3768_, v_f_3766_, v_init_3767_);
return v___x_3769_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlEntriesM(lean_object* v_m_3770_, lean_object* v_00_u03b1_3771_, lean_object* v_00_u03c3_3772_, lean_object* v_inst_3773_, lean_object* v_t_3774_, lean_object* v_f_3775_, lean_object* v_init_3776_){
_start:
{
lean_object* v___x_3777_; 
v___x_3777_ = l_Lean_ImportedConsts_foldlEntriesM___redArg(v_inst_3773_, v_t_3774_, v_f_3775_, v_init_3776_);
return v___x_3777_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___redArg___lam__0(lean_object* v_f_3778_, lean_object* v_x_3779_, lean_object* v_n_3780_, lean_object* v_v_3781_){
_start:
{
lean_object* v___x_3782_; 
v___x_3782_ = lean_apply_2(v_f_3778_, v_n_3780_, v_v_3781_);
return v___x_3782_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___redArg(lean_object* v_inst_3783_, lean_object* v_t_3784_, lean_object* v_f_3785_){
_start:
{
lean_object* v___f_3786_; lean_object* v___x_3787_; lean_object* v___x_3788_; 
v___f_3786_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_forM___redArg___lam__0), 4, 1);
lean_closure_set(v___f_3786_, 0, v_f_3785_);
v___x_3787_ = lean_box(0);
v___x_3788_ = l_Lean_ImportedConsts_foldlM___redArg(v_inst_3783_, v_t_3784_, v___f_3786_, v___x_3787_);
return v___x_3788_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM(lean_object* v_m_3789_, lean_object* v_00_u03b1_3790_, lean_object* v_inst_3791_, lean_object* v_t_3792_, lean_object* v_f_3793_){
_start:
{
lean_object* v___x_3794_; 
v___x_3794_ = l_Lean_ImportedConsts_forM___redArg(v_inst_3791_, v_t_3792_, v_f_3793_);
return v___x_3794_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___lam__0(lean_object* v_n_3795_, lean_object* v_x_3796_, lean_object* v_x_3797_){
_start:
{
lean_object* v___x_3798_; lean_object* v___x_3799_; 
v___x_3798_ = lean_unsigned_to_nat(1u);
v___x_3799_ = lean_nat_add(v_n_3795_, v___x_3798_);
return v___x_3799_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___lam__0___boxed(lean_object* v_n_3800_, lean_object* v_x_3801_, lean_object* v_x_3802_){
_start:
{
lean_object* v_res_3803_; 
v_res_3803_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___lam__0(v_n_3800_, v_x_3801_, v_x_3802_);
lean_dec(v_x_3802_);
lean_dec(v_x_3801_);
lean_dec(v_n_3800_);
return v_res_3803_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___lam__0(lean_object* v_n_3804_, lean_object* v_x_3805_, lean_object* v_x_3806_){
_start:
{
lean_object* v___x_3807_; lean_object* v___x_3808_; 
v___x_3807_ = lean_unsigned_to_nat(1u);
v___x_3808_ = lean_nat_add(v_n_3804_, v___x_3807_);
return v___x_3808_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___lam__0___boxed(lean_object* v_n_3809_, lean_object* v_x_3810_, lean_object* v_x_3811_){
_start:
{
lean_object* v_res_3812_; 
v_res_3812_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___lam__0(v_n_3809_, v_x_3810_, v_x_3811_);
lean_dec(v_x_3811_);
lean_dec(v_x_3810_);
lean_dec(v_n_3809_);
return v_res_3812_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg(lean_object* v_t_3813_, lean_object* v_init_3814_){
_start:
{
switch(lean_ptr_tag(v_t_3813_))
{
case 0:
{
lean_object* v_key_3815_; lean_object* v_val_3816_; lean_object* v___x_3817_; 
v_key_3815_ = lean_ctor_get(v_t_3813_, 0);
v_val_3816_ = lean_ctor_get(v_t_3813_, 1);
v___x_3817_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___lam__0(v_init_3814_, v_key_3815_, v_val_3816_);
lean_dec(v_init_3814_);
return v___x_3817_;
}
case 1:
{
lean_object* v_children_3818_; lean_object* v___x_3819_; lean_object* v___x_3820_; uint8_t v___x_3821_; 
v_children_3818_ = lean_ctor_get(v_t_3813_, 1);
v___x_3819_ = lean_unsigned_to_nat(0u);
v___x_3820_ = lean_array_get_size(v_children_3818_);
v___x_3821_ = lean_nat_dec_lt(v___x_3819_, v___x_3820_);
if (v___x_3821_ == 0)
{
return v_init_3814_;
}
else
{
size_t v___x_3822_; size_t v___x_3823_; lean_object* v___x_3824_; 
v___x_3822_ = ((size_t)0ULL);
v___x_3823_ = lean_usize_of_nat(v___x_3820_);
v___x_3824_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg(v_children_3818_, v___x_3822_, v___x_3823_, v_init_3814_);
return v___x_3824_;
}
}
case 2:
{
lean_object* v_key_3825_; lean_object* v_val_3826_; lean_object* v_children_3827_; lean_object* v___x_3828_; lean_object* v___x_3829_; lean_object* v___x_3830_; uint8_t v___x_3831_; 
v_key_3825_ = lean_ctor_get(v_t_3813_, 0);
v_val_3826_ = lean_ctor_get(v_t_3813_, 1);
v_children_3827_ = lean_ctor_get(v_t_3813_, 2);
v___x_3828_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___lam__0(v_init_3814_, v_key_3825_, v_val_3826_);
lean_dec(v_init_3814_);
v___x_3829_ = lean_unsigned_to_nat(0u);
v___x_3830_ = lean_array_get_size(v_children_3827_);
v___x_3831_ = lean_nat_dec_lt(v___x_3829_, v___x_3830_);
if (v___x_3831_ == 0)
{
return v___x_3828_;
}
else
{
size_t v___x_3832_; size_t v___x_3833_; lean_object* v___x_3834_; 
v___x_3832_ = ((size_t)0ULL);
v___x_3833_ = lean_usize_of_nat(v___x_3830_);
v___x_3834_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg(v_children_3827_, v___x_3832_, v___x_3833_, v___x_3828_);
return v___x_3834_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_as_3835_, size_t v_i_3836_, size_t v_stop_3837_, lean_object* v_b_3838_){
_start:
{
uint8_t v___x_3839_; 
v___x_3839_ = lean_usize_dec_eq(v_i_3836_, v_stop_3837_);
if (v___x_3839_ == 0)
{
lean_object* v___x_3840_; lean_object* v___x_3841_; size_t v___x_3842_; size_t v___x_3843_; 
v___x_3840_ = lean_array_uget_borrowed(v_as_3835_, v_i_3836_);
v___x_3841_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg(v___x_3840_, v_b_3838_);
v___x_3842_ = ((size_t)1ULL);
v___x_3843_ = lean_usize_add(v_i_3836_, v___x_3842_);
v_i_3836_ = v___x_3843_;
v_b_3838_ = v___x_3841_;
goto _start;
}
else
{
return v_b_3838_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_as_3845_, lean_object* v_i_3846_, lean_object* v_stop_3847_, lean_object* v_b_3848_){
_start:
{
size_t v_i_boxed_3849_; size_t v_stop_boxed_3850_; lean_object* v_res_3851_; 
v_i_boxed_3849_ = lean_unbox_usize(v_i_3846_);
lean_dec(v_i_3846_);
v_stop_boxed_3850_ = lean_unbox_usize(v_stop_3847_);
lean_dec(v_stop_3847_);
v_res_3851_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg(v_as_3845_, v_i_boxed_3849_, v_stop_boxed_3850_, v_b_3848_);
lean_dec_ref(v_as_3845_);
return v_res_3851_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_t_3852_, lean_object* v_init_3853_){
_start:
{
lean_object* v_res_3854_; 
v_res_3854_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg(v_t_3852_, v_init_3853_);
lean_dec_ref(v_t_3852_);
return v_res_3854_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg(lean_object* v_t_3855_, lean_object* v_init_3856_){
_start:
{
switch(lean_ptr_tag(v_t_3855_))
{
case 0:
{
lean_object* v_tree_3857_; lean_object* v___x_3858_; 
v_tree_3857_ = lean_ctor_get(v_t_3855_, 1);
v___x_3858_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg(v_tree_3857_, v_init_3856_);
return v___x_3858_;
}
case 1:
{
lean_object* v_key_3859_; lean_object* v_entry_x3f_3860_; lean_object* v_children_3861_; lean_object* v_s_3863_; 
v_key_3859_ = lean_ctor_get(v_t_3855_, 0);
v_entry_x3f_3860_ = lean_ctor_get(v_t_3855_, 1);
v_children_3861_ = lean_ctor_get(v_t_3855_, 2);
if (lean_obj_tag(v_entry_x3f_3860_) == 1)
{
lean_object* v_val_3870_; lean_object* v_fst_3871_; lean_object* v___x_3872_; 
v_val_3870_ = lean_ctor_get(v_entry_x3f_3860_, 0);
v_fst_3871_ = lean_ctor_get(v_val_3870_, 0);
v___x_3872_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___lam__0(v_init_3856_, v_key_3859_, v_fst_3871_);
lean_dec(v_init_3856_);
v_s_3863_ = v___x_3872_;
goto v___jp_3862_;
}
else
{
v_s_3863_ = v_init_3856_;
goto v___jp_3862_;
}
v___jp_3862_:
{
lean_object* v___x_3864_; lean_object* v___x_3865_; uint8_t v___x_3866_; 
v___x_3864_ = lean_unsigned_to_nat(0u);
v___x_3865_ = lean_array_get_size(v_children_3861_);
v___x_3866_ = lean_nat_dec_lt(v___x_3864_, v___x_3865_);
if (v___x_3866_ == 0)
{
return v_s_3863_;
}
else
{
size_t v___x_3867_; size_t v___x_3868_; lean_object* v___x_3869_; 
v___x_3867_ = ((size_t)0ULL);
v___x_3868_ = lean_usize_of_nat(v___x_3865_);
v___x_3869_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg(v_children_3861_, v___x_3867_, v___x_3868_, v_s_3863_);
return v___x_3869_;
}
}
}
case 2:
{
lean_object* v_key_3873_; lean_object* v_entry_x3f_3874_; lean_object* v_children_3875_; lean_object* v_s_3877_; 
v_key_3873_ = lean_ctor_get(v_t_3855_, 0);
v_entry_x3f_3874_ = lean_ctor_get(v_t_3855_, 1);
v_children_3875_ = lean_ctor_get(v_t_3855_, 2);
if (lean_obj_tag(v_entry_x3f_3874_) == 1)
{
lean_object* v_val_3885_; lean_object* v_fst_3886_; lean_object* v___x_3887_; 
v_val_3885_ = lean_ctor_get(v_entry_x3f_3874_, 0);
v_fst_3886_ = lean_ctor_get(v_val_3885_, 0);
v___x_3887_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___lam__0(v_init_3856_, v_key_3873_, v_fst_3886_);
lean_dec(v_init_3856_);
v_s_3877_ = v___x_3887_;
goto v___jp_3876_;
}
else
{
v_s_3877_ = v_init_3856_;
goto v___jp_3876_;
}
v___jp_3876_:
{
lean_object* v___x_3878_; lean_object* v___x_3879_; lean_object* v___x_3880_; uint8_t v___x_3881_; 
v___x_3878_ = lean_thunk_get_own(v_children_3875_);
v___x_3879_ = lean_unsigned_to_nat(0u);
v___x_3880_ = lean_array_get_size(v___x_3878_);
v___x_3881_ = lean_nat_dec_lt(v___x_3879_, v___x_3880_);
if (v___x_3881_ == 0)
{
lean_dec(v___x_3878_);
return v_s_3877_;
}
else
{
size_t v___x_3882_; size_t v___x_3883_; lean_object* v___x_3884_; 
v___x_3882_ = ((size_t)0ULL);
v___x_3883_ = lean_usize_of_nat(v___x_3880_);
v___x_3884_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg(v___x_3878_, v___x_3882_, v___x_3883_, v_s_3877_);
lean_dec(v___x_3878_);
return v___x_3884_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg(lean_object* v_as_3888_, size_t v_i_3889_, size_t v_stop_3890_, lean_object* v_b_3891_){
_start:
{
uint8_t v___x_3892_; 
v___x_3892_ = lean_usize_dec_eq(v_i_3889_, v_stop_3890_);
if (v___x_3892_ == 0)
{
lean_object* v___x_3893_; lean_object* v___x_3894_; size_t v___x_3895_; size_t v___x_3896_; 
v___x_3893_ = lean_array_uget_borrowed(v_as_3888_, v_i_3889_);
v___x_3894_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg(v___x_3893_, v_b_3891_);
v___x_3895_ = ((size_t)1ULL);
v___x_3896_ = lean_usize_add(v_i_3889_, v___x_3895_);
v_i_3889_ = v___x_3896_;
v_b_3891_ = v___x_3894_;
goto _start;
}
else
{
return v_b_3891_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_as_3898_, lean_object* v_i_3899_, lean_object* v_stop_3900_, lean_object* v_b_3901_){
_start:
{
size_t v_i_boxed_3902_; size_t v_stop_boxed_3903_; lean_object* v_res_3904_; 
v_i_boxed_3902_ = lean_unbox_usize(v_i_3899_);
lean_dec(v_i_3899_);
v_stop_boxed_3903_ = lean_unbox_usize(v_stop_3900_);
lean_dec(v_stop_3900_);
v_res_3904_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg(v_as_3898_, v_i_boxed_3902_, v_stop_boxed_3903_, v_b_3901_);
lean_dec_ref(v_as_3898_);
return v_res_3904_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___boxed(lean_object* v_t_3905_, lean_object* v_init_3906_){
_start:
{
lean_object* v_res_3907_; 
v_res_3907_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg(v_t_3905_, v_init_3906_);
lean_dec_ref(v_t_3905_);
return v_res_3907_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___redArg(lean_object* v_t_3908_, lean_object* v_init_3909_){
_start:
{
lean_object* v_tree_3910_; lean_object* v___x_3911_; 
v_tree_3910_ = lean_ctor_get(v_t_3908_, 1);
v___x_3911_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg(v_tree_3910_, v_init_3909_);
return v___x_3911_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___redArg___boxed(lean_object* v_t_3912_, lean_object* v_init_3913_){
_start:
{
lean_object* v_res_3914_; 
v_res_3914_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___redArg(v_t_3912_, v_init_3913_);
lean_dec_ref(v_t_3912_);
return v_res_3914_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_size___redArg(lean_object* v_t_3915_){
_start:
{
lean_object* v___x_3916_; lean_object* v___x_3917_; 
v___x_3916_ = lean_unsigned_to_nat(0u);
v___x_3917_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___redArg(v_t_3915_, v___x_3916_);
return v___x_3917_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_size___redArg___boxed(lean_object* v_t_3918_){
_start:
{
lean_object* v_res_3919_; 
v_res_3919_ = l_Lean_ImportedConsts_size___redArg(v_t_3918_);
lean_dec_ref(v_t_3918_);
return v_res_3919_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_size(lean_object* v_00_u03b1_3920_, lean_object* v_t_3921_){
_start:
{
lean_object* v___x_3922_; 
v___x_3922_ = l_Lean_ImportedConsts_size___redArg(v_t_3921_);
return v___x_3922_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_size___boxed(lean_object* v_00_u03b1_3923_, lean_object* v_t_3924_){
_start:
{
lean_object* v_res_3925_; 
v_res_3925_ = l_Lean_ImportedConsts_size(v_00_u03b1_3923_, v_t_3924_);
lean_dec_ref(v_t_3924_);
return v_res_3925_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0(lean_object* v_00_u03b1_3926_, lean_object* v_t_3927_, lean_object* v_init_3928_){
_start:
{
lean_object* v___x_3929_; 
v___x_3929_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___redArg(v_t_3927_, v_init_3928_);
return v___x_3929_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___boxed(lean_object* v_00_u03b1_3930_, lean_object* v_t_3931_, lean_object* v_init_3932_){
_start:
{
lean_object* v_res_3933_; 
v_res_3933_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0(v_00_u03b1_3930_, v_t_3931_, v_init_3932_);
lean_dec_ref(v_t_3931_);
return v_res_3933_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0(lean_object* v_00_u03b1_3934_, lean_object* v_t_3935_, lean_object* v_init_3936_){
_start:
{
lean_object* v___x_3937_; 
v___x_3937_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg(v_t_3935_, v_init_3936_);
return v___x_3937_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___boxed(lean_object* v_00_u03b1_3938_, lean_object* v_t_3939_, lean_object* v_init_3940_){
_start:
{
lean_object* v_res_3941_; 
v_res_3941_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0(v_00_u03b1_3938_, v_t_3939_, v_init_3940_);
lean_dec_ref(v_t_3939_);
return v_res_3941_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_3942_, lean_object* v_t_3943_, lean_object* v_init_3944_){
_start:
{
lean_object* v___x_3945_; 
v___x_3945_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg(v_t_3943_, v_init_3944_);
return v___x_3945_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_3946_, lean_object* v_t_3947_, lean_object* v_init_3948_){
_start:
{
lean_object* v_res_3949_; 
v_res_3949_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1(v_00_u03b1_3946_, v_t_3947_, v_init_3948_);
lean_dec_ref(v_t_3947_);
return v_res_3949_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_3950_, lean_object* v_as_3951_, size_t v_i_3952_, size_t v_stop_3953_, lean_object* v_b_3954_){
_start:
{
lean_object* v___x_3955_; 
v___x_3955_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg(v_as_3951_, v_i_3952_, v_stop_3953_, v_b_3954_);
return v___x_3955_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_3956_, lean_object* v_as_3957_, lean_object* v_i_3958_, lean_object* v_stop_3959_, lean_object* v_b_3960_){
_start:
{
size_t v_i_boxed_3961_; size_t v_stop_boxed_3962_; lean_object* v_res_3963_; 
v_i_boxed_3961_ = lean_unbox_usize(v_i_3958_);
lean_dec(v_i_3958_);
v_stop_boxed_3962_ = lean_unbox_usize(v_stop_3959_);
lean_dec(v_stop_3959_);
v_res_3963_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2(v_00_u03b1_3956_, v_as_3957_, v_i_boxed_3961_, v_stop_boxed_3962_, v_b_3960_);
lean_dec_ref(v_as_3957_);
return v_res_3963_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_3964_, lean_object* v_as_3965_, size_t v_i_3966_, size_t v_stop_3967_, lean_object* v_b_3968_){
_start:
{
lean_object* v___x_3969_; 
v___x_3969_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg(v_as_3965_, v_i_3966_, v_stop_3967_, v_b_3968_);
return v___x_3969_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_3970_, lean_object* v_as_3971_, lean_object* v_i_3972_, lean_object* v_stop_3973_, lean_object* v_b_3974_){
_start:
{
size_t v_i_boxed_3975_; size_t v_stop_boxed_3976_; lean_object* v_res_3977_; 
v_i_boxed_3975_ = lean_unbox_usize(v_i_3972_);
lean_dec(v_i_3972_);
v_stop_boxed_3976_ = lean_unbox_usize(v_stop_3973_);
lean_dec(v_stop_3973_);
v_res_3977_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_3970_, v_as_3971_, v_i_boxed_3975_, v_stop_boxed_3976_, v_b_3974_);
lean_dec_ref(v_as_3971_);
return v_res_3977_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_fold___redArg(lean_object* v_t_3978_, lean_object* v_f_3979_, lean_object* v_init_3980_){
_start:
{
lean_object* v___x_3981_; 
v___x_3981_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(v_t_3978_, v_f_3979_, v_init_3980_);
return v___x_3981_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_fold(lean_object* v_00_u03b1_3982_, lean_object* v_00_u03c3_3983_, lean_object* v_t_3984_, lean_object* v_f_3985_, lean_object* v_init_3986_){
_start:
{
lean_object* v___x_3987_; 
v___x_3987_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(v_t_3984_, v_f_3985_, v_init_3986_);
return v___x_3987_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldM___redArg(lean_object* v_inst_3988_, lean_object* v_t_3989_, lean_object* v_f_3990_, lean_object* v_init_3991_){
_start:
{
lean_object* v___x_3992_; 
v___x_3992_ = l_Lean_ImportedConsts_foldlM___redArg(v_inst_3988_, v_t_3989_, v_f_3990_, v_init_3991_);
return v___x_3992_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldM(lean_object* v_m_3993_, lean_object* v_00_u03b1_3994_, lean_object* v_00_u03c3_3995_, lean_object* v_inst_3996_, lean_object* v_t_3997_, lean_object* v_f_3998_, lean_object* v_init_3999_){
_start:
{
lean_object* v___x_4000_; 
v___x_4000_ = l_Lean_ImportedConsts_foldlM___redArg(v_inst_3996_, v_t_3997_, v_f_3998_, v_init_3999_);
return v___x_4000_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg___lam__0(lean_object* v_l_4001_, lean_object* v_n_4002_, lean_object* v_v_4003_){
_start:
{
lean_object* v___x_4004_; lean_object* v___x_4005_; 
v___x_4004_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4004_, 0, v_n_4002_);
lean_ctor_set(v___x_4004_, 1, v_v_4003_);
v___x_4005_ = lean_array_push(v_l_4001_, v___x_4004_);
return v___x_4005_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg___lam__0(lean_object* v_l_4006_, lean_object* v_n_4007_, lean_object* v_v_4008_){
_start:
{
lean_object* v___x_4009_; lean_object* v___x_4010_; 
v___x_4009_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4009_, 0, v_n_4007_);
lean_ctor_set(v___x_4009_, 1, v_v_4008_);
v___x_4010_ = lean_array_push(v_l_4006_, v___x_4009_);
return v___x_4010_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg(lean_object* v_t_4011_, lean_object* v_init_4012_){
_start:
{
switch(lean_ptr_tag(v_t_4011_))
{
case 0:
{
lean_object* v_key_4013_; lean_object* v_val_4014_; lean_object* v___x_4015_; 
v_key_4013_ = lean_ctor_get(v_t_4011_, 0);
lean_inc(v_key_4013_);
v_val_4014_ = lean_ctor_get(v_t_4011_, 1);
lean_inc(v_val_4014_);
lean_dec_ref_known(v_t_4011_, 2);
v___x_4015_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg___lam__0(v_init_4012_, v_key_4013_, v_val_4014_);
return v___x_4015_;
}
case 1:
{
lean_object* v_children_4016_; lean_object* v___x_4017_; lean_object* v___x_4018_; uint8_t v___x_4019_; 
v_children_4016_ = lean_ctor_get(v_t_4011_, 1);
lean_inc_ref(v_children_4016_);
lean_dec_ref_known(v_t_4011_, 2);
v___x_4017_ = lean_unsigned_to_nat(0u);
v___x_4018_ = lean_array_get_size(v_children_4016_);
v___x_4019_ = lean_nat_dec_lt(v___x_4017_, v___x_4018_);
if (v___x_4019_ == 0)
{
lean_dec_ref(v_children_4016_);
return v_init_4012_;
}
else
{
size_t v___x_4020_; size_t v___x_4021_; lean_object* v___x_4022_; 
v___x_4020_ = ((size_t)0ULL);
v___x_4021_ = lean_usize_of_nat(v___x_4018_);
v___x_4022_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg(v_children_4016_, v___x_4020_, v___x_4021_, v_init_4012_);
lean_dec_ref(v_children_4016_);
return v___x_4022_;
}
}
case 2:
{
lean_object* v_key_4023_; lean_object* v_val_4024_; lean_object* v_children_4025_; lean_object* v___x_4026_; lean_object* v___x_4027_; lean_object* v___x_4028_; uint8_t v___x_4029_; 
v_key_4023_ = lean_ctor_get(v_t_4011_, 0);
lean_inc(v_key_4023_);
v_val_4024_ = lean_ctor_get(v_t_4011_, 1);
lean_inc(v_val_4024_);
v_children_4025_ = lean_ctor_get(v_t_4011_, 2);
lean_inc_ref(v_children_4025_);
lean_dec_ref_known(v_t_4011_, 3);
v___x_4026_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg___lam__0(v_init_4012_, v_key_4023_, v_val_4024_);
v___x_4027_ = lean_unsigned_to_nat(0u);
v___x_4028_ = lean_array_get_size(v_children_4025_);
v___x_4029_ = lean_nat_dec_lt(v___x_4027_, v___x_4028_);
if (v___x_4029_ == 0)
{
lean_dec_ref(v_children_4025_);
return v___x_4026_;
}
else
{
size_t v___x_4030_; size_t v___x_4031_; lean_object* v___x_4032_; 
v___x_4030_ = ((size_t)0ULL);
v___x_4031_ = lean_usize_of_nat(v___x_4028_);
v___x_4032_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg(v_children_4025_, v___x_4030_, v___x_4031_, v___x_4026_);
lean_dec_ref(v_children_4025_);
return v___x_4032_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_as_4033_, size_t v_i_4034_, size_t v_stop_4035_, lean_object* v_b_4036_){
_start:
{
uint8_t v___x_4037_; 
v___x_4037_ = lean_usize_dec_eq(v_i_4034_, v_stop_4035_);
if (v___x_4037_ == 0)
{
lean_object* v___x_4038_; lean_object* v___x_4039_; size_t v___x_4040_; size_t v___x_4041_; 
v___x_4038_ = lean_array_uget_borrowed(v_as_4033_, v_i_4034_);
lean_inc(v___x_4038_);
v___x_4039_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg(v___x_4038_, v_b_4036_);
v___x_4040_ = ((size_t)1ULL);
v___x_4041_ = lean_usize_add(v_i_4034_, v___x_4040_);
v_i_4034_ = v___x_4041_;
v_b_4036_ = v___x_4039_;
goto _start;
}
else
{
return v_b_4036_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_as_4043_, lean_object* v_i_4044_, lean_object* v_stop_4045_, lean_object* v_b_4046_){
_start:
{
size_t v_i_boxed_4047_; size_t v_stop_boxed_4048_; lean_object* v_res_4049_; 
v_i_boxed_4047_ = lean_unbox_usize(v_i_4044_);
lean_dec(v_i_4044_);
v_stop_boxed_4048_ = lean_unbox_usize(v_stop_4045_);
lean_dec(v_stop_4045_);
v_res_4049_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg(v_as_4043_, v_i_boxed_4047_, v_stop_boxed_4048_, v_b_4046_);
lean_dec_ref(v_as_4043_);
return v_res_4049_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg(lean_object* v_t_4050_, lean_object* v_init_4051_){
_start:
{
switch(lean_ptr_tag(v_t_4050_))
{
case 0:
{
lean_object* v_tree_4052_; lean_object* v___x_4053_; 
v_tree_4052_ = lean_ctor_get(v_t_4050_, 1);
lean_inc_ref(v_tree_4052_);
lean_dec_ref_known(v_t_4050_, 2);
v___x_4053_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg(v_tree_4052_, v_init_4051_);
return v___x_4053_;
}
case 1:
{
lean_object* v_key_4054_; lean_object* v_entry_x3f_4055_; lean_object* v_children_4056_; lean_object* v_s_4058_; 
v_key_4054_ = lean_ctor_get(v_t_4050_, 0);
lean_inc(v_key_4054_);
v_entry_x3f_4055_ = lean_ctor_get(v_t_4050_, 1);
lean_inc(v_entry_x3f_4055_);
v_children_4056_ = lean_ctor_get(v_t_4050_, 2);
lean_inc_ref(v_children_4056_);
lean_dec_ref_known(v_t_4050_, 3);
if (lean_obj_tag(v_entry_x3f_4055_) == 1)
{
lean_object* v_val_4065_; lean_object* v_fst_4066_; lean_object* v___x_4067_; 
v_val_4065_ = lean_ctor_get(v_entry_x3f_4055_, 0);
lean_inc(v_val_4065_);
lean_dec_ref_known(v_entry_x3f_4055_, 1);
v_fst_4066_ = lean_ctor_get(v_val_4065_, 0);
lean_inc(v_fst_4066_);
lean_dec(v_val_4065_);
v___x_4067_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg___lam__0(v_init_4051_, v_key_4054_, v_fst_4066_);
v_s_4058_ = v___x_4067_;
goto v___jp_4057_;
}
else
{
lean_dec(v_entry_x3f_4055_);
lean_dec(v_key_4054_);
v_s_4058_ = v_init_4051_;
goto v___jp_4057_;
}
v___jp_4057_:
{
lean_object* v___x_4059_; lean_object* v___x_4060_; uint8_t v___x_4061_; 
v___x_4059_ = lean_unsigned_to_nat(0u);
v___x_4060_ = lean_array_get_size(v_children_4056_);
v___x_4061_ = lean_nat_dec_lt(v___x_4059_, v___x_4060_);
if (v___x_4061_ == 0)
{
lean_dec_ref(v_children_4056_);
return v_s_4058_;
}
else
{
size_t v___x_4062_; size_t v___x_4063_; lean_object* v___x_4064_; 
v___x_4062_ = ((size_t)0ULL);
v___x_4063_ = lean_usize_of_nat(v___x_4060_);
v___x_4064_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg(v_children_4056_, v___x_4062_, v___x_4063_, v_s_4058_);
lean_dec_ref(v_children_4056_);
return v___x_4064_;
}
}
}
case 2:
{
lean_object* v_key_4068_; lean_object* v_entry_x3f_4069_; lean_object* v_children_4070_; lean_object* v_s_4072_; 
v_key_4068_ = lean_ctor_get(v_t_4050_, 0);
lean_inc(v_key_4068_);
v_entry_x3f_4069_ = lean_ctor_get(v_t_4050_, 1);
lean_inc(v_entry_x3f_4069_);
v_children_4070_ = lean_ctor_get(v_t_4050_, 2);
lean_inc_ref(v_children_4070_);
lean_dec_ref_known(v_t_4050_, 3);
if (lean_obj_tag(v_entry_x3f_4069_) == 1)
{
lean_object* v_val_4080_; lean_object* v_fst_4081_; lean_object* v___x_4082_; 
v_val_4080_ = lean_ctor_get(v_entry_x3f_4069_, 0);
lean_inc(v_val_4080_);
lean_dec_ref_known(v_entry_x3f_4069_, 1);
v_fst_4081_ = lean_ctor_get(v_val_4080_, 0);
lean_inc(v_fst_4081_);
lean_dec(v_val_4080_);
v___x_4082_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg___lam__0(v_init_4051_, v_key_4068_, v_fst_4081_);
v_s_4072_ = v___x_4082_;
goto v___jp_4071_;
}
else
{
lean_dec(v_entry_x3f_4069_);
lean_dec(v_key_4068_);
v_s_4072_ = v_init_4051_;
goto v___jp_4071_;
}
v___jp_4071_:
{
lean_object* v___x_4073_; lean_object* v___x_4074_; lean_object* v___x_4075_; uint8_t v___x_4076_; 
v___x_4073_ = lean_thunk_get_own(v_children_4070_);
lean_dec_ref(v_children_4070_);
v___x_4074_ = lean_unsigned_to_nat(0u);
v___x_4075_ = lean_array_get_size(v___x_4073_);
v___x_4076_ = lean_nat_dec_lt(v___x_4074_, v___x_4075_);
if (v___x_4076_ == 0)
{
lean_dec(v___x_4073_);
return v_s_4072_;
}
else
{
size_t v___x_4077_; size_t v___x_4078_; lean_object* v___x_4079_; 
v___x_4077_ = ((size_t)0ULL);
v___x_4078_ = lean_usize_of_nat(v___x_4075_);
v___x_4079_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg(v___x_4073_, v___x_4077_, v___x_4078_, v_s_4072_);
lean_dec(v___x_4073_);
return v___x_4079_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg(lean_object* v_as_4083_, size_t v_i_4084_, size_t v_stop_4085_, lean_object* v_b_4086_){
_start:
{
uint8_t v___x_4087_; 
v___x_4087_ = lean_usize_dec_eq(v_i_4084_, v_stop_4085_);
if (v___x_4087_ == 0)
{
lean_object* v___x_4088_; lean_object* v___x_4089_; size_t v___x_4090_; size_t v___x_4091_; 
v___x_4088_ = lean_array_uget_borrowed(v_as_4083_, v_i_4084_);
lean_inc(v___x_4088_);
v___x_4089_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg(v___x_4088_, v_b_4086_);
v___x_4090_ = ((size_t)1ULL);
v___x_4091_ = lean_usize_add(v_i_4084_, v___x_4090_);
v_i_4084_ = v___x_4091_;
v_b_4086_ = v___x_4089_;
goto _start;
}
else
{
return v_b_4086_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_as_4093_, lean_object* v_i_4094_, lean_object* v_stop_4095_, lean_object* v_b_4096_){
_start:
{
size_t v_i_boxed_4097_; size_t v_stop_boxed_4098_; lean_object* v_res_4099_; 
v_i_boxed_4097_ = lean_unbox_usize(v_i_4094_);
lean_dec(v_i_4094_);
v_stop_boxed_4098_ = lean_unbox_usize(v_stop_4095_);
lean_dec(v_stop_4095_);
v_res_4099_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg(v_as_4093_, v_i_boxed_4097_, v_stop_boxed_4098_, v_b_4096_);
lean_dec_ref(v_as_4093_);
return v_res_4099_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0___redArg(lean_object* v_t_4100_, lean_object* v_init_4101_){
_start:
{
lean_object* v_tree_4102_; lean_object* v___x_4103_; 
v_tree_4102_ = lean_ctor_get(v_t_4100_, 1);
lean_inc_ref(v_tree_4102_);
lean_dec_ref(v_t_4100_);
v___x_4103_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg(v_tree_4102_, v_init_4101_);
return v___x_4103_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_toArray___redArg(lean_object* v_t_4106_){
_start:
{
lean_object* v___x_4107_; lean_object* v___x_4108_; 
v___x_4107_ = ((lean_object*)(l_Lean_ImportedConsts_toArray___redArg___closed__0));
v___x_4108_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0___redArg(v_t_4106_, v___x_4107_);
return v___x_4108_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_toArray(lean_object* v_00_u03b1_4109_, lean_object* v_t_4110_){
_start:
{
lean_object* v___x_4111_; 
v___x_4111_ = l_Lean_ImportedConsts_toArray___redArg(v_t_4110_);
return v___x_4111_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0(lean_object* v_00_u03b1_4112_, lean_object* v_t_4113_, lean_object* v_init_4114_){
_start:
{
lean_object* v___x_4115_; 
v___x_4115_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0___redArg(v_t_4113_, v_init_4114_);
return v___x_4115_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0(lean_object* v_00_u03b1_4116_, lean_object* v_t_4117_, lean_object* v_init_4118_){
_start:
{
lean_object* v___x_4119_; 
v___x_4119_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg(v_t_4117_, v_init_4118_);
return v___x_4119_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_4120_, lean_object* v_t_4121_, lean_object* v_init_4122_){
_start:
{
lean_object* v___x_4123_; 
v___x_4123_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg(v_t_4121_, v_init_4122_);
return v___x_4123_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_4124_, lean_object* v_as_4125_, size_t v_i_4126_, size_t v_stop_4127_, lean_object* v_b_4128_){
_start:
{
lean_object* v___x_4129_; 
v___x_4129_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg(v_as_4125_, v_i_4126_, v_stop_4127_, v_b_4128_);
return v___x_4129_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_4130_, lean_object* v_as_4131_, lean_object* v_i_4132_, lean_object* v_stop_4133_, lean_object* v_b_4134_){
_start:
{
size_t v_i_boxed_4135_; size_t v_stop_boxed_4136_; lean_object* v_res_4137_; 
v_i_boxed_4135_ = lean_unbox_usize(v_i_4132_);
lean_dec(v_i_4132_);
v_stop_boxed_4136_ = lean_unbox_usize(v_stop_4133_);
lean_dec(v_stop_4133_);
v_res_4137_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2(v_00_u03b1_4130_, v_as_4131_, v_i_boxed_4135_, v_stop_boxed_4136_, v_b_4134_);
lean_dec_ref(v_as_4131_);
return v_res_4137_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_4138_, lean_object* v_as_4139_, size_t v_i_4140_, size_t v_stop_4141_, lean_object* v_b_4142_){
_start:
{
lean_object* v___x_4143_; 
v___x_4143_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg(v_as_4139_, v_i_4140_, v_stop_4141_, v_b_4142_);
return v___x_4143_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_4144_, lean_object* v_as_4145_, lean_object* v_i_4146_, lean_object* v_stop_4147_, lean_object* v_b_4148_){
_start:
{
size_t v_i_boxed_4149_; size_t v_stop_boxed_4150_; lean_object* v_res_4151_; 
v_i_boxed_4149_ = lean_unbox_usize(v_i_4146_);
lean_dec(v_i_4146_);
v_stop_boxed_4150_ = lean_unbox_usize(v_stop_4147_);
lean_dec(v_stop_4147_);
v_res_4151_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_4144_, v_as_4145_, v_i_boxed_4149_, v_stop_boxed_4150_, v_b_4148_);
lean_dec_ref(v_as_4145_);
return v_res_4151_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1___redArg(lean_object* v_t_4152_, lean_object* v_init_4153_){
_start:
{
switch(lean_ptr_tag(v_t_4152_))
{
case 0:
{
lean_object* v_val_4154_; lean_object* v___x_4156_; uint8_t v_isShared_4157_; uint8_t v_isSharedCheck_4161_; 
v_val_4154_ = lean_ctor_get(v_t_4152_, 1);
v_isSharedCheck_4161_ = !lean_is_exclusive(v_t_4152_);
if (v_isSharedCheck_4161_ == 0)
{
lean_object* v_unused_4162_; 
v_unused_4162_ = lean_ctor_get(v_t_4152_, 0);
lean_dec(v_unused_4162_);
v___x_4156_ = v_t_4152_;
v_isShared_4157_ = v_isSharedCheck_4161_;
goto v_resetjp_4155_;
}
else
{
lean_inc(v_val_4154_);
lean_dec(v_t_4152_);
v___x_4156_ = lean_box(0);
v_isShared_4157_ = v_isSharedCheck_4161_;
goto v_resetjp_4155_;
}
v_resetjp_4155_:
{
lean_object* v___x_4159_; 
if (v_isShared_4157_ == 0)
{
lean_ctor_set_tag(v___x_4156_, 1);
lean_ctor_set(v___x_4156_, 1, v_init_4153_);
lean_ctor_set(v___x_4156_, 0, v_val_4154_);
v___x_4159_ = v___x_4156_;
goto v_reusejp_4158_;
}
else
{
lean_object* v_reuseFailAlloc_4160_; 
v_reuseFailAlloc_4160_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4160_, 0, v_val_4154_);
lean_ctor_set(v_reuseFailAlloc_4160_, 1, v_init_4153_);
v___x_4159_ = v_reuseFailAlloc_4160_;
goto v_reusejp_4158_;
}
v_reusejp_4158_:
{
return v___x_4159_;
}
}
}
case 1:
{
lean_object* v_children_4163_; lean_object* v___x_4164_; lean_object* v___x_4165_; uint8_t v___x_4166_; 
v_children_4163_ = lean_ctor_get(v_t_4152_, 1);
lean_inc_ref(v_children_4163_);
lean_dec_ref_known(v_t_4152_, 2);
v___x_4164_ = lean_unsigned_to_nat(0u);
v___x_4165_ = lean_array_get_size(v_children_4163_);
v___x_4166_ = lean_nat_dec_lt(v___x_4164_, v___x_4165_);
if (v___x_4166_ == 0)
{
lean_dec_ref(v_children_4163_);
return v_init_4153_;
}
else
{
size_t v___x_4167_; size_t v___x_4168_; lean_object* v___x_4169_; 
v___x_4167_ = ((size_t)0ULL);
v___x_4168_ = lean_usize_of_nat(v___x_4165_);
v___x_4169_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg(v_children_4163_, v___x_4167_, v___x_4168_, v_init_4153_);
lean_dec_ref(v_children_4163_);
return v___x_4169_;
}
}
case 2:
{
lean_object* v_val_4170_; lean_object* v_children_4171_; lean_object* v___x_4172_; lean_object* v___x_4173_; lean_object* v___x_4174_; uint8_t v___x_4175_; 
v_val_4170_ = lean_ctor_get(v_t_4152_, 1);
lean_inc(v_val_4170_);
v_children_4171_ = lean_ctor_get(v_t_4152_, 2);
lean_inc_ref(v_children_4171_);
lean_dec_ref_known(v_t_4152_, 3);
v___x_4172_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4172_, 0, v_val_4170_);
lean_ctor_set(v___x_4172_, 1, v_init_4153_);
v___x_4173_ = lean_unsigned_to_nat(0u);
v___x_4174_ = lean_array_get_size(v_children_4171_);
v___x_4175_ = lean_nat_dec_lt(v___x_4173_, v___x_4174_);
if (v___x_4175_ == 0)
{
lean_dec_ref(v_children_4171_);
return v___x_4172_;
}
else
{
size_t v___x_4176_; size_t v___x_4177_; lean_object* v___x_4178_; 
v___x_4176_ = ((size_t)0ULL);
v___x_4177_ = lean_usize_of_nat(v___x_4174_);
v___x_4178_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg(v_children_4171_, v___x_4176_, v___x_4177_, v___x_4172_);
lean_dec_ref(v_children_4171_);
return v___x_4178_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_as_4179_, size_t v_i_4180_, size_t v_stop_4181_, lean_object* v_b_4182_){
_start:
{
uint8_t v___x_4183_; 
v___x_4183_ = lean_usize_dec_eq(v_i_4180_, v_stop_4181_);
if (v___x_4183_ == 0)
{
lean_object* v___x_4184_; lean_object* v___x_4185_; size_t v___x_4186_; size_t v___x_4187_; 
v___x_4184_ = lean_array_uget_borrowed(v_as_4179_, v_i_4180_);
lean_inc(v___x_4184_);
v___x_4185_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1___redArg(v___x_4184_, v_b_4182_);
v___x_4186_ = ((size_t)1ULL);
v___x_4187_ = lean_usize_add(v_i_4180_, v___x_4186_);
v_i_4180_ = v___x_4187_;
v_b_4182_ = v___x_4185_;
goto _start;
}
else
{
return v_b_4182_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_as_4189_, lean_object* v_i_4190_, lean_object* v_stop_4191_, lean_object* v_b_4192_){
_start:
{
size_t v_i_boxed_4193_; size_t v_stop_boxed_4194_; lean_object* v_res_4195_; 
v_i_boxed_4193_ = lean_unbox_usize(v_i_4190_);
lean_dec(v_i_4190_);
v_stop_boxed_4194_ = lean_unbox_usize(v_stop_4191_);
lean_dec(v_stop_4191_);
v_res_4195_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg(v_as_4189_, v_i_boxed_4193_, v_stop_boxed_4194_, v_b_4192_);
lean_dec_ref(v_as_4189_);
return v_res_4195_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0___redArg(lean_object* v_t_4196_, lean_object* v_init_4197_){
_start:
{
switch(lean_ptr_tag(v_t_4196_))
{
case 0:
{
lean_object* v_tree_4198_; lean_object* v___x_4199_; 
v_tree_4198_ = lean_ctor_get(v_t_4196_, 1);
lean_inc_ref(v_tree_4198_);
lean_dec_ref_known(v_t_4196_, 2);
v___x_4199_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1___redArg(v_tree_4198_, v_init_4197_);
return v___x_4199_;
}
case 1:
{
lean_object* v_entry_x3f_4200_; lean_object* v_children_4201_; lean_object* v_s_4203_; 
v_entry_x3f_4200_ = lean_ctor_get(v_t_4196_, 1);
lean_inc(v_entry_x3f_4200_);
v_children_4201_ = lean_ctor_get(v_t_4196_, 2);
lean_inc_ref(v_children_4201_);
lean_dec_ref_known(v_t_4196_, 3);
if (lean_obj_tag(v_entry_x3f_4200_) == 1)
{
lean_object* v_val_4210_; lean_object* v_fst_4211_; lean_object* v___x_4213_; uint8_t v_isShared_4214_; uint8_t v_isSharedCheck_4218_; 
v_val_4210_ = lean_ctor_get(v_entry_x3f_4200_, 0);
lean_inc(v_val_4210_);
lean_dec_ref_known(v_entry_x3f_4200_, 1);
v_fst_4211_ = lean_ctor_get(v_val_4210_, 0);
v_isSharedCheck_4218_ = !lean_is_exclusive(v_val_4210_);
if (v_isSharedCheck_4218_ == 0)
{
lean_object* v_unused_4219_; 
v_unused_4219_ = lean_ctor_get(v_val_4210_, 1);
lean_dec(v_unused_4219_);
v___x_4213_ = v_val_4210_;
v_isShared_4214_ = v_isSharedCheck_4218_;
goto v_resetjp_4212_;
}
else
{
lean_inc(v_fst_4211_);
lean_dec(v_val_4210_);
v___x_4213_ = lean_box(0);
v_isShared_4214_ = v_isSharedCheck_4218_;
goto v_resetjp_4212_;
}
v_resetjp_4212_:
{
lean_object* v___x_4216_; 
if (v_isShared_4214_ == 0)
{
lean_ctor_set_tag(v___x_4213_, 1);
lean_ctor_set(v___x_4213_, 1, v_init_4197_);
v___x_4216_ = v___x_4213_;
goto v_reusejp_4215_;
}
else
{
lean_object* v_reuseFailAlloc_4217_; 
v_reuseFailAlloc_4217_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4217_, 0, v_fst_4211_);
lean_ctor_set(v_reuseFailAlloc_4217_, 1, v_init_4197_);
v___x_4216_ = v_reuseFailAlloc_4217_;
goto v_reusejp_4215_;
}
v_reusejp_4215_:
{
v_s_4203_ = v___x_4216_;
goto v___jp_4202_;
}
}
}
else
{
lean_dec(v_entry_x3f_4200_);
v_s_4203_ = v_init_4197_;
goto v___jp_4202_;
}
v___jp_4202_:
{
lean_object* v___x_4204_; lean_object* v___x_4205_; uint8_t v___x_4206_; 
v___x_4204_ = lean_unsigned_to_nat(0u);
v___x_4205_ = lean_array_get_size(v_children_4201_);
v___x_4206_ = lean_nat_dec_lt(v___x_4204_, v___x_4205_);
if (v___x_4206_ == 0)
{
lean_dec_ref(v_children_4201_);
return v_s_4203_;
}
else
{
size_t v___x_4207_; size_t v___x_4208_; lean_object* v___x_4209_; 
v___x_4207_ = ((size_t)0ULL);
v___x_4208_ = lean_usize_of_nat(v___x_4205_);
v___x_4209_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg(v_children_4201_, v___x_4207_, v___x_4208_, v_s_4203_);
lean_dec_ref(v_children_4201_);
return v___x_4209_;
}
}
}
case 2:
{
lean_object* v_entry_x3f_4220_; lean_object* v_children_4221_; lean_object* v_s_4223_; 
v_entry_x3f_4220_ = lean_ctor_get(v_t_4196_, 1);
lean_inc(v_entry_x3f_4220_);
v_children_4221_ = lean_ctor_get(v_t_4196_, 2);
lean_inc_ref(v_children_4221_);
lean_dec_ref_known(v_t_4196_, 3);
if (lean_obj_tag(v_entry_x3f_4220_) == 1)
{
lean_object* v_val_4231_; lean_object* v_fst_4232_; lean_object* v___x_4234_; uint8_t v_isShared_4235_; uint8_t v_isSharedCheck_4239_; 
v_val_4231_ = lean_ctor_get(v_entry_x3f_4220_, 0);
lean_inc(v_val_4231_);
lean_dec_ref_known(v_entry_x3f_4220_, 1);
v_fst_4232_ = lean_ctor_get(v_val_4231_, 0);
v_isSharedCheck_4239_ = !lean_is_exclusive(v_val_4231_);
if (v_isSharedCheck_4239_ == 0)
{
lean_object* v_unused_4240_; 
v_unused_4240_ = lean_ctor_get(v_val_4231_, 1);
lean_dec(v_unused_4240_);
v___x_4234_ = v_val_4231_;
v_isShared_4235_ = v_isSharedCheck_4239_;
goto v_resetjp_4233_;
}
else
{
lean_inc(v_fst_4232_);
lean_dec(v_val_4231_);
v___x_4234_ = lean_box(0);
v_isShared_4235_ = v_isSharedCheck_4239_;
goto v_resetjp_4233_;
}
v_resetjp_4233_:
{
lean_object* v___x_4237_; 
if (v_isShared_4235_ == 0)
{
lean_ctor_set_tag(v___x_4234_, 1);
lean_ctor_set(v___x_4234_, 1, v_init_4197_);
v___x_4237_ = v___x_4234_;
goto v_reusejp_4236_;
}
else
{
lean_object* v_reuseFailAlloc_4238_; 
v_reuseFailAlloc_4238_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4238_, 0, v_fst_4232_);
lean_ctor_set(v_reuseFailAlloc_4238_, 1, v_init_4197_);
v___x_4237_ = v_reuseFailAlloc_4238_;
goto v_reusejp_4236_;
}
v_reusejp_4236_:
{
v_s_4223_ = v___x_4237_;
goto v___jp_4222_;
}
}
}
else
{
lean_dec(v_entry_x3f_4220_);
v_s_4223_ = v_init_4197_;
goto v___jp_4222_;
}
v___jp_4222_:
{
lean_object* v___x_4224_; lean_object* v___x_4225_; lean_object* v___x_4226_; uint8_t v___x_4227_; 
v___x_4224_ = lean_thunk_get_own(v_children_4221_);
lean_dec_ref(v_children_4221_);
v___x_4225_ = lean_unsigned_to_nat(0u);
v___x_4226_ = lean_array_get_size(v___x_4224_);
v___x_4227_ = lean_nat_dec_lt(v___x_4225_, v___x_4226_);
if (v___x_4227_ == 0)
{
lean_dec(v___x_4224_);
return v_s_4223_;
}
else
{
size_t v___x_4228_; size_t v___x_4229_; lean_object* v___x_4230_; 
v___x_4228_ = ((size_t)0ULL);
v___x_4229_ = lean_usize_of_nat(v___x_4226_);
v___x_4230_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg(v___x_4224_, v___x_4228_, v___x_4229_, v_s_4223_);
lean_dec(v___x_4224_);
return v___x_4230_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg(lean_object* v_as_4241_, size_t v_i_4242_, size_t v_stop_4243_, lean_object* v_b_4244_){
_start:
{
uint8_t v___x_4245_; 
v___x_4245_ = lean_usize_dec_eq(v_i_4242_, v_stop_4243_);
if (v___x_4245_ == 0)
{
lean_object* v___x_4246_; lean_object* v___x_4247_; size_t v___x_4248_; size_t v___x_4249_; 
v___x_4246_ = lean_array_uget_borrowed(v_as_4241_, v_i_4242_);
lean_inc(v___x_4246_);
v___x_4247_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0___redArg(v___x_4246_, v_b_4244_);
v___x_4248_ = ((size_t)1ULL);
v___x_4249_ = lean_usize_add(v_i_4242_, v___x_4248_);
v_i_4242_ = v___x_4249_;
v_b_4244_ = v___x_4247_;
goto _start;
}
else
{
return v_b_4244_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_as_4251_, lean_object* v_i_4252_, lean_object* v_stop_4253_, lean_object* v_b_4254_){
_start:
{
size_t v_i_boxed_4255_; size_t v_stop_boxed_4256_; lean_object* v_res_4257_; 
v_i_boxed_4255_ = lean_unbox_usize(v_i_4252_);
lean_dec(v_i_4252_);
v_stop_boxed_4256_ = lean_unbox_usize(v_stop_4253_);
lean_dec(v_stop_4253_);
v_res_4257_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg(v_as_4251_, v_i_boxed_4255_, v_stop_boxed_4256_, v_b_4254_);
lean_dec_ref(v_as_4251_);
return v_res_4257_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0___redArg(lean_object* v_t_4258_, lean_object* v_init_4259_){
_start:
{
lean_object* v_tree_4260_; lean_object* v___x_4261_; 
v_tree_4260_ = lean_ctor_get(v_t_4258_, 1);
lean_inc_ref(v_tree_4260_);
lean_dec_ref(v_t_4258_);
v___x_4261_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0___redArg(v_tree_4260_, v_init_4259_);
return v___x_4261_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_values___redArg(lean_object* v_t_4262_){
_start:
{
lean_object* v___x_4263_; lean_object* v___x_4264_; 
v___x_4263_ = lean_box(0);
v___x_4264_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0___redArg(v_t_4262_, v___x_4263_);
return v___x_4264_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_values(lean_object* v_00_u03b1_4265_, lean_object* v_t_4266_){
_start:
{
lean_object* v___x_4267_; 
v___x_4267_ = l_Lean_ImportedConsts_values___redArg(v_t_4266_);
return v___x_4267_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0(lean_object* v_00_u03b1_4268_, lean_object* v_t_4269_, lean_object* v_init_4270_){
_start:
{
lean_object* v___x_4271_; 
v___x_4271_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0___redArg(v_t_4269_, v_init_4270_);
return v___x_4271_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0(lean_object* v_00_u03b1_4272_, lean_object* v_t_4273_, lean_object* v_init_4274_){
_start:
{
lean_object* v___x_4275_; 
v___x_4275_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0___redArg(v_t_4273_, v_init_4274_);
return v___x_4275_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_4276_, lean_object* v_t_4277_, lean_object* v_init_4278_){
_start:
{
lean_object* v___x_4279_; 
v___x_4279_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1___redArg(v_t_4277_, v_init_4278_);
return v___x_4279_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_4280_, lean_object* v_as_4281_, size_t v_i_4282_, size_t v_stop_4283_, lean_object* v_b_4284_){
_start:
{
lean_object* v___x_4285_; 
v___x_4285_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg(v_as_4281_, v_i_4282_, v_stop_4283_, v_b_4284_);
return v___x_4285_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_4286_, lean_object* v_as_4287_, lean_object* v_i_4288_, lean_object* v_stop_4289_, lean_object* v_b_4290_){
_start:
{
size_t v_i_boxed_4291_; size_t v_stop_boxed_4292_; lean_object* v_res_4293_; 
v_i_boxed_4291_ = lean_unbox_usize(v_i_4288_);
lean_dec(v_i_4288_);
v_stop_boxed_4292_ = lean_unbox_usize(v_stop_4289_);
lean_dec(v_stop_4289_);
v_res_4293_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2(v_00_u03b1_4286_, v_as_4287_, v_i_boxed_4291_, v_stop_boxed_4292_, v_b_4290_);
lean_dec_ref(v_as_4287_);
return v_res_4293_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_4294_, lean_object* v_as_4295_, size_t v_i_4296_, size_t v_stop_4297_, lean_object* v_b_4298_){
_start:
{
lean_object* v___x_4299_; 
v___x_4299_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg(v_as_4295_, v_i_4296_, v_stop_4297_, v_b_4298_);
return v___x_4299_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_4300_, lean_object* v_as_4301_, lean_object* v_i_4302_, lean_object* v_stop_4303_, lean_object* v_b_4304_){
_start:
{
size_t v_i_boxed_4305_; size_t v_stop_boxed_4306_; lean_object* v_res_4307_; 
v_i_boxed_4305_ = lean_unbox_usize(v_i_4302_);
lean_dec(v_i_4302_);
v_stop_boxed_4306_ = lean_unbox_usize(v_stop_4303_);
lean_dec(v_stop_4303_);
v_res_4307_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_4300_, v_as_4301_, v_i_boxed_4305_, v_stop_boxed_4306_, v_b_4304_);
lean_dec_ref(v_as_4301_);
return v_res_4307_;
}
}
static lean_object* _init_l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_4311_; lean_object* v___x_4312_; lean_object* v___x_4313_; lean_object* v___x_4314_; lean_object* v___x_4315_; lean_object* v___x_4316_; 
v___x_4311_ = ((lean_object*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__2));
v___x_4312_ = lean_unsigned_to_nat(14u);
v___x_4313_ = lean_unsigned_to_nat(22u);
v___x_4314_ = ((lean_object*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__1));
v___x_4315_ = ((lean_object*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__0));
v___x_4316_ = l_mkPanicMessageWithDecl(v___x_4315_, v___x_4314_, v___x_4313_, v___x_4312_, v___x_4311_);
return v___x_4316_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0(lean_object* v_inst_4317_, lean_object* v_t_4318_, lean_object* v_n_4319_, lean_object* v_x_4320_){
_start:
{
lean_object* v___x_4321_; 
v___x_4321_ = l_Lean_ImportedConsts_find_x3f___redArg(v_t_4318_, v_n_4319_);
if (!lean_is_scalar(v___x_4321_))
{
lean_object* v_val_4324_; 
v_val_4324_ = lean_ctor_get(v___x_4321_, 0);
lean_inc(v_val_4324_);
lean_dec_ref_known(v___x_4321_, 1);
return v_val_4324_;
}
else
{
lean_object* v___x_4322_; lean_object* v___x_4323_; 
v___x_4322_ = lean_obj_once(&l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__3, &l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__3_once, _init_l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__3);
v___x_4323_ = l_panic___redArg(v_inst_4317_, v___x_4322_);
return v___x_4323_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___boxed(lean_object* v_inst_4325_, lean_object* v_t_4326_, lean_object* v_n_4327_, lean_object* v_x_4328_){
_start:
{
lean_object* v_res_4329_; 
v_res_4329_ = l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0(v_inst_4325_, v_t_4326_, v_n_4327_, v_x_4328_);
lean_dec(v_inst_4325_);
return v_res_4329_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__1(lean_object* v_inst_4330_, lean_object* v_xs_4331_, lean_object* v_i_4332_){
_start:
{
lean_object* v___x_4333_; 
v___x_4333_ = l_Lean_ImportedConsts_find_x3f___redArg(v_xs_4331_, v_i_4332_);
if (!lean_is_scalar(v___x_4333_))
{
lean_object* v_val_4335_; 
v_val_4335_ = lean_ctor_get(v___x_4333_, 0);
lean_inc(v_val_4335_);
lean_dec_ref_known(v___x_4333_, 1);
return v_val_4335_;
}
else
{
lean_object* v___x_4334_; 
v___x_4334_ = l_outOfBounds___redArg(v_inst_4330_);
return v___x_4334_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__1___boxed(lean_object* v_inst_4336_, lean_object* v_xs_4337_, lean_object* v_i_4338_){
_start:
{
lean_object* v_res_4339_; 
v_res_4339_ = l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__1(v_inst_4336_, v_xs_4337_, v_i_4338_);
lean_dec(v_inst_4336_);
return v_res_4339_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg(lean_object* v_inst_4342_){
_start:
{
lean_object* v___f_4343_; lean_object* v___f_4344_; lean_object* v___f_4345_; lean_object* v___x_4346_; 
v___f_4343_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_4343_, 0, v_inst_4342_);
v___f_4344_ = ((lean_object*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___closed__0));
v___f_4345_ = ((lean_object*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___closed__1));
v___x_4346_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4346_, 0, v___f_4343_);
lean_ctor_set(v___x_4346_, 1, v___f_4344_);
lean_ctor_set(v___x_4346_, 2, v___f_4345_);
return v___x_4346_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited(lean_object* v_00_u03b1_4347_, lean_object* v_inst_4348_){
_start:
{
lean_object* v___x_4349_; 
v___x_4349_ = l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg(v_inst_4348_);
return v___x_4349_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg___lam__0(lean_object* v_f_4350_, lean_object* v_n_4351_, lean_object* v_v_4352_){
_start:
{
lean_object* v___x_4353_; lean_object* v___x_4354_; 
v___x_4353_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4353_, 0, v_n_4351_);
lean_ctor_set(v___x_4353_, 1, v_v_4352_);
v___x_4354_ = lean_apply_1(v_f_4350_, v___x_4353_);
return v___x_4354_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg___lam__1(lean_object* v_inst_4355_, lean_object* v_t_4356_, lean_object* v_f_4357_){
_start:
{
lean_object* v___f_4358_; lean_object* v___x_4359_; 
v___f_4358_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg___lam__0), 3, 1);
lean_closure_set(v___f_4358_, 0, v_f_4357_);
v___x_4359_ = l_Lean_ImportedConsts_forM___redArg(v_inst_4355_, v_t_4356_, v___f_4358_);
return v___x_4359_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg(lean_object* v_inst_4360_){
_start:
{
lean_object* v___f_4361_; 
v___f_4361_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg___lam__1), 3, 1);
lean_closure_set(v___f_4361_, 0, v_inst_4360_);
return v___f_4361_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForMProdNameOfMonad(lean_object* v_m_4362_, lean_object* v_00_u03b1_4363_, lean_object* v_inst_4364_){
_start:
{
lean_object* v___f_4365_; 
v___f_4365_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg___lam__1), 3, 1);
lean_closure_set(v___f_4365_, 0, v_inst_4364_);
return v___f_4365_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__0(lean_object* v_toPure_4366_, lean_object* v_____do__lift_4367_){
_start:
{
if (lean_ptr_tag(v_____do__lift_4367_) == 0)
{
lean_object* v_a_4368_; lean_object* v___x_4369_; 
v_a_4368_ = lean_ctor_get(v_____do__lift_4367_, 0);
lean_inc(v_a_4368_);
lean_dec_ref_known(v_____do__lift_4367_, 1);
v___x_4369_ = lean_apply_2(v_toPure_4366_, lean_box(0), v_a_4368_);
return v___x_4369_;
}
else
{
lean_object* v_a_4370_; lean_object* v_snd_4371_; lean_object* v___x_4372_; 
v_a_4370_ = lean_ctor_get(v_____do__lift_4367_, 0);
lean_inc(v_a_4370_);
lean_dec_ref_known(v_____do__lift_4367_, 1);
v_snd_4371_ = lean_ctor_get(v_a_4370_, 1);
lean_inc(v_snd_4371_);
lean_dec(v_a_4370_);
v___x_4372_ = lean_apply_2(v_toPure_4366_, lean_box(0), v_snd_4371_);
return v___x_4372_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__1(lean_object* v_toPure_4373_, lean_object* v_____do__lift_4374_){
_start:
{
if (lean_ptr_tag(v_____do__lift_4374_) == 0)
{
lean_object* v_a_4375_; lean_object* v___x_4377_; uint8_t v_isShared_4378_; uint8_t v_isSharedCheck_4383_; 
v_a_4375_ = lean_ctor_get(v_____do__lift_4374_, 0);
v_isSharedCheck_4383_ = !lean_is_exclusive(v_____do__lift_4374_);
if (v_isSharedCheck_4383_ == 0)
{
v___x_4377_ = v_____do__lift_4374_;
v_isShared_4378_ = v_isSharedCheck_4383_;
goto v_resetjp_4376_;
}
else
{
lean_inc(v_a_4375_);
lean_dec(v_____do__lift_4374_);
v___x_4377_ = lean_box(0);
v_isShared_4378_ = v_isSharedCheck_4383_;
goto v_resetjp_4376_;
}
v_resetjp_4376_:
{
lean_object* v___x_4380_; 
if (v_isShared_4378_ == 0)
{
v___x_4380_ = v___x_4377_;
goto v_reusejp_4379_;
}
else
{
lean_object* v_reuseFailAlloc_4382_; 
v_reuseFailAlloc_4382_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4382_, 0, v_a_4375_);
v___x_4380_ = v_reuseFailAlloc_4382_;
goto v_reusejp_4379_;
}
v_reusejp_4379_:
{
lean_object* v___x_4381_; 
v___x_4381_ = lean_apply_2(v_toPure_4373_, lean_box(0), v___x_4380_);
return v___x_4381_;
}
}
}
else
{
lean_object* v_a_4384_; lean_object* v___x_4386_; uint8_t v_isShared_4387_; uint8_t v_isSharedCheck_4394_; 
v_a_4384_ = lean_ctor_get(v_____do__lift_4374_, 0);
v_isSharedCheck_4394_ = !lean_is_exclusive(v_____do__lift_4374_);
if (v_isSharedCheck_4394_ == 0)
{
v___x_4386_ = v_____do__lift_4374_;
v_isShared_4387_ = v_isSharedCheck_4394_;
goto v_resetjp_4385_;
}
else
{
lean_inc(v_a_4384_);
lean_dec(v_____do__lift_4374_);
v___x_4386_ = lean_box(0);
v_isShared_4387_ = v_isSharedCheck_4394_;
goto v_resetjp_4385_;
}
v_resetjp_4385_:
{
lean_object* v___x_4388_; lean_object* v___x_4389_; lean_object* v___x_4391_; 
v___x_4388_ = lean_box(0);
v___x_4389_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4389_, 0, v___x_4388_);
lean_ctor_set(v___x_4389_, 1, v_a_4384_);
if (v_isShared_4387_ == 0)
{
lean_ctor_set(v___x_4386_, 0, v___x_4389_);
v___x_4391_ = v___x_4386_;
goto v_reusejp_4390_;
}
else
{
lean_object* v_reuseFailAlloc_4393_; 
v_reuseFailAlloc_4393_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4393_, 0, v___x_4389_);
v___x_4391_ = v_reuseFailAlloc_4393_;
goto v_reusejp_4390_;
}
v_reusejp_4390_:
{
lean_object* v___x_4392_; 
v___x_4392_ = lean_apply_2(v_toPure_4373_, lean_box(0), v___x_4391_);
return v___x_4392_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__2(lean_object* v___y_4395_, lean_object* v_toBind_4396_, lean_object* v___f_4397_, lean_object* v_n_4398_, lean_object* v_v_4399_, lean_object* v___y_4400_){
_start:
{
lean_object* v___x_4401_; lean_object* v___x_4402_; lean_object* v___x_4403_; 
v___x_4401_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4401_, 0, v_n_4398_);
lean_ctor_set(v___x_4401_, 1, v_v_4399_);
v___x_4402_ = lean_apply_2(v___y_4395_, v___x_4401_, v___y_4400_);
v___x_4403_ = lean_apply_4(v_toBind_4396_, lean_box(0), lean_box(0), v___x_4402_, v___f_4397_);
return v___x_4403_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__3(lean_object* v_inst_4404_, lean_object* v_00_u03b2_4405_, lean_object* v___y_4406_, lean_object* v___y_4407_, lean_object* v___y_4408_){
_start:
{
lean_object* v___f_4409_; lean_object* v___f_4410_; lean_object* v___f_4411_; lean_object* v___f_4412_; lean_object* v___x_4413_; lean_object* v___x_4414_; lean_object* v___x_4415_; lean_object* v___x_4416_; lean_object* v___x_4417_; lean_object* v___x_4418_; lean_object* v___f_4419_; lean_object* v___f_4420_; lean_object* v___f_4421_; lean_object* v___f_4422_; lean_object* v___x_4423_; lean_object* v___x_4424_; lean_object* v___x_4425_; lean_object* v___x_4426_; lean_object* v___x_4427_; lean_object* v___x_4428_; lean_object* v_toApplicative_4429_; lean_object* v_toBind_4430_; lean_object* v_toPure_4431_; lean_object* v___f_4432_; lean_object* v___f_4433_; lean_object* v___f_4434_; lean_object* v___x_138__overap_4435_; lean_object* v___x_4436_; lean_object* v___x_4437_; 
lean_inc_ref_n(v_inst_4404_, 7);
v___f_4409_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__1), 5, 1);
lean_closure_set(v___f_4409_, 0, v_inst_4404_);
v___f_4410_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__4), 5, 1);
lean_closure_set(v___f_4410_, 0, v_inst_4404_);
v___f_4411_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__7), 5, 1);
lean_closure_set(v___f_4411_, 0, v_inst_4404_);
v___f_4412_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__9), 5, 1);
lean_closure_set(v___f_4412_, 0, v_inst_4404_);
v___x_4413_ = lean_alloc_closure((void*)(l_ExceptT_map), 7, 3);
lean_closure_set(v___x_4413_, 0, lean_box(0));
lean_closure_set(v___x_4413_, 1, lean_box(0));
lean_closure_set(v___x_4413_, 2, v_inst_4404_);
v___x_4414_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4414_, 0, v___x_4413_);
lean_ctor_set(v___x_4414_, 1, v___f_4409_);
v___x_4415_ = lean_alloc_closure((void*)(l_ExceptT_pure), 5, 3);
lean_closure_set(v___x_4415_, 0, lean_box(0));
lean_closure_set(v___x_4415_, 1, lean_box(0));
lean_closure_set(v___x_4415_, 2, v_inst_4404_);
v___x_4416_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4416_, 0, v___x_4414_);
lean_ctor_set(v___x_4416_, 1, v___x_4415_);
lean_ctor_set(v___x_4416_, 2, v___f_4410_);
lean_ctor_set(v___x_4416_, 3, v___f_4411_);
lean_ctor_set(v___x_4416_, 4, v___f_4412_);
v___x_4417_ = lean_alloc_closure((void*)(l_ExceptT_bind), 7, 3);
lean_closure_set(v___x_4417_, 0, lean_box(0));
lean_closure_set(v___x_4417_, 1, lean_box(0));
lean_closure_set(v___x_4417_, 2, v_inst_4404_);
v___x_4418_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4418_, 0, v___x_4416_);
lean_ctor_set(v___x_4418_, 1, v___x_4417_);
lean_inc_ref_n(v___x_4418_, 6);
v___f_4419_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_4419_, 0, v___x_4418_);
v___f_4420_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_4420_, 0, v___x_4418_);
v___f_4421_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_4421_, 0, v___x_4418_);
v___f_4422_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_4422_, 0, v___x_4418_);
v___x_4423_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_4423_, 0, lean_box(0));
lean_closure_set(v___x_4423_, 1, lean_box(0));
lean_closure_set(v___x_4423_, 2, v___x_4418_);
v___x_4424_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4424_, 0, v___x_4423_);
lean_ctor_set(v___x_4424_, 1, v___f_4419_);
v___x_4425_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_4425_, 0, lean_box(0));
lean_closure_set(v___x_4425_, 1, lean_box(0));
lean_closure_set(v___x_4425_, 2, v___x_4418_);
v___x_4426_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4426_, 0, v___x_4424_);
lean_ctor_set(v___x_4426_, 1, v___x_4425_);
lean_ctor_set(v___x_4426_, 2, v___f_4420_);
lean_ctor_set(v___x_4426_, 3, v___f_4421_);
lean_ctor_set(v___x_4426_, 4, v___f_4422_);
v___x_4427_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_4427_, 0, lean_box(0));
lean_closure_set(v___x_4427_, 1, lean_box(0));
lean_closure_set(v___x_4427_, 2, v___x_4418_);
v___x_4428_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4428_, 0, v___x_4426_);
lean_ctor_set(v___x_4428_, 1, v___x_4427_);
v_toApplicative_4429_ = lean_ctor_get(v_inst_4404_, 0);
lean_inc_ref(v_toApplicative_4429_);
v_toBind_4430_ = lean_ctor_get(v_inst_4404_, 1);
lean_inc_n(v_toBind_4430_, 2);
lean_dec_ref(v_inst_4404_);
v_toPure_4431_ = lean_ctor_get(v_toApplicative_4429_, 1);
lean_inc_n(v_toPure_4431_, 2);
lean_dec_ref(v_toApplicative_4429_);
v___f_4432_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__0), 2, 1);
lean_closure_set(v___f_4432_, 0, v_toPure_4431_);
v___f_4433_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__1), 2, 1);
lean_closure_set(v___f_4433_, 0, v_toPure_4431_);
v___f_4434_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__2), 6, 3);
lean_closure_set(v___f_4434_, 0, v___y_4408_);
lean_closure_set(v___f_4434_, 1, v_toBind_4430_);
lean_closure_set(v___f_4434_, 2, v___f_4433_);
v___x_138__overap_4435_ = l_Lean_ImportedConsts_forM___redArg(v___x_4428_, v___y_4406_, v___f_4434_);
v___x_4436_ = lean_apply_1(v___x_138__overap_4435_, v___y_4407_);
v___x_4437_ = lean_apply_4(v_toBind_4430_, lean_box(0), lean_box(0), v___x_4436_, v___f_4432_);
return v___x_4437_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg(lean_object* v_inst_4438_){
_start:
{
lean_object* v___f_4439_; 
v___f_4439_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__3), 5, 1);
lean_closure_set(v___f_4439_, 0, v_inst_4438_);
return v___f_4439_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad(lean_object* v_m_4440_, lean_object* v_00_u03b1_4441_, lean_object* v_inst_4442_){
_start:
{
lean_object* v___f_4443_; 
v___f_4443_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__3), 5, 1);
lean_closure_set(v___f_4443_, 0, v_inst_4442_);
return v___f_4443_;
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
