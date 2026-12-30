// Lean compiler output
// Module: Lean.Compiler.LCNF.Toposort
// Imports: public import Lean.Compiler.LCNF.CompilerM public import Lean.Compiler.LCNF.PassManager import Lean.Compiler.InitAttr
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
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
uint8_t l_Lean_Compiler_LCNF_Phase_toPurity(uint8_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_get_size(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* l_Nat_nextPowerOfTwo(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_getBuiltinInitFnNameFor_x3f(lean_object*, lean_object*);
lean_object* lean_get_init_fn_name_for(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__1_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__2_spec__5_spec__8_spec__10___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__2_spec__5_spec__8___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__2_spec__5___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_visitConst_spec__5_spec__9___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_visitConst_spec__5_spec__9___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_visitConst_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_visitConst_spec__5___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_visitConst(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_visitConsts(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_Code_forM_go___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__0_spec__1(uint8_t, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_Code_forM_go___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__0(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_visitConst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_visitConsts___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_Code_forM_go___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_Code_forM_go___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__3(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_visitConst_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_visitConst_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__1_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__2_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_visitConst_spec__5_spec__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_visitConst_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__2_spec__5_spec__8(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__2_spec__5_spec__8_spec__10(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_go_spec__0(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_go(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertMany___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_spec__1_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertMany___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_spec__1_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertMany___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_spec__1_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertMany___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_insertMany___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_insertMany___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_spec__1___boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort___closed__0;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertMany___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertMany___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_spec__1_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_toposortDecls(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_toposortDecls___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_toposortPass___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_toposortPass___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_toposortPass___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "toposort"};
static const lean_object* l_Lean_Compiler_LCNF_toposortPass___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_toposortPass___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_toposortPass___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_toposortPass___closed__0_value),LEAN_SCALAR_PTR_LITERAL(252, 7, 32, 82, 91, 245, 7, 246)}};
static const lean_object* l_Lean_Compiler_LCNF_toposortPass___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_toposortPass___closed__1_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_toposortPass___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t l_Lean_Compiler_LCNF_toposortPass___closed__2;
static lean_once_cell_t l_Lean_Compiler_LCNF_toposortPass___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_toposortPass___closed__3;
static lean_once_cell_t l_Lean_Compiler_LCNF_toposortPass___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_toposortPass___closed__4;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_toposortPass;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__3___redArg(lean_object* v_f_1_, lean_object* v_v_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_, lean_object* v___y_7_, lean_object* v___y_8_){
_start:
{
if (lean_ptr_tag(v_v_2_) == 0)
{
lean_object* v_code_10_; lean_object* v___x_11_; 
v_code_10_ = lean_ctor_get(v_v_2_, 0);
lean_inc_ref(v_code_10_);
lean_dec_ref_known(v_v_2_, 1);
lean_inc(v___y_8_);
lean_inc_ref(v___y_7_);
lean_inc(v___y_6_);
lean_inc_ref(v___y_5_);
lean_inc(v___y_4_);
lean_inc_ref(v___y_3_);
v___x_11_ = lean_apply_8(v_f_1_, v_code_10_, v___y_3_, v___y_4_, v___y_5_, v___y_6_, v___y_7_, v___y_8_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_11_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_11_);
lean_dec_ref(v___x_11_);
return _res;
}
else
{
lean_object* v___x_12_; uint8_t v_tag_13_; 
lean_dec_ref_known(v_v_2_, 1);
lean_dec_ref(v_f_1_);
v___x_12_ = lean_box(0);
v_tag_13_ = 0;
struct lean_results_1 _res = {v___x_12_, v_tag_13_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__3___redArg___boxed(lean_object* v_f_14_, lean_object* v_v_15_, lean_object* v___y_16_, lean_object* v___y_17_, lean_object* v___y_18_, lean_object* v___y_19_, lean_object* v___y_20_, lean_object* v___y_21_, lean_object* v___y_22_){
_start:
{
lean_object* v_res_23_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__3___redArg(v_f_14_, v_v_15_, v___y_16_, v___y_17_, v___y_18_, v___y_19_, v___y_20_, v___y_21_);
v_res_23_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_23_, 0, _res.v0);
}
lean_dec(v___y_21_);
lean_dec_ref(v___y_20_);
lean_dec(v___y_19_);
lean_dec_ref(v___y_18_);
lean_dec(v___y_17_);
lean_dec_ref(v___y_16_);
return v_res_23_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__1_spec__3___redArg(lean_object* v_a_24_, lean_object* v_x_25_){
_start:
{
if (!lean_is_scalar(v_x_25_))
{
lean_object* v_key_27_; lean_object* v_tail_28_; uint8_t v___x_29_; 
v_key_27_ = lean_ctor_get(v_x_25_, 0);
v_tail_28_ = lean_ctor_get(v_x_25_, 2);
v___x_29_ = lean_name_eq(v_key_27_, v_a_24_);
if (v___x_29_ == 0)
{
v_x_25_ = v_tail_28_;
goto _start;
}
else
{
return v___x_29_;
}
}
else
{
uint8_t v___x_26_; 
v___x_26_ = 0;
return v___x_26_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__1_spec__3___redArg___boxed(lean_object* v_a_31_, lean_object* v_x_32_){
_start:
{
uint8_t v_res_33_; lean_object* v_r_34_; 
v_res_33_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__1_spec__3___redArg(v_a_31_, v_x_32_);
lean_dec(v_x_32_);
lean_dec(v_a_31_);
v_r_34_ = lean_box(v_res_33_);
return v_r_34_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__2_spec__5_spec__8_spec__10___redArg(lean_object* v_x_35_, lean_object* v_x_36_){
_start:
{
if (!lean_is_scalar(v_x_36_))
{
lean_object* v_key_37_; lean_object* v_value_38_; lean_object* v_tail_39_; lean_object* v___x_41_; uint8_t v_isShared_42_; uint8_t v_isSharedCheck_65_; 
v_key_37_ = lean_ctor_get(v_x_36_, 0);
v_value_38_ = lean_ctor_get(v_x_36_, 1);
v_tail_39_ = lean_ctor_get(v_x_36_, 2);
v_isSharedCheck_65_ = !lean_is_exclusive(v_x_36_);
if (v_isSharedCheck_65_ == 0)
{
v___x_41_ = v_x_36_;
v_isShared_42_ = v_isSharedCheck_65_;
goto v_resetjp_40_;
}
else
{
lean_inc(v_tail_39_);
lean_inc(v_value_38_);
lean_inc(v_key_37_);
lean_dec(v_x_36_);
v___x_41_ = lean_box(0);
v_isShared_42_ = v_isSharedCheck_65_;
goto v_resetjp_40_;
}
v_resetjp_40_:
{
lean_object* v___x_43_; uint64_t v___y_45_; 
v___x_43_ = lean_array_get_size(v_x_35_);
if (lean_obj_tag(v_key_37_) == 0)
{
uint64_t v___x_63_; 
v___x_63_ = 1723ULL;
v___y_45_ = v___x_63_;
goto v___jp_44_;
}
else
{
uint64_t v_hash_64_; 
v_hash_64_ = lean_ctor_get_uint64(v_key_37_, sizeof(void*)*2);
v___y_45_ = v_hash_64_;
goto v___jp_44_;
}
v___jp_44_:
{
uint64_t v___x_46_; uint64_t v___x_47_; uint64_t v_fold_48_; uint64_t v___x_49_; uint64_t v___x_50_; uint64_t v___x_51_; size_t v___x_52_; size_t v___x_53_; size_t v___x_54_; size_t v___x_55_; size_t v___x_56_; lean_object* v___x_57_; lean_object* v___x_59_; 
v___x_46_ = 32ULL;
v___x_47_ = lean_uint64_shift_right(v___y_45_, v___x_46_);
v_fold_48_ = lean_uint64_xor(v___y_45_, v___x_47_);
v___x_49_ = 16ULL;
v___x_50_ = lean_uint64_shift_right(v_fold_48_, v___x_49_);
v___x_51_ = lean_uint64_xor(v_fold_48_, v___x_50_);
v___x_52_ = lean_uint64_to_usize(v___x_51_);
v___x_53_ = lean_usize_of_nat(v___x_43_);
v___x_54_ = ((size_t)1ULL);
v___x_55_ = lean_usize_sub(v___x_53_, v___x_54_);
v___x_56_ = lean_usize_land(v___x_52_, v___x_55_);
v___x_57_ = lean_array_uget_borrowed(v_x_35_, v___x_56_);
lean_inc(v___x_57_);
if (v_isShared_42_ == 0)
{
lean_ctor_set(v___x_41_, 2, v___x_57_);
v___x_59_ = v___x_41_;
goto v_reusejp_58_;
}
else
{
lean_object* v_reuseFailAlloc_62_; 
v_reuseFailAlloc_62_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_62_, 0, v_key_37_);
lean_ctor_set(v_reuseFailAlloc_62_, 1, v_value_38_);
lean_ctor_set(v_reuseFailAlloc_62_, 2, v___x_57_);
v___x_59_ = v_reuseFailAlloc_62_;
goto v_reusejp_58_;
}
v_reusejp_58_:
{
lean_object* v___x_60_; 
v___x_60_ = lean_array_uset(v_x_35_, v___x_56_, v___x_59_);
v_x_35_ = v___x_60_;
v_x_36_ = v_tail_39_;
goto _start;
}
}
}
}
else
{
return v_x_35_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__2_spec__5_spec__8___redArg(lean_object* v_i_66_, lean_object* v_source_67_, lean_object* v_target_68_){
_start:
{
lean_object* v___x_69_; uint8_t v___x_70_; 
v___x_69_ = lean_array_get_size(v_source_67_);
v___x_70_ = lean_nat_dec_lt(v_i_66_, v___x_69_);
if (v___x_70_ == 0)
{
lean_dec_ref(v_source_67_);
lean_dec(v_i_66_);
return v_target_68_;
}
else
{
lean_object* v_xs_71_; lean_object* v_es_72_; lean_object* v___x_73_; lean_object* v_source_74_; lean_object* v_target_75_; lean_object* v___x_76_; lean_object* v___x_77_; 
v_xs_71_ = lean_ensure_exclusive_array(v_source_67_);
v_es_72_ = lean_array_fget_borrowed(v_xs_71_, v_i_66_);
v___x_73_ = lean_box(0);
v_source_74_ = lean_array_fset_exclusive_no_dec(v_xs_71_, v_i_66_, v___x_73_);
v_target_75_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__2_spec__5_spec__8_spec__10___redArg(v_target_68_, v_es_72_);
v___x_76_ = lean_unsigned_to_nat(1u);
v___x_77_ = lean_nat_add(v_i_66_, v___x_76_);
lean_dec(v_i_66_);
v_i_66_ = v___x_77_;
v_source_67_ = v_source_74_;
v_target_68_ = v_target_75_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__2_spec__5___redArg(lean_object* v_data_79_){
_start:
{
lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v_nbuckets_82_; lean_object* v___x_83_; lean_object* v___x_84_; lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___x_87_; 
v___x_80_ = lean_array_get_size(v_data_79_);
v___x_81_ = lean_unsigned_to_nat(2u);
v_nbuckets_82_ = lean_nat_mul(v___x_80_, v___x_81_);
v___x_83_ = lean_unsigned_to_nat(0u);
v___x_84_ = lean_box(0);
v___x_85_ = lean_mk_array(v_nbuckets_82_, v___x_84_);
v___x_86_ = lean_array_propagate_mark(v_data_79_, v___x_85_);
v___x_87_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__2_spec__5_spec__8___redArg(v___x_83_, v_data_79_, v___x_86_);
return v___x_87_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__2___redArg(lean_object* v_m_88_, lean_object* v_a_89_, lean_object* v_b_90_){
_start:
{
lean_object* v_size_91_; lean_object* v_buckets_92_; lean_object* v___x_93_; uint64_t v___y_95_; 
v_size_91_ = lean_ctor_get(v_m_88_, 0);
v_buckets_92_ = lean_ctor_get(v_m_88_, 1);
v___x_93_ = lean_array_get_size(v_buckets_92_);
if (lean_obj_tag(v_a_89_) == 0)
{
uint64_t v___x_132_; 
v___x_132_ = 1723ULL;
v___y_95_ = v___x_132_;
goto v___jp_94_;
}
else
{
uint64_t v_hash_133_; 
v_hash_133_ = lean_ctor_get_uint64(v_a_89_, sizeof(void*)*2);
v___y_95_ = v_hash_133_;
goto v___jp_94_;
}
v___jp_94_:
{
uint64_t v___x_96_; uint64_t v___x_97_; uint64_t v_fold_98_; uint64_t v___x_99_; uint64_t v___x_100_; uint64_t v___x_101_; size_t v___x_102_; size_t v___x_103_; size_t v___x_104_; size_t v___x_105_; size_t v___x_106_; lean_object* v_bkt_107_; uint8_t v___x_108_; 
v___x_96_ = 32ULL;
v___x_97_ = lean_uint64_shift_right(v___y_95_, v___x_96_);
v_fold_98_ = lean_uint64_xor(v___y_95_, v___x_97_);
v___x_99_ = 16ULL;
v___x_100_ = lean_uint64_shift_right(v_fold_98_, v___x_99_);
v___x_101_ = lean_uint64_xor(v_fold_98_, v___x_100_);
v___x_102_ = lean_uint64_to_usize(v___x_101_);
v___x_103_ = lean_usize_of_nat(v___x_93_);
v___x_104_ = ((size_t)1ULL);
v___x_105_ = lean_usize_sub(v___x_103_, v___x_104_);
v___x_106_ = lean_usize_land(v___x_102_, v___x_105_);
v_bkt_107_ = lean_array_uget_borrowed(v_buckets_92_, v___x_106_);
v___x_108_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__1_spec__3___redArg(v_a_89_, v_bkt_107_);
if (v___x_108_ == 0)
{
lean_object* v___x_110_; uint8_t v_isShared_111_; uint8_t v_isSharedCheck_129_; 
lean_inc_ref(v_buckets_92_);
lean_inc(v_size_91_);
v_isSharedCheck_129_ = !lean_is_exclusive(v_m_88_);
if (v_isSharedCheck_129_ == 0)
{
lean_object* v_unused_130_; lean_object* v_unused_131_; 
v_unused_130_ = lean_ctor_get(v_m_88_, 1);
lean_dec(v_unused_130_);
v_unused_131_ = lean_ctor_get(v_m_88_, 0);
lean_dec(v_unused_131_);
v___x_110_ = v_m_88_;
v_isShared_111_ = v_isSharedCheck_129_;
goto v_resetjp_109_;
}
else
{
lean_dec(v_m_88_);
v___x_110_ = lean_box(0);
v_isShared_111_ = v_isSharedCheck_129_;
goto v_resetjp_109_;
}
v_resetjp_109_:
{
lean_object* v___x_112_; lean_object* v_size_x27_113_; lean_object* v___x_114_; lean_object* v_buckets_x27_115_; lean_object* v___x_116_; lean_object* v___x_117_; lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; uint8_t v___x_121_; 
v___x_112_ = lean_unsigned_to_nat(1u);
v_size_x27_113_ = lean_nat_add(v_size_91_, v___x_112_);
lean_dec(v_size_91_);
lean_inc(v_bkt_107_);
v___x_114_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_114_, 0, v_a_89_);
lean_ctor_set(v___x_114_, 1, v_b_90_);
lean_ctor_set(v___x_114_, 2, v_bkt_107_);
v_buckets_x27_115_ = lean_array_uset(v_buckets_92_, v___x_106_, v___x_114_);
v___x_116_ = lean_unsigned_to_nat(4u);
v___x_117_ = lean_nat_mul(v_size_x27_113_, v___x_116_);
v___x_118_ = lean_unsigned_to_nat(3u);
v___x_119_ = lean_nat_div(v___x_117_, v___x_118_);
lean_dec(v___x_117_);
v___x_120_ = lean_array_get_size(v_buckets_x27_115_);
v___x_121_ = lean_nat_dec_le(v___x_119_, v___x_120_);
lean_dec(v___x_119_);
if (v___x_121_ == 0)
{
lean_object* v_val_122_; lean_object* v___x_124_; 
v_val_122_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__2_spec__5___redArg(v_buckets_x27_115_);
if (v_isShared_111_ == 0)
{
lean_ctor_set(v___x_110_, 1, v_val_122_);
lean_ctor_set(v___x_110_, 0, v_size_x27_113_);
v___x_124_ = v___x_110_;
goto v_reusejp_123_;
}
else
{
lean_object* v_reuseFailAlloc_125_; 
v_reuseFailAlloc_125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_125_, 0, v_size_x27_113_);
lean_ctor_set(v_reuseFailAlloc_125_, 1, v_val_122_);
v___x_124_ = v_reuseFailAlloc_125_;
goto v_reusejp_123_;
}
v_reusejp_123_:
{
return v___x_124_;
}
}
else
{
lean_object* v___x_127_; 
if (v_isShared_111_ == 0)
{
lean_ctor_set(v___x_110_, 1, v_buckets_x27_115_);
lean_ctor_set(v___x_110_, 0, v_size_x27_113_);
v___x_127_ = v___x_110_;
goto v_reusejp_126_;
}
else
{
lean_object* v_reuseFailAlloc_128_; 
v_reuseFailAlloc_128_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_128_, 0, v_size_x27_113_);
lean_ctor_set(v_reuseFailAlloc_128_, 1, v_buckets_x27_115_);
v___x_127_ = v_reuseFailAlloc_128_;
goto v_reusejp_126_;
}
v_reusejp_126_:
{
return v___x_127_;
}
}
}
}
else
{
lean_dec(v_b_90_);
lean_dec(v_a_89_);
return v_m_88_;
}
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__1___redArg(lean_object* v_m_134_, lean_object* v_a_135_){
_start:
{
lean_object* v_buckets_136_; lean_object* v___x_137_; uint64_t v___y_139_; 
v_buckets_136_ = lean_ctor_get(v_m_134_, 1);
v___x_137_ = lean_array_get_size(v_buckets_136_);
if (lean_obj_tag(v_a_135_) == 0)
{
uint64_t v___x_153_; 
v___x_153_ = 1723ULL;
v___y_139_ = v___x_153_;
goto v___jp_138_;
}
else
{
uint64_t v_hash_154_; 
v_hash_154_ = lean_ctor_get_uint64(v_a_135_, sizeof(void*)*2);
v___y_139_ = v_hash_154_;
goto v___jp_138_;
}
v___jp_138_:
{
uint64_t v___x_140_; uint64_t v___x_141_; uint64_t v_fold_142_; uint64_t v___x_143_; uint64_t v___x_144_; uint64_t v___x_145_; size_t v___x_146_; size_t v___x_147_; size_t v___x_148_; size_t v___x_149_; size_t v___x_150_; lean_object* v___x_151_; uint8_t v___x_152_; 
v___x_140_ = 32ULL;
v___x_141_ = lean_uint64_shift_right(v___y_139_, v___x_140_);
v_fold_142_ = lean_uint64_xor(v___y_139_, v___x_141_);
v___x_143_ = 16ULL;
v___x_144_ = lean_uint64_shift_right(v_fold_142_, v___x_143_);
v___x_145_ = lean_uint64_xor(v_fold_142_, v___x_144_);
v___x_146_ = lean_uint64_to_usize(v___x_145_);
v___x_147_ = lean_usize_of_nat(v___x_137_);
v___x_148_ = ((size_t)1ULL);
v___x_149_ = lean_usize_sub(v___x_147_, v___x_148_);
v___x_150_ = lean_usize_land(v___x_146_, v___x_149_);
v___x_151_ = lean_array_uget_borrowed(v_buckets_136_, v___x_150_);
v___x_152_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__1_spec__3___redArg(v_a_135_, v___x_151_);
return v___x_152_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__1___redArg___boxed(lean_object* v_m_155_, lean_object* v_a_156_){
_start:
{
uint8_t v_res_157_; lean_object* v_r_158_; 
v_res_157_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__1___redArg(v_m_155_, v_a_156_);
lean_dec(v_a_156_);
lean_dec_ref(v_m_155_);
v_r_158_ = lean_box(v_res_157_);
return v_r_158_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_visitConst_spec__5_spec__9___redArg(lean_object* v_a_159_, lean_object* v_x_160_){
_start:
{
if (!lean_is_scalar(v_x_160_))
{
lean_object* v_key_162_; lean_object* v_value_163_; lean_object* v_tail_164_; uint8_t v___x_165_; 
v_key_162_ = lean_ctor_get(v_x_160_, 0);
v_value_163_ = lean_ctor_get(v_x_160_, 1);
v_tail_164_ = lean_ctor_get(v_x_160_, 2);
v___x_165_ = lean_name_eq(v_key_162_, v_a_159_);
if (v___x_165_ == 0)
{
v_x_160_ = v_tail_164_;
goto _start;
}
else
{
lean_object* v___x_167_; 
lean_inc(v_value_163_);
v___x_167_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_167_, 0, v_value_163_);
return v___x_167_;
}
}
else
{
lean_object* v___x_161_; 
v___x_161_ = lean_box(0);
return v___x_161_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_visitConst_spec__5_spec__9___redArg___boxed(lean_object* v_a_168_, lean_object* v_x_169_){
_start:
{
lean_object* v_res_170_; 
v_res_170_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_visitConst_spec__5_spec__9___redArg(v_a_168_, v_x_169_);
lean_dec(v_x_169_);
lean_dec(v_a_168_);
return v_res_170_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_visitConst_spec__5___redArg(lean_object* v_m_171_, lean_object* v_a_172_){
_start:
{
lean_object* v_buckets_173_; lean_object* v___x_174_; uint64_t v___y_176_; 
v_buckets_173_ = lean_ctor_get(v_m_171_, 1);
v___x_174_ = lean_array_get_size(v_buckets_173_);
if (lean_obj_tag(v_a_172_) == 0)
{
uint64_t v___x_190_; 
v___x_190_ = 1723ULL;
v___y_176_ = v___x_190_;
goto v___jp_175_;
}
else
{
uint64_t v_hash_191_; 
v_hash_191_ = lean_ctor_get_uint64(v_a_172_, sizeof(void*)*2);
v___y_176_ = v_hash_191_;
goto v___jp_175_;
}
v___jp_175_:
{
uint64_t v___x_177_; uint64_t v___x_178_; uint64_t v_fold_179_; uint64_t v___x_180_; uint64_t v___x_181_; uint64_t v___x_182_; size_t v___x_183_; size_t v___x_184_; size_t v___x_185_; size_t v___x_186_; size_t v___x_187_; lean_object* v___x_188_; lean_object* v___x_189_; 
v___x_177_ = 32ULL;
v___x_178_ = lean_uint64_shift_right(v___y_176_, v___x_177_);
v_fold_179_ = lean_uint64_xor(v___y_176_, v___x_178_);
v___x_180_ = 16ULL;
v___x_181_ = lean_uint64_shift_right(v_fold_179_, v___x_180_);
v___x_182_ = lean_uint64_xor(v_fold_179_, v___x_181_);
v___x_183_ = lean_uint64_to_usize(v___x_182_);
v___x_184_ = lean_usize_of_nat(v___x_174_);
v___x_185_ = ((size_t)1ULL);
v___x_186_ = lean_usize_sub(v___x_184_, v___x_185_);
v___x_187_ = lean_usize_land(v___x_183_, v___x_186_);
v___x_188_ = lean_array_uget_borrowed(v_buckets_173_, v___x_187_);
v___x_189_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_visitConst_spec__5_spec__9___redArg(v_a_172_, v___x_188_);
return v___x_189_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_visitConst_spec__5___redArg___boxed(lean_object* v_m_192_, lean_object* v_a_193_){
_start:
{
lean_object* v_res_194_; 
v_res_194_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_visitConst_spec__5___redArg(v_m_192_, v_a_193_);
lean_dec(v_a_193_);
lean_dec_ref(v_m_192_);
return v_res_194_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process___lam__0___boxed(lean_object* v_pu_195_, lean_object* v_x_196_, lean_object* v___y_197_, lean_object* v___y_198_, lean_object* v___y_199_, lean_object* v___y_200_, lean_object* v___y_201_, lean_object* v___y_202_, lean_object* v___y_203_){
_start:
{
uint8_t v_pu_boxed_204_; lean_object* v_res_205_; 
v_pu_boxed_204_ = lean_unbox(v_pu_195_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process___lam__0(v_pu_boxed_204_, v_x_196_, v___y_197_, v___y_198_, v___y_199_, v___y_200_, v___y_201_, v___y_202_);
v_res_205_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_205_, 0, _res.v0);
}
lean_dec(v___y_202_);
lean_dec_ref(v___y_201_);
lean_dec(v___y_200_);
lean_dec_ref(v___y_199_);
lean_dec(v___y_198_);
lean_dec_ref(v___y_197_);
lean_dec_ref(v_x_196_);
return v_res_205_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process(uint8_t v_pu_206_, lean_object* v_decl_207_, lean_object* v_a_208_, lean_object* v_a_209_, lean_object* v_a_210_, lean_object* v_a_211_, lean_object* v_a_212_, lean_object* v_a_213_){
_start:
{
lean_object* v___y_216_; lean_object* v___x_231_; lean_object* v___f_232_; lean_object* v___x_233_; lean_object* v_toSignature_234_; lean_object* v_seen_235_; lean_object* v_value_236_; lean_object* v_name_237_; uint8_t v___x_238_; 
v___x_231_ = lean_box(v_pu_206_);
v___f_232_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process___lam__0___boxed), 9, 1);
lean_closure_set(v___f_232_, 0, v___x_231_);
v___x_233_ = lean_st_ref_get(v_a_209_);
v_toSignature_234_ = lean_ctor_get(v_decl_207_, 0);
v_seen_235_ = lean_ctor_get(v___x_233_, 0);
lean_inc_ref(v_seen_235_);
lean_dec(v___x_233_);
v_value_236_ = lean_ctor_get(v_decl_207_, 1);
v_name_237_ = lean_ctor_get(v_toSignature_234_, 0);
v___x_238_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__1___redArg(v_seen_235_, v_name_237_);
lean_dec_ref(v_seen_235_);
if (v___x_238_ == 0)
{
lean_object* v___x_239_; lean_object* v_env_240_; lean_object* v___x_241_; lean_object* v_seen_242_; lean_object* v_order_243_; lean_object* v___x_245_; uint8_t v_isShared_246_; uint8_t v_isSharedCheck_263_; 
v___x_239_ = lean_st_ref_get(v_a_213_);
v_env_240_ = lean_ctor_get(v___x_239_, 0);
lean_inc_ref(v_env_240_);
lean_dec(v___x_239_);
v___x_241_ = lean_st_ref_take(v_a_209_);
v_seen_242_ = lean_ctor_get(v___x_241_, 0);
v_order_243_ = lean_ctor_get(v___x_241_, 1);
v_isSharedCheck_263_ = !lean_is_exclusive(v___x_241_);
if (v_isSharedCheck_263_ == 0)
{
v___x_245_ = v___x_241_;
v_isShared_246_ = v_isSharedCheck_263_;
goto v_resetjp_244_;
}
else
{
lean_inc(v_order_243_);
lean_inc(v_seen_242_);
lean_dec(v___x_241_);
v___x_245_ = lean_box(0);
v_isShared_246_ = v_isSharedCheck_263_;
goto v_resetjp_244_;
}
v_resetjp_244_:
{
lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v___x_250_; 
v___x_247_ = lean_box(0);
lean_inc(v_name_237_);
v___x_248_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__2___redArg(v_seen_242_, v_name_237_, v___x_247_);
if (v_isShared_246_ == 0)
{
lean_ctor_set(v___x_245_, 0, v___x_248_);
v___x_250_ = v___x_245_;
goto v_reusejp_249_;
}
else
{
lean_object* v_reuseFailAlloc_262_; 
v_reuseFailAlloc_262_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_262_, 0, v___x_248_);
lean_ctor_set(v_reuseFailAlloc_262_, 1, v_order_243_);
v___x_250_ = v_reuseFailAlloc_262_;
goto v_reusejp_249_;
}
v_reusejp_249_:
{
lean_object* v___x_251_; lean_object* v___y_252_; uint8_t v___y_253_; 
v___x_251_ = lean_st_ref_put(v_a_209_, v___x_250_);
lean_inc_ref(v_value_236_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__3___redArg(v___f_232_, v_value_236_, v_a_208_, v_a_209_, v_a_210_, v_a_211_, v_a_212_, v_a_213_);
v___y_252_ = _res.v0;
v___y_253_ = _res.v1;
}
if (v___y_253_ == 0)
{
lean_object* v_val_255_; lean_object* v___x_258_; 
lean_dec(v___y_252_);
lean_inc(v_name_237_);
v___x_258_ = l_Lean_getBuiltinInitFnNameFor_x3f(v_env_240_, v_name_237_);
if (!lean_is_scalar(v___x_258_))
{
lean_object* v_val_261_; 
lean_dec_ref(v_env_240_);
v_val_261_ = lean_ctor_get(v___x_258_, 0);
lean_inc(v_val_261_);
lean_dec_ref_known(v___x_258_, 1);
v_val_255_ = v_val_261_;
goto v___jp_254_;
}
else
{
lean_object* v___x_259_; 
v___x_259_ = lean_get_init_fn_name_for(v_env_240_, v_name_237_);
lean_dec_ref(v_env_240_);
if (lean_obj_tag(v___x_259_) == 1)
{
lean_object* v_val_260_; 
v_val_260_ = lean_ctor_get(v___x_259_, 0);
lean_inc(v_val_260_);
lean_dec_ref_known(v___x_259_, 1);
v_val_255_ = v_val_260_;
goto v___jp_254_;
}
else
{
lean_dec(v___x_259_);
v___y_216_ = v_a_209_;
goto v___jp_215_;
}
}
v___jp_254_:
{
lean_object* v___y_256_; uint8_t v___y_257_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_visitConst(v_pu_206_, v_val_255_, v_a_208_, v_a_209_, v_a_210_, v_a_211_, v_a_212_, v_a_213_);
v___y_256_ = _res.v0;
v___y_257_ = _res.v1;
}
lean_dec(v_val_255_);
if (v___y_257_ == 0)
{
lean_dec(v___y_256_);
v___y_216_ = v_a_209_;
goto v___jp_215_;
}
else
{
lean_dec_ref(v_decl_207_);
struct lean_results_1 _res = {v___y_256_, v___y_257_};
return _res;
}
}
}
else
{
lean_dec_ref(v_env_240_);
lean_dec_ref(v_decl_207_);
struct lean_results_1 _res = {v___y_252_, v___y_253_};
return _res;
}
}
}
}
else
{
lean_object* v___x_264_; uint8_t v_tag_265_; 
lean_dec_ref(v___f_232_);
lean_dec_ref(v_decl_207_);
v___x_264_ = lean_box(0);
v_tag_265_ = 0;
struct lean_results_1 _res = {v___x_264_, v_tag_265_};
return _res;
}
v___jp_215_:
{
lean_object* v___x_217_; lean_object* v_seen_218_; lean_object* v_order_219_; lean_object* v___x_221_; uint8_t v_isShared_222_; uint8_t v_isSharedCheck_230_; 
v___x_217_ = lean_st_ref_take(v___y_216_);
v_seen_218_ = lean_ctor_get(v___x_217_, 0);
v_order_219_ = lean_ctor_get(v___x_217_, 1);
v_isSharedCheck_230_ = !lean_is_exclusive(v___x_217_);
if (v_isSharedCheck_230_ == 0)
{
v___x_221_ = v___x_217_;
v_isShared_222_ = v_isSharedCheck_230_;
goto v_resetjp_220_;
}
else
{
lean_inc(v_order_219_);
lean_inc(v_seen_218_);
lean_dec(v___x_217_);
v___x_221_ = lean_box(0);
v_isShared_222_ = v_isSharedCheck_230_;
goto v_resetjp_220_;
}
v_resetjp_220_:
{
lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_226_; 
v___x_223_ = lean_box(0);
v___x_224_ = lean_array_push(v_order_219_, v_decl_207_);
if (v_isShared_222_ == 0)
{
lean_ctor_set(v___x_221_, 1, v___x_224_);
v___x_226_ = v___x_221_;
goto v_reusejp_225_;
}
else
{
lean_object* v_reuseFailAlloc_229_; 
v_reuseFailAlloc_229_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_229_, 0, v_seen_218_);
lean_ctor_set(v_reuseFailAlloc_229_, 1, v___x_224_);
v___x_226_ = v_reuseFailAlloc_229_;
goto v_reusejp_225_;
}
v_reusejp_225_:
{
lean_object* v___x_227_; uint8_t v_tag_228_; 
v___x_227_ = lean_st_ref_put(v___y_216_, v___x_226_);
v_tag_228_ = 0;
struct lean_results_1 _res = {v___x_223_, v_tag_228_};
return _res;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_visitConst(uint8_t v_pu_266_, lean_object* v_declName_267_, lean_object* v_a_268_, lean_object* v_a_269_, lean_object* v_a_270_, lean_object* v_a_271_, lean_object* v_a_272_, lean_object* v_a_273_){
_start:
{
lean_object* v___x_275_; 
v___x_275_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_visitConst_spec__5___redArg(v_a_268_, v_declName_267_);
if (lean_obj_tag(v___x_275_) == 1)
{
lean_object* v_val_276_; 
v_val_276_ = lean_ctor_get(v___x_275_, 0);
lean_inc(v_val_276_);
lean_dec_ref_known(v___x_275_, 1);
return l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process(v_pu_266_, v_val_276_, v_a_268_, v_a_269_, v_a_270_, v_a_271_, v_a_272_, v_a_273_);
}
else
{
lean_object* v___x_279_; uint8_t v_tag_280_; 
lean_dec(v___x_275_);
v___x_279_ = lean_box(0);
v_tag_280_ = 0;
struct lean_results_1 _res = {v___x_279_, v_tag_280_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_visitConsts(uint8_t v_pu_281_, lean_object* v_code_282_, lean_object* v_a_283_, lean_object* v_a_284_, lean_object* v_a_285_, lean_object* v_a_286_, lean_object* v_a_287_, lean_object* v_a_288_){
_start:
{
switch(lean_ptr_tag(v_code_282_))
{
case 14:
{
lean_object* v_fn_290_; 
v_fn_290_ = lean_ctor_get(v_code_282_, 1);
return l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_visitConst(v_pu_281_, v_fn_290_, v_a_283_, v_a_284_, v_a_285_, v_a_286_, v_a_287_, v_a_288_);
}
case 0:
{
lean_object* v_decl_293_; lean_object* v_value_294_; 
v_decl_293_ = lean_ctor_get(v_code_282_, 0);
v_value_294_ = lean_ctor_get(v_decl_293_, 3);
switch(lean_obj_tag(v_value_294_))
{
case 3:
{
lean_object* v_declName_295_; 
v_declName_295_ = lean_ctor_get(v_value_294_, 0);
return l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_visitConst(v_pu_281_, v_declName_295_, v_a_283_, v_a_284_, v_a_285_, v_a_286_, v_a_287_, v_a_288_);
}
case 9:
{
lean_object* v_fn_298_; 
v_fn_298_ = lean_ctor_get(v_value_294_, 0);
return l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_visitConst(v_pu_281_, v_fn_298_, v_a_283_, v_a_284_, v_a_285_, v_a_286_, v_a_287_, v_a_288_);
}
case 10:
{
lean_object* v_fn_301_; 
v_fn_301_ = lean_ctor_get(v_value_294_, 0);
return l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_visitConst(v_pu_281_, v_fn_301_, v_a_283_, v_a_284_, v_a_285_, v_a_286_, v_a_287_, v_a_288_);
}
default: 
{
lean_object* v___x_304_; uint8_t v_tag_305_; 
v___x_304_ = lean_box(0);
v_tag_305_ = 0;
struct lean_results_1 _res = {v___x_304_, v_tag_305_};
return _res;
}
}
}
default: 
{
lean_object* v___x_306_; uint8_t v_tag_307_; 
v___x_306_ = lean_box(0);
v_tag_307_ = 0;
struct lean_results_1 _res = {v___x_306_, v_tag_307_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_Code_forM_go___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__0_spec__1(uint8_t v_pu_308_, uint8_t v_pu_309_, lean_object* v_as_310_, size_t v_i_311_, size_t v_stop_312_, lean_object* v_b_313_, lean_object* v___y_314_, lean_object* v___y_315_, lean_object* v___y_316_, lean_object* v___y_317_, lean_object* v___y_318_, lean_object* v___y_319_){
_start:
{
lean_object* v___y_322_; uint8_t v___x_328_; 
v___x_328_ = lean_usize_dec_eq(v_i_311_, v_stop_312_);
if (v___x_328_ == 0)
{
lean_object* v___x_329_; 
v___x_329_ = lean_array_uget_borrowed(v_as_310_, v_i_311_);
switch(lean_obj_tag(v___x_329_))
{
case 0:
{
lean_object* v_code_330_; lean_object* v___x_331_; 
v_code_330_ = lean_ctor_get(v___x_329_, 2);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_Code_forM_go___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__0(v_pu_308_, v_pu_309_, v_code_330_, v___y_314_, v___y_315_, v___y_316_, v___y_317_, v___y_318_, v___y_319_);
v___x_331_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_331_, 0, _res.v0);
}
v___y_322_ = v___x_331_;
goto v___jp_321_;
}
case 1:
{
lean_object* v_code_332_; lean_object* v___x_333_; 
v_code_332_ = lean_ctor_get(v___x_329_, 1);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_Code_forM_go___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__0(v_pu_308_, v_pu_309_, v_code_332_, v___y_314_, v___y_315_, v___y_316_, v___y_317_, v___y_318_, v___y_319_);
v___x_333_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_333_, 0, _res.v0);
}
v___y_322_ = v___x_333_;
goto v___jp_321_;
}
case 2:
{
lean_object* v_code_334_; lean_object* v___x_335_; 
v_code_334_ = lean_ctor_get(v___x_329_, 0);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_Code_forM_go___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__0(v_pu_308_, v_pu_309_, v_code_334_, v___y_314_, v___y_315_, v___y_316_, v___y_317_, v___y_318_, v___y_319_);
v___x_335_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_335_, 0, _res.v0);
}
v___y_322_ = v___x_335_;
goto v___jp_321_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v_tag_336_; 
v_tag_336_ = 0;
struct lean_results_1 _res = {v_b_313_, v_tag_336_};
return _res;
}
v___jp_321_:
{
if (lean_ptr_tag(v___y_322_) == 0)
{
lean_object* v_a_323_; size_t v___x_324_; size_t v___x_325_; 
v_a_323_ = lean_ctor_get(v___y_322_, 0);
lean_inc(v_a_323_);
lean_dec_ref_known(v___y_322_, 1);
v___x_324_ = ((size_t)1ULL);
v___x_325_ = lean_usize_add(v_i_311_, v___x_324_);
v_i_311_ = v___x_325_;
v_b_313_ = v_a_323_;
goto _start;
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_322_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_322_);
lean_dec_ref(v___y_322_);
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_Code_forM_go___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__0(uint8_t v_pu_337_, uint8_t v_pu_338_, lean_object* v_c_339_, lean_object* v___y_340_, lean_object* v___y_341_, lean_object* v___y_342_, lean_object* v___y_343_, lean_object* v___y_344_, lean_object* v___y_345_){
_start:
{
lean_object* v___y_347_; uint8_t v___y_348_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_visitConsts(v_pu_337_, v_c_339_, v___y_340_, v___y_341_, v___y_342_, v___y_343_, v___y_344_, v___y_345_);
v___y_347_ = _res.v0;
v___y_348_ = _res.v1;
}
if (v___y_348_ == 0)
{
lean_dec(v___y_347_);
switch(lean_ptr_tag(v_c_339_))
{
case 0:
{
lean_object* v_k_349_; 
v_k_349_ = lean_ctor_get(v_c_339_, 1);
v_c_339_ = v_k_349_;
goto _start;
}
case 1:
{
lean_object* v_decl_352_; lean_object* v_k_353_; lean_object* v_value_354_; lean_object* v___y_355_; uint8_t v___y_356_; 
v_decl_352_ = lean_ctor_get(v_c_339_, 0);
v_k_353_ = lean_ctor_get(v_c_339_, 1);
v_value_354_ = lean_ctor_get(v_decl_352_, 4);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_Code_forM_go___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__0(v_pu_337_, v_pu_338_, v_value_354_, v___y_340_, v___y_341_, v___y_342_, v___y_343_, v___y_344_, v___y_345_);
v___y_355_ = _res.v0;
v___y_356_ = _res.v1;
}
if (v___y_356_ == 0)
{
lean_dec(v___y_355_);
v_c_339_ = v_k_353_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_355_, v___y_356_};
return _res;
}
}
case 2:
{
lean_object* v_decl_359_; lean_object* v_k_360_; lean_object* v_value_361_; lean_object* v___y_362_; uint8_t v___y_363_; 
v_decl_359_ = lean_ctor_get(v_c_339_, 0);
v_k_360_ = lean_ctor_get(v_c_339_, 1);
v_value_361_ = lean_ctor_get(v_decl_359_, 4);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_Code_forM_go___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__0(v_pu_337_, v_pu_338_, v_value_361_, v___y_340_, v___y_341_, v___y_342_, v___y_343_, v___y_344_, v___y_345_);
v___y_362_ = _res.v0;
v___y_363_ = _res.v1;
}
if (v___y_363_ == 0)
{
lean_dec(v___y_362_);
v_c_339_ = v_k_360_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_362_, v___y_363_};
return _res;
}
}
case 4:
{
lean_object* v_cases_366_; lean_object* v_alts_367_; lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___x_370_; uint8_t v___x_371_; 
v_cases_366_ = lean_ctor_get(v_c_339_, 0);
v_alts_367_ = lean_ctor_get(v_cases_366_, 3);
v___x_368_ = lean_unsigned_to_nat(0u);
v___x_369_ = lean_array_get_size(v_alts_367_);
v___x_370_ = lean_box(0);
v___x_371_ = lean_nat_dec_lt(v___x_368_, v___x_369_);
if (v___x_371_ == 0)
{
uint8_t v_tag_372_; 
v_tag_372_ = 0;
struct lean_results_1 _res = {v___x_370_, v_tag_372_};
return _res;
}
else
{
size_t v___x_373_; size_t v___x_374_; 
v___x_373_ = ((size_t)0ULL);
v___x_374_ = lean_usize_of_nat(v___x_369_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_Code_forM_go___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__0_spec__1(v_pu_337_, v_pu_338_, v_alts_367_, v___x_373_, v___x_374_, v___x_370_, v___y_340_, v___y_341_, v___y_342_, v___y_343_, v___y_344_, v___y_345_);
}
}
case 7:
{
lean_object* v_k_377_; 
v_k_377_ = lean_ctor_get(v_c_339_, 3);
v_c_339_ = v_k_377_;
goto _start;
}
case 8:
{
lean_object* v_k_380_; 
v_k_380_ = lean_ctor_get(v_c_339_, 3);
v_c_339_ = v_k_380_;
goto _start;
}
case 9:
{
lean_object* v_k_383_; 
v_k_383_ = lean_ctor_get(v_c_339_, 5);
v_c_339_ = v_k_383_;
goto _start;
}
case 10:
{
lean_object* v_k_386_; 
v_k_386_ = lean_ctor_get(v_c_339_, 2);
v_c_339_ = v_k_386_;
goto _start;
}
case 11:
{
lean_object* v_k_389_; 
v_k_389_ = lean_ctor_get(v_c_339_, 2);
v_c_339_ = v_k_389_;
goto _start;
}
case 12:
{
lean_object* v_k_392_; 
v_k_392_ = lean_ctor_get(v_c_339_, 3);
v_c_339_ = v_k_392_;
goto _start;
}
case 13:
{
lean_object* v_k_395_; 
v_k_395_ = lean_ctor_get(v_c_339_, 1);
v_c_339_ = v_k_395_;
goto _start;
}
case 14:
{
lean_object* v_k_398_; 
v_k_398_ = lean_ctor_get(v_c_339_, 3);
v_c_339_ = v_k_398_;
goto _start;
}
default: 
{
lean_object* v___x_401_; uint8_t v_tag_402_; 
v___x_401_ = lean_box(0);
v_tag_402_ = 0;
struct lean_results_1 _res = {v___x_401_, v_tag_402_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_347_, v___y_348_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process___lam__0(uint8_t v_pu_403_, lean_object* v_x_404_, lean_object* v___y_405_, lean_object* v___y_406_, lean_object* v___y_407_, lean_object* v___y_408_, lean_object* v___y_409_, lean_object* v___y_410_){
_start:
{
return l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_Code_forM_go___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__0(v_pu_403_, v_pu_403_, v_x_404_, v___y_405_, v___y_406_, v___y_407_, v___y_408_, v___y_409_, v___y_410_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_visitConst___boxed(lean_object* v_pu_414_, lean_object* v_declName_415_, lean_object* v_a_416_, lean_object* v_a_417_, lean_object* v_a_418_, lean_object* v_a_419_, lean_object* v_a_420_, lean_object* v_a_421_, lean_object* v_a_422_){
_start:
{
uint8_t v_pu_boxed_423_; lean_object* v_res_424_; 
v_pu_boxed_423_ = lean_unbox(v_pu_414_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_visitConst(v_pu_boxed_423_, v_declName_415_, v_a_416_, v_a_417_, v_a_418_, v_a_419_, v_a_420_, v_a_421_);
v_res_424_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_424_, 0, _res.v0);
}
lean_dec(v_a_421_);
lean_dec_ref(v_a_420_);
lean_dec(v_a_419_);
lean_dec_ref(v_a_418_);
lean_dec(v_a_417_);
lean_dec_ref(v_a_416_);
lean_dec(v_declName_415_);
return v_res_424_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_visitConsts___boxed(lean_object* v_pu_425_, lean_object* v_code_426_, lean_object* v_a_427_, lean_object* v_a_428_, lean_object* v_a_429_, lean_object* v_a_430_, lean_object* v_a_431_, lean_object* v_a_432_, lean_object* v_a_433_){
_start:
{
uint8_t v_pu_boxed_434_; lean_object* v_res_435_; 
v_pu_boxed_434_ = lean_unbox(v_pu_425_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_visitConsts(v_pu_boxed_434_, v_code_426_, v_a_427_, v_a_428_, v_a_429_, v_a_430_, v_a_431_, v_a_432_);
v_res_435_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_435_, 0, _res.v0);
}
lean_dec(v_a_432_);
lean_dec_ref(v_a_431_);
lean_dec(v_a_430_);
lean_dec_ref(v_a_429_);
lean_dec(v_a_428_);
lean_dec_ref(v_a_427_);
lean_dec_ref(v_code_426_);
return v_res_435_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_Code_forM_go___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__0_spec__1___boxed(lean_object* v_pu_436_, lean_object* v_pu_437_, lean_object* v_as_438_, lean_object* v_i_439_, lean_object* v_stop_440_, lean_object* v_b_441_, lean_object* v___y_442_, lean_object* v___y_443_, lean_object* v___y_444_, lean_object* v___y_445_, lean_object* v___y_446_, lean_object* v___y_447_, lean_object* v___y_448_){
_start:
{
uint8_t v_pu_boxed_449_; uint8_t v_pu_boxed_450_; size_t v_i_boxed_451_; size_t v_stop_boxed_452_; lean_object* v_res_453_; 
v_pu_boxed_449_ = lean_unbox(v_pu_436_);
v_pu_boxed_450_ = lean_unbox(v_pu_437_);
v_i_boxed_451_ = lean_unbox_usize(v_i_439_);
lean_dec(v_i_439_);
v_stop_boxed_452_ = lean_unbox_usize(v_stop_440_);
lean_dec(v_stop_440_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_Code_forM_go___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__0_spec__1(v_pu_boxed_449_, v_pu_boxed_450_, v_as_438_, v_i_boxed_451_, v_stop_boxed_452_, v_b_441_, v___y_442_, v___y_443_, v___y_444_, v___y_445_, v___y_446_, v___y_447_);
v_res_453_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_453_, 0, _res.v0);
}
lean_dec(v___y_447_);
lean_dec_ref(v___y_446_);
lean_dec(v___y_445_);
lean_dec_ref(v___y_444_);
lean_dec(v___y_443_);
lean_dec_ref(v___y_442_);
lean_dec_ref(v_as_438_);
return v_res_453_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_Code_forM_go___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__0___boxed(lean_object* v_pu_454_, lean_object* v_pu_455_, lean_object* v_c_456_, lean_object* v___y_457_, lean_object* v___y_458_, lean_object* v___y_459_, lean_object* v___y_460_, lean_object* v___y_461_, lean_object* v___y_462_, lean_object* v___y_463_){
_start:
{
uint8_t v_pu_boxed_464_; uint8_t v_pu_boxed_465_; lean_object* v_res_466_; 
v_pu_boxed_464_ = lean_unbox(v_pu_454_);
v_pu_boxed_465_ = lean_unbox(v_pu_455_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_Code_forM_go___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__0(v_pu_boxed_464_, v_pu_boxed_465_, v_c_456_, v___y_457_, v___y_458_, v___y_459_, v___y_460_, v___y_461_, v___y_462_);
v_res_466_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_466_, 0, _res.v0);
}
lean_dec(v___y_462_);
lean_dec_ref(v___y_461_);
lean_dec(v___y_460_);
lean_dec_ref(v___y_459_);
lean_dec(v___y_458_);
lean_dec_ref(v___y_457_);
lean_dec_ref(v_c_456_);
return v_res_466_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process___boxed(lean_object* v_pu_467_, lean_object* v_decl_468_, lean_object* v_a_469_, lean_object* v_a_470_, lean_object* v_a_471_, lean_object* v_a_472_, lean_object* v_a_473_, lean_object* v_a_474_, lean_object* v_a_475_){
_start:
{
uint8_t v_pu_boxed_476_; lean_object* v_res_477_; 
v_pu_boxed_476_ = lean_unbox(v_pu_467_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process(v_pu_boxed_476_, v_decl_468_, v_a_469_, v_a_470_, v_a_471_, v_a_472_, v_a_473_, v_a_474_);
v_res_477_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_477_, 0, _res.v0);
}
lean_dec(v_a_474_);
lean_dec_ref(v_a_473_);
lean_dec(v_a_472_);
lean_dec_ref(v_a_471_);
lean_dec(v_a_470_);
lean_dec_ref(v_a_469_);
return v_res_477_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__3(uint8_t v_pu_478_, lean_object* v_f_479_, lean_object* v_v_480_, lean_object* v___y_481_, lean_object* v___y_482_, lean_object* v___y_483_, lean_object* v___y_484_, lean_object* v___y_485_, lean_object* v___y_486_){
_start:
{
return l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__3___redArg(v_f_479_, v_v_480_, v___y_481_, v___y_482_, v___y_483_, v___y_484_, v___y_485_, v___y_486_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__3___boxed(lean_object* v_pu_490_, lean_object* v_f_491_, lean_object* v_v_492_, lean_object* v___y_493_, lean_object* v___y_494_, lean_object* v___y_495_, lean_object* v___y_496_, lean_object* v___y_497_, lean_object* v___y_498_, lean_object* v___y_499_){
_start:
{
uint8_t v_pu_boxed_500_; lean_object* v_res_501_; 
v_pu_boxed_500_ = lean_unbox(v_pu_490_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__3(v_pu_boxed_500_, v_f_491_, v_v_492_, v___y_493_, v___y_494_, v___y_495_, v___y_496_, v___y_497_, v___y_498_);
v_res_501_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_501_, 0, _res.v0);
}
lean_dec(v___y_498_);
lean_dec_ref(v___y_497_);
lean_dec(v___y_496_);
lean_dec_ref(v___y_495_);
lean_dec(v___y_494_);
lean_dec_ref(v___y_493_);
return v_res_501_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__1(lean_object* v_00_u03b2_502_, lean_object* v_m_503_, lean_object* v_a_504_){
_start:
{
uint8_t v___x_505_; 
v___x_505_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__1___redArg(v_m_503_, v_a_504_);
return v___x_505_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__1___boxed(lean_object* v_00_u03b2_506_, lean_object* v_m_507_, lean_object* v_a_508_){
_start:
{
uint8_t v_res_509_; lean_object* v_r_510_; 
v_res_509_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__1(v_00_u03b2_506_, v_m_507_, v_a_508_);
lean_dec(v_a_508_);
lean_dec_ref(v_m_507_);
v_r_510_ = lean_box(v_res_509_);
return v_r_510_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__2(lean_object* v_00_u03b2_511_, lean_object* v_m_512_, lean_object* v_a_513_, lean_object* v_b_514_){
_start:
{
lean_object* v___x_515_; 
v___x_515_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__2___redArg(v_m_512_, v_a_513_, v_b_514_);
return v___x_515_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_visitConst_spec__5(lean_object* v_00_u03b2_516_, lean_object* v_m_517_, lean_object* v_a_518_){
_start:
{
lean_object* v___x_519_; 
v___x_519_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_visitConst_spec__5___redArg(v_m_517_, v_a_518_);
return v___x_519_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_visitConst_spec__5___boxed(lean_object* v_00_u03b2_520_, lean_object* v_m_521_, lean_object* v_a_522_){
_start:
{
lean_object* v_res_523_; 
v_res_523_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_visitConst_spec__5(v_00_u03b2_520_, v_m_521_, v_a_522_);
lean_dec(v_a_522_);
lean_dec_ref(v_m_521_);
return v_res_523_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__1_spec__3(lean_object* v_00_u03b2_524_, lean_object* v_a_525_, lean_object* v_x_526_){
_start:
{
uint8_t v___x_527_; 
v___x_527_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__1_spec__3___redArg(v_a_525_, v_x_526_);
return v___x_527_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__1_spec__3___boxed(lean_object* v_00_u03b2_528_, lean_object* v_a_529_, lean_object* v_x_530_){
_start:
{
uint8_t v_res_531_; lean_object* v_r_532_; 
v_res_531_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__1_spec__3(v_00_u03b2_528_, v_a_529_, v_x_530_);
lean_dec(v_x_530_);
lean_dec(v_a_529_);
v_r_532_ = lean_box(v_res_531_);
return v_r_532_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__2_spec__5(lean_object* v_00_u03b2_533_, lean_object* v_data_534_){
_start:
{
lean_object* v___x_535_; 
v___x_535_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__2_spec__5___redArg(v_data_534_);
return v___x_535_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_visitConst_spec__5_spec__9(lean_object* v_00_u03b2_536_, lean_object* v_a_537_, lean_object* v_x_538_){
_start:
{
lean_object* v___x_539_; 
v___x_539_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_visitConst_spec__5_spec__9___redArg(v_a_537_, v_x_538_);
return v___x_539_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_visitConst_spec__5_spec__9___boxed(lean_object* v_00_u03b2_540_, lean_object* v_a_541_, lean_object* v_x_542_){
_start:
{
lean_object* v_res_543_; 
v_res_543_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_visitConst_spec__5_spec__9(v_00_u03b2_540_, v_a_541_, v_x_542_);
lean_dec(v_x_542_);
lean_dec(v_a_541_);
return v_res_543_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__2_spec__5_spec__8(lean_object* v_00_u03b2_544_, lean_object* v_i_545_, lean_object* v_source_546_, lean_object* v_target_547_){
_start:
{
lean_object* v___x_548_; 
v___x_548_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__2_spec__5_spec__8___redArg(v_i_545_, v_source_546_, v_target_547_);
return v___x_548_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__2_spec__5_spec__8_spec__10(lean_object* v_00_u03b2_549_, lean_object* v_x_550_, lean_object* v_x_551_){
_start:
{
lean_object* v___x_552_; 
v___x_552_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__2_spec__5_spec__8_spec__10___redArg(v_x_550_, v_x_551_);
return v___x_552_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_go_spec__0(uint8_t v_pu_553_, lean_object* v_as_554_, size_t v_i_555_, size_t v_stop_556_, lean_object* v_b_557_, lean_object* v___y_558_, lean_object* v___y_559_, lean_object* v___y_560_, lean_object* v___y_561_, lean_object* v___y_562_, lean_object* v___y_563_){
_start:
{
uint8_t v___x_565_; 
v___x_565_ = lean_usize_dec_eq(v_i_555_, v_stop_556_);
if (v___x_565_ == 0)
{
lean_object* v___x_566_; lean_object* v___y_567_; uint8_t v___y_568_; 
v___x_566_ = lean_array_uget_borrowed(v_as_554_, v_i_555_);
lean_inc(v___x_566_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process(v_pu_553_, v___x_566_, v___y_558_, v___y_559_, v___y_560_, v___y_561_, v___y_562_, v___y_563_);
v___y_567_ = _res.v0;
v___y_568_ = _res.v1;
}
if (v___y_568_ == 0)
{
size_t v___x_569_; size_t v___x_570_; 
v___x_569_ = ((size_t)1ULL);
v___x_570_ = lean_usize_add(v_i_555_, v___x_569_);
v_i_555_ = v___x_570_;
v_b_557_ = v___y_567_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_567_, v___y_568_};
return _res;
}
}
else
{
uint8_t v_tag_573_; 
v_tag_573_ = 0;
struct lean_results_1 _res = {v_b_557_, v_tag_573_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_go_spec__0___boxed(lean_object* v_pu_574_, lean_object* v_as_575_, lean_object* v_i_576_, lean_object* v_stop_577_, lean_object* v_b_578_, lean_object* v___y_579_, lean_object* v___y_580_, lean_object* v___y_581_, lean_object* v___y_582_, lean_object* v___y_583_, lean_object* v___y_584_, lean_object* v___y_585_){
_start:
{
uint8_t v_pu_boxed_586_; size_t v_i_boxed_587_; size_t v_stop_boxed_588_; lean_object* v_res_589_; 
v_pu_boxed_586_ = lean_unbox(v_pu_574_);
v_i_boxed_587_ = lean_unbox_usize(v_i_576_);
lean_dec(v_i_576_);
v_stop_boxed_588_ = lean_unbox_usize(v_stop_577_);
lean_dec(v_stop_577_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_go_spec__0(v_pu_boxed_586_, v_as_575_, v_i_boxed_587_, v_stop_boxed_588_, v_b_578_, v___y_579_, v___y_580_, v___y_581_, v___y_582_, v___y_583_, v___y_584_);
v_res_589_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_589_, 0, _res.v0);
}
lean_dec(v___y_584_);
lean_dec_ref(v___y_583_);
lean_dec(v___y_582_);
lean_dec_ref(v___y_581_);
lean_dec(v___y_580_);
lean_dec_ref(v___y_579_);
lean_dec_ref(v_as_575_);
return v_res_589_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_go(uint8_t v_pu_590_, lean_object* v_decls_591_, lean_object* v_a_592_, lean_object* v_a_593_, lean_object* v_a_594_, lean_object* v_a_595_, lean_object* v_a_596_, lean_object* v_a_597_){
_start:
{
lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___x_601_; uint8_t v___x_602_; 
v___x_599_ = lean_unsigned_to_nat(0u);
v___x_600_ = lean_array_get_size(v_decls_591_);
v___x_601_ = lean_box(0);
v___x_602_ = lean_nat_dec_lt(v___x_599_, v___x_600_);
if (v___x_602_ == 0)
{
uint8_t v_tag_603_; 
v_tag_603_ = 0;
struct lean_results_1 _res = {v___x_601_, v_tag_603_};
return _res;
}
else
{
size_t v___x_604_; size_t v___x_605_; 
v___x_604_ = ((size_t)0ULL);
v___x_605_ = lean_usize_of_nat(v___x_600_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_go_spec__0(v_pu_590_, v_decls_591_, v___x_604_, v___x_605_, v___x_601_, v_a_592_, v_a_593_, v_a_594_, v_a_595_, v_a_596_, v_a_597_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_go___boxed(lean_object* v_pu_608_, lean_object* v_decls_609_, lean_object* v_a_610_, lean_object* v_a_611_, lean_object* v_a_612_, lean_object* v_a_613_, lean_object* v_a_614_, lean_object* v_a_615_, lean_object* v_a_616_){
_start:
{
uint8_t v_pu_boxed_617_; lean_object* v_res_618_; 
v_pu_boxed_617_ = lean_unbox(v_pu_608_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_go(v_pu_boxed_617_, v_decls_609_, v_a_610_, v_a_611_, v_a_612_, v_a_613_, v_a_614_, v_a_615_);
v_res_618_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_618_, 0, _res.v0);
}
lean_dec(v_a_615_);
lean_dec_ref(v_a_614_);
lean_dec(v_a_613_);
lean_dec_ref(v_a_612_);
lean_dec(v_a_611_);
lean_dec_ref(v_a_610_);
lean_dec_ref(v_decls_609_);
return v_res_618_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_spec__0(size_t v_sz_619_, size_t v_i_620_, lean_object* v_bs_621_){
_start:
{
uint8_t v___x_622_; 
v___x_622_ = lean_usize_dec_lt(v_i_620_, v_sz_619_);
if (v___x_622_ == 0)
{
return v_bs_621_;
}
else
{
lean_object* v_v_623_; lean_object* v_toSignature_624_; lean_object* v_name_625_; lean_object* v___x_626_; lean_object* v_bs_x27_627_; lean_object* v___x_628_; size_t v___x_629_; size_t v___x_630_; lean_object* v___x_631_; 
v_v_623_ = lean_array_uget(v_bs_621_, v_i_620_);
v_toSignature_624_ = lean_ctor_get(v_v_623_, 0);
v_name_625_ = lean_ctor_get(v_toSignature_624_, 0);
lean_inc(v_name_625_);
v___x_626_ = lean_unsigned_to_nat(0u);
v_bs_x27_627_ = lean_array_uset(v_bs_621_, v_i_620_, v___x_626_);
v___x_628_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_628_, 0, v_name_625_);
lean_ctor_set(v___x_628_, 1, v_v_623_);
v___x_629_ = ((size_t)1ULL);
v___x_630_ = lean_usize_add(v_i_620_, v___x_629_);
v___x_631_ = lean_array_uset(v_bs_x27_627_, v_i_620_, v___x_628_);
v_i_620_ = v___x_630_;
v_bs_621_ = v___x_631_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_spec__0___boxed(lean_object* v_sz_633_, lean_object* v_i_634_, lean_object* v_bs_635_){
_start:
{
size_t v_sz_boxed_636_; size_t v_i_boxed_637_; lean_object* v_res_638_; 
v_sz_boxed_636_ = lean_unbox_usize(v_sz_633_);
lean_dec(v_sz_633_);
v_i_boxed_637_ = lean_unbox_usize(v_i_634_);
lean_dec(v_i_634_);
v_res_638_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_spec__0(v_sz_boxed_636_, v_i_boxed_637_, v_bs_635_);
return v_res_638_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertMany___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_spec__1_spec__1_spec__2___redArg(lean_object* v_a_639_, lean_object* v_b_640_, lean_object* v_x_641_){
_start:
{
if (!lean_is_scalar(v_x_641_))
{
lean_object* v_key_642_; lean_object* v_value_643_; lean_object* v_tail_644_; lean_object* v___x_646_; uint8_t v_isShared_647_; uint8_t v_isSharedCheck_656_; 
v_key_642_ = lean_ctor_get(v_x_641_, 0);
v_value_643_ = lean_ctor_get(v_x_641_, 1);
v_tail_644_ = lean_ctor_get(v_x_641_, 2);
v_isSharedCheck_656_ = !lean_is_exclusive(v_x_641_);
if (v_isSharedCheck_656_ == 0)
{
v___x_646_ = v_x_641_;
v_isShared_647_ = v_isSharedCheck_656_;
goto v_resetjp_645_;
}
else
{
lean_inc(v_tail_644_);
lean_inc(v_value_643_);
lean_inc(v_key_642_);
lean_dec(v_x_641_);
v___x_646_ = lean_box(0);
v_isShared_647_ = v_isSharedCheck_656_;
goto v_resetjp_645_;
}
v_resetjp_645_:
{
uint8_t v___x_648_; 
v___x_648_ = lean_name_eq(v_key_642_, v_a_639_);
if (v___x_648_ == 0)
{
lean_object* v___x_649_; lean_object* v___x_651_; 
v___x_649_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertMany___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_spec__1_spec__1_spec__2___redArg(v_a_639_, v_b_640_, v_tail_644_);
if (v_isShared_647_ == 0)
{
lean_ctor_set(v___x_646_, 2, v___x_649_);
v___x_651_ = v___x_646_;
goto v_reusejp_650_;
}
else
{
lean_object* v_reuseFailAlloc_652_; 
v_reuseFailAlloc_652_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_652_, 0, v_key_642_);
lean_ctor_set(v_reuseFailAlloc_652_, 1, v_value_643_);
lean_ctor_set(v_reuseFailAlloc_652_, 2, v___x_649_);
v___x_651_ = v_reuseFailAlloc_652_;
goto v_reusejp_650_;
}
v_reusejp_650_:
{
return v___x_651_;
}
}
else
{
lean_object* v___x_654_; 
lean_dec(v_value_643_);
lean_dec(v_key_642_);
if (v_isShared_647_ == 0)
{
lean_ctor_set(v___x_646_, 1, v_b_640_);
lean_ctor_set(v___x_646_, 0, v_a_639_);
v___x_654_ = v___x_646_;
goto v_reusejp_653_;
}
else
{
lean_object* v_reuseFailAlloc_655_; 
v_reuseFailAlloc_655_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_655_, 0, v_a_639_);
lean_ctor_set(v_reuseFailAlloc_655_, 1, v_b_640_);
lean_ctor_set(v_reuseFailAlloc_655_, 2, v_tail_644_);
v___x_654_ = v_reuseFailAlloc_655_;
goto v_reusejp_653_;
}
v_reusejp_653_:
{
return v___x_654_;
}
}
}
}
else
{
lean_dec(v_b_640_);
lean_dec(v_a_639_);
return v_x_641_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertMany___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_spec__1_spec__1___redArg(lean_object* v_m_657_, lean_object* v_a_658_, lean_object* v_b_659_){
_start:
{
lean_object* v_size_660_; lean_object* v_buckets_661_; lean_object* v___x_663_; uint8_t v_isShared_664_; uint8_t v_isSharedCheck_707_; 
v_size_660_ = lean_ctor_get(v_m_657_, 0);
v_buckets_661_ = lean_ctor_get(v_m_657_, 1);
v_isSharedCheck_707_ = !lean_is_exclusive(v_m_657_);
if (v_isSharedCheck_707_ == 0)
{
v___x_663_ = v_m_657_;
v_isShared_664_ = v_isSharedCheck_707_;
goto v_resetjp_662_;
}
else
{
lean_inc(v_buckets_661_);
lean_inc(v_size_660_);
lean_dec(v_m_657_);
v___x_663_ = lean_box(0);
v_isShared_664_ = v_isSharedCheck_707_;
goto v_resetjp_662_;
}
v_resetjp_662_:
{
lean_object* v___x_665_; uint64_t v___y_667_; 
v___x_665_ = lean_array_get_size(v_buckets_661_);
if (lean_obj_tag(v_a_658_) == 0)
{
uint64_t v___x_705_; 
v___x_705_ = 1723ULL;
v___y_667_ = v___x_705_;
goto v___jp_666_;
}
else
{
uint64_t v_hash_706_; 
v_hash_706_ = lean_ctor_get_uint64(v_a_658_, sizeof(void*)*2);
v___y_667_ = v_hash_706_;
goto v___jp_666_;
}
v___jp_666_:
{
uint64_t v___x_668_; uint64_t v___x_669_; uint64_t v_fold_670_; uint64_t v___x_671_; uint64_t v___x_672_; uint64_t v___x_673_; size_t v___x_674_; size_t v___x_675_; size_t v___x_676_; size_t v___x_677_; size_t v___x_678_; lean_object* v_bkt_679_; uint8_t v___x_680_; 
v___x_668_ = 32ULL;
v___x_669_ = lean_uint64_shift_right(v___y_667_, v___x_668_);
v_fold_670_ = lean_uint64_xor(v___y_667_, v___x_669_);
v___x_671_ = 16ULL;
v___x_672_ = lean_uint64_shift_right(v_fold_670_, v___x_671_);
v___x_673_ = lean_uint64_xor(v_fold_670_, v___x_672_);
v___x_674_ = lean_uint64_to_usize(v___x_673_);
v___x_675_ = lean_usize_of_nat(v___x_665_);
v___x_676_ = ((size_t)1ULL);
v___x_677_ = lean_usize_sub(v___x_675_, v___x_676_);
v___x_678_ = lean_usize_land(v___x_674_, v___x_677_);
v_bkt_679_ = lean_array_uget_borrowed(v_buckets_661_, v___x_678_);
v___x_680_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__1_spec__3___redArg(v_a_658_, v_bkt_679_);
if (v___x_680_ == 0)
{
lean_object* v___x_681_; lean_object* v_size_x27_682_; lean_object* v___x_683_; lean_object* v_buckets_x27_684_; lean_object* v___x_685_; lean_object* v___x_686_; lean_object* v___x_687_; lean_object* v___x_688_; lean_object* v___x_689_; uint8_t v___x_690_; 
v___x_681_ = lean_unsigned_to_nat(1u);
v_size_x27_682_ = lean_nat_add(v_size_660_, v___x_681_);
lean_dec(v_size_660_);
lean_inc(v_bkt_679_);
v___x_683_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_683_, 0, v_a_658_);
lean_ctor_set(v___x_683_, 1, v_b_659_);
lean_ctor_set(v___x_683_, 2, v_bkt_679_);
v_buckets_x27_684_ = lean_array_uset(v_buckets_661_, v___x_678_, v___x_683_);
v___x_685_ = lean_unsigned_to_nat(4u);
v___x_686_ = lean_nat_mul(v_size_x27_682_, v___x_685_);
v___x_687_ = lean_unsigned_to_nat(3u);
v___x_688_ = lean_nat_div(v___x_686_, v___x_687_);
lean_dec(v___x_686_);
v___x_689_ = lean_array_get_size(v_buckets_x27_684_);
v___x_690_ = lean_nat_dec_le(v___x_688_, v___x_689_);
lean_dec(v___x_688_);
if (v___x_690_ == 0)
{
lean_object* v_val_691_; lean_object* v___x_693_; 
v_val_691_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_process_spec__2_spec__5___redArg(v_buckets_x27_684_);
if (v_isShared_664_ == 0)
{
lean_ctor_set(v___x_663_, 1, v_val_691_);
lean_ctor_set(v___x_663_, 0, v_size_x27_682_);
v___x_693_ = v___x_663_;
goto v_reusejp_692_;
}
else
{
lean_object* v_reuseFailAlloc_694_; 
v_reuseFailAlloc_694_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_694_, 0, v_size_x27_682_);
lean_ctor_set(v_reuseFailAlloc_694_, 1, v_val_691_);
v___x_693_ = v_reuseFailAlloc_694_;
goto v_reusejp_692_;
}
v_reusejp_692_:
{
return v___x_693_;
}
}
else
{
lean_object* v___x_696_; 
if (v_isShared_664_ == 0)
{
lean_ctor_set(v___x_663_, 1, v_buckets_x27_684_);
lean_ctor_set(v___x_663_, 0, v_size_x27_682_);
v___x_696_ = v___x_663_;
goto v_reusejp_695_;
}
else
{
lean_object* v_reuseFailAlloc_697_; 
v_reuseFailAlloc_697_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_697_, 0, v_size_x27_682_);
lean_ctor_set(v_reuseFailAlloc_697_, 1, v_buckets_x27_684_);
v___x_696_ = v_reuseFailAlloc_697_;
goto v_reusejp_695_;
}
v_reusejp_695_:
{
return v___x_696_;
}
}
}
else
{
lean_object* v___x_698_; lean_object* v_buckets_x27_699_; lean_object* v___x_700_; lean_object* v___x_701_; lean_object* v___x_703_; 
lean_inc(v_bkt_679_);
v___x_698_ = lean_box(0);
v_buckets_x27_699_ = lean_array_uset(v_buckets_661_, v___x_678_, v___x_698_);
v___x_700_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertMany___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_spec__1_spec__1_spec__2___redArg(v_a_658_, v_b_659_, v_bkt_679_);
v___x_701_ = lean_array_uset(v_buckets_x27_699_, v___x_678_, v___x_700_);
if (v_isShared_664_ == 0)
{
lean_ctor_set(v___x_663_, 1, v___x_701_);
v___x_703_ = v___x_663_;
goto v_reusejp_702_;
}
else
{
lean_object* v_reuseFailAlloc_704_; 
v_reuseFailAlloc_704_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_704_, 0, v_size_660_);
lean_ctor_set(v_reuseFailAlloc_704_, 1, v___x_701_);
v___x_703_ = v_reuseFailAlloc_704_;
goto v_reusejp_702_;
}
v_reusejp_702_:
{
return v___x_703_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertMany___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_spec__1_spec__2(lean_object* v_as_708_, size_t v_sz_709_, size_t v_i_710_, lean_object* v_b_711_){
_start:
{
uint8_t v___x_712_; 
v___x_712_ = lean_usize_dec_lt(v_i_710_, v_sz_709_);
if (v___x_712_ == 0)
{
return v_b_711_;
}
else
{
lean_object* v_a_713_; lean_object* v_fst_714_; lean_object* v_snd_715_; lean_object* v_r_716_; size_t v___x_717_; size_t v___x_718_; 
v_a_713_ = lean_array_uget_borrowed(v_as_708_, v_i_710_);
v_fst_714_ = lean_ctor_get(v_a_713_, 0);
v_snd_715_ = lean_ctor_get(v_a_713_, 1);
lean_inc(v_snd_715_);
lean_inc(v_fst_714_);
v_r_716_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertMany___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_spec__1_spec__1___redArg(v_b_711_, v_fst_714_, v_snd_715_);
v___x_717_ = ((size_t)1ULL);
v___x_718_ = lean_usize_add(v_i_710_, v___x_717_);
v_i_710_ = v___x_718_;
v_b_711_ = v_r_716_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertMany___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_spec__1_spec__2___boxed(lean_object* v_as_720_, lean_object* v_sz_721_, lean_object* v_i_722_, lean_object* v_b_723_){
_start:
{
size_t v_sz_boxed_724_; size_t v_i_boxed_725_; lean_object* v_res_726_; 
v_sz_boxed_724_ = lean_unbox_usize(v_sz_721_);
lean_dec(v_sz_721_);
v_i_boxed_725_ = lean_unbox_usize(v_i_722_);
lean_dec(v_i_722_);
v_res_726_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertMany___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_spec__1_spec__2(v_as_720_, v_sz_boxed_724_, v_i_boxed_725_, v_b_723_);
lean_dec_ref(v_as_720_);
return v_res_726_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_insertMany___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_spec__1(lean_object* v_m_727_, lean_object* v_l_728_){
_start:
{
size_t v_sz_729_; size_t v___x_730_; lean_object* v___x_731_; 
v_sz_729_ = lean_array_size(v_l_728_);
v___x_730_ = ((size_t)0ULL);
v___x_731_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertMany___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_spec__1_spec__2(v_l_728_, v_sz_729_, v___x_730_, v_m_727_);
return v___x_731_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_insertMany___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_spec__1___boxed(lean_object* v_m_732_, lean_object* v_l_733_){
_start:
{
lean_object* v_res_734_; 
v_res_734_ = l_Std_DHashMap_Internal_Raw_u2080_Const_insertMany___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_spec__1(v_m_732_, v_l_733_);
lean_dec_ref(v_l_733_);
return v_res_734_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort___closed__0(void){
_start:
{
lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v___x_737_; 
v___x_735_ = lean_box(0);
v___x_736_ = lean_unsigned_to_nat(16u);
v___x_737_ = lean_mk_array(v___x_736_, v___x_735_);
return v___x_737_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort___closed__1(void){
_start:
{
lean_object* v___x_738_; lean_object* v___x_739_; lean_object* v___x_740_; 
v___x_738_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort___closed__0, &l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort___closed__0_once, _init_l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort___closed__0);
v___x_739_ = lean_unsigned_to_nat(0u);
v___x_740_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_740_, 0, v___x_739_);
lean_ctor_set(v___x_740_, 1, v___x_738_);
return v___x_740_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort(uint8_t v_pu_741_, lean_object* v_decls_742_, lean_object* v_a_743_, lean_object* v_a_744_, lean_object* v_a_745_, lean_object* v_a_746_){
_start:
{
size_t v_sz_748_; size_t v___x_749_; lean_object* v___x_750_; lean_object* v___x_751_; lean_object* v___x_752_; lean_object* v___x_753_; lean_object* v_declsMap_754_; lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v___x_757_; lean_object* v___x_758_; lean_object* v___x_759_; lean_object* v___x_760_; lean_object* v___x_761_; lean_object* v___x_762_; lean_object* v___x_763_; lean_object* v___x_764_; lean_object* v___x_765_; lean_object* v___y_766_; uint8_t v___y_767_; 
v_sz_748_ = lean_array_size(v_decls_742_);
v___x_749_ = ((size_t)0ULL);
lean_inc_ref(v_decls_742_);
v___x_750_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_spec__0(v_sz_748_, v___x_749_, v_decls_742_);
v___x_751_ = lean_unsigned_to_nat(0u);
v___x_752_ = lean_box(0);
v___x_753_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort___closed__1, &l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort___closed__1_once, _init_l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort___closed__1);
v_declsMap_754_ = l_Std_DHashMap_Internal_Raw_u2080_Const_insertMany___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_spec__1(v___x_753_, v___x_750_);
lean_dec_ref(v___x_750_);
v___x_755_ = lean_array_get_size(v_decls_742_);
v___x_756_ = lean_unsigned_to_nat(4u);
v___x_757_ = lean_nat_mul(v___x_755_, v___x_756_);
v___x_758_ = lean_unsigned_to_nat(3u);
v___x_759_ = lean_nat_div(v___x_757_, v___x_758_);
lean_dec(v___x_757_);
v___x_760_ = l_Nat_nextPowerOfTwo(v___x_759_);
lean_dec(v___x_759_);
v___x_761_ = lean_mk_array(v___x_760_, v___x_752_);
v___x_762_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_762_, 0, v___x_751_);
lean_ctor_set(v___x_762_, 1, v___x_761_);
v___x_763_ = lean_mk_empty_array_with_capacity(v___x_755_);
v___x_764_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_764_, 0, v___x_762_);
lean_ctor_set(v___x_764_, 1, v___x_763_);
v___x_765_ = lean_st_mk_ref(v___x_764_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_go(v_pu_741_, v_decls_742_, v_declsMap_754_, v___x_765_, v_a_743_, v_a_744_, v_a_745_, v_a_746_);
v___y_766_ = _res.v0;
v___y_767_ = _res.v1;
}
lean_dec_ref(v_declsMap_754_);
lean_dec_ref(v_decls_742_);
if (v___y_767_ == 0)
{
lean_object* v___x_768_; lean_object* v_order_769_; uint8_t v_tag_770_; 
lean_dec(v___y_766_);
v___x_768_ = lean_st_ref_get(v___x_765_);
lean_dec(v___x_765_);
v_order_769_ = lean_ctor_get(v___x_768_, 1);
lean_inc_ref(v_order_769_);
lean_dec(v___x_768_);
v_tag_770_ = 0;
struct lean_results_1 _res = {v_order_769_, v_tag_770_};
return _res;
}
else
{
uint8_t v_tag_771_; 
lean_dec(v___x_765_);
v_tag_771_ = 1;
struct lean_results_1 _res = {v___y_766_, v_tag_771_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort___boxed(lean_object* v_pu_772_, lean_object* v_decls_773_, lean_object* v_a_774_, lean_object* v_a_775_, lean_object* v_a_776_, lean_object* v_a_777_, lean_object* v_a_778_){
_start:
{
uint8_t v_pu_boxed_779_; lean_object* v_res_780_; 
v_pu_boxed_779_ = lean_unbox(v_pu_772_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort(v_pu_boxed_779_, v_decls_773_, v_a_774_, v_a_775_, v_a_776_, v_a_777_);
v_res_780_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_780_, 0, _res.v0);
}
lean_dec(v_a_777_);
lean_dec_ref(v_a_776_);
lean_dec(v_a_775_);
lean_dec_ref(v_a_774_);
return v_res_780_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertMany___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_spec__1_spec__1(lean_object* v_00_u03b2_781_, lean_object* v_m_782_, lean_object* v_a_783_, lean_object* v_b_784_){
_start:
{
lean_object* v___x_785_; 
v___x_785_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertMany___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_spec__1_spec__1___redArg(v_m_782_, v_a_783_, v_b_784_);
return v___x_785_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertMany___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_spec__1_spec__1_spec__2(lean_object* v_00_u03b2_786_, lean_object* v_a_787_, lean_object* v_b_788_, lean_object* v_x_789_){
_start:
{
lean_object* v___x_790_; 
v___x_790_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertMany___at___00__private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort_spec__1_spec__1_spec__2___redArg(v_a_787_, v_b_788_, v_x_789_);
return v___x_790_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_toposortDecls(uint8_t v_pu_791_, lean_object* v_decls_792_, lean_object* v_a_793_, lean_object* v_a_794_, lean_object* v_a_795_, lean_object* v_a_796_){
_start:
{
return l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort(v_pu_791_, v_decls_792_, v_a_793_, v_a_794_, v_a_795_, v_a_796_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_toposortDecls___boxed(lean_object* v_pu_800_, lean_object* v_decls_801_, lean_object* v_a_802_, lean_object* v_a_803_, lean_object* v_a_804_, lean_object* v_a_805_, lean_object* v_a_806_){
_start:
{
uint8_t v_pu_boxed_807_; lean_object* v_res_808_; 
v_pu_boxed_807_ = lean_unbox(v_pu_800_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toposortDecls(v_pu_boxed_807_, v_decls_801_, v_a_802_, v_a_803_, v_a_804_, v_a_805_);
v_res_808_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_808_, 0, _res.v0);
}
lean_dec(v_a_805_);
lean_dec_ref(v_a_804_);
lean_dec(v_a_803_);
lean_dec_ref(v_a_802_);
return v_res_808_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_toposortPass___lam__0(uint8_t v___x_809_, lean_object* v___y_810_, lean_object* v___y_811_, lean_object* v___y_812_, lean_object* v___y_813_, lean_object* v___y_814_){
_start:
{
return l___private_Lean_Compiler_LCNF_Toposort_0__Lean_Compiler_LCNF_toposort(v___x_809_, v___y_810_, v___y_811_, v___y_812_, v___y_813_, v___y_814_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_toposortPass___lam__0___boxed(lean_object* v___x_818_, lean_object* v___y_819_, lean_object* v___y_820_, lean_object* v___y_821_, lean_object* v___y_822_, lean_object* v___y_823_, lean_object* v___y_824_){
_start:
{
uint8_t v___x_30__boxed_825_; lean_object* v_res_826_; 
v___x_30__boxed_825_ = lean_unbox(v___x_818_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toposortPass___lam__0(v___x_30__boxed_825_, v___y_819_, v___y_820_, v___y_821_, v___y_822_, v___y_823_);
v_res_826_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_826_, 0, _res.v0);
}
lean_dec(v___y_823_);
lean_dec_ref(v___y_822_);
lean_dec(v___y_821_);
lean_dec_ref(v___y_820_);
return v_res_826_;
}
}
static uint8_t _init_l_Lean_Compiler_LCNF_toposortPass___closed__2(void){
_start:
{
uint8_t v___x_830_; uint8_t v___x_831_; 
v___x_830_ = 2;
v___x_831_ = l_Lean_Compiler_LCNF_Phase_toPurity(v___x_830_);
return v___x_831_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_toposortPass___closed__3(void){
_start:
{
uint8_t v___x_832_; lean_object* v___x_833_; lean_object* v___f_834_; 
v___x_832_ = lean_uint8_once(&l_Lean_Compiler_LCNF_toposortPass___closed__2, &l_Lean_Compiler_LCNF_toposortPass___closed__2_once, _init_l_Lean_Compiler_LCNF_toposortPass___closed__2);
v___x_833_ = lean_box(v___x_832_);
v___f_834_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_toposortPass___lam__0___boxed), 7, 1);
lean_closure_set(v___f_834_, 0, v___x_833_);
return v___f_834_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_toposortPass___closed__4(void){
_start:
{
lean_object* v___f_835_; lean_object* v___x_836_; uint8_t v___x_837_; uint8_t v___x_838_; lean_object* v___x_839_; lean_object* v___x_840_; 
v___f_835_ = lean_obj_once(&l_Lean_Compiler_LCNF_toposortPass___closed__3, &l_Lean_Compiler_LCNF_toposortPass___closed__3_once, _init_l_Lean_Compiler_LCNF_toposortPass___closed__3);
v___x_836_ = ((lean_object*)(l_Lean_Compiler_LCNF_toposortPass___closed__1));
v___x_837_ = 0;
v___x_838_ = 2;
v___x_839_ = lean_unsigned_to_nat(0u);
v___x_840_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_840_, 0, v___x_839_);
lean_ctor_set(v___x_840_, 1, v___x_836_);
lean_ctor_set(v___x_840_, 2, v___f_835_);
lean_ctor_set_uint8(v___x_840_, sizeof(void*)*3, v___x_838_);
lean_ctor_set_uint8(v___x_840_, sizeof(void*)*3 + 1, v___x_838_);
lean_ctor_set_uint8(v___x_840_, sizeof(void*)*3 + 2, v___x_837_);
return v___x_840_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_toposortPass(void){
_start:
{
lean_object* v___x_841_; 
v___x_841_ = lean_obj_once(&l_Lean_Compiler_LCNF_toposortPass___closed__4, &l_Lean_Compiler_LCNF_toposortPass___closed__4_once, _init_l_Lean_Compiler_LCNF_toposortPass___closed__4);
return v___x_841_;
}
}
lean_object* runtime_initialize_Lean_Compiler_LCNF_CompilerM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_PassManager(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_InitAttr(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_Toposort(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_LCNF_CompilerM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_PassManager(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_InitAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Compiler_LCNF_toposortPass = _init_l_Lean_Compiler_LCNF_toposortPass();
lean_mark_persistent(l_Lean_Compiler_LCNF_toposortPass);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_Toposort(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_LCNF_CompilerM(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_PassManager(uint8_t builtin);
lean_object* initialize_Lean_Compiler_InitAttr(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_Toposort(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_LCNF_CompilerM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_PassManager(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_InitAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_Toposort(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_Toposort(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_Toposort(builtin);
}
#ifdef __cplusplus
}
#endif
