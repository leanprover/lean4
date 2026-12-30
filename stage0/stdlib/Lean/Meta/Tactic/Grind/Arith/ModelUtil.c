// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.Arith.ModelUtil
// Imports: public import Lean.Meta.Tactic.Grind.Types import Lean.Meta.Tactic.Grind.Arith.Util import Init.Grind.Module.Envelope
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
lean_object* l_Rat_ofInt(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l_Lean_Meta_Grind_Arith_quoteIfArithTerm(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Int_repr(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_Meta_Grind_Goal_getGeneration(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_expr_lt(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t l_Lean_Expr_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOf(lean_object*, lean_object*);
uint8_t l_Lean_Meta_Grind_Arith_isNatNum(lean_object*);
uint8_t l_Lean_Meta_Grind_Arith_isIntNum(lean_object*);
uint8_t l_Lean_Expr_isIte(lean_object*);
uint8_t l_Lean_Expr_isDIte(lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
uint8_t lean_int_dec_eq(lean_object*, lean_object*);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_abs(lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint64_t lean_usize_to_uint64(size_t);
lean_object* l_Lean_Meta_Grind_ParentSet_elems(lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Goal_getRoot_x3f(lean_object*, lean_object*);
uint8_t l_instDecidableEqRat_decEq(lean_object*, lean_object*);
lean_object* lean_int_add(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Grind_Goal_getENode(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Meta_Grind_ENode_isRoot(lean_object*);
lean_object* l_Lean_Meta_Grind_Goal_getEqc(lean_object*, lean_object*, uint8_t);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_uswap(lean_object*, size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
LEAN_EXPORT lean_object* l_Int_cast___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_checkDiseq_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_checkDiseq_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_checkDiseq_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_checkDiseq_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_checkDiseq_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_checkDiseq(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_checkDiseq___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_checkDiseq_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_checkDiseq_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_checkDiseq_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_checkDiseq_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__1___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__1___redArg___closed__0_value;
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__1___redArg___closed__1 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__1___redArg___closed__1_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__1___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__1___redArg___closed__2 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__1___redArg___closed__2_value;
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__1___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "False"};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__1___redArg___closed__3 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__1___redArg___closed__3_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__1___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__1___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(227, 122, 176, 177, 50, 175, 152, 12)}};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__1___redArg___closed__4 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__1___redArg___closed__4_value;
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go_spec__0___redArg___closed__0;
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go_spec__0___redArg___boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_pickUnusedValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_pickUnusedValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "BitVec"};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "toNat"};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__1_value),LEAN_SCALAR_PTR_LITERAL(142, 44, 53, 46, 180, 233, 253, 99)}};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__2_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "toInt"};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__3_value),LEAN_SCALAR_PTR_LITERAL(36, 9, 44, 71, 206, 78, 188, 190)}};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__4_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HAdd"};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__5_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hAdd"};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__6_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__5_value),LEAN_SCALAR_PTR_LITERAL(221, 239, 47, 196, 170, 166, 59, 144)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__7_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__6_value),LEAN_SCALAR_PTR_LITERAL(134, 172, 115, 219, 189, 252, 56, 148)}};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__7 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__7_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HMul"};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__8 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__8_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hMul"};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__9 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__9_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__8_value),LEAN_SCALAR_PTR_LITERAL(254, 113, 255, 140, 142, 9, 169, 40)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__10_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__9_value),LEAN_SCALAR_PTR_LITERAL(248, 227, 200, 215, 229, 255, 92, 22)}};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__10 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__10_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HSub"};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__11 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__11_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hSub"};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__12 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__12_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__13_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__11_value),LEAN_SCALAR_PTR_LITERAL(121, 130, 45, 212, 110, 237, 236, 233)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__13_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__12_value),LEAN_SCALAR_PTR_LITERAL(231, 253, 204, 163, 168, 77, 27, 58)}};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__13 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__13_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "HSMul"};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__14 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__14_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "hSMul"};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__15 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__15_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__16_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__14_value),LEAN_SCALAR_PTR_LITERAL(226, 107, 25, 48, 80, 144, 236, 217)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__16_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__15_value),LEAN_SCALAR_PTR_LITERAL(23, 127, 6, 115, 121, 139, 223, 188)}};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__16 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__16_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Neg"};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__17 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__17_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "neg"};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__18 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__18_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__19_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__17_value),LEAN_SCALAR_PTR_LITERAL(94, 4, 109, 108, 64, 81, 153, 133)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__19_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__18_value),LEAN_SCALAR_PTR_LITERAL(105, 26, 70, 221, 245, 238, 127, 238)}};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__19 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__19_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HDiv"};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__20 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__20_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hDiv"};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__21 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__21_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__22_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__20_value),LEAN_SCALAR_PTR_LITERAL(74, 223, 78, 88, 255, 236, 144, 164)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__22_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__21_value),LEAN_SCALAR_PTR_LITERAL(26, 183, 188, 240, 156, 118, 170, 84)}};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__22 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__22_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HMod"};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__23 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__23_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hMod"};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__24 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__24_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__25_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__23_value),LEAN_SCALAR_PTR_LITERAL(93, 4, 3, 35, 188, 254, 191, 190)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__25_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__24_value),LEAN_SCALAR_PTR_LITERAL(120, 199, 142, 238, 9, 44, 94, 134)}};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__25 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__25_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "One"};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__26 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__26_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "one"};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__27 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__27_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__28_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__26_value),LEAN_SCALAR_PTR_LITERAL(19, 85, 184, 168, 121, 55, 74, 19)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__28_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__27_value),LEAN_SCALAR_PTR_LITERAL(31, 134, 200, 93, 163, 253, 252, 128)}};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__28 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__28_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Zero"};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__29 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__29_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "zero"};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__30 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__30_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__31_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__29_value),LEAN_SCALAR_PTR_LITERAL(192, 171, 244, 106, 217, 72, 118, 253)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__31_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__30_value),LEAN_SCALAR_PTR_LITERAL(172, 37, 33, 120, 251, 36, 203, 36)}};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__31 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__31_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Inv"};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__32 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__32_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "inv"};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__33 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__33_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__34_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__32_value),LEAN_SCALAR_PTR_LITERAL(142, 68, 231, 210, 96, 163, 154, 19)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__34_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__33_value),LEAN_SCALAR_PTR_LITERAL(63, 31, 248, 222, 13, 64, 40, 141)}};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__34 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__34_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "NatCast"};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__35 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__35_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "natCast"};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__36 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__36_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__37_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__35_value),LEAN_SCALAR_PTR_LITERAL(65, 128, 63, 191, 243, 154, 52, 80)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__37_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__36_value),LEAN_SCALAR_PTR_LITERAL(47, 224, 192, 179, 253, 143, 7, 98)}};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__37 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__37_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "OfNat"};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__38 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__38_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ofNat"};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__39 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__39_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__40_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__38_value),LEAN_SCALAR_PTR_LITERAL(135, 241, 166, 108, 243, 216, 193, 244)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__40_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__39_value),LEAN_SCALAR_PTR_LITERAL(2, 108, 58, 34, 100, 49, 50, 216)}};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__40 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__40_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__41_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fin"};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__41 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__41_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__42_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "val"};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__42 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__42_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__43_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__41_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__43_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__42_value),LEAN_SCALAR_PTR_LITERAL(165, 91, 87, 132, 175, 103, 206, 109)}};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__43 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__43_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__44_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__44 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__44_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__45_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Grind"};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__45 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__45_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__46_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "IntModule"};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__46 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__46_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__47_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "OfNatModule"};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__47 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__47_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__48_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "toQ"};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__48 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__48_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__49_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__44_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__49_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__49_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__45_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__49_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__49_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__46_value),LEAN_SCALAR_PTR_LITERAL(155, 104, 69, 168, 85, 29, 139, 105)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__49_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__49_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__47_value),LEAN_SCALAR_PTR_LITERAL(74, 53, 51, 211, 82, 161, 6, 157)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__49_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__49_value_aux_3),((lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__48_value),LEAN_SCALAR_PTR_LITERAL(100, 80, 29, 215, 2, 174, 123, 91)}};
static const lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__49 = (const lean_object*)&l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__49_value;
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_Arith_isInterpretedTerm(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_Arith_assignEqc_spec__0_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_Arith_assignEqc_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_Arith_assignEqc_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_Arith_assignEqc_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_Arith_assignEqc_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_Arith_assignEqc_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_Arith_assignEqc_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Arith_assignEqc_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Arith_assignEqc_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_assignEqc(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_Arith_assignEqc_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Arith_assignEqc_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Arith_assignEqc_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_Arith_assignEqc_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_Arith_assignEqc_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_Arith_assignEqc_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_Arith_assignEqc_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_Arith_assignEqc_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_Arith_assignEqc_spec__0_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__0_spec__0_spec__1_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__0_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__3_spec__5_spec__9(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__3_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__3_spec__5(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__3_spec__4_spec__7_spec__9(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__3_spec__4_spec__7_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__3_spec__4_spec__7(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__3_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__3_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__3_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__0_spec__0_spec__1_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_sortModel___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_sortModel___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_sortModel_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_sortModel_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_sortModel(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_sortModel_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_sortModel_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Meta_Grind_Arith_finalizeModel_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Meta_Grind_Arith_finalizeModel_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_finalizeModel_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_finalizeModel_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_Grind_Arith_finalizeModel___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Grind_Arith_finalizeModel___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_finalizeModel___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_finalizeModel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_finalizeModel___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Meta_Grind_Arith_finalizeModel_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Meta_Grind_Arith_finalizeModel_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_traceModel_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_traceModel_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_traceModel_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_traceModel_spec__0___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_traceModel_spec__0___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_traceModel_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_traceModel_spec__0___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_traceModel_spec__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_traceModel_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_traceModel_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_traceModel_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_traceModel_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_traceModel_spec__1___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_traceModel_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_traceModel_spec__1___closed__1;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_traceModel_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "/"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_traceModel_spec__1___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_traceModel_spec__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_traceModel_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_traceModel_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_traceModel___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Meta_Grind_Arith_traceModel___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_traceModel___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_traceModel___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_traceModel___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Meta_Grind_Arith_traceModel___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Arith_traceModel___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_traceModel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_traceModel___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_cast___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_checkDiseq_spec__1(lean_object* v_a_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = l_Rat_ofInt(v_a_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_checkDiseq_spec__0_spec__0___redArg(lean_object* v_a_3_, lean_object* v_x_4_){
_start:
{
if (!lean_is_scalar(v_x_4_))
{
lean_object* v_key_6_; lean_object* v_value_7_; lean_object* v_tail_8_; uint8_t v___x_9_; 
v_key_6_ = lean_ctor_get(v_x_4_, 0);
v_value_7_ = lean_ctor_get(v_x_4_, 1);
v_tail_8_ = lean_ctor_get(v_x_4_, 2);
v___x_9_ = lean_expr_eqv(v_key_6_, v_a_3_);
if (v___x_9_ == 0)
{
v_x_4_ = v_tail_8_;
goto _start;
}
else
{
lean_object* v___x_11_; 
lean_inc(v_value_7_);
v___x_11_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_11_, 0, v_value_7_);
return v___x_11_;
}
}
else
{
lean_object* v___x_5_; 
v___x_5_ = lean_box(0);
return v___x_5_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_checkDiseq_spec__0_spec__0___redArg___boxed(lean_object* v_a_12_, lean_object* v_x_13_){
_start:
{
lean_object* v_res_14_; 
v_res_14_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_checkDiseq_spec__0_spec__0___redArg(v_a_12_, v_x_13_);
lean_dec(v_x_13_);
lean_dec_ref(v_a_12_);
return v_res_14_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_checkDiseq_spec__0___redArg(lean_object* v_m_15_, lean_object* v_a_16_){
_start:
{
lean_object* v_buckets_17_; lean_object* v___x_18_; uint64_t v___x_19_; uint64_t v___x_20_; uint64_t v___x_21_; uint64_t v_fold_22_; uint64_t v___x_23_; uint64_t v___x_24_; uint64_t v___x_25_; size_t v___x_26_; size_t v___x_27_; size_t v___x_28_; size_t v___x_29_; size_t v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; 
v_buckets_17_ = lean_ctor_get(v_m_15_, 1);
v___x_18_ = lean_array_get_size(v_buckets_17_);
v___x_19_ = l_Lean_Expr_hash(v_a_16_);
v___x_20_ = 32ULL;
v___x_21_ = lean_uint64_shift_right(v___x_19_, v___x_20_);
v_fold_22_ = lean_uint64_xor(v___x_19_, v___x_21_);
v___x_23_ = 16ULL;
v___x_24_ = lean_uint64_shift_right(v_fold_22_, v___x_23_);
v___x_25_ = lean_uint64_xor(v_fold_22_, v___x_24_);
v___x_26_ = lean_uint64_to_usize(v___x_25_);
v___x_27_ = lean_usize_of_nat(v___x_18_);
v___x_28_ = ((size_t)1ULL);
v___x_29_ = lean_usize_sub(v___x_27_, v___x_28_);
v___x_30_ = lean_usize_land(v___x_26_, v___x_29_);
v___x_31_ = lean_array_uget_borrowed(v_buckets_17_, v___x_30_);
v___x_32_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_checkDiseq_spec__0_spec__0___redArg(v_a_16_, v___x_31_);
return v___x_32_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_checkDiseq_spec__0___redArg___boxed(lean_object* v_m_33_, lean_object* v_a_34_){
_start:
{
lean_object* v_res_35_; 
v_res_35_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_checkDiseq_spec__0___redArg(v_m_33_, v_a_34_);
lean_dec_ref(v_a_34_);
lean_dec_ref(v_m_33_);
return v_res_35_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_checkDiseq(lean_object* v_a_36_, lean_object* v_v_37_, lean_object* v_other_38_){
_start:
{
lean_object* v___x_39_; 
v___x_39_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_checkDiseq_spec__0___redArg(v_a_36_, v_other_38_);
if (lean_obj_tag(v___x_39_) == 1)
{
lean_object* v_val_40_; lean_object* v___x_41_; uint8_t v___x_42_; 
v_val_40_ = lean_ctor_get(v___x_39_, 0);
lean_inc(v_val_40_);
lean_dec_ref_known(v___x_39_, 1);
v___x_41_ = l_Rat_ofInt(v_v_37_);
v___x_42_ = l_instDecidableEqRat_decEq(v_val_40_, v___x_41_);
lean_dec_ref(v___x_41_);
lean_dec(v_val_40_);
if (v___x_42_ == 0)
{
uint8_t v___x_43_; 
v___x_43_ = 1;
return v___x_43_;
}
else
{
uint8_t v___x_44_; 
v___x_44_ = 0;
return v___x_44_;
}
}
else
{
uint8_t v___x_45_; 
lean_dec(v___x_39_);
lean_dec(v_v_37_);
v___x_45_ = 1;
return v___x_45_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_checkDiseq___boxed(lean_object* v_a_46_, lean_object* v_v_47_, lean_object* v_other_48_){
_start:
{
uint8_t v_res_49_; lean_object* v_r_50_; 
v_res_49_ = l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_checkDiseq(v_a_46_, v_v_47_, v_other_48_);
lean_dec_ref(v_other_48_);
lean_dec_ref(v_a_46_);
v_r_50_ = lean_box(v_res_49_);
return v_r_50_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_checkDiseq_spec__0(lean_object* v_00_u03b2_51_, lean_object* v_m_52_, lean_object* v_a_53_){
_start:
{
lean_object* v___x_54_; 
v___x_54_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_checkDiseq_spec__0___redArg(v_m_52_, v_a_53_);
return v___x_54_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_checkDiseq_spec__0___boxed(lean_object* v_00_u03b2_55_, lean_object* v_m_56_, lean_object* v_a_57_){
_start:
{
lean_object* v_res_58_; 
v_res_58_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_checkDiseq_spec__0(v_00_u03b2_55_, v_m_56_, v_a_57_);
lean_dec_ref(v_a_57_);
lean_dec_ref(v_m_56_);
return v_res_58_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_checkDiseq_spec__0_spec__0(lean_object* v_00_u03b2_59_, lean_object* v_a_60_, lean_object* v_x_61_){
_start:
{
lean_object* v___x_62_; 
v___x_62_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_checkDiseq_spec__0_spec__0___redArg(v_a_60_, v_x_61_);
return v___x_62_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_checkDiseq_spec__0_spec__0___boxed(lean_object* v_00_u03b2_63_, lean_object* v_a_64_, lean_object* v_x_65_){
_start:
{
lean_object* v_res_66_; 
v_res_66_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_checkDiseq_spec__0_spec__0(v_00_u03b2_63_, v_a_64_, v_x_65_);
lean_dec(v_x_65_);
lean_dec_ref(v_a_64_);
return v_res_66_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__1___redArg(lean_object* v_goal_76_, lean_object* v_e_77_, lean_object* v_a_78_, lean_object* v_v_79_, lean_object* v_as_x27_80_, lean_object* v_b_81_){
_start:
{
if (!lean_is_scalar(v_as_x27_80_))
{
lean_object* v_head_82_; lean_object* v_tail_83_; lean_object* v___x_84_; uint8_t v___y_86_; lean_object* v___x_90_; lean_object* v___x_91_; uint8_t v___x_92_; 
v_head_82_ = lean_ctor_get(v_as_x27_80_, 0);
v_tail_83_ = lean_ctor_get(v_as_x27_80_, 1);
v___x_84_ = lean_box(0);
v___x_90_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__1___redArg___closed__0));
v___x_91_ = l_Lean_Expr_cleanupAnnotations(v_head_82_);
v___x_92_ = l_Lean_Expr_isApp(v___x_91_);
if (v___x_92_ == 0)
{
lean_dec_ref(v___x_91_);
v_as_x27_80_ = v_tail_83_;
v_b_81_ = v___x_90_;
goto _start;
}
else
{
lean_object* v___x_94_; uint8_t v___x_95_; 
v___x_94_ = l_Lean_Expr_appFnCleanup___redArg(v___x_91_);
v___x_95_ = l_Lean_Expr_isApp(v___x_94_);
if (v___x_95_ == 0)
{
lean_dec_ref(v___x_94_);
lean_dec_ref(v___x_91_);
v_as_x27_80_ = v_tail_83_;
v_b_81_ = v___x_90_;
goto _start;
}
else
{
lean_object* v___x_97_; uint8_t v___x_98_; 
v___x_97_ = l_Lean_Expr_appFnCleanup___redArg(v___x_94_);
v___x_98_ = l_Lean_Expr_isApp(v___x_97_);
if (v___x_98_ == 0)
{
lean_dec_ref(v___x_97_);
lean_dec_ref(v___x_94_);
lean_dec_ref(v___x_91_);
v_as_x27_80_ = v_tail_83_;
v_b_81_ = v___x_90_;
goto _start;
}
else
{
lean_object* v___x_100_; lean_object* v___x_101_; uint8_t v___x_102_; 
v___x_100_ = l_Lean_Expr_appFnCleanup___redArg(v___x_97_);
lean_dec_ref(v___x_97_);
v___x_101_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__1___redArg___closed__2));
v___x_102_ = l_Lean_Expr_isConstOf(v___x_100_, v___x_101_);
lean_dec_ref(v___x_100_);
if (v___x_102_ == 0)
{
lean_dec_ref(v___x_94_);
lean_dec_ref(v___x_91_);
v_as_x27_80_ = v_tail_83_;
v_b_81_ = v___x_90_;
goto _start;
}
else
{
lean_object* v___x_104_; 
v___x_104_ = l_Lean_Meta_Grind_Goal_getRoot_x3f(v_goal_76_, v_head_82_);
if (lean_obj_tag(v___x_104_) == 1)
{
lean_object* v_val_105_; lean_object* v___x_106_; uint8_t v___x_107_; 
v_val_105_ = lean_ctor_get(v___x_104_, 0);
lean_inc(v_val_105_);
lean_dec_ref_known(v___x_104_, 1);
v___x_106_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__1___redArg___closed__4));
v___x_107_ = l_Lean_Expr_isConstOf(v_val_105_, v___x_106_);
lean_dec(v_val_105_);
if (v___x_107_ == 0)
{
lean_dec_ref(v___x_94_);
lean_dec_ref(v___x_91_);
v_as_x27_80_ = v_tail_83_;
v_b_81_ = v___x_90_;
goto _start;
}
else
{
lean_object* v_arg_109_; lean_object* v___x_110_; 
v_arg_109_ = lean_ctor_get(v___x_94_, 1);
lean_inc_ref(v_arg_109_);
lean_dec_ref(v___x_94_);
v___x_110_ = l_Lean_Meta_Grind_Goal_getRoot_x3f(v_goal_76_, v_arg_109_);
lean_dec_ref(v_arg_109_);
if (lean_obj_tag(v___x_110_) == 1)
{
lean_object* v_val_111_; lean_object* v_arg_112_; lean_object* v___x_113_; 
v_val_111_ = lean_ctor_get(v___x_110_, 0);
lean_inc(v_val_111_);
lean_dec_ref_known(v___x_110_, 1);
v_arg_112_ = lean_ctor_get(v___x_91_, 1);
lean_inc_ref(v_arg_112_);
lean_dec_ref(v___x_91_);
v___x_113_ = l_Lean_Meta_Grind_Goal_getRoot_x3f(v_goal_76_, v_arg_112_);
lean_dec_ref(v_arg_112_);
if (lean_obj_tag(v___x_113_) == 1)
{
lean_object* v_val_114_; lean_object* v___x_116_; uint8_t v_isShared_117_; uint8_t v_isSharedCheck_132_; 
v_val_114_ = lean_ctor_get(v___x_113_, 0);
v_isSharedCheck_132_ = !lean_is_exclusive(v___x_113_);
if (v_isSharedCheck_132_ == 0)
{
v___x_116_ = v___x_113_;
v_isShared_117_ = v_isSharedCheck_132_;
goto v_resetjp_115_;
}
else
{
lean_inc(v_val_114_);
lean_dec(v___x_113_);
v___x_116_ = lean_box(0);
v_isShared_117_ = v_isSharedCheck_132_;
goto v_resetjp_115_;
}
v_resetjp_115_:
{
uint8_t v___y_119_; uint8_t v___x_124_; 
v___x_124_ = lean_expr_eqv(v_val_111_, v_e_77_);
if (v___x_124_ == 0)
{
lean_del_object(v___x_116_);
v___y_119_ = v___x_124_;
goto v___jp_118_;
}
else
{
uint8_t v___x_125_; 
lean_inc(v_v_79_);
v___x_125_ = l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_checkDiseq(v_a_78_, v_v_79_, v_val_114_);
if (v___x_125_ == 0)
{
lean_object* v___x_126_; lean_object* v___x_128_; 
lean_dec(v_val_114_);
lean_dec(v_val_111_);
lean_dec(v_v_79_);
v___x_126_ = lean_box(v___x_125_);
if (v_isShared_117_ == 0)
{
lean_ctor_set(v___x_116_, 0, v___x_126_);
v___x_128_ = v___x_116_;
goto v_reusejp_127_;
}
else
{
lean_object* v_reuseFailAlloc_130_; 
v_reuseFailAlloc_130_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_130_, 0, v___x_126_);
v___x_128_ = v_reuseFailAlloc_130_;
goto v_reusejp_127_;
}
v_reusejp_127_:
{
lean_object* v___x_129_; 
v___x_129_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_129_, 0, v___x_128_);
lean_ctor_set(v___x_129_, 1, v___x_84_);
return v___x_129_;
}
}
else
{
uint8_t v___x_131_; 
lean_del_object(v___x_116_);
v___x_131_ = 0;
v___y_119_ = v___x_131_;
goto v___jp_118_;
}
}
v___jp_118_:
{
uint8_t v___x_120_; 
v___x_120_ = lean_expr_eqv(v_val_114_, v_e_77_);
lean_dec(v_val_114_);
if (v___x_120_ == 0)
{
lean_dec(v_val_111_);
v_as_x27_80_ = v_tail_83_;
v_b_81_ = v___x_90_;
goto _start;
}
else
{
uint8_t v___x_122_; 
lean_inc(v_v_79_);
v___x_122_ = l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_checkDiseq(v_a_78_, v_v_79_, v_val_111_);
lean_dec(v_val_111_);
if (v___x_122_ == 0)
{
lean_dec(v_v_79_);
v___y_86_ = v___y_119_;
goto v___jp_85_;
}
else
{
if (v___y_119_ == 0)
{
v_as_x27_80_ = v_tail_83_;
v_b_81_ = v___x_90_;
goto _start;
}
else
{
lean_dec(v_v_79_);
v___y_86_ = v___y_119_;
goto v___jp_85_;
}
}
}
}
}
}
else
{
lean_dec(v___x_113_);
lean_dec(v_val_111_);
v_as_x27_80_ = v_tail_83_;
v_b_81_ = v___x_90_;
goto _start;
}
}
else
{
lean_dec(v___x_110_);
lean_dec_ref(v___x_91_);
v_as_x27_80_ = v_tail_83_;
v_b_81_ = v___x_90_;
goto _start;
}
}
}
else
{
lean_dec(v___x_104_);
lean_dec_ref(v___x_94_);
lean_dec_ref(v___x_91_);
v_as_x27_80_ = v_tail_83_;
v_b_81_ = v___x_90_;
goto _start;
}
}
}
}
}
v___jp_85_:
{
lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; 
v___x_87_ = lean_box(v___y_86_);
v___x_88_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_88_, 0, v___x_87_);
v___x_89_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_89_, 0, v___x_88_);
lean_ctor_set(v___x_89_, 1, v___x_84_);
return v___x_89_;
}
}
else
{
lean_dec(v_v_79_);
lean_inc_ref(v_b_81_);
return v_b_81_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__1___redArg___boxed(lean_object* v_goal_136_, lean_object* v_e_137_, lean_object* v_a_138_, lean_object* v_v_139_, lean_object* v_as_x27_140_, lean_object* v_b_141_){
_start:
{
lean_object* v_res_142_; 
v_res_142_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__1___redArg(v_goal_136_, v_e_137_, v_a_138_, v_v_139_, v_as_x27_140_, v_b_141_);
lean_dec_ref(v_b_141_);
lean_dec(v_as_x27_140_);
lean_dec_ref(v_a_138_);
lean_dec_ref(v_e_137_);
lean_dec_ref(v_goal_136_);
return v_res_142_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_143_, lean_object* v_vals_144_, lean_object* v_k_145_, lean_object* v_miss_146_, size_t v_i_147_){
_start:
{
size_t v___x_148_; uint8_t v___x_149_; 
v___x_148_ = lean_array_size(v_keys_143_);
v___x_149_ = lean_usize_dec_lt(v_i_147_, v___x_148_);
if (v___x_149_ == 0)
{
lean_inc(v_miss_146_);
return v_miss_146_;
}
else
{
lean_object* v_key_150_; size_t v___x_151_; size_t v___x_152_; uint8_t v___x_153_; 
v_key_150_ = lean_array_uget_borrowed(v_keys_143_, v_i_147_);
v___x_151_ = lean_ptr_addr(v_k_145_);
v___x_152_ = lean_ptr_addr(v_key_150_);
v___x_153_ = lean_usize_dec_eq(v___x_151_, v___x_152_);
if (v___x_153_ == 0)
{
size_t v___x_154_; size_t v___x_155_; 
v___x_154_ = ((size_t)1ULL);
v___x_155_ = lean_usize_add(v_i_147_, v___x_154_);
v_i_147_ = v___x_155_;
goto _start;
}
else
{
lean_object* v___x_157_; lean_object* v___x_158_; 
v___x_157_ = lean_array_uget_borrowed(v_vals_144_, v_i_147_);
lean_inc(v___x_157_);
v___x_158_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_158_, 0, v___x_157_);
return v___x_158_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_159_, lean_object* v_vals_160_, lean_object* v_k_161_, lean_object* v_miss_162_, lean_object* v_i_163_){
_start:
{
size_t v_i_boxed_164_; lean_object* v_res_165_; 
v_i_boxed_164_ = lean_unbox_usize(v_i_163_);
lean_dec(v_i_163_);
v_res_165_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__0_spec__0_spec__1___redArg(v_keys_159_, v_vals_160_, v_k_161_, v_miss_162_, v_i_boxed_164_);
lean_dec(v_miss_162_);
lean_dec_ref(v_k_161_);
lean_dec_ref(v_vals_160_);
lean_dec_ref(v_keys_159_);
return v_res_165_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__0_spec__0___redArg(lean_object* v_x_166_, size_t v_x_167_, lean_object* v_x_168_){
_start:
{
if (lean_ptr_tag(v_x_166_) == 0)
{
lean_object* v_es_169_; lean_object* v___x_170_; size_t v___x_171_; size_t v___x_172_; lean_object* v_j_173_; lean_object* v___x_174_; 
v_es_169_ = lean_ctor_get(v_x_166_, 0);
v___x_170_ = lean_box(2);
v___x_171_ = ((size_t)31ULL);
v___x_172_ = lean_usize_land(v_x_167_, v___x_171_);
v_j_173_ = lean_usize_to_nat(v___x_172_);
v___x_174_ = lean_array_get_borrowed(v___x_170_, v_es_169_, v_j_173_);
lean_dec(v_j_173_);
switch(lean_obj_tag(v___x_174_))
{
case 0:
{
lean_object* v_key_175_; lean_object* v_val_176_; size_t v___x_177_; size_t v___x_178_; uint8_t v___x_179_; 
v_key_175_ = lean_ctor_get(v___x_174_, 0);
v_val_176_ = lean_ctor_get(v___x_174_, 1);
v___x_177_ = lean_ptr_addr(v_x_168_);
v___x_178_ = lean_ptr_addr(v_key_175_);
v___x_179_ = lean_usize_dec_eq(v___x_177_, v___x_178_);
if (v___x_179_ == 0)
{
lean_object* v___x_180_; 
v___x_180_ = lean_box(0);
return v___x_180_;
}
else
{
lean_object* v___x_181_; 
lean_inc(v_val_176_);
v___x_181_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_181_, 0, v_val_176_);
return v___x_181_;
}
}
case 1:
{
lean_object* v_node_182_; size_t v___x_183_; size_t v___x_184_; 
v_node_182_ = lean_ctor_get(v___x_174_, 0);
v___x_183_ = ((size_t)5ULL);
v___x_184_ = lean_usize_shift_right(v_x_167_, v___x_183_);
v_x_166_ = v_node_182_;
v_x_167_ = v___x_184_;
goto _start;
}
case 2:
{
lean_object* v___x_186_; 
v___x_186_ = lean_box(0);
return v___x_186_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_187_; lean_object* v_vs_188_; lean_object* v___x_189_; size_t v_i_190_; lean_object* v___x_191_; 
v_ks_187_ = lean_ctor_get(v_x_166_, 0);
v_vs_188_ = lean_ctor_get(v_x_166_, 1);
v___x_189_ = lean_box(0);
v_i_190_ = ((size_t)0ULL);
v___x_191_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__0_spec__0_spec__1___redArg(v_ks_187_, v_vs_188_, v_x_168_, v___x_189_, v_i_190_);
return v___x_191_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__0_spec__0___redArg___boxed(lean_object* v_x_192_, lean_object* v_x_193_, lean_object* v_x_194_){
_start:
{
size_t v_x_1249__boxed_195_; lean_object* v_res_196_; 
v_x_1249__boxed_195_ = lean_unbox_usize(v_x_193_);
lean_dec(v_x_193_);
v_res_196_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__0_spec__0___redArg(v_x_192_, v_x_1249__boxed_195_, v_x_194_);
lean_dec_ref(v_x_194_);
lean_dec_ref(v_x_192_);
return v_res_196_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__0___redArg(lean_object* v_x_197_, lean_object* v_x_198_){
_start:
{
size_t v___x_199_; size_t v___x_200_; size_t v___x_201_; uint64_t v___x_202_; size_t v___x_203_; lean_object* v___x_204_; 
v___x_199_ = lean_ptr_addr(v_x_198_);
v___x_200_ = ((size_t)3ULL);
v___x_201_ = lean_usize_shift_right(v___x_199_, v___x_200_);
v___x_202_ = lean_usize_to_uint64(v___x_201_);
v___x_203_ = lean_uint64_to_usize(v___x_202_);
v___x_204_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__0_spec__0___redArg(v_x_197_, v___x_203_, v_x_198_);
return v___x_204_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__0___redArg___boxed(lean_object* v_x_205_, lean_object* v_x_206_){
_start:
{
lean_object* v_res_207_; 
v_res_207_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__0___redArg(v_x_205_, v_x_206_);
lean_dec_ref(v_x_206_);
lean_dec_ref(v_x_205_);
return v_res_207_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs(lean_object* v_goal_208_, lean_object* v_a_209_, lean_object* v_e_210_, lean_object* v_v_211_){
_start:
{
lean_object* v_toGoalState_212_; lean_object* v_parents_213_; lean_object* v___x_214_; 
v_toGoalState_212_ = lean_ctor_get(v_goal_208_, 0);
v_parents_213_ = lean_ctor_get(v_toGoalState_212_, 3);
v___x_214_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__0___redArg(v_parents_213_, v_e_210_);
if (lean_obj_tag(v___x_214_) == 1)
{
lean_object* v_val_215_; lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v___x_218_; lean_object* v_fst_219_; 
v_val_215_ = lean_ctor_get(v___x_214_, 0);
lean_inc(v_val_215_);
lean_dec_ref_known(v___x_214_, 1);
v___x_216_ = l_Lean_Meta_Grind_ParentSet_elems(v_val_215_);
lean_dec(v_val_215_);
v___x_217_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__1___redArg___closed__0));
v___x_218_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__1___redArg(v_goal_208_, v_e_210_, v_a_209_, v_v_211_, v___x_216_, v___x_217_);
lean_dec(v___x_216_);
v_fst_219_ = lean_ctor_get(v___x_218_, 0);
lean_inc(v_fst_219_);
lean_dec_ref(v___x_218_);
if (!lean_is_scalar(v_fst_219_))
{
lean_object* v_val_221_; uint8_t v___x_222_; 
v_val_221_ = lean_ctor_get(v_fst_219_, 0);
lean_inc(v_val_221_);
lean_dec_ref_known(v_fst_219_, 1);
v___x_222_ = lean_unbox(v_val_221_);
lean_dec(v_val_221_);
return v___x_222_;
}
else
{
uint8_t v___x_220_; 
v___x_220_ = 1;
return v___x_220_;
}
}
else
{
uint8_t v___x_223_; 
lean_dec(v___x_214_);
lean_dec(v_v_211_);
v___x_223_ = 1;
return v___x_223_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs___boxed(lean_object* v_goal_224_, lean_object* v_a_225_, lean_object* v_e_226_, lean_object* v_v_227_){
_start:
{
uint8_t v_res_228_; lean_object* v_r_229_; 
v_res_228_ = l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs(v_goal_224_, v_a_225_, v_e_226_, v_v_227_);
lean_dec_ref(v_e_226_);
lean_dec_ref(v_a_225_);
lean_dec_ref(v_goal_224_);
v_r_229_ = lean_box(v_res_228_);
return v_r_229_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__0(lean_object* v_00_u03b2_230_, lean_object* v_x_231_, lean_object* v_x_232_){
_start:
{
lean_object* v___x_233_; 
v___x_233_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__0___redArg(v_x_231_, v_x_232_);
return v___x_233_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__0___boxed(lean_object* v_00_u03b2_234_, lean_object* v_x_235_, lean_object* v_x_236_){
_start:
{
lean_object* v_res_237_; 
v_res_237_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__0(v_00_u03b2_234_, v_x_235_, v_x_236_);
lean_dec_ref(v_x_236_);
lean_dec_ref(v_x_235_);
return v_res_237_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__1(lean_object* v_goal_238_, lean_object* v_e_239_, lean_object* v_a_240_, lean_object* v_v_241_, lean_object* v_as_242_, lean_object* v_as_x27_243_, lean_object* v_b_244_, lean_object* v_a_245_){
_start:
{
lean_object* v___x_246_; 
v___x_246_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__1___redArg(v_goal_238_, v_e_239_, v_a_240_, v_v_241_, v_as_x27_243_, v_b_244_);
return v___x_246_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__1___boxed(lean_object* v_goal_247_, lean_object* v_e_248_, lean_object* v_a_249_, lean_object* v_v_250_, lean_object* v_as_251_, lean_object* v_as_x27_252_, lean_object* v_b_253_, lean_object* v_a_254_){
_start:
{
lean_object* v_res_255_; 
v_res_255_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__1(v_goal_247_, v_e_248_, v_a_249_, v_v_250_, v_as_251_, v_as_x27_252_, v_b_253_, v_a_254_);
lean_dec_ref(v_b_253_);
lean_dec(v_as_x27_252_);
lean_dec(v_as_251_);
lean_dec_ref(v_a_249_);
lean_dec_ref(v_e_248_);
lean_dec_ref(v_goal_247_);
return v_res_255_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__0_spec__0(lean_object* v_00_u03b2_256_, lean_object* v_x_257_, size_t v_x_258_, lean_object* v_x_259_){
_start:
{
lean_object* v___x_260_; 
v___x_260_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__0_spec__0___redArg(v_x_257_, v_x_258_, v_x_259_);
return v___x_260_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__0_spec__0___boxed(lean_object* v_00_u03b2_261_, lean_object* v_x_262_, lean_object* v_x_263_, lean_object* v_x_264_){
_start:
{
size_t v_x_1354__boxed_265_; lean_object* v_res_266_; 
v_x_1354__boxed_265_ = lean_unbox_usize(v_x_263_);
lean_dec(v_x_263_);
v_res_266_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__0_spec__0(v_00_u03b2_261_, v_x_262_, v_x_1354__boxed_265_, v_x_264_);
lean_dec_ref(v_x_264_);
lean_dec_ref(v_x_262_);
return v_res_266_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_267_, lean_object* v_keys_268_, lean_object* v_vals_269_, lean_object* v_heq_270_, lean_object* v_k_271_, lean_object* v_miss_272_, size_t v_i_273_){
_start:
{
lean_object* v___x_274_; 
v___x_274_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__0_spec__0_spec__1___redArg(v_keys_268_, v_vals_269_, v_k_271_, v_miss_272_, v_i_273_);
return v___x_274_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_275_, lean_object* v_keys_276_, lean_object* v_vals_277_, lean_object* v_heq_278_, lean_object* v_k_279_, lean_object* v_miss_280_, lean_object* v_i_281_){
_start:
{
size_t v_i_boxed_282_; lean_object* v_res_283_; 
v_i_boxed_282_ = lean_unbox_usize(v_i_281_);
lean_dec(v_i_281_);
v_res_283_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_spec__0_spec__0_spec__1(v_00_u03b2_275_, v_keys_276_, v_vals_277_, v_heq_278_, v_k_279_, v_miss_280_, v_i_boxed_282_);
lean_dec(v_miss_280_);
lean_dec_ref(v_k_279_);
lean_dec_ref(v_vals_277_);
lean_dec_ref(v_keys_276_);
return v_res_283_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go_spec__0_spec__0___redArg(lean_object* v_a_284_, lean_object* v_x_285_){
_start:
{
if (!lean_is_scalar(v_x_285_))
{
lean_object* v_key_287_; lean_object* v_tail_288_; uint8_t v___x_289_; 
v_key_287_ = lean_ctor_get(v_x_285_, 0);
v_tail_288_ = lean_ctor_get(v_x_285_, 2);
v___x_289_ = lean_int_dec_eq(v_key_287_, v_a_284_);
if (v___x_289_ == 0)
{
v_x_285_ = v_tail_288_;
goto _start;
}
else
{
return v___x_289_;
}
}
else
{
uint8_t v___x_286_; 
v___x_286_ = 0;
return v___x_286_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go_spec__0_spec__0___redArg___boxed(lean_object* v_a_291_, lean_object* v_x_292_){
_start:
{
uint8_t v_res_293_; lean_object* v_r_294_; 
v_res_293_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go_spec__0_spec__0___redArg(v_a_291_, v_x_292_);
lean_dec(v_x_292_);
lean_dec(v_a_291_);
v_r_294_ = lean_box(v_res_293_);
return v_r_294_;
}
}
static lean_object* _init_l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v_natZero_295_; lean_object* v_intZero_296_; 
v_natZero_295_ = lean_unsigned_to_nat(0u);
v_intZero_296_ = lean_nat_to_int(v_natZero_295_);
return v_intZero_296_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go_spec__0___redArg(lean_object* v_m_297_, lean_object* v_a_298_){
_start:
{
lean_object* v_buckets_299_; lean_object* v___x_300_; uint64_t v___y_302_; lean_object* v_intZero_316_; uint8_t v_isNeg_317_; 
v_buckets_299_ = lean_ctor_get(v_m_297_, 1);
v___x_300_ = lean_array_get_size(v_buckets_299_);
v_intZero_316_ = lean_obj_once(&l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go_spec__0___redArg___closed__0, &l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go_spec__0___redArg___closed__0_once, _init_l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go_spec__0___redArg___closed__0);
v_isNeg_317_ = lean_int_dec_lt(v_a_298_, v_intZero_316_);
if (v_isNeg_317_ == 0)
{
lean_object* v_a_318_; lean_object* v___x_319_; lean_object* v___x_320_; uint64_t v___x_321_; 
v_a_318_ = lean_nat_abs(v_a_298_);
v___x_319_ = lean_unsigned_to_nat(2u);
v___x_320_ = lean_nat_mul(v___x_319_, v_a_318_);
lean_dec(v_a_318_);
v___x_321_ = lean_uint64_of_nat(v___x_320_);
lean_dec(v___x_320_);
v___y_302_ = v___x_321_;
goto v___jp_301_;
}
else
{
lean_object* v_abs_322_; lean_object* v_one_323_; lean_object* v_a_324_; lean_object* v___x_325_; lean_object* v___x_326_; lean_object* v___x_327_; uint64_t v___x_328_; 
v_abs_322_ = lean_nat_abs(v_a_298_);
v_one_323_ = lean_unsigned_to_nat(1u);
v_a_324_ = lean_nat_sub(v_abs_322_, v_one_323_);
lean_dec(v_abs_322_);
v___x_325_ = lean_unsigned_to_nat(2u);
v___x_326_ = lean_nat_mul(v___x_325_, v_a_324_);
lean_dec(v_a_324_);
v___x_327_ = lean_nat_add(v___x_326_, v_one_323_);
lean_dec(v___x_326_);
v___x_328_ = lean_uint64_of_nat(v___x_327_);
lean_dec(v___x_327_);
v___y_302_ = v___x_328_;
goto v___jp_301_;
}
v___jp_301_:
{
uint64_t v___x_303_; uint64_t v___x_304_; uint64_t v_fold_305_; uint64_t v___x_306_; uint64_t v___x_307_; uint64_t v___x_308_; size_t v___x_309_; size_t v___x_310_; size_t v___x_311_; size_t v___x_312_; size_t v___x_313_; lean_object* v___x_314_; uint8_t v___x_315_; 
v___x_303_ = 32ULL;
v___x_304_ = lean_uint64_shift_right(v___y_302_, v___x_303_);
v_fold_305_ = lean_uint64_xor(v___y_302_, v___x_304_);
v___x_306_ = 16ULL;
v___x_307_ = lean_uint64_shift_right(v_fold_305_, v___x_306_);
v___x_308_ = lean_uint64_xor(v_fold_305_, v___x_307_);
v___x_309_ = lean_uint64_to_usize(v___x_308_);
v___x_310_ = lean_usize_of_nat(v___x_300_);
v___x_311_ = ((size_t)1ULL);
v___x_312_ = lean_usize_sub(v___x_310_, v___x_311_);
v___x_313_ = lean_usize_land(v___x_309_, v___x_312_);
v___x_314_ = lean_array_uget_borrowed(v_buckets_299_, v___x_313_);
v___x_315_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go_spec__0_spec__0___redArg(v_a_298_, v___x_314_);
return v___x_315_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go_spec__0___redArg___boxed(lean_object* v_m_329_, lean_object* v_a_330_){
_start:
{
uint8_t v_res_331_; lean_object* v_r_332_; 
v_res_331_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go_spec__0___redArg(v_m_329_, v_a_330_);
lean_dec(v_a_330_);
lean_dec_ref(v_m_329_);
v_r_332_ = lean_box(v_res_331_);
return v_r_332_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go___closed__0(void){
_start:
{
lean_object* v___x_333_; lean_object* v___x_334_; 
v___x_333_ = lean_unsigned_to_nat(1u);
v___x_334_ = lean_nat_to_int(v___x_333_);
return v___x_334_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go(lean_object* v_goal_335_, lean_object* v_a_336_, lean_object* v_e_337_, lean_object* v_alreadyUsed_338_, lean_object* v_next_339_){
_start:
{
uint8_t v___x_340_; 
v___x_340_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go_spec__0___redArg(v_alreadyUsed_338_, v_next_339_);
if (v___x_340_ == 0)
{
uint8_t v___x_341_; 
lean_inc(v_next_339_);
v___x_341_ = l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs(v_goal_335_, v_a_336_, v_e_337_, v_next_339_);
if (v___x_341_ == 0)
{
lean_object* v___x_342_; lean_object* v___x_343_; 
v___x_342_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go___closed__0);
v___x_343_ = lean_int_add(v_next_339_, v___x_342_);
lean_dec(v_next_339_);
v_next_339_ = v___x_343_;
goto _start;
}
else
{
return v_next_339_;
}
}
else
{
lean_object* v___x_345_; lean_object* v___x_346_; 
v___x_345_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go___closed__0);
v___x_346_ = lean_int_add(v_next_339_, v___x_345_);
lean_dec(v_next_339_);
v_next_339_ = v___x_346_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go___boxed(lean_object* v_goal_348_, lean_object* v_a_349_, lean_object* v_e_350_, lean_object* v_alreadyUsed_351_, lean_object* v_next_352_){
_start:
{
lean_object* v_res_353_; 
v_res_353_ = l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go(v_goal_348_, v_a_349_, v_e_350_, v_alreadyUsed_351_, v_next_352_);
lean_dec_ref(v_alreadyUsed_351_);
lean_dec_ref(v_e_350_);
lean_dec_ref(v_a_349_);
lean_dec_ref(v_goal_348_);
return v_res_353_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go_spec__0(lean_object* v_00_u03b2_354_, lean_object* v_m_355_, lean_object* v_a_356_){
_start:
{
uint8_t v___x_357_; 
v___x_357_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go_spec__0___redArg(v_m_355_, v_a_356_);
return v___x_357_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go_spec__0___boxed(lean_object* v_00_u03b2_358_, lean_object* v_m_359_, lean_object* v_a_360_){
_start:
{
uint8_t v_res_361_; lean_object* v_r_362_; 
v_res_361_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go_spec__0(v_00_u03b2_358_, v_m_359_, v_a_360_);
lean_dec(v_a_360_);
lean_dec_ref(v_m_359_);
v_r_362_ = lean_box(v_res_361_);
return v_r_362_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go_spec__0_spec__0(lean_object* v_00_u03b2_363_, lean_object* v_a_364_, lean_object* v_x_365_){
_start:
{
uint8_t v___x_366_; 
v___x_366_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go_spec__0_spec__0___redArg(v_a_364_, v_x_365_);
return v___x_366_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go_spec__0_spec__0___boxed(lean_object* v_00_u03b2_367_, lean_object* v_a_368_, lean_object* v_x_369_){
_start:
{
uint8_t v_res_370_; lean_object* v_r_371_; 
v_res_370_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go_spec__0_spec__0(v_00_u03b2_367_, v_a_368_, v_x_369_);
lean_dec(v_x_369_);
lean_dec(v_a_368_);
v_r_371_ = lean_box(v_res_370_);
return v_r_371_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_pickUnusedValue(lean_object* v_goal_372_, lean_object* v_a_373_, lean_object* v_e_374_, lean_object* v_next_375_, lean_object* v_alreadyUsed_376_){
_start:
{
lean_object* v___x_377_; 
v___x_377_ = l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go(v_goal_372_, v_a_373_, v_e_374_, v_alreadyUsed_376_, v_next_375_);
return v___x_377_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_pickUnusedValue___boxed(lean_object* v_goal_378_, lean_object* v_a_379_, lean_object* v_e_380_, lean_object* v_next_381_, lean_object* v_alreadyUsed_382_){
_start:
{
lean_object* v_res_383_; 
v_res_383_ = l_Lean_Meta_Grind_Arith_pickUnusedValue(v_goal_378_, v_a_379_, v_e_380_, v_next_381_, v_alreadyUsed_382_);
lean_dec_ref(v_alreadyUsed_382_);
lean_dec_ref(v_e_380_);
lean_dec_ref(v_a_379_);
lean_dec_ref(v_goal_378_);
return v_res_383_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_Arith_isInterpretedTerm(lean_object* v_e_469_){
_start:
{
uint8_t v___x_475_; 
v___x_475_ = l_Lean_Meta_Grind_Arith_isNatNum(v_e_469_);
if (v___x_475_ == 0)
{
uint8_t v___x_476_; 
v___x_476_ = l_Lean_Meta_Grind_Arith_isIntNum(v_e_469_);
if (v___x_476_ == 0)
{
lean_object* v___x_477_; uint8_t v___x_478_; 
v___x_477_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__7));
v___x_478_ = l_Lean_Expr_isAppOf(v_e_469_, v___x_477_);
if (v___x_478_ == 0)
{
lean_object* v___x_479_; uint8_t v___x_480_; 
v___x_479_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__10));
v___x_480_ = l_Lean_Expr_isAppOf(v_e_469_, v___x_479_);
if (v___x_480_ == 0)
{
lean_object* v___x_481_; uint8_t v___x_482_; 
v___x_481_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__13));
v___x_482_ = l_Lean_Expr_isAppOf(v_e_469_, v___x_481_);
if (v___x_482_ == 0)
{
lean_object* v___x_483_; uint8_t v___x_484_; 
v___x_483_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__16));
v___x_484_ = l_Lean_Expr_isAppOf(v_e_469_, v___x_483_);
if (v___x_484_ == 0)
{
lean_object* v___x_485_; uint8_t v___x_486_; 
v___x_485_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__19));
v___x_486_ = l_Lean_Expr_isAppOf(v_e_469_, v___x_485_);
if (v___x_486_ == 0)
{
lean_object* v___x_487_; uint8_t v___x_488_; 
v___x_487_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__22));
v___x_488_ = l_Lean_Expr_isAppOf(v_e_469_, v___x_487_);
if (v___x_488_ == 0)
{
lean_object* v___x_489_; uint8_t v___x_490_; 
v___x_489_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__25));
v___x_490_ = l_Lean_Expr_isAppOf(v_e_469_, v___x_489_);
if (v___x_490_ == 0)
{
lean_object* v___x_491_; uint8_t v___x_492_; 
v___x_491_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__28));
v___x_492_ = l_Lean_Expr_isAppOf(v_e_469_, v___x_491_);
if (v___x_492_ == 0)
{
lean_object* v___x_493_; uint8_t v___x_494_; 
v___x_493_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__31));
v___x_494_ = l_Lean_Expr_isAppOf(v_e_469_, v___x_493_);
if (v___x_494_ == 0)
{
lean_object* v___x_495_; uint8_t v___x_496_; 
v___x_495_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__34));
v___x_496_ = l_Lean_Expr_isAppOf(v_e_469_, v___x_495_);
if (v___x_496_ == 0)
{
lean_object* v___x_497_; uint8_t v___x_498_; 
v___x_497_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__37));
v___x_498_ = l_Lean_Expr_isAppOf(v_e_469_, v___x_497_);
if (v___x_498_ == 0)
{
uint8_t v___x_499_; 
v___x_499_ = l_Lean_Expr_isIte(v_e_469_);
if (v___x_499_ == 0)
{
uint8_t v___x_500_; 
v___x_500_ = l_Lean_Expr_isDIte(v_e_469_);
if (v___x_500_ == 0)
{
lean_object* v___x_501_; uint8_t v___x_502_; 
v___x_501_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__40));
v___x_502_ = l_Lean_Expr_isAppOf(v_e_469_, v___x_501_);
if (v___x_502_ == 0)
{
lean_object* v___x_503_; uint8_t v___x_504_; 
v___x_503_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__43));
v___x_504_ = l_Lean_Expr_isAppOf(v_e_469_, v___x_503_);
if (v___x_504_ == 0)
{
lean_object* v___x_505_; uint8_t v___x_506_; 
v___x_505_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__49));
v___x_506_ = l_Lean_Expr_isAppOf(v_e_469_, v___x_505_);
if (v___x_506_ == 0)
{
if (lean_ptr_tag(v_e_469_) == 9)
{
lean_object* v_a_507_; 
v_a_507_ = lean_ctor_get(v_e_469_, 0);
if (lean_ptr_tag(v_a_507_) == 0)
{
uint8_t v___x_508_; 
v___x_508_ = 1;
return v___x_508_;
}
else
{
goto v___jp_470_;
}
}
else
{
goto v___jp_470_;
}
}
else
{
return v___x_506_;
}
}
else
{
return v___x_504_;
}
}
else
{
return v___x_502_;
}
}
else
{
return v___x_500_;
}
}
else
{
return v___x_499_;
}
}
else
{
return v___x_498_;
}
}
else
{
return v___x_496_;
}
}
else
{
return v___x_494_;
}
}
else
{
return v___x_492_;
}
}
else
{
return v___x_490_;
}
}
else
{
return v___x_488_;
}
}
else
{
return v___x_486_;
}
}
else
{
return v___x_484_;
}
}
else
{
return v___x_482_;
}
}
else
{
return v___x_480_;
}
}
else
{
return v___x_478_;
}
}
else
{
return v___x_476_;
}
}
else
{
return v___x_475_;
}
v___jp_470_:
{
lean_object* v___x_471_; uint8_t v___x_472_; 
v___x_471_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__2));
v___x_472_ = l_Lean_Expr_isAppOf(v_e_469_, v___x_471_);
if (v___x_472_ == 0)
{
lean_object* v___x_473_; uint8_t v___x_474_; 
v___x_473_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_isInterpretedTerm___closed__4));
v___x_474_ = l_Lean_Expr_isAppOf(v_e_469_, v___x_473_);
return v___x_474_;
}
else
{
return v___x_472_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_isInterpretedTerm___boxed(lean_object* v_e_509_){
_start:
{
uint8_t v_res_510_; lean_object* v_r_511_; 
v_res_510_ = l_Lean_Meta_Grind_Arith_isInterpretedTerm(v_e_509_);
lean_dec_ref(v_e_509_);
v_r_511_ = lean_box(v_res_510_);
return v_r_511_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_Arith_assignEqc_spec__0_spec__1_spec__2_spec__4___redArg(lean_object* v_x_512_, lean_object* v_x_513_){
_start:
{
if (!lean_is_scalar(v_x_513_))
{
lean_object* v_key_514_; lean_object* v_value_515_; lean_object* v_tail_516_; lean_object* v___x_518_; uint8_t v_isShared_519_; uint8_t v_isSharedCheck_539_; 
v_key_514_ = lean_ctor_get(v_x_513_, 0);
v_value_515_ = lean_ctor_get(v_x_513_, 1);
v_tail_516_ = lean_ctor_get(v_x_513_, 2);
v_isSharedCheck_539_ = !lean_is_exclusive(v_x_513_);
if (v_isSharedCheck_539_ == 0)
{
v___x_518_ = v_x_513_;
v_isShared_519_ = v_isSharedCheck_539_;
goto v_resetjp_517_;
}
else
{
lean_inc(v_tail_516_);
lean_inc(v_value_515_);
lean_inc(v_key_514_);
lean_dec(v_x_513_);
v___x_518_ = lean_box(0);
v_isShared_519_ = v_isSharedCheck_539_;
goto v_resetjp_517_;
}
v_resetjp_517_:
{
lean_object* v___x_520_; uint64_t v___x_521_; uint64_t v___x_522_; uint64_t v___x_523_; uint64_t v_fold_524_; uint64_t v___x_525_; uint64_t v___x_526_; uint64_t v___x_527_; size_t v___x_528_; size_t v___x_529_; size_t v___x_530_; size_t v___x_531_; size_t v___x_532_; lean_object* v___x_533_; lean_object* v___x_535_; 
v___x_520_ = lean_array_get_size(v_x_512_);
v___x_521_ = l_Lean_Expr_hash(v_key_514_);
v___x_522_ = 32ULL;
v___x_523_ = lean_uint64_shift_right(v___x_521_, v___x_522_);
v_fold_524_ = lean_uint64_xor(v___x_521_, v___x_523_);
v___x_525_ = 16ULL;
v___x_526_ = lean_uint64_shift_right(v_fold_524_, v___x_525_);
v___x_527_ = lean_uint64_xor(v_fold_524_, v___x_526_);
v___x_528_ = lean_uint64_to_usize(v___x_527_);
v___x_529_ = lean_usize_of_nat(v___x_520_);
v___x_530_ = ((size_t)1ULL);
v___x_531_ = lean_usize_sub(v___x_529_, v___x_530_);
v___x_532_ = lean_usize_land(v___x_528_, v___x_531_);
v___x_533_ = lean_array_uget_borrowed(v_x_512_, v___x_532_);
lean_inc(v___x_533_);
if (v_isShared_519_ == 0)
{
lean_ctor_set(v___x_518_, 2, v___x_533_);
v___x_535_ = v___x_518_;
goto v_reusejp_534_;
}
else
{
lean_object* v_reuseFailAlloc_538_; 
v_reuseFailAlloc_538_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_538_, 0, v_key_514_);
lean_ctor_set(v_reuseFailAlloc_538_, 1, v_value_515_);
lean_ctor_set(v_reuseFailAlloc_538_, 2, v___x_533_);
v___x_535_ = v_reuseFailAlloc_538_;
goto v_reusejp_534_;
}
v_reusejp_534_:
{
lean_object* v___x_536_; 
v___x_536_ = lean_array_uset(v_x_512_, v___x_532_, v___x_535_);
v_x_512_ = v___x_536_;
v_x_513_ = v_tail_516_;
goto _start;
}
}
}
else
{
return v_x_512_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_Arith_assignEqc_spec__0_spec__1_spec__2___redArg(lean_object* v_i_540_, lean_object* v_source_541_, lean_object* v_target_542_){
_start:
{
lean_object* v___x_543_; uint8_t v___x_544_; 
v___x_543_ = lean_array_get_size(v_source_541_);
v___x_544_ = lean_nat_dec_lt(v_i_540_, v___x_543_);
if (v___x_544_ == 0)
{
lean_dec_ref(v_source_541_);
lean_dec(v_i_540_);
return v_target_542_;
}
else
{
lean_object* v_xs_545_; lean_object* v_es_546_; lean_object* v___x_547_; lean_object* v_source_548_; lean_object* v_target_549_; lean_object* v___x_550_; lean_object* v___x_551_; 
v_xs_545_ = lean_ensure_exclusive_array(v_source_541_);
v_es_546_ = lean_array_fget_borrowed(v_xs_545_, v_i_540_);
v___x_547_ = lean_box(0);
v_source_548_ = lean_array_fset_exclusive_no_dec(v_xs_545_, v_i_540_, v___x_547_);
v_target_549_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_Arith_assignEqc_spec__0_spec__1_spec__2_spec__4___redArg(v_target_542_, v_es_546_);
v___x_550_ = lean_unsigned_to_nat(1u);
v___x_551_ = lean_nat_add(v_i_540_, v___x_550_);
lean_dec(v_i_540_);
v_i_540_ = v___x_551_;
v_source_541_ = v_source_548_;
v_target_542_ = v_target_549_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_Arith_assignEqc_spec__0_spec__1___redArg(lean_object* v_data_553_){
_start:
{
lean_object* v___x_554_; lean_object* v___x_555_; lean_object* v_nbuckets_556_; lean_object* v___x_557_; lean_object* v___x_558_; lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; 
v___x_554_ = lean_array_get_size(v_data_553_);
v___x_555_ = lean_unsigned_to_nat(2u);
v_nbuckets_556_ = lean_nat_mul(v___x_554_, v___x_555_);
v___x_557_ = lean_unsigned_to_nat(0u);
v___x_558_ = lean_box(0);
v___x_559_ = lean_mk_array(v_nbuckets_556_, v___x_558_);
v___x_560_ = lean_array_propagate_mark(v_data_553_, v___x_559_);
v___x_561_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_Arith_assignEqc_spec__0_spec__1_spec__2___redArg(v___x_557_, v_data_553_, v___x_560_);
return v___x_561_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_Arith_assignEqc_spec__0_spec__2___redArg(lean_object* v_a_562_, lean_object* v_b_563_, lean_object* v_x_564_){
_start:
{
if (!lean_is_scalar(v_x_564_))
{
lean_object* v_key_565_; lean_object* v_value_566_; lean_object* v_tail_567_; lean_object* v___x_569_; uint8_t v_isShared_570_; uint8_t v_isSharedCheck_579_; 
v_key_565_ = lean_ctor_get(v_x_564_, 0);
v_value_566_ = lean_ctor_get(v_x_564_, 1);
v_tail_567_ = lean_ctor_get(v_x_564_, 2);
v_isSharedCheck_579_ = !lean_is_exclusive(v_x_564_);
if (v_isSharedCheck_579_ == 0)
{
v___x_569_ = v_x_564_;
v_isShared_570_ = v_isSharedCheck_579_;
goto v_resetjp_568_;
}
else
{
lean_inc(v_tail_567_);
lean_inc(v_value_566_);
lean_inc(v_key_565_);
lean_dec(v_x_564_);
v___x_569_ = lean_box(0);
v_isShared_570_ = v_isSharedCheck_579_;
goto v_resetjp_568_;
}
v_resetjp_568_:
{
uint8_t v___x_571_; 
v___x_571_ = lean_expr_eqv(v_key_565_, v_a_562_);
if (v___x_571_ == 0)
{
lean_object* v___x_572_; lean_object* v___x_574_; 
v___x_572_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_Arith_assignEqc_spec__0_spec__2___redArg(v_a_562_, v_b_563_, v_tail_567_);
if (v_isShared_570_ == 0)
{
lean_ctor_set(v___x_569_, 2, v___x_572_);
v___x_574_ = v___x_569_;
goto v_reusejp_573_;
}
else
{
lean_object* v_reuseFailAlloc_575_; 
v_reuseFailAlloc_575_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_575_, 0, v_key_565_);
lean_ctor_set(v_reuseFailAlloc_575_, 1, v_value_566_);
lean_ctor_set(v_reuseFailAlloc_575_, 2, v___x_572_);
v___x_574_ = v_reuseFailAlloc_575_;
goto v_reusejp_573_;
}
v_reusejp_573_:
{
return v___x_574_;
}
}
else
{
lean_object* v___x_577_; 
lean_dec(v_value_566_);
lean_dec(v_key_565_);
if (v_isShared_570_ == 0)
{
lean_ctor_set(v___x_569_, 1, v_b_563_);
lean_ctor_set(v___x_569_, 0, v_a_562_);
v___x_577_ = v___x_569_;
goto v_reusejp_576_;
}
else
{
lean_object* v_reuseFailAlloc_578_; 
v_reuseFailAlloc_578_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_578_, 0, v_a_562_);
lean_ctor_set(v_reuseFailAlloc_578_, 1, v_b_563_);
lean_ctor_set(v_reuseFailAlloc_578_, 2, v_tail_567_);
v___x_577_ = v_reuseFailAlloc_578_;
goto v_reusejp_576_;
}
v_reusejp_576_:
{
return v___x_577_;
}
}
}
}
else
{
lean_dec(v_b_563_);
lean_dec_ref(v_a_562_);
return v_x_564_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_Arith_assignEqc_spec__0_spec__0___redArg(lean_object* v_a_580_, lean_object* v_x_581_){
_start:
{
if (!lean_is_scalar(v_x_581_))
{
lean_object* v_key_583_; lean_object* v_tail_584_; uint8_t v___x_585_; 
v_key_583_ = lean_ctor_get(v_x_581_, 0);
v_tail_584_ = lean_ctor_get(v_x_581_, 2);
v___x_585_ = lean_expr_eqv(v_key_583_, v_a_580_);
if (v___x_585_ == 0)
{
v_x_581_ = v_tail_584_;
goto _start;
}
else
{
return v___x_585_;
}
}
else
{
uint8_t v___x_582_; 
v___x_582_ = 0;
return v___x_582_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_Arith_assignEqc_spec__0_spec__0___redArg___boxed(lean_object* v_a_587_, lean_object* v_x_588_){
_start:
{
uint8_t v_res_589_; lean_object* v_r_590_; 
v_res_589_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_Arith_assignEqc_spec__0_spec__0___redArg(v_a_587_, v_x_588_);
lean_dec(v_x_588_);
lean_dec_ref(v_a_587_);
v_r_590_ = lean_box(v_res_589_);
return v_r_590_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_Arith_assignEqc_spec__0___redArg(lean_object* v_m_591_, lean_object* v_a_592_, lean_object* v_b_593_){
_start:
{
lean_object* v_size_594_; lean_object* v_buckets_595_; lean_object* v___x_597_; uint8_t v_isShared_598_; uint8_t v_isSharedCheck_638_; 
v_size_594_ = lean_ctor_get(v_m_591_, 0);
v_buckets_595_ = lean_ctor_get(v_m_591_, 1);
v_isSharedCheck_638_ = !lean_is_exclusive(v_m_591_);
if (v_isSharedCheck_638_ == 0)
{
v___x_597_ = v_m_591_;
v_isShared_598_ = v_isSharedCheck_638_;
goto v_resetjp_596_;
}
else
{
lean_inc(v_buckets_595_);
lean_inc(v_size_594_);
lean_dec(v_m_591_);
v___x_597_ = lean_box(0);
v_isShared_598_ = v_isSharedCheck_638_;
goto v_resetjp_596_;
}
v_resetjp_596_:
{
lean_object* v___x_599_; uint64_t v___x_600_; uint64_t v___x_601_; uint64_t v___x_602_; uint64_t v_fold_603_; uint64_t v___x_604_; uint64_t v___x_605_; uint64_t v___x_606_; size_t v___x_607_; size_t v___x_608_; size_t v___x_609_; size_t v___x_610_; size_t v___x_611_; lean_object* v_bkt_612_; uint8_t v___x_613_; 
v___x_599_ = lean_array_get_size(v_buckets_595_);
v___x_600_ = l_Lean_Expr_hash(v_a_592_);
v___x_601_ = 32ULL;
v___x_602_ = lean_uint64_shift_right(v___x_600_, v___x_601_);
v_fold_603_ = lean_uint64_xor(v___x_600_, v___x_602_);
v___x_604_ = 16ULL;
v___x_605_ = lean_uint64_shift_right(v_fold_603_, v___x_604_);
v___x_606_ = lean_uint64_xor(v_fold_603_, v___x_605_);
v___x_607_ = lean_uint64_to_usize(v___x_606_);
v___x_608_ = lean_usize_of_nat(v___x_599_);
v___x_609_ = ((size_t)1ULL);
v___x_610_ = lean_usize_sub(v___x_608_, v___x_609_);
v___x_611_ = lean_usize_land(v___x_607_, v___x_610_);
v_bkt_612_ = lean_array_uget_borrowed(v_buckets_595_, v___x_611_);
v___x_613_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_Arith_assignEqc_spec__0_spec__0___redArg(v_a_592_, v_bkt_612_);
if (v___x_613_ == 0)
{
lean_object* v___x_614_; lean_object* v_size_x27_615_; lean_object* v___x_616_; lean_object* v_buckets_x27_617_; lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; lean_object* v___x_622_; uint8_t v___x_623_; 
v___x_614_ = lean_unsigned_to_nat(1u);
v_size_x27_615_ = lean_nat_add(v_size_594_, v___x_614_);
lean_dec(v_size_594_);
lean_inc(v_bkt_612_);
v___x_616_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_616_, 0, v_a_592_);
lean_ctor_set(v___x_616_, 1, v_b_593_);
lean_ctor_set(v___x_616_, 2, v_bkt_612_);
v_buckets_x27_617_ = lean_array_uset(v_buckets_595_, v___x_611_, v___x_616_);
v___x_618_ = lean_unsigned_to_nat(4u);
v___x_619_ = lean_nat_mul(v_size_x27_615_, v___x_618_);
v___x_620_ = lean_unsigned_to_nat(3u);
v___x_621_ = lean_nat_div(v___x_619_, v___x_620_);
lean_dec(v___x_619_);
v___x_622_ = lean_array_get_size(v_buckets_x27_617_);
v___x_623_ = lean_nat_dec_le(v___x_621_, v___x_622_);
lean_dec(v___x_621_);
if (v___x_623_ == 0)
{
lean_object* v_val_624_; lean_object* v___x_626_; 
v_val_624_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_Arith_assignEqc_spec__0_spec__1___redArg(v_buckets_x27_617_);
if (v_isShared_598_ == 0)
{
lean_ctor_set(v___x_597_, 1, v_val_624_);
lean_ctor_set(v___x_597_, 0, v_size_x27_615_);
v___x_626_ = v___x_597_;
goto v_reusejp_625_;
}
else
{
lean_object* v_reuseFailAlloc_627_; 
v_reuseFailAlloc_627_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_627_, 0, v_size_x27_615_);
lean_ctor_set(v_reuseFailAlloc_627_, 1, v_val_624_);
v___x_626_ = v_reuseFailAlloc_627_;
goto v_reusejp_625_;
}
v_reusejp_625_:
{
return v___x_626_;
}
}
else
{
lean_object* v___x_629_; 
if (v_isShared_598_ == 0)
{
lean_ctor_set(v___x_597_, 1, v_buckets_x27_617_);
lean_ctor_set(v___x_597_, 0, v_size_x27_615_);
v___x_629_ = v___x_597_;
goto v_reusejp_628_;
}
else
{
lean_object* v_reuseFailAlloc_630_; 
v_reuseFailAlloc_630_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_630_, 0, v_size_x27_615_);
lean_ctor_set(v_reuseFailAlloc_630_, 1, v_buckets_x27_617_);
v___x_629_ = v_reuseFailAlloc_630_;
goto v_reusejp_628_;
}
v_reusejp_628_:
{
return v___x_629_;
}
}
}
else
{
lean_object* v___x_631_; lean_object* v_buckets_x27_632_; lean_object* v___x_633_; lean_object* v___x_634_; lean_object* v___x_636_; 
lean_inc(v_bkt_612_);
v___x_631_ = lean_box(0);
v_buckets_x27_632_ = lean_array_uset(v_buckets_595_, v___x_611_, v___x_631_);
v___x_633_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_Arith_assignEqc_spec__0_spec__2___redArg(v_a_592_, v_b_593_, v_bkt_612_);
v___x_634_ = lean_array_uset(v_buckets_x27_632_, v___x_611_, v___x_633_);
if (v_isShared_598_ == 0)
{
lean_ctor_set(v___x_597_, 1, v___x_634_);
v___x_636_ = v___x_597_;
goto v_reusejp_635_;
}
else
{
lean_object* v_reuseFailAlloc_637_; 
v_reuseFailAlloc_637_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_637_, 0, v_size_594_);
lean_ctor_set(v_reuseFailAlloc_637_, 1, v___x_634_);
v___x_636_ = v_reuseFailAlloc_637_;
goto v_reusejp_635_;
}
v_reusejp_635_:
{
return v___x_636_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Arith_assignEqc_spec__1___redArg(lean_object* v_v_639_, lean_object* v_as_x27_640_, lean_object* v_b_641_){
_start:
{
if (!lean_is_scalar(v_as_x27_640_))
{
lean_object* v_head_642_; lean_object* v_tail_643_; lean_object* v___x_644_; 
v_head_642_ = lean_ctor_get(v_as_x27_640_, 0);
v_tail_643_ = lean_ctor_get(v_as_x27_640_, 1);
lean_inc_ref(v_v_639_);
lean_inc(v_head_642_);
v___x_644_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_Arith_assignEqc_spec__0___redArg(v_b_641_, v_head_642_, v_v_639_);
v_as_x27_640_ = v_tail_643_;
v_b_641_ = v___x_644_;
goto _start;
}
else
{
lean_dec_ref(v_v_639_);
return v_b_641_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Arith_assignEqc_spec__1___redArg___boxed(lean_object* v_v_646_, lean_object* v_as_x27_647_, lean_object* v_b_648_){
_start:
{
lean_object* v_res_649_; 
v_res_649_ = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Arith_assignEqc_spec__1___redArg(v_v_646_, v_as_x27_647_, v_b_648_);
lean_dec(v_as_x27_647_);
return v_res_649_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_assignEqc(lean_object* v_goal_650_, lean_object* v_e_651_, lean_object* v_v_652_, lean_object* v_a_653_){
_start:
{
uint8_t v___x_654_; lean_object* v___x_655_; lean_object* v___x_656_; 
v___x_654_ = 0;
v___x_655_ = l_Lean_Meta_Grind_Goal_getEqc(v_goal_650_, v_e_651_, v___x_654_);
v___x_656_ = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Arith_assignEqc_spec__1___redArg(v_v_652_, v___x_655_, v_a_653_);
lean_dec(v___x_655_);
return v___x_656_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_Arith_assignEqc_spec__0(lean_object* v_00_u03b2_657_, lean_object* v_m_658_, lean_object* v_a_659_, lean_object* v_b_660_){
_start:
{
lean_object* v___x_661_; 
v___x_661_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_Arith_assignEqc_spec__0___redArg(v_m_658_, v_a_659_, v_b_660_);
return v___x_661_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Arith_assignEqc_spec__1(lean_object* v_v_662_, lean_object* v_as_663_, lean_object* v_as_x27_664_, lean_object* v_b_665_, lean_object* v_a_666_){
_start:
{
lean_object* v___x_667_; 
v___x_667_ = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Arith_assignEqc_spec__1___redArg(v_v_662_, v_as_x27_664_, v_b_665_);
return v___x_667_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Arith_assignEqc_spec__1___boxed(lean_object* v_v_668_, lean_object* v_as_669_, lean_object* v_as_x27_670_, lean_object* v_b_671_, lean_object* v_a_672_){
_start:
{
lean_object* v_res_673_; 
v_res_673_ = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Arith_assignEqc_spec__1(v_v_668_, v_as_669_, v_as_x27_670_, v_b_671_, v_a_672_);
lean_dec(v_as_x27_670_);
lean_dec(v_as_669_);
return v_res_673_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_Arith_assignEqc_spec__0_spec__0(lean_object* v_00_u03b2_674_, lean_object* v_a_675_, lean_object* v_x_676_){
_start:
{
uint8_t v___x_677_; 
v___x_677_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_Arith_assignEqc_spec__0_spec__0___redArg(v_a_675_, v_x_676_);
return v___x_677_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_Arith_assignEqc_spec__0_spec__0___boxed(lean_object* v_00_u03b2_678_, lean_object* v_a_679_, lean_object* v_x_680_){
_start:
{
uint8_t v_res_681_; lean_object* v_r_682_; 
v_res_681_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_Arith_assignEqc_spec__0_spec__0(v_00_u03b2_678_, v_a_679_, v_x_680_);
lean_dec(v_x_680_);
lean_dec_ref(v_a_679_);
v_r_682_ = lean_box(v_res_681_);
return v_r_682_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_Arith_assignEqc_spec__0_spec__1(lean_object* v_00_u03b2_683_, lean_object* v_data_684_){
_start:
{
lean_object* v___x_685_; 
v___x_685_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_Arith_assignEqc_spec__0_spec__1___redArg(v_data_684_);
return v___x_685_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_Arith_assignEqc_spec__0_spec__2(lean_object* v_00_u03b2_686_, lean_object* v_a_687_, lean_object* v_b_688_, lean_object* v_x_689_){
_start:
{
lean_object* v___x_690_; 
v___x_690_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_Arith_assignEqc_spec__0_spec__2___redArg(v_a_687_, v_b_688_, v_x_689_);
return v___x_690_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_Arith_assignEqc_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_691_, lean_object* v_i_692_, lean_object* v_source_693_, lean_object* v_target_694_){
_start:
{
lean_object* v___x_695_; 
v___x_695_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_Arith_assignEqc_spec__0_spec__1_spec__2___redArg(v_i_692_, v_source_693_, v_target_694_);
return v___x_695_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_Arith_assignEqc_spec__0_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_696_, lean_object* v_x_697_, lean_object* v_x_698_){
_start:
{
lean_object* v___x_699_; 
v___x_699_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_Arith_assignEqc_spec__0_spec__1_spec__2_spec__4___redArg(v_x_697_, v_x_698_);
return v___x_699_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__0_spec__0_spec__1_spec__5___redArg(lean_object* v_x_700_, lean_object* v_x_701_){
_start:
{
if (!lean_is_scalar(v_x_701_))
{
lean_object* v_key_702_; lean_object* v_value_703_; lean_object* v_tail_704_; lean_object* v___x_706_; uint8_t v_isShared_707_; uint8_t v_isSharedCheck_741_; 
v_key_702_ = lean_ctor_get(v_x_701_, 0);
v_value_703_ = lean_ctor_get(v_x_701_, 1);
v_tail_704_ = lean_ctor_get(v_x_701_, 2);
v_isSharedCheck_741_ = !lean_is_exclusive(v_x_701_);
if (v_isSharedCheck_741_ == 0)
{
v___x_706_ = v_x_701_;
v_isShared_707_ = v_isSharedCheck_741_;
goto v_resetjp_705_;
}
else
{
lean_inc(v_tail_704_);
lean_inc(v_value_703_);
lean_inc(v_key_702_);
lean_dec(v_x_701_);
v___x_706_ = lean_box(0);
v_isShared_707_ = v_isSharedCheck_741_;
goto v_resetjp_705_;
}
v_resetjp_705_:
{
lean_object* v___x_708_; uint64_t v___y_710_; lean_object* v_intZero_728_; uint8_t v_isNeg_729_; 
v___x_708_ = lean_array_get_size(v_x_700_);
v_intZero_728_ = lean_obj_once(&l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go_spec__0___redArg___closed__0, &l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go_spec__0___redArg___closed__0_once, _init_l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go_spec__0___redArg___closed__0);
v_isNeg_729_ = lean_int_dec_lt(v_key_702_, v_intZero_728_);
if (v_isNeg_729_ == 0)
{
lean_object* v_a_730_; lean_object* v___x_731_; lean_object* v___x_732_; uint64_t v___x_733_; 
v_a_730_ = lean_nat_abs(v_key_702_);
v___x_731_ = lean_unsigned_to_nat(2u);
v___x_732_ = lean_nat_mul(v___x_731_, v_a_730_);
lean_dec(v_a_730_);
v___x_733_ = lean_uint64_of_nat(v___x_732_);
lean_dec(v___x_732_);
v___y_710_ = v___x_733_;
goto v___jp_709_;
}
else
{
lean_object* v_abs_734_; lean_object* v_one_735_; lean_object* v_a_736_; lean_object* v___x_737_; lean_object* v___x_738_; lean_object* v___x_739_; uint64_t v___x_740_; 
v_abs_734_ = lean_nat_abs(v_key_702_);
v_one_735_ = lean_unsigned_to_nat(1u);
v_a_736_ = lean_nat_sub(v_abs_734_, v_one_735_);
lean_dec(v_abs_734_);
v___x_737_ = lean_unsigned_to_nat(2u);
v___x_738_ = lean_nat_mul(v___x_737_, v_a_736_);
lean_dec(v_a_736_);
v___x_739_ = lean_nat_add(v___x_738_, v_one_735_);
lean_dec(v___x_738_);
v___x_740_ = lean_uint64_of_nat(v___x_739_);
lean_dec(v___x_739_);
v___y_710_ = v___x_740_;
goto v___jp_709_;
}
v___jp_709_:
{
uint64_t v___x_711_; uint64_t v___x_712_; uint64_t v_fold_713_; uint64_t v___x_714_; uint64_t v___x_715_; uint64_t v___x_716_; size_t v___x_717_; size_t v___x_718_; size_t v___x_719_; size_t v___x_720_; size_t v___x_721_; lean_object* v___x_722_; lean_object* v___x_724_; 
v___x_711_ = 32ULL;
v___x_712_ = lean_uint64_shift_right(v___y_710_, v___x_711_);
v_fold_713_ = lean_uint64_xor(v___y_710_, v___x_712_);
v___x_714_ = 16ULL;
v___x_715_ = lean_uint64_shift_right(v_fold_713_, v___x_714_);
v___x_716_ = lean_uint64_xor(v_fold_713_, v___x_715_);
v___x_717_ = lean_uint64_to_usize(v___x_716_);
v___x_718_ = lean_usize_of_nat(v___x_708_);
v___x_719_ = ((size_t)1ULL);
v___x_720_ = lean_usize_sub(v___x_718_, v___x_719_);
v___x_721_ = lean_usize_land(v___x_717_, v___x_720_);
v___x_722_ = lean_array_uget_borrowed(v_x_700_, v___x_721_);
lean_inc(v___x_722_);
if (v_isShared_707_ == 0)
{
lean_ctor_set(v___x_706_, 2, v___x_722_);
v___x_724_ = v___x_706_;
goto v_reusejp_723_;
}
else
{
lean_object* v_reuseFailAlloc_727_; 
v_reuseFailAlloc_727_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_727_, 0, v_key_702_);
lean_ctor_set(v_reuseFailAlloc_727_, 1, v_value_703_);
lean_ctor_set(v_reuseFailAlloc_727_, 2, v___x_722_);
v___x_724_ = v_reuseFailAlloc_727_;
goto v_reusejp_723_;
}
v_reusejp_723_:
{
lean_object* v___x_725_; 
v___x_725_ = lean_array_uset(v_x_700_, v___x_721_, v___x_724_);
v_x_700_ = v___x_725_;
v_x_701_ = v_tail_704_;
goto _start;
}
}
}
}
else
{
return v_x_700_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__0_spec__0_spec__1___redArg(lean_object* v_i_742_, lean_object* v_source_743_, lean_object* v_target_744_){
_start:
{
lean_object* v___x_745_; uint8_t v___x_746_; 
v___x_745_ = lean_array_get_size(v_source_743_);
v___x_746_ = lean_nat_dec_lt(v_i_742_, v___x_745_);
if (v___x_746_ == 0)
{
lean_dec_ref(v_source_743_);
lean_dec(v_i_742_);
return v_target_744_;
}
else
{
lean_object* v_xs_747_; lean_object* v_es_748_; lean_object* v___x_749_; lean_object* v_source_750_; lean_object* v_target_751_; lean_object* v___x_752_; lean_object* v___x_753_; 
v_xs_747_ = lean_ensure_exclusive_array(v_source_743_);
v_es_748_ = lean_array_fget_borrowed(v_xs_747_, v_i_742_);
v___x_749_ = lean_box(0);
v_source_750_ = lean_array_fset_exclusive_no_dec(v_xs_747_, v_i_742_, v___x_749_);
v_target_751_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__0_spec__0_spec__1_spec__5___redArg(v_target_744_, v_es_748_);
v___x_752_ = lean_unsigned_to_nat(1u);
v___x_753_ = lean_nat_add(v_i_742_, v___x_752_);
lean_dec(v_i_742_);
v_i_742_ = v___x_753_;
v_source_743_ = v_source_750_;
v_target_744_ = v_target_751_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__0_spec__0___redArg(lean_object* v_data_755_){
_start:
{
lean_object* v___x_756_; lean_object* v___x_757_; lean_object* v_nbuckets_758_; lean_object* v___x_759_; lean_object* v___x_760_; lean_object* v___x_761_; lean_object* v___x_762_; lean_object* v___x_763_; 
v___x_756_ = lean_array_get_size(v_data_755_);
v___x_757_ = lean_unsigned_to_nat(2u);
v_nbuckets_758_ = lean_nat_mul(v___x_756_, v___x_757_);
v___x_759_ = lean_unsigned_to_nat(0u);
v___x_760_ = lean_box(0);
v___x_761_ = lean_mk_array(v_nbuckets_758_, v___x_760_);
v___x_762_ = lean_array_propagate_mark(v_data_755_, v___x_761_);
v___x_763_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__0_spec__0_spec__1___redArg(v___x_759_, v_data_755_, v___x_762_);
return v___x_763_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__0___redArg(lean_object* v_m_764_, lean_object* v_a_765_, lean_object* v_b_766_){
_start:
{
lean_object* v_size_767_; lean_object* v_buckets_768_; lean_object* v___x_769_; uint64_t v___y_771_; lean_object* v_intZero_808_; uint8_t v_isNeg_809_; 
v_size_767_ = lean_ctor_get(v_m_764_, 0);
v_buckets_768_ = lean_ctor_get(v_m_764_, 1);
v___x_769_ = lean_array_get_size(v_buckets_768_);
v_intZero_808_ = lean_obj_once(&l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go_spec__0___redArg___closed__0, &l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go_spec__0___redArg___closed__0_once, _init_l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go_spec__0___redArg___closed__0);
v_isNeg_809_ = lean_int_dec_lt(v_a_765_, v_intZero_808_);
if (v_isNeg_809_ == 0)
{
lean_object* v_a_810_; lean_object* v___x_811_; lean_object* v___x_812_; uint64_t v___x_813_; 
v_a_810_ = lean_nat_abs(v_a_765_);
v___x_811_ = lean_unsigned_to_nat(2u);
v___x_812_ = lean_nat_mul(v___x_811_, v_a_810_);
lean_dec(v_a_810_);
v___x_813_ = lean_uint64_of_nat(v___x_812_);
lean_dec(v___x_812_);
v___y_771_ = v___x_813_;
goto v___jp_770_;
}
else
{
lean_object* v_abs_814_; lean_object* v_one_815_; lean_object* v_a_816_; lean_object* v___x_817_; lean_object* v___x_818_; lean_object* v___x_819_; uint64_t v___x_820_; 
v_abs_814_ = lean_nat_abs(v_a_765_);
v_one_815_ = lean_unsigned_to_nat(1u);
v_a_816_ = lean_nat_sub(v_abs_814_, v_one_815_);
lean_dec(v_abs_814_);
v___x_817_ = lean_unsigned_to_nat(2u);
v___x_818_ = lean_nat_mul(v___x_817_, v_a_816_);
lean_dec(v_a_816_);
v___x_819_ = lean_nat_add(v___x_818_, v_one_815_);
lean_dec(v___x_818_);
v___x_820_ = lean_uint64_of_nat(v___x_819_);
lean_dec(v___x_819_);
v___y_771_ = v___x_820_;
goto v___jp_770_;
}
v___jp_770_:
{
uint64_t v___x_772_; uint64_t v___x_773_; uint64_t v_fold_774_; uint64_t v___x_775_; uint64_t v___x_776_; uint64_t v___x_777_; size_t v___x_778_; size_t v___x_779_; size_t v___x_780_; size_t v___x_781_; size_t v___x_782_; lean_object* v_bkt_783_; uint8_t v___x_784_; 
v___x_772_ = 32ULL;
v___x_773_ = lean_uint64_shift_right(v___y_771_, v___x_772_);
v_fold_774_ = lean_uint64_xor(v___y_771_, v___x_773_);
v___x_775_ = 16ULL;
v___x_776_ = lean_uint64_shift_right(v_fold_774_, v___x_775_);
v___x_777_ = lean_uint64_xor(v_fold_774_, v___x_776_);
v___x_778_ = lean_uint64_to_usize(v___x_777_);
v___x_779_ = lean_usize_of_nat(v___x_769_);
v___x_780_ = ((size_t)1ULL);
v___x_781_ = lean_usize_sub(v___x_779_, v___x_780_);
v___x_782_ = lean_usize_land(v___x_778_, v___x_781_);
v_bkt_783_ = lean_array_uget_borrowed(v_buckets_768_, v___x_782_);
v___x_784_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go_spec__0_spec__0___redArg(v_a_765_, v_bkt_783_);
if (v___x_784_ == 0)
{
lean_object* v___x_786_; uint8_t v_isShared_787_; uint8_t v_isSharedCheck_805_; 
lean_inc_ref(v_buckets_768_);
lean_inc(v_size_767_);
v_isSharedCheck_805_ = !lean_is_exclusive(v_m_764_);
if (v_isSharedCheck_805_ == 0)
{
lean_object* v_unused_806_; lean_object* v_unused_807_; 
v_unused_806_ = lean_ctor_get(v_m_764_, 1);
lean_dec(v_unused_806_);
v_unused_807_ = lean_ctor_get(v_m_764_, 0);
lean_dec(v_unused_807_);
v___x_786_ = v_m_764_;
v_isShared_787_ = v_isSharedCheck_805_;
goto v_resetjp_785_;
}
else
{
lean_dec(v_m_764_);
v___x_786_ = lean_box(0);
v_isShared_787_ = v_isSharedCheck_805_;
goto v_resetjp_785_;
}
v_resetjp_785_:
{
lean_object* v___x_788_; lean_object* v_size_x27_789_; lean_object* v___x_790_; lean_object* v_buckets_x27_791_; lean_object* v___x_792_; lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; lean_object* v___x_796_; uint8_t v___x_797_; 
v___x_788_ = lean_unsigned_to_nat(1u);
v_size_x27_789_ = lean_nat_add(v_size_767_, v___x_788_);
lean_dec(v_size_767_);
lean_inc(v_bkt_783_);
v___x_790_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_790_, 0, v_a_765_);
lean_ctor_set(v___x_790_, 1, v_b_766_);
lean_ctor_set(v___x_790_, 2, v_bkt_783_);
v_buckets_x27_791_ = lean_array_uset(v_buckets_768_, v___x_782_, v___x_790_);
v___x_792_ = lean_unsigned_to_nat(4u);
v___x_793_ = lean_nat_mul(v_size_x27_789_, v___x_792_);
v___x_794_ = lean_unsigned_to_nat(3u);
v___x_795_ = lean_nat_div(v___x_793_, v___x_794_);
lean_dec(v___x_793_);
v___x_796_ = lean_array_get_size(v_buckets_x27_791_);
v___x_797_ = lean_nat_dec_le(v___x_795_, v___x_796_);
lean_dec(v___x_795_);
if (v___x_797_ == 0)
{
lean_object* v_val_798_; lean_object* v___x_800_; 
v_val_798_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__0_spec__0___redArg(v_buckets_x27_791_);
if (v_isShared_787_ == 0)
{
lean_ctor_set(v___x_786_, 1, v_val_798_);
lean_ctor_set(v___x_786_, 0, v_size_x27_789_);
v___x_800_ = v___x_786_;
goto v_reusejp_799_;
}
else
{
lean_object* v_reuseFailAlloc_801_; 
v_reuseFailAlloc_801_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_801_, 0, v_size_x27_789_);
lean_ctor_set(v_reuseFailAlloc_801_, 1, v_val_798_);
v___x_800_ = v_reuseFailAlloc_801_;
goto v_reusejp_799_;
}
v_reusejp_799_:
{
return v___x_800_;
}
}
else
{
lean_object* v___x_803_; 
if (v_isShared_787_ == 0)
{
lean_ctor_set(v___x_786_, 1, v_buckets_x27_791_);
lean_ctor_set(v___x_786_, 0, v_size_x27_789_);
v___x_803_ = v___x_786_;
goto v_reusejp_802_;
}
else
{
lean_object* v_reuseFailAlloc_804_; 
v_reuseFailAlloc_804_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_804_, 0, v_size_x27_789_);
lean_ctor_set(v_reuseFailAlloc_804_, 1, v_buckets_x27_791_);
v___x_803_ = v_reuseFailAlloc_804_;
goto v_reusejp_802_;
}
v_reusejp_802_:
{
return v___x_803_;
}
}
}
}
else
{
lean_dec(v_b_766_);
lean_dec(v_a_765_);
return v_m_764_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__3_spec__5_spec__9(lean_object* v_goal_821_, lean_object* v_isTarget_822_, lean_object* v_as_823_, size_t v_sz_824_, size_t v_i_825_, lean_object* v_b_826_, lean_object* v___y_827_, lean_object* v___y_828_, lean_object* v___y_829_, lean_object* v___y_830_){
_start:
{
uint8_t v___x_832_; 
v___x_832_ = lean_usize_dec_lt(v_i_825_, v_sz_824_);
if (v___x_832_ == 0)
{
uint8_t v_tag_833_; 
lean_dec_ref(v_isTarget_822_);
lean_dec_ref(v_goal_821_);
v_tag_833_ = 0;
struct lean_results_1 _res = {v_b_826_, v_tag_833_};
return _res;
}
else
{
lean_object* v_snd_834_; lean_object* v___x_836_; uint8_t v_isShared_837_; uint8_t v_isSharedCheck_903_; 
v_snd_834_ = lean_ctor_get(v_b_826_, 1);
v_isSharedCheck_903_ = !lean_is_exclusive(v_b_826_);
if (v_isSharedCheck_903_ == 0)
{
lean_object* v_unused_904_; 
v_unused_904_ = lean_ctor_get(v_b_826_, 0);
lean_dec(v_unused_904_);
v___x_836_ = v_b_826_;
v_isShared_837_ = v_isSharedCheck_903_;
goto v_resetjp_835_;
}
else
{
lean_inc(v_snd_834_);
lean_dec(v_b_826_);
v___x_836_ = lean_box(0);
v_isShared_837_ = v_isSharedCheck_903_;
goto v_resetjp_835_;
}
v_resetjp_835_:
{
lean_object* v_snd_838_; lean_object* v_fst_839_; lean_object* v___x_841_; uint8_t v_isShared_842_; uint8_t v_isSharedCheck_902_; 
v_snd_838_ = lean_ctor_get(v_snd_834_, 1);
v_fst_839_ = lean_ctor_get(v_snd_834_, 0);
v_isSharedCheck_902_ = !lean_is_exclusive(v_snd_834_);
if (v_isSharedCheck_902_ == 0)
{
v___x_841_ = v_snd_834_;
v_isShared_842_ = v_isSharedCheck_902_;
goto v_resetjp_840_;
}
else
{
lean_inc(v_snd_838_);
lean_inc(v_fst_839_);
lean_dec(v_snd_834_);
v___x_841_ = lean_box(0);
v_isShared_842_ = v_isSharedCheck_902_;
goto v_resetjp_840_;
}
v_resetjp_840_:
{
lean_object* v_fst_843_; lean_object* v_snd_844_; lean_object* v___x_846_; uint8_t v_isShared_847_; uint8_t v_isSharedCheck_901_; 
v_fst_843_ = lean_ctor_get(v_snd_838_, 0);
v_snd_844_ = lean_ctor_get(v_snd_838_, 1);
v_isSharedCheck_901_ = !lean_is_exclusive(v_snd_838_);
if (v_isSharedCheck_901_ == 0)
{
v___x_846_ = v_snd_838_;
v_isShared_847_ = v_isSharedCheck_901_;
goto v_resetjp_845_;
}
else
{
lean_inc(v_snd_844_);
lean_inc(v_fst_843_);
lean_dec(v_snd_838_);
v___x_846_ = lean_box(0);
v_isShared_847_ = v_isSharedCheck_901_;
goto v_resetjp_845_;
}
v_resetjp_845_:
{
lean_object* v___x_848_; lean_object* v_a_850_; lean_object* v_a_858_; lean_object* v___y_859_; uint8_t v___y_860_; 
v___x_848_ = lean_box(0);
v_a_858_ = lean_array_uget_borrowed(v_as_823_, v_i_825_);
lean_inc(v_a_858_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v_goal_821_, v_a_858_, v___y_827_, v___y_828_, v___y_829_, v___y_830_);
v___y_859_ = _res.v0;
v___y_860_ = _res.v1;
}
if (v___y_860_ == 0)
{
uint8_t v___x_861_; 
v___x_861_ = l_Lean_Meta_Grind_ENode_isRoot(v___y_859_);
if (v___x_861_ == 0)
{
lean_object* v___x_863_; 
lean_dec(v___y_859_);
if (v_isShared_842_ == 0)
{
lean_ctor_set(v___x_841_, 1, v_snd_844_);
lean_ctor_set(v___x_841_, 0, v_fst_843_);
v___x_863_ = v___x_841_;
goto v_reusejp_862_;
}
else
{
lean_object* v_reuseFailAlloc_867_; 
v_reuseFailAlloc_867_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_867_, 0, v_fst_843_);
lean_ctor_set(v_reuseFailAlloc_867_, 1, v_snd_844_);
v___x_863_ = v_reuseFailAlloc_867_;
goto v_reusejp_862_;
}
v_reusejp_862_:
{
lean_object* v___x_865_; 
if (v_isShared_837_ == 0)
{
lean_ctor_set(v___x_836_, 1, v___x_863_);
lean_ctor_set(v___x_836_, 0, v_fst_839_);
v___x_865_ = v___x_836_;
goto v_reusejp_864_;
}
else
{
lean_object* v_reuseFailAlloc_866_; 
v_reuseFailAlloc_866_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_866_, 0, v_fst_839_);
lean_ctor_set(v_reuseFailAlloc_866_, 1, v___x_863_);
v___x_865_ = v_reuseFailAlloc_866_;
goto v_reusejp_864_;
}
v_reusejp_864_:
{
v_a_850_ = v___x_865_;
goto v___jp_849_;
}
}
}
else
{
lean_object* v___x_868_; 
lean_inc_ref(v_isTarget_822_);
lean_inc(v___y_830_);
lean_inc_ref(v___y_829_);
lean_inc(v___y_828_);
lean_inc_ref(v___y_827_);
lean_inc(v___y_859_);
v___x_868_ = lean_apply_6(v_isTarget_822_, v___y_859_, v___y_827_, v___y_828_, v___y_829_, v___y_830_, lean_box(0));
if (lean_ptr_tag(v___x_868_) == 0)
{
lean_object* v_a_869_; uint8_t v___x_870_; 
v_a_869_ = lean_ctor_get(v___x_868_, 0);
lean_inc(v_a_869_);
lean_dec_ref_known(v___x_868_, 1);
v___x_870_ = lean_unbox(v_a_869_);
lean_dec(v_a_869_);
if (v___x_870_ == 0)
{
lean_object* v___x_872_; 
lean_dec(v___y_859_);
if (v_isShared_842_ == 0)
{
lean_ctor_set(v___x_841_, 1, v_snd_844_);
lean_ctor_set(v___x_841_, 0, v_fst_843_);
v___x_872_ = v___x_841_;
goto v_reusejp_871_;
}
else
{
lean_object* v_reuseFailAlloc_876_; 
v_reuseFailAlloc_876_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_876_, 0, v_fst_843_);
lean_ctor_set(v_reuseFailAlloc_876_, 1, v_snd_844_);
v___x_872_ = v_reuseFailAlloc_876_;
goto v_reusejp_871_;
}
v_reusejp_871_:
{
lean_object* v___x_874_; 
if (v_isShared_837_ == 0)
{
lean_ctor_set(v___x_836_, 1, v___x_872_);
lean_ctor_set(v___x_836_, 0, v_fst_839_);
v___x_874_ = v___x_836_;
goto v_reusejp_873_;
}
else
{
lean_object* v_reuseFailAlloc_875_; 
v_reuseFailAlloc_875_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_875_, 0, v_fst_839_);
lean_ctor_set(v_reuseFailAlloc_875_, 1, v___x_872_);
v___x_874_ = v_reuseFailAlloc_875_;
goto v_reusejp_873_;
}
v_reusejp_873_:
{
v_a_850_ = v___x_874_;
goto v___jp_849_;
}
}
}
else
{
lean_object* v_self_877_; lean_object* v___x_878_; 
v_self_877_ = lean_ctor_get(v___y_859_, 0);
lean_inc_ref(v_self_877_);
lean_dec(v___y_859_);
v___x_878_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_checkDiseq_spec__0___redArg(v_snd_844_, v_self_877_);
if (!lean_is_scalar(v___x_878_))
{
lean_object* v___x_893_; 
lean_dec_ref_known(v___x_878_, 1);
lean_dec_ref(v_self_877_);
if (v_isShared_842_ == 0)
{
lean_ctor_set(v___x_841_, 1, v_snd_844_);
lean_ctor_set(v___x_841_, 0, v_fst_843_);
v___x_893_ = v___x_841_;
goto v_reusejp_892_;
}
else
{
lean_object* v_reuseFailAlloc_897_; 
v_reuseFailAlloc_897_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_897_, 0, v_fst_843_);
lean_ctor_set(v_reuseFailAlloc_897_, 1, v_snd_844_);
v___x_893_ = v_reuseFailAlloc_897_;
goto v_reusejp_892_;
}
v_reusejp_892_:
{
lean_object* v___x_895_; 
if (v_isShared_837_ == 0)
{
lean_ctor_set(v___x_836_, 1, v___x_893_);
lean_ctor_set(v___x_836_, 0, v_fst_839_);
v___x_895_ = v___x_836_;
goto v_reusejp_894_;
}
else
{
lean_object* v_reuseFailAlloc_896_; 
v_reuseFailAlloc_896_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_896_, 0, v_fst_839_);
lean_ctor_set(v_reuseFailAlloc_896_, 1, v___x_893_);
v___x_895_ = v_reuseFailAlloc_896_;
goto v_reusejp_894_;
}
v_reusejp_894_:
{
v_a_850_ = v___x_895_;
goto v___jp_849_;
}
}
}
else
{
lean_object* v___x_879_; lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v___x_882_; lean_object* v___x_883_; lean_object* v___x_884_; lean_object* v___x_885_; lean_object* v___x_887_; 
v___x_879_ = l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go(v_goal_821_, v_snd_844_, v_self_877_, v_fst_843_, v_fst_839_);
lean_inc_n(v___x_879_, 2);
v___x_880_ = l_Rat_ofInt(v___x_879_);
lean_inc_ref(v_goal_821_);
v___x_881_ = l_Lean_Meta_Grind_Arith_assignEqc(v_goal_821_, v_self_877_, v___x_880_, v_snd_844_);
v___x_882_ = lean_box(0);
v___x_883_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__0___redArg(v_fst_843_, v___x_879_, v___x_882_);
v___x_884_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go___closed__0);
v___x_885_ = lean_int_add(v___x_879_, v___x_884_);
lean_dec(v___x_879_);
if (v_isShared_842_ == 0)
{
lean_ctor_set(v___x_841_, 1, v___x_881_);
lean_ctor_set(v___x_841_, 0, v___x_883_);
v___x_887_ = v___x_841_;
goto v_reusejp_886_;
}
else
{
lean_object* v_reuseFailAlloc_891_; 
v_reuseFailAlloc_891_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_891_, 0, v___x_883_);
lean_ctor_set(v_reuseFailAlloc_891_, 1, v___x_881_);
v___x_887_ = v_reuseFailAlloc_891_;
goto v_reusejp_886_;
}
v_reusejp_886_:
{
lean_object* v___x_889_; 
if (v_isShared_837_ == 0)
{
lean_ctor_set(v___x_836_, 1, v___x_887_);
lean_ctor_set(v___x_836_, 0, v___x_885_);
v___x_889_ = v___x_836_;
goto v_reusejp_888_;
}
else
{
lean_object* v_reuseFailAlloc_890_; 
v_reuseFailAlloc_890_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_890_, 0, v___x_885_);
lean_ctor_set(v_reuseFailAlloc_890_, 1, v___x_887_);
v___x_889_ = v_reuseFailAlloc_890_;
goto v_reusejp_888_;
}
v_reusejp_888_:
{
v_a_850_ = v___x_889_;
goto v___jp_849_;
}
}
}
}
}
else
{
lean_object* v_a_898_; uint8_t v_tag_899_; 
lean_dec(v___y_859_);
lean_del_object(v___x_846_);
lean_dec(v_snd_844_);
lean_dec(v_fst_843_);
lean_del_object(v___x_841_);
lean_dec(v_fst_839_);
lean_del_object(v___x_836_);
lean_dec_ref(v_isTarget_822_);
lean_dec_ref(v_goal_821_);
v_a_898_ = lean_ctor_get(v___x_868_, 0);
lean_inc(v_a_898_);
lean_dec_ref_known(v___x_868_, 1);
v_tag_899_ = 1;
struct lean_results_1 _res = {v_a_898_, v_tag_899_};
return _res;
}
}
}
else
{
uint8_t v_tag_900_; 
lean_del_object(v___x_846_);
lean_dec(v_snd_844_);
lean_dec(v_fst_843_);
lean_del_object(v___x_841_);
lean_dec(v_fst_839_);
lean_del_object(v___x_836_);
lean_dec_ref(v_isTarget_822_);
lean_dec_ref(v_goal_821_);
v_tag_900_ = 1;
struct lean_results_1 _res = {v___y_859_, v_tag_900_};
return _res;
}
v___jp_849_:
{
lean_object* v___x_852_; 
if (v_isShared_847_ == 0)
{
lean_ctor_set(v___x_846_, 1, v_a_850_);
lean_ctor_set(v___x_846_, 0, v___x_848_);
v___x_852_ = v___x_846_;
goto v_reusejp_851_;
}
else
{
lean_object* v_reuseFailAlloc_857_; 
v_reuseFailAlloc_857_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_857_, 0, v___x_848_);
lean_ctor_set(v_reuseFailAlloc_857_, 1, v_a_850_);
v___x_852_ = v_reuseFailAlloc_857_;
goto v_reusejp_851_;
}
v_reusejp_851_:
{
size_t v___x_853_; size_t v___x_854_; 
v___x_853_ = ((size_t)1ULL);
v___x_854_ = lean_usize_add(v_i_825_, v___x_853_);
v_i_825_ = v___x_854_;
v_b_826_ = v___x_852_;
goto _start;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__3_spec__5_spec__9___boxed(lean_object* v_goal_905_, lean_object* v_isTarget_906_, lean_object* v_as_907_, lean_object* v_sz_908_, lean_object* v_i_909_, lean_object* v_b_910_, lean_object* v___y_911_, lean_object* v___y_912_, lean_object* v___y_913_, lean_object* v___y_914_, lean_object* v___y_915_){
_start:
{
size_t v_sz_boxed_916_; size_t v_i_boxed_917_; lean_object* v_res_918_; 
v_sz_boxed_916_ = lean_unbox_usize(v_sz_908_);
lean_dec(v_sz_908_);
v_i_boxed_917_ = lean_unbox_usize(v_i_909_);
lean_dec(v_i_909_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__3_spec__5_spec__9(v_goal_905_, v_isTarget_906_, v_as_907_, v_sz_boxed_916_, v_i_boxed_917_, v_b_910_, v___y_911_, v___y_912_, v___y_913_, v___y_914_);
v_res_918_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_918_, 0, _res.v0);
}
lean_dec(v___y_914_);
lean_dec_ref(v___y_913_);
lean_dec(v___y_912_);
lean_dec_ref(v___y_911_);
lean_dec_ref(v_as_907_);
return v_res_918_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__3_spec__5(lean_object* v_goal_919_, lean_object* v_isTarget_920_, lean_object* v_as_921_, size_t v_sz_922_, size_t v_i_923_, lean_object* v_b_924_, lean_object* v___y_925_, lean_object* v___y_926_, lean_object* v___y_927_, lean_object* v___y_928_){
_start:
{
uint8_t v___x_930_; 
v___x_930_ = lean_usize_dec_lt(v_i_923_, v_sz_922_);
if (v___x_930_ == 0)
{
uint8_t v_tag_931_; 
lean_dec_ref(v_isTarget_920_);
lean_dec_ref(v_goal_919_);
v_tag_931_ = 0;
struct lean_results_1 _res = {v_b_924_, v_tag_931_};
return _res;
}
else
{
lean_object* v_snd_932_; lean_object* v___x_934_; uint8_t v_isShared_935_; uint8_t v_isSharedCheck_1001_; 
v_snd_932_ = lean_ctor_get(v_b_924_, 1);
v_isSharedCheck_1001_ = !lean_is_exclusive(v_b_924_);
if (v_isSharedCheck_1001_ == 0)
{
lean_object* v_unused_1002_; 
v_unused_1002_ = lean_ctor_get(v_b_924_, 0);
lean_dec(v_unused_1002_);
v___x_934_ = v_b_924_;
v_isShared_935_ = v_isSharedCheck_1001_;
goto v_resetjp_933_;
}
else
{
lean_inc(v_snd_932_);
lean_dec(v_b_924_);
v___x_934_ = lean_box(0);
v_isShared_935_ = v_isSharedCheck_1001_;
goto v_resetjp_933_;
}
v_resetjp_933_:
{
lean_object* v_snd_936_; lean_object* v_fst_937_; lean_object* v___x_939_; uint8_t v_isShared_940_; uint8_t v_isSharedCheck_1000_; 
v_snd_936_ = lean_ctor_get(v_snd_932_, 1);
v_fst_937_ = lean_ctor_get(v_snd_932_, 0);
v_isSharedCheck_1000_ = !lean_is_exclusive(v_snd_932_);
if (v_isSharedCheck_1000_ == 0)
{
v___x_939_ = v_snd_932_;
v_isShared_940_ = v_isSharedCheck_1000_;
goto v_resetjp_938_;
}
else
{
lean_inc(v_snd_936_);
lean_inc(v_fst_937_);
lean_dec(v_snd_932_);
v___x_939_ = lean_box(0);
v_isShared_940_ = v_isSharedCheck_1000_;
goto v_resetjp_938_;
}
v_resetjp_938_:
{
lean_object* v_fst_941_; lean_object* v_snd_942_; lean_object* v___x_944_; uint8_t v_isShared_945_; uint8_t v_isSharedCheck_999_; 
v_fst_941_ = lean_ctor_get(v_snd_936_, 0);
v_snd_942_ = lean_ctor_get(v_snd_936_, 1);
v_isSharedCheck_999_ = !lean_is_exclusive(v_snd_936_);
if (v_isSharedCheck_999_ == 0)
{
v___x_944_ = v_snd_936_;
v_isShared_945_ = v_isSharedCheck_999_;
goto v_resetjp_943_;
}
else
{
lean_inc(v_snd_942_);
lean_inc(v_fst_941_);
lean_dec(v_snd_936_);
v___x_944_ = lean_box(0);
v_isShared_945_ = v_isSharedCheck_999_;
goto v_resetjp_943_;
}
v_resetjp_943_:
{
lean_object* v___x_946_; lean_object* v_a_948_; lean_object* v_a_956_; lean_object* v___y_957_; uint8_t v___y_958_; 
v___x_946_ = lean_box(0);
v_a_956_ = lean_array_uget_borrowed(v_as_921_, v_i_923_);
lean_inc(v_a_956_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v_goal_919_, v_a_956_, v___y_925_, v___y_926_, v___y_927_, v___y_928_);
v___y_957_ = _res.v0;
v___y_958_ = _res.v1;
}
if (v___y_958_ == 0)
{
uint8_t v___x_959_; 
v___x_959_ = l_Lean_Meta_Grind_ENode_isRoot(v___y_957_);
if (v___x_959_ == 0)
{
lean_object* v___x_961_; 
lean_dec(v___y_957_);
if (v_isShared_940_ == 0)
{
lean_ctor_set(v___x_939_, 1, v_snd_942_);
lean_ctor_set(v___x_939_, 0, v_fst_941_);
v___x_961_ = v___x_939_;
goto v_reusejp_960_;
}
else
{
lean_object* v_reuseFailAlloc_965_; 
v_reuseFailAlloc_965_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_965_, 0, v_fst_941_);
lean_ctor_set(v_reuseFailAlloc_965_, 1, v_snd_942_);
v___x_961_ = v_reuseFailAlloc_965_;
goto v_reusejp_960_;
}
v_reusejp_960_:
{
lean_object* v___x_963_; 
if (v_isShared_935_ == 0)
{
lean_ctor_set(v___x_934_, 1, v___x_961_);
lean_ctor_set(v___x_934_, 0, v_fst_937_);
v___x_963_ = v___x_934_;
goto v_reusejp_962_;
}
else
{
lean_object* v_reuseFailAlloc_964_; 
v_reuseFailAlloc_964_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_964_, 0, v_fst_937_);
lean_ctor_set(v_reuseFailAlloc_964_, 1, v___x_961_);
v___x_963_ = v_reuseFailAlloc_964_;
goto v_reusejp_962_;
}
v_reusejp_962_:
{
v_a_948_ = v___x_963_;
goto v___jp_947_;
}
}
}
else
{
lean_object* v___x_966_; 
lean_inc_ref(v_isTarget_920_);
lean_inc(v___y_928_);
lean_inc_ref(v___y_927_);
lean_inc(v___y_926_);
lean_inc_ref(v___y_925_);
lean_inc(v___y_957_);
v___x_966_ = lean_apply_6(v_isTarget_920_, v___y_957_, v___y_925_, v___y_926_, v___y_927_, v___y_928_, lean_box(0));
if (lean_ptr_tag(v___x_966_) == 0)
{
lean_object* v_a_967_; uint8_t v___x_968_; 
v_a_967_ = lean_ctor_get(v___x_966_, 0);
lean_inc(v_a_967_);
lean_dec_ref_known(v___x_966_, 1);
v___x_968_ = lean_unbox(v_a_967_);
lean_dec(v_a_967_);
if (v___x_968_ == 0)
{
lean_object* v___x_970_; 
lean_dec(v___y_957_);
if (v_isShared_940_ == 0)
{
lean_ctor_set(v___x_939_, 1, v_snd_942_);
lean_ctor_set(v___x_939_, 0, v_fst_941_);
v___x_970_ = v___x_939_;
goto v_reusejp_969_;
}
else
{
lean_object* v_reuseFailAlloc_974_; 
v_reuseFailAlloc_974_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_974_, 0, v_fst_941_);
lean_ctor_set(v_reuseFailAlloc_974_, 1, v_snd_942_);
v___x_970_ = v_reuseFailAlloc_974_;
goto v_reusejp_969_;
}
v_reusejp_969_:
{
lean_object* v___x_972_; 
if (v_isShared_935_ == 0)
{
lean_ctor_set(v___x_934_, 1, v___x_970_);
lean_ctor_set(v___x_934_, 0, v_fst_937_);
v___x_972_ = v___x_934_;
goto v_reusejp_971_;
}
else
{
lean_object* v_reuseFailAlloc_973_; 
v_reuseFailAlloc_973_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_973_, 0, v_fst_937_);
lean_ctor_set(v_reuseFailAlloc_973_, 1, v___x_970_);
v___x_972_ = v_reuseFailAlloc_973_;
goto v_reusejp_971_;
}
v_reusejp_971_:
{
v_a_948_ = v___x_972_;
goto v___jp_947_;
}
}
}
else
{
lean_object* v_self_975_; lean_object* v___x_976_; 
v_self_975_ = lean_ctor_get(v___y_957_, 0);
lean_inc_ref(v_self_975_);
lean_dec(v___y_957_);
v___x_976_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_checkDiseq_spec__0___redArg(v_snd_942_, v_self_975_);
if (!lean_is_scalar(v___x_976_))
{
lean_object* v___x_991_; 
lean_dec_ref_known(v___x_976_, 1);
lean_dec_ref(v_self_975_);
if (v_isShared_940_ == 0)
{
lean_ctor_set(v___x_939_, 1, v_snd_942_);
lean_ctor_set(v___x_939_, 0, v_fst_941_);
v___x_991_ = v___x_939_;
goto v_reusejp_990_;
}
else
{
lean_object* v_reuseFailAlloc_995_; 
v_reuseFailAlloc_995_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_995_, 0, v_fst_941_);
lean_ctor_set(v_reuseFailAlloc_995_, 1, v_snd_942_);
v___x_991_ = v_reuseFailAlloc_995_;
goto v_reusejp_990_;
}
v_reusejp_990_:
{
lean_object* v___x_993_; 
if (v_isShared_935_ == 0)
{
lean_ctor_set(v___x_934_, 1, v___x_991_);
lean_ctor_set(v___x_934_, 0, v_fst_937_);
v___x_993_ = v___x_934_;
goto v_reusejp_992_;
}
else
{
lean_object* v_reuseFailAlloc_994_; 
v_reuseFailAlloc_994_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_994_, 0, v_fst_937_);
lean_ctor_set(v_reuseFailAlloc_994_, 1, v___x_991_);
v___x_993_ = v_reuseFailAlloc_994_;
goto v_reusejp_992_;
}
v_reusejp_992_:
{
v_a_948_ = v___x_993_;
goto v___jp_947_;
}
}
}
else
{
lean_object* v___x_977_; lean_object* v___x_978_; lean_object* v___x_979_; lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; lean_object* v___x_985_; 
v___x_977_ = l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go(v_goal_919_, v_snd_942_, v_self_975_, v_fst_941_, v_fst_937_);
lean_inc_n(v___x_977_, 2);
v___x_978_ = l_Rat_ofInt(v___x_977_);
lean_inc_ref(v_goal_919_);
v___x_979_ = l_Lean_Meta_Grind_Arith_assignEqc(v_goal_919_, v_self_975_, v___x_978_, v_snd_942_);
v___x_980_ = lean_box(0);
v___x_981_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__0___redArg(v_fst_941_, v___x_977_, v___x_980_);
v___x_982_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go___closed__0);
v___x_983_ = lean_int_add(v___x_977_, v___x_982_);
lean_dec(v___x_977_);
if (v_isShared_940_ == 0)
{
lean_ctor_set(v___x_939_, 1, v___x_979_);
lean_ctor_set(v___x_939_, 0, v___x_981_);
v___x_985_ = v___x_939_;
goto v_reusejp_984_;
}
else
{
lean_object* v_reuseFailAlloc_989_; 
v_reuseFailAlloc_989_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_989_, 0, v___x_981_);
lean_ctor_set(v_reuseFailAlloc_989_, 1, v___x_979_);
v___x_985_ = v_reuseFailAlloc_989_;
goto v_reusejp_984_;
}
v_reusejp_984_:
{
lean_object* v___x_987_; 
if (v_isShared_935_ == 0)
{
lean_ctor_set(v___x_934_, 1, v___x_985_);
lean_ctor_set(v___x_934_, 0, v___x_983_);
v___x_987_ = v___x_934_;
goto v_reusejp_986_;
}
else
{
lean_object* v_reuseFailAlloc_988_; 
v_reuseFailAlloc_988_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_988_, 0, v___x_983_);
lean_ctor_set(v_reuseFailAlloc_988_, 1, v___x_985_);
v___x_987_ = v_reuseFailAlloc_988_;
goto v_reusejp_986_;
}
v_reusejp_986_:
{
v_a_948_ = v___x_987_;
goto v___jp_947_;
}
}
}
}
}
else
{
lean_object* v_a_996_; uint8_t v_tag_997_; 
lean_dec(v___y_957_);
lean_del_object(v___x_944_);
lean_dec(v_snd_942_);
lean_dec(v_fst_941_);
lean_del_object(v___x_939_);
lean_dec(v_fst_937_);
lean_del_object(v___x_934_);
lean_dec_ref(v_isTarget_920_);
lean_dec_ref(v_goal_919_);
v_a_996_ = lean_ctor_get(v___x_966_, 0);
lean_inc(v_a_996_);
lean_dec_ref_known(v___x_966_, 1);
v_tag_997_ = 1;
struct lean_results_1 _res = {v_a_996_, v_tag_997_};
return _res;
}
}
}
else
{
uint8_t v_tag_998_; 
lean_del_object(v___x_944_);
lean_dec(v_snd_942_);
lean_dec(v_fst_941_);
lean_del_object(v___x_939_);
lean_dec(v_fst_937_);
lean_del_object(v___x_934_);
lean_dec_ref(v_isTarget_920_);
lean_dec_ref(v_goal_919_);
v_tag_998_ = 1;
struct lean_results_1 _res = {v___y_957_, v_tag_998_};
return _res;
}
v___jp_947_:
{
lean_object* v___x_950_; 
if (v_isShared_945_ == 0)
{
lean_ctor_set(v___x_944_, 1, v_a_948_);
lean_ctor_set(v___x_944_, 0, v___x_946_);
v___x_950_ = v___x_944_;
goto v_reusejp_949_;
}
else
{
lean_object* v_reuseFailAlloc_955_; 
v_reuseFailAlloc_955_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_955_, 0, v___x_946_);
lean_ctor_set(v_reuseFailAlloc_955_, 1, v_a_948_);
v___x_950_ = v_reuseFailAlloc_955_;
goto v_reusejp_949_;
}
v_reusejp_949_:
{
size_t v___x_951_; size_t v___x_952_; 
v___x_951_ = ((size_t)1ULL);
v___x_952_ = lean_usize_add(v_i_923_, v___x_951_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__3_spec__5_spec__9(v_goal_919_, v_isTarget_920_, v_as_921_, v_sz_922_, v___x_952_, v___x_950_, v___y_925_, v___y_926_, v___y_927_, v___y_928_);
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__3_spec__5___boxed(lean_object* v_goal_1003_, lean_object* v_isTarget_1004_, lean_object* v_as_1005_, lean_object* v_sz_1006_, lean_object* v_i_1007_, lean_object* v_b_1008_, lean_object* v___y_1009_, lean_object* v___y_1010_, lean_object* v___y_1011_, lean_object* v___y_1012_, lean_object* v___y_1013_){
_start:
{
size_t v_sz_boxed_1014_; size_t v_i_boxed_1015_; lean_object* v_res_1016_; 
v_sz_boxed_1014_ = lean_unbox_usize(v_sz_1006_);
lean_dec(v_sz_1006_);
v_i_boxed_1015_ = lean_unbox_usize(v_i_1007_);
lean_dec(v_i_1007_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__3_spec__5(v_goal_1003_, v_isTarget_1004_, v_as_1005_, v_sz_boxed_1014_, v_i_boxed_1015_, v_b_1008_, v___y_1009_, v___y_1010_, v___y_1011_, v___y_1012_);
v_res_1016_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1016_, 0, _res.v0);
}
lean_dec(v___y_1012_);
lean_dec_ref(v___y_1011_);
lean_dec(v___y_1010_);
lean_dec_ref(v___y_1009_);
lean_dec_ref(v_as_1005_);
return v_res_1016_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__3_spec__4_spec__7_spec__9(lean_object* v_goal_1017_, lean_object* v_isTarget_1018_, lean_object* v_as_1019_, size_t v_sz_1020_, size_t v_i_1021_, lean_object* v_b_1022_, lean_object* v___y_1023_, lean_object* v___y_1024_, lean_object* v___y_1025_, lean_object* v___y_1026_){
_start:
{
uint8_t v___x_1028_; 
v___x_1028_ = lean_usize_dec_lt(v_i_1021_, v_sz_1020_);
if (v___x_1028_ == 0)
{
uint8_t v_tag_1029_; 
lean_dec_ref(v_isTarget_1018_);
lean_dec_ref(v_goal_1017_);
v_tag_1029_ = 0;
struct lean_results_1 _res = {v_b_1022_, v_tag_1029_};
return _res;
}
else
{
lean_object* v_snd_1030_; lean_object* v___x_1032_; uint8_t v_isShared_1033_; uint8_t v_isSharedCheck_1099_; 
v_snd_1030_ = lean_ctor_get(v_b_1022_, 1);
v_isSharedCheck_1099_ = !lean_is_exclusive(v_b_1022_);
if (v_isSharedCheck_1099_ == 0)
{
lean_object* v_unused_1100_; 
v_unused_1100_ = lean_ctor_get(v_b_1022_, 0);
lean_dec(v_unused_1100_);
v___x_1032_ = v_b_1022_;
v_isShared_1033_ = v_isSharedCheck_1099_;
goto v_resetjp_1031_;
}
else
{
lean_inc(v_snd_1030_);
lean_dec(v_b_1022_);
v___x_1032_ = lean_box(0);
v_isShared_1033_ = v_isSharedCheck_1099_;
goto v_resetjp_1031_;
}
v_resetjp_1031_:
{
lean_object* v_snd_1034_; lean_object* v_fst_1035_; lean_object* v___x_1037_; uint8_t v_isShared_1038_; uint8_t v_isSharedCheck_1098_; 
v_snd_1034_ = lean_ctor_get(v_snd_1030_, 1);
v_fst_1035_ = lean_ctor_get(v_snd_1030_, 0);
v_isSharedCheck_1098_ = !lean_is_exclusive(v_snd_1030_);
if (v_isSharedCheck_1098_ == 0)
{
v___x_1037_ = v_snd_1030_;
v_isShared_1038_ = v_isSharedCheck_1098_;
goto v_resetjp_1036_;
}
else
{
lean_inc(v_snd_1034_);
lean_inc(v_fst_1035_);
lean_dec(v_snd_1030_);
v___x_1037_ = lean_box(0);
v_isShared_1038_ = v_isSharedCheck_1098_;
goto v_resetjp_1036_;
}
v_resetjp_1036_:
{
lean_object* v_fst_1039_; lean_object* v_snd_1040_; lean_object* v___x_1042_; uint8_t v_isShared_1043_; uint8_t v_isSharedCheck_1097_; 
v_fst_1039_ = lean_ctor_get(v_snd_1034_, 0);
v_snd_1040_ = lean_ctor_get(v_snd_1034_, 1);
v_isSharedCheck_1097_ = !lean_is_exclusive(v_snd_1034_);
if (v_isSharedCheck_1097_ == 0)
{
v___x_1042_ = v_snd_1034_;
v_isShared_1043_ = v_isSharedCheck_1097_;
goto v_resetjp_1041_;
}
else
{
lean_inc(v_snd_1040_);
lean_inc(v_fst_1039_);
lean_dec(v_snd_1034_);
v___x_1042_ = lean_box(0);
v_isShared_1043_ = v_isSharedCheck_1097_;
goto v_resetjp_1041_;
}
v_resetjp_1041_:
{
lean_object* v___x_1044_; lean_object* v_a_1046_; lean_object* v_a_1054_; lean_object* v___y_1055_; uint8_t v___y_1056_; 
v___x_1044_ = lean_box(0);
v_a_1054_ = lean_array_uget_borrowed(v_as_1019_, v_i_1021_);
lean_inc(v_a_1054_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v_goal_1017_, v_a_1054_, v___y_1023_, v___y_1024_, v___y_1025_, v___y_1026_);
v___y_1055_ = _res.v0;
v___y_1056_ = _res.v1;
}
if (v___y_1056_ == 0)
{
uint8_t v___x_1057_; 
v___x_1057_ = l_Lean_Meta_Grind_ENode_isRoot(v___y_1055_);
if (v___x_1057_ == 0)
{
lean_object* v___x_1059_; 
lean_dec(v___y_1055_);
if (v_isShared_1038_ == 0)
{
lean_ctor_set(v___x_1037_, 1, v_snd_1040_);
lean_ctor_set(v___x_1037_, 0, v_fst_1039_);
v___x_1059_ = v___x_1037_;
goto v_reusejp_1058_;
}
else
{
lean_object* v_reuseFailAlloc_1063_; 
v_reuseFailAlloc_1063_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1063_, 0, v_fst_1039_);
lean_ctor_set(v_reuseFailAlloc_1063_, 1, v_snd_1040_);
v___x_1059_ = v_reuseFailAlloc_1063_;
goto v_reusejp_1058_;
}
v_reusejp_1058_:
{
lean_object* v___x_1061_; 
if (v_isShared_1033_ == 0)
{
lean_ctor_set(v___x_1032_, 1, v___x_1059_);
lean_ctor_set(v___x_1032_, 0, v_fst_1035_);
v___x_1061_ = v___x_1032_;
goto v_reusejp_1060_;
}
else
{
lean_object* v_reuseFailAlloc_1062_; 
v_reuseFailAlloc_1062_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1062_, 0, v_fst_1035_);
lean_ctor_set(v_reuseFailAlloc_1062_, 1, v___x_1059_);
v___x_1061_ = v_reuseFailAlloc_1062_;
goto v_reusejp_1060_;
}
v_reusejp_1060_:
{
v_a_1046_ = v___x_1061_;
goto v___jp_1045_;
}
}
}
else
{
lean_object* v___x_1064_; 
lean_inc_ref(v_isTarget_1018_);
lean_inc(v___y_1026_);
lean_inc_ref(v___y_1025_);
lean_inc(v___y_1024_);
lean_inc_ref(v___y_1023_);
lean_inc(v___y_1055_);
v___x_1064_ = lean_apply_6(v_isTarget_1018_, v___y_1055_, v___y_1023_, v___y_1024_, v___y_1025_, v___y_1026_, lean_box(0));
if (lean_ptr_tag(v___x_1064_) == 0)
{
lean_object* v_a_1065_; uint8_t v___x_1066_; 
v_a_1065_ = lean_ctor_get(v___x_1064_, 0);
lean_inc(v_a_1065_);
lean_dec_ref_known(v___x_1064_, 1);
v___x_1066_ = lean_unbox(v_a_1065_);
lean_dec(v_a_1065_);
if (v___x_1066_ == 0)
{
lean_object* v___x_1068_; 
lean_dec(v___y_1055_);
if (v_isShared_1038_ == 0)
{
lean_ctor_set(v___x_1037_, 1, v_snd_1040_);
lean_ctor_set(v___x_1037_, 0, v_fst_1039_);
v___x_1068_ = v___x_1037_;
goto v_reusejp_1067_;
}
else
{
lean_object* v_reuseFailAlloc_1072_; 
v_reuseFailAlloc_1072_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1072_, 0, v_fst_1039_);
lean_ctor_set(v_reuseFailAlloc_1072_, 1, v_snd_1040_);
v___x_1068_ = v_reuseFailAlloc_1072_;
goto v_reusejp_1067_;
}
v_reusejp_1067_:
{
lean_object* v___x_1070_; 
if (v_isShared_1033_ == 0)
{
lean_ctor_set(v___x_1032_, 1, v___x_1068_);
lean_ctor_set(v___x_1032_, 0, v_fst_1035_);
v___x_1070_ = v___x_1032_;
goto v_reusejp_1069_;
}
else
{
lean_object* v_reuseFailAlloc_1071_; 
v_reuseFailAlloc_1071_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1071_, 0, v_fst_1035_);
lean_ctor_set(v_reuseFailAlloc_1071_, 1, v___x_1068_);
v___x_1070_ = v_reuseFailAlloc_1071_;
goto v_reusejp_1069_;
}
v_reusejp_1069_:
{
v_a_1046_ = v___x_1070_;
goto v___jp_1045_;
}
}
}
else
{
lean_object* v_self_1073_; lean_object* v___x_1074_; 
v_self_1073_ = lean_ctor_get(v___y_1055_, 0);
lean_inc_ref(v_self_1073_);
lean_dec(v___y_1055_);
v___x_1074_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_checkDiseq_spec__0___redArg(v_snd_1040_, v_self_1073_);
if (!lean_is_scalar(v___x_1074_))
{
lean_object* v___x_1089_; 
lean_dec_ref_known(v___x_1074_, 1);
lean_dec_ref(v_self_1073_);
if (v_isShared_1038_ == 0)
{
lean_ctor_set(v___x_1037_, 1, v_snd_1040_);
lean_ctor_set(v___x_1037_, 0, v_fst_1039_);
v___x_1089_ = v___x_1037_;
goto v_reusejp_1088_;
}
else
{
lean_object* v_reuseFailAlloc_1093_; 
v_reuseFailAlloc_1093_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1093_, 0, v_fst_1039_);
lean_ctor_set(v_reuseFailAlloc_1093_, 1, v_snd_1040_);
v___x_1089_ = v_reuseFailAlloc_1093_;
goto v_reusejp_1088_;
}
v_reusejp_1088_:
{
lean_object* v___x_1091_; 
if (v_isShared_1033_ == 0)
{
lean_ctor_set(v___x_1032_, 1, v___x_1089_);
lean_ctor_set(v___x_1032_, 0, v_fst_1035_);
v___x_1091_ = v___x_1032_;
goto v_reusejp_1090_;
}
else
{
lean_object* v_reuseFailAlloc_1092_; 
v_reuseFailAlloc_1092_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1092_, 0, v_fst_1035_);
lean_ctor_set(v_reuseFailAlloc_1092_, 1, v___x_1089_);
v___x_1091_ = v_reuseFailAlloc_1092_;
goto v_reusejp_1090_;
}
v_reusejp_1090_:
{
v_a_1046_ = v___x_1091_;
goto v___jp_1045_;
}
}
}
else
{
lean_object* v___x_1075_; lean_object* v___x_1076_; lean_object* v___x_1077_; lean_object* v___x_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; lean_object* v___x_1081_; lean_object* v___x_1083_; 
v___x_1075_ = l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go(v_goal_1017_, v_snd_1040_, v_self_1073_, v_fst_1039_, v_fst_1035_);
lean_inc_n(v___x_1075_, 2);
v___x_1076_ = l_Rat_ofInt(v___x_1075_);
lean_inc_ref(v_goal_1017_);
v___x_1077_ = l_Lean_Meta_Grind_Arith_assignEqc(v_goal_1017_, v_self_1073_, v___x_1076_, v_snd_1040_);
v___x_1078_ = lean_box(0);
v___x_1079_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__0___redArg(v_fst_1039_, v___x_1075_, v___x_1078_);
v___x_1080_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go___closed__0);
v___x_1081_ = lean_int_add(v___x_1075_, v___x_1080_);
lean_dec(v___x_1075_);
if (v_isShared_1038_ == 0)
{
lean_ctor_set(v___x_1037_, 1, v___x_1077_);
lean_ctor_set(v___x_1037_, 0, v___x_1079_);
v___x_1083_ = v___x_1037_;
goto v_reusejp_1082_;
}
else
{
lean_object* v_reuseFailAlloc_1087_; 
v_reuseFailAlloc_1087_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1087_, 0, v___x_1079_);
lean_ctor_set(v_reuseFailAlloc_1087_, 1, v___x_1077_);
v___x_1083_ = v_reuseFailAlloc_1087_;
goto v_reusejp_1082_;
}
v_reusejp_1082_:
{
lean_object* v___x_1085_; 
if (v_isShared_1033_ == 0)
{
lean_ctor_set(v___x_1032_, 1, v___x_1083_);
lean_ctor_set(v___x_1032_, 0, v___x_1081_);
v___x_1085_ = v___x_1032_;
goto v_reusejp_1084_;
}
else
{
lean_object* v_reuseFailAlloc_1086_; 
v_reuseFailAlloc_1086_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1086_, 0, v___x_1081_);
lean_ctor_set(v_reuseFailAlloc_1086_, 1, v___x_1083_);
v___x_1085_ = v_reuseFailAlloc_1086_;
goto v_reusejp_1084_;
}
v_reusejp_1084_:
{
v_a_1046_ = v___x_1085_;
goto v___jp_1045_;
}
}
}
}
}
else
{
lean_object* v_a_1094_; uint8_t v_tag_1095_; 
lean_dec(v___y_1055_);
lean_del_object(v___x_1042_);
lean_dec(v_snd_1040_);
lean_dec(v_fst_1039_);
lean_del_object(v___x_1037_);
lean_dec(v_fst_1035_);
lean_del_object(v___x_1032_);
lean_dec_ref(v_isTarget_1018_);
lean_dec_ref(v_goal_1017_);
v_a_1094_ = lean_ctor_get(v___x_1064_, 0);
lean_inc(v_a_1094_);
lean_dec_ref_known(v___x_1064_, 1);
v_tag_1095_ = 1;
struct lean_results_1 _res = {v_a_1094_, v_tag_1095_};
return _res;
}
}
}
else
{
uint8_t v_tag_1096_; 
lean_del_object(v___x_1042_);
lean_dec(v_snd_1040_);
lean_dec(v_fst_1039_);
lean_del_object(v___x_1037_);
lean_dec(v_fst_1035_);
lean_del_object(v___x_1032_);
lean_dec_ref(v_isTarget_1018_);
lean_dec_ref(v_goal_1017_);
v_tag_1096_ = 1;
struct lean_results_1 _res = {v___y_1055_, v_tag_1096_};
return _res;
}
v___jp_1045_:
{
lean_object* v___x_1048_; 
if (v_isShared_1043_ == 0)
{
lean_ctor_set(v___x_1042_, 1, v_a_1046_);
lean_ctor_set(v___x_1042_, 0, v___x_1044_);
v___x_1048_ = v___x_1042_;
goto v_reusejp_1047_;
}
else
{
lean_object* v_reuseFailAlloc_1053_; 
v_reuseFailAlloc_1053_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1053_, 0, v___x_1044_);
lean_ctor_set(v_reuseFailAlloc_1053_, 1, v_a_1046_);
v___x_1048_ = v_reuseFailAlloc_1053_;
goto v_reusejp_1047_;
}
v_reusejp_1047_:
{
size_t v___x_1049_; size_t v___x_1050_; 
v___x_1049_ = ((size_t)1ULL);
v___x_1050_ = lean_usize_add(v_i_1021_, v___x_1049_);
v_i_1021_ = v___x_1050_;
v_b_1022_ = v___x_1048_;
goto _start;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__3_spec__4_spec__7_spec__9___boxed(lean_object* v_goal_1101_, lean_object* v_isTarget_1102_, lean_object* v_as_1103_, lean_object* v_sz_1104_, lean_object* v_i_1105_, lean_object* v_b_1106_, lean_object* v___y_1107_, lean_object* v___y_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_){
_start:
{
size_t v_sz_boxed_1112_; size_t v_i_boxed_1113_; lean_object* v_res_1114_; 
v_sz_boxed_1112_ = lean_unbox_usize(v_sz_1104_);
lean_dec(v_sz_1104_);
v_i_boxed_1113_ = lean_unbox_usize(v_i_1105_);
lean_dec(v_i_1105_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__3_spec__4_spec__7_spec__9(v_goal_1101_, v_isTarget_1102_, v_as_1103_, v_sz_boxed_1112_, v_i_boxed_1113_, v_b_1106_, v___y_1107_, v___y_1108_, v___y_1109_, v___y_1110_);
v_res_1114_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1114_, 0, _res.v0);
}
lean_dec(v___y_1110_);
lean_dec_ref(v___y_1109_);
lean_dec(v___y_1108_);
lean_dec_ref(v___y_1107_);
lean_dec_ref(v_as_1103_);
return v_res_1114_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__3_spec__4_spec__7(lean_object* v_goal_1115_, lean_object* v_isTarget_1116_, lean_object* v_as_1117_, size_t v_sz_1118_, size_t v_i_1119_, lean_object* v_b_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_, lean_object* v___y_1124_){
_start:
{
uint8_t v___x_1126_; 
v___x_1126_ = lean_usize_dec_lt(v_i_1119_, v_sz_1118_);
if (v___x_1126_ == 0)
{
uint8_t v_tag_1127_; 
lean_dec_ref(v_isTarget_1116_);
lean_dec_ref(v_goal_1115_);
v_tag_1127_ = 0;
struct lean_results_1 _res = {v_b_1120_, v_tag_1127_};
return _res;
}
else
{
lean_object* v_snd_1128_; lean_object* v___x_1130_; uint8_t v_isShared_1131_; uint8_t v_isSharedCheck_1197_; 
v_snd_1128_ = lean_ctor_get(v_b_1120_, 1);
v_isSharedCheck_1197_ = !lean_is_exclusive(v_b_1120_);
if (v_isSharedCheck_1197_ == 0)
{
lean_object* v_unused_1198_; 
v_unused_1198_ = lean_ctor_get(v_b_1120_, 0);
lean_dec(v_unused_1198_);
v___x_1130_ = v_b_1120_;
v_isShared_1131_ = v_isSharedCheck_1197_;
goto v_resetjp_1129_;
}
else
{
lean_inc(v_snd_1128_);
lean_dec(v_b_1120_);
v___x_1130_ = lean_box(0);
v_isShared_1131_ = v_isSharedCheck_1197_;
goto v_resetjp_1129_;
}
v_resetjp_1129_:
{
lean_object* v_snd_1132_; lean_object* v_fst_1133_; lean_object* v___x_1135_; uint8_t v_isShared_1136_; uint8_t v_isSharedCheck_1196_; 
v_snd_1132_ = lean_ctor_get(v_snd_1128_, 1);
v_fst_1133_ = lean_ctor_get(v_snd_1128_, 0);
v_isSharedCheck_1196_ = !lean_is_exclusive(v_snd_1128_);
if (v_isSharedCheck_1196_ == 0)
{
v___x_1135_ = v_snd_1128_;
v_isShared_1136_ = v_isSharedCheck_1196_;
goto v_resetjp_1134_;
}
else
{
lean_inc(v_snd_1132_);
lean_inc(v_fst_1133_);
lean_dec(v_snd_1128_);
v___x_1135_ = lean_box(0);
v_isShared_1136_ = v_isSharedCheck_1196_;
goto v_resetjp_1134_;
}
v_resetjp_1134_:
{
lean_object* v_fst_1137_; lean_object* v_snd_1138_; lean_object* v___x_1140_; uint8_t v_isShared_1141_; uint8_t v_isSharedCheck_1195_; 
v_fst_1137_ = lean_ctor_get(v_snd_1132_, 0);
v_snd_1138_ = lean_ctor_get(v_snd_1132_, 1);
v_isSharedCheck_1195_ = !lean_is_exclusive(v_snd_1132_);
if (v_isSharedCheck_1195_ == 0)
{
v___x_1140_ = v_snd_1132_;
v_isShared_1141_ = v_isSharedCheck_1195_;
goto v_resetjp_1139_;
}
else
{
lean_inc(v_snd_1138_);
lean_inc(v_fst_1137_);
lean_dec(v_snd_1132_);
v___x_1140_ = lean_box(0);
v_isShared_1141_ = v_isSharedCheck_1195_;
goto v_resetjp_1139_;
}
v_resetjp_1139_:
{
lean_object* v___x_1142_; lean_object* v_a_1144_; lean_object* v_a_1152_; lean_object* v___y_1153_; uint8_t v___y_1154_; 
v___x_1142_ = lean_box(0);
v_a_1152_ = lean_array_uget_borrowed(v_as_1117_, v_i_1119_);
lean_inc(v_a_1152_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v_goal_1115_, v_a_1152_, v___y_1121_, v___y_1122_, v___y_1123_, v___y_1124_);
v___y_1153_ = _res.v0;
v___y_1154_ = _res.v1;
}
if (v___y_1154_ == 0)
{
uint8_t v___x_1155_; 
v___x_1155_ = l_Lean_Meta_Grind_ENode_isRoot(v___y_1153_);
if (v___x_1155_ == 0)
{
lean_object* v___x_1157_; 
lean_dec(v___y_1153_);
if (v_isShared_1136_ == 0)
{
lean_ctor_set(v___x_1135_, 1, v_snd_1138_);
lean_ctor_set(v___x_1135_, 0, v_fst_1137_);
v___x_1157_ = v___x_1135_;
goto v_reusejp_1156_;
}
else
{
lean_object* v_reuseFailAlloc_1161_; 
v_reuseFailAlloc_1161_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1161_, 0, v_fst_1137_);
lean_ctor_set(v_reuseFailAlloc_1161_, 1, v_snd_1138_);
v___x_1157_ = v_reuseFailAlloc_1161_;
goto v_reusejp_1156_;
}
v_reusejp_1156_:
{
lean_object* v___x_1159_; 
if (v_isShared_1131_ == 0)
{
lean_ctor_set(v___x_1130_, 1, v___x_1157_);
lean_ctor_set(v___x_1130_, 0, v_fst_1133_);
v___x_1159_ = v___x_1130_;
goto v_reusejp_1158_;
}
else
{
lean_object* v_reuseFailAlloc_1160_; 
v_reuseFailAlloc_1160_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1160_, 0, v_fst_1133_);
lean_ctor_set(v_reuseFailAlloc_1160_, 1, v___x_1157_);
v___x_1159_ = v_reuseFailAlloc_1160_;
goto v_reusejp_1158_;
}
v_reusejp_1158_:
{
v_a_1144_ = v___x_1159_;
goto v___jp_1143_;
}
}
}
else
{
lean_object* v___x_1162_; 
lean_inc_ref(v_isTarget_1116_);
lean_inc(v___y_1124_);
lean_inc_ref(v___y_1123_);
lean_inc(v___y_1122_);
lean_inc_ref(v___y_1121_);
lean_inc(v___y_1153_);
v___x_1162_ = lean_apply_6(v_isTarget_1116_, v___y_1153_, v___y_1121_, v___y_1122_, v___y_1123_, v___y_1124_, lean_box(0));
if (lean_ptr_tag(v___x_1162_) == 0)
{
lean_object* v_a_1163_; uint8_t v___x_1164_; 
v_a_1163_ = lean_ctor_get(v___x_1162_, 0);
lean_inc(v_a_1163_);
lean_dec_ref_known(v___x_1162_, 1);
v___x_1164_ = lean_unbox(v_a_1163_);
lean_dec(v_a_1163_);
if (v___x_1164_ == 0)
{
lean_object* v___x_1166_; 
lean_dec(v___y_1153_);
if (v_isShared_1136_ == 0)
{
lean_ctor_set(v___x_1135_, 1, v_snd_1138_);
lean_ctor_set(v___x_1135_, 0, v_fst_1137_);
v___x_1166_ = v___x_1135_;
goto v_reusejp_1165_;
}
else
{
lean_object* v_reuseFailAlloc_1170_; 
v_reuseFailAlloc_1170_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1170_, 0, v_fst_1137_);
lean_ctor_set(v_reuseFailAlloc_1170_, 1, v_snd_1138_);
v___x_1166_ = v_reuseFailAlloc_1170_;
goto v_reusejp_1165_;
}
v_reusejp_1165_:
{
lean_object* v___x_1168_; 
if (v_isShared_1131_ == 0)
{
lean_ctor_set(v___x_1130_, 1, v___x_1166_);
lean_ctor_set(v___x_1130_, 0, v_fst_1133_);
v___x_1168_ = v___x_1130_;
goto v_reusejp_1167_;
}
else
{
lean_object* v_reuseFailAlloc_1169_; 
v_reuseFailAlloc_1169_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1169_, 0, v_fst_1133_);
lean_ctor_set(v_reuseFailAlloc_1169_, 1, v___x_1166_);
v___x_1168_ = v_reuseFailAlloc_1169_;
goto v_reusejp_1167_;
}
v_reusejp_1167_:
{
v_a_1144_ = v___x_1168_;
goto v___jp_1143_;
}
}
}
else
{
lean_object* v_self_1171_; lean_object* v___x_1172_; 
v_self_1171_ = lean_ctor_get(v___y_1153_, 0);
lean_inc_ref(v_self_1171_);
lean_dec(v___y_1153_);
v___x_1172_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_satisfyDiseqs_checkDiseq_spec__0___redArg(v_snd_1138_, v_self_1171_);
if (!lean_is_scalar(v___x_1172_))
{
lean_object* v___x_1187_; 
lean_dec_ref_known(v___x_1172_, 1);
lean_dec_ref(v_self_1171_);
if (v_isShared_1136_ == 0)
{
lean_ctor_set(v___x_1135_, 1, v_snd_1138_);
lean_ctor_set(v___x_1135_, 0, v_fst_1137_);
v___x_1187_ = v___x_1135_;
goto v_reusejp_1186_;
}
else
{
lean_object* v_reuseFailAlloc_1191_; 
v_reuseFailAlloc_1191_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1191_, 0, v_fst_1137_);
lean_ctor_set(v_reuseFailAlloc_1191_, 1, v_snd_1138_);
v___x_1187_ = v_reuseFailAlloc_1191_;
goto v_reusejp_1186_;
}
v_reusejp_1186_:
{
lean_object* v___x_1189_; 
if (v_isShared_1131_ == 0)
{
lean_ctor_set(v___x_1130_, 1, v___x_1187_);
lean_ctor_set(v___x_1130_, 0, v_fst_1133_);
v___x_1189_ = v___x_1130_;
goto v_reusejp_1188_;
}
else
{
lean_object* v_reuseFailAlloc_1190_; 
v_reuseFailAlloc_1190_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1190_, 0, v_fst_1133_);
lean_ctor_set(v_reuseFailAlloc_1190_, 1, v___x_1187_);
v___x_1189_ = v_reuseFailAlloc_1190_;
goto v_reusejp_1188_;
}
v_reusejp_1188_:
{
v_a_1144_ = v___x_1189_;
goto v___jp_1143_;
}
}
}
else
{
lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; lean_object* v___x_1178_; lean_object* v___x_1179_; lean_object* v___x_1181_; 
v___x_1173_ = l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go(v_goal_1115_, v_snd_1138_, v_self_1171_, v_fst_1137_, v_fst_1133_);
lean_inc_n(v___x_1173_, 2);
v___x_1174_ = l_Rat_ofInt(v___x_1173_);
lean_inc_ref(v_goal_1115_);
v___x_1175_ = l_Lean_Meta_Grind_Arith_assignEqc(v_goal_1115_, v_self_1171_, v___x_1174_, v_snd_1138_);
v___x_1176_ = lean_box(0);
v___x_1177_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__0___redArg(v_fst_1137_, v___x_1173_, v___x_1176_);
v___x_1178_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go___closed__0);
v___x_1179_ = lean_int_add(v___x_1173_, v___x_1178_);
lean_dec(v___x_1173_);
if (v_isShared_1136_ == 0)
{
lean_ctor_set(v___x_1135_, 1, v___x_1175_);
lean_ctor_set(v___x_1135_, 0, v___x_1177_);
v___x_1181_ = v___x_1135_;
goto v_reusejp_1180_;
}
else
{
lean_object* v_reuseFailAlloc_1185_; 
v_reuseFailAlloc_1185_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1185_, 0, v___x_1177_);
lean_ctor_set(v_reuseFailAlloc_1185_, 1, v___x_1175_);
v___x_1181_ = v_reuseFailAlloc_1185_;
goto v_reusejp_1180_;
}
v_reusejp_1180_:
{
lean_object* v___x_1183_; 
if (v_isShared_1131_ == 0)
{
lean_ctor_set(v___x_1130_, 1, v___x_1181_);
lean_ctor_set(v___x_1130_, 0, v___x_1179_);
v___x_1183_ = v___x_1130_;
goto v_reusejp_1182_;
}
else
{
lean_object* v_reuseFailAlloc_1184_; 
v_reuseFailAlloc_1184_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1184_, 0, v___x_1179_);
lean_ctor_set(v_reuseFailAlloc_1184_, 1, v___x_1181_);
v___x_1183_ = v_reuseFailAlloc_1184_;
goto v_reusejp_1182_;
}
v_reusejp_1182_:
{
v_a_1144_ = v___x_1183_;
goto v___jp_1143_;
}
}
}
}
}
else
{
lean_object* v_a_1192_; uint8_t v_tag_1193_; 
lean_dec(v___y_1153_);
lean_del_object(v___x_1140_);
lean_dec(v_snd_1138_);
lean_dec(v_fst_1137_);
lean_del_object(v___x_1135_);
lean_dec(v_fst_1133_);
lean_del_object(v___x_1130_);
lean_dec_ref(v_isTarget_1116_);
lean_dec_ref(v_goal_1115_);
v_a_1192_ = lean_ctor_get(v___x_1162_, 0);
lean_inc(v_a_1192_);
lean_dec_ref_known(v___x_1162_, 1);
v_tag_1193_ = 1;
struct lean_results_1 _res = {v_a_1192_, v_tag_1193_};
return _res;
}
}
}
else
{
uint8_t v_tag_1194_; 
lean_del_object(v___x_1140_);
lean_dec(v_snd_1138_);
lean_dec(v_fst_1137_);
lean_del_object(v___x_1135_);
lean_dec(v_fst_1133_);
lean_del_object(v___x_1130_);
lean_dec_ref(v_isTarget_1116_);
lean_dec_ref(v_goal_1115_);
v_tag_1194_ = 1;
struct lean_results_1 _res = {v___y_1153_, v_tag_1194_};
return _res;
}
v___jp_1143_:
{
lean_object* v___x_1146_; 
if (v_isShared_1141_ == 0)
{
lean_ctor_set(v___x_1140_, 1, v_a_1144_);
lean_ctor_set(v___x_1140_, 0, v___x_1142_);
v___x_1146_ = v___x_1140_;
goto v_reusejp_1145_;
}
else
{
lean_object* v_reuseFailAlloc_1151_; 
v_reuseFailAlloc_1151_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1151_, 0, v___x_1142_);
lean_ctor_set(v_reuseFailAlloc_1151_, 1, v_a_1144_);
v___x_1146_ = v_reuseFailAlloc_1151_;
goto v_reusejp_1145_;
}
v_reusejp_1145_:
{
size_t v___x_1147_; size_t v___x_1148_; 
v___x_1147_ = ((size_t)1ULL);
v___x_1148_ = lean_usize_add(v_i_1119_, v___x_1147_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__3_spec__4_spec__7_spec__9(v_goal_1115_, v_isTarget_1116_, v_as_1117_, v_sz_1118_, v___x_1148_, v___x_1146_, v___y_1121_, v___y_1122_, v___y_1123_, v___y_1124_);
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__3_spec__4_spec__7___boxed(lean_object* v_goal_1199_, lean_object* v_isTarget_1200_, lean_object* v_as_1201_, lean_object* v_sz_1202_, lean_object* v_i_1203_, lean_object* v_b_1204_, lean_object* v___y_1205_, lean_object* v___y_1206_, lean_object* v___y_1207_, lean_object* v___y_1208_, lean_object* v___y_1209_){
_start:
{
size_t v_sz_boxed_1210_; size_t v_i_boxed_1211_; lean_object* v_res_1212_; 
v_sz_boxed_1210_ = lean_unbox_usize(v_sz_1202_);
lean_dec(v_sz_1202_);
v_i_boxed_1211_ = lean_unbox_usize(v_i_1203_);
lean_dec(v_i_1203_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__3_spec__4_spec__7(v_goal_1199_, v_isTarget_1200_, v_as_1201_, v_sz_boxed_1210_, v_i_boxed_1211_, v_b_1204_, v___y_1205_, v___y_1206_, v___y_1207_, v___y_1208_);
v_res_1212_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1212_, 0, _res.v0);
}
lean_dec(v___y_1208_);
lean_dec_ref(v___y_1207_);
lean_dec(v___y_1206_);
lean_dec_ref(v___y_1205_);
lean_dec_ref(v_as_1201_);
return v_res_1212_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__3_spec__4(lean_object* v_init_1213_, lean_object* v_goal_1214_, lean_object* v_isTarget_1215_, lean_object* v_n_1216_, lean_object* v_b_1217_, lean_object* v___y_1218_, lean_object* v___y_1219_, lean_object* v___y_1220_, lean_object* v___y_1221_){
_start:
{
if (lean_ptr_tag(v_n_1216_) == 0)
{
lean_object* v_cs_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; size_t v_sz_1226_; size_t v___x_1227_; lean_object* v___y_1228_; uint8_t v___y_1229_; 
v_cs_1223_ = lean_ctor_get(v_n_1216_, 0);
v___x_1224_ = lean_box(0);
v___x_1225_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1225_, 0, v___x_1224_);
lean_ctor_set(v___x_1225_, 1, v_b_1217_);
v_sz_1226_ = lean_array_size(v_cs_1223_);
v___x_1227_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__3_spec__4_spec__6(v_init_1213_, v_goal_1214_, v_isTarget_1215_, v_cs_1223_, v_sz_1226_, v___x_1227_, v___x_1225_, v___y_1218_, v___y_1219_, v___y_1220_, v___y_1221_);
v___y_1228_ = _res.v0;
v___y_1229_ = _res.v1;
}
if (v___y_1229_ == 0)
{
lean_object* v_fst_1230_; 
v_fst_1230_ = lean_ctor_get(v___y_1228_, 0);
if (!lean_is_scalar(v_fst_1230_))
{
lean_object* v_val_1234_; uint8_t v_tag_1235_; 
lean_inc_ref(v_fst_1230_);
lean_dec(v___y_1228_);
v_val_1234_ = lean_ctor_get(v_fst_1230_, 0);
lean_inc(v_val_1234_);
lean_dec_ref_known(v_fst_1230_, 1);
v_tag_1235_ = 0;
struct lean_results_1 _res = {v_val_1234_, v_tag_1235_};
return _res;
}
else
{
lean_object* v_snd_1231_; lean_object* v___x_1232_; uint8_t v_tag_1233_; 
v_snd_1231_ = lean_ctor_get(v___y_1228_, 1);
lean_inc(v_snd_1231_);
lean_dec(v___y_1228_);
v___x_1232_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1232_, 0, v_snd_1231_);
v_tag_1233_ = 0;
struct lean_results_1 _res = {v___x_1232_, v_tag_1233_};
return _res;
}
}
else
{
uint8_t v_tag_1236_; 
v_tag_1236_ = 1;
struct lean_results_1 _res = {v___y_1228_, v_tag_1236_};
return _res;
}
}
else
{
lean_object* v_vs_1237_; lean_object* v___x_1238_; lean_object* v___x_1239_; size_t v_sz_1240_; size_t v___x_1241_; lean_object* v___y_1242_; uint8_t v___y_1243_; 
v_vs_1237_ = lean_ctor_get(v_n_1216_, 0);
v___x_1238_ = lean_box(0);
v___x_1239_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1239_, 0, v___x_1238_);
lean_ctor_set(v___x_1239_, 1, v_b_1217_);
v_sz_1240_ = lean_array_size(v_vs_1237_);
v___x_1241_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__3_spec__4_spec__7(v_goal_1214_, v_isTarget_1215_, v_vs_1237_, v_sz_1240_, v___x_1241_, v___x_1239_, v___y_1218_, v___y_1219_, v___y_1220_, v___y_1221_);
v___y_1242_ = _res.v0;
v___y_1243_ = _res.v1;
}
if (v___y_1243_ == 0)
{
lean_object* v_fst_1244_; 
v_fst_1244_ = lean_ctor_get(v___y_1242_, 0);
if (!lean_is_scalar(v_fst_1244_))
{
lean_object* v_val_1248_; uint8_t v_tag_1249_; 
lean_inc_ref(v_fst_1244_);
lean_dec(v___y_1242_);
v_val_1248_ = lean_ctor_get(v_fst_1244_, 0);
lean_inc(v_val_1248_);
lean_dec_ref_known(v_fst_1244_, 1);
v_tag_1249_ = 0;
struct lean_results_1 _res = {v_val_1248_, v_tag_1249_};
return _res;
}
else
{
lean_object* v_snd_1245_; lean_object* v___x_1246_; uint8_t v_tag_1247_; 
v_snd_1245_ = lean_ctor_get(v___y_1242_, 1);
lean_inc(v_snd_1245_);
lean_dec(v___y_1242_);
v___x_1246_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1246_, 0, v_snd_1245_);
v_tag_1247_ = 0;
struct lean_results_1 _res = {v___x_1246_, v_tag_1247_};
return _res;
}
}
else
{
uint8_t v_tag_1250_; 
v_tag_1250_ = 1;
struct lean_results_1 _res = {v___y_1242_, v_tag_1250_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__3_spec__4_spec__6(lean_object* v_init_1251_, lean_object* v_goal_1252_, lean_object* v_isTarget_1253_, lean_object* v_as_1254_, size_t v_sz_1255_, size_t v_i_1256_, lean_object* v_b_1257_, lean_object* v___y_1258_, lean_object* v___y_1259_, lean_object* v___y_1260_, lean_object* v___y_1261_){
_start:
{
uint8_t v___x_1263_; 
v___x_1263_ = lean_usize_dec_lt(v_i_1256_, v_sz_1255_);
if (v___x_1263_ == 0)
{
uint8_t v_tag_1264_; 
lean_dec_ref(v_isTarget_1253_);
lean_dec_ref(v_goal_1252_);
v_tag_1264_ = 0;
struct lean_results_1 _res = {v_b_1257_, v_tag_1264_};
return _res;
}
else
{
lean_object* v_snd_1265_; lean_object* v___x_1267_; uint8_t v_isShared_1268_; uint8_t v_isSharedCheck_1287_; 
v_snd_1265_ = lean_ctor_get(v_b_1257_, 1);
v_isSharedCheck_1287_ = !lean_is_exclusive(v_b_1257_);
if (v_isSharedCheck_1287_ == 0)
{
lean_object* v_unused_1288_; 
v_unused_1288_ = lean_ctor_get(v_b_1257_, 0);
lean_dec(v_unused_1288_);
v___x_1267_ = v_b_1257_;
v_isShared_1268_ = v_isSharedCheck_1287_;
goto v_resetjp_1266_;
}
else
{
lean_inc(v_snd_1265_);
lean_dec(v_b_1257_);
v___x_1267_ = lean_box(0);
v_isShared_1268_ = v_isSharedCheck_1287_;
goto v_resetjp_1266_;
}
v_resetjp_1266_:
{
lean_object* v___x_1269_; lean_object* v_a_1270_; lean_object* v___y_1271_; uint8_t v___y_1272_; 
v___x_1269_ = lean_box(0);
v_a_1270_ = lean_array_uget_borrowed(v_as_1254_, v_i_1256_);
lean_inc(v_snd_1265_);
lean_inc_ref(v_isTarget_1253_);
lean_inc_ref(v_goal_1252_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__3_spec__4(v_init_1251_, v_goal_1252_, v_isTarget_1253_, v_a_1270_, v_snd_1265_, v___y_1258_, v___y_1259_, v___y_1260_, v___y_1261_);
v___y_1271_ = _res.v0;
v___y_1272_ = _res.v1;
}
if (v___y_1272_ == 0)
{
if (lean_obj_tag(v___y_1271_) == 0)
{
lean_object* v___x_1273_; lean_object* v___x_1275_; 
lean_dec_ref(v_isTarget_1253_);
lean_dec_ref(v_goal_1252_);
v___x_1273_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1273_, 0, v___y_1271_);
if (v_isShared_1268_ == 0)
{
lean_ctor_set(v___x_1267_, 0, v___x_1273_);
v___x_1275_ = v___x_1267_;
goto v_reusejp_1274_;
}
else
{
lean_object* v_reuseFailAlloc_1277_; 
v_reuseFailAlloc_1277_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1277_, 0, v___x_1273_);
lean_ctor_set(v_reuseFailAlloc_1277_, 1, v_snd_1265_);
v___x_1275_ = v_reuseFailAlloc_1277_;
goto v_reusejp_1274_;
}
v_reusejp_1274_:
{
uint8_t v_tag_1276_; 
v_tag_1276_ = 0;
struct lean_results_1 _res = {v___x_1275_, v_tag_1276_};
return _res;
}
}
else
{
lean_object* v_a_1278_; lean_object* v___x_1280_; 
lean_dec(v_snd_1265_);
v_a_1278_ = lean_ctor_get(v___y_1271_, 0);
lean_inc(v_a_1278_);
lean_dec_ref_known(v___y_1271_, 1);
if (v_isShared_1268_ == 0)
{
lean_ctor_set(v___x_1267_, 1, v_a_1278_);
lean_ctor_set(v___x_1267_, 0, v___x_1269_);
v___x_1280_ = v___x_1267_;
goto v_reusejp_1279_;
}
else
{
lean_object* v_reuseFailAlloc_1285_; 
v_reuseFailAlloc_1285_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1285_, 0, v___x_1269_);
lean_ctor_set(v_reuseFailAlloc_1285_, 1, v_a_1278_);
v___x_1280_ = v_reuseFailAlloc_1285_;
goto v_reusejp_1279_;
}
v_reusejp_1279_:
{
size_t v___x_1281_; size_t v___x_1282_; 
v___x_1281_ = ((size_t)1ULL);
v___x_1282_ = lean_usize_add(v_i_1256_, v___x_1281_);
v_i_1256_ = v___x_1282_;
v_b_1257_ = v___x_1280_;
goto _start;
}
}
}
else
{
uint8_t v_tag_1286_; 
lean_del_object(v___x_1267_);
lean_dec(v_snd_1265_);
lean_dec_ref(v_isTarget_1253_);
lean_dec_ref(v_goal_1252_);
v_tag_1286_ = 1;
struct lean_results_1 _res = {v___y_1271_, v_tag_1286_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__3_spec__4_spec__6___boxed(lean_object* v_init_1289_, lean_object* v_goal_1290_, lean_object* v_isTarget_1291_, lean_object* v_as_1292_, lean_object* v_sz_1293_, lean_object* v_i_1294_, lean_object* v_b_1295_, lean_object* v___y_1296_, lean_object* v___y_1297_, lean_object* v___y_1298_, lean_object* v___y_1299_, lean_object* v___y_1300_){
_start:
{
size_t v_sz_boxed_1301_; size_t v_i_boxed_1302_; lean_object* v_res_1303_; 
v_sz_boxed_1301_ = lean_unbox_usize(v_sz_1293_);
lean_dec(v_sz_1293_);
v_i_boxed_1302_ = lean_unbox_usize(v_i_1294_);
lean_dec(v_i_1294_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__3_spec__4_spec__6(v_init_1289_, v_goal_1290_, v_isTarget_1291_, v_as_1292_, v_sz_boxed_1301_, v_i_boxed_1302_, v_b_1295_, v___y_1296_, v___y_1297_, v___y_1298_, v___y_1299_);
v_res_1303_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1303_, 0, _res.v0);
}
lean_dec(v___y_1299_);
lean_dec_ref(v___y_1298_);
lean_dec(v___y_1297_);
lean_dec_ref(v___y_1296_);
lean_dec_ref(v_as_1292_);
lean_dec_ref(v_init_1289_);
return v_res_1303_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__3_spec__4___boxed(lean_object* v_init_1304_, lean_object* v_goal_1305_, lean_object* v_isTarget_1306_, lean_object* v_n_1307_, lean_object* v_b_1308_, lean_object* v___y_1309_, lean_object* v___y_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_, lean_object* v___y_1313_){
_start:
{
lean_object* v_res_1314_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__3_spec__4(v_init_1304_, v_goal_1305_, v_isTarget_1306_, v_n_1307_, v_b_1308_, v___y_1309_, v___y_1310_, v___y_1311_, v___y_1312_);
v_res_1314_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1314_, 0, _res.v0);
}
lean_dec(v___y_1312_);
lean_dec_ref(v___y_1311_);
lean_dec(v___y_1310_);
lean_dec_ref(v___y_1309_);
lean_dec_ref(v_n_1307_);
lean_dec_ref(v_init_1304_);
return v_res_1314_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__3(lean_object* v_goal_1315_, lean_object* v_isTarget_1316_, lean_object* v_t_1317_, lean_object* v_init_1318_, lean_object* v___y_1319_, lean_object* v___y_1320_, lean_object* v___y_1321_, lean_object* v___y_1322_){
_start:
{
lean_object* v_root_1324_; lean_object* v_tail_1325_; lean_object* v___y_1326_; uint8_t v___y_1327_; 
v_root_1324_ = lean_ctor_get(v_t_1317_, 0);
v_tail_1325_ = lean_ctor_get(v_t_1317_, 1);
lean_inc_ref(v_isTarget_1316_);
lean_inc_ref(v_goal_1315_);
lean_inc_ref(v_init_1318_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__3_spec__4(v_init_1318_, v_goal_1315_, v_isTarget_1316_, v_root_1324_, v_init_1318_, v___y_1319_, v___y_1320_, v___y_1321_, v___y_1322_);
v___y_1326_ = _res.v0;
v___y_1327_ = _res.v1;
}
lean_dec_ref(v_init_1318_);
if (v___y_1327_ == 0)
{
if (lean_obj_tag(v___y_1326_) == 0)
{
lean_object* v_a_1328_; uint8_t v_tag_1329_; 
lean_dec_ref(v_isTarget_1316_);
lean_dec_ref(v_goal_1315_);
v_a_1328_ = lean_ctor_get(v___y_1326_, 0);
lean_inc(v_a_1328_);
lean_dec_ref_known(v___y_1326_, 1);
v_tag_1329_ = 0;
struct lean_results_1 _res = {v_a_1328_, v_tag_1329_};
return _res;
}
else
{
lean_object* v_a_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; size_t v_sz_1333_; size_t v___x_1334_; lean_object* v___y_1335_; uint8_t v___y_1336_; 
v_a_1330_ = lean_ctor_get(v___y_1326_, 0);
lean_inc(v_a_1330_);
lean_dec_ref_known(v___y_1326_, 1);
v___x_1331_ = lean_box(0);
v___x_1332_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1332_, 0, v___x_1331_);
lean_ctor_set(v___x_1332_, 1, v_a_1330_);
v_sz_1333_ = lean_array_size(v_tail_1325_);
v___x_1334_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__3_spec__5(v_goal_1315_, v_isTarget_1316_, v_tail_1325_, v_sz_1333_, v___x_1334_, v___x_1332_, v___y_1319_, v___y_1320_, v___y_1321_, v___y_1322_);
v___y_1335_ = _res.v0;
v___y_1336_ = _res.v1;
}
if (v___y_1336_ == 0)
{
lean_object* v_fst_1337_; 
v_fst_1337_ = lean_ctor_get(v___y_1335_, 0);
if (!lean_is_scalar(v_fst_1337_))
{
lean_object* v_val_1340_; uint8_t v_tag_1341_; 
lean_inc_ref(v_fst_1337_);
lean_dec(v___y_1335_);
v_val_1340_ = lean_ctor_get(v_fst_1337_, 0);
lean_inc(v_val_1340_);
lean_dec_ref_known(v_fst_1337_, 1);
v_tag_1341_ = 0;
struct lean_results_1 _res = {v_val_1340_, v_tag_1341_};
return _res;
}
else
{
lean_object* v_snd_1338_; uint8_t v_tag_1339_; 
v_snd_1338_ = lean_ctor_get(v___y_1335_, 1);
lean_inc(v_snd_1338_);
lean_dec(v___y_1335_);
v_tag_1339_ = 0;
struct lean_results_1 _res = {v_snd_1338_, v_tag_1339_};
return _res;
}
}
else
{
uint8_t v_tag_1342_; 
v_tag_1342_ = 1;
struct lean_results_1 _res = {v___y_1335_, v_tag_1342_};
return _res;
}
}
}
else
{
uint8_t v_tag_1343_; 
lean_dec_ref(v_isTarget_1316_);
lean_dec_ref(v_goal_1315_);
v_tag_1343_ = 1;
struct lean_results_1 _res = {v___y_1326_, v_tag_1343_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__3___boxed(lean_object* v_goal_1344_, lean_object* v_isTarget_1345_, lean_object* v_t_1346_, lean_object* v_init_1347_, lean_object* v___y_1348_, lean_object* v___y_1349_, lean_object* v___y_1350_, lean_object* v___y_1351_, lean_object* v___y_1352_){
_start:
{
lean_object* v_res_1353_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__3(v_goal_1344_, v_isTarget_1345_, v_t_1346_, v_init_1347_, v___y_1348_, v___y_1349_, v___y_1350_, v___y_1351_);
v_res_1353_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1353_, 0, _res.v0);
}
lean_dec(v___y_1351_);
lean_dec_ref(v___y_1350_);
lean_dec(v___y_1349_);
lean_dec_ref(v___y_1348_);
lean_dec_ref(v_t_1346_);
return v_res_1353_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__1___redArg(lean_object* v_a_1354_, lean_object* v_a_1355_){
_start:
{
if (!lean_is_scalar(v_a_1354_))
{
lean_object* v_value_1359_; lean_object* v_tail_1360_; lean_object* v_num_1361_; lean_object* v_den_1362_; lean_object* v___x_1363_; uint8_t v___x_1364_; 
v_value_1359_ = lean_ctor_get(v_a_1354_, 1);
lean_inc(v_value_1359_);
v_tail_1360_ = lean_ctor_get(v_a_1354_, 2);
lean_inc(v_tail_1360_);
lean_dec_ref_known(v_a_1354_, 3);
v_num_1361_ = lean_ctor_get(v_value_1359_, 0);
lean_inc(v_num_1361_);
v_den_1362_ = lean_ctor_get(v_value_1359_, 1);
lean_inc(v_den_1362_);
lean_dec(v_value_1359_);
v___x_1363_ = lean_unsigned_to_nat(1u);
v___x_1364_ = lean_nat_dec_eq(v_den_1362_, v___x_1363_);
lean_dec(v_den_1362_);
if (v___x_1364_ == 0)
{
lean_dec(v_num_1361_);
v_a_1354_ = v_tail_1360_;
goto _start;
}
else
{
lean_object* v___x_1367_; lean_object* v___x_1368_; 
v___x_1367_ = lean_box(0);
v___x_1368_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__0___redArg(v_a_1355_, v_num_1361_, v___x_1367_);
v_a_1354_ = v_tail_1360_;
v_a_1355_ = v___x_1368_;
goto _start;
}
}
else
{
lean_object* v___x_1357_; uint8_t v_tag_1358_; 
v___x_1357_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1357_, 0, v_a_1355_);
v_tag_1358_ = 0;
struct lean_results_1 _res = {v___x_1357_, v_tag_1358_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__1___redArg___boxed(lean_object* v_a_1371_, lean_object* v_a_1372_, lean_object* v___y_1373_){
_start:
{
lean_object* v_res_1374_; 
{
struct lean_results_1 _res = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__1___redArg(v_a_1371_, v_a_1372_);
v_res_1374_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1374_, 0, _res.v0);
}
return v_res_1374_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__2(lean_object* v_as_1375_, size_t v_sz_1376_, size_t v_i_1377_, lean_object* v_b_1378_, lean_object* v___y_1379_, lean_object* v___y_1380_, lean_object* v___y_1381_, lean_object* v___y_1382_){
_start:
{
uint8_t v___x_1384_; 
v___x_1384_ = lean_usize_dec_lt(v_i_1377_, v_sz_1376_);
if (v___x_1384_ == 0)
{
uint8_t v_tag_1385_; 
v_tag_1385_ = 0;
struct lean_results_1 _res = {v_b_1378_, v_tag_1385_};
return _res;
}
else
{
lean_object* v_a_1386_; lean_object* v___y_1387_; uint8_t v___y_1388_; 
v_a_1386_ = lean_array_uget_borrowed(v_as_1375_, v_i_1377_);
lean_inc(v_a_1386_);
{
struct lean_results_1 _res = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__1___redArg(v_a_1386_, v_b_1378_);
v___y_1387_ = _res.v0;
v___y_1388_ = _res.v1;
}
if (v___y_1388_ == 0)
{
if (lean_obj_tag(v___y_1387_) == 0)
{
lean_object* v_a_1389_; uint8_t v_tag_1390_; 
v_a_1389_ = lean_ctor_get(v___y_1387_, 0);
lean_inc(v_a_1389_);
lean_dec_ref_known(v___y_1387_, 1);
v_tag_1390_ = 0;
struct lean_results_1 _res = {v_a_1389_, v_tag_1390_};
return _res;
}
else
{
lean_object* v_a_1391_; size_t v___x_1392_; size_t v___x_1393_; 
v_a_1391_ = lean_ctor_get(v___y_1387_, 0);
lean_inc(v_a_1391_);
lean_dec_ref_known(v___y_1387_, 1);
v___x_1392_ = ((size_t)1ULL);
v___x_1393_ = lean_usize_add(v_i_1377_, v___x_1392_);
v_i_1377_ = v___x_1393_;
v_b_1378_ = v_a_1391_;
goto _start;
}
}
else
{
uint8_t v_tag_1396_; 
v_tag_1396_ = 1;
struct lean_results_1 _res = {v___y_1387_, v_tag_1396_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__2___boxed(lean_object* v_as_1397_, lean_object* v_sz_1398_, lean_object* v_i_1399_, lean_object* v_b_1400_, lean_object* v___y_1401_, lean_object* v___y_1402_, lean_object* v___y_1403_, lean_object* v___y_1404_, lean_object* v___y_1405_){
_start:
{
size_t v_sz_boxed_1406_; size_t v_i_boxed_1407_; lean_object* v_res_1408_; 
v_sz_boxed_1406_ = lean_unbox_usize(v_sz_1398_);
lean_dec(v_sz_1398_);
v_i_boxed_1407_ = lean_unbox_usize(v_i_1399_);
lean_dec(v_i_1399_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__2(v_as_1397_, v_sz_boxed_1406_, v_i_boxed_1407_, v_b_1400_, v___y_1401_, v___y_1402_, v___y_1403_, v___y_1404_);
v_res_1408_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1408_, 0, _res.v0);
}
lean_dec(v___y_1404_);
lean_dec_ref(v___y_1403_);
lean_dec(v___y_1402_);
lean_dec_ref(v___y_1401_);
lean_dec_ref(v_as_1397_);
return v_res_1408_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned___closed__0(void){
_start:
{
lean_object* v___x_1409_; lean_object* v___x_1410_; lean_object* v___x_1411_; 
v___x_1409_ = lean_box(0);
v___x_1410_ = lean_unsigned_to_nat(16u);
v___x_1411_ = lean_mk_array(v___x_1410_, v___x_1409_);
return v___x_1411_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned___closed__1(void){
_start:
{
lean_object* v___x_1412_; lean_object* v___x_1413_; lean_object* v_used_1414_; 
v___x_1412_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned___closed__0);
v___x_1413_ = lean_unsigned_to_nat(0u);
v_used_1414_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_used_1414_, 0, v___x_1413_);
lean_ctor_set(v_used_1414_, 1, v___x_1412_);
return v_used_1414_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned(lean_object* v_goal_1415_, lean_object* v_isTarget_1416_, lean_object* v_model_1417_, lean_object* v_a_1418_, lean_object* v_a_1419_, lean_object* v_a_1420_, lean_object* v_a_1421_){
_start:
{
lean_object* v_buckets_1423_; lean_object* v_nextVal_1424_; lean_object* v_used_1425_; size_t v_sz_1426_; size_t v___x_1427_; lean_object* v___y_1428_; uint8_t v___y_1429_; 
v_buckets_1423_ = lean_ctor_get(v_model_1417_, 1);
v_nextVal_1424_ = lean_obj_once(&l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go_spec__0___redArg___closed__0, &l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go_spec__0___redArg___closed__0_once, _init_l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_pickUnusedValue_go_spec__0___redArg___closed__0);
v_used_1425_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned___closed__1, &l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned___closed__1);
v_sz_1426_ = lean_array_size(v_buckets_1423_);
v___x_1427_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__2(v_buckets_1423_, v_sz_1426_, v___x_1427_, v_used_1425_, v_a_1418_, v_a_1419_, v_a_1420_, v_a_1421_);
v___y_1428_ = _res.v0;
v___y_1429_ = _res.v1;
}
if (v___y_1429_ == 0)
{
lean_object* v_toGoalState_1430_; lean_object* v_exprs_1431_; lean_object* v___x_1432_; lean_object* v___x_1433_; lean_object* v___y_1434_; uint8_t v___y_1435_; 
v_toGoalState_1430_ = lean_ctor_get(v_goal_1415_, 0);
v_exprs_1431_ = lean_ctor_get(v_toGoalState_1430_, 2);
lean_inc_ref(v_exprs_1431_);
v___x_1432_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1432_, 0, v___y_1428_);
lean_ctor_set(v___x_1432_, 1, v_model_1417_);
v___x_1433_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1433_, 0, v_nextVal_1424_);
lean_ctor_set(v___x_1433_, 1, v___x_1432_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__3(v_goal_1415_, v_isTarget_1416_, v_exprs_1431_, v___x_1433_, v_a_1418_, v_a_1419_, v_a_1420_, v_a_1421_);
v___y_1434_ = _res.v0;
v___y_1435_ = _res.v1;
}
lean_dec_ref(v_exprs_1431_);
if (v___y_1435_ == 0)
{
lean_object* v_snd_1436_; lean_object* v_snd_1437_; uint8_t v_tag_1438_; 
v_snd_1436_ = lean_ctor_get(v___y_1434_, 1);
lean_inc(v_snd_1436_);
lean_dec(v___y_1434_);
v_snd_1437_ = lean_ctor_get(v_snd_1436_, 1);
lean_inc(v_snd_1437_);
lean_dec(v_snd_1436_);
v_tag_1438_ = 0;
struct lean_results_1 _res = {v_snd_1437_, v_tag_1438_};
return _res;
}
else
{
uint8_t v_tag_1439_; 
v_tag_1439_ = 1;
struct lean_results_1 _res = {v___y_1434_, v_tag_1439_};
return _res;
}
}
else
{
uint8_t v_tag_1440_; 
lean_dec_ref(v_model_1417_);
lean_dec_ref(v_isTarget_1416_);
lean_dec_ref(v_goal_1415_);
v_tag_1440_ = 1;
struct lean_results_1 _res = {v___y_1428_, v_tag_1440_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned___boxed(lean_object* v_goal_1441_, lean_object* v_isTarget_1442_, lean_object* v_model_1443_, lean_object* v_a_1444_, lean_object* v_a_1445_, lean_object* v_a_1446_, lean_object* v_a_1447_, lean_object* v_a_1448_){
_start:
{
lean_object* v_res_1449_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned(v_goal_1441_, v_isTarget_1442_, v_model_1443_, v_a_1444_, v_a_1445_, v_a_1446_, v_a_1447_);
v_res_1449_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1449_, 0, _res.v0);
}
lean_dec(v_a_1447_);
lean_dec_ref(v_a_1446_);
lean_dec(v_a_1445_);
lean_dec_ref(v_a_1444_);
return v_res_1449_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__0(lean_object* v_00_u03b2_1450_, lean_object* v_m_1451_, lean_object* v_a_1452_, lean_object* v_b_1453_){
_start:
{
lean_object* v___x_1454_; 
v___x_1454_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__0___redArg(v_m_1451_, v_a_1452_, v_b_1453_);
return v___x_1454_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__1(lean_object* v_a_1455_, lean_object* v_a_1456_, lean_object* v___y_1457_, lean_object* v___y_1458_, lean_object* v___y_1459_, lean_object* v___y_1460_){
_start:
{
return l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__1___redArg(v_a_1455_, v_a_1456_);
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__1___boxed(lean_object* v_a_1464_, lean_object* v_a_1465_, lean_object* v___y_1466_, lean_object* v___y_1467_, lean_object* v___y_1468_, lean_object* v___y_1469_, lean_object* v___y_1470_){
_start:
{
lean_object* v_res_1471_; 
{
struct lean_results_1 _res = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__1(v_a_1464_, v_a_1465_, v___y_1466_, v___y_1467_, v___y_1468_, v___y_1469_);
v_res_1471_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1471_, 0, _res.v0);
}
lean_dec(v___y_1469_);
lean_dec_ref(v___y_1468_);
lean_dec(v___y_1467_);
lean_dec_ref(v___y_1466_);
return v_res_1471_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__0_spec__0(lean_object* v_00_u03b2_1472_, lean_object* v_data_1473_){
_start:
{
lean_object* v___x_1474_; 
v___x_1474_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__0_spec__0___redArg(v_data_1473_);
return v___x_1474_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1475_, lean_object* v_i_1476_, lean_object* v_source_1477_, lean_object* v_target_1478_){
_start:
{
lean_object* v___x_1479_; 
v___x_1479_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__0_spec__0_spec__1___redArg(v_i_1476_, v_source_1477_, v_target_1478_);
return v___x_1479_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__0_spec__0_spec__1_spec__5(lean_object* v_00_u03b2_1480_, lean_object* v_x_1481_, lean_object* v_x_1482_){
_start:
{
lean_object* v___x_1483_; 
v___x_1483_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned_spec__0_spec__0_spec__1_spec__5___redArg(v_x_1481_, v_x_1482_);
return v___x_1483_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_sortModel___lam__0(lean_object* v_goal_1484_, lean_object* v_x_1485_, lean_object* v_x_1486_){
_start:
{
lean_object* v_fst_1487_; lean_object* v_fst_1488_; lean_object* v_g_u2081_1489_; lean_object* v_g_u2082_1490_; uint8_t v___x_1491_; 
v_fst_1487_ = lean_ctor_get(v_x_1485_, 0);
v_fst_1488_ = lean_ctor_get(v_x_1486_, 0);
v_g_u2081_1489_ = l_Lean_Meta_Grind_Goal_getGeneration(v_goal_1484_, v_fst_1487_);
v_g_u2082_1490_ = l_Lean_Meta_Grind_Goal_getGeneration(v_goal_1484_, v_fst_1488_);
v___x_1491_ = lean_nat_dec_eq(v_g_u2081_1489_, v_g_u2082_1490_);
if (v___x_1491_ == 0)
{
uint8_t v___x_1492_; 
v___x_1492_ = lean_nat_dec_lt(v_g_u2081_1489_, v_g_u2082_1490_);
lean_dec(v_g_u2082_1490_);
lean_dec(v_g_u2081_1489_);
return v___x_1492_;
}
else
{
uint8_t v___x_1493_; 
lean_dec(v_g_u2082_1490_);
lean_dec(v_g_u2081_1489_);
v___x_1493_ = lean_expr_lt(v_fst_1487_, v_fst_1488_);
return v___x_1493_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_sortModel___lam__0___boxed(lean_object* v_goal_1494_, lean_object* v_x_1495_, lean_object* v_x_1496_){
_start:
{
uint8_t v_res_1497_; lean_object* v_r_1498_; 
v_res_1497_ = l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_sortModel___lam__0(v_goal_1494_, v_x_1495_, v_x_1496_);
lean_dec_ref(v_x_1496_);
lean_dec_ref(v_x_1495_);
lean_dec_ref(v_goal_1494_);
v_r_1498_ = lean_box(v_res_1497_);
return v_r_1498_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_sortModel_spec__0___redArg(lean_object* v_goal_1499_, lean_object* v_as_1500_, size_t v_lo_1501_, size_t v_hi_1502_, size_t v_i_1503_, size_t v_k_1504_){
_start:
{
uint8_t v___x_1505_; 
v___x_1505_ = lean_usize_dec_lt(v_k_1504_, v_hi_1502_);
if (v___x_1505_ == 0)
{
uint8_t v___x_1506_; 
v___x_1506_ = lean_usize_dec_eq(v_lo_1501_, v_hi_1502_);
if (v___x_1506_ == 0)
{
lean_object* v_as_1507_; uint8_t v___x_1508_; 
v_as_1507_ = lean_array_uswap(v_as_1500_, v_i_1503_, v_hi_1502_);
v___x_1508_ = lean_usize_dec_le(v_hi_1502_, v_i_1503_);
if (v___x_1508_ == 0)
{
lean_object* v___x_1509_; size_t v___x_1510_; size_t v___x_1511_; 
v___x_1509_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_sortModel_spec__0___redArg(v_goal_1499_, v_as_1507_, v_lo_1501_, v_i_1503_, v_lo_1501_, v_lo_1501_);
v___x_1510_ = ((size_t)1ULL);
v___x_1511_ = lean_usize_add(v_i_1503_, v___x_1510_);
v_as_1500_ = v___x_1509_;
v_lo_1501_ = v___x_1511_;
v_i_1503_ = v___x_1511_;
v_k_1504_ = v___x_1511_;
goto _start;
}
else
{
return v_as_1507_;
}
}
else
{
return v_as_1500_;
}
}
else
{
lean_object* v___y_1514_; uint8_t v___x_1526_; 
v___x_1526_ = lean_usize_dec_eq(v_k_1504_, v_lo_1501_);
if (v___x_1526_ == 0)
{
v___y_1514_ = v_as_1500_;
goto v___jp_1513_;
}
else
{
size_t v___x_1527_; size_t v___x_1528_; size_t v___x_1529_; size_t v_mid_1530_; lean_object* v___y_1532_; lean_object* v___y_1538_; lean_object* v___x_1543_; lean_object* v___x_1544_; uint8_t v___x_1545_; 
v___x_1527_ = lean_usize_sub(v_hi_1502_, v_lo_1501_);
v___x_1528_ = ((size_t)1ULL);
v___x_1529_ = lean_usize_shift_right(v___x_1527_, v___x_1528_);
v_mid_1530_ = lean_usize_add(v_lo_1501_, v___x_1529_);
v___x_1543_ = lean_array_uget_borrowed(v_as_1500_, v_mid_1530_);
v___x_1544_ = lean_array_uget_borrowed(v_as_1500_, v_lo_1501_);
v___x_1545_ = l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_sortModel___lam__0(v_goal_1499_, v___x_1543_, v___x_1544_);
if (v___x_1545_ == 0)
{
v___y_1538_ = v_as_1500_;
goto v___jp_1537_;
}
else
{
lean_object* v___x_1546_; 
v___x_1546_ = lean_array_uswap(v_as_1500_, v_lo_1501_, v_mid_1530_);
v___y_1538_ = v___x_1546_;
goto v___jp_1537_;
}
v___jp_1531_:
{
lean_object* v___x_1533_; lean_object* v___x_1534_; uint8_t v___x_1535_; 
v___x_1533_ = lean_array_uget_borrowed(v___y_1532_, v_mid_1530_);
v___x_1534_ = lean_array_uget_borrowed(v___y_1532_, v_hi_1502_);
v___x_1535_ = l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_sortModel___lam__0(v_goal_1499_, v___x_1533_, v___x_1534_);
if (v___x_1535_ == 0)
{
v___y_1514_ = v___y_1532_;
goto v___jp_1513_;
}
else
{
lean_object* v___x_1536_; 
v___x_1536_ = lean_array_uswap(v___y_1532_, v_mid_1530_, v_hi_1502_);
v___y_1514_ = v___x_1536_;
goto v___jp_1513_;
}
}
v___jp_1537_:
{
lean_object* v___x_1539_; lean_object* v___x_1540_; uint8_t v___x_1541_; 
v___x_1539_ = lean_array_uget_borrowed(v___y_1538_, v_hi_1502_);
v___x_1540_ = lean_array_uget_borrowed(v___y_1538_, v_lo_1501_);
v___x_1541_ = l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_sortModel___lam__0(v_goal_1499_, v___x_1539_, v___x_1540_);
if (v___x_1541_ == 0)
{
v___y_1532_ = v___y_1538_;
goto v___jp_1531_;
}
else
{
lean_object* v___x_1542_; 
v___x_1542_ = lean_array_uswap(v___y_1538_, v_lo_1501_, v_hi_1502_);
v___y_1532_ = v___x_1542_;
goto v___jp_1531_;
}
}
}
v___jp_1513_:
{
lean_object* v___x_1515_; lean_object* v___x_1516_; uint8_t v___x_1517_; 
v___x_1515_ = lean_array_uget_borrowed(v___y_1514_, v_k_1504_);
v___x_1516_ = lean_array_uget_borrowed(v___y_1514_, v_hi_1502_);
v___x_1517_ = l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_sortModel___lam__0(v_goal_1499_, v___x_1515_, v___x_1516_);
if (v___x_1517_ == 0)
{
size_t v___x_1518_; size_t v___x_1519_; 
v___x_1518_ = ((size_t)1ULL);
v___x_1519_ = lean_usize_add(v_k_1504_, v___x_1518_);
v_as_1500_ = v___y_1514_;
v_k_1504_ = v___x_1519_;
goto _start;
}
else
{
lean_object* v___x_1521_; size_t v___x_1522_; size_t v___x_1523_; size_t v___x_1524_; 
v___x_1521_ = lean_array_uswap(v___y_1514_, v_i_1503_, v_k_1504_);
v___x_1522_ = ((size_t)1ULL);
v___x_1523_ = lean_usize_add(v_i_1503_, v___x_1522_);
v___x_1524_ = lean_usize_add(v_k_1504_, v___x_1522_);
v_as_1500_ = v___x_1521_;
v_i_1503_ = v___x_1523_;
v_k_1504_ = v___x_1524_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_sortModel_spec__0___redArg___boxed(lean_object* v_goal_1547_, lean_object* v_as_1548_, lean_object* v_lo_1549_, lean_object* v_hi_1550_, lean_object* v_i_1551_, lean_object* v_k_1552_){
_start:
{
size_t v_lo_boxed_1553_; size_t v_hi_boxed_1554_; size_t v_i_boxed_1555_; size_t v_k_boxed_1556_; lean_object* v_res_1557_; 
v_lo_boxed_1553_ = lean_unbox_usize(v_lo_1549_);
lean_dec(v_lo_1549_);
v_hi_boxed_1554_ = lean_unbox_usize(v_hi_1550_);
lean_dec(v_hi_1550_);
v_i_boxed_1555_ = lean_unbox_usize(v_i_1551_);
lean_dec(v_i_1551_);
v_k_boxed_1556_ = lean_unbox_usize(v_k_1552_);
lean_dec(v_k_1552_);
v_res_1557_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_sortModel_spec__0___redArg(v_goal_1547_, v_as_1548_, v_lo_boxed_1553_, v_hi_boxed_1554_, v_i_boxed_1555_, v_k_boxed_1556_);
lean_dec_ref(v_goal_1547_);
return v_res_1557_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_sortModel(lean_object* v_goal_1558_, lean_object* v_m_1559_){
_start:
{
lean_object* v___x_1560_; lean_object* v___x_1561_; uint8_t v___x_1562_; 
v___x_1560_ = lean_array_get_size(v_m_1559_);
v___x_1561_ = lean_unsigned_to_nat(0u);
v___x_1562_ = lean_nat_dec_eq(v___x_1560_, v___x_1561_);
if (v___x_1562_ == 0)
{
lean_object* v___f_1563_; lean_object* v___y_1565_; lean_object* v___y_1566_; lean_object* v___x_1574_; lean_object* v___x_1575_; lean_object* v___y_1577_; uint8_t v___x_1579_; 
lean_inc_ref(v_goal_1558_);
v___f_1563_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_sortModel___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1563_, 0, v_goal_1558_);
v___x_1574_ = lean_unsigned_to_nat(1u);
v___x_1575_ = lean_nat_sub(v___x_1560_, v___x_1574_);
v___x_1579_ = lean_nat_dec_le(v___x_1561_, v___x_1575_);
if (v___x_1579_ == 0)
{
lean_inc(v___x_1575_);
v___y_1577_ = v___x_1575_;
goto v___jp_1576_;
}
else
{
v___y_1577_ = v___x_1561_;
goto v___jp_1576_;
}
v___jp_1564_:
{
size_t v___x_1567_; lean_object* v___x_1568_; uint8_t v___x_1569_; 
v___x_1567_ = lean_usize_of_nat(v___x_1560_);
v___x_1568_ = lean_usize_to_nat(v___x_1567_);
v___x_1569_ = lean_nat_dec_eq(v___x_1568_, v___x_1560_);
lean_dec(v___x_1568_);
if (v___x_1569_ == 0)
{
lean_object* v___x_1570_; 
lean_dec_ref(v_goal_1558_);
v___x_1570_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_1563_, v___x_1560_, v_m_1559_, v___y_1565_, v___y_1566_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_1566_);
return v___x_1570_;
}
else
{
size_t v_lo_1571_; size_t v_hi_1572_; lean_object* v___x_1573_; 
lean_dec_ref(v___f_1563_);
v_lo_1571_ = lean_usize_of_nat(v___y_1565_);
lean_dec(v___y_1565_);
v_hi_1572_ = lean_usize_of_nat(v___y_1566_);
lean_dec(v___y_1566_);
v___x_1573_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_sortModel_spec__0___redArg(v_goal_1558_, v_m_1559_, v_lo_1571_, v_hi_1572_, v_lo_1571_, v_lo_1571_);
lean_dec_ref(v_goal_1558_);
return v___x_1573_;
}
}
v___jp_1576_:
{
uint8_t v___x_1578_; 
v___x_1578_ = lean_nat_dec_le(v___y_1577_, v___x_1575_);
if (v___x_1578_ == 0)
{
lean_dec(v___x_1575_);
lean_inc(v___y_1577_);
v___y_1565_ = v___y_1577_;
v___y_1566_ = v___y_1577_;
goto v___jp_1564_;
}
else
{
v___y_1565_ = v___y_1577_;
v___y_1566_ = v___x_1575_;
goto v___jp_1564_;
}
}
}
else
{
lean_dec_ref(v_goal_1558_);
return v_m_1559_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_sortModel_spec__0(lean_object* v_goal_1580_, lean_object* v_n_1581_, lean_object* v_as_1582_, size_t v_lo_1583_, size_t v_hi_1584_, size_t v_i_1585_, size_t v_k_1586_, lean_object* v_hli_1587_, lean_object* v_hik_1588_, lean_object* v_hkh_1589_, lean_object* v_hhn_1590_){
_start:
{
lean_object* v___x_1591_; 
v___x_1591_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_sortModel_spec__0___redArg(v_goal_1580_, v_as_1582_, v_lo_1583_, v_hi_1584_, v_i_1585_, v_k_1586_);
return v___x_1591_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_sortModel_spec__0___boxed(lean_object* v_goal_1592_, lean_object* v_n_1593_, lean_object* v_as_1594_, lean_object* v_lo_1595_, lean_object* v_hi_1596_, lean_object* v_i_1597_, lean_object* v_k_1598_, lean_object* v_hli_1599_, lean_object* v_hik_1600_, lean_object* v_hkh_1601_, lean_object* v_hhn_1602_){
_start:
{
size_t v_lo_boxed_1603_; size_t v_hi_boxed_1604_; size_t v_i_boxed_1605_; size_t v_k_boxed_1606_; lean_object* v_res_1607_; 
v_lo_boxed_1603_ = lean_unbox_usize(v_lo_1595_);
lean_dec(v_lo_1595_);
v_hi_boxed_1604_ = lean_unbox_usize(v_hi_1596_);
lean_dec(v_hi_1596_);
v_i_boxed_1605_ = lean_unbox_usize(v_i_1597_);
lean_dec(v_i_1597_);
v_k_boxed_1606_ = lean_unbox_usize(v_k_1598_);
lean_dec(v_k_1598_);
v_res_1607_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_sortModel_spec__0(v_goal_1592_, v_n_1593_, v_as_1594_, v_lo_boxed_1603_, v_hi_boxed_1604_, v_i_boxed_1605_, v_k_boxed_1606_, v_hli_1599_, v_hik_1600_, v_hkh_1601_, v_hhn_1602_);
lean_dec(v_n_1593_);
lean_dec_ref(v_goal_1592_);
return v_res_1607_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Meta_Grind_Arith_finalizeModel_spec__0___redArg(lean_object* v_a_1608_, lean_object* v_a_1609_){
_start:
{
if (!lean_is_scalar(v_a_1608_))
{
lean_object* v_key_1613_; lean_object* v_value_1614_; lean_object* v_tail_1615_; uint8_t v___x_1616_; 
v_key_1613_ = lean_ctor_get(v_a_1608_, 0);
v_value_1614_ = lean_ctor_get(v_a_1608_, 1);
v_tail_1615_ = lean_ctor_get(v_a_1608_, 2);
v___x_1616_ = l_Lean_Meta_Grind_Arith_isInterpretedTerm(v_key_1613_);
if (v___x_1616_ == 0)
{
lean_object* v___x_1617_; lean_object* v___x_1618_; 
lean_inc(v_value_1614_);
lean_inc(v_key_1613_);
v___x_1617_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1617_, 0, v_key_1613_);
lean_ctor_set(v___x_1617_, 1, v_value_1614_);
v___x_1618_ = lean_array_push(v_a_1609_, v___x_1617_);
v_a_1608_ = v_tail_1615_;
v_a_1609_ = v___x_1618_;
goto _start;
}
else
{
v_a_1608_ = v_tail_1615_;
goto _start;
}
}
else
{
lean_object* v___x_1611_; uint8_t v_tag_1612_; 
v___x_1611_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1611_, 0, v_a_1609_);
v_tag_1612_ = 0;
struct lean_results_1 _res = {v___x_1611_, v_tag_1612_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Meta_Grind_Arith_finalizeModel_spec__0___redArg___boxed(lean_object* v_a_1623_, lean_object* v_a_1624_, lean_object* v___y_1625_){
_start:
{
lean_object* v_res_1626_; 
{
struct lean_results_1 _res = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Meta_Grind_Arith_finalizeModel_spec__0___redArg(v_a_1623_, v_a_1624_);
v_res_1626_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1626_, 0, _res.v0);
}
lean_dec(v_a_1623_);
return v_res_1626_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_finalizeModel_spec__1(lean_object* v_as_1627_, size_t v_sz_1628_, size_t v_i_1629_, lean_object* v_b_1630_, lean_object* v___y_1631_, lean_object* v___y_1632_, lean_object* v___y_1633_, lean_object* v___y_1634_){
_start:
{
uint8_t v___x_1636_; 
v___x_1636_ = lean_usize_dec_lt(v_i_1629_, v_sz_1628_);
if (v___x_1636_ == 0)
{
uint8_t v_tag_1637_; 
v_tag_1637_ = 0;
struct lean_results_1 _res = {v_b_1630_, v_tag_1637_};
return _res;
}
else
{
lean_object* v_a_1638_; lean_object* v___y_1639_; uint8_t v___y_1640_; 
v_a_1638_ = lean_array_uget_borrowed(v_as_1627_, v_i_1629_);
{
struct lean_results_1 _res = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Meta_Grind_Arith_finalizeModel_spec__0___redArg(v_a_1638_, v_b_1630_);
v___y_1639_ = _res.v0;
v___y_1640_ = _res.v1;
}
if (v___y_1640_ == 0)
{
if (lean_obj_tag(v___y_1639_) == 0)
{
lean_object* v_a_1641_; uint8_t v_tag_1642_; 
v_a_1641_ = lean_ctor_get(v___y_1639_, 0);
lean_inc(v_a_1641_);
lean_dec_ref_known(v___y_1639_, 1);
v_tag_1642_ = 0;
struct lean_results_1 _res = {v_a_1641_, v_tag_1642_};
return _res;
}
else
{
lean_object* v_a_1643_; size_t v___x_1644_; size_t v___x_1645_; 
v_a_1643_ = lean_ctor_get(v___y_1639_, 0);
lean_inc(v_a_1643_);
lean_dec_ref_known(v___y_1639_, 1);
v___x_1644_ = ((size_t)1ULL);
v___x_1645_ = lean_usize_add(v_i_1629_, v___x_1644_);
v_i_1629_ = v___x_1645_;
v_b_1630_ = v_a_1643_;
goto _start;
}
}
else
{
uint8_t v_tag_1648_; 
v_tag_1648_ = 1;
struct lean_results_1 _res = {v___y_1639_, v_tag_1648_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_finalizeModel_spec__1___boxed(lean_object* v_as_1649_, lean_object* v_sz_1650_, lean_object* v_i_1651_, lean_object* v_b_1652_, lean_object* v___y_1653_, lean_object* v___y_1654_, lean_object* v___y_1655_, lean_object* v___y_1656_, lean_object* v___y_1657_){
_start:
{
size_t v_sz_boxed_1658_; size_t v_i_boxed_1659_; lean_object* v_res_1660_; 
v_sz_boxed_1658_ = lean_unbox_usize(v_sz_1650_);
lean_dec(v_sz_1650_);
v_i_boxed_1659_ = lean_unbox_usize(v_i_1651_);
lean_dec(v_i_1651_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_finalizeModel_spec__1(v_as_1649_, v_sz_boxed_1658_, v_i_boxed_1659_, v_b_1652_, v___y_1653_, v___y_1654_, v___y_1655_, v___y_1656_);
v_res_1660_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1660_, 0, _res.v0);
}
lean_dec(v___y_1656_);
lean_dec_ref(v___y_1655_);
lean_dec(v___y_1654_);
lean_dec_ref(v___y_1653_);
lean_dec_ref(v_as_1649_);
return v_res_1660_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_finalizeModel(lean_object* v_goal_1663_, lean_object* v_isTarget_1664_, lean_object* v_model_1665_, lean_object* v_a_1666_, lean_object* v_a_1667_, lean_object* v_a_1668_, lean_object* v_a_1669_){
_start:
{
lean_object* v___y_1671_; uint8_t v___y_1672_; 
lean_inc_ref(v_goal_1663_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_assignUnassigned(v_goal_1663_, v_isTarget_1664_, v_model_1665_, v_a_1666_, v_a_1667_, v_a_1668_, v_a_1669_);
v___y_1671_ = _res.v0;
v___y_1672_ = _res.v1;
}
if (v___y_1672_ == 0)
{
lean_object* v_buckets_1673_; lean_object* v___x_1674_; size_t v_sz_1675_; size_t v___x_1676_; lean_object* v___y_1677_; uint8_t v___y_1678_; 
v_buckets_1673_ = lean_ctor_get(v___y_1671_, 1);
lean_inc_ref(v_buckets_1673_);
lean_dec(v___y_1671_);
v___x_1674_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_finalizeModel___closed__0));
v_sz_1675_ = lean_array_size(v_buckets_1673_);
v___x_1676_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_finalizeModel_spec__1(v_buckets_1673_, v_sz_1675_, v___x_1676_, v___x_1674_, v_a_1666_, v_a_1667_, v_a_1668_, v_a_1669_);
v___y_1677_ = _res.v0;
v___y_1678_ = _res.v1;
}
lean_dec_ref(v_buckets_1673_);
if (v___y_1678_ == 0)
{
lean_object* v___x_1679_; uint8_t v_tag_1680_; 
v___x_1679_ = l___private_Lean_Meta_Tactic_Grind_Arith_ModelUtil_0__Lean_Meta_Grind_Arith_sortModel(v_goal_1663_, v___y_1677_);
v_tag_1680_ = 0;
struct lean_results_1 _res = {v___x_1679_, v_tag_1680_};
return _res;
}
else
{
lean_dec_ref(v_goal_1663_);
struct lean_results_1 _res = {v___y_1677_, v___y_1678_};
return _res;
}
}
else
{
uint8_t v_tag_1681_; 
lean_dec_ref(v_goal_1663_);
v_tag_1681_ = 1;
struct lean_results_1 _res = {v___y_1671_, v_tag_1681_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_finalizeModel___boxed(lean_object* v_goal_1682_, lean_object* v_isTarget_1683_, lean_object* v_model_1684_, lean_object* v_a_1685_, lean_object* v_a_1686_, lean_object* v_a_1687_, lean_object* v_a_1688_, lean_object* v_a_1689_){
_start:
{
lean_object* v_res_1690_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_finalizeModel(v_goal_1682_, v_isTarget_1683_, v_model_1684_, v_a_1685_, v_a_1686_, v_a_1687_, v_a_1688_);
v_res_1690_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1690_, 0, _res.v0);
}
lean_dec(v_a_1688_);
lean_dec_ref(v_a_1687_);
lean_dec(v_a_1686_);
lean_dec_ref(v_a_1685_);
return v_res_1690_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Meta_Grind_Arith_finalizeModel_spec__0(lean_object* v_a_1691_, lean_object* v_a_1692_, lean_object* v___y_1693_, lean_object* v___y_1694_, lean_object* v___y_1695_, lean_object* v___y_1696_){
_start:
{
return l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Meta_Grind_Arith_finalizeModel_spec__0___redArg(v_a_1691_, v_a_1692_);
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Meta_Grind_Arith_finalizeModel_spec__0___boxed(lean_object* v_a_1700_, lean_object* v_a_1701_, lean_object* v___y_1702_, lean_object* v___y_1703_, lean_object* v___y_1704_, lean_object* v___y_1705_, lean_object* v___y_1706_){
_start:
{
lean_object* v_res_1707_; 
{
struct lean_results_1 _res = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Meta_Grind_Arith_finalizeModel_spec__0(v_a_1700_, v_a_1701_, v___y_1702_, v___y_1703_, v___y_1704_, v___y_1705_);
v_res_1707_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1707_, 0, _res.v0);
}
lean_dec(v___y_1705_);
lean_dec_ref(v___y_1704_);
lean_dec(v___y_1703_);
lean_dec_ref(v___y_1702_);
lean_dec(v_a_1700_);
return v_res_1707_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_traceModel_spec__0_spec__0(lean_object* v_msgData_1708_, lean_object* v___y_1709_, lean_object* v___y_1710_, lean_object* v___y_1711_, lean_object* v___y_1712_){
_start:
{
lean_object* v___x_1714_; lean_object* v_env_1715_; uint8_t v___x_1716_; lean_object* v_env_1717_; lean_object* v___x_1718_; lean_object* v_toCold_1719_; lean_object* v_mctx_1720_; lean_object* v_lctx_1721_; lean_object* v_options_1722_; lean_object* v___x_1723_; lean_object* v___x_1724_; uint8_t v_tag_1725_; 
v___x_1714_ = lean_st_ref_get(v___y_1712_);
v_env_1715_ = lean_ctor_get(v___x_1714_, 0);
lean_inc_ref(v_env_1715_);
lean_dec(v___x_1714_);
v___x_1716_ = 0;
v_env_1717_ = l_Lean_Environment_setRecordingDeps(v_env_1715_, v___x_1716_);
v___x_1718_ = lean_st_ref_get(v___y_1710_);
v_toCold_1719_ = lean_ctor_get(v___y_1711_, 0);
v_mctx_1720_ = lean_ctor_get(v___x_1718_, 0);
lean_inc_ref(v_mctx_1720_);
lean_dec(v___x_1718_);
v_lctx_1721_ = lean_ctor_get(v___y_1709_, 2);
v_options_1722_ = lean_ctor_get(v_toCold_1719_, 2);
lean_inc_ref(v_options_1722_);
lean_inc_ref(v_lctx_1721_);
v___x_1723_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1723_, 0, v_env_1717_);
lean_ctor_set(v___x_1723_, 1, v_mctx_1720_);
lean_ctor_set(v___x_1723_, 2, v_lctx_1721_);
lean_ctor_set(v___x_1723_, 3, v_options_1722_);
v___x_1724_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1724_, 0, v___x_1723_);
lean_ctor_set(v___x_1724_, 1, v_msgData_1708_);
v_tag_1725_ = 0;
struct lean_results_1 _res = {v___x_1724_, v_tag_1725_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_traceModel_spec__0_spec__0___boxed(lean_object* v_msgData_1726_, lean_object* v___y_1727_, lean_object* v___y_1728_, lean_object* v___y_1729_, lean_object* v___y_1730_, lean_object* v___y_1731_){
_start:
{
lean_object* v_res_1732_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_traceModel_spec__0_spec__0(v_msgData_1726_, v___y_1727_, v___y_1728_, v___y_1729_, v___y_1730_);
v_res_1732_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1732_, 0, _res.v0);
}
lean_dec(v___y_1730_);
lean_dec_ref(v___y_1729_);
lean_dec(v___y_1728_);
lean_dec_ref(v___y_1727_);
return v_res_1732_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_traceModel_spec__0(lean_object* v_cls_1736_, lean_object* v_msg_1737_, lean_object* v___y_1738_, lean_object* v___y_1739_, lean_object* v___y_1740_, lean_object* v___y_1741_){
_start:
{
lean_object* v_ref_1743_; lean_object* v___y_1744_; uint8_t v___y_1745_; lean_object* v___x_1746_; lean_object* v_traceState_1747_; lean_object* v_env_1748_; lean_object* v_nextMacroScope_1749_; lean_object* v_ngen_1750_; lean_object* v_auxDeclNGen_1751_; lean_object* v_cache_1752_; lean_object* v_recordedDeps_1753_; lean_object* v_messages_1754_; lean_object* v_infoState_1755_; lean_object* v_snapshotTasks_1756_; lean_object* v___x_1758_; uint8_t v_isShared_1759_; uint8_t v_isSharedCheck_1784_; 
v_ref_1743_ = lean_ctor_get(v___y_1740_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_traceModel_spec__0_spec__0(v_msg_1737_, v___y_1738_, v___y_1739_, v___y_1740_, v___y_1741_);
v___y_1744_ = _res.v0;
v___y_1745_ = _res.v1;
}
v___x_1746_ = lean_st_ref_take(v___y_1741_);
v_traceState_1747_ = lean_ctor_get(v___x_1746_, 4);
v_env_1748_ = lean_ctor_get(v___x_1746_, 0);
v_nextMacroScope_1749_ = lean_ctor_get(v___x_1746_, 1);
v_ngen_1750_ = lean_ctor_get(v___x_1746_, 2);
v_auxDeclNGen_1751_ = lean_ctor_get(v___x_1746_, 3);
v_cache_1752_ = lean_ctor_get(v___x_1746_, 5);
v_recordedDeps_1753_ = lean_ctor_get(v___x_1746_, 6);
v_messages_1754_ = lean_ctor_get(v___x_1746_, 7);
v_infoState_1755_ = lean_ctor_get(v___x_1746_, 8);
v_snapshotTasks_1756_ = lean_ctor_get(v___x_1746_, 9);
v_isSharedCheck_1784_ = !lean_is_exclusive(v___x_1746_);
if (v_isSharedCheck_1784_ == 0)
{
v___x_1758_ = v___x_1746_;
v_isShared_1759_ = v_isSharedCheck_1784_;
goto v_resetjp_1757_;
}
else
{
lean_inc(v_snapshotTasks_1756_);
lean_inc(v_infoState_1755_);
lean_inc(v_messages_1754_);
lean_inc(v_recordedDeps_1753_);
lean_inc(v_cache_1752_);
lean_inc(v_traceState_1747_);
lean_inc(v_auxDeclNGen_1751_);
lean_inc(v_ngen_1750_);
lean_inc(v_nextMacroScope_1749_);
lean_inc(v_env_1748_);
lean_dec(v___x_1746_);
v___x_1758_ = lean_box(0);
v_isShared_1759_ = v_isSharedCheck_1784_;
goto v_resetjp_1757_;
}
v_resetjp_1757_:
{
uint64_t v_tid_1760_; lean_object* v_traces_1761_; lean_object* v___x_1763_; uint8_t v_isShared_1764_; uint8_t v_isSharedCheck_1783_; 
v_tid_1760_ = lean_ctor_get_uint64(v_traceState_1747_, sizeof(void*)*1);
v_traces_1761_ = lean_ctor_get(v_traceState_1747_, 0);
v_isSharedCheck_1783_ = !lean_is_exclusive(v_traceState_1747_);
if (v_isSharedCheck_1783_ == 0)
{
v___x_1763_ = v_traceState_1747_;
v_isShared_1764_ = v_isSharedCheck_1783_;
goto v_resetjp_1762_;
}
else
{
lean_inc(v_traces_1761_);
lean_dec(v_traceState_1747_);
v___x_1763_ = lean_box(0);
v_isShared_1764_ = v_isSharedCheck_1783_;
goto v_resetjp_1762_;
}
v_resetjp_1762_:
{
lean_object* v___x_1765_; lean_object* v___x_1766_; double v___x_1767_; uint8_t v___x_1768_; lean_object* v___x_1769_; lean_object* v___x_1770_; lean_object* v___x_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; lean_object* v___x_1774_; lean_object* v___x_1776_; 
v___x_1765_ = lean_box(0);
v___x_1766_ = lean_box(0);
v___x_1767_ = lean_float_of_bits(0ULL);
v___x_1768_ = 0;
v___x_1769_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_traceModel_spec__0___closed__0));
v___x_1770_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1770_, 0, v_cls_1736_);
lean_ctor_set(v___x_1770_, 1, v___x_1766_);
lean_ctor_set(v___x_1770_, 2, v___x_1769_);
lean_ctor_set_float(v___x_1770_, sizeof(void*)*3, v___x_1767_);
lean_ctor_set_float(v___x_1770_, sizeof(void*)*3 + 8, v___x_1767_);
lean_ctor_set_uint8(v___x_1770_, sizeof(void*)*3 + 16, v___x_1768_);
v___x_1771_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_traceModel_spec__0___closed__1));
v___x_1772_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1772_, 0, v___x_1770_);
lean_ctor_set(v___x_1772_, 1, v___y_1744_);
lean_ctor_set(v___x_1772_, 2, v___x_1771_);
lean_inc(v_ref_1743_);
v___x_1773_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1773_, 0, v_ref_1743_);
lean_ctor_set(v___x_1773_, 1, v___x_1772_);
v___x_1774_ = l_Lean_PersistentArray_push___redArg(v_traces_1761_, v___x_1773_);
if (v_isShared_1764_ == 0)
{
lean_ctor_set(v___x_1763_, 0, v___x_1774_);
v___x_1776_ = v___x_1763_;
goto v_reusejp_1775_;
}
else
{
lean_object* v_reuseFailAlloc_1782_; 
v_reuseFailAlloc_1782_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1782_, 0, v___x_1774_);
lean_ctor_set_uint64(v_reuseFailAlloc_1782_, sizeof(void*)*1, v_tid_1760_);
v___x_1776_ = v_reuseFailAlloc_1782_;
goto v_reusejp_1775_;
}
v_reusejp_1775_:
{
lean_object* v___x_1778_; 
if (v_isShared_1759_ == 0)
{
lean_ctor_set(v___x_1758_, 4, v___x_1776_);
v___x_1778_ = v___x_1758_;
goto v_reusejp_1777_;
}
else
{
lean_object* v_reuseFailAlloc_1781_; 
v_reuseFailAlloc_1781_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1781_, 0, v_env_1748_);
lean_ctor_set(v_reuseFailAlloc_1781_, 1, v_nextMacroScope_1749_);
lean_ctor_set(v_reuseFailAlloc_1781_, 2, v_ngen_1750_);
lean_ctor_set(v_reuseFailAlloc_1781_, 3, v_auxDeclNGen_1751_);
lean_ctor_set(v_reuseFailAlloc_1781_, 4, v___x_1776_);
lean_ctor_set(v_reuseFailAlloc_1781_, 5, v_cache_1752_);
lean_ctor_set(v_reuseFailAlloc_1781_, 6, v_recordedDeps_1753_);
lean_ctor_set(v_reuseFailAlloc_1781_, 7, v_messages_1754_);
lean_ctor_set(v_reuseFailAlloc_1781_, 8, v_infoState_1755_);
lean_ctor_set(v_reuseFailAlloc_1781_, 9, v_snapshotTasks_1756_);
v___x_1778_ = v_reuseFailAlloc_1781_;
goto v_reusejp_1777_;
}
v_reusejp_1777_:
{
lean_object* v___x_1779_; uint8_t v_tag_1780_; 
v___x_1779_ = lean_st_ref_put(v___y_1741_, v___x_1778_);
v_tag_1780_ = 0;
struct lean_results_1 _res = {v___x_1765_, v_tag_1780_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_traceModel_spec__0___boxed(lean_object* v_cls_1785_, lean_object* v_msg_1786_, lean_object* v___y_1787_, lean_object* v___y_1788_, lean_object* v___y_1789_, lean_object* v___y_1790_, lean_object* v___y_1791_){
_start:
{
lean_object* v_res_1792_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_traceModel_spec__0(v_cls_1785_, v_msg_1786_, v___y_1787_, v___y_1788_, v___y_1789_, v___y_1790_);
v_res_1792_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1792_, 0, _res.v0);
}
lean_dec(v___y_1790_);
lean_dec_ref(v___y_1789_);
lean_dec(v___y_1788_);
lean_dec_ref(v___y_1787_);
return v_res_1792_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_traceModel_spec__1___closed__1(void){
_start:
{
lean_object* v___x_1794_; lean_object* v___x_1795_; 
v___x_1794_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_traceModel_spec__1___closed__0));
v___x_1795_ = l_Lean_stringToMessageData(v___x_1794_);
return v___x_1795_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_traceModel_spec__1(lean_object* v_traceClass_1797_, lean_object* v_as_1798_, size_t v_sz_1799_, size_t v_i_1800_, lean_object* v_b_1801_, lean_object* v___y_1802_, lean_object* v___y_1803_, lean_object* v___y_1804_, lean_object* v___y_1805_){
_start:
{
uint8_t v___x_1807_; 
v___x_1807_ = lean_usize_dec_lt(v_i_1800_, v_sz_1799_);
if (v___x_1807_ == 0)
{
uint8_t v_tag_1808_; 
lean_dec(v_traceClass_1797_);
v_tag_1808_ = 0;
struct lean_results_1 _res = {v_b_1801_, v_tag_1808_};
return _res;
}
else
{
lean_object* v_a_1809_; lean_object* v_snd_1810_; lean_object* v_fst_1811_; lean_object* v___x_1813_; uint8_t v_isShared_1814_; uint8_t v_isSharedCheck_1848_; 
v_a_1809_ = lean_array_uget(v_as_1798_, v_i_1800_);
v_snd_1810_ = lean_ctor_get(v_a_1809_, 1);
v_fst_1811_ = lean_ctor_get(v_a_1809_, 0);
v_isSharedCheck_1848_ = !lean_is_exclusive(v_a_1809_);
if (v_isSharedCheck_1848_ == 0)
{
v___x_1813_ = v_a_1809_;
v_isShared_1814_ = v_isSharedCheck_1848_;
goto v_resetjp_1812_;
}
else
{
lean_inc(v_snd_1810_);
lean_inc(v_fst_1811_);
lean_dec(v_a_1809_);
v___x_1813_ = lean_box(0);
v_isShared_1814_ = v_isSharedCheck_1848_;
goto v_resetjp_1812_;
}
v_resetjp_1812_:
{
lean_object* v_num_1815_; lean_object* v_den_1816_; lean_object* v___x_1818_; uint8_t v_isShared_1819_; uint8_t v_isSharedCheck_1847_; 
v_num_1815_ = lean_ctor_get(v_snd_1810_, 0);
v_den_1816_ = lean_ctor_get(v_snd_1810_, 1);
v_isSharedCheck_1847_ = !lean_is_exclusive(v_snd_1810_);
if (v_isSharedCheck_1847_ == 0)
{
v___x_1818_ = v_snd_1810_;
v_isShared_1819_ = v_isSharedCheck_1847_;
goto v_resetjp_1817_;
}
else
{
lean_inc(v_den_1816_);
lean_inc(v_num_1815_);
lean_dec(v_snd_1810_);
v___x_1818_ = lean_box(0);
v_isShared_1819_ = v_isSharedCheck_1847_;
goto v_resetjp_1817_;
}
v_resetjp_1817_:
{
lean_object* v___x_1820_; lean_object* v___x_1821_; lean_object* v___x_1822_; lean_object* v___x_1824_; 
v___x_1820_ = lean_box(0);
v___x_1821_ = l_Lean_Meta_Grind_Arith_quoteIfArithTerm(v_fst_1811_);
v___x_1822_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_traceModel_spec__1___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_traceModel_spec__1___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_traceModel_spec__1___closed__1);
if (v_isShared_1819_ == 0)
{
lean_ctor_set_tag(v___x_1818_, 8);
lean_ctor_set(v___x_1818_, 1, v___x_1822_);
lean_ctor_set(v___x_1818_, 0, v___x_1821_);
v___x_1824_ = v___x_1818_;
goto v_reusejp_1823_;
}
else
{
lean_object* v_reuseFailAlloc_1846_; 
v_reuseFailAlloc_1846_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1846_, 0, v___x_1821_);
lean_ctor_set(v_reuseFailAlloc_1846_, 1, v___x_1822_);
v___x_1824_ = v_reuseFailAlloc_1846_;
goto v_reusejp_1823_;
}
v_reusejp_1823_:
{
lean_object* v___y_1826_; lean_object* v___x_1838_; uint8_t v___x_1839_; 
v___x_1838_ = lean_unsigned_to_nat(1u);
v___x_1839_ = lean_nat_dec_eq(v_den_1816_, v___x_1838_);
if (v___x_1839_ == 0)
{
lean_object* v___x_1840_; lean_object* v___x_1841_; lean_object* v___x_1842_; lean_object* v___x_1843_; lean_object* v___x_1844_; 
v___x_1840_ = l_Int_repr(v_num_1815_);
lean_dec(v_num_1815_);
v___x_1841_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_traceModel_spec__1___closed__2));
v___x_1842_ = lean_string_append(v___x_1840_, v___x_1841_);
v___x_1843_ = l_Nat_reprFast(v_den_1816_);
lean_dec(v_den_1816_);
v___x_1844_ = lean_string_append(v___x_1842_, v___x_1843_);
lean_dec_ref(v___x_1843_);
v___y_1826_ = v___x_1844_;
goto v___jp_1825_;
}
else
{
lean_object* v___x_1845_; 
lean_dec(v_den_1816_);
v___x_1845_ = l_Int_repr(v_num_1815_);
lean_dec(v_num_1815_);
v___y_1826_ = v___x_1845_;
goto v___jp_1825_;
}
v___jp_1825_:
{
lean_object* v___x_1827_; lean_object* v___x_1828_; lean_object* v___x_1830_; 
v___x_1827_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1827_, 0, v___y_1826_);
v___x_1828_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1828_, 0, v___x_1827_);
if (v_isShared_1814_ == 0)
{
lean_ctor_set_tag(v___x_1813_, 8);
lean_ctor_set(v___x_1813_, 1, v___x_1828_);
lean_ctor_set(v___x_1813_, 0, v___x_1824_);
v___x_1830_ = v___x_1813_;
goto v_reusejp_1829_;
}
else
{
lean_object* v_reuseFailAlloc_1837_; 
v_reuseFailAlloc_1837_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1837_, 0, v___x_1824_);
lean_ctor_set(v_reuseFailAlloc_1837_, 1, v___x_1828_);
v___x_1830_ = v_reuseFailAlloc_1837_;
goto v_reusejp_1829_;
}
v_reusejp_1829_:
{
lean_object* v___y_1831_; uint8_t v___y_1832_; 
lean_inc(v_traceClass_1797_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_traceModel_spec__0(v_traceClass_1797_, v___x_1830_, v___y_1802_, v___y_1803_, v___y_1804_, v___y_1805_);
v___y_1831_ = _res.v0;
v___y_1832_ = _res.v1;
}
if (v___y_1832_ == 0)
{
size_t v___x_1833_; size_t v___x_1834_; 
lean_dec(v___y_1831_);
v___x_1833_ = ((size_t)1ULL);
v___x_1834_ = lean_usize_add(v_i_1800_, v___x_1833_);
v_i_1800_ = v___x_1834_;
v_b_1801_ = v___x_1820_;
goto _start;
}
else
{
lean_dec(v_traceClass_1797_);
struct lean_results_1 _res = {v___y_1831_, v___y_1832_};
return _res;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_traceModel_spec__1___boxed(lean_object* v_traceClass_1849_, lean_object* v_as_1850_, lean_object* v_sz_1851_, lean_object* v_i_1852_, lean_object* v_b_1853_, lean_object* v___y_1854_, lean_object* v___y_1855_, lean_object* v___y_1856_, lean_object* v___y_1857_, lean_object* v___y_1858_){
_start:
{
size_t v_sz_boxed_1859_; size_t v_i_boxed_1860_; lean_object* v_res_1861_; 
v_sz_boxed_1859_ = lean_unbox_usize(v_sz_1851_);
lean_dec(v_sz_1851_);
v_i_boxed_1860_ = lean_unbox_usize(v_i_1852_);
lean_dec(v_i_1852_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_traceModel_spec__1(v_traceClass_1849_, v_as_1850_, v_sz_boxed_1859_, v_i_boxed_1860_, v_b_1853_, v___y_1854_, v___y_1855_, v___y_1856_, v___y_1857_);
v_res_1861_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1861_, 0, _res.v0);
}
lean_dec(v___y_1857_);
lean_dec_ref(v___y_1856_);
lean_dec(v___y_1855_);
lean_dec_ref(v___y_1854_);
lean_dec_ref(v_as_1850_);
return v_res_1861_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_traceModel(lean_object* v_traceClass_1865_, lean_object* v_model_1866_, lean_object* v_a_1867_, lean_object* v_a_1868_, lean_object* v_a_1869_, lean_object* v_a_1870_){
_start:
{
lean_object* v_toCold_1875_; lean_object* v_options_1876_; uint8_t v_hasTrace_1877_; 
v_toCold_1875_ = lean_ctor_get(v_a_1869_, 0);
v_options_1876_ = lean_ctor_get(v_toCold_1875_, 2);
v_hasTrace_1877_ = lean_ctor_get_uint8(v_options_1876_, sizeof(void*)*1);
if (v_hasTrace_1877_ == 0)
{
lean_dec(v_traceClass_1865_);
goto v___jp_1872_;
}
else
{
lean_object* v_inheritedTraceOptions_1878_; lean_object* v___x_1879_; lean_object* v___x_1880_; uint8_t v___x_1881_; 
v_inheritedTraceOptions_1878_ = lean_ctor_get(v_toCold_1875_, 11);
v___x_1879_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_traceModel___closed__1));
lean_inc(v_traceClass_1865_);
v___x_1880_ = l_Lean_Name_append(v___x_1879_, v_traceClass_1865_);
v___x_1881_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1878_, v_options_1876_, v___x_1880_);
lean_dec(v___x_1880_);
if (v___x_1881_ == 0)
{
lean_dec(v_traceClass_1865_);
goto v___jp_1872_;
}
else
{
lean_object* v___x_1882_; size_t v_sz_1883_; size_t v___x_1884_; lean_object* v___y_1885_; uint8_t v___y_1886_; 
v___x_1882_ = lean_box(0);
v_sz_1883_ = lean_array_size(v_model_1866_);
v___x_1884_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_traceModel_spec__1(v_traceClass_1865_, v_model_1866_, v_sz_1883_, v___x_1884_, v___x_1882_, v_a_1867_, v_a_1868_, v_a_1869_, v_a_1870_);
v___y_1885_ = _res.v0;
v___y_1886_ = _res.v1;
}
if (v___y_1886_ == 0)
{
uint8_t v_tag_1887_; 
lean_dec(v___y_1885_);
v_tag_1887_ = 0;
struct lean_results_1 _res = {v___x_1882_, v_tag_1887_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1885_, v___y_1886_};
return _res;
}
}
}
v___jp_1872_:
{
lean_object* v___x_1873_; uint8_t v_tag_1874_; 
v___x_1873_ = lean_box(0);
v_tag_1874_ = 0;
struct lean_results_1 _res = {v___x_1873_, v_tag_1874_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_traceModel___boxed(lean_object* v_traceClass_1888_, lean_object* v_model_1889_, lean_object* v_a_1890_, lean_object* v_a_1891_, lean_object* v_a_1892_, lean_object* v_a_1893_, lean_object* v_a_1894_){
_start:
{
lean_object* v_res_1895_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_traceModel(v_traceClass_1888_, v_model_1889_, v_a_1890_, v_a_1891_, v_a_1892_, v_a_1893_);
v_res_1895_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1895_, 0, _res.v0);
}
lean_dec(v_a_1893_);
lean_dec_ref(v_a_1892_);
lean_dec(v_a_1891_);
lean_dec_ref(v_a_1890_);
lean_dec_ref(v_model_1889_);
return v_res_1895_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Util(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Module_Envelope(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_ModelUtil(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Module_Envelope(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_Arith_ModelUtil(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Util(uint8_t builtin);
lean_object* initialize_Init_Grind_Module_Envelope(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_ModelUtil(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Module_Envelope(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_ModelUtil(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_Arith_ModelUtil(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_Arith_ModelUtil(builtin);
}
#ifdef __cplusplus
}
#endif
