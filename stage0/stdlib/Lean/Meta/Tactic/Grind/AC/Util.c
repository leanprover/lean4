// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.AC.Util
// Imports: public import Lean.Meta.Tactic.Grind.AC.Types public import Lean.Meta.Tactic.Grind.ProveEq public import Lean.Meta.Tactic.Grind.Arith.CommRing.RingId import Lean.Meta.Tactic.Grind.Simp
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
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Grind_getConfig___redArg(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_getCommRingId_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_getCommSemiringId_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Grind_AC_acExt;
struct lean_results_1 l_Lean_Meta_Grind_SolverExtension_getState___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint64_t lean_usize_to_uint64(size_t);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_mul(size_t, size_t);
struct lean_results_1 l_Lean_Meta_Grind_SolverExtension_markTerm___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_synthInstance_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprMVar(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_instantiate_expr_mvars(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_preprocessLight___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getGeneration___redArg(lean_object*, lean_object*);
lean_object* lean_grind_internalize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_get_x27___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_get_x27___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_get_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_get_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_modify_x27___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_modify_x27___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_modify_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_modify_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_checkMaxSteps___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_checkMaxSteps___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_checkMaxSteps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_checkMaxSteps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_incSteps___redArg___lam__0(lean_object*);
static const lean_closure_object l_Lean_Meta_Grind_AC_incSteps___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_AC_incSteps___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_AC_incSteps___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_AC_incSteps___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_incSteps___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_incSteps___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_incSteps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_incSteps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_instMonadGetStructOfMonadLift___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_instMonadGetStructOfMonadLift(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_ACM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_ACM_run___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_ACM_run(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_ACM_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_getOpId___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_getOpId___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_getOpId(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_getOpId___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_AC_ACM_getStruct_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_AC_ACM_getStruct_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_AC_ACM_getStruct_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_AC_ACM_getStruct_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_AC_ACM_getStruct___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 45, .m_capacity = 45, .m_length = 44, .m_data = "`grind` internal error, invalid structure id"};
static const lean_object* l_Lean_Meta_Grind_AC_ACM_getStruct___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_AC_ACM_getStruct___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_AC_ACM_getStruct___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_AC_ACM_getStruct___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_ACM_getStruct(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_ACM_getStruct___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_AC_ACM_getStruct_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_AC_ACM_getStruct_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Grind_AC_instMonadGetStructACM_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_AC_ACM_getStruct___boxed, .m_arity = 12, .m_num_fixed = 0, .m_objs = {} };
LEAN_EXPORT const lean_object* l_Lean_Meta_Grind_AC_instMonadGetStructACM = (const lean_object*)&l_Lean_Meta_Grind_AC_instMonadGetStructACM_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_modifyStruct___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_modifyStruct___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_modifyStruct___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_modifyStruct___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_modifyStruct(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_modifyStruct___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_getOp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_getOp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__0_spec__2_spec__3_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__0_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__0_spec__2___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "And"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__2_value),LEAN_SCALAR_PTR_LITERAL(49, 220, 212, 156, 122, 214, 55, 135)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Or"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__4_value),LEAN_SCALAR_PTR_LITERAL(34, 237, 162, 225, 217, 98, 205, 196)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__5_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Iff"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__6_value),LEAN_SCALAR_PTR_LITERAL(19, 54, 203, 28, 77, 25, 163, 137)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__7_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "GetElem"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__8_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "getElem"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__9_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__8_value),LEAN_SCALAR_PTR_LITERAL(111, 233, 51, 226, 114, 128, 218, 11)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__10_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__9_value),LEAN_SCALAR_PTR_LITERAL(194, 164, 165, 74, 8, 252, 37, 122)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__10 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__10_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "OfNat"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__11 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__11_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ofNat"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__12 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__12_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__13_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__11_value),LEAN_SCALAR_PTR_LITERAL(135, 241, 166, 108, 243, 216, 193, 244)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__13_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__12_value),LEAN_SCALAR_PTR_LITERAL(2, 108, 58, 34, 100, 49, 50, 216)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__13 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__13_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "ite"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__14 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__14_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__14_value),LEAN_SCALAR_PTR_LITERAL(15, 2, 151, 246, 61, 29, 192, 254)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__15 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__15_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "dite"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__16 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__16_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__16_value),LEAN_SCALAR_PTR_LITERAL(137, 166, 197, 161, 68, 218, 116, 116)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__17 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__17_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "cond"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__18 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__18_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__18_value),LEAN_SCALAR_PTR_LITERAL(130, 140, 200, 235, 144, 197, 118, 1)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__19 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__19_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "LT"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__20 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__20_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "lt"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__21 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__21_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__22_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__20_value),LEAN_SCALAR_PTR_LITERAL(71, 235, 154, 184, 62, 135, 30, 248)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__22_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__21_value),LEAN_SCALAR_PTR_LITERAL(54, 235, 251, 9, 4, 74, 57, 164)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__22 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__22_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "LE"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__23 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__23_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "le"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__24 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__24_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__25_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__23_value),LEAN_SCALAR_PTR_LITERAL(216, 149, 183, 186, 191, 145, 216, 115)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__25_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__24_value),LEAN_SCALAR_PTR_LITERAL(109, 14, 90, 172, 72, 170, 136, 101)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__25 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__25_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__25_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__26 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__26_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__22_value),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__26_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__27 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__27_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__19_value),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__27_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__28 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__28_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__17_value),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__28_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__29 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__29_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__15_value),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__29_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__30 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__30_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__13_value),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__30_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__31 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__31_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__10_value),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__31_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__32 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__32_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__7_value),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__32_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__33 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__33_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__5_value),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__33_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__34 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__34_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__3_value),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__34_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__35 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__35_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__1_value),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__35_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__36 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__36_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__37_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__37;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__38_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__38;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__39_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__39;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc;
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__0_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__0_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__0_spec__2_spec__3_spec__5(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HAdd"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hAdd"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(221, 239, 47, 196, 170, 166, 59, 144)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(134, 172, 115, 219, 189, 252, 56, 148)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HMul"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hMul"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(254, 113, 255, 140, 142, 9, 169, 40)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(248, 227, 200, 215, 229, 255, 92, 22)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__5_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HSub"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__6_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hSub"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__7_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__6_value),LEAN_SCALAR_PTR_LITERAL(121, 130, 45, 212, 110, 237, 236, 233)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__8_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(231, 253, 204, 163, 168, 77, 27, 58)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__8_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HDiv"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__9_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hDiv"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__10 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__10_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__9_value),LEAN_SCALAR_PTR_LITERAL(74, 223, 78, 88, 255, 236, 144, 164)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__11_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__10_value),LEAN_SCALAR_PTR_LITERAL(26, 183, 188, 240, 156, 118, 170, 84)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__11 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__11_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HPow"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__12 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__12_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hPow"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__13 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__13_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__14_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__12_value),LEAN_SCALAR_PTR_LITERAL(155, 188, 136, 200, 106, 253, 76, 178)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__14_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__13_value),LEAN_SCALAR_PTR_LITERAL(32, 63, 208, 57, 56, 184, 164, 144)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__14 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__14_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_AC_getTermOpIds_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_AC_getTermOpIds_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_AC_getTermOpIds_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_AC_getTermOpIds_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_AC_getTermOpIds_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_AC_getTermOpIds_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_getTermOpIds___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_getTermOpIds___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_getTermOpIds(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_getTermOpIds___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_AC_getTermOpIds_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_AC_getTermOpIds_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_AC_getTermOpIds_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_AC_getTermOpIds_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_AC_getTermOpIds_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_AC_getTermOpIds_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_go(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0_spec__0___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0_spec__0_spec__2___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0_spec__0_spec__2(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_addTermOpId___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_addTermOpId___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_addTermOpId___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_addTermOpId___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_addTermOpId(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_addTermOpId___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_mkVar___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_mkVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_mkVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateExprMVars___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateExprMVars___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateExprMVars___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateExprMVars___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___lam__0___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___lam__0___closed__1;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___lam__0___closed__2;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___lam__0___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go_spec__2___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go_spec__0___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go_spec__0___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go_spec__0___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = ", neutral\?: "};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__1;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "<not-available>"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__2_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__3_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__4_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = ", idempotent: "};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__5_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__6;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__7_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__8_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "grind"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__9_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "debug"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__10 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__10_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "ac"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__11 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__11_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "op"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__12 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__12_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__13_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__9_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__13_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__13_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__10_value),LEAN_SCALAR_PTR_LITERAL(92, 174, 15, 22, 76, 124, 59, 78)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__13_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__13_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__11_value),LEAN_SCALAR_PTR_LITERAL(30, 146, 207, 37, 132, 85, 33, 194)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__13_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__12_value),LEAN_SCALAR_PTR_LITERAL(243, 114, 160, 105, 78, 163, 71, 213)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__13 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__13_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__14 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__14_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__14_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__15 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__15_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__16;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = ", comm: "};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__17 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__17_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__18;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Std"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__19 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__19_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Associative"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__20 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__20_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__21_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__19_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__21_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__20_value),LEAN_SCALAR_PTR_LITERAL(2, 251, 219, 24, 41, 141, 182, 243)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__21 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__21_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Commutative"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__22 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__22_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__23_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__19_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__23_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__22_value),LEAN_SCALAR_PTR_LITERAL(106, 96, 18, 51, 62, 235, 64, 3)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__23 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__23_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "IdempotentOp"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__24 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__24_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__25_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__19_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__25_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__24_value),LEAN_SCALAR_PTR_LITERAL(245, 219, 239, 145, 216, 232, 46, 228)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__25 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__25_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "LawfulIdentity"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__26 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__26_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__27_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__19_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__27_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__26_value),LEAN_SCALAR_PTR_LITERAL(50, 22, 200, 99, 71, 159, 239, 251)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__27 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__27_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_getOpId_x3f___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_getOpId_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_getOpId_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_isOp_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_isOp_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_isCommutative(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_isCommutative___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_hasNeutral(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_hasNeutral___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_isIdempotent(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_isIdempotent___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_get_x27___redArg(lean_object* v_a_1_, lean_object* v_a_2_){
_start:
{
lean_object* v___x_4_; 
v___x_4_ = l_Lean_Meta_Grind_AC_acExt;
return l_Lean_Meta_Grind_SolverExtension_getState___redArg(v___x_4_, v_a_1_, v_a_2_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_get_x27___redArg___boxed(lean_object* v_a_7_, lean_object* v_a_8_, lean_object* v_a_9_){
_start:
{
lean_object* v_res_10_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_get_x27___redArg(v_a_7_, v_a_8_);
v_res_10_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_10_, 0, _res.v0);
}
lean_dec_ref(v_a_8_);
lean_dec(v_a_7_);
return v_res_10_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_get_x27(lean_object* v_a_11_, lean_object* v_a_12_, lean_object* v_a_13_, lean_object* v_a_14_, lean_object* v_a_15_, lean_object* v_a_16_, lean_object* v_a_17_, lean_object* v_a_18_, lean_object* v_a_19_, lean_object* v_a_20_){
_start:
{
return l_Lean_Meta_Grind_AC_get_x27___redArg(v_a_11_, v_a_19_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_get_x27___boxed(lean_object* v_a_24_, lean_object* v_a_25_, lean_object* v_a_26_, lean_object* v_a_27_, lean_object* v_a_28_, lean_object* v_a_29_, lean_object* v_a_30_, lean_object* v_a_31_, lean_object* v_a_32_, lean_object* v_a_33_, lean_object* v_a_34_){
_start:
{
lean_object* v_res_35_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_get_x27(v_a_24_, v_a_25_, v_a_26_, v_a_27_, v_a_28_, v_a_29_, v_a_30_, v_a_31_, v_a_32_, v_a_33_);
v_res_35_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_35_, 0, _res.v0);
}
lean_dec(v_a_33_);
lean_dec_ref(v_a_32_);
lean_dec(v_a_31_);
lean_dec_ref(v_a_30_);
lean_dec(v_a_29_);
lean_dec_ref(v_a_28_);
lean_dec(v_a_27_);
lean_dec_ref(v_a_26_);
lean_dec(v_a_25_);
lean_dec(v_a_24_);
return v_res_35_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_modify_x27___redArg(lean_object* v_f_36_, lean_object* v_a_37_){
_start:
{
lean_object* v___x_39_; 
v___x_39_ = l_Lean_Meta_Grind_AC_acExt;
return l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_39_, v_f_36_, v_a_37_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_modify_x27___redArg___boxed(lean_object* v_f_42_, lean_object* v_a_43_, lean_object* v_a_44_){
_start:
{
lean_object* v_res_45_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_modify_x27___redArg(v_f_42_, v_a_43_);
v_res_45_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_45_, 0, _res.v0);
}
lean_dec(v_a_43_);
return v_res_45_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_modify_x27(lean_object* v_f_46_, lean_object* v_a_47_, lean_object* v_a_48_, lean_object* v_a_49_, lean_object* v_a_50_, lean_object* v_a_51_, lean_object* v_a_52_, lean_object* v_a_53_, lean_object* v_a_54_, lean_object* v_a_55_, lean_object* v_a_56_){
_start:
{
lean_object* v___x_58_; 
v___x_58_ = l_Lean_Meta_Grind_AC_acExt;
return l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_58_, v_f_46_, v_a_47_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_modify_x27___boxed(lean_object* v_f_61_, lean_object* v_a_62_, lean_object* v_a_63_, lean_object* v_a_64_, lean_object* v_a_65_, lean_object* v_a_66_, lean_object* v_a_67_, lean_object* v_a_68_, lean_object* v_a_69_, lean_object* v_a_70_, lean_object* v_a_71_, lean_object* v_a_72_){
_start:
{
lean_object* v_res_73_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_modify_x27(v_f_61_, v_a_62_, v_a_63_, v_a_64_, v_a_65_, v_a_66_, v_a_67_, v_a_68_, v_a_69_, v_a_70_, v_a_71_);
v_res_73_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_73_, 0, _res.v0);
}
lean_dec(v_a_71_);
lean_dec_ref(v_a_70_);
lean_dec(v_a_69_);
lean_dec_ref(v_a_68_);
lean_dec(v_a_67_);
lean_dec_ref(v_a_66_);
lean_dec(v_a_65_);
lean_dec_ref(v_a_64_);
lean_dec(v_a_63_);
lean_dec(v_a_62_);
return v_res_73_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_checkMaxSteps___redArg(lean_object* v_a_74_, lean_object* v_a_75_, lean_object* v_a_76_){
_start:
{
lean_object* v___y_78_; uint8_t v___y_79_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_get_x27___redArg(v_a_74_, v_a_76_);
v___y_78_ = _res.v0;
v___y_79_ = _res.v1;
}
if (v___y_79_ == 0)
{
lean_object* v___y_80_; uint8_t v___y_81_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getConfig___redArg(v_a_75_);
v___y_80_ = _res.v0;
v___y_81_ = _res.v1;
}
if (v___y_81_ == 0)
{
lean_object* v_acSteps_82_; lean_object* v_steps_83_; uint8_t v___x_84_; uint8_t v_tag_85_; lean_object* v___x_86_; 
v_acSteps_82_ = lean_ctor_get(v___y_80_, 14);
lean_inc(v_acSteps_82_);
lean_dec(v___y_80_);
v_steps_83_ = lean_ctor_get(v___y_78_, 3);
lean_inc(v_steps_83_);
lean_dec(v___y_78_);
v___x_84_ = lean_nat_dec_le(v_acSteps_82_, v_steps_83_);
lean_dec(v_steps_83_);
lean_dec(v_acSteps_82_);
v_tag_85_ = 0;
v___x_86_ = lean_box(v___x_84_);
struct lean_results_1 _res = {v___x_86_, v_tag_85_};
return _res;
}
else
{
uint8_t v_tag_87_; 
lean_dec(v___y_78_);
v_tag_87_ = 1;
struct lean_results_1 _res = {v___y_80_, v_tag_87_};
return _res;
}
}
else
{
uint8_t v_tag_88_; 
v_tag_88_ = 1;
struct lean_results_1 _res = {v___y_78_, v_tag_88_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_checkMaxSteps___redArg___boxed(lean_object* v_a_89_, lean_object* v_a_90_, lean_object* v_a_91_, lean_object* v_a_92_){
_start:
{
lean_object* v_res_93_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_checkMaxSteps___redArg(v_a_89_, v_a_90_, v_a_91_);
v_res_93_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_93_, 0, _res.v0);
}
lean_dec_ref(v_a_91_);
lean_dec_ref(v_a_90_);
lean_dec(v_a_89_);
return v_res_93_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_checkMaxSteps(lean_object* v_a_94_, lean_object* v_a_95_, lean_object* v_a_96_, lean_object* v_a_97_, lean_object* v_a_98_, lean_object* v_a_99_, lean_object* v_a_100_, lean_object* v_a_101_, lean_object* v_a_102_, lean_object* v_a_103_){
_start:
{
return l_Lean_Meta_Grind_AC_checkMaxSteps___redArg(v_a_94_, v_a_96_, v_a_102_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_checkMaxSteps___boxed(lean_object* v_a_107_, lean_object* v_a_108_, lean_object* v_a_109_, lean_object* v_a_110_, lean_object* v_a_111_, lean_object* v_a_112_, lean_object* v_a_113_, lean_object* v_a_114_, lean_object* v_a_115_, lean_object* v_a_116_, lean_object* v_a_117_){
_start:
{
lean_object* v_res_118_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_checkMaxSteps(v_a_107_, v_a_108_, v_a_109_, v_a_110_, v_a_111_, v_a_112_, v_a_113_, v_a_114_, v_a_115_, v_a_116_);
v_res_118_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_118_, 0, _res.v0);
}
lean_dec(v_a_116_);
lean_dec_ref(v_a_115_);
lean_dec(v_a_114_);
lean_dec_ref(v_a_113_);
lean_dec(v_a_112_);
lean_dec_ref(v_a_111_);
lean_dec(v_a_110_);
lean_dec_ref(v_a_109_);
lean_dec(v_a_108_);
lean_dec(v_a_107_);
return v_res_118_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_incSteps___redArg___lam__0(lean_object* v_s_119_){
_start:
{
lean_object* v_structs_120_; lean_object* v_opIdOf_121_; lean_object* v_exprToOpIds_122_; lean_object* v_steps_123_; lean_object* v___x_125_; uint8_t v_isShared_126_; uint8_t v_isSharedCheck_132_; 
v_structs_120_ = lean_ctor_get(v_s_119_, 0);
v_opIdOf_121_ = lean_ctor_get(v_s_119_, 1);
v_exprToOpIds_122_ = lean_ctor_get(v_s_119_, 2);
v_steps_123_ = lean_ctor_get(v_s_119_, 3);
v_isSharedCheck_132_ = !lean_is_exclusive(v_s_119_);
if (v_isSharedCheck_132_ == 0)
{
v___x_125_ = v_s_119_;
v_isShared_126_ = v_isSharedCheck_132_;
goto v_resetjp_124_;
}
else
{
lean_inc(v_steps_123_);
lean_inc(v_exprToOpIds_122_);
lean_inc(v_opIdOf_121_);
lean_inc(v_structs_120_);
lean_dec(v_s_119_);
v___x_125_ = lean_box(0);
v_isShared_126_ = v_isSharedCheck_132_;
goto v_resetjp_124_;
}
v_resetjp_124_:
{
lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_130_; 
v___x_127_ = lean_unsigned_to_nat(1u);
v___x_128_ = lean_nat_add(v_steps_123_, v___x_127_);
lean_dec(v_steps_123_);
if (v_isShared_126_ == 0)
{
lean_ctor_set(v___x_125_, 3, v___x_128_);
v___x_130_ = v___x_125_;
goto v_reusejp_129_;
}
else
{
lean_object* v_reuseFailAlloc_131_; 
v_reuseFailAlloc_131_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_131_, 0, v_structs_120_);
lean_ctor_set(v_reuseFailAlloc_131_, 1, v_opIdOf_121_);
lean_ctor_set(v_reuseFailAlloc_131_, 2, v_exprToOpIds_122_);
lean_ctor_set(v_reuseFailAlloc_131_, 3, v___x_128_);
v___x_130_ = v_reuseFailAlloc_131_;
goto v_reusejp_129_;
}
v_reusejp_129_:
{
return v___x_130_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_incSteps___redArg(lean_object* v_a_134_){
_start:
{
lean_object* v___f_136_; lean_object* v___x_137_; 
v___f_136_ = ((lean_object*)(l_Lean_Meta_Grind_AC_incSteps___redArg___closed__0));
v___x_137_ = l_Lean_Meta_Grind_AC_acExt;
return l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_137_, v___f_136_, v_a_134_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_incSteps___redArg___boxed(lean_object* v_a_140_, lean_object* v_a_141_){
_start:
{
lean_object* v_res_142_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_incSteps___redArg(v_a_140_);
v_res_142_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_142_, 0, _res.v0);
}
lean_dec(v_a_140_);
return v_res_142_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_incSteps(lean_object* v_a_143_, lean_object* v_a_144_, lean_object* v_a_145_, lean_object* v_a_146_, lean_object* v_a_147_, lean_object* v_a_148_, lean_object* v_a_149_, lean_object* v_a_150_, lean_object* v_a_151_, lean_object* v_a_152_){
_start:
{
return l_Lean_Meta_Grind_AC_incSteps___redArg(v_a_143_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_incSteps___boxed(lean_object* v_a_156_, lean_object* v_a_157_, lean_object* v_a_158_, lean_object* v_a_159_, lean_object* v_a_160_, lean_object* v_a_161_, lean_object* v_a_162_, lean_object* v_a_163_, lean_object* v_a_164_, lean_object* v_a_165_, lean_object* v_a_166_){
_start:
{
lean_object* v_res_167_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_incSteps(v_a_156_, v_a_157_, v_a_158_, v_a_159_, v_a_160_, v_a_161_, v_a_162_, v_a_163_, v_a_164_, v_a_165_);
v_res_167_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_167_, 0, _res.v0);
}
lean_dec(v_a_165_);
lean_dec_ref(v_a_164_);
lean_dec(v_a_163_);
lean_dec_ref(v_a_162_);
lean_dec(v_a_161_);
lean_dec_ref(v_a_160_);
lean_dec(v_a_159_);
lean_dec_ref(v_a_158_);
lean_dec(v_a_157_);
lean_dec(v_a_156_);
return v_res_167_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_instMonadGetStructOfMonadLift___redArg(lean_object* v_inst_168_, lean_object* v_inst_169_){
_start:
{
lean_object* v___x_170_; 
v___x_170_ = lean_apply_2(v_inst_168_, lean_box(0), v_inst_169_);
return v___x_170_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_instMonadGetStructOfMonadLift(lean_object* v_m_171_, lean_object* v_n_172_, lean_object* v_inst_173_, lean_object* v_inst_174_){
_start:
{
lean_object* v___x_175_; 
v___x_175_ = lean_apply_2(v_inst_173_, lean_box(0), v_inst_174_);
return v___x_175_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_ACM_run___redArg(lean_object* v_opId_176_, lean_object* v_x_177_, lean_object* v_a_178_, lean_object* v_a_179_, lean_object* v_a_180_, lean_object* v_a_181_, lean_object* v_a_182_, lean_object* v_a_183_, lean_object* v_a_184_, lean_object* v_a_185_, lean_object* v_a_186_, lean_object* v_a_187_){
_start:
{
lean_object* v___x_189_; 
lean_inc(v_a_187_);
lean_inc_ref(v_a_186_);
lean_inc(v_a_185_);
lean_inc_ref(v_a_184_);
lean_inc(v_a_183_);
lean_inc_ref(v_a_182_);
lean_inc(v_a_181_);
lean_inc_ref(v_a_180_);
lean_inc(v_a_179_);
lean_inc(v_a_178_);
v___x_189_ = lean_apply_12(v_x_177_, v_opId_176_, v_a_178_, v_a_179_, v_a_180_, v_a_181_, v_a_182_, v_a_183_, v_a_184_, v_a_185_, v_a_186_, v_a_187_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_189_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_189_);
lean_dec_ref(v___x_189_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_ACM_run___redArg___boxed(lean_object* v_opId_190_, lean_object* v_x_191_, lean_object* v_a_192_, lean_object* v_a_193_, lean_object* v_a_194_, lean_object* v_a_195_, lean_object* v_a_196_, lean_object* v_a_197_, lean_object* v_a_198_, lean_object* v_a_199_, lean_object* v_a_200_, lean_object* v_a_201_, lean_object* v_a_202_){
_start:
{
lean_object* v_res_203_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_ACM_run___redArg(v_opId_190_, v_x_191_, v_a_192_, v_a_193_, v_a_194_, v_a_195_, v_a_196_, v_a_197_, v_a_198_, v_a_199_, v_a_200_, v_a_201_);
v_res_203_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_203_, 0, _res.v0);
}
lean_dec(v_a_201_);
lean_dec_ref(v_a_200_);
lean_dec(v_a_199_);
lean_dec_ref(v_a_198_);
lean_dec(v_a_197_);
lean_dec_ref(v_a_196_);
lean_dec(v_a_195_);
lean_dec_ref(v_a_194_);
lean_dec(v_a_193_);
lean_dec(v_a_192_);
return v_res_203_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_ACM_run(lean_object* v_00_u03b1_204_, lean_object* v_opId_205_, lean_object* v_x_206_, lean_object* v_a_207_, lean_object* v_a_208_, lean_object* v_a_209_, lean_object* v_a_210_, lean_object* v_a_211_, lean_object* v_a_212_, lean_object* v_a_213_, lean_object* v_a_214_, lean_object* v_a_215_, lean_object* v_a_216_){
_start:
{
lean_object* v___x_218_; 
lean_inc(v_a_216_);
lean_inc_ref(v_a_215_);
lean_inc(v_a_214_);
lean_inc_ref(v_a_213_);
lean_inc(v_a_212_);
lean_inc_ref(v_a_211_);
lean_inc(v_a_210_);
lean_inc_ref(v_a_209_);
lean_inc(v_a_208_);
lean_inc(v_a_207_);
v___x_218_ = lean_apply_12(v_x_206_, v_opId_205_, v_a_207_, v_a_208_, v_a_209_, v_a_210_, v_a_211_, v_a_212_, v_a_213_, v_a_214_, v_a_215_, v_a_216_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_218_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_218_);
lean_dec_ref(v___x_218_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_ACM_run___boxed(lean_object* v_00_u03b1_219_, lean_object* v_opId_220_, lean_object* v_x_221_, lean_object* v_a_222_, lean_object* v_a_223_, lean_object* v_a_224_, lean_object* v_a_225_, lean_object* v_a_226_, lean_object* v_a_227_, lean_object* v_a_228_, lean_object* v_a_229_, lean_object* v_a_230_, lean_object* v_a_231_, lean_object* v_a_232_){
_start:
{
lean_object* v_res_233_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_ACM_run(v_00_u03b1_219_, v_opId_220_, v_x_221_, v_a_222_, v_a_223_, v_a_224_, v_a_225_, v_a_226_, v_a_227_, v_a_228_, v_a_229_, v_a_230_, v_a_231_);
v_res_233_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_233_, 0, _res.v0);
}
lean_dec(v_a_231_);
lean_dec_ref(v_a_230_);
lean_dec(v_a_229_);
lean_dec_ref(v_a_228_);
lean_dec(v_a_227_);
lean_dec_ref(v_a_226_);
lean_dec(v_a_225_);
lean_dec_ref(v_a_224_);
lean_dec(v_a_223_);
lean_dec(v_a_222_);
return v_res_233_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_getOpId___redArg(lean_object* v_a_234_){
_start:
{
uint8_t v_tag_236_; 
v_tag_236_ = 0;
lean_inc(v_a_234_);
struct lean_results_1 _res = {v_a_234_, v_tag_236_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_getOpId___redArg___boxed(lean_object* v_a_237_, lean_object* v_a_238_){
_start:
{
lean_object* v_res_239_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_getOpId___redArg(v_a_237_);
v_res_239_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_239_, 0, _res.v0);
}
lean_dec(v_a_237_);
return v_res_239_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_getOpId(lean_object* v_a_240_, lean_object* v_a_241_, lean_object* v_a_242_, lean_object* v_a_243_, lean_object* v_a_244_, lean_object* v_a_245_, lean_object* v_a_246_, lean_object* v_a_247_, lean_object* v_a_248_, lean_object* v_a_249_, lean_object* v_a_250_){
_start:
{
uint8_t v_tag_252_; 
v_tag_252_ = 0;
lean_inc(v_a_240_);
struct lean_results_1 _res = {v_a_240_, v_tag_252_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_getOpId___boxed(lean_object* v_a_253_, lean_object* v_a_254_, lean_object* v_a_255_, lean_object* v_a_256_, lean_object* v_a_257_, lean_object* v_a_258_, lean_object* v_a_259_, lean_object* v_a_260_, lean_object* v_a_261_, lean_object* v_a_262_, lean_object* v_a_263_, lean_object* v_a_264_){
_start:
{
lean_object* v_res_265_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_getOpId(v_a_253_, v_a_254_, v_a_255_, v_a_256_, v_a_257_, v_a_258_, v_a_259_, v_a_260_, v_a_261_, v_a_262_, v_a_263_);
v_res_265_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_265_, 0, _res.v0);
}
lean_dec(v_a_263_);
lean_dec_ref(v_a_262_);
lean_dec(v_a_261_);
lean_dec_ref(v_a_260_);
lean_dec(v_a_259_);
lean_dec_ref(v_a_258_);
lean_dec(v_a_257_);
lean_dec_ref(v_a_256_);
lean_dec(v_a_255_);
lean_dec(v_a_254_);
lean_dec(v_a_253_);
return v_res_265_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_AC_ACM_getStruct_spec__0_spec__0(lean_object* v_msgData_266_, lean_object* v___y_267_, lean_object* v___y_268_, lean_object* v___y_269_, lean_object* v___y_270_){
_start:
{
lean_object* v___x_272_; lean_object* v_env_273_; uint8_t v___x_274_; lean_object* v_env_275_; lean_object* v___x_276_; lean_object* v_toCold_277_; lean_object* v_mctx_278_; lean_object* v_lctx_279_; lean_object* v_options_280_; lean_object* v___x_281_; lean_object* v___x_282_; uint8_t v_tag_283_; 
v___x_272_ = lean_st_ref_get(v___y_270_);
v_env_273_ = lean_ctor_get(v___x_272_, 0);
lean_inc_ref(v_env_273_);
lean_dec(v___x_272_);
v___x_274_ = 0;
v_env_275_ = l_Lean_Environment_setRecordingDeps(v_env_273_, v___x_274_);
v___x_276_ = lean_st_ref_get(v___y_268_);
v_toCold_277_ = lean_ctor_get(v___y_269_, 0);
v_mctx_278_ = lean_ctor_get(v___x_276_, 0);
lean_inc_ref(v_mctx_278_);
lean_dec(v___x_276_);
v_lctx_279_ = lean_ctor_get(v___y_267_, 2);
v_options_280_ = lean_ctor_get(v_toCold_277_, 2);
lean_inc_ref(v_options_280_);
lean_inc_ref(v_lctx_279_);
v___x_281_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_281_, 0, v_env_275_);
lean_ctor_set(v___x_281_, 1, v_mctx_278_);
lean_ctor_set(v___x_281_, 2, v_lctx_279_);
lean_ctor_set(v___x_281_, 3, v_options_280_);
v___x_282_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_282_, 0, v___x_281_);
lean_ctor_set(v___x_282_, 1, v_msgData_266_);
v_tag_283_ = 0;
struct lean_results_1 _res = {v___x_282_, v_tag_283_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_AC_ACM_getStruct_spec__0_spec__0___boxed(lean_object* v_msgData_284_, lean_object* v___y_285_, lean_object* v___y_286_, lean_object* v___y_287_, lean_object* v___y_288_, lean_object* v___y_289_){
_start:
{
lean_object* v_res_290_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_AC_ACM_getStruct_spec__0_spec__0(v_msgData_284_, v___y_285_, v___y_286_, v___y_287_, v___y_288_);
v_res_290_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_290_, 0, _res.v0);
}
lean_dec(v___y_288_);
lean_dec_ref(v___y_287_);
lean_dec(v___y_286_);
lean_dec_ref(v___y_285_);
return v_res_290_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_AC_ACM_getStruct_spec__0___redArg(lean_object* v_msg_291_, lean_object* v___y_292_, lean_object* v___y_293_, lean_object* v___y_294_, lean_object* v___y_295_){
_start:
{
lean_object* v_ref_297_; lean_object* v___y_298_; uint8_t v___y_299_; lean_object* v___x_300_; uint8_t v_tag_301_; 
v_ref_297_ = lean_ctor_get(v___y_294_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_AC_ACM_getStruct_spec__0_spec__0(v_msg_291_, v___y_292_, v___y_293_, v___y_294_, v___y_295_);
v___y_298_ = _res.v0;
v___y_299_ = _res.v1;
}
lean_inc(v_ref_297_);
v___x_300_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_300_, 0, v_ref_297_);
lean_ctor_set(v___x_300_, 1, v___y_298_);
v_tag_301_ = 1;
struct lean_results_1 _res = {v___x_300_, v_tag_301_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_AC_ACM_getStruct_spec__0___redArg___boxed(lean_object* v_msg_302_, lean_object* v___y_303_, lean_object* v___y_304_, lean_object* v___y_305_, lean_object* v___y_306_, lean_object* v___y_307_){
_start:
{
lean_object* v_res_308_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Grind_AC_ACM_getStruct_spec__0___redArg(v_msg_302_, v___y_303_, v___y_304_, v___y_305_, v___y_306_);
v_res_308_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_308_, 0, _res.v0);
}
lean_dec(v___y_306_);
lean_dec_ref(v___y_305_);
lean_dec(v___y_304_);
lean_dec_ref(v___y_303_);
return v_res_308_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_AC_ACM_getStruct___closed__1(void){
_start:
{
lean_object* v___x_310_; lean_object* v___x_311_; 
v___x_310_ = ((lean_object*)(l_Lean_Meta_Grind_AC_ACM_getStruct___closed__0));
v___x_311_ = l_Lean_stringToMessageData(v___x_310_);
return v___x_311_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_ACM_getStruct(lean_object* v_a_312_, lean_object* v_a_313_, lean_object* v_a_314_, lean_object* v_a_315_, lean_object* v_a_316_, lean_object* v_a_317_, lean_object* v_a_318_, lean_object* v_a_319_, lean_object* v_a_320_, lean_object* v_a_321_, lean_object* v_a_322_){
_start:
{
lean_object* v___y_324_; uint8_t v___y_325_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_get_x27___redArg(v_a_313_, v_a_321_);
v___y_324_ = _res.v0;
v___y_325_ = _res.v1;
}
if (v___y_325_ == 0)
{
lean_object* v_structs_326_; lean_object* v___x_327_; uint8_t v___x_328_; 
v_structs_326_ = lean_ctor_get(v___y_324_, 0);
lean_inc_ref(v_structs_326_);
lean_dec(v___y_324_);
v___x_327_ = lean_array_get_size(v_structs_326_);
v___x_328_ = lean_nat_dec_lt(v_a_312_, v___x_327_);
if (v___x_328_ == 0)
{
lean_object* v___x_329_; 
lean_dec_ref(v_structs_326_);
v___x_329_ = lean_obj_once(&l_Lean_Meta_Grind_AC_ACM_getStruct___closed__1, &l_Lean_Meta_Grind_AC_ACM_getStruct___closed__1_once, _init_l_Lean_Meta_Grind_AC_ACM_getStruct___closed__1);
return l_Lean_throwError___at___00Lean_Meta_Grind_AC_ACM_getStruct_spec__0___redArg(v___x_329_, v_a_319_, v_a_320_, v_a_321_, v_a_322_);
}
else
{
lean_object* v___x_332_; uint8_t v_tag_333_; 
v___x_332_ = lean_array_fget(v_structs_326_, v_a_312_);
lean_dec_ref(v_structs_326_);
v_tag_333_ = 0;
struct lean_results_1 _res = {v___x_332_, v_tag_333_};
return _res;
}
}
else
{
uint8_t v_tag_334_; 
v_tag_334_ = 1;
struct lean_results_1 _res = {v___y_324_, v_tag_334_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_ACM_getStruct___boxed(lean_object* v_a_335_, lean_object* v_a_336_, lean_object* v_a_337_, lean_object* v_a_338_, lean_object* v_a_339_, lean_object* v_a_340_, lean_object* v_a_341_, lean_object* v_a_342_, lean_object* v_a_343_, lean_object* v_a_344_, lean_object* v_a_345_, lean_object* v_a_346_){
_start:
{
lean_object* v_res_347_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_ACM_getStruct(v_a_335_, v_a_336_, v_a_337_, v_a_338_, v_a_339_, v_a_340_, v_a_341_, v_a_342_, v_a_343_, v_a_344_, v_a_345_);
v_res_347_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_347_, 0, _res.v0);
}
lean_dec(v_a_345_);
lean_dec_ref(v_a_344_);
lean_dec(v_a_343_);
lean_dec_ref(v_a_342_);
lean_dec(v_a_341_);
lean_dec_ref(v_a_340_);
lean_dec(v_a_339_);
lean_dec_ref(v_a_338_);
lean_dec(v_a_337_);
lean_dec(v_a_336_);
lean_dec(v_a_335_);
return v_res_347_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_AC_ACM_getStruct_spec__0(lean_object* v_00_u03b1_348_, lean_object* v_msg_349_, lean_object* v___y_350_, lean_object* v___y_351_, lean_object* v___y_352_, lean_object* v___y_353_, lean_object* v___y_354_, lean_object* v___y_355_, lean_object* v___y_356_, lean_object* v___y_357_, lean_object* v___y_358_, lean_object* v___y_359_, lean_object* v___y_360_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_Grind_AC_ACM_getStruct_spec__0___redArg(v_msg_349_, v___y_357_, v___y_358_, v___y_359_, v___y_360_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_AC_ACM_getStruct_spec__0___boxed(lean_object* v_00_u03b1_364_, lean_object* v_msg_365_, lean_object* v___y_366_, lean_object* v___y_367_, lean_object* v___y_368_, lean_object* v___y_369_, lean_object* v___y_370_, lean_object* v___y_371_, lean_object* v___y_372_, lean_object* v___y_373_, lean_object* v___y_374_, lean_object* v___y_375_, lean_object* v___y_376_, lean_object* v___y_377_){
_start:
{
lean_object* v_res_378_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Grind_AC_ACM_getStruct_spec__0(v_00_u03b1_364_, v_msg_365_, v___y_366_, v___y_367_, v___y_368_, v___y_369_, v___y_370_, v___y_371_, v___y_372_, v___y_373_, v___y_374_, v___y_375_, v___y_376_);
v_res_378_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_378_, 0, _res.v0);
}
lean_dec(v___y_376_);
lean_dec_ref(v___y_375_);
lean_dec(v___y_374_);
lean_dec_ref(v___y_373_);
lean_dec(v___y_372_);
lean_dec_ref(v___y_371_);
lean_dec(v___y_370_);
lean_dec_ref(v___y_369_);
lean_dec(v___y_368_);
lean_dec(v___y_367_);
lean_dec(v___y_366_);
return v_res_378_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_modifyStruct___redArg___lam__0(lean_object* v_a_380_, lean_object* v_f_381_, lean_object* v_s_382_){
_start:
{
lean_object* v_structs_383_; lean_object* v_opIdOf_384_; lean_object* v_exprToOpIds_385_; lean_object* v_steps_386_; lean_object* v___x_387_; uint8_t v___x_388_; 
v_structs_383_ = lean_ctor_get(v_s_382_, 0);
v_opIdOf_384_ = lean_ctor_get(v_s_382_, 1);
v_exprToOpIds_385_ = lean_ctor_get(v_s_382_, 2);
v_steps_386_ = lean_ctor_get(v_s_382_, 3);
v___x_387_ = lean_array_get_size(v_structs_383_);
v___x_388_ = lean_nat_dec_lt(v_a_380_, v___x_387_);
if (v___x_388_ == 0)
{
lean_dec_ref(v_f_381_);
return v_s_382_;
}
else
{
lean_object* v___x_390_; uint8_t v_isShared_391_; uint8_t v_isSharedCheck_401_; 
lean_inc(v_steps_386_);
lean_inc_ref(v_exprToOpIds_385_);
lean_inc_ref(v_opIdOf_384_);
lean_inc_ref(v_structs_383_);
v_isSharedCheck_401_ = !lean_is_exclusive(v_s_382_);
if (v_isSharedCheck_401_ == 0)
{
lean_object* v_unused_402_; lean_object* v_unused_403_; lean_object* v_unused_404_; lean_object* v_unused_405_; 
v_unused_402_ = lean_ctor_get(v_s_382_, 3);
lean_dec(v_unused_402_);
v_unused_403_ = lean_ctor_get(v_s_382_, 2);
lean_dec(v_unused_403_);
v_unused_404_ = lean_ctor_get(v_s_382_, 1);
lean_dec(v_unused_404_);
v_unused_405_ = lean_ctor_get(v_s_382_, 0);
lean_dec(v_unused_405_);
v___x_390_ = v_s_382_;
v_isShared_391_ = v_isSharedCheck_401_;
goto v_resetjp_389_;
}
else
{
lean_dec(v_s_382_);
v___x_390_ = lean_box(0);
v_isShared_391_ = v_isSharedCheck_401_;
goto v_resetjp_389_;
}
v_resetjp_389_:
{
lean_object* v_xs_392_; lean_object* v_v_393_; lean_object* v___x_394_; lean_object* v_xs_x27_395_; lean_object* v___x_396_; lean_object* v___x_397_; lean_object* v___x_399_; 
v_xs_392_ = lean_ensure_exclusive_array(v_structs_383_);
v_v_393_ = lean_array_fget_borrowed(v_xs_392_, v_a_380_);
v___x_394_ = lean_box(0);
v_xs_x27_395_ = lean_array_fset_exclusive_no_dec(v_xs_392_, v_a_380_, v___x_394_);
v___x_396_ = lean_apply_1(v_f_381_, v_v_393_);
v___x_397_ = lean_array_fset(v_xs_x27_395_, v_a_380_, v___x_396_);
if (v_isShared_391_ == 0)
{
lean_ctor_set(v___x_390_, 0, v___x_397_);
v___x_399_ = v___x_390_;
goto v_reusejp_398_;
}
else
{
lean_object* v_reuseFailAlloc_400_; 
v_reuseFailAlloc_400_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_400_, 0, v___x_397_);
lean_ctor_set(v_reuseFailAlloc_400_, 1, v_opIdOf_384_);
lean_ctor_set(v_reuseFailAlloc_400_, 2, v_exprToOpIds_385_);
lean_ctor_set(v_reuseFailAlloc_400_, 3, v_steps_386_);
v___x_399_ = v_reuseFailAlloc_400_;
goto v_reusejp_398_;
}
v_reusejp_398_:
{
return v___x_399_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_modifyStruct___redArg___lam__0___boxed(lean_object* v_a_406_, lean_object* v_f_407_, lean_object* v_s_408_){
_start:
{
lean_object* v_res_409_; 
v_res_409_ = l_Lean_Meta_Grind_AC_modifyStruct___redArg___lam__0(v_a_406_, v_f_407_, v_s_408_);
lean_dec(v_a_406_);
return v_res_409_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_modifyStruct___redArg(lean_object* v_f_410_, lean_object* v_a_411_, lean_object* v_a_412_){
_start:
{
lean_object* v___f_414_; lean_object* v___x_415_; 
lean_inc(v_a_411_);
v___f_414_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_AC_modifyStruct___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_414_, 0, v_a_411_);
lean_closure_set(v___f_414_, 1, v_f_410_);
v___x_415_ = l_Lean_Meta_Grind_AC_acExt;
return l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_415_, v___f_414_, v_a_412_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_modifyStruct___redArg___boxed(lean_object* v_f_418_, lean_object* v_a_419_, lean_object* v_a_420_, lean_object* v_a_421_){
_start:
{
lean_object* v_res_422_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_modifyStruct___redArg(v_f_418_, v_a_419_, v_a_420_);
v_res_422_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_422_, 0, _res.v0);
}
lean_dec(v_a_420_);
lean_dec(v_a_419_);
return v_res_422_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_modifyStruct(lean_object* v_f_423_, lean_object* v_a_424_, lean_object* v_a_425_, lean_object* v_a_426_, lean_object* v_a_427_, lean_object* v_a_428_, lean_object* v_a_429_, lean_object* v_a_430_, lean_object* v_a_431_, lean_object* v_a_432_, lean_object* v_a_433_, lean_object* v_a_434_){
_start:
{
return l_Lean_Meta_Grind_AC_modifyStruct___redArg(v_f_423_, v_a_424_, v_a_425_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_modifyStruct___boxed(lean_object* v_f_438_, lean_object* v_a_439_, lean_object* v_a_440_, lean_object* v_a_441_, lean_object* v_a_442_, lean_object* v_a_443_, lean_object* v_a_444_, lean_object* v_a_445_, lean_object* v_a_446_, lean_object* v_a_447_, lean_object* v_a_448_, lean_object* v_a_449_, lean_object* v_a_450_){
_start:
{
lean_object* v_res_451_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_modifyStruct(v_f_438_, v_a_439_, v_a_440_, v_a_441_, v_a_442_, v_a_443_, v_a_444_, v_a_445_, v_a_446_, v_a_447_, v_a_448_, v_a_449_);
v_res_451_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_451_, 0, _res.v0);
}
lean_dec(v_a_449_);
lean_dec_ref(v_a_448_);
lean_dec(v_a_447_);
lean_dec_ref(v_a_446_);
lean_dec(v_a_445_);
lean_dec_ref(v_a_444_);
lean_dec(v_a_443_);
lean_dec_ref(v_a_442_);
lean_dec(v_a_441_);
lean_dec(v_a_440_);
lean_dec(v_a_439_);
return v_res_451_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_getOp(lean_object* v_a_452_, lean_object* v_a_453_, lean_object* v_a_454_, lean_object* v_a_455_, lean_object* v_a_456_, lean_object* v_a_457_, lean_object* v_a_458_, lean_object* v_a_459_, lean_object* v_a_460_, lean_object* v_a_461_, lean_object* v_a_462_){
_start:
{
lean_object* v___y_464_; uint8_t v___y_465_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_ACM_getStruct(v_a_452_, v_a_453_, v_a_454_, v_a_455_, v_a_456_, v_a_457_, v_a_458_, v_a_459_, v_a_460_, v_a_461_, v_a_462_);
v___y_464_ = _res.v0;
v___y_465_ = _res.v1;
}
if (v___y_465_ == 0)
{
lean_object* v_op_466_; uint8_t v_tag_467_; 
v_op_466_ = lean_ctor_get(v___y_464_, 3);
lean_inc_ref(v_op_466_);
lean_dec(v___y_464_);
v_tag_467_ = 0;
struct lean_results_1 _res = {v_op_466_, v_tag_467_};
return _res;
}
else
{
uint8_t v_tag_468_; 
v_tag_468_ = 1;
struct lean_results_1 _res = {v___y_464_, v_tag_468_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_getOp___boxed(lean_object* v_a_469_, lean_object* v_a_470_, lean_object* v_a_471_, lean_object* v_a_472_, lean_object* v_a_473_, lean_object* v_a_474_, lean_object* v_a_475_, lean_object* v_a_476_, lean_object* v_a_477_, lean_object* v_a_478_, lean_object* v_a_479_, lean_object* v_a_480_){
_start:
{
lean_object* v_res_481_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_getOp(v_a_469_, v_a_470_, v_a_471_, v_a_472_, v_a_473_, v_a_474_, v_a_475_, v_a_476_, v_a_477_, v_a_478_, v_a_479_);
v_res_481_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_481_, 0, _res.v0);
}
lean_dec(v_a_479_);
lean_dec_ref(v_a_478_);
lean_dec(v_a_477_);
lean_dec_ref(v_a_476_);
lean_dec(v_a_475_);
lean_dec_ref(v_a_474_);
lean_dec(v_a_473_);
lean_dec_ref(v_a_472_);
lean_dec(v_a_471_);
lean_dec(v_a_470_);
lean_dec(v_a_469_);
return v_res_481_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__0_spec__2_spec__3_spec__5___redArg(lean_object* v_x_482_, lean_object* v_x_483_){
_start:
{
if (!lean_is_scalar(v_x_483_))
{
lean_object* v_key_484_; lean_object* v_value_485_; lean_object* v_tail_486_; lean_object* v___x_488_; uint8_t v_isShared_489_; uint8_t v_isSharedCheck_512_; 
v_key_484_ = lean_ctor_get(v_x_483_, 0);
v_value_485_ = lean_ctor_get(v_x_483_, 1);
v_tail_486_ = lean_ctor_get(v_x_483_, 2);
v_isSharedCheck_512_ = !lean_is_exclusive(v_x_483_);
if (v_isSharedCheck_512_ == 0)
{
v___x_488_ = v_x_483_;
v_isShared_489_ = v_isSharedCheck_512_;
goto v_resetjp_487_;
}
else
{
lean_inc(v_tail_486_);
lean_inc(v_value_485_);
lean_inc(v_key_484_);
lean_dec(v_x_483_);
v___x_488_ = lean_box(0);
v_isShared_489_ = v_isSharedCheck_512_;
goto v_resetjp_487_;
}
v_resetjp_487_:
{
lean_object* v___x_490_; uint64_t v___y_492_; 
v___x_490_ = lean_array_get_size(v_x_482_);
if (lean_obj_tag(v_key_484_) == 0)
{
uint64_t v___x_510_; 
v___x_510_ = 1723ULL;
v___y_492_ = v___x_510_;
goto v___jp_491_;
}
else
{
uint64_t v_hash_511_; 
v_hash_511_ = lean_ctor_get_uint64(v_key_484_, sizeof(void*)*2);
v___y_492_ = v_hash_511_;
goto v___jp_491_;
}
v___jp_491_:
{
uint64_t v___x_493_; uint64_t v___x_494_; uint64_t v_fold_495_; uint64_t v___x_496_; uint64_t v___x_497_; uint64_t v___x_498_; size_t v___x_499_; size_t v___x_500_; size_t v___x_501_; size_t v___x_502_; size_t v___x_503_; lean_object* v___x_504_; lean_object* v___x_506_; 
v___x_493_ = 32ULL;
v___x_494_ = lean_uint64_shift_right(v___y_492_, v___x_493_);
v_fold_495_ = lean_uint64_xor(v___y_492_, v___x_494_);
v___x_496_ = 16ULL;
v___x_497_ = lean_uint64_shift_right(v_fold_495_, v___x_496_);
v___x_498_ = lean_uint64_xor(v_fold_495_, v___x_497_);
v___x_499_ = lean_uint64_to_usize(v___x_498_);
v___x_500_ = lean_usize_of_nat(v___x_490_);
v___x_501_ = ((size_t)1ULL);
v___x_502_ = lean_usize_sub(v___x_500_, v___x_501_);
v___x_503_ = lean_usize_land(v___x_499_, v___x_502_);
v___x_504_ = lean_array_uget_borrowed(v_x_482_, v___x_503_);
lean_inc(v___x_504_);
if (v_isShared_489_ == 0)
{
lean_ctor_set(v___x_488_, 2, v___x_504_);
v___x_506_ = v___x_488_;
goto v_reusejp_505_;
}
else
{
lean_object* v_reuseFailAlloc_509_; 
v_reuseFailAlloc_509_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_509_, 0, v_key_484_);
lean_ctor_set(v_reuseFailAlloc_509_, 1, v_value_485_);
lean_ctor_set(v_reuseFailAlloc_509_, 2, v___x_504_);
v___x_506_ = v_reuseFailAlloc_509_;
goto v_reusejp_505_;
}
v_reusejp_505_:
{
lean_object* v___x_507_; 
v___x_507_ = lean_array_uset(v_x_482_, v___x_503_, v___x_506_);
v_x_482_ = v___x_507_;
v_x_483_ = v_tail_486_;
goto _start;
}
}
}
}
else
{
return v_x_482_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__0_spec__2_spec__3___redArg(lean_object* v_i_513_, lean_object* v_source_514_, lean_object* v_target_515_){
_start:
{
lean_object* v___x_516_; uint8_t v___x_517_; 
v___x_516_ = lean_array_get_size(v_source_514_);
v___x_517_ = lean_nat_dec_lt(v_i_513_, v___x_516_);
if (v___x_517_ == 0)
{
lean_dec_ref(v_source_514_);
lean_dec(v_i_513_);
return v_target_515_;
}
else
{
lean_object* v_xs_518_; lean_object* v_es_519_; lean_object* v___x_520_; lean_object* v_source_521_; lean_object* v_target_522_; lean_object* v___x_523_; lean_object* v___x_524_; 
v_xs_518_ = lean_ensure_exclusive_array(v_source_514_);
v_es_519_ = lean_array_fget_borrowed(v_xs_518_, v_i_513_);
v___x_520_ = lean_box(0);
v_source_521_ = lean_array_fset_exclusive_no_dec(v_xs_518_, v_i_513_, v___x_520_);
v_target_522_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__0_spec__2_spec__3_spec__5___redArg(v_target_515_, v_es_519_);
v___x_523_ = lean_unsigned_to_nat(1u);
v___x_524_ = lean_nat_add(v_i_513_, v___x_523_);
lean_dec(v_i_513_);
v_i_513_ = v___x_524_;
v_source_514_ = v_source_521_;
v_target_515_ = v_target_522_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__0_spec__2___redArg(lean_object* v_data_526_){
_start:
{
lean_object* v___x_527_; lean_object* v___x_528_; lean_object* v_nbuckets_529_; lean_object* v___x_530_; lean_object* v___x_531_; lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v___x_534_; 
v___x_527_ = lean_array_get_size(v_data_526_);
v___x_528_ = lean_unsigned_to_nat(2u);
v_nbuckets_529_ = lean_nat_mul(v___x_527_, v___x_528_);
v___x_530_ = lean_unsigned_to_nat(0u);
v___x_531_ = lean_box(0);
v___x_532_ = lean_mk_array(v_nbuckets_529_, v___x_531_);
v___x_533_ = lean_array_propagate_mark(v_data_526_, v___x_532_);
v___x_534_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__0_spec__2_spec__3___redArg(v___x_530_, v_data_526_, v___x_533_);
return v___x_534_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__0_spec__1___redArg(lean_object* v_a_535_, lean_object* v_x_536_){
_start:
{
if (!lean_is_scalar(v_x_536_))
{
lean_object* v_key_538_; lean_object* v_tail_539_; uint8_t v___x_540_; 
v_key_538_ = lean_ctor_get(v_x_536_, 0);
v_tail_539_ = lean_ctor_get(v_x_536_, 2);
v___x_540_ = lean_name_eq(v_key_538_, v_a_535_);
if (v___x_540_ == 0)
{
v_x_536_ = v_tail_539_;
goto _start;
}
else
{
return v___x_540_;
}
}
else
{
uint8_t v___x_537_; 
v___x_537_ = 0;
return v___x_537_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_a_542_, lean_object* v_x_543_){
_start:
{
uint8_t v_res_544_; lean_object* v_r_545_; 
v_res_544_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__0_spec__1___redArg(v_a_542_, v_x_543_);
lean_dec(v_x_543_);
lean_dec(v_a_542_);
v_r_545_ = lean_box(v_res_544_);
return v_r_545_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__0___redArg(lean_object* v_m_546_, lean_object* v_a_547_, lean_object* v_b_548_){
_start:
{
lean_object* v_size_549_; lean_object* v_buckets_550_; lean_object* v___x_551_; uint64_t v___y_553_; 
v_size_549_ = lean_ctor_get(v_m_546_, 0);
v_buckets_550_ = lean_ctor_get(v_m_546_, 1);
v___x_551_ = lean_array_get_size(v_buckets_550_);
if (lean_obj_tag(v_a_547_) == 0)
{
uint64_t v___x_590_; 
v___x_590_ = 1723ULL;
v___y_553_ = v___x_590_;
goto v___jp_552_;
}
else
{
uint64_t v_hash_591_; 
v_hash_591_ = lean_ctor_get_uint64(v_a_547_, sizeof(void*)*2);
v___y_553_ = v_hash_591_;
goto v___jp_552_;
}
v___jp_552_:
{
uint64_t v___x_554_; uint64_t v___x_555_; uint64_t v_fold_556_; uint64_t v___x_557_; uint64_t v___x_558_; uint64_t v___x_559_; size_t v___x_560_; size_t v___x_561_; size_t v___x_562_; size_t v___x_563_; size_t v___x_564_; lean_object* v_bkt_565_; uint8_t v___x_566_; 
v___x_554_ = 32ULL;
v___x_555_ = lean_uint64_shift_right(v___y_553_, v___x_554_);
v_fold_556_ = lean_uint64_xor(v___y_553_, v___x_555_);
v___x_557_ = 16ULL;
v___x_558_ = lean_uint64_shift_right(v_fold_556_, v___x_557_);
v___x_559_ = lean_uint64_xor(v_fold_556_, v___x_558_);
v___x_560_ = lean_uint64_to_usize(v___x_559_);
v___x_561_ = lean_usize_of_nat(v___x_551_);
v___x_562_ = ((size_t)1ULL);
v___x_563_ = lean_usize_sub(v___x_561_, v___x_562_);
v___x_564_ = lean_usize_land(v___x_560_, v___x_563_);
v_bkt_565_ = lean_array_uget_borrowed(v_buckets_550_, v___x_564_);
v___x_566_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__0_spec__1___redArg(v_a_547_, v_bkt_565_);
if (v___x_566_ == 0)
{
lean_object* v___x_568_; uint8_t v_isShared_569_; uint8_t v_isSharedCheck_587_; 
lean_inc_ref(v_buckets_550_);
lean_inc(v_size_549_);
v_isSharedCheck_587_ = !lean_is_exclusive(v_m_546_);
if (v_isSharedCheck_587_ == 0)
{
lean_object* v_unused_588_; lean_object* v_unused_589_; 
v_unused_588_ = lean_ctor_get(v_m_546_, 1);
lean_dec(v_unused_588_);
v_unused_589_ = lean_ctor_get(v_m_546_, 0);
lean_dec(v_unused_589_);
v___x_568_ = v_m_546_;
v_isShared_569_ = v_isSharedCheck_587_;
goto v_resetjp_567_;
}
else
{
lean_dec(v_m_546_);
v___x_568_ = lean_box(0);
v_isShared_569_ = v_isSharedCheck_587_;
goto v_resetjp_567_;
}
v_resetjp_567_:
{
lean_object* v___x_570_; lean_object* v_size_x27_571_; lean_object* v___x_572_; lean_object* v_buckets_x27_573_; lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v___x_576_; lean_object* v___x_577_; lean_object* v___x_578_; uint8_t v___x_579_; 
v___x_570_ = lean_unsigned_to_nat(1u);
v_size_x27_571_ = lean_nat_add(v_size_549_, v___x_570_);
lean_dec(v_size_549_);
lean_inc(v_bkt_565_);
v___x_572_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_572_, 0, v_a_547_);
lean_ctor_set(v___x_572_, 1, v_b_548_);
lean_ctor_set(v___x_572_, 2, v_bkt_565_);
v_buckets_x27_573_ = lean_array_uset(v_buckets_550_, v___x_564_, v___x_572_);
v___x_574_ = lean_unsigned_to_nat(4u);
v___x_575_ = lean_nat_mul(v_size_x27_571_, v___x_574_);
v___x_576_ = lean_unsigned_to_nat(3u);
v___x_577_ = lean_nat_div(v___x_575_, v___x_576_);
lean_dec(v___x_575_);
v___x_578_ = lean_array_get_size(v_buckets_x27_573_);
v___x_579_ = lean_nat_dec_le(v___x_577_, v___x_578_);
lean_dec(v___x_577_);
if (v___x_579_ == 0)
{
lean_object* v_val_580_; lean_object* v___x_582_; 
v_val_580_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__0_spec__2___redArg(v_buckets_x27_573_);
if (v_isShared_569_ == 0)
{
lean_ctor_set(v___x_568_, 1, v_val_580_);
lean_ctor_set(v___x_568_, 0, v_size_x27_571_);
v___x_582_ = v___x_568_;
goto v_reusejp_581_;
}
else
{
lean_object* v_reuseFailAlloc_583_; 
v_reuseFailAlloc_583_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_583_, 0, v_size_x27_571_);
lean_ctor_set(v_reuseFailAlloc_583_, 1, v_val_580_);
v___x_582_ = v_reuseFailAlloc_583_;
goto v_reusejp_581_;
}
v_reusejp_581_:
{
return v___x_582_;
}
}
else
{
lean_object* v___x_585_; 
if (v_isShared_569_ == 0)
{
lean_ctor_set(v___x_568_, 1, v_buckets_x27_573_);
lean_ctor_set(v___x_568_, 0, v_size_x27_571_);
v___x_585_ = v___x_568_;
goto v_reusejp_584_;
}
else
{
lean_object* v_reuseFailAlloc_586_; 
v_reuseFailAlloc_586_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_586_, 0, v_size_x27_571_);
lean_ctor_set(v_reuseFailAlloc_586_, 1, v_buckets_x27_573_);
v___x_585_ = v_reuseFailAlloc_586_;
goto v_reusejp_584_;
}
v_reusejp_584_:
{
return v___x_585_;
}
}
}
}
else
{
lean_dec(v_b_548_);
lean_dec(v_a_547_);
return v_m_546_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__1___redArg(lean_object* v_as_x27_592_, lean_object* v_b_593_){
_start:
{
if (!lean_is_scalar(v_as_x27_592_))
{
lean_object* v_head_594_; lean_object* v_tail_595_; lean_object* v___x_596_; lean_object* v_r_597_; 
v_head_594_ = lean_ctor_get(v_as_x27_592_, 0);
v_tail_595_ = lean_ctor_get(v_as_x27_592_, 1);
v___x_596_ = lean_box(0);
lean_inc(v_head_594_);
v_r_597_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__0___redArg(v_b_593_, v_head_594_, v___x_596_);
v_as_x27_592_ = v_tail_595_;
v_b_593_ = v_r_597_;
goto _start;
}
else
{
return v_b_593_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__1___redArg___boxed(lean_object* v_as_x27_599_, lean_object* v_b_600_){
_start:
{
lean_object* v_res_601_; 
v_res_601_ = l_List_forIn_x27_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__1___redArg(v_as_x27_599_, v_b_600_);
lean_dec(v_as_x27_599_);
return v_res_601_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0(lean_object* v_m_602_, lean_object* v_l_603_){
_start:
{
lean_object* v___x_604_; 
v___x_604_ = l_List_forIn_x27_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__1___redArg(v_l_603_, v_m_602_);
return v___x_604_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0___boxed(lean_object* v_m_605_, lean_object* v_l_606_){
_start:
{
lean_object* v_res_607_; 
v_res_607_ = l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0(v_m_605_, v_l_606_);
lean_dec(v_l_606_);
return v_res_607_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__37(void){
_start:
{
lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; 
v___x_682_ = lean_box(0);
v___x_683_ = lean_unsigned_to_nat(16u);
v___x_684_ = lean_mk_array(v___x_683_, v___x_682_);
return v___x_684_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__38(void){
_start:
{
lean_object* v___x_685_; lean_object* v___x_686_; lean_object* v___x_687_; 
v___x_685_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__37, &l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__37_once, _init_l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__37);
v___x_686_ = lean_unsigned_to_nat(0u);
v___x_687_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_687_, 0, v___x_686_);
lean_ctor_set(v___x_687_, 1, v___x_685_);
return v___x_687_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__39(void){
_start:
{
lean_object* v___x_688_; lean_object* v___x_689_; lean_object* v___x_690_; 
v___x_688_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__38, &l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__38_once, _init_l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__38);
v___x_689_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__36));
v___x_690_ = l_List_forIn_x27_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__1___redArg(v___x_689_, v___x_688_);
return v___x_690_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc(void){
_start:
{
lean_object* v___x_691_; 
v___x_691_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__39, &l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__39_once, _init_l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc___closed__39);
return v___x_691_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__0(lean_object* v_00_u03b2_692_, lean_object* v_m_693_, lean_object* v_a_694_, lean_object* v_b_695_){
_start:
{
lean_object* v___x_696_; 
v___x_696_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__0___redArg(v_m_693_, v_a_694_, v_b_695_);
return v___x_696_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__1(lean_object* v_as_697_, lean_object* v_as_x27_698_, lean_object* v_b_699_, lean_object* v_a_700_){
_start:
{
lean_object* v___x_701_; 
v___x_701_ = l_List_forIn_x27_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__1___redArg(v_as_x27_698_, v_b_699_);
return v___x_701_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__1___boxed(lean_object* v_as_702_, lean_object* v_as_x27_703_, lean_object* v_b_704_, lean_object* v_a_705_){
_start:
{
lean_object* v_res_706_; 
v_res_706_ = l_List_forIn_x27_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__1(v_as_702_, v_as_x27_703_, v_b_704_, v_a_705_);
lean_dec(v_as_x27_703_);
lean_dec(v_as_702_);
return v_res_706_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_707_, lean_object* v_a_708_, lean_object* v_x_709_){
_start:
{
uint8_t v___x_710_; 
v___x_710_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__0_spec__1___redArg(v_a_708_, v_x_709_);
return v___x_710_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_711_, lean_object* v_a_712_, lean_object* v_x_713_){
_start:
{
uint8_t v_res_714_; lean_object* v_r_715_; 
v_res_714_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__0_spec__1(v_00_u03b2_711_, v_a_712_, v_x_713_);
lean_dec(v_x_713_);
lean_dec(v_a_712_);
v_r_715_ = lean_box(v_res_714_);
return v_r_715_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_716_, lean_object* v_data_717_){
_start:
{
lean_object* v___x_718_; 
v___x_718_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__0_spec__2___redArg(v_data_717_);
return v___x_718_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__0_spec__2_spec__3(lean_object* v_00_u03b2_719_, lean_object* v_i_720_, lean_object* v_source_721_, lean_object* v_target_722_){
_start:
{
lean_object* v___x_723_; 
v___x_723_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__0_spec__2_spec__3___redArg(v_i_720_, v_source_721_, v_target_722_);
return v___x_723_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__0_spec__2_spec__3_spec__5(lean_object* v_00_u03b2_724_, lean_object* v_x_725_, lean_object* v_x_726_){
_start:
{
lean_object* v___x_727_; 
v___x_727_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__0_spec__2_spec__3_spec__5___redArg(v_x_725_, v_x_726_);
return v___x_727_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg(lean_object* v_op_753_, lean_object* v_f_754_, lean_object* v_a_755_, lean_object* v_a_756_, lean_object* v_a_757_, lean_object* v_a_758_, lean_object* v_a_759_, lean_object* v_a_760_, lean_object* v_a_761_){
_start:
{
lean_object* v___y_767_; uint8_t v___y_768_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getConfig___redArg(v_a_755_);
v___y_767_ = _res.v0;
v___y_768_ = _res.v1;
}
if (v___y_768_ == 0)
{
uint8_t v_ring_769_; 
v_ring_769_ = lean_ctor_get_uint8(v___y_767_, sizeof(void*)*19 + 23);
lean_dec(v___y_767_);
if (v_ring_769_ == 0)
{
uint8_t v_tag_787_; lean_object* v___x_788_; 
v_tag_787_ = 0;
v___x_788_ = lean_box(v_ring_769_);
struct lean_results_1 _res = {v___x_788_, v_tag_787_};
return _res;
}
else
{
if (lean_ptr_tag(v_f_754_) == 4)
{
lean_object* v_declName_789_; lean_object* v___x_790_; uint8_t v___x_791_; 
v_declName_789_ = lean_ctor_get(v_f_754_, 0);
v___x_790_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__2));
v___x_791_ = lean_name_eq(v_declName_789_, v___x_790_);
if (v___x_791_ == 0)
{
lean_object* v___x_792_; uint8_t v___x_793_; 
v___x_792_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__5));
v___x_793_ = lean_name_eq(v_declName_789_, v___x_792_);
if (v___x_793_ == 0)
{
lean_object* v___x_794_; uint8_t v___x_795_; 
v___x_794_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__8));
v___x_795_ = lean_name_eq(v_declName_789_, v___x_794_);
if (v___x_795_ == 0)
{
lean_object* v___x_796_; uint8_t v___x_797_; 
v___x_796_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__11));
v___x_797_ = lean_name_eq(v_declName_789_, v___x_796_);
if (v___x_797_ == 0)
{
lean_object* v___x_798_; uint8_t v___x_799_; 
v___x_798_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___closed__14));
v___x_799_ = lean_name_eq(v_declName_789_, v___x_798_);
if (v___x_799_ == 0)
{
goto v___jp_763_;
}
else
{
goto v___jp_770_;
}
}
else
{
goto v___jp_770_;
}
}
else
{
goto v___jp_770_;
}
}
else
{
goto v___jp_770_;
}
}
else
{
goto v___jp_770_;
}
}
else
{
uint8_t v___x_800_; uint8_t v_tag_801_; lean_object* v___x_802_; 
v___x_800_ = 0;
v_tag_801_ = 0;
v___x_802_ = lean_box(v___x_800_);
struct lean_results_1 _res = {v___x_802_, v_tag_801_};
return _res;
}
}
v___jp_770_:
{
lean_object* v___x_771_; lean_object* v___x_772_; uint8_t v___x_773_; 
v___x_771_ = l_Lean_Expr_getAppNumArgs(v_op_753_);
v___x_772_ = lean_unsigned_to_nat(4u);
v___x_773_ = lean_nat_dec_eq(v___x_771_, v___x_772_);
lean_dec(v___x_771_);
if (v___x_773_ == 0)
{
goto v___jp_763_;
}
else
{
lean_object* v___x_774_; lean_object* v___x_775_; lean_object* v___x_776_; lean_object* v___y_777_; uint8_t v___y_778_; 
v___x_774_ = l_Lean_Expr_appFn_x21(v_op_753_);
v___x_775_ = l_Lean_Expr_appFn_x21(v___x_774_);
lean_dec_ref(v___x_774_);
v___x_776_ = l_Lean_Expr_appArg_x21(v___x_775_);
lean_dec_ref(v___x_775_);
lean_inc_ref(v___x_776_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_getCommRingId_x3f___redArg(v___x_776_, v_a_756_, v_a_757_, v_a_758_, v_a_759_, v_a_760_, v_a_761_);
v___y_777_ = _res.v0;
v___y_778_ = _res.v1;
}
if (v___y_778_ == 0)
{
if (!lean_is_scalar(v___y_777_))
{
uint8_t v_tag_784_; lean_object* v___x_785_; 
lean_dec_ref_known(v___y_777_, 1);
lean_dec_ref(v___x_776_);
v_tag_784_ = 0;
v___x_785_ = lean_box(v_ring_769_);
struct lean_results_1 _res = {v___x_785_, v_tag_784_};
return _res;
}
else
{
lean_object* v___y_779_; uint8_t v___y_780_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_getCommSemiringId_x3f___redArg(v___x_776_, v_a_756_, v_a_757_, v_a_758_, v_a_759_, v_a_760_, v_a_761_);
v___y_779_ = _res.v0;
v___y_780_ = _res.v1;
}
if (v___y_780_ == 0)
{
if (!lean_is_scalar(v___y_779_))
{
uint8_t v_tag_781_; lean_object* v___x_782_; 
lean_dec_ref_known(v___y_779_, 1);
v_tag_781_ = 0;
v___x_782_ = lean_box(v_ring_769_);
struct lean_results_1 _res = {v___x_782_, v_tag_781_};
return _res;
}
else
{
goto v___jp_763_;
}
}
else
{
uint8_t v_tag_783_; 
v_tag_783_ = 1;
struct lean_results_1 _res = {v___y_779_, v_tag_783_};
return _res;
}
}
}
else
{
uint8_t v_tag_786_; 
lean_dec_ref(v___x_776_);
v_tag_786_ = 1;
struct lean_results_1 _res = {v___y_777_, v_tag_786_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_803_; 
v_tag_803_ = 1;
struct lean_results_1 _res = {v___y_767_, v_tag_803_};
return _res;
}
v___jp_763_:
{
uint8_t v___x_764_; uint8_t v_tag_765_; lean_object* v___x_766_; 
v___x_764_ = 0;
v_tag_765_ = 0;
v___x_766_ = lean_box(v___x_764_);
struct lean_results_1 _res = {v___x_766_, v_tag_765_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg___boxed(lean_object* v_op_804_, lean_object* v_f_805_, lean_object* v_a_806_, lean_object* v_a_807_, lean_object* v_a_808_, lean_object* v_a_809_, lean_object* v_a_810_, lean_object* v_a_811_, lean_object* v_a_812_, lean_object* v_a_813_){
_start:
{
lean_object* v_res_814_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg(v_op_804_, v_f_805_, v_a_806_, v_a_807_, v_a_808_, v_a_809_, v_a_810_, v_a_811_, v_a_812_);
v_res_814_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_814_, 0, _res.v0);
}
lean_dec(v_a_812_);
lean_dec_ref(v_a_811_);
lean_dec(v_a_810_);
lean_dec_ref(v_a_809_);
lean_dec(v_a_808_);
lean_dec_ref(v_a_807_);
lean_dec_ref(v_a_806_);
lean_dec_ref(v_f_805_);
lean_dec_ref(v_op_804_);
return v_res_814_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules(lean_object* v_op_815_, lean_object* v_f_816_, lean_object* v_a_817_, lean_object* v_a_818_, lean_object* v_a_819_, lean_object* v_a_820_, lean_object* v_a_821_, lean_object* v_a_822_, lean_object* v_a_823_, lean_object* v_a_824_, lean_object* v_a_825_, lean_object* v_a_826_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg(v_op_815_, v_f_816_, v_a_819_, v_a_821_, v_a_822_, v_a_823_, v_a_824_, v_a_825_, v_a_826_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___boxed(lean_object* v_op_830_, lean_object* v_f_831_, lean_object* v_a_832_, lean_object* v_a_833_, lean_object* v_a_834_, lean_object* v_a_835_, lean_object* v_a_836_, lean_object* v_a_837_, lean_object* v_a_838_, lean_object* v_a_839_, lean_object* v_a_840_, lean_object* v_a_841_, lean_object* v_a_842_){
_start:
{
lean_object* v_res_843_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules(v_op_830_, v_f_831_, v_a_832_, v_a_833_, v_a_834_, v_a_835_, v_a_836_, v_a_837_, v_a_838_, v_a_839_, v_a_840_, v_a_841_);
v_res_843_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_843_, 0, _res.v0);
}
lean_dec(v_a_841_);
lean_dec_ref(v_a_840_);
lean_dec(v_a_839_);
lean_dec_ref(v_a_838_);
lean_dec(v_a_837_);
lean_dec_ref(v_a_836_);
lean_dec(v_a_835_);
lean_dec_ref(v_a_834_);
lean_dec(v_a_833_);
lean_dec(v_a_832_);
lean_dec_ref(v_f_831_);
lean_dec_ref(v_op_830_);
return v_res_843_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_AC_getTermOpIds_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_844_, lean_object* v_vals_845_, lean_object* v_k_846_, lean_object* v_miss_847_, size_t v_i_848_){
_start:
{
size_t v___x_849_; uint8_t v___x_850_; 
v___x_849_ = lean_array_size(v_keys_844_);
v___x_850_ = lean_usize_dec_lt(v_i_848_, v___x_849_);
if (v___x_850_ == 0)
{
lean_inc(v_miss_847_);
return v_miss_847_;
}
else
{
lean_object* v_key_851_; size_t v___x_852_; size_t v___x_853_; uint8_t v___x_854_; 
v_key_851_ = lean_array_uget_borrowed(v_keys_844_, v_i_848_);
v___x_852_ = lean_ptr_addr(v_k_846_);
v___x_853_ = lean_ptr_addr(v_key_851_);
v___x_854_ = lean_usize_dec_eq(v___x_852_, v___x_853_);
if (v___x_854_ == 0)
{
size_t v___x_855_; size_t v___x_856_; 
v___x_855_ = ((size_t)1ULL);
v___x_856_ = lean_usize_add(v_i_848_, v___x_855_);
v_i_848_ = v___x_856_;
goto _start;
}
else
{
lean_object* v___x_858_; lean_object* v___x_859_; 
v___x_858_ = lean_array_uget_borrowed(v_vals_845_, v_i_848_);
lean_inc(v___x_858_);
v___x_859_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_859_, 0, v___x_858_);
return v___x_859_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_AC_getTermOpIds_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_860_, lean_object* v_vals_861_, lean_object* v_k_862_, lean_object* v_miss_863_, lean_object* v_i_864_){
_start:
{
size_t v_i_boxed_865_; lean_object* v_res_866_; 
v_i_boxed_865_ = lean_unbox_usize(v_i_864_);
lean_dec(v_i_864_);
v_res_866_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_AC_getTermOpIds_spec__0_spec__0_spec__1___redArg(v_keys_860_, v_vals_861_, v_k_862_, v_miss_863_, v_i_boxed_865_);
lean_dec(v_miss_863_);
lean_dec_ref(v_k_862_);
lean_dec_ref(v_vals_861_);
lean_dec_ref(v_keys_860_);
return v_res_866_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_AC_getTermOpIds_spec__0_spec__0___redArg(lean_object* v_x_867_, size_t v_x_868_, lean_object* v_x_869_){
_start:
{
if (lean_ptr_tag(v_x_867_) == 0)
{
lean_object* v_es_870_; lean_object* v___x_871_; size_t v___x_872_; size_t v___x_873_; lean_object* v_j_874_; lean_object* v___x_875_; 
v_es_870_ = lean_ctor_get(v_x_867_, 0);
v___x_871_ = lean_box(2);
v___x_872_ = ((size_t)31ULL);
v___x_873_ = lean_usize_land(v_x_868_, v___x_872_);
v_j_874_ = lean_usize_to_nat(v___x_873_);
v___x_875_ = lean_array_get_borrowed(v___x_871_, v_es_870_, v_j_874_);
lean_dec(v_j_874_);
switch(lean_obj_tag(v___x_875_))
{
case 0:
{
lean_object* v_key_876_; lean_object* v_val_877_; size_t v___x_878_; size_t v___x_879_; uint8_t v___x_880_; 
v_key_876_ = lean_ctor_get(v___x_875_, 0);
v_val_877_ = lean_ctor_get(v___x_875_, 1);
v___x_878_ = lean_ptr_addr(v_x_869_);
v___x_879_ = lean_ptr_addr(v_key_876_);
v___x_880_ = lean_usize_dec_eq(v___x_878_, v___x_879_);
if (v___x_880_ == 0)
{
lean_object* v___x_881_; 
v___x_881_ = lean_box(0);
return v___x_881_;
}
else
{
lean_object* v___x_882_; 
lean_inc(v_val_877_);
v___x_882_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_882_, 0, v_val_877_);
return v___x_882_;
}
}
case 1:
{
lean_object* v_node_883_; size_t v___x_884_; size_t v___x_885_; 
v_node_883_ = lean_ctor_get(v___x_875_, 0);
v___x_884_ = ((size_t)5ULL);
v___x_885_ = lean_usize_shift_right(v_x_868_, v___x_884_);
v_x_867_ = v_node_883_;
v_x_868_ = v___x_885_;
goto _start;
}
case 2:
{
lean_object* v___x_887_; 
v___x_887_ = lean_box(0);
return v___x_887_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_888_; lean_object* v_vs_889_; lean_object* v___x_890_; size_t v_i_891_; lean_object* v___x_892_; 
v_ks_888_ = lean_ctor_get(v_x_867_, 0);
v_vs_889_ = lean_ctor_get(v_x_867_, 1);
v___x_890_ = lean_box(0);
v_i_891_ = ((size_t)0ULL);
v___x_892_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_AC_getTermOpIds_spec__0_spec__0_spec__1___redArg(v_ks_888_, v_vs_889_, v_x_869_, v___x_890_, v_i_891_);
return v___x_892_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_AC_getTermOpIds_spec__0_spec__0___redArg___boxed(lean_object* v_x_893_, lean_object* v_x_894_, lean_object* v_x_895_){
_start:
{
size_t v_x_754__boxed_896_; lean_object* v_res_897_; 
v_x_754__boxed_896_ = lean_unbox_usize(v_x_894_);
lean_dec(v_x_894_);
v_res_897_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_AC_getTermOpIds_spec__0_spec__0___redArg(v_x_893_, v_x_754__boxed_896_, v_x_895_);
lean_dec_ref(v_x_895_);
lean_dec_ref(v_x_893_);
return v_res_897_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_AC_getTermOpIds_spec__0___redArg(lean_object* v_x_898_, lean_object* v_x_899_){
_start:
{
size_t v___x_900_; size_t v___x_901_; size_t v___x_902_; uint64_t v___x_903_; size_t v___x_904_; lean_object* v___x_905_; 
v___x_900_ = lean_ptr_addr(v_x_899_);
v___x_901_ = ((size_t)3ULL);
v___x_902_ = lean_usize_shift_right(v___x_900_, v___x_901_);
v___x_903_ = lean_usize_to_uint64(v___x_902_);
v___x_904_ = lean_uint64_to_usize(v___x_903_);
v___x_905_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_AC_getTermOpIds_spec__0_spec__0___redArg(v_x_898_, v___x_904_, v_x_899_);
return v___x_905_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_AC_getTermOpIds_spec__0___redArg___boxed(lean_object* v_x_906_, lean_object* v_x_907_){
_start:
{
lean_object* v_res_908_; 
v_res_908_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_AC_getTermOpIds_spec__0___redArg(v_x_906_, v_x_907_);
lean_dec_ref(v_x_907_);
lean_dec_ref(v_x_906_);
return v_res_908_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_getTermOpIds___redArg(lean_object* v_e_909_, lean_object* v_a_910_, lean_object* v_a_911_){
_start:
{
lean_object* v___y_913_; uint8_t v___y_914_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_get_x27___redArg(v_a_910_, v_a_911_);
v___y_913_ = _res.v0;
v___y_914_ = _res.v1;
}
if (v___y_914_ == 0)
{
lean_object* v_exprToOpIds_915_; lean_object* v___x_916_; 
v_exprToOpIds_915_ = lean_ctor_get(v___y_913_, 2);
lean_inc_ref(v_exprToOpIds_915_);
lean_dec(v___y_913_);
v___x_916_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_AC_getTermOpIds_spec__0___redArg(v_exprToOpIds_915_, v_e_909_);
lean_dec_ref(v_exprToOpIds_915_);
if (!lean_is_scalar(v___x_916_))
{
lean_object* v_val_919_; uint8_t v_tag_920_; 
v_val_919_ = lean_ctor_get(v___x_916_, 0);
lean_inc(v_val_919_);
lean_dec_ref_known(v___x_916_, 1);
v_tag_920_ = 0;
struct lean_results_1 _res = {v_val_919_, v_tag_920_};
return _res;
}
else
{
lean_object* v___x_917_; uint8_t v_tag_918_; 
v___x_917_ = lean_box(0);
v_tag_918_ = 0;
struct lean_results_1 _res = {v___x_917_, v_tag_918_};
return _res;
}
}
else
{
uint8_t v_tag_921_; 
v_tag_921_ = 1;
struct lean_results_1 _res = {v___y_913_, v_tag_921_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_getTermOpIds___redArg___boxed(lean_object* v_e_922_, lean_object* v_a_923_, lean_object* v_a_924_, lean_object* v_a_925_){
_start:
{
lean_object* v_res_926_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_getTermOpIds___redArg(v_e_922_, v_a_923_, v_a_924_);
v_res_926_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_926_, 0, _res.v0);
}
lean_dec_ref(v_a_924_);
lean_dec(v_a_923_);
lean_dec_ref(v_e_922_);
return v_res_926_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_getTermOpIds(lean_object* v_e_927_, lean_object* v_a_928_, lean_object* v_a_929_, lean_object* v_a_930_, lean_object* v_a_931_, lean_object* v_a_932_, lean_object* v_a_933_, lean_object* v_a_934_, lean_object* v_a_935_, lean_object* v_a_936_, lean_object* v_a_937_){
_start:
{
return l_Lean_Meta_Grind_AC_getTermOpIds___redArg(v_e_927_, v_a_928_, v_a_936_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_getTermOpIds___boxed(lean_object* v_e_941_, lean_object* v_a_942_, lean_object* v_a_943_, lean_object* v_a_944_, lean_object* v_a_945_, lean_object* v_a_946_, lean_object* v_a_947_, lean_object* v_a_948_, lean_object* v_a_949_, lean_object* v_a_950_, lean_object* v_a_951_, lean_object* v_a_952_){
_start:
{
lean_object* v_res_953_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_getTermOpIds(v_e_941_, v_a_942_, v_a_943_, v_a_944_, v_a_945_, v_a_946_, v_a_947_, v_a_948_, v_a_949_, v_a_950_, v_a_951_);
v_res_953_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_953_, 0, _res.v0);
}
lean_dec(v_a_951_);
lean_dec_ref(v_a_950_);
lean_dec(v_a_949_);
lean_dec_ref(v_a_948_);
lean_dec(v_a_947_);
lean_dec_ref(v_a_946_);
lean_dec(v_a_945_);
lean_dec_ref(v_a_944_);
lean_dec(v_a_943_);
lean_dec(v_a_942_);
lean_dec_ref(v_e_941_);
return v_res_953_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_AC_getTermOpIds_spec__0(lean_object* v_00_u03b2_954_, lean_object* v_x_955_, lean_object* v_x_956_){
_start:
{
lean_object* v___x_957_; 
v___x_957_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_AC_getTermOpIds_spec__0___redArg(v_x_955_, v_x_956_);
return v___x_957_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_AC_getTermOpIds_spec__0___boxed(lean_object* v_00_u03b2_958_, lean_object* v_x_959_, lean_object* v_x_960_){
_start:
{
lean_object* v_res_961_; 
v_res_961_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_AC_getTermOpIds_spec__0(v_00_u03b2_958_, v_x_959_, v_x_960_);
lean_dec_ref(v_x_960_);
lean_dec_ref(v_x_959_);
return v_res_961_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_AC_getTermOpIds_spec__0_spec__0(lean_object* v_00_u03b2_962_, lean_object* v_x_963_, size_t v_x_964_, lean_object* v_x_965_){
_start:
{
lean_object* v___x_966_; 
v___x_966_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_AC_getTermOpIds_spec__0_spec__0___redArg(v_x_963_, v_x_964_, v_x_965_);
return v___x_966_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_AC_getTermOpIds_spec__0_spec__0___boxed(lean_object* v_00_u03b2_967_, lean_object* v_x_968_, lean_object* v_x_969_, lean_object* v_x_970_){
_start:
{
size_t v_x_864__boxed_971_; lean_object* v_res_972_; 
v_x_864__boxed_971_ = lean_unbox_usize(v_x_969_);
lean_dec(v_x_969_);
v_res_972_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_AC_getTermOpIds_spec__0_spec__0(v_00_u03b2_967_, v_x_968_, v_x_864__boxed_971_, v_x_970_);
lean_dec_ref(v_x_970_);
lean_dec_ref(v_x_968_);
return v_res_972_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_AC_getTermOpIds_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_973_, lean_object* v_keys_974_, lean_object* v_vals_975_, lean_object* v_heq_976_, lean_object* v_k_977_, lean_object* v_miss_978_, size_t v_i_979_){
_start:
{
lean_object* v___x_980_; 
v___x_980_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_AC_getTermOpIds_spec__0_spec__0_spec__1___redArg(v_keys_974_, v_vals_975_, v_k_977_, v_miss_978_, v_i_979_);
return v___x_980_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_AC_getTermOpIds_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_981_, lean_object* v_keys_982_, lean_object* v_vals_983_, lean_object* v_heq_984_, lean_object* v_k_985_, lean_object* v_miss_986_, lean_object* v_i_987_){
_start:
{
size_t v_i_boxed_988_; lean_object* v_res_989_; 
v_i_boxed_988_ = lean_unbox_usize(v_i_987_);
lean_dec(v_i_987_);
v_res_989_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_AC_getTermOpIds_spec__0_spec__0_spec__1(v_00_u03b2_981_, v_keys_982_, v_vals_983_, v_heq_984_, v_k_985_, v_miss_986_, v_i_boxed_988_);
lean_dec(v_miss_986_);
lean_dec_ref(v_k_985_);
lean_dec_ref(v_vals_983_);
lean_dec_ref(v_keys_982_);
return v_res_989_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_go(lean_object* v_opId_990_, lean_object* v_a_991_){
_start:
{
if (!lean_is_scalar(v_a_991_))
{
lean_object* v_head_993_; lean_object* v_tail_994_; uint8_t v___x_995_; 
v_head_993_ = lean_ctor_get(v_a_991_, 0);
v_tail_994_ = lean_ctor_get(v_a_991_, 1);
v___x_995_ = lean_nat_dec_lt(v_opId_990_, v_head_993_);
if (v___x_995_ == 0)
{
lean_object* v___x_997_; uint8_t v_isShared_998_; uint8_t v_isSharedCheck_1007_; 
lean_inc(v_tail_994_);
lean_inc(v_head_993_);
v_isSharedCheck_1007_ = !lean_is_exclusive(v_a_991_);
if (v_isSharedCheck_1007_ == 0)
{
lean_object* v_unused_1008_; lean_object* v_unused_1009_; 
v_unused_1008_ = lean_ctor_get(v_a_991_, 1);
lean_dec(v_unused_1008_);
v_unused_1009_ = lean_ctor_get(v_a_991_, 0);
lean_dec(v_unused_1009_);
v___x_997_ = v_a_991_;
v_isShared_998_ = v_isSharedCheck_1007_;
goto v_resetjp_996_;
}
else
{
lean_dec(v_a_991_);
v___x_997_ = lean_box(0);
v_isShared_998_ = v_isSharedCheck_1007_;
goto v_resetjp_996_;
}
v_resetjp_996_:
{
uint8_t v___x_999_; 
v___x_999_ = lean_nat_dec_eq(v_opId_990_, v_head_993_);
if (v___x_999_ == 0)
{
lean_object* v___x_1000_; lean_object* v___x_1002_; 
v___x_1000_ = l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_go(v_opId_990_, v_tail_994_);
if (v_isShared_998_ == 0)
{
lean_ctor_set(v___x_997_, 1, v___x_1000_);
v___x_1002_ = v___x_997_;
goto v_reusejp_1001_;
}
else
{
lean_object* v_reuseFailAlloc_1003_; 
v_reuseFailAlloc_1003_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1003_, 0, v_head_993_);
lean_ctor_set(v_reuseFailAlloc_1003_, 1, v___x_1000_);
v___x_1002_ = v_reuseFailAlloc_1003_;
goto v_reusejp_1001_;
}
v_reusejp_1001_:
{
return v___x_1002_;
}
}
else
{
lean_object* v___x_1005_; 
lean_dec(v_head_993_);
if (v_isShared_998_ == 0)
{
lean_ctor_set(v___x_997_, 0, v_opId_990_);
v___x_1005_ = v___x_997_;
goto v_reusejp_1004_;
}
else
{
lean_object* v_reuseFailAlloc_1006_; 
v_reuseFailAlloc_1006_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1006_, 0, v_opId_990_);
lean_ctor_set(v_reuseFailAlloc_1006_, 1, v_tail_994_);
v___x_1005_ = v_reuseFailAlloc_1006_;
goto v_reusejp_1004_;
}
v_reusejp_1004_:
{
return v___x_1005_;
}
}
}
}
else
{
lean_object* v___x_1010_; 
v___x_1010_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1010_, 0, v_opId_990_);
lean_ctor_set(v___x_1010_, 1, v_a_991_);
return v___x_1010_;
}
}
else
{
lean_object* v___x_992_; 
v___x_992_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_992_, 0, v_opId_990_);
lean_ctor_set(v___x_992_, 1, v_a_991_);
return v___x_992_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_x_1011_, lean_object* v_x_1012_, lean_object* v_x_1013_, lean_object* v_x_1014_){
_start:
{
lean_object* v_ks_1015_; lean_object* v_vs_1016_; lean_object* v___x_1018_; uint8_t v_isShared_1019_; uint8_t v_isSharedCheck_1042_; 
v_ks_1015_ = lean_ctor_get(v_x_1011_, 0);
v_vs_1016_ = lean_ctor_get(v_x_1011_, 1);
v_isSharedCheck_1042_ = !lean_is_exclusive(v_x_1011_);
if (v_isSharedCheck_1042_ == 0)
{
v___x_1018_ = v_x_1011_;
v_isShared_1019_ = v_isSharedCheck_1042_;
goto v_resetjp_1017_;
}
else
{
lean_inc(v_vs_1016_);
lean_inc(v_ks_1015_);
lean_dec(v_x_1011_);
v___x_1018_ = lean_box(0);
v_isShared_1019_ = v_isSharedCheck_1042_;
goto v_resetjp_1017_;
}
v_resetjp_1017_:
{
lean_object* v___x_1020_; uint8_t v___x_1021_; 
v___x_1020_ = lean_array_get_size(v_ks_1015_);
v___x_1021_ = lean_nat_dec_lt(v_x_1012_, v___x_1020_);
if (v___x_1021_ == 0)
{
lean_object* v___x_1022_; lean_object* v___x_1023_; lean_object* v___x_1025_; 
lean_dec(v_x_1012_);
v___x_1022_ = lean_array_push(v_ks_1015_, v_x_1013_);
v___x_1023_ = lean_array_push(v_vs_1016_, v_x_1014_);
if (v_isShared_1019_ == 0)
{
lean_ctor_set(v___x_1018_, 1, v___x_1023_);
lean_ctor_set(v___x_1018_, 0, v___x_1022_);
v___x_1025_ = v___x_1018_;
goto v_reusejp_1024_;
}
else
{
lean_object* v_reuseFailAlloc_1026_; 
v_reuseFailAlloc_1026_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1026_, 0, v___x_1022_);
lean_ctor_set(v_reuseFailAlloc_1026_, 1, v___x_1023_);
v___x_1025_ = v_reuseFailAlloc_1026_;
goto v_reusejp_1024_;
}
v_reusejp_1024_:
{
return v___x_1025_;
}
}
else
{
lean_object* v_k_x27_1027_; size_t v___x_1028_; size_t v___x_1029_; uint8_t v___x_1030_; 
v_k_x27_1027_ = lean_array_fget_borrowed(v_ks_1015_, v_x_1012_);
v___x_1028_ = lean_ptr_addr(v_x_1013_);
v___x_1029_ = lean_ptr_addr(v_k_x27_1027_);
v___x_1030_ = lean_usize_dec_eq(v___x_1028_, v___x_1029_);
if (v___x_1030_ == 0)
{
lean_object* v___x_1032_; 
if (v_isShared_1019_ == 0)
{
v___x_1032_ = v___x_1018_;
goto v_reusejp_1031_;
}
else
{
lean_object* v_reuseFailAlloc_1036_; 
v_reuseFailAlloc_1036_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1036_, 0, v_ks_1015_);
lean_ctor_set(v_reuseFailAlloc_1036_, 1, v_vs_1016_);
v___x_1032_ = v_reuseFailAlloc_1036_;
goto v_reusejp_1031_;
}
v_reusejp_1031_:
{
lean_object* v___x_1033_; lean_object* v___x_1034_; 
v___x_1033_ = lean_unsigned_to_nat(1u);
v___x_1034_ = lean_nat_add(v_x_1012_, v___x_1033_);
lean_dec(v_x_1012_);
v_x_1011_ = v___x_1032_;
v_x_1012_ = v___x_1034_;
goto _start;
}
}
else
{
lean_object* v___x_1037_; lean_object* v___x_1038_; lean_object* v___x_1040_; 
v___x_1037_ = lean_array_fset(v_ks_1015_, v_x_1012_, v_x_1013_);
v___x_1038_ = lean_array_fset(v_vs_1016_, v_x_1012_, v_x_1014_);
lean_dec(v_x_1012_);
if (v_isShared_1019_ == 0)
{
lean_ctor_set(v___x_1018_, 1, v___x_1038_);
lean_ctor_set(v___x_1018_, 0, v___x_1037_);
v___x_1040_ = v___x_1018_;
goto v_reusejp_1039_;
}
else
{
lean_object* v_reuseFailAlloc_1041_; 
v_reuseFailAlloc_1041_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1041_, 0, v___x_1037_);
lean_ctor_set(v_reuseFailAlloc_1041_, 1, v___x_1038_);
v___x_1040_ = v_reuseFailAlloc_1041_;
goto v_reusejp_1039_;
}
v_reusejp_1039_:
{
return v___x_1040_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0_spec__0_spec__1___redArg(lean_object* v_n_1043_, lean_object* v_k_1044_, lean_object* v_v_1045_){
_start:
{
lean_object* v___x_1046_; lean_object* v___x_1047_; 
v___x_1046_ = lean_unsigned_to_nat(0u);
v___x_1047_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0_spec__0_spec__1_spec__2___redArg(v_n_1043_, v___x_1046_, v_k_1044_, v_v_1045_);
return v___x_1047_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_1048_; 
v___x_1048_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_1048_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0_spec__0___redArg(lean_object* v_x_1049_, size_t v_x_1050_, size_t v_x_1051_, lean_object* v_x_1052_, lean_object* v_x_1053_){
_start:
{
if (lean_ptr_tag(v_x_1049_) == 0)
{
lean_object* v_es_1054_; size_t v___x_1055_; size_t v___x_1056_; lean_object* v_j_1057_; lean_object* v___x_1058_; uint8_t v___x_1059_; 
v_es_1054_ = lean_ctor_get(v_x_1049_, 0);
v___x_1055_ = ((size_t)31ULL);
v___x_1056_ = lean_usize_land(v_x_1050_, v___x_1055_);
v_j_1057_ = lean_usize_to_nat(v___x_1056_);
v___x_1058_ = lean_array_get_size(v_es_1054_);
v___x_1059_ = lean_nat_dec_lt(v_j_1057_, v___x_1058_);
if (v___x_1059_ == 0)
{
lean_dec(v_j_1057_);
lean_dec(v_x_1053_);
lean_dec_ref(v_x_1052_);
return v_x_1049_;
}
else
{
lean_object* v___x_1061_; uint8_t v_isShared_1062_; uint8_t v_isSharedCheck_1101_; 
lean_inc_ref(v_es_1054_);
v_isSharedCheck_1101_ = !lean_is_exclusive(v_x_1049_);
if (v_isSharedCheck_1101_ == 0)
{
lean_object* v_unused_1102_; 
v_unused_1102_ = lean_ctor_get(v_x_1049_, 0);
lean_dec(v_unused_1102_);
v___x_1061_ = v_x_1049_;
v_isShared_1062_ = v_isSharedCheck_1101_;
goto v_resetjp_1060_;
}
else
{
lean_dec(v_x_1049_);
v___x_1061_ = lean_box(0);
v_isShared_1062_ = v_isSharedCheck_1101_;
goto v_resetjp_1060_;
}
v_resetjp_1060_:
{
lean_object* v_xs_1063_; lean_object* v_v_1064_; lean_object* v___x_1065_; lean_object* v_xs_x27_1066_; lean_object* v___y_1068_; 
v_xs_1063_ = lean_ensure_exclusive_array(v_es_1054_);
v_v_1064_ = lean_array_fget_borrowed(v_xs_1063_, v_j_1057_);
v___x_1065_ = lean_box(0);
v_xs_x27_1066_ = lean_array_fset_exclusive_no_dec(v_xs_1063_, v_j_1057_, v___x_1065_);
switch(lean_obj_tag(v_v_1064_))
{
case 0:
{
lean_object* v_key_1073_; lean_object* v_val_1074_; lean_object* v___x_1076_; uint8_t v_isShared_1077_; uint8_t v_isSharedCheck_1086_; 
v_key_1073_ = lean_ctor_get(v_v_1064_, 0);
v_val_1074_ = lean_ctor_get(v_v_1064_, 1);
v_isSharedCheck_1086_ = !lean_is_exclusive(v_v_1064_);
if (v_isSharedCheck_1086_ == 0)
{
v___x_1076_ = v_v_1064_;
v_isShared_1077_ = v_isSharedCheck_1086_;
goto v_resetjp_1075_;
}
else
{
lean_inc(v_val_1074_);
lean_inc(v_key_1073_);
lean_dec(v_v_1064_);
v___x_1076_ = lean_box(0);
v_isShared_1077_ = v_isSharedCheck_1086_;
goto v_resetjp_1075_;
}
v_resetjp_1075_:
{
size_t v___x_1078_; size_t v___x_1079_; uint8_t v___x_1080_; 
v___x_1078_ = lean_ptr_addr(v_x_1052_);
v___x_1079_ = lean_ptr_addr(v_key_1073_);
v___x_1080_ = lean_usize_dec_eq(v___x_1078_, v___x_1079_);
if (v___x_1080_ == 0)
{
lean_object* v___x_1081_; lean_object* v___x_1082_; 
lean_del_object(v___x_1076_);
v___x_1081_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1073_, v_val_1074_, v_x_1052_, v_x_1053_);
v___x_1082_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1082_, 0, v___x_1081_);
v___y_1068_ = v___x_1082_;
goto v___jp_1067_;
}
else
{
lean_object* v___x_1084_; 
lean_dec(v_val_1074_);
lean_dec(v_key_1073_);
if (v_isShared_1077_ == 0)
{
lean_ctor_set(v___x_1076_, 1, v_x_1053_);
lean_ctor_set(v___x_1076_, 0, v_x_1052_);
v___x_1084_ = v___x_1076_;
goto v_reusejp_1083_;
}
else
{
lean_object* v_reuseFailAlloc_1085_; 
v_reuseFailAlloc_1085_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1085_, 0, v_x_1052_);
lean_ctor_set(v_reuseFailAlloc_1085_, 1, v_x_1053_);
v___x_1084_ = v_reuseFailAlloc_1085_;
goto v_reusejp_1083_;
}
v_reusejp_1083_:
{
v___y_1068_ = v___x_1084_;
goto v___jp_1067_;
}
}
}
}
case 1:
{
lean_object* v_node_1087_; lean_object* v___x_1089_; uint8_t v_isShared_1090_; uint8_t v_isSharedCheck_1099_; 
v_node_1087_ = lean_ctor_get(v_v_1064_, 0);
v_isSharedCheck_1099_ = !lean_is_exclusive(v_v_1064_);
if (v_isSharedCheck_1099_ == 0)
{
v___x_1089_ = v_v_1064_;
v_isShared_1090_ = v_isSharedCheck_1099_;
goto v_resetjp_1088_;
}
else
{
lean_inc(v_node_1087_);
lean_dec(v_v_1064_);
v___x_1089_ = lean_box(0);
v_isShared_1090_ = v_isSharedCheck_1099_;
goto v_resetjp_1088_;
}
v_resetjp_1088_:
{
size_t v___x_1091_; size_t v___x_1092_; size_t v___x_1093_; size_t v___x_1094_; lean_object* v___x_1095_; lean_object* v___x_1097_; 
v___x_1091_ = ((size_t)5ULL);
v___x_1092_ = lean_usize_shift_right(v_x_1050_, v___x_1091_);
v___x_1093_ = ((size_t)1ULL);
v___x_1094_ = lean_usize_add(v_x_1051_, v___x_1093_);
v___x_1095_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0_spec__0___redArg(v_node_1087_, v___x_1092_, v___x_1094_, v_x_1052_, v_x_1053_);
if (v_isShared_1090_ == 0)
{
lean_ctor_set(v___x_1089_, 0, v___x_1095_);
v___x_1097_ = v___x_1089_;
goto v_reusejp_1096_;
}
else
{
lean_object* v_reuseFailAlloc_1098_; 
v_reuseFailAlloc_1098_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1098_, 0, v___x_1095_);
v___x_1097_ = v_reuseFailAlloc_1098_;
goto v_reusejp_1096_;
}
v_reusejp_1096_:
{
v___y_1068_ = v___x_1097_;
goto v___jp_1067_;
}
}
}
case 2:
{
lean_object* v___x_1100_; 
v___x_1100_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1100_, 0, v_x_1052_);
lean_ctor_set(v___x_1100_, 1, v_x_1053_);
v___y_1068_ = v___x_1100_;
goto v___jp_1067_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1067_:
{
lean_object* v___x_1069_; lean_object* v___x_1071_; 
v___x_1069_ = lean_array_fset(v_xs_x27_1066_, v_j_1057_, v___y_1068_);
lean_dec(v_j_1057_);
if (v_isShared_1062_ == 0)
{
lean_ctor_set(v___x_1061_, 0, v___x_1069_);
v___x_1071_ = v___x_1061_;
goto v_reusejp_1070_;
}
else
{
lean_object* v_reuseFailAlloc_1072_; 
v_reuseFailAlloc_1072_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1072_, 0, v___x_1069_);
v___x_1071_ = v_reuseFailAlloc_1072_;
goto v_reusejp_1070_;
}
v_reusejp_1070_:
{
return v___x_1071_;
}
}
}
}
}
else
{
lean_object* v_ks_1103_; lean_object* v_vs_1104_; lean_object* v___x_1106_; uint8_t v_isShared_1107_; uint8_t v_isSharedCheck_1122_; 
v_ks_1103_ = lean_ctor_get(v_x_1049_, 0);
v_vs_1104_ = lean_ctor_get(v_x_1049_, 1);
v_isSharedCheck_1122_ = !lean_is_exclusive(v_x_1049_);
if (v_isSharedCheck_1122_ == 0)
{
v___x_1106_ = v_x_1049_;
v_isShared_1107_ = v_isSharedCheck_1122_;
goto v_resetjp_1105_;
}
else
{
lean_inc(v_vs_1104_);
lean_inc(v_ks_1103_);
lean_dec(v_x_1049_);
v___x_1106_ = lean_box(0);
v_isShared_1107_ = v_isSharedCheck_1122_;
goto v_resetjp_1105_;
}
v_resetjp_1105_:
{
lean_object* v___x_1109_; 
if (v_isShared_1107_ == 0)
{
v___x_1109_ = v___x_1106_;
goto v_reusejp_1108_;
}
else
{
lean_object* v_reuseFailAlloc_1121_; 
v_reuseFailAlloc_1121_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1121_, 0, v_ks_1103_);
lean_ctor_set(v_reuseFailAlloc_1121_, 1, v_vs_1104_);
v___x_1109_ = v_reuseFailAlloc_1121_;
goto v_reusejp_1108_;
}
v_reusejp_1108_:
{
lean_object* v_newNode_1110_; size_t v___x_1111_; uint8_t v___x_1112_; 
v_newNode_1110_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0_spec__0_spec__1___redArg(v___x_1109_, v_x_1052_, v_x_1053_);
v___x_1111_ = ((size_t)7ULL);
v___x_1112_ = lean_usize_dec_le(v___x_1111_, v_x_1051_);
if (v___x_1112_ == 0)
{
lean_object* v___x_1113_; lean_object* v___x_1114_; uint8_t v___x_1115_; 
v___x_1113_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1110_);
v___x_1114_ = lean_unsigned_to_nat(4u);
v___x_1115_ = lean_nat_dec_lt(v___x_1113_, v___x_1114_);
lean_dec(v___x_1113_);
if (v___x_1115_ == 0)
{
lean_object* v_ks_1116_; lean_object* v_vs_1117_; lean_object* v___x_1118_; lean_object* v___x_1119_; lean_object* v___x_1120_; 
v_ks_1116_ = lean_ctor_get(v_newNode_1110_, 0);
lean_inc_ref(v_ks_1116_);
v_vs_1117_ = lean_ctor_get(v_newNode_1110_, 1);
lean_inc_ref(v_vs_1117_);
lean_dec_ref(v_newNode_1110_);
v___x_1118_ = lean_unsigned_to_nat(0u);
v___x_1119_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0_spec__0___redArg___closed__0);
v___x_1120_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0_spec__0_spec__2___redArg(v_x_1051_, v_ks_1116_, v_vs_1117_, v___x_1118_, v___x_1119_);
lean_dec_ref(v_vs_1117_);
lean_dec_ref(v_ks_1116_);
return v___x_1120_;
}
else
{
return v_newNode_1110_;
}
}
else
{
return v_newNode_1110_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0_spec__0_spec__2___redArg(size_t v_depth_1123_, lean_object* v_keys_1124_, lean_object* v_vals_1125_, lean_object* v_i_1126_, lean_object* v_entries_1127_){
_start:
{
lean_object* v___x_1128_; uint8_t v___x_1129_; 
v___x_1128_ = lean_array_get_size(v_keys_1124_);
v___x_1129_ = lean_nat_dec_lt(v_i_1126_, v___x_1128_);
if (v___x_1129_ == 0)
{
lean_dec(v_i_1126_);
return v_entries_1127_;
}
else
{
lean_object* v_k_1130_; lean_object* v_v_1131_; size_t v___x_1132_; size_t v___x_1133_; size_t v___x_1134_; uint64_t v___x_1135_; size_t v_h_1136_; size_t v___x_1137_; lean_object* v___x_1138_; size_t v___x_1139_; size_t v___x_1140_; size_t v___x_1141_; size_t v_h_1142_; lean_object* v___x_1143_; lean_object* v___x_1144_; 
v_k_1130_ = lean_array_fget_borrowed(v_keys_1124_, v_i_1126_);
v_v_1131_ = lean_array_fget_borrowed(v_vals_1125_, v_i_1126_);
v___x_1132_ = lean_ptr_addr(v_k_1130_);
v___x_1133_ = ((size_t)3ULL);
v___x_1134_ = lean_usize_shift_right(v___x_1132_, v___x_1133_);
v___x_1135_ = lean_usize_to_uint64(v___x_1134_);
v_h_1136_ = lean_uint64_to_usize(v___x_1135_);
v___x_1137_ = ((size_t)5ULL);
v___x_1138_ = lean_unsigned_to_nat(1u);
v___x_1139_ = ((size_t)1ULL);
v___x_1140_ = lean_usize_sub(v_depth_1123_, v___x_1139_);
v___x_1141_ = lean_usize_mul(v___x_1137_, v___x_1140_);
v_h_1142_ = lean_usize_shift_right(v_h_1136_, v___x_1141_);
v___x_1143_ = lean_nat_add(v_i_1126_, v___x_1138_);
lean_dec(v_i_1126_);
lean_inc(v_v_1131_);
lean_inc(v_k_1130_);
v___x_1144_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0_spec__0___redArg(v_entries_1127_, v_h_1142_, v_depth_1123_, v_k_1130_, v_v_1131_);
v_i_1126_ = v___x_1143_;
v_entries_1127_ = v___x_1144_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_depth_1146_, lean_object* v_keys_1147_, lean_object* v_vals_1148_, lean_object* v_i_1149_, lean_object* v_entries_1150_){
_start:
{
size_t v_depth_boxed_1151_; lean_object* v_res_1152_; 
v_depth_boxed_1151_ = lean_unbox_usize(v_depth_1146_);
lean_dec(v_depth_1146_);
v_res_1152_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0_spec__0_spec__2___redArg(v_depth_boxed_1151_, v_keys_1147_, v_vals_1148_, v_i_1149_, v_entries_1150_);
lean_dec_ref(v_vals_1148_);
lean_dec_ref(v_keys_1147_);
return v_res_1152_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0_spec__0___redArg___boxed(lean_object* v_x_1153_, lean_object* v_x_1154_, lean_object* v_x_1155_, lean_object* v_x_1156_, lean_object* v_x_1157_){
_start:
{
size_t v_x_443__boxed_1158_; size_t v_x_444__boxed_1159_; lean_object* v_res_1160_; 
v_x_443__boxed_1158_ = lean_unbox_usize(v_x_1154_);
lean_dec(v_x_1154_);
v_x_444__boxed_1159_ = lean_unbox_usize(v_x_1155_);
lean_dec(v_x_1155_);
v_res_1160_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0_spec__0___redArg(v_x_1153_, v_x_443__boxed_1158_, v_x_444__boxed_1159_, v_x_1156_, v_x_1157_);
return v_res_1160_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0___redArg(lean_object* v_x_1161_, lean_object* v_x_1162_, lean_object* v_x_1163_){
_start:
{
size_t v___x_1164_; size_t v___x_1165_; size_t v___x_1166_; uint64_t v___x_1167_; size_t v___x_1168_; size_t v___x_1169_; lean_object* v___x_1170_; 
v___x_1164_ = lean_ptr_addr(v_x_1162_);
v___x_1165_ = ((size_t)3ULL);
v___x_1166_ = lean_usize_shift_right(v___x_1164_, v___x_1165_);
v___x_1167_ = lean_usize_to_uint64(v___x_1166_);
v___x_1168_ = lean_uint64_to_usize(v___x_1167_);
v___x_1169_ = ((size_t)1ULL);
v___x_1170_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0_spec__0___redArg(v_x_1161_, v___x_1168_, v___x_1169_, v_x_1162_, v_x_1163_);
return v___x_1170_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId(lean_object* v_m_1171_, lean_object* v_e_1172_, lean_object* v_opId_1173_){
_start:
{
lean_object* v___x_1174_; 
v___x_1174_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_AC_getTermOpIds_spec__0___redArg(v_m_1171_, v_e_1172_);
if (lean_obj_tag(v___x_1174_) == 1)
{
lean_object* v_val_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; 
v_val_1175_ = lean_ctor_get(v___x_1174_, 0);
lean_inc(v_val_1175_);
lean_dec_ref_known(v___x_1174_, 1);
v___x_1176_ = l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_go(v_opId_1173_, v_val_1175_);
v___x_1177_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0___redArg(v_m_1171_, v_e_1172_, v___x_1176_);
return v___x_1177_;
}
else
{
lean_object* v___x_1178_; lean_object* v___x_1179_; lean_object* v___x_1180_; 
lean_dec(v___x_1174_);
v___x_1178_ = lean_box(0);
v___x_1179_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1179_, 0, v_opId_1173_);
lean_ctor_set(v___x_1179_, 1, v___x_1178_);
v___x_1180_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0___redArg(v_m_1171_, v_e_1172_, v___x_1179_);
return v___x_1180_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0(lean_object* v_00_u03b2_1181_, lean_object* v_x_1182_, lean_object* v_x_1183_, lean_object* v_x_1184_){
_start:
{
lean_object* v___x_1185_; 
v___x_1185_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0___redArg(v_x_1182_, v_x_1183_, v_x_1184_);
return v___x_1185_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0_spec__0(lean_object* v_00_u03b2_1186_, lean_object* v_x_1187_, size_t v_x_1188_, size_t v_x_1189_, lean_object* v_x_1190_, lean_object* v_x_1191_){
_start:
{
lean_object* v___x_1192_; 
v___x_1192_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0_spec__0___redArg(v_x_1187_, v_x_1188_, v_x_1189_, v_x_1190_, v_x_1191_);
return v___x_1192_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1193_, lean_object* v_x_1194_, lean_object* v_x_1195_, lean_object* v_x_1196_, lean_object* v_x_1197_, lean_object* v_x_1198_){
_start:
{
size_t v_x_646__boxed_1199_; size_t v_x_647__boxed_1200_; lean_object* v_res_1201_; 
v_x_646__boxed_1199_ = lean_unbox_usize(v_x_1195_);
lean_dec(v_x_1195_);
v_x_647__boxed_1200_ = lean_unbox_usize(v_x_1196_);
lean_dec(v_x_1196_);
v_res_1201_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0_spec__0(v_00_u03b2_1193_, v_x_1194_, v_x_646__boxed_1199_, v_x_647__boxed_1200_, v_x_1197_, v_x_1198_);
return v_res_1201_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1202_, lean_object* v_n_1203_, lean_object* v_k_1204_, lean_object* v_v_1205_){
_start:
{
lean_object* v___x_1206_; 
v___x_1206_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0_spec__0_spec__1___redArg(v_n_1203_, v_k_1204_, v_v_1205_);
return v___x_1206_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_1207_, size_t v_depth_1208_, lean_object* v_keys_1209_, lean_object* v_vals_1210_, lean_object* v_heq_1211_, lean_object* v_i_1212_, lean_object* v_entries_1213_){
_start:
{
lean_object* v___x_1214_; 
v___x_1214_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0_spec__0_spec__2___redArg(v_depth_1208_, v_keys_1209_, v_vals_1210_, v_i_1212_, v_entries_1213_);
return v___x_1214_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_1215_, lean_object* v_depth_1216_, lean_object* v_keys_1217_, lean_object* v_vals_1218_, lean_object* v_heq_1219_, lean_object* v_i_1220_, lean_object* v_entries_1221_){
_start:
{
size_t v_depth_boxed_1222_; lean_object* v_res_1223_; 
v_depth_boxed_1222_ = lean_unbox_usize(v_depth_1216_);
lean_dec(v_depth_1216_);
v_res_1223_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0_spec__0_spec__2(v_00_u03b2_1215_, v_depth_boxed_1222_, v_keys_1217_, v_vals_1218_, v_heq_1219_, v_i_1220_, v_entries_1221_);
lean_dec_ref(v_vals_1218_);
lean_dec_ref(v_keys_1217_);
return v_res_1223_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_1224_, lean_object* v_x_1225_, lean_object* v_x_1226_, lean_object* v_x_1227_, lean_object* v_x_1228_){
_start:
{
lean_object* v___x_1229_; 
v___x_1229_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0_spec__0_spec__1_spec__2___redArg(v_x_1225_, v_x_1226_, v_x_1227_, v_x_1228_);
return v___x_1229_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_addTermOpId___redArg___lam__0(lean_object* v_e_1230_, lean_object* v_a_1231_, lean_object* v_s_1232_){
_start:
{
lean_object* v_structs_1233_; lean_object* v_opIdOf_1234_; lean_object* v_exprToOpIds_1235_; lean_object* v_steps_1236_; lean_object* v___x_1238_; uint8_t v_isShared_1239_; uint8_t v_isSharedCheck_1244_; 
v_structs_1233_ = lean_ctor_get(v_s_1232_, 0);
v_opIdOf_1234_ = lean_ctor_get(v_s_1232_, 1);
v_exprToOpIds_1235_ = lean_ctor_get(v_s_1232_, 2);
v_steps_1236_ = lean_ctor_get(v_s_1232_, 3);
v_isSharedCheck_1244_ = !lean_is_exclusive(v_s_1232_);
if (v_isSharedCheck_1244_ == 0)
{
v___x_1238_ = v_s_1232_;
v_isShared_1239_ = v_isSharedCheck_1244_;
goto v_resetjp_1237_;
}
else
{
lean_inc(v_steps_1236_);
lean_inc(v_exprToOpIds_1235_);
lean_inc(v_opIdOf_1234_);
lean_inc(v_structs_1233_);
lean_dec(v_s_1232_);
v___x_1238_ = lean_box(0);
v_isShared_1239_ = v_isSharedCheck_1244_;
goto v_resetjp_1237_;
}
v_resetjp_1237_:
{
lean_object* v___x_1240_; lean_object* v___x_1242_; 
lean_inc(v_a_1231_);
v___x_1240_ = l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId(v_exprToOpIds_1235_, v_e_1230_, v_a_1231_);
if (v_isShared_1239_ == 0)
{
lean_ctor_set(v___x_1238_, 2, v___x_1240_);
v___x_1242_ = v___x_1238_;
goto v_reusejp_1241_;
}
else
{
lean_object* v_reuseFailAlloc_1243_; 
v_reuseFailAlloc_1243_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1243_, 0, v_structs_1233_);
lean_ctor_set(v_reuseFailAlloc_1243_, 1, v_opIdOf_1234_);
lean_ctor_set(v_reuseFailAlloc_1243_, 2, v___x_1240_);
lean_ctor_set(v_reuseFailAlloc_1243_, 3, v_steps_1236_);
v___x_1242_ = v_reuseFailAlloc_1243_;
goto v_reusejp_1241_;
}
v_reusejp_1241_:
{
return v___x_1242_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_addTermOpId___redArg___lam__0___boxed(lean_object* v_e_1245_, lean_object* v_a_1246_, lean_object* v_s_1247_){
_start:
{
lean_object* v_res_1248_; 
v_res_1248_ = l_Lean_Meta_Grind_AC_addTermOpId___redArg___lam__0(v_e_1245_, v_a_1246_, v_s_1247_);
lean_dec(v_a_1246_);
return v_res_1248_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_addTermOpId___redArg(lean_object* v_e_1249_, lean_object* v_a_1250_, lean_object* v_a_1251_){
_start:
{
lean_object* v___f_1253_; lean_object* v___x_1254_; 
lean_inc(v_a_1250_);
v___f_1253_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_AC_addTermOpId___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1253_, 0, v_e_1249_);
lean_closure_set(v___f_1253_, 1, v_a_1250_);
v___x_1254_ = l_Lean_Meta_Grind_AC_acExt;
return l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_1254_, v___f_1253_, v_a_1251_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_addTermOpId___redArg___boxed(lean_object* v_e_1257_, lean_object* v_a_1258_, lean_object* v_a_1259_, lean_object* v_a_1260_){
_start:
{
lean_object* v_res_1261_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_addTermOpId___redArg(v_e_1257_, v_a_1258_, v_a_1259_);
v_res_1261_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1261_, 0, _res.v0);
}
lean_dec(v_a_1259_);
lean_dec(v_a_1258_);
return v_res_1261_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_addTermOpId(lean_object* v_e_1262_, lean_object* v_a_1263_, lean_object* v_a_1264_, lean_object* v_a_1265_, lean_object* v_a_1266_, lean_object* v_a_1267_, lean_object* v_a_1268_, lean_object* v_a_1269_, lean_object* v_a_1270_, lean_object* v_a_1271_, lean_object* v_a_1272_, lean_object* v_a_1273_){
_start:
{
return l_Lean_Meta_Grind_AC_addTermOpId___redArg(v_e_1262_, v_a_1263_, v_a_1264_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_addTermOpId___boxed(lean_object* v_e_1277_, lean_object* v_a_1278_, lean_object* v_a_1279_, lean_object* v_a_1280_, lean_object* v_a_1281_, lean_object* v_a_1282_, lean_object* v_a_1283_, lean_object* v_a_1284_, lean_object* v_a_1285_, lean_object* v_a_1286_, lean_object* v_a_1287_, lean_object* v_a_1288_, lean_object* v_a_1289_){
_start:
{
lean_object* v_res_1290_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_addTermOpId(v_e_1277_, v_a_1278_, v_a_1279_, v_a_1280_, v_a_1281_, v_a_1282_, v_a_1283_, v_a_1284_, v_a_1285_, v_a_1286_, v_a_1287_, v_a_1288_);
v_res_1290_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1290_, 0, _res.v0);
}
lean_dec(v_a_1288_);
lean_dec_ref(v_a_1287_);
lean_dec(v_a_1286_);
lean_dec_ref(v_a_1285_);
lean_dec(v_a_1284_);
lean_dec_ref(v_a_1283_);
lean_dec(v_a_1282_);
lean_dec_ref(v_a_1281_);
lean_dec(v_a_1280_);
lean_dec(v_a_1279_);
lean_dec(v_a_1278_);
return v_res_1290_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_mkVar___lam__0(lean_object* v_e_1291_, lean_object* v_size_1292_, lean_object* v_s_1293_){
_start:
{
lean_object* v_id_1294_; lean_object* v_type_1295_; lean_object* v_u_1296_; lean_object* v_op_1297_; lean_object* v_neutral_x3f_1298_; lean_object* v_assocInst_1299_; lean_object* v_idempotentInst_x3f_1300_; lean_object* v_commInst_x3f_1301_; lean_object* v_neutralInst_x3f_1302_; lean_object* v_nextId_1303_; lean_object* v_vars_1304_; lean_object* v_varMap_1305_; lean_object* v_denote_1306_; lean_object* v_denoteEntries_1307_; lean_object* v_queue_1308_; lean_object* v_basis_1309_; lean_object* v_diseqs_1310_; uint8_t v_recheck_1311_; lean_object* v___x_1313_; uint8_t v_isShared_1314_; uint8_t v_isSharedCheck_1320_; 
v_id_1294_ = lean_ctor_get(v_s_1293_, 0);
v_type_1295_ = lean_ctor_get(v_s_1293_, 1);
v_u_1296_ = lean_ctor_get(v_s_1293_, 2);
v_op_1297_ = lean_ctor_get(v_s_1293_, 3);
v_neutral_x3f_1298_ = lean_ctor_get(v_s_1293_, 4);
v_assocInst_1299_ = lean_ctor_get(v_s_1293_, 5);
v_idempotentInst_x3f_1300_ = lean_ctor_get(v_s_1293_, 6);
v_commInst_x3f_1301_ = lean_ctor_get(v_s_1293_, 7);
v_neutralInst_x3f_1302_ = lean_ctor_get(v_s_1293_, 8);
v_nextId_1303_ = lean_ctor_get(v_s_1293_, 9);
v_vars_1304_ = lean_ctor_get(v_s_1293_, 10);
v_varMap_1305_ = lean_ctor_get(v_s_1293_, 11);
v_denote_1306_ = lean_ctor_get(v_s_1293_, 12);
v_denoteEntries_1307_ = lean_ctor_get(v_s_1293_, 13);
v_queue_1308_ = lean_ctor_get(v_s_1293_, 14);
v_basis_1309_ = lean_ctor_get(v_s_1293_, 15);
v_diseqs_1310_ = lean_ctor_get(v_s_1293_, 16);
v_recheck_1311_ = lean_ctor_get_uint8(v_s_1293_, sizeof(void*)*17);
v_isSharedCheck_1320_ = !lean_is_exclusive(v_s_1293_);
if (v_isSharedCheck_1320_ == 0)
{
v___x_1313_ = v_s_1293_;
v_isShared_1314_ = v_isSharedCheck_1320_;
goto v_resetjp_1312_;
}
else
{
lean_inc(v_diseqs_1310_);
lean_inc(v_basis_1309_);
lean_inc(v_queue_1308_);
lean_inc(v_denoteEntries_1307_);
lean_inc(v_denote_1306_);
lean_inc(v_varMap_1305_);
lean_inc(v_vars_1304_);
lean_inc(v_nextId_1303_);
lean_inc(v_neutralInst_x3f_1302_);
lean_inc(v_commInst_x3f_1301_);
lean_inc(v_idempotentInst_x3f_1300_);
lean_inc(v_assocInst_1299_);
lean_inc(v_neutral_x3f_1298_);
lean_inc(v_op_1297_);
lean_inc(v_u_1296_);
lean_inc(v_type_1295_);
lean_inc(v_id_1294_);
lean_dec(v_s_1293_);
v___x_1313_ = lean_box(0);
v_isShared_1314_ = v_isSharedCheck_1320_;
goto v_resetjp_1312_;
}
v_resetjp_1312_:
{
lean_object* v___x_1315_; lean_object* v___x_1316_; lean_object* v___x_1318_; 
lean_inc_ref(v_e_1291_);
v___x_1315_ = l_Lean_PersistentArray_push___redArg(v_vars_1304_, v_e_1291_);
v___x_1316_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0___redArg(v_varMap_1305_, v_e_1291_, v_size_1292_);
if (v_isShared_1314_ == 0)
{
lean_ctor_set(v___x_1313_, 11, v___x_1316_);
lean_ctor_set(v___x_1313_, 10, v___x_1315_);
v___x_1318_ = v___x_1313_;
goto v_reusejp_1317_;
}
else
{
lean_object* v_reuseFailAlloc_1319_; 
v_reuseFailAlloc_1319_ = lean_alloc_ctor(0, 17, 1);
lean_ctor_set(v_reuseFailAlloc_1319_, 0, v_id_1294_);
lean_ctor_set(v_reuseFailAlloc_1319_, 1, v_type_1295_);
lean_ctor_set(v_reuseFailAlloc_1319_, 2, v_u_1296_);
lean_ctor_set(v_reuseFailAlloc_1319_, 3, v_op_1297_);
lean_ctor_set(v_reuseFailAlloc_1319_, 4, v_neutral_x3f_1298_);
lean_ctor_set(v_reuseFailAlloc_1319_, 5, v_assocInst_1299_);
lean_ctor_set(v_reuseFailAlloc_1319_, 6, v_idempotentInst_x3f_1300_);
lean_ctor_set(v_reuseFailAlloc_1319_, 7, v_commInst_x3f_1301_);
lean_ctor_set(v_reuseFailAlloc_1319_, 8, v_neutralInst_x3f_1302_);
lean_ctor_set(v_reuseFailAlloc_1319_, 9, v_nextId_1303_);
lean_ctor_set(v_reuseFailAlloc_1319_, 10, v___x_1315_);
lean_ctor_set(v_reuseFailAlloc_1319_, 11, v___x_1316_);
lean_ctor_set(v_reuseFailAlloc_1319_, 12, v_denote_1306_);
lean_ctor_set(v_reuseFailAlloc_1319_, 13, v_denoteEntries_1307_);
lean_ctor_set(v_reuseFailAlloc_1319_, 14, v_queue_1308_);
lean_ctor_set(v_reuseFailAlloc_1319_, 15, v_basis_1309_);
lean_ctor_set(v_reuseFailAlloc_1319_, 16, v_diseqs_1310_);
lean_ctor_set_uint8(v_reuseFailAlloc_1319_, sizeof(void*)*17, v_recheck_1311_);
v___x_1318_ = v_reuseFailAlloc_1319_;
goto v_reusejp_1317_;
}
v_reusejp_1317_:
{
return v___x_1318_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_mkVar(lean_object* v_e_1321_, lean_object* v_a_1322_, lean_object* v_a_1323_, lean_object* v_a_1324_, lean_object* v_a_1325_, lean_object* v_a_1326_, lean_object* v_a_1327_, lean_object* v_a_1328_, lean_object* v_a_1329_, lean_object* v_a_1330_, lean_object* v_a_1331_, lean_object* v_a_1332_){
_start:
{
lean_object* v___y_1334_; uint8_t v___y_1335_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_ACM_getStruct(v_a_1322_, v_a_1323_, v_a_1324_, v_a_1325_, v_a_1326_, v_a_1327_, v_a_1328_, v_a_1329_, v_a_1330_, v_a_1331_, v_a_1332_);
v___y_1334_ = _res.v0;
v___y_1335_ = _res.v1;
}
if (v___y_1335_ == 0)
{
lean_object* v_vars_1336_; lean_object* v_varMap_1337_; lean_object* v___x_1338_; 
v_vars_1336_ = lean_ctor_get(v___y_1334_, 10);
lean_inc_ref(v_vars_1336_);
v_varMap_1337_ = lean_ctor_get(v___y_1334_, 11);
lean_inc_ref(v_varMap_1337_);
lean_dec(v___y_1334_);
v___x_1338_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_AC_getTermOpIds_spec__0___redArg(v_varMap_1337_, v_e_1321_);
lean_dec_ref(v_varMap_1337_);
if (lean_obj_tag(v___x_1338_) == 1)
{
lean_object* v_val_1339_; uint8_t v_tag_1340_; 
lean_dec_ref(v_vars_1336_);
lean_dec_ref(v_e_1321_);
v_val_1339_ = lean_ctor_get(v___x_1338_, 0);
lean_inc(v_val_1339_);
lean_dec_ref_known(v___x_1338_, 1);
v_tag_1340_ = 0;
struct lean_results_1 _res = {v_val_1339_, v_tag_1340_};
return _res;
}
else
{
lean_object* v_size_1341_; lean_object* v___f_1342_; lean_object* v___y_1343_; uint8_t v___y_1344_; 
lean_dec(v___x_1338_);
v_size_1341_ = lean_ctor_get(v_vars_1336_, 2);
lean_inc_n(v_size_1341_, 2);
lean_dec_ref(v_vars_1336_);
lean_inc_ref(v_e_1321_);
v___f_1342_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_AC_mkVar___lam__0), 3, 2);
lean_closure_set(v___f_1342_, 0, v_e_1321_);
lean_closure_set(v___f_1342_, 1, v_size_1341_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_modifyStruct___redArg(v___f_1342_, v_a_1322_, v_a_1323_);
v___y_1343_ = _res.v0;
v___y_1344_ = _res.v1;
}
if (v___y_1344_ == 0)
{
lean_object* v___y_1345_; uint8_t v___y_1346_; 
lean_dec(v___y_1343_);
lean_inc_ref(v_e_1321_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_addTermOpId___redArg(v_e_1321_, v_a_1322_, v_a_1323_);
v___y_1345_ = _res.v0;
v___y_1346_ = _res.v1;
}
if (v___y_1346_ == 0)
{
lean_object* v___x_1347_; lean_object* v___y_1348_; uint8_t v___y_1349_; 
lean_dec(v___y_1345_);
v___x_1347_ = l_Lean_Meta_Grind_AC_acExt;
{
struct lean_results_1 _res = l_Lean_Meta_Grind_SolverExtension_markTerm___redArg(v___x_1347_, v_e_1321_, v_a_1323_, v_a_1324_, v_a_1325_, v_a_1326_, v_a_1327_, v_a_1328_, v_a_1329_, v_a_1330_, v_a_1331_, v_a_1332_);
v___y_1348_ = _res.v0;
v___y_1349_ = _res.v1;
}
if (v___y_1349_ == 0)
{
uint8_t v_tag_1350_; 
lean_dec(v___y_1348_);
v_tag_1350_ = 0;
struct lean_results_1 _res = {v_size_1341_, v_tag_1350_};
return _res;
}
else
{
uint8_t v_tag_1351_; 
lean_dec(v_size_1341_);
v_tag_1351_ = 1;
struct lean_results_1 _res = {v___y_1348_, v_tag_1351_};
return _res;
}
}
else
{
uint8_t v_tag_1352_; 
lean_dec(v_size_1341_);
lean_dec_ref(v_e_1321_);
v_tag_1352_ = 1;
struct lean_results_1 _res = {v___y_1345_, v_tag_1352_};
return _res;
}
}
else
{
uint8_t v_tag_1353_; 
lean_dec(v_size_1341_);
lean_dec_ref(v_e_1321_);
v_tag_1353_ = 1;
struct lean_results_1 _res = {v___y_1343_, v_tag_1353_};
return _res;
}
}
}
else
{
uint8_t v_tag_1354_; 
lean_dec_ref(v_e_1321_);
v_tag_1354_ = 1;
struct lean_results_1 _res = {v___y_1334_, v_tag_1354_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_mkVar___boxed(lean_object* v_e_1355_, lean_object* v_a_1356_, lean_object* v_a_1357_, lean_object* v_a_1358_, lean_object* v_a_1359_, lean_object* v_a_1360_, lean_object* v_a_1361_, lean_object* v_a_1362_, lean_object* v_a_1363_, lean_object* v_a_1364_, lean_object* v_a_1365_, lean_object* v_a_1366_, lean_object* v_a_1367_){
_start:
{
lean_object* v_res_1368_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_mkVar(v_e_1355_, v_a_1356_, v_a_1357_, v_a_1358_, v_a_1359_, v_a_1360_, v_a_1361_, v_a_1362_, v_a_1363_, v_a_1364_, v_a_1365_, v_a_1366_);
v_res_1368_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1368_, 0, _res.v0);
}
lean_dec(v_a_1366_);
lean_dec_ref(v_a_1365_);
lean_dec(v_a_1364_);
lean_dec_ref(v_a_1363_);
lean_dec(v_a_1362_);
lean_dec_ref(v_a_1361_);
lean_dec(v_a_1360_);
lean_dec_ref(v_a_1359_);
lean_dec(v_a_1358_);
lean_dec(v_a_1357_);
lean_dec(v_a_1356_);
return v_res_1368_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateExprMVars___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go_spec__1___redArg(lean_object* v_e_1369_, lean_object* v___y_1370_){
_start:
{
lean_object* v___x_1372_; lean_object* v_mctx_1373_; lean_object* v___x_1374_; lean_object* v_fst_1375_; lean_object* v_snd_1376_; lean_object* v___x_1377_; lean_object* v_cache_1378_; lean_object* v_zetaDeltaFVarIds_1379_; lean_object* v_postponed_1380_; lean_object* v_diag_1381_; lean_object* v___x_1383_; uint8_t v_isShared_1384_; uint8_t v_isSharedCheck_1390_; 
v___x_1372_ = lean_st_ref_get(v___y_1370_);
v_mctx_1373_ = lean_ctor_get(v___x_1372_, 0);
lean_inc_ref(v_mctx_1373_);
lean_dec(v___x_1372_);
v___x_1374_ = lean_instantiate_expr_mvars(v_mctx_1373_, v_e_1369_);
v_fst_1375_ = lean_ctor_get(v___x_1374_, 0);
lean_inc(v_fst_1375_);
v_snd_1376_ = lean_ctor_get(v___x_1374_, 1);
lean_inc(v_snd_1376_);
lean_dec_ref(v___x_1374_);
v___x_1377_ = lean_st_ref_take(v___y_1370_);
v_cache_1378_ = lean_ctor_get(v___x_1377_, 1);
v_zetaDeltaFVarIds_1379_ = lean_ctor_get(v___x_1377_, 2);
v_postponed_1380_ = lean_ctor_get(v___x_1377_, 3);
v_diag_1381_ = lean_ctor_get(v___x_1377_, 4);
v_isSharedCheck_1390_ = !lean_is_exclusive(v___x_1377_);
if (v_isSharedCheck_1390_ == 0)
{
lean_object* v_unused_1391_; 
v_unused_1391_ = lean_ctor_get(v___x_1377_, 0);
lean_dec(v_unused_1391_);
v___x_1383_ = v___x_1377_;
v_isShared_1384_ = v_isSharedCheck_1390_;
goto v_resetjp_1382_;
}
else
{
lean_inc(v_diag_1381_);
lean_inc(v_postponed_1380_);
lean_inc(v_zetaDeltaFVarIds_1379_);
lean_inc(v_cache_1378_);
lean_dec(v___x_1377_);
v___x_1383_ = lean_box(0);
v_isShared_1384_ = v_isSharedCheck_1390_;
goto v_resetjp_1382_;
}
v_resetjp_1382_:
{
lean_object* v___x_1386_; 
if (v_isShared_1384_ == 0)
{
lean_ctor_set(v___x_1383_, 0, v_fst_1375_);
v___x_1386_ = v___x_1383_;
goto v_reusejp_1385_;
}
else
{
lean_object* v_reuseFailAlloc_1389_; 
v_reuseFailAlloc_1389_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1389_, 0, v_fst_1375_);
lean_ctor_set(v_reuseFailAlloc_1389_, 1, v_cache_1378_);
lean_ctor_set(v_reuseFailAlloc_1389_, 2, v_zetaDeltaFVarIds_1379_);
lean_ctor_set(v_reuseFailAlloc_1389_, 3, v_postponed_1380_);
lean_ctor_set(v_reuseFailAlloc_1389_, 4, v_diag_1381_);
v___x_1386_ = v_reuseFailAlloc_1389_;
goto v_reusejp_1385_;
}
v_reusejp_1385_:
{
lean_object* v___x_1387_; uint8_t v_tag_1388_; 
v___x_1387_ = lean_st_ref_put(v___y_1370_, v___x_1386_);
v_tag_1388_ = 0;
struct lean_results_1 _res = {v_snd_1376_, v_tag_1388_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateExprMVars___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go_spec__1___redArg___boxed(lean_object* v_e_1392_, lean_object* v___y_1393_, lean_object* v___y_1394_){
_start:
{
lean_object* v_res_1395_; 
{
struct lean_results_1 _res = l_Lean_instantiateExprMVars___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go_spec__1___redArg(v_e_1392_, v___y_1393_);
v_res_1395_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1395_, 0, _res.v0);
}
lean_dec(v___y_1393_);
return v_res_1395_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateExprMVars___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go_spec__1(lean_object* v_e_1396_, lean_object* v___y_1397_, lean_object* v___y_1398_, lean_object* v___y_1399_, lean_object* v___y_1400_, lean_object* v___y_1401_, lean_object* v___y_1402_, lean_object* v___y_1403_, lean_object* v___y_1404_, lean_object* v___y_1405_, lean_object* v___y_1406_){
_start:
{
return l_Lean_instantiateExprMVars___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go_spec__1___redArg(v_e_1396_, v___y_1404_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateExprMVars___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go_spec__1___boxed(lean_object* v_e_1410_, lean_object* v___y_1411_, lean_object* v___y_1412_, lean_object* v___y_1413_, lean_object* v___y_1414_, lean_object* v___y_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_, lean_object* v___y_1418_, lean_object* v___y_1419_, lean_object* v___y_1420_, lean_object* v___y_1421_){
_start:
{
lean_object* v_res_1422_; 
{
struct lean_results_1 _res = l_Lean_instantiateExprMVars___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go_spec__1(v_e_1410_, v___y_1411_, v___y_1412_, v___y_1413_, v___y_1414_, v___y_1415_, v___y_1416_, v___y_1417_, v___y_1418_, v___y_1419_, v___y_1420_);
v_res_1422_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1422_, 0, _res.v0);
}
lean_dec(v___y_1420_);
lean_dec_ref(v___y_1419_);
lean_dec(v___y_1418_);
lean_dec_ref(v___y_1417_);
lean_dec(v___y_1416_);
lean_dec_ref(v___y_1415_);
lean_dec(v___y_1414_);
lean_dec_ref(v___y_1413_);
lean_dec(v___y_1412_);
lean_dec(v___y_1411_);
return v_res_1422_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___lam__0___closed__0(void){
_start:
{
lean_object* v___x_1423_; lean_object* v___x_1424_; lean_object* v___x_1425_; 
v___x_1423_ = lean_unsigned_to_nat(32u);
v___x_1424_ = lean_mk_empty_array_with_capacity(v___x_1423_);
v___x_1425_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1425_, 0, v___x_1424_);
return v___x_1425_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___lam__0___closed__1(void){
_start:
{
size_t v___x_1426_; lean_object* v___x_1427_; lean_object* v___x_1428_; lean_object* v___x_1429_; lean_object* v___x_1430_; lean_object* v___x_1431_; 
v___x_1426_ = ((size_t)5ULL);
v___x_1427_ = lean_unsigned_to_nat(0u);
v___x_1428_ = lean_unsigned_to_nat(32u);
v___x_1429_ = lean_mk_empty_array_with_capacity(v___x_1428_);
v___x_1430_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___lam__0___closed__0, &l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___lam__0___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___lam__0___closed__0);
v___x_1431_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1431_, 0, v___x_1430_);
lean_ctor_set(v___x_1431_, 1, v___x_1429_);
lean_ctor_set(v___x_1431_, 2, v___x_1427_);
lean_ctor_set(v___x_1431_, 3, v___x_1427_);
lean_ctor_set_usize(v___x_1431_, 4, v___x_1426_);
return v___x_1431_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___lam__0___closed__2(void){
_start:
{
lean_object* v___x_1432_; 
v___x_1432_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1432_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___lam__0___closed__3(void){
_start:
{
lean_object* v___x_1433_; lean_object* v___x_1434_; 
v___x_1433_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___lam__0___closed__2, &l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___lam__0___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___lam__0___closed__2);
v___x_1434_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1434_, 0, v___x_1433_);
return v___x_1434_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___lam__0(lean_object* v___x_1435_, lean_object* v_binderType_1436_, lean_object* v_a_1437_, lean_object* v_op_1438_, lean_object* v_snd_1439_, lean_object* v_val_1440_, lean_object* v_a_1441_, lean_object* v_a_1442_, lean_object* v_fst_1443_, uint8_t v_a_1444_, lean_object* v_s_1445_){
_start:
{
lean_object* v_structs_1446_; lean_object* v_opIdOf_1447_; lean_object* v_exprToOpIds_1448_; lean_object* v_steps_1449_; lean_object* v___x_1451_; uint8_t v_isShared_1452_; uint8_t v_isSharedCheck_1463_; 
v_structs_1446_ = lean_ctor_get(v_s_1445_, 0);
v_opIdOf_1447_ = lean_ctor_get(v_s_1445_, 1);
v_exprToOpIds_1448_ = lean_ctor_get(v_s_1445_, 2);
v_steps_1449_ = lean_ctor_get(v_s_1445_, 3);
v_isSharedCheck_1463_ = !lean_is_exclusive(v_s_1445_);
if (v_isSharedCheck_1463_ == 0)
{
v___x_1451_ = v_s_1445_;
v_isShared_1452_ = v_isSharedCheck_1463_;
goto v_resetjp_1450_;
}
else
{
lean_inc(v_steps_1449_);
lean_inc(v_exprToOpIds_1448_);
lean_inc(v_opIdOf_1447_);
lean_inc(v_structs_1446_);
lean_dec(v_s_1445_);
v___x_1451_ = lean_box(0);
v_isShared_1452_ = v_isSharedCheck_1463_;
goto v_resetjp_1450_;
}
v_resetjp_1450_:
{
lean_object* v___x_1453_; lean_object* v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; lean_object* v___x_1459_; lean_object* v___x_1461_; 
v___x_1453_ = lean_unsigned_to_nat(0u);
v___x_1454_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___lam__0___closed__1, &l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___lam__0___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___lam__0___closed__1);
v___x_1455_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___lam__0___closed__3, &l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___lam__0___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___lam__0___closed__3);
v___x_1456_ = lean_box(1);
v___x_1457_ = lean_box(0);
v___x_1458_ = lean_alloc_ctor(0, 17, 1);
lean_ctor_set(v___x_1458_, 0, v___x_1435_);
lean_ctor_set(v___x_1458_, 1, v_binderType_1436_);
lean_ctor_set(v___x_1458_, 2, v_a_1437_);
lean_ctor_set(v___x_1458_, 3, v_op_1438_);
lean_ctor_set(v___x_1458_, 4, v_snd_1439_);
lean_ctor_set(v___x_1458_, 5, v_val_1440_);
lean_ctor_set(v___x_1458_, 6, v_a_1441_);
lean_ctor_set(v___x_1458_, 7, v_a_1442_);
lean_ctor_set(v___x_1458_, 8, v_fst_1443_);
lean_ctor_set(v___x_1458_, 9, v___x_1453_);
lean_ctor_set(v___x_1458_, 10, v___x_1454_);
lean_ctor_set(v___x_1458_, 11, v___x_1455_);
lean_ctor_set(v___x_1458_, 12, v___x_1455_);
lean_ctor_set(v___x_1458_, 13, v___x_1454_);
lean_ctor_set(v___x_1458_, 14, v___x_1456_);
lean_ctor_set(v___x_1458_, 15, v___x_1457_);
lean_ctor_set(v___x_1458_, 16, v___x_1454_);
lean_ctor_set_uint8(v___x_1458_, sizeof(void*)*17, v_a_1444_);
v___x_1459_ = lean_array_push(v_structs_1446_, v___x_1458_);
if (v_isShared_1452_ == 0)
{
lean_ctor_set(v___x_1451_, 0, v___x_1459_);
v___x_1461_ = v___x_1451_;
goto v_reusejp_1460_;
}
else
{
lean_object* v_reuseFailAlloc_1462_; 
v_reuseFailAlloc_1462_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1462_, 0, v___x_1459_);
lean_ctor_set(v_reuseFailAlloc_1462_, 1, v_opIdOf_1447_);
lean_ctor_set(v_reuseFailAlloc_1462_, 2, v_exprToOpIds_1448_);
lean_ctor_set(v_reuseFailAlloc_1462_, 3, v_steps_1449_);
v___x_1461_ = v_reuseFailAlloc_1462_;
goto v_reusejp_1460_;
}
v_reusejp_1460_:
{
return v___x_1461_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___lam__0___boxed(lean_object* v___x_1464_, lean_object* v_binderType_1465_, lean_object* v_a_1466_, lean_object* v_op_1467_, lean_object* v_snd_1468_, lean_object* v_val_1469_, lean_object* v_a_1470_, lean_object* v_a_1471_, lean_object* v_fst_1472_, lean_object* v_a_1473_, lean_object* v_s_1474_){
_start:
{
uint8_t v_a_116636__boxed_1475_; lean_object* v_res_1476_; 
v_a_116636__boxed_1475_ = lean_unbox(v_a_1473_);
v_res_1476_ = l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___lam__0(v___x_1464_, v_binderType_1465_, v_a_1466_, v_op_1467_, v_snd_1468_, v_val_1469_, v_a_1470_, v_a_1471_, v_fst_1472_, v_a_116636__boxed_1475_, v_s_1474_);
return v_res_1476_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go_spec__2___redArg(lean_object* v_m_1477_, lean_object* v_a_1478_){
_start:
{
lean_object* v_buckets_1479_; lean_object* v___x_1480_; uint64_t v___y_1482_; 
v_buckets_1479_ = lean_ctor_get(v_m_1477_, 1);
v___x_1480_ = lean_array_get_size(v_buckets_1479_);
if (lean_obj_tag(v_a_1478_) == 0)
{
uint64_t v___x_1496_; 
v___x_1496_ = 1723ULL;
v___y_1482_ = v___x_1496_;
goto v___jp_1481_;
}
else
{
uint64_t v_hash_1497_; 
v_hash_1497_ = lean_ctor_get_uint64(v_a_1478_, sizeof(void*)*2);
v___y_1482_ = v_hash_1497_;
goto v___jp_1481_;
}
v___jp_1481_:
{
uint64_t v___x_1483_; uint64_t v___x_1484_; uint64_t v_fold_1485_; uint64_t v___x_1486_; uint64_t v___x_1487_; uint64_t v___x_1488_; size_t v___x_1489_; size_t v___x_1490_; size_t v___x_1491_; size_t v___x_1492_; size_t v___x_1493_; lean_object* v___x_1494_; uint8_t v___x_1495_; 
v___x_1483_ = 32ULL;
v___x_1484_ = lean_uint64_shift_right(v___y_1482_, v___x_1483_);
v_fold_1485_ = lean_uint64_xor(v___y_1482_, v___x_1484_);
v___x_1486_ = 16ULL;
v___x_1487_ = lean_uint64_shift_right(v_fold_1485_, v___x_1486_);
v___x_1488_ = lean_uint64_xor(v_fold_1485_, v___x_1487_);
v___x_1489_ = lean_uint64_to_usize(v___x_1488_);
v___x_1490_ = lean_usize_of_nat(v___x_1480_);
v___x_1491_ = ((size_t)1ULL);
v___x_1492_ = lean_usize_sub(v___x_1490_, v___x_1491_);
v___x_1493_ = lean_usize_land(v___x_1489_, v___x_1492_);
v___x_1494_ = lean_array_uget_borrowed(v_buckets_1479_, v___x_1493_);
v___x_1495_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc_spec__0_spec__0_spec__1___redArg(v_a_1478_, v___x_1494_);
return v___x_1495_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go_spec__2___redArg___boxed(lean_object* v_m_1498_, lean_object* v_a_1499_){
_start:
{
uint8_t v_res_1500_; lean_object* v_r_1501_; 
v_res_1500_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go_spec__2___redArg(v_m_1498_, v_a_1499_);
lean_dec(v_a_1499_);
lean_dec_ref(v_m_1498_);
v_r_1501_ = lean_box(v_res_1500_);
return v_r_1501_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go_spec__0___redArg(lean_object* v_cls_1505_, lean_object* v_msg_1506_, lean_object* v___y_1507_, lean_object* v___y_1508_, lean_object* v___y_1509_, lean_object* v___y_1510_){
_start:
{
lean_object* v_ref_1512_; lean_object* v___y_1513_; uint8_t v___y_1514_; lean_object* v___x_1515_; lean_object* v_traceState_1516_; lean_object* v_env_1517_; lean_object* v_nextMacroScope_1518_; lean_object* v_ngen_1519_; lean_object* v_auxDeclNGen_1520_; lean_object* v_cache_1521_; lean_object* v_recordedDeps_1522_; lean_object* v_messages_1523_; lean_object* v_infoState_1524_; lean_object* v_snapshotTasks_1525_; lean_object* v___x_1527_; uint8_t v_isShared_1528_; uint8_t v_isSharedCheck_1553_; 
v_ref_1512_ = lean_ctor_get(v___y_1509_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_AC_ACM_getStruct_spec__0_spec__0(v_msg_1506_, v___y_1507_, v___y_1508_, v___y_1509_, v___y_1510_);
v___y_1513_ = _res.v0;
v___y_1514_ = _res.v1;
}
v___x_1515_ = lean_st_ref_take(v___y_1510_);
v_traceState_1516_ = lean_ctor_get(v___x_1515_, 4);
v_env_1517_ = lean_ctor_get(v___x_1515_, 0);
v_nextMacroScope_1518_ = lean_ctor_get(v___x_1515_, 1);
v_ngen_1519_ = lean_ctor_get(v___x_1515_, 2);
v_auxDeclNGen_1520_ = lean_ctor_get(v___x_1515_, 3);
v_cache_1521_ = lean_ctor_get(v___x_1515_, 5);
v_recordedDeps_1522_ = lean_ctor_get(v___x_1515_, 6);
v_messages_1523_ = lean_ctor_get(v___x_1515_, 7);
v_infoState_1524_ = lean_ctor_get(v___x_1515_, 8);
v_snapshotTasks_1525_ = lean_ctor_get(v___x_1515_, 9);
v_isSharedCheck_1553_ = !lean_is_exclusive(v___x_1515_);
if (v_isSharedCheck_1553_ == 0)
{
v___x_1527_ = v___x_1515_;
v_isShared_1528_ = v_isSharedCheck_1553_;
goto v_resetjp_1526_;
}
else
{
lean_inc(v_snapshotTasks_1525_);
lean_inc(v_infoState_1524_);
lean_inc(v_messages_1523_);
lean_inc(v_recordedDeps_1522_);
lean_inc(v_cache_1521_);
lean_inc(v_traceState_1516_);
lean_inc(v_auxDeclNGen_1520_);
lean_inc(v_ngen_1519_);
lean_inc(v_nextMacroScope_1518_);
lean_inc(v_env_1517_);
lean_dec(v___x_1515_);
v___x_1527_ = lean_box(0);
v_isShared_1528_ = v_isSharedCheck_1553_;
goto v_resetjp_1526_;
}
v_resetjp_1526_:
{
uint64_t v_tid_1529_; lean_object* v_traces_1530_; lean_object* v___x_1532_; uint8_t v_isShared_1533_; uint8_t v_isSharedCheck_1552_; 
v_tid_1529_ = lean_ctor_get_uint64(v_traceState_1516_, sizeof(void*)*1);
v_traces_1530_ = lean_ctor_get(v_traceState_1516_, 0);
v_isSharedCheck_1552_ = !lean_is_exclusive(v_traceState_1516_);
if (v_isSharedCheck_1552_ == 0)
{
v___x_1532_ = v_traceState_1516_;
v_isShared_1533_ = v_isSharedCheck_1552_;
goto v_resetjp_1531_;
}
else
{
lean_inc(v_traces_1530_);
lean_dec(v_traceState_1516_);
v___x_1532_ = lean_box(0);
v_isShared_1533_ = v_isSharedCheck_1552_;
goto v_resetjp_1531_;
}
v_resetjp_1531_:
{
lean_object* v___x_1534_; lean_object* v___x_1535_; double v___x_1536_; uint8_t v___x_1537_; lean_object* v___x_1538_; lean_object* v___x_1539_; lean_object* v___x_1540_; lean_object* v___x_1541_; lean_object* v___x_1542_; lean_object* v___x_1543_; lean_object* v___x_1545_; 
v___x_1534_ = lean_box(0);
v___x_1535_ = lean_box(0);
v___x_1536_ = lean_float_of_bits(0ULL);
v___x_1537_ = 0;
v___x_1538_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go_spec__0___redArg___closed__0));
v___x_1539_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1539_, 0, v_cls_1505_);
lean_ctor_set(v___x_1539_, 1, v___x_1535_);
lean_ctor_set(v___x_1539_, 2, v___x_1538_);
lean_ctor_set_float(v___x_1539_, sizeof(void*)*3, v___x_1536_);
lean_ctor_set_float(v___x_1539_, sizeof(void*)*3 + 8, v___x_1536_);
lean_ctor_set_uint8(v___x_1539_, sizeof(void*)*3 + 16, v___x_1537_);
v___x_1540_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go_spec__0___redArg___closed__1));
v___x_1541_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1541_, 0, v___x_1539_);
lean_ctor_set(v___x_1541_, 1, v___y_1513_);
lean_ctor_set(v___x_1541_, 2, v___x_1540_);
lean_inc(v_ref_1512_);
v___x_1542_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1542_, 0, v_ref_1512_);
lean_ctor_set(v___x_1542_, 1, v___x_1541_);
v___x_1543_ = l_Lean_PersistentArray_push___redArg(v_traces_1530_, v___x_1542_);
if (v_isShared_1533_ == 0)
{
lean_ctor_set(v___x_1532_, 0, v___x_1543_);
v___x_1545_ = v___x_1532_;
goto v_reusejp_1544_;
}
else
{
lean_object* v_reuseFailAlloc_1551_; 
v_reuseFailAlloc_1551_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1551_, 0, v___x_1543_);
lean_ctor_set_uint64(v_reuseFailAlloc_1551_, sizeof(void*)*1, v_tid_1529_);
v___x_1545_ = v_reuseFailAlloc_1551_;
goto v_reusejp_1544_;
}
v_reusejp_1544_:
{
lean_object* v___x_1547_; 
if (v_isShared_1528_ == 0)
{
lean_ctor_set(v___x_1527_, 4, v___x_1545_);
v___x_1547_ = v___x_1527_;
goto v_reusejp_1546_;
}
else
{
lean_object* v_reuseFailAlloc_1550_; 
v_reuseFailAlloc_1550_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1550_, 0, v_env_1517_);
lean_ctor_set(v_reuseFailAlloc_1550_, 1, v_nextMacroScope_1518_);
lean_ctor_set(v_reuseFailAlloc_1550_, 2, v_ngen_1519_);
lean_ctor_set(v_reuseFailAlloc_1550_, 3, v_auxDeclNGen_1520_);
lean_ctor_set(v_reuseFailAlloc_1550_, 4, v___x_1545_);
lean_ctor_set(v_reuseFailAlloc_1550_, 5, v_cache_1521_);
lean_ctor_set(v_reuseFailAlloc_1550_, 6, v_recordedDeps_1522_);
lean_ctor_set(v_reuseFailAlloc_1550_, 7, v_messages_1523_);
lean_ctor_set(v_reuseFailAlloc_1550_, 8, v_infoState_1524_);
lean_ctor_set(v_reuseFailAlloc_1550_, 9, v_snapshotTasks_1525_);
v___x_1547_ = v_reuseFailAlloc_1550_;
goto v_reusejp_1546_;
}
v_reusejp_1546_:
{
lean_object* v___x_1548_; uint8_t v_tag_1549_; 
v___x_1548_ = lean_st_ref_put(v___y_1510_, v___x_1547_);
v_tag_1549_ = 0;
struct lean_results_1 _res = {v___x_1534_, v_tag_1549_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go_spec__0___redArg___boxed(lean_object* v_cls_1554_, lean_object* v_msg_1555_, lean_object* v___y_1556_, lean_object* v___y_1557_, lean_object* v___y_1558_, lean_object* v___y_1559_, lean_object* v___y_1560_){
_start:
{
lean_object* v_res_1561_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go_spec__0___redArg(v_cls_1554_, v_msg_1555_, v___y_1556_, v___y_1557_, v___y_1558_, v___y_1559_);
v_res_1561_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1561_, 0, _res.v0);
}
lean_dec(v___y_1559_);
lean_dec_ref(v___y_1558_);
lean_dec(v___y_1557_);
lean_dec_ref(v___y_1556_);
return v_res_1561_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__1(void){
_start:
{
lean_object* v___x_1563_; lean_object* v___x_1564_; 
v___x_1563_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__0));
v___x_1564_ = l_Lean_stringToMessageData(v___x_1563_);
return v___x_1564_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__6(void){
_start:
{
lean_object* v___x_1571_; lean_object* v___x_1572_; 
v___x_1571_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__5));
v___x_1572_ = l_Lean_stringToMessageData(v___x_1571_);
return v___x_1572_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__16(void){
_start:
{
lean_object* v___x_1587_; lean_object* v___x_1588_; lean_object* v___x_1589_; 
v___x_1587_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__13));
v___x_1588_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__15));
v___x_1589_ = l_Lean_Name_append(v___x_1588_, v___x_1587_);
return v___x_1589_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__18(void){
_start:
{
lean_object* v___x_1591_; lean_object* v___x_1592_; 
v___x_1591_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__17));
v___x_1592_ = l_Lean_stringToMessageData(v___x_1591_);
return v___x_1592_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go(lean_object* v_op_1610_, lean_object* v_a_1611_, lean_object* v_a_1612_, lean_object* v_a_1613_, lean_object* v_a_1614_, lean_object* v_a_1615_, lean_object* v_a_1616_, lean_object* v_a_1617_, lean_object* v_a_1618_, lean_object* v_a_1619_, lean_object* v_a_1620_){
_start:
{
lean_object* v___y_1623_; lean_object* v___y_1627_; lean_object* v___y_1628_; lean_object* v___y_1629_; lean_object* v___y_1630_; lean_object* v___y_1631_; lean_object* v___y_1632_; lean_object* v___y_1633_; lean_object* v___y_1634_; lean_object* v___y_1635_; lean_object* v___y_1636_; lean_object* v___y_1637_; lean_object* v___y_1638_; lean_object* v___y_1644_; lean_object* v___y_1645_; lean_object* v___y_1646_; lean_object* v___y_1647_; lean_object* v___y_1648_; lean_object* v___y_1649_; lean_object* v___y_1650_; lean_object* v___y_1651_; lean_object* v___y_1652_; lean_object* v___y_1653_; lean_object* v___y_1654_; lean_object* v___y_1655_; lean_object* v___y_1656_; lean_object* v___y_1657_; lean_object* v___y_1658_; lean_object* v___y_1664_; lean_object* v___y_1665_; lean_object* v___y_1666_; lean_object* v___y_1667_; lean_object* v___y_1668_; lean_object* v___y_1669_; lean_object* v___y_1670_; lean_object* v___y_1671_; lean_object* v___y_1672_; lean_object* v___y_1673_; lean_object* v___y_1674_; lean_object* v___y_1675_; lean_object* v___y_1676_; lean_object* v___y_1677_; lean_object* v___y_1678_; lean_object* v___y_1688_; lean_object* v___y_1689_; lean_object* v___y_1690_; lean_object* v___y_1691_; lean_object* v___y_1692_; lean_object* v___y_1693_; lean_object* v___y_1694_; lean_object* v___y_1695_; lean_object* v___y_1696_; lean_object* v___y_1697_; lean_object* v___y_1698_; lean_object* v___y_1699_; lean_object* v___y_1700_; lean_object* v___y_1701_; lean_object* v___y_1702_; lean_object* v___y_1703_; uint8_t v___y_1712_; lean_object* v___y_1713_; lean_object* v___y_1714_; lean_object* v___y_1715_; lean_object* v___y_1716_; lean_object* v___y_1717_; lean_object* v___y_1718_; lean_object* v_fst_1719_; lean_object* v_snd_1720_; lean_object* v___y_1721_; lean_object* v___y_1722_; lean_object* v___y_1723_; lean_object* v___y_1724_; lean_object* v___y_1725_; lean_object* v___y_1726_; lean_object* v___y_1727_; lean_object* v___y_1728_; lean_object* v___y_1729_; lean_object* v___y_1730_; lean_object* v_f_1754_; lean_object* v___y_1756_; lean_object* v___y_1757_; lean_object* v___y_1758_; lean_object* v___y_1759_; lean_object* v___y_1760_; lean_object* v___y_1761_; lean_object* v___y_1762_; lean_object* v___y_1763_; lean_object* v___y_1764_; lean_object* v___y_1765_; 
v_f_1754_ = l_Lean_Expr_getAppFn(v_op_1610_);
if (lean_ptr_tag(v_f_1754_) == 4)
{
lean_object* v_declName_1877_; lean_object* v___x_1878_; uint8_t v___x_1879_; 
v_declName_1877_ = lean_ctor_get(v_f_1754_, 0);
v___x_1878_ = l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc;
v___x_1879_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go_spec__2___redArg(v___x_1878_, v_declName_1877_);
if (v___x_1879_ == 0)
{
v___y_1756_ = v_a_1611_;
v___y_1757_ = v_a_1612_;
v___y_1758_ = v_a_1613_;
v___y_1759_ = v_a_1614_;
v___y_1760_ = v_a_1615_;
v___y_1761_ = v_a_1616_;
v___y_1762_ = v_a_1617_;
v___y_1763_ = v_a_1618_;
v___y_1764_ = v_a_1619_;
v___y_1765_ = v_a_1620_;
goto v___jp_1755_;
}
else
{
lean_object* v___x_1880_; uint8_t v_tag_1881_; 
lean_dec_ref_known(v_f_1754_, 2);
lean_dec_ref(v_op_1610_);
v___x_1880_ = lean_box(0);
v_tag_1881_ = 0;
struct lean_results_1 _res = {v___x_1880_, v_tag_1881_};
return _res;
}
}
else
{
v___y_1756_ = v_a_1611_;
v___y_1757_ = v_a_1612_;
v___y_1758_ = v_a_1613_;
v___y_1759_ = v_a_1614_;
v___y_1760_ = v_a_1615_;
v___y_1761_ = v_a_1616_;
v___y_1762_ = v_a_1617_;
v___y_1763_ = v_a_1618_;
v___y_1764_ = v_a_1619_;
v___y_1765_ = v_a_1620_;
goto v___jp_1755_;
}
v___jp_1622_:
{
lean_object* v___x_1624_; uint8_t v_tag_1625_; 
v___x_1624_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1624_, 0, v___y_1623_);
v_tag_1625_ = 0;
struct lean_results_1 _res = {v___x_1624_, v_tag_1625_};
return _res;
}
v___jp_1626_:
{
if (lean_obj_tag(v___y_1628_) == 1)
{
lean_object* v_val_1639_; lean_object* v___y_1640_; uint8_t v___y_1641_; 
v_val_1639_ = lean_ctor_get(v___y_1628_, 0);
lean_inc(v_val_1639_);
lean_dec_ref_known(v___y_1628_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_mkVar(v_val_1639_, v___y_1627_, v___y_1629_, v___y_1630_, v___y_1631_, v___y_1632_, v___y_1633_, v___y_1634_, v___y_1635_, v___y_1636_, v___y_1637_, v___y_1638_);
v___y_1640_ = _res.v0;
v___y_1641_ = _res.v1;
}
if (v___y_1641_ == 0)
{
lean_dec(v___y_1640_);
v___y_1623_ = v___y_1627_;
goto v___jp_1622_;
}
else
{
uint8_t v_tag_1642_; 
lean_dec(v___y_1627_);
v_tag_1642_ = 1;
struct lean_results_1 _res = {v___y_1640_, v_tag_1642_};
return _res;
}
}
else
{
lean_dec(v___y_1628_);
v___y_1623_ = v___y_1627_;
goto v___jp_1622_;
}
}
v___jp_1643_:
{
lean_object* v___x_1659_; lean_object* v___y_1660_; uint8_t v___y_1661_; 
v___x_1659_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1659_, 0, v___y_1650_);
lean_ctor_set(v___x_1659_, 1, v___y_1658_);
lean_inc(v___y_1656_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go_spec__0___redArg(v___y_1656_, v___x_1659_, v___y_1653_, v___y_1651_, v___y_1652_, v___y_1654_);
v___y_1660_ = _res.v0;
v___y_1661_ = _res.v1;
}
if (v___y_1661_ == 0)
{
lean_dec(v___y_1660_);
v___y_1627_ = v___y_1649_;
v___y_1628_ = v___y_1655_;
v___y_1629_ = v___y_1646_;
v___y_1630_ = v___y_1648_;
v___y_1631_ = v___y_1657_;
v___y_1632_ = v___y_1645_;
v___y_1633_ = v___y_1647_;
v___y_1634_ = v___y_1644_;
v___y_1635_ = v___y_1653_;
v___y_1636_ = v___y_1651_;
v___y_1637_ = v___y_1652_;
v___y_1638_ = v___y_1654_;
goto v___jp_1626_;
}
else
{
uint8_t v_tag_1662_; 
lean_dec(v___y_1655_);
lean_dec(v___y_1649_);
v_tag_1662_ = 1;
struct lean_results_1 _res = {v___y_1660_, v_tag_1662_};
return _res;
}
}
v___jp_1663_:
{
lean_object* v___x_1679_; lean_object* v___x_1680_; lean_object* v___x_1681_; lean_object* v___x_1682_; lean_object* v___x_1683_; 
lean_inc_ref(v___y_1678_);
v___x_1679_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1679_, 0, v___y_1678_);
v___x_1680_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1680_, 0, v___x_1679_);
v___x_1681_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1681_, 0, v___y_1666_);
lean_ctor_set(v___x_1681_, 1, v___x_1680_);
v___x_1682_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__1, &l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__1);
v___x_1683_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1683_, 0, v___x_1681_);
lean_ctor_set(v___x_1683_, 1, v___x_1682_);
if (!lean_is_scalar(v___y_1675_))
{
lean_object* v_val_1685_; lean_object* v___x_1686_; 
v_val_1685_ = lean_ctor_get(v___y_1675_, 0);
lean_inc(v_val_1685_);
v___x_1686_ = l_Lean_MessageData_ofExpr(v_val_1685_);
v___y_1644_ = v___y_1664_;
v___y_1645_ = v___y_1665_;
v___y_1646_ = v___y_1667_;
v___y_1647_ = v___y_1668_;
v___y_1648_ = v___y_1669_;
v___y_1649_ = v___y_1670_;
v___y_1650_ = v___x_1683_;
v___y_1651_ = v___y_1671_;
v___y_1652_ = v___y_1672_;
v___y_1653_ = v___y_1673_;
v___y_1654_ = v___y_1674_;
v___y_1655_ = v___y_1675_;
v___y_1656_ = v___y_1676_;
v___y_1657_ = v___y_1677_;
v___y_1658_ = v___x_1686_;
goto v___jp_1643_;
}
else
{
lean_object* v___x_1684_; 
v___x_1684_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__4));
v___y_1644_ = v___y_1664_;
v___y_1645_ = v___y_1665_;
v___y_1646_ = v___y_1667_;
v___y_1647_ = v___y_1668_;
v___y_1648_ = v___y_1669_;
v___y_1649_ = v___y_1670_;
v___y_1650_ = v___x_1683_;
v___y_1651_ = v___y_1671_;
v___y_1652_ = v___y_1672_;
v___y_1653_ = v___y_1673_;
v___y_1654_ = v___y_1674_;
v___y_1655_ = v___y_1675_;
v___y_1656_ = v___y_1676_;
v___y_1657_ = v___y_1677_;
v___y_1658_ = v___x_1684_;
goto v___jp_1643_;
}
}
v___jp_1687_:
{
lean_object* v___x_1704_; lean_object* v___x_1705_; lean_object* v___x_1706_; lean_object* v___x_1707_; lean_object* v___x_1708_; 
lean_inc_ref(v___y_1703_);
v___x_1704_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1704_, 0, v___y_1703_);
v___x_1705_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1705_, 0, v___x_1704_);
v___x_1706_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1706_, 0, v___y_1701_);
lean_ctor_set(v___x_1706_, 1, v___x_1705_);
v___x_1707_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__6, &l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__6_once, _init_l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__6);
v___x_1708_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1708_, 0, v___x_1706_);
lean_ctor_set(v___x_1708_, 1, v___x_1707_);
if (!lean_is_scalar(v___y_1690_))
{
lean_object* v___x_1710_; 
lean_dec_ref_known(v___y_1690_, 1);
v___x_1710_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__8));
v___y_1664_ = v___y_1688_;
v___y_1665_ = v___y_1689_;
v___y_1666_ = v___x_1708_;
v___y_1667_ = v___y_1691_;
v___y_1668_ = v___y_1692_;
v___y_1669_ = v___y_1693_;
v___y_1670_ = v___y_1694_;
v___y_1671_ = v___y_1695_;
v___y_1672_ = v___y_1696_;
v___y_1673_ = v___y_1697_;
v___y_1674_ = v___y_1698_;
v___y_1675_ = v___y_1699_;
v___y_1676_ = v___y_1700_;
v___y_1677_ = v___y_1702_;
v___y_1678_ = v___x_1710_;
goto v___jp_1663_;
}
else
{
lean_object* v___x_1709_; 
v___x_1709_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__7));
v___y_1664_ = v___y_1688_;
v___y_1665_ = v___y_1689_;
v___y_1666_ = v___x_1708_;
v___y_1667_ = v___y_1691_;
v___y_1668_ = v___y_1692_;
v___y_1669_ = v___y_1693_;
v___y_1670_ = v___y_1694_;
v___y_1671_ = v___y_1695_;
v___y_1672_ = v___y_1696_;
v___y_1673_ = v___y_1697_;
v___y_1674_ = v___y_1698_;
v___y_1675_ = v___y_1699_;
v___y_1676_ = v___y_1700_;
v___y_1677_ = v___y_1702_;
v___y_1678_ = v___x_1709_;
goto v___jp_1663_;
}
}
v___jp_1711_:
{
lean_object* v___y_1731_; uint8_t v___y_1732_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_get_x27___redArg(v___y_1721_, v___y_1729_);
v___y_1731_ = _res.v0;
v___y_1732_ = _res.v1;
}
if (v___y_1732_ == 0)
{
lean_object* v_structs_1733_; lean_object* v___x_1734_; lean_object* v___x_1735_; lean_object* v___f_1736_; lean_object* v___x_1737_; lean_object* v___y_1738_; uint8_t v___y_1739_; 
v_structs_1733_ = lean_ctor_get(v___y_1731_, 0);
lean_inc_ref(v_structs_1733_);
lean_dec(v___y_1731_);
v___x_1734_ = lean_array_get_size(v_structs_1733_);
lean_dec_ref(v_structs_1733_);
v___x_1735_ = lean_box(v___y_1712_);
lean_inc(v___y_1717_);
lean_inc(v_snd_1720_);
lean_inc_ref(v_op_1610_);
v___f_1736_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___lam__0___boxed), 11, 10);
lean_closure_set(v___f_1736_, 0, v___x_1734_);
lean_closure_set(v___f_1736_, 1, v___y_1716_);
lean_closure_set(v___f_1736_, 2, v___y_1714_);
lean_closure_set(v___f_1736_, 3, v_op_1610_);
lean_closure_set(v___f_1736_, 4, v_snd_1720_);
lean_closure_set(v___f_1736_, 5, v___y_1713_);
lean_closure_set(v___f_1736_, 6, v___y_1717_);
lean_closure_set(v___f_1736_, 7, v___y_1715_);
lean_closure_set(v___f_1736_, 8, v_fst_1719_);
lean_closure_set(v___f_1736_, 9, v___x_1735_);
v___x_1737_ = l_Lean_Meta_Grind_AC_acExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_1737_, v___f_1736_, v___y_1721_);
v___y_1738_ = _res.v0;
v___y_1739_ = _res.v1;
}
if (v___y_1739_ == 0)
{
lean_object* v_toCold_1740_; lean_object* v_options_1741_; uint8_t v_hasTrace_1742_; 
lean_dec(v___y_1738_);
v_toCold_1740_ = lean_ctor_get(v___y_1729_, 0);
v_options_1741_ = lean_ctor_get(v_toCold_1740_, 2);
v_hasTrace_1742_ = lean_ctor_get_uint8(v_options_1741_, sizeof(void*)*1);
if (v_hasTrace_1742_ == 0)
{
lean_dec(v___y_1718_);
lean_dec(v___y_1717_);
lean_dec_ref(v_op_1610_);
v___y_1627_ = v___x_1734_;
v___y_1628_ = v_snd_1720_;
v___y_1629_ = v___y_1721_;
v___y_1630_ = v___y_1722_;
v___y_1631_ = v___y_1723_;
v___y_1632_ = v___y_1724_;
v___y_1633_ = v___y_1725_;
v___y_1634_ = v___y_1726_;
v___y_1635_ = v___y_1727_;
v___y_1636_ = v___y_1728_;
v___y_1637_ = v___y_1729_;
v___y_1638_ = v___y_1730_;
goto v___jp_1626_;
}
else
{
lean_object* v_inheritedTraceOptions_1743_; lean_object* v___x_1744_; lean_object* v___x_1745_; uint8_t v___x_1746_; 
v_inheritedTraceOptions_1743_ = lean_ctor_get(v_toCold_1740_, 11);
v___x_1744_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__13));
v___x_1745_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__16, &l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__16_once, _init_l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__16);
v___x_1746_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1743_, v_options_1741_, v___x_1745_);
if (v___x_1746_ == 0)
{
lean_dec(v___y_1718_);
lean_dec(v___y_1717_);
lean_dec_ref(v_op_1610_);
v___y_1627_ = v___x_1734_;
v___y_1628_ = v_snd_1720_;
v___y_1629_ = v___y_1721_;
v___y_1630_ = v___y_1722_;
v___y_1631_ = v___y_1723_;
v___y_1632_ = v___y_1724_;
v___y_1633_ = v___y_1725_;
v___y_1634_ = v___y_1726_;
v___y_1635_ = v___y_1727_;
v___y_1636_ = v___y_1728_;
v___y_1637_ = v___y_1729_;
v___y_1638_ = v___y_1730_;
goto v___jp_1626_;
}
else
{
lean_object* v___x_1747_; lean_object* v___x_1748_; lean_object* v___x_1749_; 
v___x_1747_ = l_Lean_MessageData_ofExpr(v_op_1610_);
v___x_1748_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__18, &l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__18_once, _init_l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__18);
v___x_1749_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1749_, 0, v___x_1747_);
lean_ctor_set(v___x_1749_, 1, v___x_1748_);
if (!lean_is_scalar(v___y_1718_))
{
lean_object* v___x_1751_; 
lean_dec_ref_known(v___y_1718_, 1);
v___x_1751_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__8));
v___y_1688_ = v___y_1726_;
v___y_1689_ = v___y_1724_;
v___y_1690_ = v___y_1717_;
v___y_1691_ = v___y_1721_;
v___y_1692_ = v___y_1725_;
v___y_1693_ = v___y_1722_;
v___y_1694_ = v___x_1734_;
v___y_1695_ = v___y_1728_;
v___y_1696_ = v___y_1729_;
v___y_1697_ = v___y_1727_;
v___y_1698_ = v___y_1730_;
v___y_1699_ = v_snd_1720_;
v___y_1700_ = v___x_1744_;
v___y_1701_ = v___x_1749_;
v___y_1702_ = v___y_1723_;
v___y_1703_ = v___x_1751_;
goto v___jp_1687_;
}
else
{
lean_object* v___x_1750_; 
v___x_1750_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__7));
v___y_1688_ = v___y_1726_;
v___y_1689_ = v___y_1724_;
v___y_1690_ = v___y_1717_;
v___y_1691_ = v___y_1721_;
v___y_1692_ = v___y_1725_;
v___y_1693_ = v___y_1722_;
v___y_1694_ = v___x_1734_;
v___y_1695_ = v___y_1728_;
v___y_1696_ = v___y_1729_;
v___y_1697_ = v___y_1727_;
v___y_1698_ = v___y_1730_;
v___y_1699_ = v_snd_1720_;
v___y_1700_ = v___x_1744_;
v___y_1701_ = v___x_1749_;
v___y_1702_ = v___y_1723_;
v___y_1703_ = v___x_1750_;
goto v___jp_1687_;
}
}
}
}
else
{
uint8_t v_tag_1752_; 
lean_dec(v_snd_1720_);
lean_dec(v___y_1718_);
lean_dec(v___y_1717_);
lean_dec_ref(v_op_1610_);
v_tag_1752_ = 1;
struct lean_results_1 _res = {v___y_1738_, v_tag_1752_};
return _res;
}
}
else
{
uint8_t v_tag_1753_; 
lean_dec(v_snd_1720_);
lean_dec(v_fst_1719_);
lean_dec(v___y_1718_);
lean_dec(v___y_1717_);
lean_dec_ref(v___y_1716_);
lean_dec(v___y_1715_);
lean_dec(v___y_1714_);
lean_dec_ref(v___y_1713_);
lean_dec_ref(v_op_1610_);
v_tag_1753_ = 1;
struct lean_results_1 _res = {v___y_1731_, v_tag_1753_};
return _res;
}
}
v___jp_1755_:
{
lean_object* v___x_1766_; 
lean_inc_ref(v_op_1610_);
v___x_1766_ = lean_infer_type(v_op_1610_, v___y_1762_, v___y_1763_, v___y_1764_, v___y_1765_);
if (lean_ptr_tag(v___x_1766_) == 0)
{
lean_object* v_a_1767_; lean_object* v___x_1768_; 
v_a_1767_ = lean_ctor_get(v___x_1766_, 0);
lean_inc(v_a_1767_);
lean_dec_ref_known(v___x_1766_, 1);
v___x_1768_ = lean_whnf(v_a_1767_, v___y_1762_, v___y_1763_, v___y_1764_, v___y_1765_);
if (lean_ptr_tag(v___x_1768_) == 0)
{
lean_object* v_a_1769_; 
v_a_1769_ = lean_ctor_get(v___x_1768_, 0);
lean_inc(v_a_1769_);
lean_dec_ref_known(v___x_1768_, 1);
if (lean_obj_tag(v_a_1769_) == 7)
{
lean_object* v_binderType_1770_; lean_object* v_body_1771_; uint8_t v___x_1772_; 
v_binderType_1770_ = lean_ctor_get(v_a_1769_, 1);
lean_inc_ref(v_binderType_1770_);
v_body_1771_ = lean_ctor_get(v_a_1769_, 2);
lean_inc_ref(v_body_1771_);
lean_dec_ref_known(v_a_1769_, 3);
v___x_1772_ = l_Lean_Expr_hasLooseBVars(v_body_1771_);
if (v___x_1772_ == 0)
{
lean_object* v___x_1773_; 
v___x_1773_ = lean_whnf(v_body_1771_, v___y_1762_, v___y_1763_, v___y_1764_, v___y_1765_);
if (lean_ptr_tag(v___x_1773_) == 0)
{
lean_object* v_a_1774_; 
v_a_1774_ = lean_ctor_get(v___x_1773_, 0);
lean_inc(v_a_1774_);
lean_dec_ref_known(v___x_1773_, 1);
if (lean_obj_tag(v_a_1774_) == 7)
{
lean_object* v_binderType_1775_; lean_object* v_body_1776_; uint8_t v___x_1777_; 
v_binderType_1775_ = lean_ctor_get(v_a_1774_, 1);
lean_inc_ref(v_binderType_1775_);
v_body_1776_ = lean_ctor_get(v_a_1774_, 2);
lean_inc_ref(v_body_1776_);
lean_dec_ref_known(v_a_1774_, 3);
v___x_1777_ = l_Lean_Expr_hasLooseBVars(v_body_1776_);
if (v___x_1777_ == 0)
{
lean_object* v___y_1778_; uint8_t v___y_1779_; 
lean_inc_ref(v_binderType_1770_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_binderType_1770_, v_binderType_1775_, v___y_1762_, v___y_1763_, v___y_1764_, v___y_1765_);
v___y_1778_ = _res.v0;
v___y_1779_ = _res.v1;
}
if (v___y_1779_ == 0)
{
uint8_t v___x_1780_; 
v___x_1780_ = lean_unbox(v___y_1778_);
lean_dec(v___y_1778_);
if (v___x_1780_ == 0)
{
lean_object* v___x_1781_; uint8_t v_tag_1782_; 
lean_dec_ref(v_body_1776_);
lean_dec_ref(v_binderType_1770_);
lean_dec_ref(v_f_1754_);
lean_dec_ref(v_op_1610_);
v___x_1781_ = lean_box(0);
v_tag_1782_ = 0;
struct lean_results_1 _res = {v___x_1781_, v_tag_1782_};
return _res;
}
else
{
lean_object* v___y_1783_; uint8_t v___y_1784_; 
lean_inc_ref(v_binderType_1770_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_binderType_1770_, v_body_1776_, v___y_1762_, v___y_1763_, v___y_1764_, v___y_1765_);
v___y_1783_ = _res.v0;
v___y_1784_ = _res.v1;
}
if (v___y_1784_ == 0)
{
uint8_t v___x_1785_; 
v___x_1785_ = lean_unbox(v___y_1783_);
lean_dec(v___y_1783_);
if (v___x_1785_ == 0)
{
lean_object* v___x_1786_; uint8_t v_tag_1787_; 
lean_dec_ref(v_binderType_1770_);
lean_dec_ref(v_f_1754_);
lean_dec_ref(v_op_1610_);
v___x_1786_ = lean_box(0);
v_tag_1787_ = 0;
struct lean_results_1 _res = {v___x_1786_, v_tag_1787_};
return _res;
}
else
{
lean_object* v___y_1788_; uint8_t v___y_1789_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_isArithOpInOtherModules___redArg(v_op_1610_, v_f_1754_, v___y_1758_, v___y_1760_, v___y_1761_, v___y_1762_, v___y_1763_, v___y_1764_, v___y_1765_);
v___y_1788_ = _res.v0;
v___y_1789_ = _res.v1;
}
lean_dec_ref(v_f_1754_);
if (v___y_1789_ == 0)
{
uint8_t v___x_1790_; 
v___x_1790_ = lean_unbox(v___y_1788_);
if (v___x_1790_ == 0)
{
lean_object* v___y_1791_; uint8_t v___y_1792_; 
lean_inc_ref(v_binderType_1770_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_binderType_1770_, v___y_1762_, v___y_1763_, v___y_1764_, v___y_1765_);
v___y_1791_ = _res.v0;
v___y_1792_ = _res.v1;
}
if (v___y_1792_ == 0)
{
lean_object* v___x_1793_; lean_object* v___x_1794_; lean_object* v___x_1795_; lean_object* v___x_1796_; lean_object* v___x_1797_; lean_object* v___y_1798_; uint8_t v___y_1799_; 
v___x_1793_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__21));
v___x_1794_ = lean_box(0);
lean_inc(v___y_1791_);
v___x_1795_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1795_, 0, v___y_1791_);
lean_ctor_set(v___x_1795_, 1, v___x_1794_);
lean_inc_ref(v___x_1795_);
v___x_1796_ = l_Lean_mkConst(v___x_1793_, v___x_1795_);
lean_inc_ref(v_op_1610_);
lean_inc_ref(v_binderType_1770_);
v___x_1797_ = l_Lean_mkAppB(v___x_1796_, v_binderType_1770_, v_op_1610_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_1797_, v___y_1761_, v___y_1762_, v___y_1763_, v___y_1764_, v___y_1765_);
v___y_1798_ = _res.v0;
v___y_1799_ = _res.v1;
}
if (v___y_1799_ == 0)
{
if (lean_obj_tag(v___y_1798_) == 1)
{
lean_object* v_val_1800_; lean_object* v___x_1802_; uint8_t v_isShared_1803_; uint8_t v_isSharedCheck_1853_; 
v_val_1800_ = lean_ctor_get(v___y_1798_, 0);
v_isSharedCheck_1853_ = !lean_is_exclusive(v___y_1798_);
if (v_isSharedCheck_1853_ == 0)
{
v___x_1802_ = v___y_1798_;
v_isShared_1803_ = v_isSharedCheck_1853_;
goto v_resetjp_1801_;
}
else
{
lean_inc(v_val_1800_);
lean_dec(v___y_1798_);
v___x_1802_ = lean_box(0);
v_isShared_1803_ = v_isSharedCheck_1853_;
goto v_resetjp_1801_;
}
v_resetjp_1801_:
{
lean_object* v___x_1804_; lean_object* v___x_1805_; lean_object* v___x_1806_; lean_object* v___y_1807_; uint8_t v___y_1808_; 
v___x_1804_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__23));
lean_inc_ref(v___x_1795_);
v___x_1805_ = l_Lean_mkConst(v___x_1804_, v___x_1795_);
lean_inc_ref(v_op_1610_);
lean_inc_ref(v_binderType_1770_);
v___x_1806_ = l_Lean_mkAppB(v___x_1805_, v_binderType_1770_, v_op_1610_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_1806_, v___y_1761_, v___y_1762_, v___y_1763_, v___y_1764_, v___y_1765_);
v___y_1807_ = _res.v0;
v___y_1808_ = _res.v1;
}
if (v___y_1808_ == 0)
{
lean_object* v___x_1809_; lean_object* v___x_1810_; lean_object* v___x_1811_; lean_object* v___y_1812_; uint8_t v___y_1813_; 
v___x_1809_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__25));
lean_inc_ref(v___x_1795_);
v___x_1810_ = l_Lean_mkConst(v___x_1809_, v___x_1795_);
lean_inc_ref(v_op_1610_);
lean_inc_ref(v_binderType_1770_);
v___x_1811_ = l_Lean_mkAppB(v___x_1810_, v_binderType_1770_, v_op_1610_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_1811_, v___y_1761_, v___y_1762_, v___y_1763_, v___y_1764_, v___y_1765_);
v___y_1812_ = _res.v0;
v___y_1813_ = _res.v1;
}
if (v___y_1813_ == 0)
{
lean_object* v___x_1815_; 
lean_inc_ref(v_binderType_1770_);
if (v_isShared_1803_ == 0)
{
lean_ctor_set(v___x_1802_, 0, v_binderType_1770_);
v___x_1815_ = v___x_1802_;
goto v_reusejp_1814_;
}
else
{
lean_object* v_reuseFailAlloc_1850_; 
v_reuseFailAlloc_1850_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1850_, 0, v_binderType_1770_);
v___x_1815_ = v_reuseFailAlloc_1850_;
goto v_reusejp_1814_;
}
v_reusejp_1814_:
{
uint8_t v___x_1816_; lean_object* v___x_1817_; lean_object* v___y_1818_; uint8_t v___y_1819_; 
v___x_1816_ = 0;
v___x_1817_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVar(v___x_1815_, v___x_1816_, v___x_1817_, v___y_1762_, v___y_1763_, v___y_1764_, v___y_1765_);
v___y_1818_ = _res.v0;
v___y_1819_ = _res.v1;
}
if (v___y_1819_ == 0)
{
lean_object* v___x_1820_; lean_object* v___x_1821_; lean_object* v___x_1822_; lean_object* v___y_1823_; uint8_t v___y_1824_; 
v___x_1820_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___closed__27));
v___x_1821_ = l_Lean_mkConst(v___x_1820_, v___x_1795_);
lean_inc(v___y_1818_);
lean_inc_ref(v_op_1610_);
lean_inc_ref(v_binderType_1770_);
v___x_1822_ = l_Lean_mkApp3(v___x_1821_, v_binderType_1770_, v_op_1610_, v___y_1818_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_1822_, v___y_1761_, v___y_1762_, v___y_1763_, v___y_1764_, v___y_1765_);
v___y_1823_ = _res.v0;
v___y_1824_ = _res.v1;
}
if (v___y_1824_ == 0)
{
if (lean_obj_tag(v___y_1823_) == 1)
{
lean_object* v___y_1825_; uint8_t v___y_1826_; lean_object* v___y_1827_; uint8_t v___y_1828_; 
{
struct lean_results_1 _res = l_Lean_instantiateExprMVars___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go_spec__1___redArg(v___y_1818_, v___y_1763_);
v___y_1825_ = _res.v0;
v___y_1826_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_Meta_Grind_preprocessLight___redArg(v___y_1825_, v___y_1757_, v___y_1758_, v___y_1759_, v___y_1760_, v___y_1761_, v___y_1762_, v___y_1763_, v___y_1764_, v___y_1765_);
v___y_1827_ = _res.v0;
v___y_1828_ = _res.v1;
}
if (v___y_1828_ == 0)
{
lean_object* v___y_1829_; uint8_t v___y_1830_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v_op_1610_, v___y_1756_);
v___y_1829_ = _res.v0;
v___y_1830_ = _res.v1;
}
if (v___y_1830_ == 0)
{
lean_object* v___x_1831_; lean_object* v___x_1832_; 
v___x_1831_ = lean_box(0);
lean_inc(v___y_1827_);
v___x_1832_ = lean_grind_internalize(v___y_1827_, v___y_1829_, v___x_1831_, v___y_1756_, v___y_1757_, v___y_1758_, v___y_1759_, v___y_1760_, v___y_1761_, v___y_1762_, v___y_1763_, v___y_1764_, v___y_1765_);
if (lean_ptr_tag(v___x_1832_) == 0)
{
lean_object* v___x_1834_; uint8_t v_isShared_1835_; uint8_t v_isSharedCheck_1840_; 
v_isSharedCheck_1840_ = !lean_is_exclusive(v___x_1832_);
if (v_isSharedCheck_1840_ == 0)
{
lean_object* v_unused_1841_; 
v_unused_1841_ = lean_ctor_get(v___x_1832_, 0);
lean_dec(v_unused_1841_);
v___x_1834_ = v___x_1832_;
v_isShared_1835_ = v_isSharedCheck_1840_;
goto v_resetjp_1833_;
}
else
{
lean_dec(v___x_1832_);
v___x_1834_ = lean_box(0);
v_isShared_1835_ = v_isSharedCheck_1840_;
goto v_resetjp_1833_;
}
v_resetjp_1833_:
{
lean_object* v___x_1837_; 
if (v_isShared_1835_ == 0)
{
lean_ctor_set_tag(v___x_1834_, 1);
lean_ctor_set(v___x_1834_, 0, v___y_1827_);
v___x_1837_ = v___x_1834_;
goto v_reusejp_1836_;
}
else
{
lean_object* v_reuseFailAlloc_1839_; 
v_reuseFailAlloc_1839_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1839_, 0, v___y_1827_);
v___x_1837_ = v_reuseFailAlloc_1839_;
goto v_reusejp_1836_;
}
v_reusejp_1836_:
{
uint8_t v___x_1838_; 
v___x_1838_ = lean_unbox(v___y_1788_);
lean_dec(v___y_1788_);
lean_inc(v___y_1807_);
v___y_1712_ = v___x_1838_;
v___y_1713_ = v_val_1800_;
v___y_1714_ = v___y_1791_;
v___y_1715_ = v___y_1807_;
v___y_1716_ = v_binderType_1770_;
v___y_1717_ = v___y_1812_;
v___y_1718_ = v___y_1807_;
v_fst_1719_ = v___y_1823_;
v_snd_1720_ = v___x_1837_;
v___y_1721_ = v___y_1756_;
v___y_1722_ = v___y_1757_;
v___y_1723_ = v___y_1758_;
v___y_1724_ = v___y_1759_;
v___y_1725_ = v___y_1760_;
v___y_1726_ = v___y_1761_;
v___y_1727_ = v___y_1762_;
v___y_1728_ = v___y_1763_;
v___y_1729_ = v___y_1764_;
v___y_1730_ = v___y_1765_;
goto v___jp_1711_;
}
}
}
else
{
lean_object* v_a_1842_; uint8_t v_tag_1843_; 
lean_dec(v___y_1827_);
lean_dec_ref_known(v___y_1823_, 1);
lean_dec(v___y_1812_);
lean_dec(v___y_1807_);
lean_dec(v_val_1800_);
lean_dec(v___y_1791_);
lean_dec(v___y_1788_);
lean_dec_ref(v_binderType_1770_);
lean_dec_ref(v_op_1610_);
v_a_1842_ = lean_ctor_get(v___x_1832_, 0);
lean_inc(v_a_1842_);
lean_dec_ref_known(v___x_1832_, 1);
v_tag_1843_ = 1;
struct lean_results_1 _res = {v_a_1842_, v_tag_1843_};
return _res;
}
}
else
{
uint8_t v_tag_1844_; 
lean_dec(v___y_1827_);
lean_dec_ref_known(v___y_1823_, 1);
lean_dec(v___y_1812_);
lean_dec(v___y_1807_);
lean_dec(v_val_1800_);
lean_dec(v___y_1791_);
lean_dec(v___y_1788_);
lean_dec_ref(v_binderType_1770_);
lean_dec_ref(v_op_1610_);
v_tag_1844_ = 1;
struct lean_results_1 _res = {v___y_1829_, v_tag_1844_};
return _res;
}
}
else
{
uint8_t v_tag_1845_; 
lean_dec_ref_known(v___y_1823_, 1);
lean_dec(v___y_1812_);
lean_dec(v___y_1807_);
lean_dec(v_val_1800_);
lean_dec(v___y_1791_);
lean_dec(v___y_1788_);
lean_dec_ref(v_binderType_1770_);
lean_dec_ref(v_op_1610_);
v_tag_1845_ = 1;
struct lean_results_1 _res = {v___y_1827_, v_tag_1845_};
return _res;
}
}
else
{
lean_object* v___x_1846_; uint8_t v___x_1847_; 
lean_dec(v___y_1823_);
lean_dec(v___y_1818_);
v___x_1846_ = lean_box(0);
v___x_1847_ = lean_unbox(v___y_1788_);
lean_dec(v___y_1788_);
lean_inc(v___y_1807_);
v___y_1712_ = v___x_1847_;
v___y_1713_ = v_val_1800_;
v___y_1714_ = v___y_1791_;
v___y_1715_ = v___y_1807_;
v___y_1716_ = v_binderType_1770_;
v___y_1717_ = v___y_1812_;
v___y_1718_ = v___y_1807_;
v_fst_1719_ = v___x_1846_;
v_snd_1720_ = v___x_1846_;
v___y_1721_ = v___y_1756_;
v___y_1722_ = v___y_1757_;
v___y_1723_ = v___y_1758_;
v___y_1724_ = v___y_1759_;
v___y_1725_ = v___y_1760_;
v___y_1726_ = v___y_1761_;
v___y_1727_ = v___y_1762_;
v___y_1728_ = v___y_1763_;
v___y_1729_ = v___y_1764_;
v___y_1730_ = v___y_1765_;
goto v___jp_1711_;
}
}
else
{
uint8_t v_tag_1848_; 
lean_dec(v___y_1818_);
lean_dec(v___y_1812_);
lean_dec(v___y_1807_);
lean_dec(v_val_1800_);
lean_dec(v___y_1791_);
lean_dec(v___y_1788_);
lean_dec_ref(v_binderType_1770_);
lean_dec_ref(v_op_1610_);
v_tag_1848_ = 1;
struct lean_results_1 _res = {v___y_1823_, v_tag_1848_};
return _res;
}
}
else
{
uint8_t v_tag_1849_; 
lean_dec(v___y_1812_);
lean_dec(v___y_1807_);
lean_dec(v_val_1800_);
lean_dec_ref_known(v___x_1795_, 2);
lean_dec(v___y_1791_);
lean_dec(v___y_1788_);
lean_dec_ref(v_binderType_1770_);
lean_dec_ref(v_op_1610_);
v_tag_1849_ = 1;
struct lean_results_1 _res = {v___y_1818_, v_tag_1849_};
return _res;
}
}
}
else
{
uint8_t v_tag_1851_; 
lean_dec(v___y_1807_);
lean_del_object(v___x_1802_);
lean_dec(v_val_1800_);
lean_dec_ref_known(v___x_1795_, 2);
lean_dec(v___y_1791_);
lean_dec(v___y_1788_);
lean_dec_ref(v_binderType_1770_);
lean_dec_ref(v_op_1610_);
v_tag_1851_ = 1;
struct lean_results_1 _res = {v___y_1812_, v_tag_1851_};
return _res;
}
}
else
{
uint8_t v_tag_1852_; 
lean_del_object(v___x_1802_);
lean_dec(v_val_1800_);
lean_dec_ref_known(v___x_1795_, 2);
lean_dec(v___y_1791_);
lean_dec(v___y_1788_);
lean_dec_ref(v_binderType_1770_);
lean_dec_ref(v_op_1610_);
v_tag_1852_ = 1;
struct lean_results_1 _res = {v___y_1807_, v_tag_1852_};
return _res;
}
}
}
else
{
lean_object* v___x_1854_; uint8_t v_tag_1855_; 
lean_dec(v___y_1798_);
lean_dec_ref_known(v___x_1795_, 2);
lean_dec(v___y_1791_);
lean_dec(v___y_1788_);
lean_dec_ref(v_binderType_1770_);
lean_dec_ref(v_op_1610_);
v___x_1854_ = lean_box(0);
v_tag_1855_ = 0;
struct lean_results_1 _res = {v___x_1854_, v_tag_1855_};
return _res;
}
}
else
{
uint8_t v_tag_1856_; 
lean_dec_ref_known(v___x_1795_, 2);
lean_dec(v___y_1791_);
lean_dec(v___y_1788_);
lean_dec_ref(v_binderType_1770_);
lean_dec_ref(v_op_1610_);
v_tag_1856_ = 1;
struct lean_results_1 _res = {v___y_1798_, v_tag_1856_};
return _res;
}
}
else
{
uint8_t v_tag_1857_; 
lean_dec(v___y_1788_);
lean_dec_ref(v_binderType_1770_);
lean_dec_ref(v_op_1610_);
v_tag_1857_ = 1;
struct lean_results_1 _res = {v___y_1791_, v_tag_1857_};
return _res;
}
}
else
{
lean_object* v___x_1858_; uint8_t v_tag_1859_; 
lean_dec(v___y_1788_);
lean_dec_ref(v_binderType_1770_);
lean_dec_ref(v_op_1610_);
v___x_1858_ = lean_box(0);
v_tag_1859_ = 0;
struct lean_results_1 _res = {v___x_1858_, v_tag_1859_};
return _res;
}
}
else
{
uint8_t v_tag_1860_; 
lean_dec_ref(v_binderType_1770_);
lean_dec_ref(v_op_1610_);
v_tag_1860_ = 1;
struct lean_results_1 _res = {v___y_1788_, v_tag_1860_};
return _res;
}
}
}
else
{
uint8_t v_tag_1861_; 
lean_dec_ref(v_binderType_1770_);
lean_dec_ref(v_f_1754_);
lean_dec_ref(v_op_1610_);
v_tag_1861_ = 1;
struct lean_results_1 _res = {v___y_1783_, v_tag_1861_};
return _res;
}
}
}
else
{
uint8_t v_tag_1862_; 
lean_dec_ref(v_body_1776_);
lean_dec_ref(v_binderType_1770_);
lean_dec_ref(v_f_1754_);
lean_dec_ref(v_op_1610_);
v_tag_1862_ = 1;
struct lean_results_1 _res = {v___y_1778_, v_tag_1862_};
return _res;
}
}
else
{
lean_object* v___x_1863_; uint8_t v_tag_1864_; 
lean_dec_ref(v_body_1776_);
lean_dec_ref(v_binderType_1775_);
lean_dec_ref(v_binderType_1770_);
lean_dec_ref(v_f_1754_);
lean_dec_ref(v_op_1610_);
v___x_1863_ = lean_box(0);
v_tag_1864_ = 0;
struct lean_results_1 _res = {v___x_1863_, v_tag_1864_};
return _res;
}
}
else
{
lean_object* v___x_1865_; uint8_t v_tag_1866_; 
lean_dec(v_a_1774_);
lean_dec_ref(v_binderType_1770_);
lean_dec_ref(v_f_1754_);
lean_dec_ref(v_op_1610_);
v___x_1865_ = lean_box(0);
v_tag_1866_ = 0;
struct lean_results_1 _res = {v___x_1865_, v_tag_1866_};
return _res;
}
}
else
{
lean_object* v_a_1867_; uint8_t v_tag_1868_; 
lean_dec_ref(v_binderType_1770_);
lean_dec_ref(v_f_1754_);
lean_dec_ref(v_op_1610_);
v_a_1867_ = lean_ctor_get(v___x_1773_, 0);
lean_inc(v_a_1867_);
lean_dec_ref_known(v___x_1773_, 1);
v_tag_1868_ = 1;
struct lean_results_1 _res = {v_a_1867_, v_tag_1868_};
return _res;
}
}
else
{
lean_object* v___x_1869_; uint8_t v_tag_1870_; 
lean_dec_ref(v_body_1771_);
lean_dec_ref(v_binderType_1770_);
lean_dec_ref(v_f_1754_);
lean_dec_ref(v_op_1610_);
v___x_1869_ = lean_box(0);
v_tag_1870_ = 0;
struct lean_results_1 _res = {v___x_1869_, v_tag_1870_};
return _res;
}
}
else
{
lean_object* v___x_1871_; uint8_t v_tag_1872_; 
lean_dec(v_a_1769_);
lean_dec_ref(v_f_1754_);
lean_dec_ref(v_op_1610_);
v___x_1871_ = lean_box(0);
v_tag_1872_ = 0;
struct lean_results_1 _res = {v___x_1871_, v_tag_1872_};
return _res;
}
}
else
{
lean_object* v_a_1873_; uint8_t v_tag_1874_; 
lean_dec_ref(v_f_1754_);
lean_dec_ref(v_op_1610_);
v_a_1873_ = lean_ctor_get(v___x_1768_, 0);
lean_inc(v_a_1873_);
lean_dec_ref_known(v___x_1768_, 1);
v_tag_1874_ = 1;
struct lean_results_1 _res = {v_a_1873_, v_tag_1874_};
return _res;
}
}
else
{
lean_object* v_a_1875_; uint8_t v_tag_1876_; 
lean_dec_ref(v_f_1754_);
lean_dec_ref(v_op_1610_);
v_a_1875_ = lean_ctor_get(v___x_1766_, 0);
lean_inc(v_a_1875_);
lean_dec_ref_known(v___x_1766_, 1);
v_tag_1876_ = 1;
struct lean_results_1 _res = {v_a_1875_, v_tag_1876_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go___boxed(lean_object* v_op_1882_, lean_object* v_a_1883_, lean_object* v_a_1884_, lean_object* v_a_1885_, lean_object* v_a_1886_, lean_object* v_a_1887_, lean_object* v_a_1888_, lean_object* v_a_1889_, lean_object* v_a_1890_, lean_object* v_a_1891_, lean_object* v_a_1892_, lean_object* v_a_1893_){
_start:
{
lean_object* v_res_1894_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go(v_op_1882_, v_a_1883_, v_a_1884_, v_a_1885_, v_a_1886_, v_a_1887_, v_a_1888_, v_a_1889_, v_a_1890_, v_a_1891_, v_a_1892_);
v_res_1894_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1894_, 0, _res.v0);
}
lean_dec(v_a_1892_);
lean_dec_ref(v_a_1891_);
lean_dec(v_a_1890_);
lean_dec_ref(v_a_1889_);
lean_dec(v_a_1888_);
lean_dec_ref(v_a_1887_);
lean_dec(v_a_1886_);
lean_dec_ref(v_a_1885_);
lean_dec(v_a_1884_);
lean_dec(v_a_1883_);
return v_res_1894_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go_spec__0(lean_object* v_cls_1895_, lean_object* v_msg_1896_, lean_object* v___y_1897_, lean_object* v___y_1898_, lean_object* v___y_1899_, lean_object* v___y_1900_, lean_object* v___y_1901_, lean_object* v___y_1902_, lean_object* v___y_1903_, lean_object* v___y_1904_, lean_object* v___y_1905_, lean_object* v___y_1906_){
_start:
{
return l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go_spec__0___redArg(v_cls_1895_, v_msg_1896_, v___y_1903_, v___y_1904_, v___y_1905_, v___y_1906_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go_spec__0___boxed(lean_object* v_cls_1910_, lean_object* v_msg_1911_, lean_object* v___y_1912_, lean_object* v___y_1913_, lean_object* v___y_1914_, lean_object* v___y_1915_, lean_object* v___y_1916_, lean_object* v___y_1917_, lean_object* v___y_1918_, lean_object* v___y_1919_, lean_object* v___y_1920_, lean_object* v___y_1921_, lean_object* v___y_1922_){
_start:
{
lean_object* v_res_1923_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go_spec__0(v_cls_1910_, v_msg_1911_, v___y_1912_, v___y_1913_, v___y_1914_, v___y_1915_, v___y_1916_, v___y_1917_, v___y_1918_, v___y_1919_, v___y_1920_, v___y_1921_);
v_res_1923_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1923_, 0, _res.v0);
}
lean_dec(v___y_1921_);
lean_dec_ref(v___y_1920_);
lean_dec(v___y_1919_);
lean_dec_ref(v___y_1918_);
lean_dec(v___y_1917_);
lean_dec_ref(v___y_1916_);
lean_dec(v___y_1915_);
lean_dec_ref(v___y_1914_);
lean_dec(v___y_1913_);
lean_dec(v___y_1912_);
return v_res_1923_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go_spec__2(lean_object* v_00_u03b2_1924_, lean_object* v_m_1925_, lean_object* v_a_1926_){
_start:
{
uint8_t v___x_1927_; 
v___x_1927_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go_spec__2___redArg(v_m_1925_, v_a_1926_);
return v___x_1927_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go_spec__2___boxed(lean_object* v_00_u03b2_1928_, lean_object* v_m_1929_, lean_object* v_a_1930_){
_start:
{
uint8_t v_res_1931_; lean_object* v_r_1932_; 
v_res_1931_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go_spec__2(v_00_u03b2_1928_, v_m_1929_, v_a_1930_);
lean_dec(v_a_1930_);
lean_dec_ref(v_m_1929_);
v_r_1932_ = lean_box(v_res_1931_);
return v_r_1932_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_getOpId_x3f___lam__0(lean_object* v_op_1933_, lean_object* v_a_1934_, lean_object* v_s_1935_){
_start:
{
lean_object* v_structs_1936_; lean_object* v_opIdOf_1937_; lean_object* v_exprToOpIds_1938_; lean_object* v_steps_1939_; lean_object* v___x_1941_; uint8_t v_isShared_1942_; uint8_t v_isSharedCheck_1947_; 
v_structs_1936_ = lean_ctor_get(v_s_1935_, 0);
v_opIdOf_1937_ = lean_ctor_get(v_s_1935_, 1);
v_exprToOpIds_1938_ = lean_ctor_get(v_s_1935_, 2);
v_steps_1939_ = lean_ctor_get(v_s_1935_, 3);
v_isSharedCheck_1947_ = !lean_is_exclusive(v_s_1935_);
if (v_isSharedCheck_1947_ == 0)
{
v___x_1941_ = v_s_1935_;
v_isShared_1942_ = v_isSharedCheck_1947_;
goto v_resetjp_1940_;
}
else
{
lean_inc(v_steps_1939_);
lean_inc(v_exprToOpIds_1938_);
lean_inc(v_opIdOf_1937_);
lean_inc(v_structs_1936_);
lean_dec(v_s_1935_);
v___x_1941_ = lean_box(0);
v_isShared_1942_ = v_isSharedCheck_1947_;
goto v_resetjp_1940_;
}
v_resetjp_1940_:
{
lean_object* v___x_1943_; lean_object* v___x_1945_; 
v___x_1943_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_insertOpId_spec__0___redArg(v_opIdOf_1937_, v_op_1933_, v_a_1934_);
if (v_isShared_1942_ == 0)
{
lean_ctor_set(v___x_1941_, 1, v___x_1943_);
v___x_1945_ = v___x_1941_;
goto v_reusejp_1944_;
}
else
{
lean_object* v_reuseFailAlloc_1946_; 
v_reuseFailAlloc_1946_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1946_, 0, v_structs_1936_);
lean_ctor_set(v_reuseFailAlloc_1946_, 1, v___x_1943_);
lean_ctor_set(v_reuseFailAlloc_1946_, 2, v_exprToOpIds_1938_);
lean_ctor_set(v_reuseFailAlloc_1946_, 3, v_steps_1939_);
v___x_1945_ = v_reuseFailAlloc_1946_;
goto v_reusejp_1944_;
}
v_reusejp_1944_:
{
return v___x_1945_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_getOpId_x3f(lean_object* v_op_1948_, lean_object* v_a_1949_, lean_object* v_a_1950_, lean_object* v_a_1951_, lean_object* v_a_1952_, lean_object* v_a_1953_, lean_object* v_a_1954_, lean_object* v_a_1955_, lean_object* v_a_1956_, lean_object* v_a_1957_, lean_object* v_a_1958_){
_start:
{
lean_object* v___y_1960_; uint8_t v___y_1961_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_get_x27___redArg(v_a_1949_, v_a_1957_);
v___y_1960_ = _res.v0;
v___y_1961_ = _res.v1;
}
if (v___y_1961_ == 0)
{
lean_object* v_opIdOf_1962_; lean_object* v___x_1963_; 
v_opIdOf_1962_ = lean_ctor_get(v___y_1960_, 1);
lean_inc_ref(v_opIdOf_1962_);
lean_dec(v___y_1960_);
v___x_1963_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_AC_getTermOpIds_spec__0___redArg(v_opIdOf_1962_, v_op_1948_);
lean_dec_ref(v_opIdOf_1962_);
if (lean_obj_tag(v___x_1963_) == 1)
{
lean_object* v_val_1964_; uint8_t v_tag_1965_; 
lean_dec_ref(v_op_1948_);
v_val_1964_ = lean_ctor_get(v___x_1963_, 0);
lean_inc(v_val_1964_);
lean_dec_ref_known(v___x_1963_, 1);
v_tag_1965_ = 0;
struct lean_results_1 _res = {v_val_1964_, v_tag_1965_};
return _res;
}
else
{
lean_object* v___y_1966_; uint8_t v___y_1967_; 
lean_dec(v___x_1963_);
lean_inc_ref(v_op_1948_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_getOpId_x3f_go(v_op_1948_, v_a_1949_, v_a_1950_, v_a_1951_, v_a_1952_, v_a_1953_, v_a_1954_, v_a_1955_, v_a_1956_, v_a_1957_, v_a_1958_);
v___y_1966_ = _res.v0;
v___y_1967_ = _res.v1;
}
if (v___y_1967_ == 0)
{
lean_object* v___f_1968_; lean_object* v___x_1969_; lean_object* v___y_1970_; uint8_t v___y_1971_; 
lean_inc(v___y_1966_);
v___f_1968_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_AC_getOpId_x3f___lam__0), 3, 2);
lean_closure_set(v___f_1968_, 0, v_op_1948_);
lean_closure_set(v___f_1968_, 1, v___y_1966_);
v___x_1969_ = l_Lean_Meta_Grind_AC_acExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_1969_, v___f_1968_, v_a_1949_);
v___y_1970_ = _res.v0;
v___y_1971_ = _res.v1;
}
if (v___y_1971_ == 0)
{
uint8_t v_tag_1972_; 
lean_dec(v___y_1970_);
v_tag_1972_ = 0;
struct lean_results_1 _res = {v___y_1966_, v_tag_1972_};
return _res;
}
else
{
uint8_t v_tag_1973_; 
lean_dec(v___y_1966_);
v_tag_1973_ = 1;
struct lean_results_1 _res = {v___y_1970_, v_tag_1973_};
return _res;
}
}
else
{
lean_dec_ref(v_op_1948_);
struct lean_results_1 _res = {v___y_1966_, v___y_1967_};
return _res;
}
}
}
else
{
uint8_t v_tag_1974_; 
lean_dec_ref(v_op_1948_);
v_tag_1974_ = 1;
struct lean_results_1 _res = {v___y_1960_, v_tag_1974_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_getOpId_x3f___boxed(lean_object* v_op_1975_, lean_object* v_a_1976_, lean_object* v_a_1977_, lean_object* v_a_1978_, lean_object* v_a_1979_, lean_object* v_a_1980_, lean_object* v_a_1981_, lean_object* v_a_1982_, lean_object* v_a_1983_, lean_object* v_a_1984_, lean_object* v_a_1985_, lean_object* v_a_1986_){
_start:
{
lean_object* v_res_1987_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_getOpId_x3f(v_op_1975_, v_a_1976_, v_a_1977_, v_a_1978_, v_a_1979_, v_a_1980_, v_a_1981_, v_a_1982_, v_a_1983_, v_a_1984_, v_a_1985_);
v_res_1987_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1987_, 0, _res.v0);
}
lean_dec(v_a_1985_);
lean_dec_ref(v_a_1984_);
lean_dec(v_a_1983_);
lean_dec_ref(v_a_1982_);
lean_dec(v_a_1981_);
lean_dec_ref(v_a_1980_);
lean_dec(v_a_1979_);
lean_dec_ref(v_a_1978_);
lean_dec(v_a_1977_);
lean_dec(v_a_1976_);
return v_res_1987_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_isOp_x3f(lean_object* v_e_1988_, lean_object* v_a_1989_, lean_object* v_a_1990_, lean_object* v_a_1991_, lean_object* v_a_1992_, lean_object* v_a_1993_, lean_object* v_a_1994_, lean_object* v_a_1995_, lean_object* v_a_1996_, lean_object* v_a_1997_, lean_object* v_a_1998_, lean_object* v_a_1999_){
_start:
{
uint8_t v___x_2004_; 
v___x_2004_ = l_Lean_Expr_isApp(v_e_1988_);
if (v___x_2004_ == 0)
{
goto v___jp_2001_;
}
else
{
lean_object* v___x_2005_; uint8_t v___x_2006_; 
v___x_2005_ = l_Lean_Expr_appFn_x21(v_e_1988_);
v___x_2006_ = l_Lean_Expr_isApp(v___x_2005_);
if (v___x_2006_ == 0)
{
lean_dec_ref(v___x_2005_);
goto v___jp_2001_;
}
else
{
lean_object* v___y_2007_; uint8_t v___y_2008_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_getOp(v_a_1989_, v_a_1990_, v_a_1991_, v_a_1992_, v_a_1993_, v_a_1994_, v_a_1995_, v_a_1996_, v_a_1997_, v_a_1998_, v_a_1999_);
v___y_2007_ = _res.v0;
v___y_2008_ = _res.v1;
}
if (v___y_2008_ == 0)
{
lean_object* v___x_2009_; size_t v___x_2010_; size_t v___x_2011_; uint8_t v___x_2012_; 
v___x_2009_ = l_Lean_Expr_appFn_x21(v___x_2005_);
v___x_2010_ = lean_ptr_addr(v___x_2009_);
lean_dec_ref(v___x_2009_);
v___x_2011_ = lean_ptr_addr(v___y_2007_);
lean_dec(v___y_2007_);
v___x_2012_ = lean_usize_dec_eq(v___x_2010_, v___x_2011_);
if (v___x_2012_ == 0)
{
lean_object* v___x_2013_; uint8_t v_tag_2014_; 
lean_dec_ref(v___x_2005_);
v___x_2013_ = lean_box(0);
v_tag_2014_ = 0;
struct lean_results_1 _res = {v___x_2013_, v_tag_2014_};
return _res;
}
else
{
lean_object* v___x_2015_; lean_object* v___x_2016_; lean_object* v___x_2017_; lean_object* v___x_2018_; uint8_t v_tag_2019_; 
v___x_2015_ = l_Lean_Expr_appArg_x21(v___x_2005_);
lean_dec_ref(v___x_2005_);
v___x_2016_ = l_Lean_Expr_appArg_x21(v_e_1988_);
v___x_2017_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2017_, 0, v___x_2015_);
lean_ctor_set(v___x_2017_, 1, v___x_2016_);
v___x_2018_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2018_, 0, v___x_2017_);
v_tag_2019_ = 0;
struct lean_results_1 _res = {v___x_2018_, v_tag_2019_};
return _res;
}
}
else
{
uint8_t v_tag_2020_; 
lean_dec_ref(v___x_2005_);
v_tag_2020_ = 1;
struct lean_results_1 _res = {v___y_2007_, v_tag_2020_};
return _res;
}
}
}
v___jp_2001_:
{
lean_object* v___x_2002_; uint8_t v_tag_2003_; 
v___x_2002_ = lean_box(0);
v_tag_2003_ = 0;
struct lean_results_1 _res = {v___x_2002_, v_tag_2003_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_isOp_x3f___boxed(lean_object* v_e_2021_, lean_object* v_a_2022_, lean_object* v_a_2023_, lean_object* v_a_2024_, lean_object* v_a_2025_, lean_object* v_a_2026_, lean_object* v_a_2027_, lean_object* v_a_2028_, lean_object* v_a_2029_, lean_object* v_a_2030_, lean_object* v_a_2031_, lean_object* v_a_2032_, lean_object* v_a_2033_){
_start:
{
lean_object* v_res_2034_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_isOp_x3f(v_e_2021_, v_a_2022_, v_a_2023_, v_a_2024_, v_a_2025_, v_a_2026_, v_a_2027_, v_a_2028_, v_a_2029_, v_a_2030_, v_a_2031_, v_a_2032_);
v_res_2034_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2034_, 0, _res.v0);
}
lean_dec(v_a_2032_);
lean_dec_ref(v_a_2031_);
lean_dec(v_a_2030_);
lean_dec_ref(v_a_2029_);
lean_dec(v_a_2028_);
lean_dec_ref(v_a_2027_);
lean_dec(v_a_2026_);
lean_dec_ref(v_a_2025_);
lean_dec(v_a_2024_);
lean_dec(v_a_2023_);
lean_dec(v_a_2022_);
lean_dec_ref(v_e_2021_);
return v_res_2034_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_isCommutative(lean_object* v_a_2035_, lean_object* v_a_2036_, lean_object* v_a_2037_, lean_object* v_a_2038_, lean_object* v_a_2039_, lean_object* v_a_2040_, lean_object* v_a_2041_, lean_object* v_a_2042_, lean_object* v_a_2043_, lean_object* v_a_2044_, lean_object* v_a_2045_){
_start:
{
lean_object* v___y_2047_; uint8_t v___y_2048_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_ACM_getStruct(v_a_2035_, v_a_2036_, v_a_2037_, v_a_2038_, v_a_2039_, v_a_2040_, v_a_2041_, v_a_2042_, v_a_2043_, v_a_2044_, v_a_2045_);
v___y_2047_ = _res.v0;
v___y_2048_ = _res.v1;
}
if (v___y_2048_ == 0)
{
lean_object* v_commInst_x3f_2049_; 
v_commInst_x3f_2049_ = lean_ctor_get(v___y_2047_, 7);
lean_inc(v_commInst_x3f_2049_);
lean_dec(v___y_2047_);
if (!lean_is_scalar(v_commInst_x3f_2049_))
{
uint8_t v___x_2053_; uint8_t v_tag_2054_; lean_object* v___x_2055_; 
lean_dec_ref_known(v_commInst_x3f_2049_, 1);
v___x_2053_ = 1;
v_tag_2054_ = 0;
v___x_2055_ = lean_box(v___x_2053_);
struct lean_results_1 _res = {v___x_2055_, v_tag_2054_};
return _res;
}
else
{
uint8_t v___x_2050_; uint8_t v_tag_2051_; lean_object* v___x_2052_; 
v___x_2050_ = 0;
v_tag_2051_ = 0;
v___x_2052_ = lean_box(v___x_2050_);
struct lean_results_1 _res = {v___x_2052_, v_tag_2051_};
return _res;
}
}
else
{
uint8_t v_tag_2056_; 
v_tag_2056_ = 1;
struct lean_results_1 _res = {v___y_2047_, v_tag_2056_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_isCommutative___boxed(lean_object* v_a_2057_, lean_object* v_a_2058_, lean_object* v_a_2059_, lean_object* v_a_2060_, lean_object* v_a_2061_, lean_object* v_a_2062_, lean_object* v_a_2063_, lean_object* v_a_2064_, lean_object* v_a_2065_, lean_object* v_a_2066_, lean_object* v_a_2067_, lean_object* v_a_2068_){
_start:
{
lean_object* v_res_2069_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_isCommutative(v_a_2057_, v_a_2058_, v_a_2059_, v_a_2060_, v_a_2061_, v_a_2062_, v_a_2063_, v_a_2064_, v_a_2065_, v_a_2066_, v_a_2067_);
v_res_2069_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2069_, 0, _res.v0);
}
lean_dec(v_a_2067_);
lean_dec_ref(v_a_2066_);
lean_dec(v_a_2065_);
lean_dec_ref(v_a_2064_);
lean_dec(v_a_2063_);
lean_dec_ref(v_a_2062_);
lean_dec(v_a_2061_);
lean_dec_ref(v_a_2060_);
lean_dec(v_a_2059_);
lean_dec(v_a_2058_);
lean_dec(v_a_2057_);
return v_res_2069_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_hasNeutral(lean_object* v_a_2070_, lean_object* v_a_2071_, lean_object* v_a_2072_, lean_object* v_a_2073_, lean_object* v_a_2074_, lean_object* v_a_2075_, lean_object* v_a_2076_, lean_object* v_a_2077_, lean_object* v_a_2078_, lean_object* v_a_2079_, lean_object* v_a_2080_){
_start:
{
lean_object* v___y_2082_; uint8_t v___y_2083_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_ACM_getStruct(v_a_2070_, v_a_2071_, v_a_2072_, v_a_2073_, v_a_2074_, v_a_2075_, v_a_2076_, v_a_2077_, v_a_2078_, v_a_2079_, v_a_2080_);
v___y_2082_ = _res.v0;
v___y_2083_ = _res.v1;
}
if (v___y_2083_ == 0)
{
lean_object* v_neutralInst_x3f_2084_; 
v_neutralInst_x3f_2084_ = lean_ctor_get(v___y_2082_, 8);
lean_inc(v_neutralInst_x3f_2084_);
lean_dec(v___y_2082_);
if (!lean_is_scalar(v_neutralInst_x3f_2084_))
{
uint8_t v___x_2088_; uint8_t v_tag_2089_; lean_object* v___x_2090_; 
lean_dec_ref_known(v_neutralInst_x3f_2084_, 1);
v___x_2088_ = 1;
v_tag_2089_ = 0;
v___x_2090_ = lean_box(v___x_2088_);
struct lean_results_1 _res = {v___x_2090_, v_tag_2089_};
return _res;
}
else
{
uint8_t v___x_2085_; uint8_t v_tag_2086_; lean_object* v___x_2087_; 
v___x_2085_ = 0;
v_tag_2086_ = 0;
v___x_2087_ = lean_box(v___x_2085_);
struct lean_results_1 _res = {v___x_2087_, v_tag_2086_};
return _res;
}
}
else
{
uint8_t v_tag_2091_; 
v_tag_2091_ = 1;
struct lean_results_1 _res = {v___y_2082_, v_tag_2091_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_hasNeutral___boxed(lean_object* v_a_2092_, lean_object* v_a_2093_, lean_object* v_a_2094_, lean_object* v_a_2095_, lean_object* v_a_2096_, lean_object* v_a_2097_, lean_object* v_a_2098_, lean_object* v_a_2099_, lean_object* v_a_2100_, lean_object* v_a_2101_, lean_object* v_a_2102_, lean_object* v_a_2103_){
_start:
{
lean_object* v_res_2104_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_hasNeutral(v_a_2092_, v_a_2093_, v_a_2094_, v_a_2095_, v_a_2096_, v_a_2097_, v_a_2098_, v_a_2099_, v_a_2100_, v_a_2101_, v_a_2102_);
v_res_2104_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2104_, 0, _res.v0);
}
lean_dec(v_a_2102_);
lean_dec_ref(v_a_2101_);
lean_dec(v_a_2100_);
lean_dec_ref(v_a_2099_);
lean_dec(v_a_2098_);
lean_dec_ref(v_a_2097_);
lean_dec(v_a_2096_);
lean_dec_ref(v_a_2095_);
lean_dec(v_a_2094_);
lean_dec(v_a_2093_);
lean_dec(v_a_2092_);
return v_res_2104_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_isIdempotent(lean_object* v_a_2105_, lean_object* v_a_2106_, lean_object* v_a_2107_, lean_object* v_a_2108_, lean_object* v_a_2109_, lean_object* v_a_2110_, lean_object* v_a_2111_, lean_object* v_a_2112_, lean_object* v_a_2113_, lean_object* v_a_2114_, lean_object* v_a_2115_){
_start:
{
lean_object* v___y_2117_; uint8_t v___y_2118_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_ACM_getStruct(v_a_2105_, v_a_2106_, v_a_2107_, v_a_2108_, v_a_2109_, v_a_2110_, v_a_2111_, v_a_2112_, v_a_2113_, v_a_2114_, v_a_2115_);
v___y_2117_ = _res.v0;
v___y_2118_ = _res.v1;
}
if (v___y_2118_ == 0)
{
lean_object* v_idempotentInst_x3f_2119_; 
v_idempotentInst_x3f_2119_ = lean_ctor_get(v___y_2117_, 6);
lean_inc(v_idempotentInst_x3f_2119_);
lean_dec(v___y_2117_);
if (!lean_is_scalar(v_idempotentInst_x3f_2119_))
{
uint8_t v___x_2123_; uint8_t v_tag_2124_; lean_object* v___x_2125_; 
lean_dec_ref_known(v_idempotentInst_x3f_2119_, 1);
v___x_2123_ = 1;
v_tag_2124_ = 0;
v___x_2125_ = lean_box(v___x_2123_);
struct lean_results_1 _res = {v___x_2125_, v_tag_2124_};
return _res;
}
else
{
uint8_t v___x_2120_; uint8_t v_tag_2121_; lean_object* v___x_2122_; 
v___x_2120_ = 0;
v_tag_2121_ = 0;
v___x_2122_ = lean_box(v___x_2120_);
struct lean_results_1 _res = {v___x_2122_, v_tag_2121_};
return _res;
}
}
else
{
uint8_t v_tag_2126_; 
v_tag_2126_ = 1;
struct lean_results_1 _res = {v___y_2117_, v_tag_2126_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_isIdempotent___boxed(lean_object* v_a_2127_, lean_object* v_a_2128_, lean_object* v_a_2129_, lean_object* v_a_2130_, lean_object* v_a_2131_, lean_object* v_a_2132_, lean_object* v_a_2133_, lean_object* v_a_2134_, lean_object* v_a_2135_, lean_object* v_a_2136_, lean_object* v_a_2137_, lean_object* v_a_2138_){
_start:
{
lean_object* v_res_2139_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_isIdempotent(v_a_2127_, v_a_2128_, v_a_2129_, v_a_2130_, v_a_2131_, v_a_2132_, v_a_2133_, v_a_2134_, v_a_2135_, v_a_2136_, v_a_2137_);
v_res_2139_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2139_, 0, _res.v0);
}
lean_dec(v_a_2137_);
lean_dec_ref(v_a_2136_);
lean_dec(v_a_2135_);
lean_dec_ref(v_a_2134_);
lean_dec(v_a_2133_);
lean_dec_ref(v_a_2132_);
lean_dec(v_a_2131_);
lean_dec_ref(v_a_2130_);
lean_dec(v_a_2129_);
lean_dec(v_a_2128_);
lean_dec(v_a_2127_);
return v_res_2139_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_AC_Types(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_ProveEq(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_RingId(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Simp(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_AC_Util(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_AC_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_ProveEq(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_RingId(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc = _init_l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc();
lean_mark_persistent(l___private_Lean_Meta_Tactic_Grind_AC_Util_0__Lean_Meta_Grind_AC_notAssoc);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_AC_Util(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_AC_Types(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_ProveEq(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_RingId(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Simp(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_AC_Util(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_AC_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_ProveEq(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_RingId(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_AC_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_AC_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_AC_Util(builtin);
}
#ifdef __cplusplus
}
#endif
