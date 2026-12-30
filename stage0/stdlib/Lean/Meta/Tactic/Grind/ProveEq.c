// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.ProveEq
// Imports: public import Lean.Meta.Tactic.Grind.Types import Init.Grind.Util import Lean.Meta.Tactic.Grind.Simp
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
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
uint64_t l_Lean_Expr_hash(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_mkLambda(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_mkForall(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Expr_letE___override(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Grind_alreadyInternalized___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_preprocessLight___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_grind_internalize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_grind_process_to_do(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_isEqv___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_hasSameType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_mkBVar(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_grind_mk_heq_proof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_name_append_index_after(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
struct lean_results_1 l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_reverse___redArg(lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_grind_mk_eq_proof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_withoutModifyingState___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_ensureInternalized_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_ensureInternalized_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_ensureInternalized_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_ensureInternalized_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_ensureInternalized(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_ensureInternalized___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_inBinder___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_inBinder___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_inBinder(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_inBinder___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_withIncOffset___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_withIncOffset___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_withIncOffset(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_withIncOffset___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_mkLambdaWithBodyAndVarType_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_x"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_mkLambdaWithBodyAndVarType_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_mkLambdaWithBodyAndVarType_spec__0___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_mkLambdaWithBodyAndVarType_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_mkLambdaWithBodyAndVarType_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(181, 1, 28, 251, 11, 9, 217, 106)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_mkLambdaWithBodyAndVarType_spec__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_mkLambdaWithBodyAndVarType_spec__0___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_mkLambdaWithBodyAndVarType_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_mkLambdaWithBodyAndVarType_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_mkLambdaWithBodyAndVarType(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_mkLambdaWithBodyAndVarType___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__1_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__2_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__2_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__2_spec__4_spec__5_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__2_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__2_spec__4___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_goCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_goCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__1_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__2_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__2_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__2_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__2_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__2_spec__4_spec__5_spec__6(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f___closed__1;
static const lean_array_object l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f___closed__3;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f___closed__4_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Grind"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f___closed__5_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "abstractFn"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f___closed__7_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f___closed__5_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f___closed__7_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f___closed__6_value),LEAN_SCALAR_PTR_LITERAL(5, 46, 159, 125, 153, 141, 125, 236)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f___closed__7_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract_spec__0___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract_spec__0___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract_spec__0___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "grind"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "debug"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "proveEq"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__1_value),LEAN_SCALAR_PTR_LITERAL(92, 174, 15, 22, 76, 124, 59, 78)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__2_value),LEAN_SCALAR_PTR_LITERAL(80, 31, 36, 78, 142, 219, 66, 96)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__4_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__5_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__6;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "abstract: ("};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__7_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__8;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = ") = ("};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__9_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__10;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__11 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__11_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__12;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_proveEq_x3f___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_proveEq_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_proveEq_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l_Lean_Meta_Grind_proveEq_x3f___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_proveEq_x3f___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_proveEq_x3f___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_proveEq_x3f___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_proveEq_x3f(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_proveEq_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_proveHEq_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_proveHEq_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_proveHEq_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_proveHEq_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_ensureInternalized_spec__0___redArg(lean_object* v_e_1_, lean_object* v___y_2_){
_start:
{
uint8_t v___x_4_; 
v___x_4_ = l_Lean_Expr_hasMVar(v_e_1_);
if (v___x_4_ == 0)
{
uint8_t v_tag_5_; 
v_tag_5_ = 0;
struct lean_results_1 _res = {v_e_1_, v_tag_5_};
return _res;
}
else
{
lean_object* v___x_6_; lean_object* v_mctx_7_; lean_object* v___x_8_; lean_object* v_fst_9_; lean_object* v_snd_10_; lean_object* v___x_11_; lean_object* v_cache_12_; lean_object* v_zetaDeltaFVarIds_13_; lean_object* v_postponed_14_; lean_object* v_diag_15_; lean_object* v___x_17_; uint8_t v_isShared_18_; uint8_t v_isSharedCheck_24_; 
v___x_6_ = lean_st_ref_get(v___y_2_);
v_mctx_7_ = lean_ctor_get(v___x_6_, 0);
lean_inc_ref(v_mctx_7_);
lean_dec(v___x_6_);
v___x_8_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_1_, v_mctx_7_);
v_fst_9_ = lean_ctor_get(v___x_8_, 0);
lean_inc(v_fst_9_);
v_snd_10_ = lean_ctor_get(v___x_8_, 1);
lean_inc(v_snd_10_);
lean_dec_ref(v___x_8_);
v___x_11_ = lean_st_ref_take(v___y_2_);
v_cache_12_ = lean_ctor_get(v___x_11_, 1);
v_zetaDeltaFVarIds_13_ = lean_ctor_get(v___x_11_, 2);
v_postponed_14_ = lean_ctor_get(v___x_11_, 3);
v_diag_15_ = lean_ctor_get(v___x_11_, 4);
v_isSharedCheck_24_ = !lean_is_exclusive(v___x_11_);
if (v_isSharedCheck_24_ == 0)
{
lean_object* v_unused_25_; 
v_unused_25_ = lean_ctor_get(v___x_11_, 0);
lean_dec(v_unused_25_);
v___x_17_ = v___x_11_;
v_isShared_18_ = v_isSharedCheck_24_;
goto v_resetjp_16_;
}
else
{
lean_inc(v_diag_15_);
lean_inc(v_postponed_14_);
lean_inc(v_zetaDeltaFVarIds_13_);
lean_inc(v_cache_12_);
lean_dec(v___x_11_);
v___x_17_ = lean_box(0);
v_isShared_18_ = v_isSharedCheck_24_;
goto v_resetjp_16_;
}
v_resetjp_16_:
{
lean_object* v___x_20_; 
if (v_isShared_18_ == 0)
{
lean_ctor_set(v___x_17_, 0, v_snd_10_);
v___x_20_ = v___x_17_;
goto v_reusejp_19_;
}
else
{
lean_object* v_reuseFailAlloc_23_; 
v_reuseFailAlloc_23_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_23_, 0, v_snd_10_);
lean_ctor_set(v_reuseFailAlloc_23_, 1, v_cache_12_);
lean_ctor_set(v_reuseFailAlloc_23_, 2, v_zetaDeltaFVarIds_13_);
lean_ctor_set(v_reuseFailAlloc_23_, 3, v_postponed_14_);
lean_ctor_set(v_reuseFailAlloc_23_, 4, v_diag_15_);
v___x_20_ = v_reuseFailAlloc_23_;
goto v_reusejp_19_;
}
v_reusejp_19_:
{
lean_object* v___x_21_; uint8_t v_tag_22_; 
v___x_21_ = lean_st_ref_put(v___y_2_, v___x_20_);
v_tag_22_ = 0;
struct lean_results_1 _res = {v_fst_9_, v_tag_22_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_ensureInternalized_spec__0___redArg___boxed(lean_object* v_e_26_, lean_object* v___y_27_, lean_object* v___y_28_){
_start:
{
lean_object* v_res_29_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_ensureInternalized_spec__0___redArg(v_e_26_, v___y_27_);
v_res_29_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_29_, 0, _res.v0);
}
lean_dec(v___y_27_);
return v_res_29_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_ensureInternalized_spec__0(lean_object* v_e_30_, lean_object* v___y_31_, lean_object* v___y_32_, lean_object* v___y_33_, lean_object* v___y_34_, lean_object* v___y_35_, lean_object* v___y_36_, lean_object* v___y_37_, lean_object* v___y_38_, lean_object* v___y_39_, lean_object* v___y_40_){
_start:
{
return l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_ensureInternalized_spec__0___redArg(v_e_30_, v___y_38_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_ensureInternalized_spec__0___boxed(lean_object* v_e_44_, lean_object* v___y_45_, lean_object* v___y_46_, lean_object* v___y_47_, lean_object* v___y_48_, lean_object* v___y_49_, lean_object* v___y_50_, lean_object* v___y_51_, lean_object* v___y_52_, lean_object* v___y_53_, lean_object* v___y_54_, lean_object* v___y_55_){
_start:
{
lean_object* v_res_56_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_ensureInternalized_spec__0(v_e_44_, v___y_45_, v___y_46_, v___y_47_, v___y_48_, v___y_49_, v___y_50_, v___y_51_, v___y_52_, v___y_53_, v___y_54_);
v_res_56_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_56_, 0, _res.v0);
}
lean_dec(v___y_54_);
lean_dec_ref(v___y_53_);
lean_dec(v___y_52_);
lean_dec_ref(v___y_51_);
lean_dec(v___y_50_);
lean_dec_ref(v___y_49_);
lean_dec(v___y_48_);
lean_dec_ref(v___y_47_);
lean_dec(v___y_46_);
lean_dec(v___y_45_);
return v_res_56_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_ensureInternalized(lean_object* v_e_57_, lean_object* v_a_58_, lean_object* v_a_59_, lean_object* v_a_60_, lean_object* v_a_61_, lean_object* v_a_62_, lean_object* v_a_63_, lean_object* v_a_64_, lean_object* v_a_65_, lean_object* v_a_66_, lean_object* v_a_67_){
_start:
{
lean_object* v___y_69_; uint8_t v___y_70_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_e_57_, v_a_58_);
v___y_69_ = _res.v0;
v___y_70_ = _res.v1;
}
if (v___y_70_ == 0)
{
uint8_t v___x_71_; 
v___x_71_ = lean_unbox(v___y_69_);
lean_dec(v___y_69_);
if (v___x_71_ == 0)
{
lean_object* v___y_72_; uint8_t v___y_73_; lean_object* v___y_74_; uint8_t v___y_75_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_ensureInternalized_spec__0___redArg(v_e_57_, v_a_65_);
v___y_72_ = _res.v0;
v___y_73_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_Meta_Grind_preprocessLight___redArg(v___y_72_, v_a_59_, v_a_60_, v_a_61_, v_a_62_, v_a_63_, v_a_64_, v_a_65_, v_a_66_, v_a_67_);
v___y_74_ = _res.v0;
v___y_75_ = _res.v1;
}
if (v___y_75_ == 0)
{
lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; 
v___x_76_ = lean_unsigned_to_nat(0u);
v___x_77_ = lean_box(0);
lean_inc(v___y_74_);
v___x_78_ = lean_grind_internalize(v___y_74_, v___x_76_, v___x_77_, v_a_58_, v_a_59_, v_a_60_, v_a_61_, v_a_62_, v_a_63_, v_a_64_, v_a_65_, v_a_66_, v_a_67_);
if (lean_ptr_tag(v___x_78_) == 0)
{
uint8_t v_tag_79_; 
lean_dec_ref_known(v___x_78_, 1);
v_tag_79_ = 0;
struct lean_results_1 _res = {v___y_74_, v_tag_79_};
return _res;
}
else
{
lean_object* v_a_80_; uint8_t v_tag_81_; 
lean_dec(v___y_74_);
v_a_80_ = lean_ctor_get(v___x_78_, 0);
lean_inc(v_a_80_);
lean_dec_ref_known(v___x_78_, 1);
v_tag_81_ = 1;
struct lean_results_1 _res = {v_a_80_, v_tag_81_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_74_, v___y_75_};
return _res;
}
}
else
{
uint8_t v_tag_82_; 
v_tag_82_ = 0;
struct lean_results_1 _res = {v_e_57_, v_tag_82_};
return _res;
}
}
else
{
uint8_t v_tag_83_; 
lean_dec_ref(v_e_57_);
v_tag_83_ = 1;
struct lean_results_1 _res = {v___y_69_, v_tag_83_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_ensureInternalized___boxed(lean_object* v_e_84_, lean_object* v_a_85_, lean_object* v_a_86_, lean_object* v_a_87_, lean_object* v_a_88_, lean_object* v_a_89_, lean_object* v_a_90_, lean_object* v_a_91_, lean_object* v_a_92_, lean_object* v_a_93_, lean_object* v_a_94_, lean_object* v_a_95_){
_start:
{
lean_object* v_res_96_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_ensureInternalized(v_e_84_, v_a_85_, v_a_86_, v_a_87_, v_a_88_, v_a_89_, v_a_90_, v_a_91_, v_a_92_, v_a_93_, v_a_94_);
v_res_96_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_96_, 0, _res.v0);
}
lean_dec(v_a_94_);
lean_dec_ref(v_a_93_);
lean_dec(v_a_92_);
lean_dec_ref(v_a_91_);
lean_dec(v_a_90_);
lean_dec_ref(v_a_89_);
lean_dec(v_a_88_);
lean_dec_ref(v_a_87_);
lean_dec(v_a_86_);
lean_dec(v_a_85_);
return v_res_96_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_inBinder___redArg(lean_object* v_a_97_, lean_object* v_a_98_){
_start:
{
lean_object* v___x_100_; uint8_t v___x_101_; lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_104_; uint8_t v_tag_105_; 
v___x_100_ = lean_unsigned_to_nat(0u);
v___x_101_ = lean_nat_dec_lt(v___x_100_, v_a_97_);
v___x_102_ = lean_box(v___x_101_);
v___x_103_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_103_, 0, v___x_102_);
lean_ctor_set(v___x_103_, 1, v_a_98_);
v___x_104_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_104_, 0, v___x_103_);
v_tag_105_ = 0;
struct lean_results_1 _res = {v___x_104_, v_tag_105_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_inBinder___redArg___boxed(lean_object* v_a_106_, lean_object* v_a_107_, lean_object* v_a_108_){
_start:
{
lean_object* v_res_109_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_inBinder___redArg(v_a_106_, v_a_107_);
v_res_109_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_109_, 0, _res.v0);
}
lean_dec(v_a_106_);
return v_res_109_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_inBinder(lean_object* v_a_110_, lean_object* v_a_111_, lean_object* v_a_112_, lean_object* v_a_113_, lean_object* v_a_114_, lean_object* v_a_115_, lean_object* v_a_116_, lean_object* v_a_117_, lean_object* v_a_118_, lean_object* v_a_119_, lean_object* v_a_120_, lean_object* v_a_121_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_inBinder___redArg(v_a_110_, v_a_111_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_inBinder___boxed(lean_object* v_a_125_, lean_object* v_a_126_, lean_object* v_a_127_, lean_object* v_a_128_, lean_object* v_a_129_, lean_object* v_a_130_, lean_object* v_a_131_, lean_object* v_a_132_, lean_object* v_a_133_, lean_object* v_a_134_, lean_object* v_a_135_, lean_object* v_a_136_, lean_object* v_a_137_){
_start:
{
lean_object* v_res_138_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_inBinder(v_a_125_, v_a_126_, v_a_127_, v_a_128_, v_a_129_, v_a_130_, v_a_131_, v_a_132_, v_a_133_, v_a_134_, v_a_135_, v_a_136_);
v_res_138_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_138_, 0, _res.v0);
}
lean_dec(v_a_136_);
lean_dec_ref(v_a_135_);
lean_dec(v_a_134_);
lean_dec_ref(v_a_133_);
lean_dec(v_a_132_);
lean_dec_ref(v_a_131_);
lean_dec(v_a_130_);
lean_dec_ref(v_a_129_);
lean_dec(v_a_128_);
lean_dec(v_a_127_);
lean_dec(v_a_125_);
return v_res_138_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_withIncOffset___redArg(lean_object* v_x_139_, lean_object* v_a_140_, lean_object* v_a_141_, lean_object* v_a_142_, lean_object* v_a_143_, lean_object* v_a_144_, lean_object* v_a_145_, lean_object* v_a_146_, lean_object* v_a_147_, lean_object* v_a_148_, lean_object* v_a_149_, lean_object* v_a_150_, lean_object* v_a_151_){
_start:
{
lean_object* v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; 
v___x_153_ = lean_unsigned_to_nat(1u);
v___x_154_ = lean_nat_add(v_a_140_, v___x_153_);
lean_inc(v_a_151_);
lean_inc_ref(v_a_150_);
lean_inc(v_a_149_);
lean_inc_ref(v_a_148_);
lean_inc(v_a_147_);
lean_inc_ref(v_a_146_);
lean_inc(v_a_145_);
lean_inc_ref(v_a_144_);
lean_inc(v_a_143_);
lean_inc(v_a_142_);
v___x_155_ = lean_apply_13(v_x_139_, v___x_154_, v_a_141_, v_a_142_, v_a_143_, v_a_144_, v_a_145_, v_a_146_, v_a_147_, v_a_148_, v_a_149_, v_a_150_, v_a_151_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_155_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_155_);
lean_dec_ref(v___x_155_);
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_withIncOffset___redArg___boxed(lean_object* v_x_156_, lean_object* v_a_157_, lean_object* v_a_158_, lean_object* v_a_159_, lean_object* v_a_160_, lean_object* v_a_161_, lean_object* v_a_162_, lean_object* v_a_163_, lean_object* v_a_164_, lean_object* v_a_165_, lean_object* v_a_166_, lean_object* v_a_167_, lean_object* v_a_168_, lean_object* v_a_169_){
_start:
{
lean_object* v_res_170_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_withIncOffset___redArg(v_x_156_, v_a_157_, v_a_158_, v_a_159_, v_a_160_, v_a_161_, v_a_162_, v_a_163_, v_a_164_, v_a_165_, v_a_166_, v_a_167_, v_a_168_);
v_res_170_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_170_, 0, _res.v0);
}
lean_dec(v_a_168_);
lean_dec_ref(v_a_167_);
lean_dec(v_a_166_);
lean_dec_ref(v_a_165_);
lean_dec(v_a_164_);
lean_dec_ref(v_a_163_);
lean_dec(v_a_162_);
lean_dec_ref(v_a_161_);
lean_dec(v_a_160_);
lean_dec(v_a_159_);
lean_dec(v_a_157_);
return v_res_170_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_withIncOffset(lean_object* v_00_u03b1_171_, lean_object* v_x_172_, lean_object* v_a_173_, lean_object* v_a_174_, lean_object* v_a_175_, lean_object* v_a_176_, lean_object* v_a_177_, lean_object* v_a_178_, lean_object* v_a_179_, lean_object* v_a_180_, lean_object* v_a_181_, lean_object* v_a_182_, lean_object* v_a_183_, lean_object* v_a_184_){
_start:
{
lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; 
v___x_186_ = lean_unsigned_to_nat(1u);
v___x_187_ = lean_nat_add(v_a_173_, v___x_186_);
lean_inc(v_a_184_);
lean_inc_ref(v_a_183_);
lean_inc(v_a_182_);
lean_inc_ref(v_a_181_);
lean_inc(v_a_180_);
lean_inc_ref(v_a_179_);
lean_inc(v_a_178_);
lean_inc_ref(v_a_177_);
lean_inc(v_a_176_);
lean_inc(v_a_175_);
v___x_188_ = lean_apply_13(v_x_172_, v___x_187_, v_a_174_, v_a_175_, v_a_176_, v_a_177_, v_a_178_, v_a_179_, v_a_180_, v_a_181_, v_a_182_, v_a_183_, v_a_184_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_188_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_188_);
lean_dec_ref(v___x_188_);
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_withIncOffset___boxed(lean_object* v_00_u03b1_189_, lean_object* v_x_190_, lean_object* v_a_191_, lean_object* v_a_192_, lean_object* v_a_193_, lean_object* v_a_194_, lean_object* v_a_195_, lean_object* v_a_196_, lean_object* v_a_197_, lean_object* v_a_198_, lean_object* v_a_199_, lean_object* v_a_200_, lean_object* v_a_201_, lean_object* v_a_202_, lean_object* v_a_203_){
_start:
{
lean_object* v_res_204_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_withIncOffset(v_00_u03b1_189_, v_x_190_, v_a_191_, v_a_192_, v_a_193_, v_a_194_, v_a_195_, v_a_196_, v_a_197_, v_a_198_, v_a_199_, v_a_200_, v_a_201_, v_a_202_);
v_res_204_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_204_, 0, _res.v0);
}
lean_dec(v_a_202_);
lean_dec_ref(v_a_201_);
lean_dec(v_a_200_);
lean_dec_ref(v_a_199_);
lean_dec(v_a_198_);
lean_dec_ref(v_a_197_);
lean_dec(v_a_196_);
lean_dec_ref(v_a_195_);
lean_dec(v_a_194_);
lean_dec(v_a_193_);
lean_dec(v_a_191_);
return v_res_204_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_mkLambdaWithBodyAndVarType_spec__0(lean_object* v_as_208_, size_t v_sz_209_, size_t v_i_210_, lean_object* v_b_211_){
_start:
{
uint8_t v___x_212_; 
v___x_212_ = lean_usize_dec_lt(v_i_210_, v_sz_209_);
if (v___x_212_ == 0)
{
return v_b_211_;
}
else
{
lean_object* v_fst_213_; lean_object* v_snd_214_; lean_object* v___x_216_; uint8_t v_isShared_217_; uint8_t v_isSharedCheck_231_; 
v_fst_213_ = lean_ctor_get(v_b_211_, 0);
v_snd_214_ = lean_ctor_get(v_b_211_, 1);
v_isSharedCheck_231_ = !lean_is_exclusive(v_b_211_);
if (v_isSharedCheck_231_ == 0)
{
v___x_216_ = v_b_211_;
v_isShared_217_ = v_isSharedCheck_231_;
goto v_resetjp_215_;
}
else
{
lean_inc(v_snd_214_);
lean_inc(v_fst_213_);
lean_dec(v_b_211_);
v___x_216_ = lean_box(0);
v_isShared_217_ = v_isSharedCheck_231_;
goto v_resetjp_215_;
}
v_resetjp_215_:
{
lean_object* v_a_218_; lean_object* v___x_219_; lean_object* v___x_220_; uint8_t v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_226_; 
v_a_218_ = lean_array_uget_borrowed(v_as_208_, v_i_210_);
v___x_219_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_mkLambdaWithBodyAndVarType_spec__0___closed__1));
lean_inc(v_fst_213_);
v___x_220_ = lean_name_append_index_after(v___x_219_, v_fst_213_);
v___x_221_ = 0;
lean_inc(v_a_218_);
v___x_222_ = l_Lean_mkLambda(v___x_220_, v___x_221_, v_a_218_, v_snd_214_);
v___x_223_ = lean_unsigned_to_nat(1u);
v___x_224_ = lean_nat_add(v_fst_213_, v___x_223_);
lean_dec(v_fst_213_);
if (v_isShared_217_ == 0)
{
lean_ctor_set(v___x_216_, 1, v___x_222_);
lean_ctor_set(v___x_216_, 0, v___x_224_);
v___x_226_ = v___x_216_;
goto v_reusejp_225_;
}
else
{
lean_object* v_reuseFailAlloc_230_; 
v_reuseFailAlloc_230_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_230_, 0, v___x_224_);
lean_ctor_set(v_reuseFailAlloc_230_, 1, v___x_222_);
v___x_226_ = v_reuseFailAlloc_230_;
goto v_reusejp_225_;
}
v_reusejp_225_:
{
size_t v___x_227_; size_t v___x_228_; 
v___x_227_ = ((size_t)1ULL);
v___x_228_ = lean_usize_add(v_i_210_, v___x_227_);
v_i_210_ = v___x_228_;
v_b_211_ = v___x_226_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_mkLambdaWithBodyAndVarType_spec__0___boxed(lean_object* v_as_232_, lean_object* v_sz_233_, lean_object* v_i_234_, lean_object* v_b_235_){
_start:
{
size_t v_sz_boxed_236_; size_t v_i_boxed_237_; lean_object* v_res_238_; 
v_sz_boxed_236_ = lean_unbox_usize(v_sz_233_);
lean_dec(v_sz_233_);
v_i_boxed_237_ = lean_unbox_usize(v_i_234_);
lean_dec(v_i_234_);
v_res_238_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_mkLambdaWithBodyAndVarType_spec__0(v_as_232_, v_sz_boxed_236_, v_i_boxed_237_, v_b_235_);
lean_dec_ref(v_as_232_);
return v_res_238_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_mkLambdaWithBodyAndVarType(lean_object* v_varTypes_239_, lean_object* v_b_240_){
_start:
{
lean_object* v_i_241_; lean_object* v___x_242_; size_t v_sz_243_; size_t v___x_244_; lean_object* v___x_245_; lean_object* v_snd_246_; 
v_i_241_ = lean_unsigned_to_nat(0u);
v___x_242_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_242_, 0, v_i_241_);
lean_ctor_set(v___x_242_, 1, v_b_240_);
v_sz_243_ = lean_array_size(v_varTypes_239_);
v___x_244_ = ((size_t)0ULL);
v___x_245_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_mkLambdaWithBodyAndVarType_spec__0(v_varTypes_239_, v_sz_243_, v___x_244_, v___x_242_);
v_snd_246_ = lean_ctor_get(v___x_245_, 1);
lean_inc(v_snd_246_);
lean_dec_ref(v___x_245_);
return v_snd_246_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_mkLambdaWithBodyAndVarType___boxed(lean_object* v_varTypes_247_, lean_object* v_b_248_){
_start:
{
lean_object* v_res_249_; 
v_res_249_ = l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_mkLambdaWithBodyAndVarType(v_varTypes_247_, v_b_248_);
lean_dec_ref(v_varTypes_247_);
return v_res_249_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__1_spec__1___redArg(lean_object* v_a_250_, lean_object* v_x_251_){
_start:
{
if (!lean_is_scalar(v_x_251_))
{
lean_object* v_key_253_; lean_object* v_value_254_; lean_object* v_tail_255_; lean_object* v_fst_256_; lean_object* v_snd_257_; lean_object* v_fst_258_; lean_object* v_snd_259_; uint8_t v___x_260_; 
v_key_253_ = lean_ctor_get(v_x_251_, 0);
v_value_254_ = lean_ctor_get(v_x_251_, 1);
v_tail_255_ = lean_ctor_get(v_x_251_, 2);
v_fst_256_ = lean_ctor_get(v_key_253_, 0);
v_snd_257_ = lean_ctor_get(v_key_253_, 1);
v_fst_258_ = lean_ctor_get(v_a_250_, 0);
v_snd_259_ = lean_ctor_get(v_a_250_, 1);
v___x_260_ = lean_nat_dec_eq(v_fst_256_, v_fst_258_);
if (v___x_260_ == 0)
{
v_x_251_ = v_tail_255_;
goto _start;
}
else
{
lean_object* v_fst_262_; lean_object* v_snd_263_; lean_object* v_fst_264_; lean_object* v_snd_265_; uint8_t v___x_266_; 
v_fst_262_ = lean_ctor_get(v_snd_257_, 0);
v_snd_263_ = lean_ctor_get(v_snd_257_, 1);
v_fst_264_ = lean_ctor_get(v_snd_259_, 0);
v_snd_265_ = lean_ctor_get(v_snd_259_, 1);
v___x_266_ = lean_expr_eqv(v_fst_262_, v_fst_264_);
if (v___x_266_ == 0)
{
v_x_251_ = v_tail_255_;
goto _start;
}
else
{
uint8_t v___x_268_; 
v___x_268_ = lean_expr_eqv(v_snd_263_, v_snd_265_);
if (v___x_268_ == 0)
{
v_x_251_ = v_tail_255_;
goto _start;
}
else
{
lean_object* v___x_270_; 
lean_inc(v_value_254_);
v___x_270_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_270_, 0, v_value_254_);
return v___x_270_;
}
}
}
}
else
{
lean_object* v___x_252_; 
v___x_252_ = lean_box(0);
return v___x_252_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__1_spec__1___redArg___boxed(lean_object* v_a_271_, lean_object* v_x_272_){
_start:
{
lean_object* v_res_273_; 
v_res_273_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__1_spec__1___redArg(v_a_271_, v_x_272_);
lean_dec(v_x_272_);
lean_dec_ref(v_a_271_);
return v_res_273_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__1___redArg(lean_object* v_m_274_, lean_object* v_a_275_){
_start:
{
lean_object* v_snd_276_; lean_object* v_buckets_277_; lean_object* v_fst_278_; lean_object* v_fst_279_; lean_object* v_snd_280_; lean_object* v___x_281_; uint64_t v___x_282_; uint64_t v___x_283_; uint64_t v___x_284_; uint64_t v___x_285_; uint64_t v___x_286_; uint64_t v___x_287_; uint64_t v___x_288_; uint64_t v_fold_289_; uint64_t v___x_290_; uint64_t v___x_291_; uint64_t v___x_292_; size_t v___x_293_; size_t v___x_294_; size_t v___x_295_; size_t v___x_296_; size_t v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; 
v_snd_276_ = lean_ctor_get(v_a_275_, 1);
v_buckets_277_ = lean_ctor_get(v_m_274_, 1);
v_fst_278_ = lean_ctor_get(v_a_275_, 0);
v_fst_279_ = lean_ctor_get(v_snd_276_, 0);
v_snd_280_ = lean_ctor_get(v_snd_276_, 1);
v___x_281_ = lean_array_get_size(v_buckets_277_);
v___x_282_ = lean_uint64_of_nat(v_fst_278_);
v___x_283_ = l_Lean_Expr_hash(v_fst_279_);
v___x_284_ = l_Lean_Expr_hash(v_snd_280_);
v___x_285_ = lean_uint64_mix_hash(v___x_283_, v___x_284_);
v___x_286_ = lean_uint64_mix_hash(v___x_282_, v___x_285_);
v___x_287_ = 32ULL;
v___x_288_ = lean_uint64_shift_right(v___x_286_, v___x_287_);
v_fold_289_ = lean_uint64_xor(v___x_286_, v___x_288_);
v___x_290_ = 16ULL;
v___x_291_ = lean_uint64_shift_right(v_fold_289_, v___x_290_);
v___x_292_ = lean_uint64_xor(v_fold_289_, v___x_291_);
v___x_293_ = lean_uint64_to_usize(v___x_292_);
v___x_294_ = lean_usize_of_nat(v___x_281_);
v___x_295_ = ((size_t)1ULL);
v___x_296_ = lean_usize_sub(v___x_294_, v___x_295_);
v___x_297_ = lean_usize_land(v___x_293_, v___x_296_);
v___x_298_ = lean_array_uget_borrowed(v_buckets_277_, v___x_297_);
v___x_299_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__1_spec__1___redArg(v_a_275_, v___x_298_);
return v___x_299_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__1___redArg___boxed(lean_object* v_m_300_, lean_object* v_a_301_){
_start:
{
lean_object* v_res_302_; 
v_res_302_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__1___redArg(v_m_300_, v_a_301_);
lean_dec_ref(v_a_301_);
lean_dec_ref(v_m_300_);
return v_res_302_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__2_spec__3___redArg(lean_object* v_a_303_, lean_object* v_x_304_){
_start:
{
if (!lean_is_scalar(v_x_304_))
{
lean_object* v_key_306_; lean_object* v_tail_307_; lean_object* v_fst_308_; lean_object* v_snd_309_; lean_object* v_fst_310_; lean_object* v_snd_311_; uint8_t v___x_312_; 
v_key_306_ = lean_ctor_get(v_x_304_, 0);
v_tail_307_ = lean_ctor_get(v_x_304_, 2);
v_fst_308_ = lean_ctor_get(v_key_306_, 0);
v_snd_309_ = lean_ctor_get(v_key_306_, 1);
v_fst_310_ = lean_ctor_get(v_a_303_, 0);
v_snd_311_ = lean_ctor_get(v_a_303_, 1);
v___x_312_ = lean_nat_dec_eq(v_fst_308_, v_fst_310_);
if (v___x_312_ == 0)
{
v_x_304_ = v_tail_307_;
goto _start;
}
else
{
lean_object* v_fst_314_; lean_object* v_snd_315_; lean_object* v_fst_316_; lean_object* v_snd_317_; uint8_t v___x_318_; 
v_fst_314_ = lean_ctor_get(v_snd_309_, 0);
v_snd_315_ = lean_ctor_get(v_snd_309_, 1);
v_fst_316_ = lean_ctor_get(v_snd_311_, 0);
v_snd_317_ = lean_ctor_get(v_snd_311_, 1);
v___x_318_ = lean_expr_eqv(v_fst_314_, v_fst_316_);
if (v___x_318_ == 0)
{
v_x_304_ = v_tail_307_;
goto _start;
}
else
{
uint8_t v___x_320_; 
v___x_320_ = lean_expr_eqv(v_snd_315_, v_snd_317_);
if (v___x_320_ == 0)
{
v_x_304_ = v_tail_307_;
goto _start;
}
else
{
return v___x_320_;
}
}
}
}
else
{
uint8_t v___x_305_; 
v___x_305_ = 0;
return v___x_305_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__2_spec__3___redArg___boxed(lean_object* v_a_322_, lean_object* v_x_323_){
_start:
{
uint8_t v_res_324_; lean_object* v_r_325_; 
v_res_324_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__2_spec__3___redArg(v_a_322_, v_x_323_);
lean_dec(v_x_323_);
lean_dec_ref(v_a_322_);
v_r_325_ = lean_box(v_res_324_);
return v_r_325_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__2_spec__5___redArg(lean_object* v_a_326_, lean_object* v_b_327_, lean_object* v_x_328_){
_start:
{
if (!lean_is_scalar(v_x_328_))
{
lean_object* v_key_329_; lean_object* v_value_330_; lean_object* v_tail_331_; lean_object* v___x_333_; uint8_t v_isShared_334_; uint8_t v_isSharedCheck_352_; 
v_key_329_ = lean_ctor_get(v_x_328_, 0);
v_value_330_ = lean_ctor_get(v_x_328_, 1);
v_tail_331_ = lean_ctor_get(v_x_328_, 2);
v_isSharedCheck_352_ = !lean_is_exclusive(v_x_328_);
if (v_isSharedCheck_352_ == 0)
{
v___x_333_ = v_x_328_;
v_isShared_334_ = v_isSharedCheck_352_;
goto v_resetjp_332_;
}
else
{
lean_inc(v_tail_331_);
lean_inc(v_value_330_);
lean_inc(v_key_329_);
lean_dec(v_x_328_);
v___x_333_ = lean_box(0);
v_isShared_334_ = v_isSharedCheck_352_;
goto v_resetjp_332_;
}
v_resetjp_332_:
{
lean_object* v_fst_340_; lean_object* v_snd_341_; lean_object* v_fst_342_; lean_object* v_snd_343_; uint8_t v___x_344_; 
v_fst_340_ = lean_ctor_get(v_key_329_, 0);
v_snd_341_ = lean_ctor_get(v_key_329_, 1);
v_fst_342_ = lean_ctor_get(v_a_326_, 0);
v_snd_343_ = lean_ctor_get(v_a_326_, 1);
v___x_344_ = lean_nat_dec_eq(v_fst_340_, v_fst_342_);
if (v___x_344_ == 0)
{
goto v___jp_335_;
}
else
{
lean_object* v_fst_345_; lean_object* v_snd_346_; lean_object* v_fst_347_; lean_object* v_snd_348_; uint8_t v___x_349_; 
v_fst_345_ = lean_ctor_get(v_snd_341_, 0);
v_snd_346_ = lean_ctor_get(v_snd_341_, 1);
v_fst_347_ = lean_ctor_get(v_snd_343_, 0);
v_snd_348_ = lean_ctor_get(v_snd_343_, 1);
v___x_349_ = lean_expr_eqv(v_fst_345_, v_fst_347_);
if (v___x_349_ == 0)
{
goto v___jp_335_;
}
else
{
uint8_t v___x_350_; 
v___x_350_ = lean_expr_eqv(v_snd_346_, v_snd_348_);
if (v___x_350_ == 0)
{
goto v___jp_335_;
}
else
{
lean_object* v___x_351_; 
lean_del_object(v___x_333_);
lean_dec(v_value_330_);
lean_dec(v_key_329_);
v___x_351_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_351_, 0, v_a_326_);
lean_ctor_set(v___x_351_, 1, v_b_327_);
lean_ctor_set(v___x_351_, 2, v_tail_331_);
return v___x_351_;
}
}
}
v___jp_335_:
{
lean_object* v___x_336_; lean_object* v___x_338_; 
v___x_336_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__2_spec__5___redArg(v_a_326_, v_b_327_, v_tail_331_);
if (v_isShared_334_ == 0)
{
lean_ctor_set(v___x_333_, 2, v___x_336_);
v___x_338_ = v___x_333_;
goto v_reusejp_337_;
}
else
{
lean_object* v_reuseFailAlloc_339_; 
v_reuseFailAlloc_339_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_339_, 0, v_key_329_);
lean_ctor_set(v_reuseFailAlloc_339_, 1, v_value_330_);
lean_ctor_set(v_reuseFailAlloc_339_, 2, v___x_336_);
v___x_338_ = v_reuseFailAlloc_339_;
goto v_reusejp_337_;
}
v_reusejp_337_:
{
return v___x_338_;
}
}
}
}
else
{
lean_dec(v_b_327_);
lean_dec_ref(v_a_326_);
return v_x_328_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__2_spec__4_spec__5_spec__6___redArg(lean_object* v_x_353_, lean_object* v_x_354_){
_start:
{
if (!lean_is_scalar(v_x_354_))
{
lean_object* v_key_355_; lean_object* v_snd_356_; lean_object* v_value_357_; lean_object* v_tail_358_; lean_object* v___x_360_; uint8_t v_isShared_361_; uint8_t v_isSharedCheck_388_; 
v_key_355_ = lean_ctor_get(v_x_354_, 0);
lean_inc(v_key_355_);
v_snd_356_ = lean_ctor_get(v_key_355_, 1);
v_value_357_ = lean_ctor_get(v_x_354_, 1);
v_tail_358_ = lean_ctor_get(v_x_354_, 2);
v_isSharedCheck_388_ = !lean_is_exclusive(v_x_354_);
if (v_isSharedCheck_388_ == 0)
{
lean_object* v_unused_389_; 
v_unused_389_ = lean_ctor_get(v_x_354_, 0);
lean_dec(v_unused_389_);
v___x_360_ = v_x_354_;
v_isShared_361_ = v_isSharedCheck_388_;
goto v_resetjp_359_;
}
else
{
lean_inc(v_tail_358_);
lean_inc(v_value_357_);
lean_dec(v_x_354_);
v___x_360_ = lean_box(0);
v_isShared_361_ = v_isSharedCheck_388_;
goto v_resetjp_359_;
}
v_resetjp_359_:
{
lean_object* v_fst_362_; lean_object* v_fst_363_; lean_object* v_snd_364_; lean_object* v___x_365_; uint64_t v___x_366_; uint64_t v___x_367_; uint64_t v___x_368_; uint64_t v___x_369_; uint64_t v___x_370_; uint64_t v___x_371_; uint64_t v___x_372_; uint64_t v_fold_373_; uint64_t v___x_374_; uint64_t v___x_375_; uint64_t v___x_376_; size_t v___x_377_; size_t v___x_378_; size_t v___x_379_; size_t v___x_380_; size_t v___x_381_; lean_object* v___x_382_; lean_object* v___x_384_; 
v_fst_362_ = lean_ctor_get(v_key_355_, 0);
v_fst_363_ = lean_ctor_get(v_snd_356_, 0);
v_snd_364_ = lean_ctor_get(v_snd_356_, 1);
v___x_365_ = lean_array_get_size(v_x_353_);
v___x_366_ = lean_uint64_of_nat(v_fst_362_);
v___x_367_ = l_Lean_Expr_hash(v_fst_363_);
v___x_368_ = l_Lean_Expr_hash(v_snd_364_);
v___x_369_ = lean_uint64_mix_hash(v___x_367_, v___x_368_);
v___x_370_ = lean_uint64_mix_hash(v___x_366_, v___x_369_);
v___x_371_ = 32ULL;
v___x_372_ = lean_uint64_shift_right(v___x_370_, v___x_371_);
v_fold_373_ = lean_uint64_xor(v___x_370_, v___x_372_);
v___x_374_ = 16ULL;
v___x_375_ = lean_uint64_shift_right(v_fold_373_, v___x_374_);
v___x_376_ = lean_uint64_xor(v_fold_373_, v___x_375_);
v___x_377_ = lean_uint64_to_usize(v___x_376_);
v___x_378_ = lean_usize_of_nat(v___x_365_);
v___x_379_ = ((size_t)1ULL);
v___x_380_ = lean_usize_sub(v___x_378_, v___x_379_);
v___x_381_ = lean_usize_land(v___x_377_, v___x_380_);
v___x_382_ = lean_array_uget_borrowed(v_x_353_, v___x_381_);
lean_inc(v___x_382_);
if (v_isShared_361_ == 0)
{
lean_ctor_set(v___x_360_, 2, v___x_382_);
v___x_384_ = v___x_360_;
goto v_reusejp_383_;
}
else
{
lean_object* v_reuseFailAlloc_387_; 
v_reuseFailAlloc_387_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_387_, 0, v_key_355_);
lean_ctor_set(v_reuseFailAlloc_387_, 1, v_value_357_);
lean_ctor_set(v_reuseFailAlloc_387_, 2, v___x_382_);
v___x_384_ = v_reuseFailAlloc_387_;
goto v_reusejp_383_;
}
v_reusejp_383_:
{
lean_object* v___x_385_; 
v___x_385_ = lean_array_uset(v_x_353_, v___x_381_, v___x_384_);
v_x_353_ = v___x_385_;
v_x_354_ = v_tail_358_;
goto _start;
}
}
}
else
{
return v_x_353_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__2_spec__4_spec__5___redArg(lean_object* v_i_390_, lean_object* v_source_391_, lean_object* v_target_392_){
_start:
{
lean_object* v___x_393_; uint8_t v___x_394_; 
v___x_393_ = lean_array_get_size(v_source_391_);
v___x_394_ = lean_nat_dec_lt(v_i_390_, v___x_393_);
if (v___x_394_ == 0)
{
lean_dec_ref(v_source_391_);
lean_dec(v_i_390_);
return v_target_392_;
}
else
{
lean_object* v_xs_395_; lean_object* v_es_396_; lean_object* v___x_397_; lean_object* v_source_398_; lean_object* v_target_399_; lean_object* v___x_400_; lean_object* v___x_401_; 
v_xs_395_ = lean_ensure_exclusive_array(v_source_391_);
v_es_396_ = lean_array_fget_borrowed(v_xs_395_, v_i_390_);
v___x_397_ = lean_box(0);
v_source_398_ = lean_array_fset_exclusive_no_dec(v_xs_395_, v_i_390_, v___x_397_);
v_target_399_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__2_spec__4_spec__5_spec__6___redArg(v_target_392_, v_es_396_);
v___x_400_ = lean_unsigned_to_nat(1u);
v___x_401_ = lean_nat_add(v_i_390_, v___x_400_);
lean_dec(v_i_390_);
v_i_390_ = v___x_401_;
v_source_391_ = v_source_398_;
v_target_392_ = v_target_399_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__2_spec__4___redArg(lean_object* v_data_403_){
_start:
{
lean_object* v___x_404_; lean_object* v___x_405_; lean_object* v_nbuckets_406_; lean_object* v___x_407_; lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; 
v___x_404_ = lean_array_get_size(v_data_403_);
v___x_405_ = lean_unsigned_to_nat(2u);
v_nbuckets_406_ = lean_nat_mul(v___x_404_, v___x_405_);
v___x_407_ = lean_unsigned_to_nat(0u);
v___x_408_ = lean_box(0);
v___x_409_ = lean_mk_array(v_nbuckets_406_, v___x_408_);
v___x_410_ = lean_array_propagate_mark(v_data_403_, v___x_409_);
v___x_411_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__2_spec__4_spec__5___redArg(v___x_407_, v_data_403_, v___x_410_);
return v___x_411_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__2___redArg(lean_object* v_m_412_, lean_object* v_a_413_, lean_object* v_b_414_){
_start:
{
lean_object* v_snd_415_; lean_object* v_size_416_; lean_object* v_buckets_417_; lean_object* v___x_419_; uint8_t v_isShared_420_; uint8_t v_isSharedCheck_467_; 
v_snd_415_ = lean_ctor_get(v_a_413_, 1);
v_size_416_ = lean_ctor_get(v_m_412_, 0);
v_buckets_417_ = lean_ctor_get(v_m_412_, 1);
v_isSharedCheck_467_ = !lean_is_exclusive(v_m_412_);
if (v_isSharedCheck_467_ == 0)
{
v___x_419_ = v_m_412_;
v_isShared_420_ = v_isSharedCheck_467_;
goto v_resetjp_418_;
}
else
{
lean_inc(v_buckets_417_);
lean_inc(v_size_416_);
lean_dec(v_m_412_);
v___x_419_ = lean_box(0);
v_isShared_420_ = v_isSharedCheck_467_;
goto v_resetjp_418_;
}
v_resetjp_418_:
{
lean_object* v_fst_421_; lean_object* v_fst_422_; lean_object* v_snd_423_; lean_object* v___x_424_; uint64_t v___x_425_; uint64_t v___x_426_; uint64_t v___x_427_; uint64_t v___x_428_; uint64_t v___x_429_; uint64_t v___x_430_; uint64_t v___x_431_; uint64_t v_fold_432_; uint64_t v___x_433_; uint64_t v___x_434_; uint64_t v___x_435_; size_t v___x_436_; size_t v___x_437_; size_t v___x_438_; size_t v___x_439_; size_t v___x_440_; lean_object* v_bkt_441_; uint8_t v___x_442_; 
v_fst_421_ = lean_ctor_get(v_a_413_, 0);
v_fst_422_ = lean_ctor_get(v_snd_415_, 0);
v_snd_423_ = lean_ctor_get(v_snd_415_, 1);
v___x_424_ = lean_array_get_size(v_buckets_417_);
v___x_425_ = lean_uint64_of_nat(v_fst_421_);
v___x_426_ = l_Lean_Expr_hash(v_fst_422_);
v___x_427_ = l_Lean_Expr_hash(v_snd_423_);
v___x_428_ = lean_uint64_mix_hash(v___x_426_, v___x_427_);
v___x_429_ = lean_uint64_mix_hash(v___x_425_, v___x_428_);
v___x_430_ = 32ULL;
v___x_431_ = lean_uint64_shift_right(v___x_429_, v___x_430_);
v_fold_432_ = lean_uint64_xor(v___x_429_, v___x_431_);
v___x_433_ = 16ULL;
v___x_434_ = lean_uint64_shift_right(v_fold_432_, v___x_433_);
v___x_435_ = lean_uint64_xor(v_fold_432_, v___x_434_);
v___x_436_ = lean_uint64_to_usize(v___x_435_);
v___x_437_ = lean_usize_of_nat(v___x_424_);
v___x_438_ = ((size_t)1ULL);
v___x_439_ = lean_usize_sub(v___x_437_, v___x_438_);
v___x_440_ = lean_usize_land(v___x_436_, v___x_439_);
v_bkt_441_ = lean_array_uget_borrowed(v_buckets_417_, v___x_440_);
v___x_442_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__2_spec__3___redArg(v_a_413_, v_bkt_441_);
if (v___x_442_ == 0)
{
lean_object* v___x_443_; lean_object* v_size_x27_444_; lean_object* v___x_445_; lean_object* v_buckets_x27_446_; lean_object* v___x_447_; lean_object* v___x_448_; lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; uint8_t v___x_452_; 
v___x_443_ = lean_unsigned_to_nat(1u);
v_size_x27_444_ = lean_nat_add(v_size_416_, v___x_443_);
lean_dec(v_size_416_);
lean_inc(v_bkt_441_);
v___x_445_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_445_, 0, v_a_413_);
lean_ctor_set(v___x_445_, 1, v_b_414_);
lean_ctor_set(v___x_445_, 2, v_bkt_441_);
v_buckets_x27_446_ = lean_array_uset(v_buckets_417_, v___x_440_, v___x_445_);
v___x_447_ = lean_unsigned_to_nat(4u);
v___x_448_ = lean_nat_mul(v_size_x27_444_, v___x_447_);
v___x_449_ = lean_unsigned_to_nat(3u);
v___x_450_ = lean_nat_div(v___x_448_, v___x_449_);
lean_dec(v___x_448_);
v___x_451_ = lean_array_get_size(v_buckets_x27_446_);
v___x_452_ = lean_nat_dec_le(v___x_450_, v___x_451_);
lean_dec(v___x_450_);
if (v___x_452_ == 0)
{
lean_object* v_val_453_; lean_object* v___x_455_; 
v_val_453_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__2_spec__4___redArg(v_buckets_x27_446_);
if (v_isShared_420_ == 0)
{
lean_ctor_set(v___x_419_, 1, v_val_453_);
lean_ctor_set(v___x_419_, 0, v_size_x27_444_);
v___x_455_ = v___x_419_;
goto v_reusejp_454_;
}
else
{
lean_object* v_reuseFailAlloc_456_; 
v_reuseFailAlloc_456_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_456_, 0, v_size_x27_444_);
lean_ctor_set(v_reuseFailAlloc_456_, 1, v_val_453_);
v___x_455_ = v_reuseFailAlloc_456_;
goto v_reusejp_454_;
}
v_reusejp_454_:
{
return v___x_455_;
}
}
else
{
lean_object* v___x_458_; 
if (v_isShared_420_ == 0)
{
lean_ctor_set(v___x_419_, 1, v_buckets_x27_446_);
lean_ctor_set(v___x_419_, 0, v_size_x27_444_);
v___x_458_ = v___x_419_;
goto v_reusejp_457_;
}
else
{
lean_object* v_reuseFailAlloc_459_; 
v_reuseFailAlloc_459_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_459_, 0, v_size_x27_444_);
lean_ctor_set(v_reuseFailAlloc_459_, 1, v_buckets_x27_446_);
v___x_458_ = v_reuseFailAlloc_459_;
goto v_reusejp_457_;
}
v_reusejp_457_:
{
return v___x_458_;
}
}
}
else
{
lean_object* v___x_460_; lean_object* v_buckets_x27_461_; lean_object* v___x_462_; lean_object* v___x_463_; lean_object* v___x_465_; 
lean_inc(v_bkt_441_);
v___x_460_ = lean_box(0);
v_buckets_x27_461_ = lean_array_uset(v_buckets_417_, v___x_440_, v___x_460_);
v___x_462_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__2_spec__5___redArg(v_a_413_, v_b_414_, v_bkt_441_);
v___x_463_ = lean_array_uset(v_buckets_x27_461_, v___x_440_, v___x_462_);
if (v_isShared_420_ == 0)
{
lean_ctor_set(v___x_419_, 1, v___x_463_);
v___x_465_ = v___x_419_;
goto v_reusejp_464_;
}
else
{
lean_object* v_reuseFailAlloc_466_; 
v_reuseFailAlloc_466_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_466_, 0, v_size_416_);
lean_ctor_set(v_reuseFailAlloc_466_, 1, v___x_463_);
v___x_465_ = v_reuseFailAlloc_466_;
goto v_reusejp_464_;
}
v_reusejp_464_:
{
return v___x_465_;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_goCore(lean_object* v_lhs_468_, lean_object* v_rhs_469_, lean_object* v_a_470_, lean_object* v_a_471_, lean_object* v_a_472_, lean_object* v_a_473_, lean_object* v_a_474_, lean_object* v_a_475_, lean_object* v_a_476_, lean_object* v_a_477_, lean_object* v_a_478_, lean_object* v_a_479_, lean_object* v_a_480_, lean_object* v_a_481_){
_start:
{
lean_object* v___y_487_; lean_object* v___y_488_; lean_object* v___y_489_; lean_object* v___y_490_; lean_object* v___y_491_; lean_object* v___y_492_; lean_object* v___y_493_; lean_object* v___y_494_; lean_object* v___y_495_; lean_object* v___y_496_; lean_object* v___y_497_; lean_object* v___y_498_; lean_object* v___y_705_; uint8_t v___y_706_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_inBinder___redArg(v_a_470_, v_a_471_);
v___y_705_ = _res.v0;
v___y_706_ = _res.v1;
}
if (v___y_706_ == 0)
{
if (!lean_is_scalar(v___y_705_))
{
lean_object* v_val_709_; lean_object* v___x_711_; uint8_t v_isShared_712_; uint8_t v_isSharedCheck_769_; 
v_val_709_ = lean_ctor_get(v___y_705_, 0);
v_isSharedCheck_769_ = !lean_is_exclusive(v___y_705_);
if (v_isSharedCheck_769_ == 0)
{
v___x_711_ = v___y_705_;
v_isShared_712_ = v_isSharedCheck_769_;
goto v_resetjp_710_;
}
else
{
lean_inc(v_val_709_);
lean_dec(v___y_705_);
v___x_711_ = lean_box(0);
v_isShared_712_ = v_isSharedCheck_769_;
goto v_resetjp_710_;
}
v_resetjp_710_:
{
lean_object* v_fst_713_; uint8_t v___x_714_; 
v_fst_713_ = lean_ctor_get(v_val_709_, 0);
v___x_714_ = lean_unbox(v_fst_713_);
if (v___x_714_ == 0)
{
lean_object* v_snd_715_; 
lean_del_object(v___x_711_);
v_snd_715_ = lean_ctor_get(v_val_709_, 1);
lean_inc(v_snd_715_);
lean_dec(v_val_709_);
v___y_487_ = v_a_470_;
v___y_488_ = v_snd_715_;
v___y_489_ = v_a_472_;
v___y_490_ = v_a_473_;
v___y_491_ = v_a_474_;
v___y_492_ = v_a_475_;
v___y_493_ = v_a_476_;
v___y_494_ = v_a_477_;
v___y_495_ = v_a_478_;
v___y_496_ = v_a_479_;
v___y_497_ = v_a_480_;
v___y_498_ = v_a_481_;
goto v___jp_486_;
}
else
{
lean_object* v_snd_716_; lean_object* v___x_718_; uint8_t v_isShared_719_; uint8_t v_isSharedCheck_767_; 
v_snd_716_ = lean_ctor_get(v_val_709_, 1);
v_isSharedCheck_767_ = !lean_is_exclusive(v_val_709_);
if (v_isSharedCheck_767_ == 0)
{
lean_object* v_unused_768_; 
v_unused_768_ = lean_ctor_get(v_val_709_, 0);
lean_dec(v_unused_768_);
v___x_718_ = v_val_709_;
v_isShared_719_ = v_isSharedCheck_767_;
goto v_resetjp_717_;
}
else
{
lean_inc(v_snd_716_);
lean_dec(v_val_709_);
v___x_718_ = lean_box(0);
v_isShared_719_ = v_isSharedCheck_767_;
goto v_resetjp_717_;
}
v_resetjp_717_:
{
uint8_t v___x_720_; 
v___x_720_ = l_Lean_Expr_hasLooseBVars(v_lhs_468_);
if (v___x_720_ == 0)
{
uint8_t v___x_721_; 
v___x_721_ = l_Lean_Expr_hasLooseBVars(v_rhs_469_);
if (v___x_721_ == 0)
{
lean_object* v___y_722_; uint8_t v___y_723_; 
lean_inc_ref(v_lhs_468_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_ensureInternalized(v_lhs_468_, v_a_472_, v_a_473_, v_a_474_, v_a_475_, v_a_476_, v_a_477_, v_a_478_, v_a_479_, v_a_480_, v_a_481_);
v___y_722_ = _res.v0;
v___y_723_ = _res.v1;
}
if (v___y_723_ == 0)
{
lean_object* v___y_724_; uint8_t v___y_725_; 
lean_inc_ref(v_rhs_469_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_ensureInternalized(v_rhs_469_, v_a_472_, v_a_473_, v_a_474_, v_a_475_, v_a_476_, v_a_477_, v_a_478_, v_a_479_, v_a_480_, v_a_481_);
v___y_724_ = _res.v0;
v___y_725_ = _res.v1;
}
if (v___y_725_ == 0)
{
lean_object* v___x_726_; 
v___x_726_ = lean_grind_process_to_do(v_a_472_, v_a_473_, v_a_474_, v_a_475_, v_a_476_, v_a_477_, v_a_478_, v_a_479_, v_a_480_, v_a_481_);
if (lean_ptr_tag(v___x_726_) == 0)
{
lean_object* v___y_727_; uint8_t v___y_728_; 
lean_dec_ref_known(v___x_726_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqv___redArg(v___y_722_, v___y_724_, v_a_472_);
v___y_727_ = _res.v0;
v___y_728_ = _res.v1;
}
if (v___y_728_ == 0)
{
uint8_t v___x_729_; 
v___x_729_ = lean_unbox(v___y_727_);
lean_dec(v___y_727_);
if (v___x_729_ == 0)
{
lean_dec(v___y_724_);
lean_dec(v___y_722_);
lean_del_object(v___x_718_);
lean_del_object(v___x_711_);
v___y_487_ = v_a_470_;
v___y_488_ = v_snd_716_;
v___y_489_ = v_a_472_;
v___y_490_ = v_a_473_;
v___y_491_ = v_a_474_;
v___y_492_ = v_a_475_;
v___y_493_ = v_a_476_;
v___y_494_ = v_a_477_;
v___y_495_ = v_a_478_;
v___y_496_ = v_a_479_;
v___y_497_ = v_a_480_;
v___y_498_ = v_a_481_;
goto v___jp_486_;
}
else
{
lean_object* v___y_730_; uint8_t v___y_731_; 
lean_inc(v___y_724_);
lean_inc(v___y_722_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_hasSameType(v___y_722_, v___y_724_, v_a_478_, v_a_479_, v_a_480_, v_a_481_);
v___y_730_ = _res.v0;
v___y_731_ = _res.v1;
}
if (v___y_731_ == 0)
{
uint8_t v___x_732_; 
v___x_732_ = lean_unbox(v___y_730_);
lean_dec(v___y_730_);
if (v___x_732_ == 0)
{
lean_dec(v___y_724_);
lean_dec(v___y_722_);
lean_del_object(v___x_718_);
lean_del_object(v___x_711_);
v___y_487_ = v_a_470_;
v___y_488_ = v_snd_716_;
v___y_489_ = v_a_472_;
v___y_490_ = v_a_473_;
v___y_491_ = v_a_474_;
v___y_492_ = v_a_475_;
v___y_493_ = v_a_476_;
v___y_494_ = v_a_477_;
v___y_495_ = v_a_478_;
v___y_496_ = v_a_479_;
v___y_497_ = v_a_480_;
v___y_498_ = v_a_481_;
goto v___jp_486_;
}
else
{
lean_object* v___x_733_; 
lean_dec_ref(v_rhs_469_);
lean_dec_ref(v_lhs_468_);
lean_inc(v___y_722_);
v___x_733_ = lean_infer_type(v___y_722_, v_a_478_, v_a_479_, v_a_480_, v_a_481_);
if (lean_ptr_tag(v___x_733_) == 0)
{
lean_object* v_a_734_; lean_object* v_cache_735_; lean_object* v_varTypes_736_; lean_object* v_lhss_737_; lean_object* v_rhss_738_; lean_object* v___x_740_; uint8_t v_isShared_741_; uint8_t v_isSharedCheck_758_; 
v_a_734_ = lean_ctor_get(v___x_733_, 0);
lean_inc(v_a_734_);
lean_dec_ref_known(v___x_733_, 1);
v_cache_735_ = lean_ctor_get(v_snd_716_, 0);
v_varTypes_736_ = lean_ctor_get(v_snd_716_, 1);
v_lhss_737_ = lean_ctor_get(v_snd_716_, 2);
v_rhss_738_ = lean_ctor_get(v_snd_716_, 3);
v_isSharedCheck_758_ = !lean_is_exclusive(v_snd_716_);
if (v_isSharedCheck_758_ == 0)
{
v___x_740_ = v_snd_716_;
v_isShared_741_ = v_isSharedCheck_758_;
goto v_resetjp_739_;
}
else
{
lean_inc(v_rhss_738_);
lean_inc(v_lhss_737_);
lean_inc(v_varTypes_736_);
lean_inc(v_cache_735_);
lean_dec(v_snd_716_);
v___x_740_ = lean_box(0);
v_isShared_741_ = v_isSharedCheck_758_;
goto v_resetjp_739_;
}
v_resetjp_739_:
{
lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v___x_748_; 
v___x_742_ = lean_array_get_size(v_varTypes_736_);
v___x_743_ = lean_nat_add(v___x_742_, v_a_470_);
v___x_744_ = lean_array_push(v_varTypes_736_, v_a_734_);
v___x_745_ = lean_array_push(v_lhss_737_, v___y_722_);
v___x_746_ = lean_array_push(v_rhss_738_, v___y_724_);
if (v_isShared_741_ == 0)
{
lean_ctor_set(v___x_740_, 3, v___x_746_);
lean_ctor_set(v___x_740_, 2, v___x_745_);
lean_ctor_set(v___x_740_, 1, v___x_744_);
v___x_748_ = v___x_740_;
goto v_reusejp_747_;
}
else
{
lean_object* v_reuseFailAlloc_757_; 
v_reuseFailAlloc_757_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_757_, 0, v_cache_735_);
lean_ctor_set(v_reuseFailAlloc_757_, 1, v___x_744_);
lean_ctor_set(v_reuseFailAlloc_757_, 2, v___x_745_);
lean_ctor_set(v_reuseFailAlloc_757_, 3, v___x_746_);
v___x_748_ = v_reuseFailAlloc_757_;
goto v_reusejp_747_;
}
v_reusejp_747_:
{
lean_object* v___x_749_; lean_object* v___x_751_; 
v___x_749_ = l_Lean_mkBVar(v___x_743_);
if (v_isShared_719_ == 0)
{
lean_ctor_set(v___x_718_, 1, v___x_748_);
lean_ctor_set(v___x_718_, 0, v___x_749_);
v___x_751_ = v___x_718_;
goto v_reusejp_750_;
}
else
{
lean_object* v_reuseFailAlloc_756_; 
v_reuseFailAlloc_756_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_756_, 0, v___x_749_);
lean_ctor_set(v_reuseFailAlloc_756_, 1, v___x_748_);
v___x_751_ = v_reuseFailAlloc_756_;
goto v_reusejp_750_;
}
v_reusejp_750_:
{
lean_object* v___x_753_; 
if (v_isShared_712_ == 0)
{
lean_ctor_set(v___x_711_, 0, v___x_751_);
v___x_753_ = v___x_711_;
goto v_reusejp_752_;
}
else
{
lean_object* v_reuseFailAlloc_755_; 
v_reuseFailAlloc_755_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_755_, 0, v___x_751_);
v___x_753_ = v_reuseFailAlloc_755_;
goto v_reusejp_752_;
}
v_reusejp_752_:
{
uint8_t v_tag_754_; 
v_tag_754_ = 0;
struct lean_results_1 _res = {v___x_753_, v_tag_754_};
return _res;
}
}
}
}
}
else
{
lean_object* v_a_759_; uint8_t v_tag_760_; 
lean_dec(v___y_724_);
lean_dec(v___y_722_);
lean_del_object(v___x_718_);
lean_dec(v_snd_716_);
lean_del_object(v___x_711_);
v_a_759_ = lean_ctor_get(v___x_733_, 0);
lean_inc(v_a_759_);
lean_dec_ref_known(v___x_733_, 1);
v_tag_760_ = 1;
struct lean_results_1 _res = {v_a_759_, v_tag_760_};
return _res;
}
}
}
else
{
uint8_t v_tag_761_; 
lean_dec(v___y_724_);
lean_dec(v___y_722_);
lean_del_object(v___x_718_);
lean_dec(v_snd_716_);
lean_del_object(v___x_711_);
lean_dec_ref(v_rhs_469_);
lean_dec_ref(v_lhs_468_);
v_tag_761_ = 1;
struct lean_results_1 _res = {v___y_730_, v_tag_761_};
return _res;
}
}
}
else
{
uint8_t v_tag_762_; 
lean_dec(v___y_724_);
lean_dec(v___y_722_);
lean_del_object(v___x_718_);
lean_dec(v_snd_716_);
lean_del_object(v___x_711_);
lean_dec_ref(v_rhs_469_);
lean_dec_ref(v_lhs_468_);
v_tag_762_ = 1;
struct lean_results_1 _res = {v___y_727_, v_tag_762_};
return _res;
}
}
else
{
lean_object* v_a_763_; uint8_t v_tag_764_; 
lean_dec(v___y_724_);
lean_dec(v___y_722_);
lean_del_object(v___x_718_);
lean_dec(v_snd_716_);
lean_del_object(v___x_711_);
lean_dec_ref(v_rhs_469_);
lean_dec_ref(v_lhs_468_);
v_a_763_ = lean_ctor_get(v___x_726_, 0);
lean_inc(v_a_763_);
lean_dec_ref_known(v___x_726_, 1);
v_tag_764_ = 1;
struct lean_results_1 _res = {v_a_763_, v_tag_764_};
return _res;
}
}
else
{
uint8_t v_tag_765_; 
lean_dec(v___y_722_);
lean_del_object(v___x_718_);
lean_dec(v_snd_716_);
lean_del_object(v___x_711_);
lean_dec_ref(v_rhs_469_);
lean_dec_ref(v_lhs_468_);
v_tag_765_ = 1;
struct lean_results_1 _res = {v___y_724_, v_tag_765_};
return _res;
}
}
else
{
uint8_t v_tag_766_; 
lean_del_object(v___x_718_);
lean_dec(v_snd_716_);
lean_del_object(v___x_711_);
lean_dec_ref(v_rhs_469_);
lean_dec_ref(v_lhs_468_);
v_tag_766_ = 1;
struct lean_results_1 _res = {v___y_722_, v_tag_766_};
return _res;
}
}
else
{
lean_del_object(v___x_718_);
lean_del_object(v___x_711_);
v___y_487_ = v_a_470_;
v___y_488_ = v_snd_716_;
v___y_489_ = v_a_472_;
v___y_490_ = v_a_473_;
v___y_491_ = v_a_474_;
v___y_492_ = v_a_475_;
v___y_493_ = v_a_476_;
v___y_494_ = v_a_477_;
v___y_495_ = v_a_478_;
v___y_496_ = v_a_479_;
v___y_497_ = v_a_480_;
v___y_498_ = v_a_481_;
goto v___jp_486_;
}
}
else
{
lean_del_object(v___x_718_);
lean_del_object(v___x_711_);
v___y_487_ = v_a_470_;
v___y_488_ = v_snd_716_;
v___y_489_ = v_a_472_;
v___y_490_ = v_a_473_;
v___y_491_ = v_a_474_;
v___y_492_ = v_a_475_;
v___y_493_ = v_a_476_;
v___y_494_ = v_a_477_;
v___y_495_ = v_a_478_;
v___y_496_ = v_a_479_;
v___y_497_ = v_a_480_;
v___y_498_ = v_a_481_;
goto v___jp_486_;
}
}
}
}
}
else
{
lean_object* v___x_707_; uint8_t v_tag_708_; 
lean_dec_ref(v_rhs_469_);
lean_dec_ref(v_lhs_468_);
v___x_707_ = lean_box(0);
v_tag_708_ = 0;
struct lean_results_1 _res = {v___x_707_, v_tag_708_};
return _res;
}
}
else
{
uint8_t v_tag_770_; 
lean_dec_ref(v_rhs_469_);
lean_dec_ref(v_lhs_468_);
v_tag_770_ = 1;
struct lean_results_1 _res = {v___y_705_, v_tag_770_};
return _res;
}
v___jp_483_:
{
lean_object* v___x_484_; uint8_t v_tag_485_; 
v___x_484_ = lean_box(0);
v_tag_485_ = 0;
struct lean_results_1 _res = {v___x_484_, v_tag_485_};
return _res;
}
v___jp_486_:
{
switch(lean_ptr_tag(v_lhs_468_))
{
case 5:
{
if (lean_ptr_tag(v_rhs_469_) == 5)
{
lean_object* v_fn_499_; lean_object* v_arg_500_; lean_object* v_fn_501_; lean_object* v_arg_502_; lean_object* v___y_503_; uint8_t v___y_504_; 
v_fn_499_ = lean_ctor_get(v_lhs_468_, 0);
lean_inc_ref(v_fn_499_);
v_arg_500_ = lean_ctor_get(v_lhs_468_, 1);
lean_inc_ref(v_arg_500_);
lean_dec_ref_known(v_lhs_468_, 2);
v_fn_501_ = lean_ctor_get(v_rhs_469_, 0);
lean_inc_ref(v_fn_501_);
v_arg_502_ = lean_ctor_get(v_rhs_469_, 1);
lean_inc_ref(v_arg_502_);
lean_dec_ref_known(v_rhs_469_, 2);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go(v_fn_499_, v_fn_501_, v___y_487_, v___y_488_, v___y_489_, v___y_490_, v___y_491_, v___y_492_, v___y_493_, v___y_494_, v___y_495_, v___y_496_, v___y_497_, v___y_498_);
v___y_503_ = _res.v0;
v___y_504_ = _res.v1;
}
if (v___y_504_ == 0)
{
if (!lean_is_scalar(v___y_503_))
{
lean_object* v_val_505_; lean_object* v_fst_506_; lean_object* v_snd_507_; lean_object* v___y_508_; uint8_t v___y_509_; 
v_val_505_ = lean_ctor_get(v___y_503_, 0);
lean_inc(v_val_505_);
lean_dec_ref_known(v___y_503_, 1);
v_fst_506_ = lean_ctor_get(v_val_505_, 0);
lean_inc(v_fst_506_);
v_snd_507_ = lean_ctor_get(v_val_505_, 1);
lean_inc(v_snd_507_);
lean_dec(v_val_505_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go(v_arg_500_, v_arg_502_, v___y_487_, v_snd_507_, v___y_489_, v___y_490_, v___y_491_, v___y_492_, v___y_493_, v___y_494_, v___y_495_, v___y_496_, v___y_497_, v___y_498_);
v___y_508_ = _res.v0;
v___y_509_ = _res.v1;
}
if (v___y_509_ == 0)
{
if (!lean_is_scalar(v___y_508_))
{
lean_object* v_val_510_; lean_object* v___x_512_; uint8_t v_isShared_513_; uint8_t v_isSharedCheck_528_; 
v_val_510_ = lean_ctor_get(v___y_508_, 0);
v_isSharedCheck_528_ = !lean_is_exclusive(v___y_508_);
if (v_isSharedCheck_528_ == 0)
{
v___x_512_ = v___y_508_;
v_isShared_513_ = v_isSharedCheck_528_;
goto v_resetjp_511_;
}
else
{
lean_inc(v_val_510_);
lean_dec(v___y_508_);
v___x_512_ = lean_box(0);
v_isShared_513_ = v_isSharedCheck_528_;
goto v_resetjp_511_;
}
v_resetjp_511_:
{
lean_object* v_fst_514_; lean_object* v_snd_515_; lean_object* v___x_517_; uint8_t v_isShared_518_; uint8_t v_isSharedCheck_527_; 
v_fst_514_ = lean_ctor_get(v_val_510_, 0);
v_snd_515_ = lean_ctor_get(v_val_510_, 1);
v_isSharedCheck_527_ = !lean_is_exclusive(v_val_510_);
if (v_isSharedCheck_527_ == 0)
{
v___x_517_ = v_val_510_;
v_isShared_518_ = v_isSharedCheck_527_;
goto v_resetjp_516_;
}
else
{
lean_inc(v_snd_515_);
lean_inc(v_fst_514_);
lean_dec(v_val_510_);
v___x_517_ = lean_box(0);
v_isShared_518_ = v_isSharedCheck_527_;
goto v_resetjp_516_;
}
v_resetjp_516_:
{
lean_object* v___x_519_; lean_object* v___x_521_; 
v___x_519_ = l_Lean_Expr_app___override(v_fst_506_, v_fst_514_);
if (v_isShared_518_ == 0)
{
lean_ctor_set(v___x_517_, 0, v___x_519_);
v___x_521_ = v___x_517_;
goto v_reusejp_520_;
}
else
{
lean_object* v_reuseFailAlloc_526_; 
v_reuseFailAlloc_526_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_526_, 0, v___x_519_);
lean_ctor_set(v_reuseFailAlloc_526_, 1, v_snd_515_);
v___x_521_ = v_reuseFailAlloc_526_;
goto v_reusejp_520_;
}
v_reusejp_520_:
{
lean_object* v___x_523_; 
if (v_isShared_513_ == 0)
{
lean_ctor_set(v___x_512_, 0, v___x_521_);
v___x_523_ = v___x_512_;
goto v_reusejp_522_;
}
else
{
lean_object* v_reuseFailAlloc_525_; 
v_reuseFailAlloc_525_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_525_, 0, v___x_521_);
v___x_523_ = v_reuseFailAlloc_525_;
goto v_reusejp_522_;
}
v_reusejp_522_:
{
uint8_t v_tag_524_; 
v_tag_524_ = 0;
struct lean_results_1 _res = {v___x_523_, v_tag_524_};
return _res;
}
}
}
}
}
else
{
lean_dec(v_fst_506_);
struct lean_results_1 _res = {v___y_508_, v___y_509_};
return _res;
}
}
else
{
lean_dec(v_fst_506_);
struct lean_results_1 _res = {v___y_508_, v___y_509_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_502_);
lean_dec_ref(v_arg_500_);
struct lean_results_1 _res = {v___y_503_, v___y_504_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_502_);
lean_dec_ref(v_arg_500_);
struct lean_results_1 _res = {v___y_503_, v___y_504_};
return _res;
}
}
else
{
lean_object* v___x_529_; uint8_t v_tag_530_; 
lean_dec_ref_known(v_lhs_468_, 2);
lean_dec_ref(v___y_488_);
lean_dec_ref(v_rhs_469_);
v___x_529_ = lean_box(0);
v_tag_530_ = 0;
struct lean_results_1 _res = {v___x_529_, v_tag_530_};
return _res;
}
}
case 6:
{
if (lean_ptr_tag(v_rhs_469_) == 6)
{
lean_object* v_binderName_531_; lean_object* v_binderType_532_; lean_object* v_body_533_; uint8_t v_binderInfo_534_; lean_object* v_binderType_535_; lean_object* v_body_536_; lean_object* v___y_537_; uint8_t v___y_538_; 
v_binderName_531_ = lean_ctor_get(v_lhs_468_, 0);
lean_inc(v_binderName_531_);
v_binderType_532_ = lean_ctor_get(v_lhs_468_, 1);
lean_inc_ref(v_binderType_532_);
v_body_533_ = lean_ctor_get(v_lhs_468_, 2);
lean_inc_ref(v_body_533_);
v_binderInfo_534_ = lean_ctor_get_uint8(v_lhs_468_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_lhs_468_, 3);
v_binderType_535_ = lean_ctor_get(v_rhs_469_, 1);
lean_inc_ref(v_binderType_535_);
v_body_536_ = lean_ctor_get(v_rhs_469_, 2);
lean_inc_ref(v_body_536_);
lean_dec_ref_known(v_rhs_469_, 3);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go(v_binderType_532_, v_binderType_535_, v___y_487_, v___y_488_, v___y_489_, v___y_490_, v___y_491_, v___y_492_, v___y_493_, v___y_494_, v___y_495_, v___y_496_, v___y_497_, v___y_498_);
v___y_537_ = _res.v0;
v___y_538_ = _res.v1;
}
if (v___y_538_ == 0)
{
if (!lean_is_scalar(v___y_537_))
{
lean_object* v_val_539_; lean_object* v_fst_540_; lean_object* v_snd_541_; lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___y_544_; uint8_t v___y_545_; 
v_val_539_ = lean_ctor_get(v___y_537_, 0);
lean_inc(v_val_539_);
lean_dec_ref_known(v___y_537_, 1);
v_fst_540_ = lean_ctor_get(v_val_539_, 0);
lean_inc(v_fst_540_);
v_snd_541_ = lean_ctor_get(v_val_539_, 1);
lean_inc(v_snd_541_);
lean_dec(v_val_539_);
v___x_542_ = lean_unsigned_to_nat(1u);
v___x_543_ = lean_nat_add(v___y_487_, v___x_542_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go(v_body_533_, v_body_536_, v___x_543_, v_snd_541_, v___y_489_, v___y_490_, v___y_491_, v___y_492_, v___y_493_, v___y_494_, v___y_495_, v___y_496_, v___y_497_, v___y_498_);
v___y_544_ = _res.v0;
v___y_545_ = _res.v1;
}
lean_dec(v___x_543_);
if (v___y_545_ == 0)
{
if (!lean_is_scalar(v___y_544_))
{
lean_object* v_val_546_; lean_object* v___x_548_; uint8_t v_isShared_549_; uint8_t v_isSharedCheck_564_; 
v_val_546_ = lean_ctor_get(v___y_544_, 0);
v_isSharedCheck_564_ = !lean_is_exclusive(v___y_544_);
if (v_isSharedCheck_564_ == 0)
{
v___x_548_ = v___y_544_;
v_isShared_549_ = v_isSharedCheck_564_;
goto v_resetjp_547_;
}
else
{
lean_inc(v_val_546_);
lean_dec(v___y_544_);
v___x_548_ = lean_box(0);
v_isShared_549_ = v_isSharedCheck_564_;
goto v_resetjp_547_;
}
v_resetjp_547_:
{
lean_object* v_fst_550_; lean_object* v_snd_551_; lean_object* v___x_553_; uint8_t v_isShared_554_; uint8_t v_isSharedCheck_563_; 
v_fst_550_ = lean_ctor_get(v_val_546_, 0);
v_snd_551_ = lean_ctor_get(v_val_546_, 1);
v_isSharedCheck_563_ = !lean_is_exclusive(v_val_546_);
if (v_isSharedCheck_563_ == 0)
{
v___x_553_ = v_val_546_;
v_isShared_554_ = v_isSharedCheck_563_;
goto v_resetjp_552_;
}
else
{
lean_inc(v_snd_551_);
lean_inc(v_fst_550_);
lean_dec(v_val_546_);
v___x_553_ = lean_box(0);
v_isShared_554_ = v_isSharedCheck_563_;
goto v_resetjp_552_;
}
v_resetjp_552_:
{
lean_object* v___x_555_; lean_object* v___x_557_; 
v___x_555_ = l_Lean_mkLambda(v_binderName_531_, v_binderInfo_534_, v_fst_540_, v_fst_550_);
if (v_isShared_554_ == 0)
{
lean_ctor_set(v___x_553_, 0, v___x_555_);
v___x_557_ = v___x_553_;
goto v_reusejp_556_;
}
else
{
lean_object* v_reuseFailAlloc_562_; 
v_reuseFailAlloc_562_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_562_, 0, v___x_555_);
lean_ctor_set(v_reuseFailAlloc_562_, 1, v_snd_551_);
v___x_557_ = v_reuseFailAlloc_562_;
goto v_reusejp_556_;
}
v_reusejp_556_:
{
lean_object* v___x_559_; 
if (v_isShared_549_ == 0)
{
lean_ctor_set(v___x_548_, 0, v___x_557_);
v___x_559_ = v___x_548_;
goto v_reusejp_558_;
}
else
{
lean_object* v_reuseFailAlloc_561_; 
v_reuseFailAlloc_561_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_561_, 0, v___x_557_);
v___x_559_ = v_reuseFailAlloc_561_;
goto v_reusejp_558_;
}
v_reusejp_558_:
{
uint8_t v_tag_560_; 
v_tag_560_ = 0;
struct lean_results_1 _res = {v___x_559_, v_tag_560_};
return _res;
}
}
}
}
}
else
{
lean_dec(v_fst_540_);
lean_dec(v_binderName_531_);
struct lean_results_1 _res = {v___y_544_, v___y_545_};
return _res;
}
}
else
{
lean_dec(v_fst_540_);
lean_dec(v_binderName_531_);
struct lean_results_1 _res = {v___y_544_, v___y_545_};
return _res;
}
}
else
{
lean_dec_ref(v_body_536_);
lean_dec_ref(v_body_533_);
lean_dec(v_binderName_531_);
struct lean_results_1 _res = {v___y_537_, v___y_538_};
return _res;
}
}
else
{
lean_dec_ref(v_body_536_);
lean_dec_ref(v_body_533_);
lean_dec(v_binderName_531_);
struct lean_results_1 _res = {v___y_537_, v___y_538_};
return _res;
}
}
else
{
lean_object* v___x_565_; uint8_t v_tag_566_; 
lean_dec_ref_known(v_lhs_468_, 3);
lean_dec_ref(v___y_488_);
lean_dec_ref(v_rhs_469_);
v___x_565_ = lean_box(0);
v_tag_566_ = 0;
struct lean_results_1 _res = {v___x_565_, v_tag_566_};
return _res;
}
}
case 7:
{
if (lean_ptr_tag(v_rhs_469_) == 7)
{
lean_object* v_binderName_567_; lean_object* v_binderType_568_; lean_object* v_body_569_; uint8_t v_binderInfo_570_; lean_object* v_binderType_571_; lean_object* v_body_572_; lean_object* v___y_573_; uint8_t v___y_574_; 
v_binderName_567_ = lean_ctor_get(v_lhs_468_, 0);
lean_inc(v_binderName_567_);
v_binderType_568_ = lean_ctor_get(v_lhs_468_, 1);
lean_inc_ref(v_binderType_568_);
v_body_569_ = lean_ctor_get(v_lhs_468_, 2);
lean_inc_ref(v_body_569_);
v_binderInfo_570_ = lean_ctor_get_uint8(v_lhs_468_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_lhs_468_, 3);
v_binderType_571_ = lean_ctor_get(v_rhs_469_, 1);
lean_inc_ref(v_binderType_571_);
v_body_572_ = lean_ctor_get(v_rhs_469_, 2);
lean_inc_ref(v_body_572_);
lean_dec_ref_known(v_rhs_469_, 3);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go(v_binderType_568_, v_binderType_571_, v___y_487_, v___y_488_, v___y_489_, v___y_490_, v___y_491_, v___y_492_, v___y_493_, v___y_494_, v___y_495_, v___y_496_, v___y_497_, v___y_498_);
v___y_573_ = _res.v0;
v___y_574_ = _res.v1;
}
if (v___y_574_ == 0)
{
if (!lean_is_scalar(v___y_573_))
{
lean_object* v_val_575_; lean_object* v_fst_576_; lean_object* v_snd_577_; lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___y_580_; uint8_t v___y_581_; 
v_val_575_ = lean_ctor_get(v___y_573_, 0);
lean_inc(v_val_575_);
lean_dec_ref_known(v___y_573_, 1);
v_fst_576_ = lean_ctor_get(v_val_575_, 0);
lean_inc(v_fst_576_);
v_snd_577_ = lean_ctor_get(v_val_575_, 1);
lean_inc(v_snd_577_);
lean_dec(v_val_575_);
v___x_578_ = lean_unsigned_to_nat(1u);
v___x_579_ = lean_nat_add(v___y_487_, v___x_578_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go(v_body_569_, v_body_572_, v___x_579_, v_snd_577_, v___y_489_, v___y_490_, v___y_491_, v___y_492_, v___y_493_, v___y_494_, v___y_495_, v___y_496_, v___y_497_, v___y_498_);
v___y_580_ = _res.v0;
v___y_581_ = _res.v1;
}
lean_dec(v___x_579_);
if (v___y_581_ == 0)
{
if (!lean_is_scalar(v___y_580_))
{
lean_object* v_val_582_; lean_object* v___x_584_; uint8_t v_isShared_585_; uint8_t v_isSharedCheck_600_; 
v_val_582_ = lean_ctor_get(v___y_580_, 0);
v_isSharedCheck_600_ = !lean_is_exclusive(v___y_580_);
if (v_isSharedCheck_600_ == 0)
{
v___x_584_ = v___y_580_;
v_isShared_585_ = v_isSharedCheck_600_;
goto v_resetjp_583_;
}
else
{
lean_inc(v_val_582_);
lean_dec(v___y_580_);
v___x_584_ = lean_box(0);
v_isShared_585_ = v_isSharedCheck_600_;
goto v_resetjp_583_;
}
v_resetjp_583_:
{
lean_object* v_fst_586_; lean_object* v_snd_587_; lean_object* v___x_589_; uint8_t v_isShared_590_; uint8_t v_isSharedCheck_599_; 
v_fst_586_ = lean_ctor_get(v_val_582_, 0);
v_snd_587_ = lean_ctor_get(v_val_582_, 1);
v_isSharedCheck_599_ = !lean_is_exclusive(v_val_582_);
if (v_isSharedCheck_599_ == 0)
{
v___x_589_ = v_val_582_;
v_isShared_590_ = v_isSharedCheck_599_;
goto v_resetjp_588_;
}
else
{
lean_inc(v_snd_587_);
lean_inc(v_fst_586_);
lean_dec(v_val_582_);
v___x_589_ = lean_box(0);
v_isShared_590_ = v_isSharedCheck_599_;
goto v_resetjp_588_;
}
v_resetjp_588_:
{
lean_object* v___x_591_; lean_object* v___x_593_; 
v___x_591_ = l_Lean_mkForall(v_binderName_567_, v_binderInfo_570_, v_fst_576_, v_fst_586_);
if (v_isShared_590_ == 0)
{
lean_ctor_set(v___x_589_, 0, v___x_591_);
v___x_593_ = v___x_589_;
goto v_reusejp_592_;
}
else
{
lean_object* v_reuseFailAlloc_598_; 
v_reuseFailAlloc_598_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_598_, 0, v___x_591_);
lean_ctor_set(v_reuseFailAlloc_598_, 1, v_snd_587_);
v___x_593_ = v_reuseFailAlloc_598_;
goto v_reusejp_592_;
}
v_reusejp_592_:
{
lean_object* v___x_595_; 
if (v_isShared_585_ == 0)
{
lean_ctor_set(v___x_584_, 0, v___x_593_);
v___x_595_ = v___x_584_;
goto v_reusejp_594_;
}
else
{
lean_object* v_reuseFailAlloc_597_; 
v_reuseFailAlloc_597_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_597_, 0, v___x_593_);
v___x_595_ = v_reuseFailAlloc_597_;
goto v_reusejp_594_;
}
v_reusejp_594_:
{
uint8_t v_tag_596_; 
v_tag_596_ = 0;
struct lean_results_1 _res = {v___x_595_, v_tag_596_};
return _res;
}
}
}
}
}
else
{
lean_dec(v_fst_576_);
lean_dec(v_binderName_567_);
struct lean_results_1 _res = {v___y_580_, v___y_581_};
return _res;
}
}
else
{
lean_dec(v_fst_576_);
lean_dec(v_binderName_567_);
struct lean_results_1 _res = {v___y_580_, v___y_581_};
return _res;
}
}
else
{
lean_dec_ref(v_body_572_);
lean_dec_ref(v_body_569_);
lean_dec(v_binderName_567_);
struct lean_results_1 _res = {v___y_573_, v___y_574_};
return _res;
}
}
else
{
lean_dec_ref(v_body_572_);
lean_dec_ref(v_body_569_);
lean_dec(v_binderName_567_);
struct lean_results_1 _res = {v___y_573_, v___y_574_};
return _res;
}
}
else
{
lean_object* v___x_601_; uint8_t v_tag_602_; 
lean_dec_ref_known(v_lhs_468_, 3);
lean_dec_ref(v___y_488_);
lean_dec_ref(v_rhs_469_);
v___x_601_ = lean_box(0);
v_tag_602_ = 0;
struct lean_results_1 _res = {v___x_601_, v_tag_602_};
return _res;
}
}
case 8:
{
if (lean_ptr_tag(v_rhs_469_) == 8)
{
lean_object* v_declName_603_; lean_object* v_type_604_; lean_object* v_value_605_; lean_object* v_body_606_; uint8_t v_nondep_607_; lean_object* v_type_608_; lean_object* v_value_609_; lean_object* v_body_610_; lean_object* v___y_611_; uint8_t v___y_612_; 
v_declName_603_ = lean_ctor_get(v_lhs_468_, 0);
lean_inc(v_declName_603_);
v_type_604_ = lean_ctor_get(v_lhs_468_, 1);
lean_inc_ref(v_type_604_);
v_value_605_ = lean_ctor_get(v_lhs_468_, 2);
lean_inc_ref(v_value_605_);
v_body_606_ = lean_ctor_get(v_lhs_468_, 3);
lean_inc_ref(v_body_606_);
v_nondep_607_ = lean_ctor_get_uint8(v_lhs_468_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_lhs_468_, 4);
v_type_608_ = lean_ctor_get(v_rhs_469_, 1);
lean_inc_ref(v_type_608_);
v_value_609_ = lean_ctor_get(v_rhs_469_, 2);
lean_inc_ref(v_value_609_);
v_body_610_ = lean_ctor_get(v_rhs_469_, 3);
lean_inc_ref(v_body_610_);
lean_dec_ref_known(v_rhs_469_, 4);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go(v_type_604_, v_type_608_, v___y_487_, v___y_488_, v___y_489_, v___y_490_, v___y_491_, v___y_492_, v___y_493_, v___y_494_, v___y_495_, v___y_496_, v___y_497_, v___y_498_);
v___y_611_ = _res.v0;
v___y_612_ = _res.v1;
}
if (v___y_612_ == 0)
{
if (!lean_is_scalar(v___y_611_))
{
lean_object* v_val_613_; lean_object* v_fst_614_; lean_object* v_snd_615_; lean_object* v___y_616_; uint8_t v___y_617_; 
v_val_613_ = lean_ctor_get(v___y_611_, 0);
lean_inc(v_val_613_);
lean_dec_ref_known(v___y_611_, 1);
v_fst_614_ = lean_ctor_get(v_val_613_, 0);
lean_inc(v_fst_614_);
v_snd_615_ = lean_ctor_get(v_val_613_, 1);
lean_inc(v_snd_615_);
lean_dec(v_val_613_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go(v_value_605_, v_value_609_, v___y_487_, v_snd_615_, v___y_489_, v___y_490_, v___y_491_, v___y_492_, v___y_493_, v___y_494_, v___y_495_, v___y_496_, v___y_497_, v___y_498_);
v___y_616_ = _res.v0;
v___y_617_ = _res.v1;
}
if (v___y_617_ == 0)
{
if (!lean_is_scalar(v___y_616_))
{
lean_object* v_val_618_; lean_object* v_fst_619_; lean_object* v_snd_620_; lean_object* v___x_621_; lean_object* v___x_622_; lean_object* v___y_623_; uint8_t v___y_624_; 
v_val_618_ = lean_ctor_get(v___y_616_, 0);
lean_inc(v_val_618_);
lean_dec_ref_known(v___y_616_, 1);
v_fst_619_ = lean_ctor_get(v_val_618_, 0);
lean_inc(v_fst_619_);
v_snd_620_ = lean_ctor_get(v_val_618_, 1);
lean_inc(v_snd_620_);
lean_dec(v_val_618_);
v___x_621_ = lean_unsigned_to_nat(1u);
v___x_622_ = lean_nat_add(v___y_487_, v___x_621_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go(v_body_606_, v_body_610_, v___x_622_, v_snd_620_, v___y_489_, v___y_490_, v___y_491_, v___y_492_, v___y_493_, v___y_494_, v___y_495_, v___y_496_, v___y_497_, v___y_498_);
v___y_623_ = _res.v0;
v___y_624_ = _res.v1;
}
lean_dec(v___x_622_);
if (v___y_624_ == 0)
{
if (!lean_is_scalar(v___y_623_))
{
lean_object* v_val_625_; lean_object* v___x_627_; uint8_t v_isShared_628_; uint8_t v_isSharedCheck_643_; 
v_val_625_ = lean_ctor_get(v___y_623_, 0);
v_isSharedCheck_643_ = !lean_is_exclusive(v___y_623_);
if (v_isSharedCheck_643_ == 0)
{
v___x_627_ = v___y_623_;
v_isShared_628_ = v_isSharedCheck_643_;
goto v_resetjp_626_;
}
else
{
lean_inc(v_val_625_);
lean_dec(v___y_623_);
v___x_627_ = lean_box(0);
v_isShared_628_ = v_isSharedCheck_643_;
goto v_resetjp_626_;
}
v_resetjp_626_:
{
lean_object* v_fst_629_; lean_object* v_snd_630_; lean_object* v___x_632_; uint8_t v_isShared_633_; uint8_t v_isSharedCheck_642_; 
v_fst_629_ = lean_ctor_get(v_val_625_, 0);
v_snd_630_ = lean_ctor_get(v_val_625_, 1);
v_isSharedCheck_642_ = !lean_is_exclusive(v_val_625_);
if (v_isSharedCheck_642_ == 0)
{
v___x_632_ = v_val_625_;
v_isShared_633_ = v_isSharedCheck_642_;
goto v_resetjp_631_;
}
else
{
lean_inc(v_snd_630_);
lean_inc(v_fst_629_);
lean_dec(v_val_625_);
v___x_632_ = lean_box(0);
v_isShared_633_ = v_isSharedCheck_642_;
goto v_resetjp_631_;
}
v_resetjp_631_:
{
lean_object* v___x_634_; lean_object* v___x_636_; 
v___x_634_ = l_Lean_Expr_letE___override(v_declName_603_, v_fst_614_, v_fst_619_, v_fst_629_, v_nondep_607_);
if (v_isShared_633_ == 0)
{
lean_ctor_set(v___x_632_, 0, v___x_634_);
v___x_636_ = v___x_632_;
goto v_reusejp_635_;
}
else
{
lean_object* v_reuseFailAlloc_641_; 
v_reuseFailAlloc_641_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_641_, 0, v___x_634_);
lean_ctor_set(v_reuseFailAlloc_641_, 1, v_snd_630_);
v___x_636_ = v_reuseFailAlloc_641_;
goto v_reusejp_635_;
}
v_reusejp_635_:
{
lean_object* v___x_638_; 
if (v_isShared_628_ == 0)
{
lean_ctor_set(v___x_627_, 0, v___x_636_);
v___x_638_ = v___x_627_;
goto v_reusejp_637_;
}
else
{
lean_object* v_reuseFailAlloc_640_; 
v_reuseFailAlloc_640_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_640_, 0, v___x_636_);
v___x_638_ = v_reuseFailAlloc_640_;
goto v_reusejp_637_;
}
v_reusejp_637_:
{
uint8_t v_tag_639_; 
v_tag_639_ = 0;
struct lean_results_1 _res = {v___x_638_, v_tag_639_};
return _res;
}
}
}
}
}
else
{
lean_dec(v_fst_619_);
lean_dec(v_fst_614_);
lean_dec(v_declName_603_);
struct lean_results_1 _res = {v___y_623_, v___y_624_};
return _res;
}
}
else
{
lean_dec(v_fst_619_);
lean_dec(v_fst_614_);
lean_dec(v_declName_603_);
struct lean_results_1 _res = {v___y_623_, v___y_624_};
return _res;
}
}
else
{
lean_dec(v_fst_614_);
lean_dec_ref(v_body_610_);
lean_dec_ref(v_body_606_);
lean_dec(v_declName_603_);
struct lean_results_1 _res = {v___y_616_, v___y_617_};
return _res;
}
}
else
{
lean_dec(v_fst_614_);
lean_dec_ref(v_body_610_);
lean_dec_ref(v_body_606_);
lean_dec(v_declName_603_);
struct lean_results_1 _res = {v___y_616_, v___y_617_};
return _res;
}
}
else
{
lean_dec_ref(v_body_610_);
lean_dec_ref(v_value_609_);
lean_dec_ref(v_body_606_);
lean_dec_ref(v_value_605_);
lean_dec(v_declName_603_);
struct lean_results_1 _res = {v___y_611_, v___y_612_};
return _res;
}
}
else
{
lean_dec_ref(v_body_610_);
lean_dec_ref(v_value_609_);
lean_dec_ref(v_body_606_);
lean_dec_ref(v_value_605_);
lean_dec(v_declName_603_);
struct lean_results_1 _res = {v___y_611_, v___y_612_};
return _res;
}
}
else
{
lean_object* v___x_644_; uint8_t v_tag_645_; 
lean_dec_ref_known(v_lhs_468_, 4);
lean_dec_ref(v___y_488_);
lean_dec_ref(v_rhs_469_);
v___x_644_ = lean_box(0);
v_tag_645_ = 0;
struct lean_results_1 _res = {v___x_644_, v_tag_645_};
return _res;
}
}
case 10:
{
if (lean_ptr_tag(v_rhs_469_) == 10)
{
lean_object* v_data_646_; lean_object* v_expr_647_; lean_object* v_expr_648_; lean_object* v___y_649_; uint8_t v___y_650_; 
v_data_646_ = lean_ctor_get(v_lhs_468_, 0);
lean_inc(v_data_646_);
v_expr_647_ = lean_ctor_get(v_lhs_468_, 1);
lean_inc_ref(v_expr_647_);
lean_dec_ref_known(v_lhs_468_, 2);
v_expr_648_ = lean_ctor_get(v_rhs_469_, 1);
lean_inc_ref(v_expr_648_);
lean_dec_ref_known(v_rhs_469_, 2);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go(v_expr_647_, v_expr_648_, v___y_487_, v___y_488_, v___y_489_, v___y_490_, v___y_491_, v___y_492_, v___y_493_, v___y_494_, v___y_495_, v___y_496_, v___y_497_, v___y_498_);
v___y_649_ = _res.v0;
v___y_650_ = _res.v1;
}
if (v___y_650_ == 0)
{
if (!lean_is_scalar(v___y_649_))
{
lean_object* v_val_651_; lean_object* v___x_653_; uint8_t v_isShared_654_; uint8_t v_isSharedCheck_669_; 
v_val_651_ = lean_ctor_get(v___y_649_, 0);
v_isSharedCheck_669_ = !lean_is_exclusive(v___y_649_);
if (v_isSharedCheck_669_ == 0)
{
v___x_653_ = v___y_649_;
v_isShared_654_ = v_isSharedCheck_669_;
goto v_resetjp_652_;
}
else
{
lean_inc(v_val_651_);
lean_dec(v___y_649_);
v___x_653_ = lean_box(0);
v_isShared_654_ = v_isSharedCheck_669_;
goto v_resetjp_652_;
}
v_resetjp_652_:
{
lean_object* v_fst_655_; lean_object* v_snd_656_; lean_object* v___x_658_; uint8_t v_isShared_659_; uint8_t v_isSharedCheck_668_; 
v_fst_655_ = lean_ctor_get(v_val_651_, 0);
v_snd_656_ = lean_ctor_get(v_val_651_, 1);
v_isSharedCheck_668_ = !lean_is_exclusive(v_val_651_);
if (v_isSharedCheck_668_ == 0)
{
v___x_658_ = v_val_651_;
v_isShared_659_ = v_isSharedCheck_668_;
goto v_resetjp_657_;
}
else
{
lean_inc(v_snd_656_);
lean_inc(v_fst_655_);
lean_dec(v_val_651_);
v___x_658_ = lean_box(0);
v_isShared_659_ = v_isSharedCheck_668_;
goto v_resetjp_657_;
}
v_resetjp_657_:
{
lean_object* v___x_660_; lean_object* v___x_662_; 
v___x_660_ = l_Lean_Expr_mdata___override(v_data_646_, v_fst_655_);
if (v_isShared_659_ == 0)
{
lean_ctor_set(v___x_658_, 0, v___x_660_);
v___x_662_ = v___x_658_;
goto v_reusejp_661_;
}
else
{
lean_object* v_reuseFailAlloc_667_; 
v_reuseFailAlloc_667_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_667_, 0, v___x_660_);
lean_ctor_set(v_reuseFailAlloc_667_, 1, v_snd_656_);
v___x_662_ = v_reuseFailAlloc_667_;
goto v_reusejp_661_;
}
v_reusejp_661_:
{
lean_object* v___x_664_; 
if (v_isShared_654_ == 0)
{
lean_ctor_set(v___x_653_, 0, v___x_662_);
v___x_664_ = v___x_653_;
goto v_reusejp_663_;
}
else
{
lean_object* v_reuseFailAlloc_666_; 
v_reuseFailAlloc_666_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_666_, 0, v___x_662_);
v___x_664_ = v_reuseFailAlloc_666_;
goto v_reusejp_663_;
}
v_reusejp_663_:
{
uint8_t v_tag_665_; 
v_tag_665_ = 0;
struct lean_results_1 _res = {v___x_664_, v_tag_665_};
return _res;
}
}
}
}
}
else
{
lean_dec(v_data_646_);
struct lean_results_1 _res = {v___y_649_, v___y_650_};
return _res;
}
}
else
{
lean_dec(v_data_646_);
struct lean_results_1 _res = {v___y_649_, v___y_650_};
return _res;
}
}
else
{
lean_object* v___x_670_; uint8_t v_tag_671_; 
lean_dec_ref_known(v_lhs_468_, 2);
lean_dec_ref(v___y_488_);
lean_dec_ref(v_rhs_469_);
v___x_670_ = lean_box(0);
v_tag_671_ = 0;
struct lean_results_1 _res = {v___x_670_, v_tag_671_};
return _res;
}
}
case 11:
{
if (lean_ptr_tag(v_rhs_469_) == 11)
{
lean_object* v_typeName_672_; lean_object* v_idx_673_; lean_object* v_struct_674_; lean_object* v_typeName_675_; lean_object* v_idx_676_; lean_object* v_struct_677_; uint8_t v___x_678_; 
v_typeName_672_ = lean_ctor_get(v_lhs_468_, 0);
lean_inc(v_typeName_672_);
v_idx_673_ = lean_ctor_get(v_lhs_468_, 1);
lean_inc(v_idx_673_);
v_struct_674_ = lean_ctor_get(v_lhs_468_, 2);
lean_inc_ref(v_struct_674_);
lean_dec_ref_known(v_lhs_468_, 3);
v_typeName_675_ = lean_ctor_get(v_rhs_469_, 0);
lean_inc(v_typeName_675_);
v_idx_676_ = lean_ctor_get(v_rhs_469_, 1);
lean_inc(v_idx_676_);
v_struct_677_ = lean_ctor_get(v_rhs_469_, 2);
lean_inc_ref(v_struct_677_);
lean_dec_ref_known(v_rhs_469_, 3);
v___x_678_ = lean_name_eq(v_typeName_672_, v_typeName_675_);
lean_dec(v_typeName_675_);
if (v___x_678_ == 0)
{
lean_dec_ref(v_struct_677_);
lean_dec(v_idx_676_);
lean_dec_ref(v_struct_674_);
lean_dec(v_idx_673_);
lean_dec(v_typeName_672_);
lean_dec_ref(v___y_488_);
goto v___jp_483_;
}
else
{
uint8_t v___x_679_; 
v___x_679_ = lean_nat_dec_eq(v_idx_673_, v_idx_676_);
lean_dec(v_idx_676_);
if (v___x_679_ == 0)
{
lean_dec_ref(v_struct_677_);
lean_dec_ref(v_struct_674_);
lean_dec(v_idx_673_);
lean_dec(v_typeName_672_);
lean_dec_ref(v___y_488_);
goto v___jp_483_;
}
else
{
lean_object* v___y_680_; uint8_t v___y_681_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go(v_struct_674_, v_struct_677_, v___y_487_, v___y_488_, v___y_489_, v___y_490_, v___y_491_, v___y_492_, v___y_493_, v___y_494_, v___y_495_, v___y_496_, v___y_497_, v___y_498_);
v___y_680_ = _res.v0;
v___y_681_ = _res.v1;
}
if (v___y_681_ == 0)
{
if (!lean_is_scalar(v___y_680_))
{
lean_object* v_val_682_; lean_object* v___x_684_; uint8_t v_isShared_685_; uint8_t v_isSharedCheck_700_; 
v_val_682_ = lean_ctor_get(v___y_680_, 0);
v_isSharedCheck_700_ = !lean_is_exclusive(v___y_680_);
if (v_isSharedCheck_700_ == 0)
{
v___x_684_ = v___y_680_;
v_isShared_685_ = v_isSharedCheck_700_;
goto v_resetjp_683_;
}
else
{
lean_inc(v_val_682_);
lean_dec(v___y_680_);
v___x_684_ = lean_box(0);
v_isShared_685_ = v_isSharedCheck_700_;
goto v_resetjp_683_;
}
v_resetjp_683_:
{
lean_object* v_fst_686_; lean_object* v_snd_687_; lean_object* v___x_689_; uint8_t v_isShared_690_; uint8_t v_isSharedCheck_699_; 
v_fst_686_ = lean_ctor_get(v_val_682_, 0);
v_snd_687_ = lean_ctor_get(v_val_682_, 1);
v_isSharedCheck_699_ = !lean_is_exclusive(v_val_682_);
if (v_isSharedCheck_699_ == 0)
{
v___x_689_ = v_val_682_;
v_isShared_690_ = v_isSharedCheck_699_;
goto v_resetjp_688_;
}
else
{
lean_inc(v_snd_687_);
lean_inc(v_fst_686_);
lean_dec(v_val_682_);
v___x_689_ = lean_box(0);
v_isShared_690_ = v_isSharedCheck_699_;
goto v_resetjp_688_;
}
v_resetjp_688_:
{
lean_object* v___x_691_; lean_object* v___x_693_; 
v___x_691_ = l_Lean_Expr_proj___override(v_typeName_672_, v_idx_673_, v_fst_686_);
if (v_isShared_690_ == 0)
{
lean_ctor_set(v___x_689_, 0, v___x_691_);
v___x_693_ = v___x_689_;
goto v_reusejp_692_;
}
else
{
lean_object* v_reuseFailAlloc_698_; 
v_reuseFailAlloc_698_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_698_, 0, v___x_691_);
lean_ctor_set(v_reuseFailAlloc_698_, 1, v_snd_687_);
v___x_693_ = v_reuseFailAlloc_698_;
goto v_reusejp_692_;
}
v_reusejp_692_:
{
lean_object* v___x_695_; 
if (v_isShared_685_ == 0)
{
lean_ctor_set(v___x_684_, 0, v___x_693_);
v___x_695_ = v___x_684_;
goto v_reusejp_694_;
}
else
{
lean_object* v_reuseFailAlloc_697_; 
v_reuseFailAlloc_697_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_697_, 0, v___x_693_);
v___x_695_ = v_reuseFailAlloc_697_;
goto v_reusejp_694_;
}
v_reusejp_694_:
{
uint8_t v_tag_696_; 
v_tag_696_ = 0;
struct lean_results_1 _res = {v___x_695_, v_tag_696_};
return _res;
}
}
}
}
}
else
{
lean_dec(v_idx_673_);
lean_dec(v_typeName_672_);
struct lean_results_1 _res = {v___y_680_, v___y_681_};
return _res;
}
}
else
{
lean_dec(v_idx_673_);
lean_dec(v_typeName_672_);
struct lean_results_1 _res = {v___y_680_, v___y_681_};
return _res;
}
}
}
}
else
{
lean_object* v___x_701_; uint8_t v_tag_702_; 
lean_dec_ref_known(v_lhs_468_, 3);
lean_dec_ref(v___y_488_);
lean_dec_ref(v_rhs_469_);
v___x_701_ = lean_box(0);
v_tag_702_ = 0;
struct lean_results_1 _res = {v___x_701_, v_tag_702_};
return _res;
}
}
default: 
{
lean_object* v___x_703_; uint8_t v_tag_704_; 
lean_dec_ref(v___y_488_);
lean_dec_ref(v_rhs_469_);
lean_dec_ref(v_lhs_468_);
v___x_703_ = lean_box(0);
v_tag_704_ = 0;
struct lean_results_1 _res = {v___x_703_, v_tag_704_};
return _res;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go(lean_object* v_lhs_771_, lean_object* v_rhs_772_, lean_object* v_a_773_, lean_object* v_a_774_, lean_object* v_a_775_, lean_object* v_a_776_, lean_object* v_a_777_, lean_object* v_a_778_, lean_object* v_a_779_, lean_object* v_a_780_, lean_object* v_a_781_, lean_object* v_a_782_, lean_object* v_a_783_, lean_object* v_a_784_){
_start:
{
size_t v___x_786_; size_t v___x_787_; uint8_t v___x_788_; 
v___x_786_ = lean_ptr_addr(v_lhs_771_);
v___x_787_ = lean_ptr_addr(v_rhs_772_);
v___x_788_ = lean_usize_dec_eq(v___x_786_, v___x_787_);
if (v___x_788_ == 0)
{
lean_object* v_cache_789_; lean_object* v___x_790_; lean_object* v___x_791_; lean_object* v___x_792_; 
v_cache_789_ = lean_ctor_get(v_a_774_, 0);
lean_inc_ref(v_rhs_772_);
lean_inc_ref(v_lhs_771_);
v___x_790_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_790_, 0, v_lhs_771_);
lean_ctor_set(v___x_790_, 1, v_rhs_772_);
lean_inc(v_a_773_);
v___x_791_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_791_, 0, v_a_773_);
lean_ctor_set(v___x_791_, 1, v___x_790_);
v___x_792_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__1___redArg(v_cache_789_, v___x_791_);
if (lean_obj_tag(v___x_792_) == 1)
{
lean_object* v_val_793_; lean_object* v___x_795_; uint8_t v_isShared_796_; uint8_t v_isSharedCheck_802_; 
lean_dec_ref_known(v___x_791_, 2);
lean_dec_ref(v_rhs_772_);
lean_dec_ref(v_lhs_771_);
v_val_793_ = lean_ctor_get(v___x_792_, 0);
v_isSharedCheck_802_ = !lean_is_exclusive(v___x_792_);
if (v_isSharedCheck_802_ == 0)
{
v___x_795_ = v___x_792_;
v_isShared_796_ = v_isSharedCheck_802_;
goto v_resetjp_794_;
}
else
{
lean_inc(v_val_793_);
lean_dec(v___x_792_);
v___x_795_ = lean_box(0);
v_isShared_796_ = v_isSharedCheck_802_;
goto v_resetjp_794_;
}
v_resetjp_794_:
{
lean_object* v___x_797_; lean_object* v___x_799_; 
v___x_797_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_797_, 0, v_val_793_);
lean_ctor_set(v___x_797_, 1, v_a_774_);
if (v_isShared_796_ == 0)
{
lean_ctor_set(v___x_795_, 0, v___x_797_);
v___x_799_ = v___x_795_;
goto v_reusejp_798_;
}
else
{
lean_object* v_reuseFailAlloc_801_; 
v_reuseFailAlloc_801_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_801_, 0, v___x_797_);
v___x_799_ = v_reuseFailAlloc_801_;
goto v_reusejp_798_;
}
v_reusejp_798_:
{
uint8_t v_tag_800_; 
v_tag_800_ = 0;
struct lean_results_1 _res = {v___x_799_, v_tag_800_};
return _res;
}
}
}
else
{
lean_object* v___y_803_; uint8_t v___y_804_; 
lean_dec(v___x_792_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_goCore(v_lhs_771_, v_rhs_772_, v_a_773_, v_a_774_, v_a_775_, v_a_776_, v_a_777_, v_a_778_, v_a_779_, v_a_780_, v_a_781_, v_a_782_, v_a_783_, v_a_784_);
v___y_803_ = _res.v0;
v___y_804_ = _res.v1;
}
if (v___y_804_ == 0)
{
if (!lean_is_scalar(v___y_803_))
{
lean_object* v_val_805_; lean_object* v___x_807_; uint8_t v_isShared_808_; uint8_t v_isSharedCheck_834_; 
v_val_805_ = lean_ctor_get(v___y_803_, 0);
v_isSharedCheck_834_ = !lean_is_exclusive(v___y_803_);
if (v_isSharedCheck_834_ == 0)
{
v___x_807_ = v___y_803_;
v_isShared_808_ = v_isSharedCheck_834_;
goto v_resetjp_806_;
}
else
{
lean_inc(v_val_805_);
lean_dec(v___y_803_);
v___x_807_ = lean_box(0);
v_isShared_808_ = v_isSharedCheck_834_;
goto v_resetjp_806_;
}
v_resetjp_806_:
{
lean_object* v_snd_809_; lean_object* v_fst_810_; lean_object* v___x_812_; uint8_t v_isShared_813_; uint8_t v_isSharedCheck_833_; 
v_snd_809_ = lean_ctor_get(v_val_805_, 1);
v_fst_810_ = lean_ctor_get(v_val_805_, 0);
v_isSharedCheck_833_ = !lean_is_exclusive(v_val_805_);
if (v_isSharedCheck_833_ == 0)
{
v___x_812_ = v_val_805_;
v_isShared_813_ = v_isSharedCheck_833_;
goto v_resetjp_811_;
}
else
{
lean_inc(v_snd_809_);
lean_inc(v_fst_810_);
lean_dec(v_val_805_);
v___x_812_ = lean_box(0);
v_isShared_813_ = v_isSharedCheck_833_;
goto v_resetjp_811_;
}
v_resetjp_811_:
{
lean_object* v_cache_814_; lean_object* v_varTypes_815_; lean_object* v_lhss_816_; lean_object* v_rhss_817_; lean_object* v___x_819_; uint8_t v_isShared_820_; uint8_t v_isSharedCheck_832_; 
v_cache_814_ = lean_ctor_get(v_snd_809_, 0);
v_varTypes_815_ = lean_ctor_get(v_snd_809_, 1);
v_lhss_816_ = lean_ctor_get(v_snd_809_, 2);
v_rhss_817_ = lean_ctor_get(v_snd_809_, 3);
v_isSharedCheck_832_ = !lean_is_exclusive(v_snd_809_);
if (v_isSharedCheck_832_ == 0)
{
v___x_819_ = v_snd_809_;
v_isShared_820_ = v_isSharedCheck_832_;
goto v_resetjp_818_;
}
else
{
lean_inc(v_rhss_817_);
lean_inc(v_lhss_816_);
lean_inc(v_varTypes_815_);
lean_inc(v_cache_814_);
lean_dec(v_snd_809_);
v___x_819_ = lean_box(0);
v_isShared_820_ = v_isSharedCheck_832_;
goto v_resetjp_818_;
}
v_resetjp_818_:
{
lean_object* v___x_821_; lean_object* v___x_823_; 
lean_inc(v_fst_810_);
v___x_821_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__2___redArg(v_cache_814_, v___x_791_, v_fst_810_);
if (v_isShared_820_ == 0)
{
lean_ctor_set(v___x_819_, 0, v___x_821_);
v___x_823_ = v___x_819_;
goto v_reusejp_822_;
}
else
{
lean_object* v_reuseFailAlloc_831_; 
v_reuseFailAlloc_831_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_831_, 0, v___x_821_);
lean_ctor_set(v_reuseFailAlloc_831_, 1, v_varTypes_815_);
lean_ctor_set(v_reuseFailAlloc_831_, 2, v_lhss_816_);
lean_ctor_set(v_reuseFailAlloc_831_, 3, v_rhss_817_);
v___x_823_ = v_reuseFailAlloc_831_;
goto v_reusejp_822_;
}
v_reusejp_822_:
{
lean_object* v___x_825_; 
if (v_isShared_813_ == 0)
{
lean_ctor_set(v___x_812_, 1, v___x_823_);
v___x_825_ = v___x_812_;
goto v_reusejp_824_;
}
else
{
lean_object* v_reuseFailAlloc_830_; 
v_reuseFailAlloc_830_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_830_, 0, v_fst_810_);
lean_ctor_set(v_reuseFailAlloc_830_, 1, v___x_823_);
v___x_825_ = v_reuseFailAlloc_830_;
goto v_reusejp_824_;
}
v_reusejp_824_:
{
lean_object* v___x_827_; 
if (v_isShared_808_ == 0)
{
lean_ctor_set(v___x_807_, 0, v___x_825_);
v___x_827_ = v___x_807_;
goto v_reusejp_826_;
}
else
{
lean_object* v_reuseFailAlloc_829_; 
v_reuseFailAlloc_829_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_829_, 0, v___x_825_);
v___x_827_ = v_reuseFailAlloc_829_;
goto v_reusejp_826_;
}
v_reusejp_826_:
{
uint8_t v_tag_828_; 
v_tag_828_ = 0;
struct lean_results_1 _res = {v___x_827_, v_tag_828_};
return _res;
}
}
}
}
}
}
}
else
{
lean_dec_ref_known(v___x_791_, 2);
struct lean_results_1 _res = {v___y_803_, v___y_804_};
return _res;
}
}
else
{
lean_dec_ref_known(v___x_791_, 2);
struct lean_results_1 _res = {v___y_803_, v___y_804_};
return _res;
}
}
}
else
{
lean_object* v___x_835_; lean_object* v___x_836_; uint8_t v_tag_837_; 
lean_dec_ref(v_rhs_772_);
v___x_835_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_835_, 0, v_lhs_771_);
lean_ctor_set(v___x_835_, 1, v_a_774_);
v___x_836_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_836_, 0, v___x_835_);
v_tag_837_ = 0;
struct lean_results_1 _res = {v___x_836_, v_tag_837_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go___boxed(lean_object* v_lhs_838_, lean_object* v_rhs_839_, lean_object* v_a_840_, lean_object* v_a_841_, lean_object* v_a_842_, lean_object* v_a_843_, lean_object* v_a_844_, lean_object* v_a_845_, lean_object* v_a_846_, lean_object* v_a_847_, lean_object* v_a_848_, lean_object* v_a_849_, lean_object* v_a_850_, lean_object* v_a_851_, lean_object* v_a_852_){
_start:
{
lean_object* v_res_853_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go(v_lhs_838_, v_rhs_839_, v_a_840_, v_a_841_, v_a_842_, v_a_843_, v_a_844_, v_a_845_, v_a_846_, v_a_847_, v_a_848_, v_a_849_, v_a_850_, v_a_851_);
v_res_853_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_853_, 0, _res.v0);
}
lean_dec(v_a_851_);
lean_dec_ref(v_a_850_);
lean_dec(v_a_849_);
lean_dec_ref(v_a_848_);
lean_dec(v_a_847_);
lean_dec_ref(v_a_846_);
lean_dec(v_a_845_);
lean_dec_ref(v_a_844_);
lean_dec(v_a_843_);
lean_dec(v_a_842_);
lean_dec(v_a_840_);
return v_res_853_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_goCore___boxed(lean_object* v_lhs_854_, lean_object* v_rhs_855_, lean_object* v_a_856_, lean_object* v_a_857_, lean_object* v_a_858_, lean_object* v_a_859_, lean_object* v_a_860_, lean_object* v_a_861_, lean_object* v_a_862_, lean_object* v_a_863_, lean_object* v_a_864_, lean_object* v_a_865_, lean_object* v_a_866_, lean_object* v_a_867_, lean_object* v_a_868_){
_start:
{
lean_object* v_res_869_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_goCore(v_lhs_854_, v_rhs_855_, v_a_856_, v_a_857_, v_a_858_, v_a_859_, v_a_860_, v_a_861_, v_a_862_, v_a_863_, v_a_864_, v_a_865_, v_a_866_, v_a_867_);
v_res_869_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_869_, 0, _res.v0);
}
lean_dec(v_a_867_);
lean_dec_ref(v_a_866_);
lean_dec(v_a_865_);
lean_dec_ref(v_a_864_);
lean_dec(v_a_863_);
lean_dec_ref(v_a_862_);
lean_dec(v_a_861_);
lean_dec_ref(v_a_860_);
lean_dec(v_a_859_);
lean_dec(v_a_858_);
lean_dec(v_a_856_);
return v_res_869_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__1(lean_object* v_00_u03b2_870_, lean_object* v_m_871_, lean_object* v_a_872_){
_start:
{
lean_object* v___x_873_; 
v___x_873_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__1___redArg(v_m_871_, v_a_872_);
return v___x_873_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__1___boxed(lean_object* v_00_u03b2_874_, lean_object* v_m_875_, lean_object* v_a_876_){
_start:
{
lean_object* v_res_877_; 
v_res_877_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__1(v_00_u03b2_874_, v_m_875_, v_a_876_);
lean_dec_ref(v_a_876_);
lean_dec_ref(v_m_875_);
return v_res_877_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__2(lean_object* v_00_u03b2_878_, lean_object* v_m_879_, lean_object* v_a_880_, lean_object* v_b_881_){
_start:
{
lean_object* v___x_882_; 
v___x_882_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__2___redArg(v_m_879_, v_a_880_, v_b_881_);
return v___x_882_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__1_spec__1(lean_object* v_00_u03b2_883_, lean_object* v_a_884_, lean_object* v_x_885_){
_start:
{
lean_object* v___x_886_; 
v___x_886_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__1_spec__1___redArg(v_a_884_, v_x_885_);
return v___x_886_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__1_spec__1___boxed(lean_object* v_00_u03b2_887_, lean_object* v_a_888_, lean_object* v_x_889_){
_start:
{
lean_object* v_res_890_; 
v_res_890_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__1_spec__1(v_00_u03b2_887_, v_a_888_, v_x_889_);
lean_dec(v_x_889_);
lean_dec_ref(v_a_888_);
return v_res_890_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__2_spec__3(lean_object* v_00_u03b2_891_, lean_object* v_a_892_, lean_object* v_x_893_){
_start:
{
uint8_t v___x_894_; 
v___x_894_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__2_spec__3___redArg(v_a_892_, v_x_893_);
return v___x_894_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__2_spec__3___boxed(lean_object* v_00_u03b2_895_, lean_object* v_a_896_, lean_object* v_x_897_){
_start:
{
uint8_t v_res_898_; lean_object* v_r_899_; 
v_res_898_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__2_spec__3(v_00_u03b2_895_, v_a_896_, v_x_897_);
lean_dec(v_x_897_);
lean_dec_ref(v_a_896_);
v_r_899_ = lean_box(v_res_898_);
return v_r_899_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__2_spec__4(lean_object* v_00_u03b2_900_, lean_object* v_data_901_){
_start:
{
lean_object* v___x_902_; 
v___x_902_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__2_spec__4___redArg(v_data_901_);
return v___x_902_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__2_spec__5(lean_object* v_00_u03b2_903_, lean_object* v_a_904_, lean_object* v_b_905_, lean_object* v_x_906_){
_start:
{
lean_object* v___x_907_; 
v___x_907_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__2_spec__5___redArg(v_a_904_, v_b_905_, v_x_906_);
return v___x_907_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__2_spec__4_spec__5(lean_object* v_00_u03b2_908_, lean_object* v_i_909_, lean_object* v_source_910_, lean_object* v_target_911_){
_start:
{
lean_object* v___x_912_; 
v___x_912_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__2_spec__4_spec__5___redArg(v_i_909_, v_source_910_, v_target_911_);
return v___x_912_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__2_spec__4_spec__5_spec__6(lean_object* v_00_u03b2_913_, lean_object* v_x_914_, lean_object* v_x_915_){
_start:
{
lean_object* v___x_916_; 
v___x_916_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go_spec__2_spec__4_spec__5_spec__6___redArg(v_x_914_, v_x_915_);
return v___x_916_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f___closed__0(void){
_start:
{
lean_object* v___x_917_; lean_object* v___x_918_; lean_object* v___x_919_; 
v___x_917_ = lean_box(0);
v___x_918_ = lean_unsigned_to_nat(16u);
v___x_919_ = lean_mk_array(v___x_918_, v___x_917_);
return v___x_919_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f___closed__1(void){
_start:
{
lean_object* v___x_920_; lean_object* v___x_921_; lean_object* v___x_922_; 
v___x_920_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f___closed__0, &l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f___closed__0);
v___x_921_ = lean_unsigned_to_nat(0u);
v___x_922_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_922_, 0, v___x_921_);
lean_ctor_set(v___x_922_, 1, v___x_920_);
return v___x_922_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f___closed__3(void){
_start:
{
lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_927_; 
v___x_925_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f___closed__2));
v___x_926_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f___closed__1, &l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f___closed__1);
v___x_927_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_927_, 0, v___x_926_);
lean_ctor_set(v___x_927_, 1, v___x_925_);
lean_ctor_set(v___x_927_, 2, v___x_925_);
lean_ctor_set(v___x_927_, 3, v___x_925_);
return v___x_927_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f(lean_object* v_lhs_935_, lean_object* v_rhs_936_, lean_object* v_a_937_, lean_object* v_a_938_, lean_object* v_a_939_, lean_object* v_a_940_, lean_object* v_a_941_, lean_object* v_a_942_, lean_object* v_a_943_, lean_object* v_a_944_, lean_object* v_a_945_, lean_object* v_a_946_){
_start:
{
lean_object* v___y_948_; uint8_t v___y_949_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v_lhs_935_, v_a_941_, v_a_942_, v_a_943_, v_a_944_, v_a_945_, v_a_946_);
v___y_948_ = _res.v0;
v___y_949_ = _res.v1;
}
if (v___y_949_ == 0)
{
lean_object* v___y_950_; uint8_t v___y_951_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v_rhs_936_, v_a_941_, v_a_942_, v_a_943_, v_a_944_, v_a_945_, v_a_946_);
v___y_950_ = _res.v0;
v___y_951_ = _res.v1;
}
if (v___y_951_ == 0)
{
lean_object* v___x_952_; lean_object* v___x_953_; lean_object* v___y_954_; uint8_t v___y_955_; 
v___x_952_ = lean_unsigned_to_nat(0u);
v___x_953_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f___closed__3, &l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f___closed__3);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f_go(v___y_948_, v___y_950_, v___x_952_, v___x_953_, v_a_937_, v_a_938_, v_a_939_, v_a_940_, v_a_941_, v_a_942_, v_a_943_, v_a_944_, v_a_945_, v_a_946_);
v___y_954_ = _res.v0;
v___y_955_ = _res.v1;
}
if (v___y_955_ == 0)
{
if (lean_obj_tag(v___y_954_) == 1)
{
lean_object* v_val_956_; lean_object* v___x_958_; uint8_t v_isShared_959_; uint8_t v_isSharedCheck_997_; 
v_val_956_ = lean_ctor_get(v___y_954_, 0);
v_isSharedCheck_997_ = !lean_is_exclusive(v___y_954_);
if (v_isSharedCheck_997_ == 0)
{
v___x_958_ = v___y_954_;
v_isShared_959_ = v_isSharedCheck_997_;
goto v_resetjp_957_;
}
else
{
lean_inc(v_val_956_);
lean_dec(v___y_954_);
v___x_958_ = lean_box(0);
v_isShared_959_ = v_isSharedCheck_997_;
goto v_resetjp_957_;
}
v_resetjp_957_:
{
lean_object* v_snd_960_; lean_object* v_fst_961_; lean_object* v___x_963_; uint8_t v_isShared_964_; uint8_t v_isSharedCheck_996_; 
v_snd_960_ = lean_ctor_get(v_val_956_, 1);
v_fst_961_ = lean_ctor_get(v_val_956_, 0);
v_isSharedCheck_996_ = !lean_is_exclusive(v_val_956_);
if (v_isSharedCheck_996_ == 0)
{
v___x_963_ = v_val_956_;
v_isShared_964_ = v_isSharedCheck_996_;
goto v_resetjp_962_;
}
else
{
lean_inc(v_snd_960_);
lean_inc(v_fst_961_);
lean_dec(v_val_956_);
v___x_963_ = lean_box(0);
v_isShared_964_ = v_isSharedCheck_996_;
goto v_resetjp_962_;
}
v_resetjp_962_:
{
lean_object* v_varTypes_965_; lean_object* v_lhss_966_; lean_object* v_rhss_967_; lean_object* v___x_968_; uint8_t v___x_969_; 
v_varTypes_965_ = lean_ctor_get(v_snd_960_, 1);
lean_inc_ref(v_varTypes_965_);
v_lhss_966_ = lean_ctor_get(v_snd_960_, 2);
lean_inc_ref(v_lhss_966_);
v_rhss_967_ = lean_ctor_get(v_snd_960_, 3);
lean_inc_ref(v_rhss_967_);
lean_dec(v_snd_960_);
v___x_968_ = lean_array_get_size(v_lhss_966_);
v___x_969_ = lean_nat_dec_eq(v___x_968_, v___x_952_);
if (v___x_969_ == 0)
{
lean_object* v___x_970_; lean_object* v___x_971_; 
v___x_970_ = l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_mkLambdaWithBodyAndVarType(v_varTypes_965_, v_fst_961_);
lean_dec_ref(v_varTypes_965_);
lean_inc_ref(v___x_970_);
v___x_971_ = lean_infer_type(v___x_970_, v_a_943_, v_a_944_, v_a_945_, v_a_946_);
if (lean_ptr_tag(v___x_971_) == 0)
{
lean_object* v_a_972_; lean_object* v___y_973_; uint8_t v___y_974_; 
v_a_972_ = lean_ctor_get(v___x_971_, 0);
lean_inc_n(v_a_972_, 2);
lean_dec_ref_known(v___x_971_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_a_972_, v_a_943_, v_a_944_, v_a_945_, v_a_946_);
v___y_973_ = _res.v0;
v___y_974_ = _res.v1;
}
if (v___y_974_ == 0)
{
lean_object* v___x_975_; lean_object* v___x_976_; lean_object* v___x_977_; lean_object* v___x_978_; lean_object* v___x_979_; lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; lean_object* v___x_985_; 
v___x_975_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f___closed__7));
v___x_976_ = lean_box(0);
v___x_977_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_977_, 0, v___y_973_);
lean_ctor_set(v___x_977_, 1, v___x_976_);
v___x_978_ = l_Lean_Expr_const___override(v___x_975_, v___x_977_);
v___x_979_ = l_Lean_mkAppB(v___x_978_, v_a_972_, v___x_970_);
v___x_980_ = l_Array_reverse___redArg(v_lhss_966_);
lean_inc_ref(v___x_979_);
v___x_981_ = l_Lean_mkAppN(v___x_979_, v___x_980_);
lean_dec_ref(v___x_980_);
v___x_982_ = l_Array_reverse___redArg(v_rhss_967_);
v___x_983_ = l_Lean_mkAppN(v___x_979_, v___x_982_);
lean_dec_ref(v___x_982_);
if (v_isShared_964_ == 0)
{
lean_ctor_set(v___x_963_, 1, v___x_983_);
lean_ctor_set(v___x_963_, 0, v___x_981_);
v___x_985_ = v___x_963_;
goto v_reusejp_984_;
}
else
{
lean_object* v_reuseFailAlloc_990_; 
v_reuseFailAlloc_990_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_990_, 0, v___x_981_);
lean_ctor_set(v_reuseFailAlloc_990_, 1, v___x_983_);
v___x_985_ = v_reuseFailAlloc_990_;
goto v_reusejp_984_;
}
v_reusejp_984_:
{
lean_object* v___x_987_; 
if (v_isShared_959_ == 0)
{
lean_ctor_set(v___x_958_, 0, v___x_985_);
v___x_987_ = v___x_958_;
goto v_reusejp_986_;
}
else
{
lean_object* v_reuseFailAlloc_989_; 
v_reuseFailAlloc_989_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_989_, 0, v___x_985_);
v___x_987_ = v_reuseFailAlloc_989_;
goto v_reusejp_986_;
}
v_reusejp_986_:
{
uint8_t v_tag_988_; 
v_tag_988_ = 0;
struct lean_results_1 _res = {v___x_987_, v_tag_988_};
return _res;
}
}
}
else
{
uint8_t v_tag_991_; 
lean_dec(v_a_972_);
lean_dec_ref(v___x_970_);
lean_dec_ref(v_rhss_967_);
lean_dec_ref(v_lhss_966_);
lean_del_object(v___x_963_);
lean_del_object(v___x_958_);
v_tag_991_ = 1;
struct lean_results_1 _res = {v___y_973_, v_tag_991_};
return _res;
}
}
else
{
lean_object* v_a_992_; uint8_t v_tag_993_; 
lean_dec_ref(v___x_970_);
lean_dec_ref(v_rhss_967_);
lean_dec_ref(v_lhss_966_);
lean_del_object(v___x_963_);
lean_del_object(v___x_958_);
v_a_992_ = lean_ctor_get(v___x_971_, 0);
lean_inc(v_a_992_);
lean_dec_ref_known(v___x_971_, 1);
v_tag_993_ = 1;
struct lean_results_1 _res = {v_a_992_, v_tag_993_};
return _res;
}
}
else
{
lean_object* v___x_994_; uint8_t v_tag_995_; 
lean_dec_ref(v_rhss_967_);
lean_dec_ref(v_lhss_966_);
lean_dec_ref(v_varTypes_965_);
lean_del_object(v___x_963_);
lean_dec(v_fst_961_);
lean_del_object(v___x_958_);
v___x_994_ = lean_box(0);
v_tag_995_ = 0;
struct lean_results_1 _res = {v___x_994_, v_tag_995_};
return _res;
}
}
}
}
else
{
lean_object* v___x_998_; uint8_t v_tag_999_; 
lean_dec(v___y_954_);
v___x_998_ = lean_box(0);
v_tag_999_ = 0;
struct lean_results_1 _res = {v___x_998_, v_tag_999_};
return _res;
}
}
else
{
uint8_t v_tag_1000_; 
v_tag_1000_ = 1;
struct lean_results_1 _res = {v___y_954_, v_tag_1000_};
return _res;
}
}
else
{
uint8_t v_tag_1001_; 
lean_dec(v___y_948_);
v_tag_1001_ = 1;
struct lean_results_1 _res = {v___y_950_, v_tag_1001_};
return _res;
}
}
else
{
uint8_t v_tag_1002_; 
lean_dec_ref(v_rhs_936_);
v_tag_1002_ = 1;
struct lean_results_1 _res = {v___y_948_, v_tag_1002_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f___boxed(lean_object* v_lhs_1003_, lean_object* v_rhs_1004_, lean_object* v_a_1005_, lean_object* v_a_1006_, lean_object* v_a_1007_, lean_object* v_a_1008_, lean_object* v_a_1009_, lean_object* v_a_1010_, lean_object* v_a_1011_, lean_object* v_a_1012_, lean_object* v_a_1013_, lean_object* v_a_1014_, lean_object* v_a_1015_){
_start:
{
lean_object* v_res_1016_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f(v_lhs_1003_, v_rhs_1004_, v_a_1005_, v_a_1006_, v_a_1007_, v_a_1008_, v_a_1009_, v_a_1010_, v_a_1011_, v_a_1012_, v_a_1013_, v_a_1014_);
v_res_1016_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1016_, 0, _res.v0);
}
lean_dec(v_a_1014_);
lean_dec_ref(v_a_1013_);
lean_dec(v_a_1012_);
lean_dec_ref(v_a_1011_);
lean_dec(v_a_1010_);
lean_dec_ref(v_a_1009_);
lean_dec(v_a_1008_);
lean_dec_ref(v_a_1007_);
lean_dec(v_a_1006_);
lean_dec(v_a_1005_);
return v_res_1016_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract_spec__0_spec__0(lean_object* v_msgData_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_, lean_object* v___y_1020_, lean_object* v___y_1021_){
_start:
{
lean_object* v___x_1023_; lean_object* v_env_1024_; uint8_t v___x_1025_; lean_object* v_env_1026_; lean_object* v___x_1027_; lean_object* v_toCold_1028_; lean_object* v_mctx_1029_; lean_object* v_lctx_1030_; lean_object* v_options_1031_; lean_object* v___x_1032_; lean_object* v___x_1033_; uint8_t v_tag_1034_; 
v___x_1023_ = lean_st_ref_get(v___y_1021_);
v_env_1024_ = lean_ctor_get(v___x_1023_, 0);
lean_inc_ref(v_env_1024_);
lean_dec(v___x_1023_);
v___x_1025_ = 0;
v_env_1026_ = l_Lean_Environment_setRecordingDeps(v_env_1024_, v___x_1025_);
v___x_1027_ = lean_st_ref_get(v___y_1019_);
v_toCold_1028_ = lean_ctor_get(v___y_1020_, 0);
v_mctx_1029_ = lean_ctor_get(v___x_1027_, 0);
lean_inc_ref(v_mctx_1029_);
lean_dec(v___x_1027_);
v_lctx_1030_ = lean_ctor_get(v___y_1018_, 2);
v_options_1031_ = lean_ctor_get(v_toCold_1028_, 2);
lean_inc_ref(v_options_1031_);
lean_inc_ref(v_lctx_1030_);
v___x_1032_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1032_, 0, v_env_1026_);
lean_ctor_set(v___x_1032_, 1, v_mctx_1029_);
lean_ctor_set(v___x_1032_, 2, v_lctx_1030_);
lean_ctor_set(v___x_1032_, 3, v_options_1031_);
v___x_1033_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1033_, 0, v___x_1032_);
lean_ctor_set(v___x_1033_, 1, v_msgData_1017_);
v_tag_1034_ = 0;
struct lean_results_1 _res = {v___x_1033_, v_tag_1034_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract_spec__0_spec__0___boxed(lean_object* v_msgData_1035_, lean_object* v___y_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_, lean_object* v___y_1040_){
_start:
{
lean_object* v_res_1041_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract_spec__0_spec__0(v_msgData_1035_, v___y_1036_, v___y_1037_, v___y_1038_, v___y_1039_);
v_res_1041_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1041_, 0, _res.v0);
}
lean_dec(v___y_1039_);
lean_dec_ref(v___y_1038_);
lean_dec(v___y_1037_);
lean_dec_ref(v___y_1036_);
return v_res_1041_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract_spec__0___redArg(lean_object* v_cls_1045_, lean_object* v_msg_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_, lean_object* v___y_1049_, lean_object* v___y_1050_){
_start:
{
lean_object* v_ref_1052_; lean_object* v___y_1053_; uint8_t v___y_1054_; lean_object* v___x_1055_; lean_object* v_traceState_1056_; lean_object* v_env_1057_; lean_object* v_nextMacroScope_1058_; lean_object* v_ngen_1059_; lean_object* v_auxDeclNGen_1060_; lean_object* v_cache_1061_; lean_object* v_recordedDeps_1062_; lean_object* v_messages_1063_; lean_object* v_infoState_1064_; lean_object* v_snapshotTasks_1065_; lean_object* v___x_1067_; uint8_t v_isShared_1068_; uint8_t v_isSharedCheck_1093_; 
v_ref_1052_ = lean_ctor_get(v___y_1049_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract_spec__0_spec__0(v_msg_1046_, v___y_1047_, v___y_1048_, v___y_1049_, v___y_1050_);
v___y_1053_ = _res.v0;
v___y_1054_ = _res.v1;
}
v___x_1055_ = lean_st_ref_take(v___y_1050_);
v_traceState_1056_ = lean_ctor_get(v___x_1055_, 4);
v_env_1057_ = lean_ctor_get(v___x_1055_, 0);
v_nextMacroScope_1058_ = lean_ctor_get(v___x_1055_, 1);
v_ngen_1059_ = lean_ctor_get(v___x_1055_, 2);
v_auxDeclNGen_1060_ = lean_ctor_get(v___x_1055_, 3);
v_cache_1061_ = lean_ctor_get(v___x_1055_, 5);
v_recordedDeps_1062_ = lean_ctor_get(v___x_1055_, 6);
v_messages_1063_ = lean_ctor_get(v___x_1055_, 7);
v_infoState_1064_ = lean_ctor_get(v___x_1055_, 8);
v_snapshotTasks_1065_ = lean_ctor_get(v___x_1055_, 9);
v_isSharedCheck_1093_ = !lean_is_exclusive(v___x_1055_);
if (v_isSharedCheck_1093_ == 0)
{
v___x_1067_ = v___x_1055_;
v_isShared_1068_ = v_isSharedCheck_1093_;
goto v_resetjp_1066_;
}
else
{
lean_inc(v_snapshotTasks_1065_);
lean_inc(v_infoState_1064_);
lean_inc(v_messages_1063_);
lean_inc(v_recordedDeps_1062_);
lean_inc(v_cache_1061_);
lean_inc(v_traceState_1056_);
lean_inc(v_auxDeclNGen_1060_);
lean_inc(v_ngen_1059_);
lean_inc(v_nextMacroScope_1058_);
lean_inc(v_env_1057_);
lean_dec(v___x_1055_);
v___x_1067_ = lean_box(0);
v_isShared_1068_ = v_isSharedCheck_1093_;
goto v_resetjp_1066_;
}
v_resetjp_1066_:
{
uint64_t v_tid_1069_; lean_object* v_traces_1070_; lean_object* v___x_1072_; uint8_t v_isShared_1073_; uint8_t v_isSharedCheck_1092_; 
v_tid_1069_ = lean_ctor_get_uint64(v_traceState_1056_, sizeof(void*)*1);
v_traces_1070_ = lean_ctor_get(v_traceState_1056_, 0);
v_isSharedCheck_1092_ = !lean_is_exclusive(v_traceState_1056_);
if (v_isSharedCheck_1092_ == 0)
{
v___x_1072_ = v_traceState_1056_;
v_isShared_1073_ = v_isSharedCheck_1092_;
goto v_resetjp_1071_;
}
else
{
lean_inc(v_traces_1070_);
lean_dec(v_traceState_1056_);
v___x_1072_ = lean_box(0);
v_isShared_1073_ = v_isSharedCheck_1092_;
goto v_resetjp_1071_;
}
v_resetjp_1071_:
{
lean_object* v___x_1074_; lean_object* v___x_1075_; double v___x_1076_; uint8_t v___x_1077_; lean_object* v___x_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; lean_object* v___x_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; lean_object* v___x_1085_; 
v___x_1074_ = lean_box(0);
v___x_1075_ = lean_box(0);
v___x_1076_ = lean_float_of_bits(0ULL);
v___x_1077_ = 0;
v___x_1078_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract_spec__0___redArg___closed__0));
v___x_1079_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1079_, 0, v_cls_1045_);
lean_ctor_set(v___x_1079_, 1, v___x_1075_);
lean_ctor_set(v___x_1079_, 2, v___x_1078_);
lean_ctor_set_float(v___x_1079_, sizeof(void*)*3, v___x_1076_);
lean_ctor_set_float(v___x_1079_, sizeof(void*)*3 + 8, v___x_1076_);
lean_ctor_set_uint8(v___x_1079_, sizeof(void*)*3 + 16, v___x_1077_);
v___x_1080_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract_spec__0___redArg___closed__1));
v___x_1081_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1081_, 0, v___x_1079_);
lean_ctor_set(v___x_1081_, 1, v___y_1053_);
lean_ctor_set(v___x_1081_, 2, v___x_1080_);
lean_inc(v_ref_1052_);
v___x_1082_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1082_, 0, v_ref_1052_);
lean_ctor_set(v___x_1082_, 1, v___x_1081_);
v___x_1083_ = l_Lean_PersistentArray_push___redArg(v_traces_1070_, v___x_1082_);
if (v_isShared_1073_ == 0)
{
lean_ctor_set(v___x_1072_, 0, v___x_1083_);
v___x_1085_ = v___x_1072_;
goto v_reusejp_1084_;
}
else
{
lean_object* v_reuseFailAlloc_1091_; 
v_reuseFailAlloc_1091_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1091_, 0, v___x_1083_);
lean_ctor_set_uint64(v_reuseFailAlloc_1091_, sizeof(void*)*1, v_tid_1069_);
v___x_1085_ = v_reuseFailAlloc_1091_;
goto v_reusejp_1084_;
}
v_reusejp_1084_:
{
lean_object* v___x_1087_; 
if (v_isShared_1068_ == 0)
{
lean_ctor_set(v___x_1067_, 4, v___x_1085_);
v___x_1087_ = v___x_1067_;
goto v_reusejp_1086_;
}
else
{
lean_object* v_reuseFailAlloc_1090_; 
v_reuseFailAlloc_1090_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1090_, 0, v_env_1057_);
lean_ctor_set(v_reuseFailAlloc_1090_, 1, v_nextMacroScope_1058_);
lean_ctor_set(v_reuseFailAlloc_1090_, 2, v_ngen_1059_);
lean_ctor_set(v_reuseFailAlloc_1090_, 3, v_auxDeclNGen_1060_);
lean_ctor_set(v_reuseFailAlloc_1090_, 4, v___x_1085_);
lean_ctor_set(v_reuseFailAlloc_1090_, 5, v_cache_1061_);
lean_ctor_set(v_reuseFailAlloc_1090_, 6, v_recordedDeps_1062_);
lean_ctor_set(v_reuseFailAlloc_1090_, 7, v_messages_1063_);
lean_ctor_set(v_reuseFailAlloc_1090_, 8, v_infoState_1064_);
lean_ctor_set(v_reuseFailAlloc_1090_, 9, v_snapshotTasks_1065_);
v___x_1087_ = v_reuseFailAlloc_1090_;
goto v_reusejp_1086_;
}
v_reusejp_1086_:
{
lean_object* v___x_1088_; uint8_t v_tag_1089_; 
v___x_1088_ = lean_st_ref_put(v___y_1050_, v___x_1087_);
v_tag_1089_ = 0;
struct lean_results_1 _res = {v___x_1074_, v_tag_1089_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract_spec__0___redArg___boxed(lean_object* v_cls_1094_, lean_object* v_msg_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_){
_start:
{
lean_object* v_res_1101_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract_spec__0___redArg(v_cls_1094_, v_msg_1095_, v___y_1096_, v___y_1097_, v___y_1098_, v___y_1099_);
v_res_1101_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1101_, 0, _res.v0);
}
lean_dec(v___y_1099_);
lean_dec_ref(v___y_1098_);
lean_dec(v___y_1097_);
lean_dec_ref(v___y_1096_);
return v_res_1101_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__6(void){
_start:
{
lean_object* v___x_1112_; lean_object* v___x_1113_; lean_object* v___x_1114_; 
v___x_1112_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__3));
v___x_1113_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__5));
v___x_1114_ = l_Lean_Name_append(v___x_1113_, v___x_1112_);
return v___x_1114_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__8(void){
_start:
{
lean_object* v___x_1116_; lean_object* v___x_1117_; 
v___x_1116_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__7));
v___x_1117_ = l_Lean_stringToMessageData(v___x_1116_);
return v___x_1117_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__10(void){
_start:
{
lean_object* v___x_1119_; lean_object* v___x_1120_; 
v___x_1119_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__9));
v___x_1120_ = l_Lean_stringToMessageData(v___x_1119_);
return v___x_1120_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__12(void){
_start:
{
lean_object* v___x_1122_; lean_object* v___x_1123_; 
v___x_1122_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__11));
v___x_1123_ = l_Lean_stringToMessageData(v___x_1122_);
return v___x_1123_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract(lean_object* v_lhs_u2080_1124_, lean_object* v_rhs_u2080_1125_, lean_object* v_a_1126_, lean_object* v_a_1127_, lean_object* v_a_1128_, lean_object* v_a_1129_, lean_object* v_a_1130_, lean_object* v_a_1131_, lean_object* v_a_1132_, lean_object* v_a_1133_, lean_object* v_a_1134_, lean_object* v_a_1135_){
_start:
{
lean_object* v___y_1137_; uint8_t v___y_1138_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_abstractGroundMismatches_x3f(v_lhs_u2080_1124_, v_rhs_u2080_1125_, v_a_1126_, v_a_1127_, v_a_1128_, v_a_1129_, v_a_1130_, v_a_1131_, v_a_1132_, v_a_1133_, v_a_1134_, v_a_1135_);
v___y_1137_ = _res.v0;
v___y_1138_ = _res.v1;
}
if (v___y_1138_ == 0)
{
if (lean_obj_tag(v___y_1137_) == 1)
{
lean_object* v_val_1139_; lean_object* v___x_1141_; uint8_t v_isShared_1142_; uint8_t v_isSharedCheck_1204_; 
v_val_1139_ = lean_ctor_get(v___y_1137_, 0);
v_isSharedCheck_1204_ = !lean_is_exclusive(v___y_1137_);
if (v_isSharedCheck_1204_ == 0)
{
v___x_1141_ = v___y_1137_;
v_isShared_1142_ = v_isSharedCheck_1204_;
goto v_resetjp_1140_;
}
else
{
lean_inc(v_val_1139_);
lean_dec(v___y_1137_);
v___x_1141_ = lean_box(0);
v_isShared_1142_ = v_isSharedCheck_1204_;
goto v_resetjp_1140_;
}
v_resetjp_1140_:
{
lean_object* v_fst_1143_; lean_object* v_snd_1144_; lean_object* v___x_1146_; uint8_t v_isShared_1147_; uint8_t v_isSharedCheck_1203_; 
v_fst_1143_ = lean_ctor_get(v_val_1139_, 0);
v_snd_1144_ = lean_ctor_get(v_val_1139_, 1);
v_isSharedCheck_1203_ = !lean_is_exclusive(v_val_1139_);
if (v_isSharedCheck_1203_ == 0)
{
v___x_1146_ = v_val_1139_;
v_isShared_1147_ = v_isSharedCheck_1203_;
goto v_resetjp_1145_;
}
else
{
lean_inc(v_snd_1144_);
lean_inc(v_fst_1143_);
lean_dec(v_val_1139_);
v___x_1146_ = lean_box(0);
v_isShared_1147_ = v_isSharedCheck_1203_;
goto v_resetjp_1145_;
}
v_resetjp_1145_:
{
lean_object* v___y_1149_; lean_object* v___y_1150_; lean_object* v___y_1151_; lean_object* v___y_1152_; lean_object* v___y_1153_; lean_object* v___y_1154_; lean_object* v___y_1155_; lean_object* v___y_1156_; lean_object* v___y_1157_; lean_object* v___y_1158_; lean_object* v_toCold_1182_; lean_object* v_options_1183_; uint8_t v_hasTrace_1184_; 
v_toCold_1182_ = lean_ctor_get(v_a_1134_, 0);
v_options_1183_ = lean_ctor_get(v_toCold_1182_, 2);
v_hasTrace_1184_ = lean_ctor_get_uint8(v_options_1183_, sizeof(void*)*1);
if (v_hasTrace_1184_ == 0)
{
lean_del_object(v___x_1146_);
v___y_1149_ = v_a_1126_;
v___y_1150_ = v_a_1127_;
v___y_1151_ = v_a_1128_;
v___y_1152_ = v_a_1129_;
v___y_1153_ = v_a_1130_;
v___y_1154_ = v_a_1131_;
v___y_1155_ = v_a_1132_;
v___y_1156_ = v_a_1133_;
v___y_1157_ = v_a_1134_;
v___y_1158_ = v_a_1135_;
goto v___jp_1148_;
}
else
{
lean_object* v_inheritedTraceOptions_1185_; lean_object* v___x_1186_; lean_object* v___x_1187_; uint8_t v___x_1188_; 
v_inheritedTraceOptions_1185_ = lean_ctor_get(v_toCold_1182_, 11);
v___x_1186_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__3));
v___x_1187_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__6, &l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__6_once, _init_l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__6);
v___x_1188_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1185_, v_options_1183_, v___x_1187_);
if (v___x_1188_ == 0)
{
lean_del_object(v___x_1146_);
v___y_1149_ = v_a_1126_;
v___y_1150_ = v_a_1127_;
v___y_1151_ = v_a_1128_;
v___y_1152_ = v_a_1129_;
v___y_1153_ = v_a_1130_;
v___y_1154_ = v_a_1131_;
v___y_1155_ = v_a_1132_;
v___y_1156_ = v_a_1133_;
v___y_1157_ = v_a_1134_;
v___y_1158_ = v_a_1135_;
goto v___jp_1148_;
}
else
{
lean_object* v___x_1189_; lean_object* v___x_1190_; lean_object* v___x_1192_; 
v___x_1189_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__8, &l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__8_once, _init_l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__8);
lean_inc(v_fst_1143_);
v___x_1190_ = l_Lean_MessageData_ofExpr(v_fst_1143_);
if (v_isShared_1147_ == 0)
{
lean_ctor_set_tag(v___x_1146_, 8);
lean_ctor_set(v___x_1146_, 1, v___x_1190_);
lean_ctor_set(v___x_1146_, 0, v___x_1189_);
v___x_1192_ = v___x_1146_;
goto v_reusejp_1191_;
}
else
{
lean_object* v_reuseFailAlloc_1202_; 
v_reuseFailAlloc_1202_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1202_, 0, v___x_1189_);
lean_ctor_set(v_reuseFailAlloc_1202_, 1, v___x_1190_);
v___x_1192_ = v_reuseFailAlloc_1202_;
goto v_reusejp_1191_;
}
v_reusejp_1191_:
{
lean_object* v___x_1193_; lean_object* v___x_1194_; lean_object* v___x_1195_; lean_object* v___x_1196_; lean_object* v___x_1197_; lean_object* v___x_1198_; lean_object* v___y_1199_; uint8_t v___y_1200_; 
v___x_1193_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__10, &l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__10_once, _init_l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__10);
v___x_1194_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1194_, 0, v___x_1192_);
lean_ctor_set(v___x_1194_, 1, v___x_1193_);
lean_inc(v_snd_1144_);
v___x_1195_ = l_Lean_MessageData_ofExpr(v_snd_1144_);
v___x_1196_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1196_, 0, v___x_1194_);
lean_ctor_set(v___x_1196_, 1, v___x_1195_);
v___x_1197_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__12, &l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__12_once, _init_l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__12);
v___x_1198_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1198_, 0, v___x_1196_);
lean_ctor_set(v___x_1198_, 1, v___x_1197_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract_spec__0___redArg(v___x_1186_, v___x_1198_, v_a_1132_, v_a_1133_, v_a_1134_, v_a_1135_);
v___y_1199_ = _res.v0;
v___y_1200_ = _res.v1;
}
if (v___y_1200_ == 0)
{
lean_dec(v___y_1199_);
v___y_1149_ = v_a_1126_;
v___y_1150_ = v_a_1127_;
v___y_1151_ = v_a_1128_;
v___y_1152_ = v_a_1129_;
v___y_1153_ = v_a_1130_;
v___y_1154_ = v_a_1131_;
v___y_1155_ = v_a_1132_;
v___y_1156_ = v_a_1133_;
v___y_1157_ = v_a_1134_;
v___y_1158_ = v_a_1135_;
goto v___jp_1148_;
}
else
{
uint8_t v_tag_1201_; 
lean_dec(v_snd_1144_);
lean_dec(v_fst_1143_);
lean_del_object(v___x_1141_);
v_tag_1201_ = 1;
struct lean_results_1 _res = {v___y_1199_, v_tag_1201_};
return _res;
}
}
}
}
v___jp_1148_:
{
lean_object* v___y_1159_; uint8_t v___y_1160_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_ensureInternalized(v_fst_1143_, v___y_1149_, v___y_1150_, v___y_1151_, v___y_1152_, v___y_1153_, v___y_1154_, v___y_1155_, v___y_1156_, v___y_1157_, v___y_1158_);
v___y_1159_ = _res.v0;
v___y_1160_ = _res.v1;
}
if (v___y_1160_ == 0)
{
lean_object* v___y_1161_; uint8_t v___y_1162_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_ensureInternalized(v_snd_1144_, v___y_1149_, v___y_1150_, v___y_1151_, v___y_1152_, v___y_1153_, v___y_1154_, v___y_1155_, v___y_1156_, v___y_1157_, v___y_1158_);
v___y_1161_ = _res.v0;
v___y_1162_ = _res.v1;
}
if (v___y_1162_ == 0)
{
lean_object* v___x_1163_; 
v___x_1163_ = lean_grind_process_to_do(v___y_1149_, v___y_1150_, v___y_1151_, v___y_1152_, v___y_1153_, v___y_1154_, v___y_1155_, v___y_1156_, v___y_1157_, v___y_1158_);
if (lean_ptr_tag(v___x_1163_) == 0)
{
lean_object* v___y_1164_; uint8_t v___y_1165_; 
lean_dec_ref_known(v___x_1163_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqv___redArg(v___y_1159_, v___y_1161_, v___y_1149_);
v___y_1164_ = _res.v0;
v___y_1165_ = _res.v1;
}
if (v___y_1165_ == 0)
{
uint8_t v___x_1166_; 
v___x_1166_ = lean_unbox(v___y_1164_);
lean_dec(v___y_1164_);
if (v___x_1166_ == 0)
{
lean_object* v___x_1167_; uint8_t v_tag_1168_; 
lean_dec(v___y_1161_);
lean_dec(v___y_1159_);
lean_del_object(v___x_1141_);
v___x_1167_ = lean_box(0);
v_tag_1168_ = 0;
struct lean_results_1 _res = {v___x_1167_, v_tag_1168_};
return _res;
}
else
{
lean_object* v___x_1169_; 
v___x_1169_ = lean_grind_mk_eq_proof(v___y_1159_, v___y_1161_, v___y_1149_, v___y_1150_, v___y_1151_, v___y_1152_, v___y_1153_, v___y_1154_, v___y_1155_, v___y_1156_, v___y_1157_, v___y_1158_);
if (lean_ptr_tag(v___x_1169_) == 0)
{
lean_object* v_a_1170_; lean_object* v___x_1172_; 
v_a_1170_ = lean_ctor_get(v___x_1169_, 0);
lean_inc(v_a_1170_);
lean_dec_ref_known(v___x_1169_, 1);
if (v_isShared_1142_ == 0)
{
lean_ctor_set(v___x_1141_, 0, v_a_1170_);
v___x_1172_ = v___x_1141_;
goto v_reusejp_1171_;
}
else
{
lean_object* v_reuseFailAlloc_1174_; 
v_reuseFailAlloc_1174_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1174_, 0, v_a_1170_);
v___x_1172_ = v_reuseFailAlloc_1174_;
goto v_reusejp_1171_;
}
v_reusejp_1171_:
{
uint8_t v_tag_1173_; 
v_tag_1173_ = 0;
struct lean_results_1 _res = {v___x_1172_, v_tag_1173_};
return _res;
}
}
else
{
lean_object* v_a_1175_; uint8_t v_tag_1176_; 
lean_del_object(v___x_1141_);
v_a_1175_ = lean_ctor_get(v___x_1169_, 0);
lean_inc(v_a_1175_);
lean_dec_ref_known(v___x_1169_, 1);
v_tag_1176_ = 1;
struct lean_results_1 _res = {v_a_1175_, v_tag_1176_};
return _res;
}
}
}
else
{
uint8_t v_tag_1177_; 
lean_dec(v___y_1161_);
lean_dec(v___y_1159_);
lean_del_object(v___x_1141_);
v_tag_1177_ = 1;
struct lean_results_1 _res = {v___y_1164_, v_tag_1177_};
return _res;
}
}
else
{
lean_object* v_a_1178_; uint8_t v_tag_1179_; 
lean_dec(v___y_1161_);
lean_dec(v___y_1159_);
lean_del_object(v___x_1141_);
v_a_1178_ = lean_ctor_get(v___x_1163_, 0);
lean_inc(v_a_1178_);
lean_dec_ref_known(v___x_1163_, 1);
v_tag_1179_ = 1;
struct lean_results_1 _res = {v_a_1178_, v_tag_1179_};
return _res;
}
}
else
{
uint8_t v_tag_1180_; 
lean_dec(v___y_1159_);
lean_del_object(v___x_1141_);
v_tag_1180_ = 1;
struct lean_results_1 _res = {v___y_1161_, v_tag_1180_};
return _res;
}
}
else
{
uint8_t v_tag_1181_; 
lean_dec(v_snd_1144_);
lean_del_object(v___x_1141_);
v_tag_1181_ = 1;
struct lean_results_1 _res = {v___y_1159_, v_tag_1181_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_1205_; uint8_t v_tag_1206_; 
lean_dec(v___y_1137_);
v___x_1205_ = lean_box(0);
v_tag_1206_ = 0;
struct lean_results_1 _res = {v___x_1205_, v_tag_1206_};
return _res;
}
}
else
{
uint8_t v_tag_1207_; 
v_tag_1207_ = 1;
struct lean_results_1 _res = {v___y_1137_, v_tag_1207_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___boxed(lean_object* v_lhs_u2080_1208_, lean_object* v_rhs_u2080_1209_, lean_object* v_a_1210_, lean_object* v_a_1211_, lean_object* v_a_1212_, lean_object* v_a_1213_, lean_object* v_a_1214_, lean_object* v_a_1215_, lean_object* v_a_1216_, lean_object* v_a_1217_, lean_object* v_a_1218_, lean_object* v_a_1219_, lean_object* v_a_1220_){
_start:
{
lean_object* v_res_1221_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract(v_lhs_u2080_1208_, v_rhs_u2080_1209_, v_a_1210_, v_a_1211_, v_a_1212_, v_a_1213_, v_a_1214_, v_a_1215_, v_a_1216_, v_a_1217_, v_a_1218_, v_a_1219_);
v_res_1221_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1221_, 0, _res.v0);
}
lean_dec(v_a_1219_);
lean_dec_ref(v_a_1218_);
lean_dec(v_a_1217_);
lean_dec_ref(v_a_1216_);
lean_dec(v_a_1215_);
lean_dec_ref(v_a_1214_);
lean_dec(v_a_1213_);
lean_dec_ref(v_a_1212_);
lean_dec(v_a_1211_);
lean_dec(v_a_1210_);
return v_res_1221_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract_spec__0(lean_object* v_cls_1222_, lean_object* v_msg_1223_, lean_object* v___y_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_, lean_object* v___y_1228_, lean_object* v___y_1229_, lean_object* v___y_1230_, lean_object* v___y_1231_, lean_object* v___y_1232_, lean_object* v___y_1233_){
_start:
{
return l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract_spec__0___redArg(v_cls_1222_, v_msg_1223_, v___y_1230_, v___y_1231_, v___y_1232_, v___y_1233_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract_spec__0___boxed(lean_object* v_cls_1237_, lean_object* v_msg_1238_, lean_object* v___y_1239_, lean_object* v___y_1240_, lean_object* v___y_1241_, lean_object* v___y_1242_, lean_object* v___y_1243_, lean_object* v___y_1244_, lean_object* v___y_1245_, lean_object* v___y_1246_, lean_object* v___y_1247_, lean_object* v___y_1248_, lean_object* v___y_1249_){
_start:
{
lean_object* v_res_1250_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract_spec__0(v_cls_1237_, v_msg_1238_, v___y_1239_, v___y_1240_, v___y_1241_, v___y_1242_, v___y_1243_, v___y_1244_, v___y_1245_, v___y_1246_, v___y_1247_, v___y_1248_);
v_res_1250_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1250_, 0, _res.v0);
}
lean_dec(v___y_1248_);
lean_dec_ref(v___y_1247_);
lean_dec(v___y_1246_);
lean_dec_ref(v___y_1245_);
lean_dec(v___y_1244_);
lean_dec_ref(v___y_1243_);
lean_dec(v___y_1242_);
lean_dec_ref(v___y_1241_);
lean_dec(v___y_1240_);
lean_dec(v___y_1239_);
return v_res_1250_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_proveEq_x3f___lam__0(lean_object* v_lhs_1251_, lean_object* v_rhs_1252_, uint8_t v_abstract_1253_, lean_object* v___y_1254_, lean_object* v___y_1255_, lean_object* v___y_1256_, lean_object* v___y_1257_, lean_object* v___y_1258_, lean_object* v___y_1259_, lean_object* v___y_1260_, lean_object* v___y_1261_, lean_object* v___y_1262_, lean_object* v___y_1263_){
_start:
{
lean_object* v___y_1265_; uint8_t v___y_1266_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_ensureInternalized(v_lhs_1251_, v___y_1254_, v___y_1255_, v___y_1256_, v___y_1257_, v___y_1258_, v___y_1259_, v___y_1260_, v___y_1261_, v___y_1262_, v___y_1263_);
v___y_1265_ = _res.v0;
v___y_1266_ = _res.v1;
}
if (v___y_1266_ == 0)
{
lean_object* v___y_1267_; uint8_t v___y_1268_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_ensureInternalized(v_rhs_1252_, v___y_1254_, v___y_1255_, v___y_1256_, v___y_1257_, v___y_1258_, v___y_1259_, v___y_1260_, v___y_1261_, v___y_1262_, v___y_1263_);
v___y_1267_ = _res.v0;
v___y_1268_ = _res.v1;
}
if (v___y_1268_ == 0)
{
lean_object* v___x_1269_; 
v___x_1269_ = lean_grind_process_to_do(v___y_1254_, v___y_1255_, v___y_1256_, v___y_1257_, v___y_1258_, v___y_1259_, v___y_1260_, v___y_1261_, v___y_1262_, v___y_1263_);
if (lean_ptr_tag(v___x_1269_) == 0)
{
lean_object* v___y_1270_; uint8_t v___y_1271_; 
lean_dec_ref_known(v___x_1269_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqv___redArg(v___y_1265_, v___y_1267_, v___y_1254_);
v___y_1270_ = _res.v0;
v___y_1271_ = _res.v1;
}
if (v___y_1271_ == 0)
{
uint8_t v___x_1272_; 
v___x_1272_ = lean_unbox(v___y_1270_);
lean_dec(v___y_1270_);
if (v___x_1272_ == 0)
{
if (v_abstract_1253_ == 0)
{
lean_object* v___x_1273_; uint8_t v_tag_1274_; 
lean_dec(v___y_1267_);
lean_dec(v___y_1265_);
v___x_1273_ = lean_box(0);
v_tag_1274_ = 0;
struct lean_results_1 _res = {v___x_1273_, v_tag_1274_};
return _res;
}
else
{
return l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract(v___y_1265_, v___y_1267_, v___y_1254_, v___y_1255_, v___y_1256_, v___y_1257_, v___y_1258_, v___y_1259_, v___y_1260_, v___y_1261_, v___y_1262_, v___y_1263_);
}
}
else
{
lean_object* v___x_1277_; 
v___x_1277_ = lean_grind_mk_eq_proof(v___y_1265_, v___y_1267_, v___y_1254_, v___y_1255_, v___y_1256_, v___y_1257_, v___y_1258_, v___y_1259_, v___y_1260_, v___y_1261_, v___y_1262_, v___y_1263_);
if (lean_ptr_tag(v___x_1277_) == 0)
{
lean_object* v_a_1278_; lean_object* v___x_1280_; uint8_t v_isShared_1281_; uint8_t v_isSharedCheck_1286_; 
v_a_1278_ = lean_ctor_get(v___x_1277_, 0);
v_isSharedCheck_1286_ = !lean_is_exclusive(v___x_1277_);
if (v_isSharedCheck_1286_ == 0)
{
v___x_1280_ = v___x_1277_;
v_isShared_1281_ = v_isSharedCheck_1286_;
goto v_resetjp_1279_;
}
else
{
lean_inc(v_a_1278_);
lean_dec(v___x_1277_);
v___x_1280_ = lean_box(0);
v_isShared_1281_ = v_isSharedCheck_1286_;
goto v_resetjp_1279_;
}
v_resetjp_1279_:
{
lean_object* v___x_1283_; 
if (v_isShared_1281_ == 0)
{
lean_ctor_set_tag(v___x_1280_, 1);
v___x_1283_ = v___x_1280_;
goto v_reusejp_1282_;
}
else
{
lean_object* v_reuseFailAlloc_1285_; 
v_reuseFailAlloc_1285_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1285_, 0, v_a_1278_);
v___x_1283_ = v_reuseFailAlloc_1285_;
goto v_reusejp_1282_;
}
v_reusejp_1282_:
{
uint8_t v_tag_1284_; 
v_tag_1284_ = 0;
struct lean_results_1 _res = {v___x_1283_, v_tag_1284_};
return _res;
}
}
}
else
{
lean_object* v_a_1287_; uint8_t v_tag_1288_; 
v_a_1287_ = lean_ctor_get(v___x_1277_, 0);
lean_inc(v_a_1287_);
lean_dec_ref_known(v___x_1277_, 1);
v_tag_1288_ = 1;
struct lean_results_1 _res = {v_a_1287_, v_tag_1288_};
return _res;
}
}
}
else
{
uint8_t v_tag_1289_; 
lean_dec(v___y_1267_);
lean_dec(v___y_1265_);
v_tag_1289_ = 1;
struct lean_results_1 _res = {v___y_1270_, v_tag_1289_};
return _res;
}
}
else
{
lean_object* v_a_1290_; uint8_t v_tag_1291_; 
lean_dec(v___y_1267_);
lean_dec(v___y_1265_);
v_a_1290_ = lean_ctor_get(v___x_1269_, 0);
lean_inc(v_a_1290_);
lean_dec_ref_known(v___x_1269_, 1);
v_tag_1291_ = 1;
struct lean_results_1 _res = {v_a_1290_, v_tag_1291_};
return _res;
}
}
else
{
uint8_t v_tag_1292_; 
lean_dec(v___y_1265_);
v_tag_1292_ = 1;
struct lean_results_1 _res = {v___y_1267_, v_tag_1292_};
return _res;
}
}
else
{
uint8_t v_tag_1293_; 
lean_dec_ref(v_rhs_1252_);
v_tag_1293_ = 1;
struct lean_results_1 _res = {v___y_1265_, v_tag_1293_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_proveEq_x3f___lam__0___boxed(lean_object* v_lhs_1294_, lean_object* v_rhs_1295_, lean_object* v_abstract_1296_, lean_object* v___y_1297_, lean_object* v___y_1298_, lean_object* v___y_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_, lean_object* v___y_1305_, lean_object* v___y_1306_, lean_object* v___y_1307_){
_start:
{
uint8_t v_abstract_boxed_1308_; lean_object* v_res_1309_; 
v_abstract_boxed_1308_ = lean_unbox(v_abstract_1296_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_proveEq_x3f___lam__0(v_lhs_1294_, v_rhs_1295_, v_abstract_boxed_1308_, v___y_1297_, v___y_1298_, v___y_1299_, v___y_1300_, v___y_1301_, v___y_1302_, v___y_1303_, v___y_1304_, v___y_1305_, v___y_1306_);
v_res_1309_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1309_, 0, _res.v0);
}
lean_dec(v___y_1306_);
lean_dec_ref(v___y_1305_);
lean_dec(v___y_1304_);
lean_dec_ref(v___y_1303_);
lean_dec(v___y_1302_);
lean_dec_ref(v___y_1301_);
lean_dec(v___y_1300_);
lean_dec_ref(v___y_1299_);
lean_dec(v___y_1298_);
lean_dec(v___y_1297_);
return v_res_1309_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_proveEq_x3f___closed__1(void){
_start:
{
lean_object* v___x_1311_; lean_object* v___x_1312_; 
v___x_1311_ = ((lean_object*)(l_Lean_Meta_Grind_proveEq_x3f___closed__0));
v___x_1312_ = l_Lean_stringToMessageData(v___x_1311_);
return v___x_1312_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_proveEq_x3f(lean_object* v_lhs_1313_, lean_object* v_rhs_1314_, uint8_t v_abstract_1315_, lean_object* v_a_1316_, lean_object* v_a_1317_, lean_object* v_a_1318_, lean_object* v_a_1319_, lean_object* v_a_1320_, lean_object* v_a_1321_, lean_object* v_a_1322_, lean_object* v_a_1323_, lean_object* v_a_1324_, lean_object* v_a_1325_){
_start:
{
lean_object* v_toCold_1327_; lean_object* v_options_1328_; lean_object* v_inheritedTraceOptions_1329_; uint8_t v_hasTrace_1330_; lean_object* v___x_1331_; lean_object* v___f_1332_; lean_object* v___y_1334_; lean_object* v___y_1335_; lean_object* v___y_1336_; lean_object* v___y_1337_; lean_object* v___y_1338_; lean_object* v___y_1339_; lean_object* v___y_1340_; lean_object* v___y_1341_; lean_object* v___y_1342_; lean_object* v___y_1343_; 
v_toCold_1327_ = lean_ctor_get(v_a_1324_, 0);
v_options_1328_ = lean_ctor_get(v_toCold_1327_, 2);
v_inheritedTraceOptions_1329_ = lean_ctor_get(v_toCold_1327_, 11);
v_hasTrace_1330_ = lean_ctor_get_uint8(v_options_1328_, sizeof(void*)*1);
v___x_1331_ = lean_box(v_abstract_1315_);
lean_inc_ref(v_rhs_1314_);
lean_inc_ref(v_lhs_1313_);
v___f_1332_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_proveEq_x3f___lam__0___boxed), 14, 3);
lean_closure_set(v___f_1332_, 0, v_lhs_1313_);
lean_closure_set(v___f_1332_, 1, v_rhs_1314_);
lean_closure_set(v___f_1332_, 2, v___x_1331_);
if (v_hasTrace_1330_ == 0)
{
v___y_1334_ = v_a_1316_;
v___y_1335_ = v_a_1317_;
v___y_1336_ = v_a_1318_;
v___y_1337_ = v_a_1319_;
v___y_1338_ = v_a_1320_;
v___y_1339_ = v_a_1321_;
v___y_1340_ = v_a_1322_;
v___y_1341_ = v_a_1323_;
v___y_1342_ = v_a_1324_;
v___y_1343_ = v_a_1325_;
goto v___jp_1333_;
}
else
{
lean_object* v_cls_1383_; lean_object* v___x_1384_; uint8_t v___x_1385_; 
v_cls_1383_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__3));
v___x_1384_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__6, &l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__6_once, _init_l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__6);
v___x_1385_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1329_, v_options_1328_, v___x_1384_);
if (v___x_1385_ == 0)
{
v___y_1334_ = v_a_1316_;
v___y_1335_ = v_a_1317_;
v___y_1336_ = v_a_1318_;
v___y_1337_ = v_a_1319_;
v___y_1338_ = v_a_1320_;
v___y_1339_ = v_a_1321_;
v___y_1340_ = v_a_1322_;
v___y_1341_ = v_a_1323_;
v___y_1342_ = v_a_1324_;
v___y_1343_ = v_a_1325_;
goto v___jp_1333_;
}
else
{
lean_object* v___x_1386_; lean_object* v___x_1387_; lean_object* v___x_1388_; lean_object* v___x_1389_; lean_object* v___x_1390_; lean_object* v___x_1391_; lean_object* v___x_1392_; lean_object* v___x_1393_; lean_object* v___x_1394_; lean_object* v___y_1395_; uint8_t v___y_1396_; 
v___x_1386_ = lean_obj_once(&l_Lean_Meta_Grind_proveEq_x3f___closed__1, &l_Lean_Meta_Grind_proveEq_x3f___closed__1_once, _init_l_Lean_Meta_Grind_proveEq_x3f___closed__1);
lean_inc_ref(v_lhs_1313_);
v___x_1387_ = l_Lean_MessageData_ofExpr(v_lhs_1313_);
v___x_1388_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1388_, 0, v___x_1386_);
lean_ctor_set(v___x_1388_, 1, v___x_1387_);
v___x_1389_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__10, &l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__10_once, _init_l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__10);
v___x_1390_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1390_, 0, v___x_1388_);
lean_ctor_set(v___x_1390_, 1, v___x_1389_);
lean_inc_ref(v_rhs_1314_);
v___x_1391_ = l_Lean_MessageData_ofExpr(v_rhs_1314_);
v___x_1392_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1392_, 0, v___x_1390_);
lean_ctor_set(v___x_1392_, 1, v___x_1391_);
v___x_1393_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__12, &l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__12_once, _init_l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___closed__12);
v___x_1394_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1394_, 0, v___x_1392_);
lean_ctor_set(v___x_1394_, 1, v___x_1393_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract_spec__0___redArg(v_cls_1383_, v___x_1394_, v_a_1322_, v_a_1323_, v_a_1324_, v_a_1325_);
v___y_1395_ = _res.v0;
v___y_1396_ = _res.v1;
}
if (v___y_1396_ == 0)
{
lean_dec(v___y_1395_);
v___y_1334_ = v_a_1316_;
v___y_1335_ = v_a_1317_;
v___y_1336_ = v_a_1318_;
v___y_1337_ = v_a_1319_;
v___y_1338_ = v_a_1320_;
v___y_1339_ = v_a_1321_;
v___y_1340_ = v_a_1322_;
v___y_1341_ = v_a_1323_;
v___y_1342_ = v_a_1324_;
v___y_1343_ = v_a_1325_;
goto v___jp_1333_;
}
else
{
uint8_t v_tag_1397_; 
lean_dec_ref(v___f_1332_);
lean_dec_ref(v_rhs_1314_);
lean_dec_ref(v_lhs_1313_);
v_tag_1397_ = 1;
struct lean_results_1 _res = {v___y_1395_, v_tag_1397_};
return _res;
}
}
}
v___jp_1333_:
{
lean_object* v___y_1344_; uint8_t v___y_1345_; 
lean_inc_ref(v_rhs_1314_);
lean_inc_ref(v_lhs_1313_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_hasSameType(v_lhs_1313_, v_rhs_1314_, v___y_1340_, v___y_1341_, v___y_1342_, v___y_1343_);
v___y_1344_ = _res.v0;
v___y_1345_ = _res.v1;
}
if (v___y_1345_ == 0)
{
uint8_t v___x_1346_; 
v___x_1346_ = lean_unbox(v___y_1344_);
lean_dec(v___y_1344_);
if (v___x_1346_ == 0)
{
lean_object* v___x_1347_; uint8_t v_tag_1348_; 
lean_dec_ref(v___f_1332_);
lean_dec_ref(v_rhs_1314_);
lean_dec_ref(v_lhs_1313_);
v___x_1347_ = lean_box(0);
v_tag_1348_ = 0;
struct lean_results_1 _res = {v___x_1347_, v_tag_1348_};
return _res;
}
else
{
lean_object* v___y_1349_; uint8_t v___y_1350_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_lhs_1313_, v___y_1334_);
v___y_1349_ = _res.v0;
v___y_1350_ = _res.v1;
}
if (v___y_1350_ == 0)
{
uint8_t v___x_1351_; 
v___x_1351_ = lean_unbox(v___y_1349_);
lean_dec(v___y_1349_);
if (v___x_1351_ == 0)
{
lean_dec_ref(v_rhs_1314_);
lean_dec_ref(v_lhs_1313_);
return l_Lean_Meta_Grind_withoutModifyingState___redArg(v___f_1332_, v___y_1334_, v___y_1335_, v___y_1336_, v___y_1337_, v___y_1338_, v___y_1339_, v___y_1340_, v___y_1341_, v___y_1342_, v___y_1343_);
}
else
{
lean_object* v___y_1354_; uint8_t v___y_1355_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_rhs_1314_, v___y_1334_);
v___y_1354_ = _res.v0;
v___y_1355_ = _res.v1;
}
if (v___y_1355_ == 0)
{
uint8_t v___x_1356_; 
v___x_1356_ = lean_unbox(v___y_1354_);
lean_dec(v___y_1354_);
if (v___x_1356_ == 0)
{
lean_dec_ref(v_rhs_1314_);
lean_dec_ref(v_lhs_1313_);
return l_Lean_Meta_Grind_withoutModifyingState___redArg(v___f_1332_, v___y_1334_, v___y_1335_, v___y_1336_, v___y_1337_, v___y_1338_, v___y_1339_, v___y_1340_, v___y_1341_, v___y_1342_, v___y_1343_);
}
else
{
lean_object* v___y_1359_; uint8_t v___y_1360_; 
lean_dec_ref(v___f_1332_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqv___redArg(v_lhs_1313_, v_rhs_1314_, v___y_1334_);
v___y_1359_ = _res.v0;
v___y_1360_ = _res.v1;
}
if (v___y_1360_ == 0)
{
uint8_t v___x_1361_; 
v___x_1361_ = lean_unbox(v___y_1359_);
lean_dec(v___y_1359_);
if (v___x_1361_ == 0)
{
if (v_abstract_1315_ == 0)
{
lean_object* v___x_1362_; uint8_t v_tag_1363_; 
lean_dec_ref(v_rhs_1314_);
lean_dec_ref(v_lhs_1313_);
v___x_1362_ = lean_box(0);
v_tag_1363_ = 0;
struct lean_results_1 _res = {v___x_1362_, v_tag_1363_};
return _res;
}
else
{
lean_object* v___x_1364_; 
v___x_1364_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_proveEq_x3f_tryAbstract___boxed), 13, 2);
lean_closure_set(v___x_1364_, 0, v_lhs_1313_);
lean_closure_set(v___x_1364_, 1, v_rhs_1314_);
return l_Lean_Meta_Grind_withoutModifyingState___redArg(v___x_1364_, v___y_1334_, v___y_1335_, v___y_1336_, v___y_1337_, v___y_1338_, v___y_1339_, v___y_1340_, v___y_1341_, v___y_1342_, v___y_1343_);
}
}
else
{
lean_object* v___x_1367_; 
v___x_1367_ = lean_grind_mk_eq_proof(v_lhs_1313_, v_rhs_1314_, v___y_1334_, v___y_1335_, v___y_1336_, v___y_1337_, v___y_1338_, v___y_1339_, v___y_1340_, v___y_1341_, v___y_1342_, v___y_1343_);
if (lean_ptr_tag(v___x_1367_) == 0)
{
lean_object* v_a_1368_; lean_object* v___x_1370_; uint8_t v_isShared_1371_; uint8_t v_isSharedCheck_1376_; 
v_a_1368_ = lean_ctor_get(v___x_1367_, 0);
v_isSharedCheck_1376_ = !lean_is_exclusive(v___x_1367_);
if (v_isSharedCheck_1376_ == 0)
{
v___x_1370_ = v___x_1367_;
v_isShared_1371_ = v_isSharedCheck_1376_;
goto v_resetjp_1369_;
}
else
{
lean_inc(v_a_1368_);
lean_dec(v___x_1367_);
v___x_1370_ = lean_box(0);
v_isShared_1371_ = v_isSharedCheck_1376_;
goto v_resetjp_1369_;
}
v_resetjp_1369_:
{
lean_object* v___x_1373_; 
if (v_isShared_1371_ == 0)
{
lean_ctor_set_tag(v___x_1370_, 1);
v___x_1373_ = v___x_1370_;
goto v_reusejp_1372_;
}
else
{
lean_object* v_reuseFailAlloc_1375_; 
v_reuseFailAlloc_1375_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1375_, 0, v_a_1368_);
v___x_1373_ = v_reuseFailAlloc_1375_;
goto v_reusejp_1372_;
}
v_reusejp_1372_:
{
uint8_t v_tag_1374_; 
v_tag_1374_ = 0;
struct lean_results_1 _res = {v___x_1373_, v_tag_1374_};
return _res;
}
}
}
else
{
lean_object* v_a_1377_; uint8_t v_tag_1378_; 
v_a_1377_ = lean_ctor_get(v___x_1367_, 0);
lean_inc(v_a_1377_);
lean_dec_ref_known(v___x_1367_, 1);
v_tag_1378_ = 1;
struct lean_results_1 _res = {v_a_1377_, v_tag_1378_};
return _res;
}
}
}
else
{
uint8_t v_tag_1379_; 
lean_dec_ref(v_rhs_1314_);
lean_dec_ref(v_lhs_1313_);
v_tag_1379_ = 1;
struct lean_results_1 _res = {v___y_1359_, v_tag_1379_};
return _res;
}
}
}
else
{
uint8_t v_tag_1380_; 
lean_dec_ref(v___f_1332_);
lean_dec_ref(v_rhs_1314_);
lean_dec_ref(v_lhs_1313_);
v_tag_1380_ = 1;
struct lean_results_1 _res = {v___y_1354_, v_tag_1380_};
return _res;
}
}
}
else
{
uint8_t v_tag_1381_; 
lean_dec_ref(v___f_1332_);
lean_dec_ref(v_rhs_1314_);
lean_dec_ref(v_lhs_1313_);
v_tag_1381_ = 1;
struct lean_results_1 _res = {v___y_1349_, v_tag_1381_};
return _res;
}
}
}
else
{
uint8_t v_tag_1382_; 
lean_dec_ref(v___f_1332_);
lean_dec_ref(v_rhs_1314_);
lean_dec_ref(v_lhs_1313_);
v_tag_1382_ = 1;
struct lean_results_1 _res = {v___y_1344_, v_tag_1382_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_proveEq_x3f___boxed(lean_object* v_lhs_1398_, lean_object* v_rhs_1399_, lean_object* v_abstract_1400_, lean_object* v_a_1401_, lean_object* v_a_1402_, lean_object* v_a_1403_, lean_object* v_a_1404_, lean_object* v_a_1405_, lean_object* v_a_1406_, lean_object* v_a_1407_, lean_object* v_a_1408_, lean_object* v_a_1409_, lean_object* v_a_1410_, lean_object* v_a_1411_){
_start:
{
uint8_t v_abstract_boxed_1412_; lean_object* v_res_1413_; 
v_abstract_boxed_1412_ = lean_unbox(v_abstract_1400_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_proveEq_x3f(v_lhs_1398_, v_rhs_1399_, v_abstract_boxed_1412_, v_a_1401_, v_a_1402_, v_a_1403_, v_a_1404_, v_a_1405_, v_a_1406_, v_a_1407_, v_a_1408_, v_a_1409_, v_a_1410_);
v_res_1413_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1413_, 0, _res.v0);
}
lean_dec(v_a_1410_);
lean_dec_ref(v_a_1409_);
lean_dec(v_a_1408_);
lean_dec_ref(v_a_1407_);
lean_dec(v_a_1406_);
lean_dec_ref(v_a_1405_);
lean_dec(v_a_1404_);
lean_dec_ref(v_a_1403_);
lean_dec(v_a_1402_);
lean_dec(v_a_1401_);
return v_res_1413_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_proveHEq_x3f___lam__0(lean_object* v_lhs_1414_, lean_object* v_rhs_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_, lean_object* v___y_1418_, lean_object* v___y_1419_, lean_object* v___y_1420_, lean_object* v___y_1421_, lean_object* v___y_1422_, lean_object* v___y_1423_, lean_object* v___y_1424_, lean_object* v___y_1425_){
_start:
{
lean_object* v___y_1427_; uint8_t v___y_1428_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_ensureInternalized(v_lhs_1414_, v___y_1416_, v___y_1417_, v___y_1418_, v___y_1419_, v___y_1420_, v___y_1421_, v___y_1422_, v___y_1423_, v___y_1424_, v___y_1425_);
v___y_1427_ = _res.v0;
v___y_1428_ = _res.v1;
}
if (v___y_1428_ == 0)
{
lean_object* v___y_1429_; uint8_t v___y_1430_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ProveEq_0__Lean_Meta_Grind_ensureInternalized(v_rhs_1415_, v___y_1416_, v___y_1417_, v___y_1418_, v___y_1419_, v___y_1420_, v___y_1421_, v___y_1422_, v___y_1423_, v___y_1424_, v___y_1425_);
v___y_1429_ = _res.v0;
v___y_1430_ = _res.v1;
}
if (v___y_1430_ == 0)
{
lean_object* v___x_1431_; 
v___x_1431_ = lean_grind_process_to_do(v___y_1416_, v___y_1417_, v___y_1418_, v___y_1419_, v___y_1420_, v___y_1421_, v___y_1422_, v___y_1423_, v___y_1424_, v___y_1425_);
if (lean_ptr_tag(v___x_1431_) == 0)
{
lean_object* v___y_1432_; uint8_t v___y_1433_; 
lean_dec_ref_known(v___x_1431_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqv___redArg(v___y_1427_, v___y_1429_, v___y_1416_);
v___y_1432_ = _res.v0;
v___y_1433_ = _res.v1;
}
if (v___y_1433_ == 0)
{
uint8_t v___x_1434_; 
v___x_1434_ = lean_unbox(v___y_1432_);
lean_dec(v___y_1432_);
if (v___x_1434_ == 0)
{
lean_object* v___x_1435_; uint8_t v_tag_1436_; 
lean_dec(v___y_1429_);
lean_dec(v___y_1427_);
v___x_1435_ = lean_box(0);
v_tag_1436_ = 0;
struct lean_results_1 _res = {v___x_1435_, v_tag_1436_};
return _res;
}
else
{
lean_object* v___x_1437_; 
v___x_1437_ = lean_grind_mk_heq_proof(v___y_1427_, v___y_1429_, v___y_1416_, v___y_1417_, v___y_1418_, v___y_1419_, v___y_1420_, v___y_1421_, v___y_1422_, v___y_1423_, v___y_1424_, v___y_1425_);
if (lean_ptr_tag(v___x_1437_) == 0)
{
lean_object* v_a_1438_; lean_object* v___x_1440_; uint8_t v_isShared_1441_; uint8_t v_isSharedCheck_1446_; 
v_a_1438_ = lean_ctor_get(v___x_1437_, 0);
v_isSharedCheck_1446_ = !lean_is_exclusive(v___x_1437_);
if (v_isSharedCheck_1446_ == 0)
{
v___x_1440_ = v___x_1437_;
v_isShared_1441_ = v_isSharedCheck_1446_;
goto v_resetjp_1439_;
}
else
{
lean_inc(v_a_1438_);
lean_dec(v___x_1437_);
v___x_1440_ = lean_box(0);
v_isShared_1441_ = v_isSharedCheck_1446_;
goto v_resetjp_1439_;
}
v_resetjp_1439_:
{
lean_object* v___x_1443_; 
if (v_isShared_1441_ == 0)
{
lean_ctor_set_tag(v___x_1440_, 1);
v___x_1443_ = v___x_1440_;
goto v_reusejp_1442_;
}
else
{
lean_object* v_reuseFailAlloc_1445_; 
v_reuseFailAlloc_1445_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1445_, 0, v_a_1438_);
v___x_1443_ = v_reuseFailAlloc_1445_;
goto v_reusejp_1442_;
}
v_reusejp_1442_:
{
uint8_t v_tag_1444_; 
v_tag_1444_ = 0;
struct lean_results_1 _res = {v___x_1443_, v_tag_1444_};
return _res;
}
}
}
else
{
lean_object* v_a_1447_; uint8_t v_tag_1448_; 
v_a_1447_ = lean_ctor_get(v___x_1437_, 0);
lean_inc(v_a_1447_);
lean_dec_ref_known(v___x_1437_, 1);
v_tag_1448_ = 1;
struct lean_results_1 _res = {v_a_1447_, v_tag_1448_};
return _res;
}
}
}
else
{
uint8_t v_tag_1449_; 
lean_dec(v___y_1429_);
lean_dec(v___y_1427_);
v_tag_1449_ = 1;
struct lean_results_1 _res = {v___y_1432_, v_tag_1449_};
return _res;
}
}
else
{
lean_object* v_a_1450_; uint8_t v_tag_1451_; 
lean_dec(v___y_1429_);
lean_dec(v___y_1427_);
v_a_1450_ = lean_ctor_get(v___x_1431_, 0);
lean_inc(v_a_1450_);
lean_dec_ref_known(v___x_1431_, 1);
v_tag_1451_ = 1;
struct lean_results_1 _res = {v_a_1450_, v_tag_1451_};
return _res;
}
}
else
{
uint8_t v_tag_1452_; 
lean_dec(v___y_1427_);
v_tag_1452_ = 1;
struct lean_results_1 _res = {v___y_1429_, v_tag_1452_};
return _res;
}
}
else
{
uint8_t v_tag_1453_; 
lean_dec_ref(v_rhs_1415_);
v_tag_1453_ = 1;
struct lean_results_1 _res = {v___y_1427_, v_tag_1453_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_proveHEq_x3f___lam__0___boxed(lean_object* v_lhs_1454_, lean_object* v_rhs_1455_, lean_object* v___y_1456_, lean_object* v___y_1457_, lean_object* v___y_1458_, lean_object* v___y_1459_, lean_object* v___y_1460_, lean_object* v___y_1461_, lean_object* v___y_1462_, lean_object* v___y_1463_, lean_object* v___y_1464_, lean_object* v___y_1465_, lean_object* v___y_1466_){
_start:
{
lean_object* v_res_1467_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_proveHEq_x3f___lam__0(v_lhs_1454_, v_rhs_1455_, v___y_1456_, v___y_1457_, v___y_1458_, v___y_1459_, v___y_1460_, v___y_1461_, v___y_1462_, v___y_1463_, v___y_1464_, v___y_1465_);
v_res_1467_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1467_, 0, _res.v0);
}
lean_dec(v___y_1465_);
lean_dec_ref(v___y_1464_);
lean_dec(v___y_1463_);
lean_dec_ref(v___y_1462_);
lean_dec(v___y_1461_);
lean_dec_ref(v___y_1460_);
lean_dec(v___y_1459_);
lean_dec_ref(v___y_1458_);
lean_dec(v___y_1457_);
lean_dec(v___y_1456_);
return v_res_1467_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_proveHEq_x3f(lean_object* v_lhs_1468_, lean_object* v_rhs_1469_, lean_object* v_a_1470_, lean_object* v_a_1471_, lean_object* v_a_1472_, lean_object* v_a_1473_, lean_object* v_a_1474_, lean_object* v_a_1475_, lean_object* v_a_1476_, lean_object* v_a_1477_, lean_object* v_a_1478_, lean_object* v_a_1479_){
_start:
{
lean_object* v___f_1481_; lean_object* v___y_1482_; uint8_t v___y_1483_; 
lean_inc_ref(v_rhs_1469_);
lean_inc_ref(v_lhs_1468_);
v___f_1481_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_proveHEq_x3f___lam__0___boxed), 13, 2);
lean_closure_set(v___f_1481_, 0, v_lhs_1468_);
lean_closure_set(v___f_1481_, 1, v_rhs_1469_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_lhs_1468_, v_a_1470_);
v___y_1482_ = _res.v0;
v___y_1483_ = _res.v1;
}
if (v___y_1483_ == 0)
{
uint8_t v___x_1484_; 
v___x_1484_ = lean_unbox(v___y_1482_);
lean_dec(v___y_1482_);
if (v___x_1484_ == 0)
{
lean_dec_ref(v_rhs_1469_);
lean_dec_ref(v_lhs_1468_);
return l_Lean_Meta_Grind_withoutModifyingState___redArg(v___f_1481_, v_a_1470_, v_a_1471_, v_a_1472_, v_a_1473_, v_a_1474_, v_a_1475_, v_a_1476_, v_a_1477_, v_a_1478_, v_a_1479_);
}
else
{
lean_object* v___y_1487_; uint8_t v___y_1488_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_rhs_1469_, v_a_1470_);
v___y_1487_ = _res.v0;
v___y_1488_ = _res.v1;
}
if (v___y_1488_ == 0)
{
uint8_t v___x_1489_; 
v___x_1489_ = lean_unbox(v___y_1487_);
lean_dec(v___y_1487_);
if (v___x_1489_ == 0)
{
lean_dec_ref(v_rhs_1469_);
lean_dec_ref(v_lhs_1468_);
return l_Lean_Meta_Grind_withoutModifyingState___redArg(v___f_1481_, v_a_1470_, v_a_1471_, v_a_1472_, v_a_1473_, v_a_1474_, v_a_1475_, v_a_1476_, v_a_1477_, v_a_1478_, v_a_1479_);
}
else
{
lean_object* v___y_1492_; uint8_t v___y_1493_; 
lean_dec_ref(v___f_1481_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqv___redArg(v_lhs_1468_, v_rhs_1469_, v_a_1470_);
v___y_1492_ = _res.v0;
v___y_1493_ = _res.v1;
}
if (v___y_1493_ == 0)
{
uint8_t v___x_1494_; 
v___x_1494_ = lean_unbox(v___y_1492_);
lean_dec(v___y_1492_);
if (v___x_1494_ == 0)
{
lean_object* v___x_1495_; uint8_t v_tag_1496_; 
lean_dec_ref(v_rhs_1469_);
lean_dec_ref(v_lhs_1468_);
v___x_1495_ = lean_box(0);
v_tag_1496_ = 0;
struct lean_results_1 _res = {v___x_1495_, v_tag_1496_};
return _res;
}
else
{
lean_object* v___x_1497_; 
v___x_1497_ = lean_grind_mk_heq_proof(v_lhs_1468_, v_rhs_1469_, v_a_1470_, v_a_1471_, v_a_1472_, v_a_1473_, v_a_1474_, v_a_1475_, v_a_1476_, v_a_1477_, v_a_1478_, v_a_1479_);
if (lean_ptr_tag(v___x_1497_) == 0)
{
lean_object* v_a_1498_; lean_object* v___x_1500_; uint8_t v_isShared_1501_; uint8_t v_isSharedCheck_1506_; 
v_a_1498_ = lean_ctor_get(v___x_1497_, 0);
v_isSharedCheck_1506_ = !lean_is_exclusive(v___x_1497_);
if (v_isSharedCheck_1506_ == 0)
{
v___x_1500_ = v___x_1497_;
v_isShared_1501_ = v_isSharedCheck_1506_;
goto v_resetjp_1499_;
}
else
{
lean_inc(v_a_1498_);
lean_dec(v___x_1497_);
v___x_1500_ = lean_box(0);
v_isShared_1501_ = v_isSharedCheck_1506_;
goto v_resetjp_1499_;
}
v_resetjp_1499_:
{
lean_object* v___x_1503_; 
if (v_isShared_1501_ == 0)
{
lean_ctor_set_tag(v___x_1500_, 1);
v___x_1503_ = v___x_1500_;
goto v_reusejp_1502_;
}
else
{
lean_object* v_reuseFailAlloc_1505_; 
v_reuseFailAlloc_1505_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1505_, 0, v_a_1498_);
v___x_1503_ = v_reuseFailAlloc_1505_;
goto v_reusejp_1502_;
}
v_reusejp_1502_:
{
uint8_t v_tag_1504_; 
v_tag_1504_ = 0;
struct lean_results_1 _res = {v___x_1503_, v_tag_1504_};
return _res;
}
}
}
else
{
lean_object* v_a_1507_; uint8_t v_tag_1508_; 
v_a_1507_ = lean_ctor_get(v___x_1497_, 0);
lean_inc(v_a_1507_);
lean_dec_ref_known(v___x_1497_, 1);
v_tag_1508_ = 1;
struct lean_results_1 _res = {v_a_1507_, v_tag_1508_};
return _res;
}
}
}
else
{
uint8_t v_tag_1509_; 
lean_dec_ref(v_rhs_1469_);
lean_dec_ref(v_lhs_1468_);
v_tag_1509_ = 1;
struct lean_results_1 _res = {v___y_1492_, v_tag_1509_};
return _res;
}
}
}
else
{
uint8_t v_tag_1510_; 
lean_dec_ref(v___f_1481_);
lean_dec_ref(v_rhs_1469_);
lean_dec_ref(v_lhs_1468_);
v_tag_1510_ = 1;
struct lean_results_1 _res = {v___y_1487_, v_tag_1510_};
return _res;
}
}
}
else
{
uint8_t v_tag_1511_; 
lean_dec_ref(v___f_1481_);
lean_dec_ref(v_rhs_1469_);
lean_dec_ref(v_lhs_1468_);
v_tag_1511_ = 1;
struct lean_results_1 _res = {v___y_1482_, v_tag_1511_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_proveHEq_x3f___boxed(lean_object* v_lhs_1512_, lean_object* v_rhs_1513_, lean_object* v_a_1514_, lean_object* v_a_1515_, lean_object* v_a_1516_, lean_object* v_a_1517_, lean_object* v_a_1518_, lean_object* v_a_1519_, lean_object* v_a_1520_, lean_object* v_a_1521_, lean_object* v_a_1522_, lean_object* v_a_1523_, lean_object* v_a_1524_){
_start:
{
lean_object* v_res_1525_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_proveHEq_x3f(v_lhs_1512_, v_rhs_1513_, v_a_1514_, v_a_1515_, v_a_1516_, v_a_1517_, v_a_1518_, v_a_1519_, v_a_1520_, v_a_1521_, v_a_1522_, v_a_1523_);
v_res_1525_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1525_, 0, _res.v0);
}
lean_dec(v_a_1523_);
lean_dec_ref(v_a_1522_);
lean_dec(v_a_1521_);
lean_dec_ref(v_a_1520_);
lean_dec(v_a_1519_);
lean_dec_ref(v_a_1518_);
lean_dec(v_a_1517_);
lean_dec_ref(v_a_1516_);
lean_dec(v_a_1515_);
lean_dec(v_a_1514_);
return v_res_1525_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Simp(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_ProveEq(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_ProveEq(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
lean_object* initialize_Init_Grind_Util(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Simp(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_ProveEq(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_ProveEq(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_ProveEq(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_ProveEq(builtin);
}
#ifdef __cplusplus
}
#endif
