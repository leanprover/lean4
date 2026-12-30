// Lean compiler output
// Module: Lean.Meta.Tactic.BVDecide.Normalize.EmbeddedConstraint
// Imports: public import Std.Tactic.BVDecide.Normalize.Bool public import Lean.Meta.Tactic.BVDecide.Normalize.Basic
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
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
uint64_t lean_usize_to_uint64(size_t);
size_t lean_uint64_to_usize(uint64_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint32_t l_Lean_Expr_approxDepth(lean_object*);
lean_object* lean_uint32_to_nat(uint32_t);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_Lean_PersistentHashMap_Node_isEmpty___redArg(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint32_t lean_uint32_of_nat(lean_object*);
uint8_t lean_uint32_dec_lt(uint32_t, uint32_t);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Sym_shareCommonInc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_simp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_SimpM_run_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isFalse(lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_isUnaryNode___redArg(lean_object*);
lean_object* l_Array_eraseIdx___redArg(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Target_mvarId(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc_spec__0___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Bool"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(22, 245, 194, 28, 184, 9, 113, 128)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__3;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Std"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__4_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__5_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "BVDecide"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__6_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Normalize"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__7_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "eq_false_of_not_eq_true"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__8_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__9_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__5_value),LEAN_SCALAR_PTR_LITERAL(77, 161, 28, 104, 237, 118, 82, 71)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__9_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__9_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__6_value),LEAN_SCALAR_PTR_LITERAL(160, 152, 89, 246, 197, 180, 246, 240)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__9_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__9_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(105, 120, 51, 161, 199, 191, 75, 23)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__9_value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__9_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(64, 197, 166, 197, 7, 119, 67, 87)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__9_value_aux_4),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__8_value),LEAN_SCALAR_PTR_LITERAL(123, 183, 41, 160, 188, 151, 196, 147)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__9_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__10;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__11 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__11_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__12_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__11_value),LEAN_SCALAR_PTR_LITERAL(117, 151, 161, 190, 111, 237, 188, 218)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__12 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__12_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__13;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg(uint32_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc(uint32_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__10___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__10___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__10___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___lam__2(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__2_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__3_spec__5_spec__7_spec__14(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__3_spec__5_spec__7_spec__14___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__3_spec__5_spec__7(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__3_spec__5_spec__7___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__3_spec__5___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__1___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__1___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__1___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___closed__0_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "bv"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___closed__1_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__5_value),LEAN_SCALAR_PTR_LITERAL(194, 95, 140, 15, 16, 100, 236, 219)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___closed__2_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(139, 41, 106, 94, 234, 34, 111, 146)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___closed__2 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___closed__2_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___closed__3 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___closed__3_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___closed__4 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___closed__4_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___closed__5;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "  ==>  "};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___closed__6 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___closed__6_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___closed__7;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___boxed(lean_object**);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__5_spec__8___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__5_spec__8___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__5___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__9___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__7_spec__13_spec__17_spec__22___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__7_spec__13_spec__17___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__7_spec__13___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__7_spec__12___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__7_spec__12___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__7_spec__14___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__7___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__6_spec__10_spec__13_spec__18___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__6_spec__10_spec__13___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__6_spec__10___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__6___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__9___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__9___redArg___lam__0___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8_spec__16_spec__21_spec__26___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8_spec__16_spec__21___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8_spec__16___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8_spec__16___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8_spec__16___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8_spec__16_spec__22___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8_spec__16_spec__22___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8_spec__16___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8___redArg(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__9___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__9___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__9___redArg___closed__0_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__9___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__9___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__9___redArg___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__9___redArg___closed__1_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__9___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "not"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__9___redArg___closed__2 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__9___redArg___closed__2_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__9___redArg___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__9___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__9___redArg___closed__3_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__9___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(208, 215, 171, 150, 192, 180, 249, 22)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__9___redArg___closed__3 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__9___redArg___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__0;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__1;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__2;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__3;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__4;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__5;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__6;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Chose min depth at: "};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__7 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__7_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__8;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___boxed, .m_arity = 12, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___closed__0_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__1___boxed, .m_arity = 13, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___closed__0_value)} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___closed__1_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "embeddedConstraintSubstitution"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___closed__2_value),LEAN_SCALAR_PTR_LITERAL(152, 224, 35, 207, 121, 34, 254, 217)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___closed__3 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___closed__3_value),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___closed__1_value)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___closed__4 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___closed__4_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___boxed(lean_object**);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__7(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__9___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__2_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__3_spec__5(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__5_spec__8(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__5_spec__8___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__6_spec__10(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__7_spec__12(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__7_spec__12___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__7_spec__13(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__7_spec__14(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8_spec__16(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__6_spec__10_spec__13(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__7_spec__13_spec__17(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8_spec__16_spec__21(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8_spec__16_spec__22(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8_spec__16_spec__22___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__6_spec__10_spec__13_spec__18(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__7_spec__13_spec__17_spec__22(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8_spec__16_spec__21_spec__26(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_1_, lean_object* v_vals_2_, lean_object* v_k_3_, lean_object* v_miss_4_, size_t v_i_5_){
_start:
{
size_t v___x_6_; uint8_t v___x_7_; 
v___x_6_ = lean_array_size(v_keys_1_);
v___x_7_ = lean_usize_dec_lt(v_i_5_, v___x_6_);
if (v___x_7_ == 0)
{
lean_inc(v_miss_4_);
return v_miss_4_;
}
else
{
lean_object* v_key_8_; size_t v___x_9_; size_t v___x_10_; uint8_t v___x_11_; 
v_key_8_ = lean_array_uget_borrowed(v_keys_1_, v_i_5_);
v___x_9_ = lean_ptr_addr(v_k_3_);
v___x_10_ = lean_ptr_addr(v_key_8_);
v___x_11_ = lean_usize_dec_eq(v___x_9_, v___x_10_);
if (v___x_11_ == 0)
{
size_t v___x_12_; size_t v___x_13_; 
v___x_12_ = ((size_t)1ULL);
v___x_13_ = lean_usize_add(v_i_5_, v___x_12_);
v_i_5_ = v___x_13_;
goto _start;
}
else
{
lean_object* v___x_15_; lean_object* v___x_16_; 
v___x_15_ = lean_array_uget_borrowed(v_vals_2_, v_i_5_);
lean_inc(v___x_15_);
v___x_16_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_16_, 0, v___x_15_);
return v___x_16_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_17_, lean_object* v_vals_18_, lean_object* v_k_19_, lean_object* v_miss_20_, lean_object* v_i_21_){
_start:
{
size_t v_i_boxed_22_; lean_object* v_res_23_; 
v_i_boxed_22_ = lean_unbox_usize(v_i_21_);
lean_dec(v_i_21_);
v_res_23_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc_spec__0_spec__0_spec__1___redArg(v_keys_17_, v_vals_18_, v_k_19_, v_miss_20_, v_i_boxed_22_);
lean_dec(v_miss_20_);
lean_dec_ref(v_k_19_);
lean_dec_ref(v_vals_18_);
lean_dec_ref(v_keys_17_);
return v_res_23_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc_spec__0_spec__0___redArg(lean_object* v_x_24_, size_t v_x_25_, lean_object* v_x_26_){
_start:
{
if (lean_ptr_tag(v_x_24_) == 0)
{
lean_object* v_es_27_; lean_object* v___x_28_; size_t v___x_29_; size_t v___x_30_; lean_object* v_j_31_; lean_object* v___x_32_; 
v_es_27_ = lean_ctor_get(v_x_24_, 0);
v___x_28_ = lean_box(2);
v___x_29_ = ((size_t)31ULL);
v___x_30_ = lean_usize_land(v_x_25_, v___x_29_);
v_j_31_ = lean_usize_to_nat(v___x_30_);
v___x_32_ = lean_array_get_borrowed(v___x_28_, v_es_27_, v_j_31_);
lean_dec(v_j_31_);
switch(lean_obj_tag(v___x_32_))
{
case 0:
{
lean_object* v_key_33_; lean_object* v_val_34_; size_t v___x_35_; size_t v___x_36_; uint8_t v___x_37_; 
v_key_33_ = lean_ctor_get(v___x_32_, 0);
v_val_34_ = lean_ctor_get(v___x_32_, 1);
v___x_35_ = lean_ptr_addr(v_x_26_);
v___x_36_ = lean_ptr_addr(v_key_33_);
v___x_37_ = lean_usize_dec_eq(v___x_35_, v___x_36_);
if (v___x_37_ == 0)
{
lean_object* v___x_38_; 
v___x_38_ = lean_box(0);
return v___x_38_;
}
else
{
lean_object* v___x_39_; 
lean_inc(v_val_34_);
v___x_39_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_39_, 0, v_val_34_);
return v___x_39_;
}
}
case 1:
{
lean_object* v_node_40_; size_t v___x_41_; size_t v___x_42_; 
v_node_40_ = lean_ctor_get(v___x_32_, 0);
v___x_41_ = ((size_t)5ULL);
v___x_42_ = lean_usize_shift_right(v_x_25_, v___x_41_);
v_x_24_ = v_node_40_;
v_x_25_ = v___x_42_;
goto _start;
}
case 2:
{
lean_object* v___x_44_; 
v___x_44_ = lean_box(0);
return v___x_44_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_45_; lean_object* v_vs_46_; lean_object* v___x_47_; size_t v_i_48_; lean_object* v___x_49_; 
v_ks_45_ = lean_ctor_get(v_x_24_, 0);
v_vs_46_ = lean_ctor_get(v_x_24_, 1);
v___x_47_ = lean_box(0);
v_i_48_ = ((size_t)0ULL);
v___x_49_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc_spec__0_spec__0_spec__1___redArg(v_ks_45_, v_vs_46_, v_x_26_, v___x_47_, v_i_48_);
return v___x_49_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc_spec__0_spec__0___redArg___boxed(lean_object* v_x_50_, lean_object* v_x_51_, lean_object* v_x_52_){
_start:
{
size_t v_x_1863__boxed_53_; lean_object* v_res_54_; 
v_x_1863__boxed_53_ = lean_unbox_usize(v_x_51_);
lean_dec(v_x_51_);
v_res_54_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc_spec__0_spec__0___redArg(v_x_50_, v_x_1863__boxed_53_, v_x_52_);
lean_dec_ref(v_x_52_);
lean_dec_ref(v_x_50_);
return v_res_54_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc_spec__0___redArg(lean_object* v_x_55_, lean_object* v_x_56_){
_start:
{
size_t v___x_57_; size_t v___x_58_; size_t v___x_59_; uint64_t v___x_60_; size_t v___x_61_; lean_object* v___x_62_; 
v___x_57_ = lean_ptr_addr(v_x_56_);
v___x_58_ = ((size_t)3ULL);
v___x_59_ = lean_usize_shift_right(v___x_57_, v___x_58_);
v___x_60_ = lean_usize_to_uint64(v___x_59_);
v___x_61_ = lean_uint64_to_usize(v___x_60_);
v___x_62_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc_spec__0_spec__0___redArg(v_x_55_, v___x_61_, v_x_56_);
return v___x_62_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc_spec__0___redArg___boxed(lean_object* v_x_63_, lean_object* v_x_64_){
_start:
{
lean_object* v_res_65_; 
v_res_65_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc_spec__0___redArg(v_x_63_, v_x_64_);
lean_dec_ref(v_x_64_);
lean_dec_ref(v_x_63_);
return v_res_65_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__3(void){
_start:
{
lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; 
v___x_71_ = lean_box(0);
v___x_72_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__2));
v___x_73_ = l_Lean_mkConst(v___x_72_, v___x_71_);
return v___x_73_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__10(void){
_start:
{
lean_object* v___x_86_; lean_object* v___x_87_; lean_object* v___x_88_; 
v___x_86_ = lean_box(0);
v___x_87_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__9));
v___x_88_ = l_Lean_mkConst(v___x_87_, v___x_86_);
return v___x_88_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__13(void){
_start:
{
lean_object* v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; 
v___x_93_ = lean_box(0);
v___x_94_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__12));
v___x_95_ = l_Lean_mkConst(v___x_94_, v___x_93_);
return v___x_95_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg(uint32_t v_minDepth_96_, lean_object* v_hypMap_97_, lean_object* v_e_98_, lean_object* v_a_99_, lean_object* v_a_100_, lean_object* v_a_101_, lean_object* v_a_102_, lean_object* v_a_103_, lean_object* v_a_104_){
_start:
{
uint32_t v___x_106_; uint8_t v___x_107_; 
v___x_106_ = l_Lean_Expr_approxDepth(v_e_98_);
v___x_107_ = lean_uint32_dec_lt(v___x_106_, v_minDepth_96_);
if (v___x_107_ == 0)
{
lean_object* v___x_108_; 
v___x_108_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc_spec__0___redArg(v_hypMap_97_, v_e_98_);
if (lean_obj_tag(v___x_108_) == 1)
{
lean_object* v_val_109_; lean_object* v_proof_110_; uint8_t v_negated_111_; uint8_t v___x_112_; 
v_val_109_ = lean_ctor_get(v___x_108_, 0);
lean_inc(v_val_109_);
lean_dec_ref_known(v___x_108_, 1);
v_proof_110_ = lean_ctor_get(v_val_109_, 0);
lean_inc_ref(v_proof_110_);
v_negated_111_ = lean_ctor_get_uint8(v_val_109_, sizeof(void*)*1);
lean_dec(v_val_109_);
v___x_112_ = 1;
if (v_negated_111_ == 0)
{
lean_object* v___x_113_; lean_object* v___y_114_; uint8_t v___y_115_; 
lean_dec_ref(v_e_98_);
v___x_113_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__3, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__3_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__3);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___x_113_, v_a_99_, v_a_100_, v_a_101_, v_a_102_, v_a_103_, v_a_104_);
v___y_114_ = _res.v0;
v___y_115_ = _res.v1;
}
if (v___y_115_ == 0)
{
lean_object* v___x_116_; uint8_t v_tag_117_; 
v___x_116_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_116_, 0, v___y_114_);
lean_ctor_set(v___x_116_, 1, v_proof_110_);
lean_ctor_set_uint8(v___x_116_, sizeof(void*)*2, v___x_112_);
lean_ctor_set_uint8(v___x_116_, sizeof(void*)*2 + 1, v_negated_111_);
v_tag_117_ = 0;
struct lean_results_1 _res = {v___x_116_, v_tag_117_};
return _res;
}
else
{
uint8_t v_tag_118_; 
lean_dec_ref(v_proof_110_);
v_tag_118_ = 1;
struct lean_results_1 _res = {v___y_114_, v_tag_118_};
return _res;
}
}
else
{
lean_object* v___x_119_; lean_object* v_proof_120_; lean_object* v___x_121_; lean_object* v___y_122_; uint8_t v___y_123_; 
v___x_119_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__10, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__10_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__10);
v_proof_120_ = l_Lean_mkAppB(v___x_119_, v_e_98_, v_proof_110_);
v___x_121_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__13, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__13_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__13);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___x_121_, v_a_99_, v_a_100_, v_a_101_, v_a_102_, v_a_103_, v_a_104_);
v___y_122_ = _res.v0;
v___y_123_ = _res.v1;
}
if (v___y_123_ == 0)
{
lean_object* v___x_124_; uint8_t v_tag_125_; 
v___x_124_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_124_, 0, v___y_122_);
lean_ctor_set(v___x_124_, 1, v_proof_120_);
lean_ctor_set_uint8(v___x_124_, sizeof(void*)*2, v___x_112_);
lean_ctor_set_uint8(v___x_124_, sizeof(void*)*2 + 1, v___x_107_);
v_tag_125_ = 0;
struct lean_results_1 _res = {v___x_124_, v_tag_125_};
return _res;
}
else
{
uint8_t v_tag_126_; 
lean_dec_ref(v_proof_120_);
v_tag_126_ = 1;
struct lean_results_1 _res = {v___y_122_, v_tag_126_};
return _res;
}
}
}
else
{
lean_object* v___x_127_; uint8_t v_tag_128_; 
lean_dec(v___x_108_);
lean_dec_ref(v_e_98_);
v___x_127_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_127_, 0, v___x_107_);
lean_ctor_set_uint8(v___x_127_, 1, v___x_107_);
v_tag_128_ = 0;
struct lean_results_1 _res = {v___x_127_, v_tag_128_};
return _res;
}
}
else
{
uint8_t v___x_129_; lean_object* v___x_130_; uint8_t v_tag_131_; 
lean_dec_ref(v_e_98_);
v___x_129_ = 0;
v___x_130_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_130_, 0, v___x_107_);
lean_ctor_set_uint8(v___x_130_, 1, v___x_129_);
v_tag_131_ = 0;
struct lean_results_1 _res = {v___x_130_, v_tag_131_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___boxed(lean_object* v_minDepth_132_, lean_object* v_hypMap_133_, lean_object* v_e_134_, lean_object* v_a_135_, lean_object* v_a_136_, lean_object* v_a_137_, lean_object* v_a_138_, lean_object* v_a_139_, lean_object* v_a_140_, lean_object* v_a_141_){
_start:
{
uint32_t v_minDepth_boxed_142_; lean_object* v_res_143_; 
v_minDepth_boxed_142_ = lean_unbox_uint32(v_minDepth_132_);
lean_dec(v_minDepth_132_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg(v_minDepth_boxed_142_, v_hypMap_133_, v_e_134_, v_a_135_, v_a_136_, v_a_137_, v_a_138_, v_a_139_, v_a_140_);
v_res_143_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_143_, 0, _res.v0);
}
lean_dec(v_a_140_);
lean_dec_ref(v_a_139_);
lean_dec(v_a_138_);
lean_dec_ref(v_a_137_);
lean_dec(v_a_136_);
lean_dec_ref(v_a_135_);
lean_dec_ref(v_hypMap_133_);
return v_res_143_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc(uint32_t v_minDepth_144_, lean_object* v_hypMap_145_, lean_object* v_e_146_, lean_object* v_a_147_, lean_object* v_a_148_, lean_object* v_a_149_, lean_object* v_a_150_, lean_object* v_a_151_, lean_object* v_a_152_, lean_object* v_a_153_, lean_object* v_a_154_, lean_object* v_a_155_){
_start:
{
return l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg(v_minDepth_144_, v_hypMap_145_, v_e_146_, v_a_150_, v_a_151_, v_a_152_, v_a_153_, v_a_154_, v_a_155_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___boxed(lean_object* v_minDepth_159_, lean_object* v_hypMap_160_, lean_object* v_e_161_, lean_object* v_a_162_, lean_object* v_a_163_, lean_object* v_a_164_, lean_object* v_a_165_, lean_object* v_a_166_, lean_object* v_a_167_, lean_object* v_a_168_, lean_object* v_a_169_, lean_object* v_a_170_, lean_object* v_a_171_){
_start:
{
uint32_t v_minDepth_boxed_172_; lean_object* v_res_173_; 
v_minDepth_boxed_172_ = lean_unbox_uint32(v_minDepth_159_);
lean_dec(v_minDepth_159_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc(v_minDepth_boxed_172_, v_hypMap_160_, v_e_161_, v_a_162_, v_a_163_, v_a_164_, v_a_165_, v_a_166_, v_a_167_, v_a_168_, v_a_169_, v_a_170_);
v_res_173_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_173_, 0, _res.v0);
}
lean_dec(v_a_170_);
lean_dec_ref(v_a_169_);
lean_dec(v_a_168_);
lean_dec_ref(v_a_167_);
lean_dec(v_a_166_);
lean_dec_ref(v_a_165_);
lean_dec(v_a_164_);
lean_dec_ref(v_a_163_);
lean_dec(v_a_162_);
lean_dec_ref(v_hypMap_160_);
return v_res_173_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc_spec__0(lean_object* v_00_u03b2_174_, lean_object* v_x_175_, lean_object* v_x_176_){
_start:
{
lean_object* v___x_177_; 
v___x_177_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc_spec__0___redArg(v_x_175_, v_x_176_);
return v___x_177_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc_spec__0___boxed(lean_object* v_00_u03b2_178_, lean_object* v_x_179_, lean_object* v_x_180_){
_start:
{
lean_object* v_res_181_; 
v_res_181_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc_spec__0(v_00_u03b2_178_, v_x_179_, v_x_180_);
lean_dec_ref(v_x_180_);
lean_dec_ref(v_x_179_);
return v_res_181_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc_spec__0_spec__0(lean_object* v_00_u03b2_182_, lean_object* v_x_183_, size_t v_x_184_, lean_object* v_x_185_){
_start:
{
lean_object* v___x_186_; 
v___x_186_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc_spec__0_spec__0___redArg(v_x_183_, v_x_184_, v_x_185_);
return v___x_186_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc_spec__0_spec__0___boxed(lean_object* v_00_u03b2_187_, lean_object* v_x_188_, lean_object* v_x_189_, lean_object* v_x_190_){
_start:
{
size_t v_x_2103__boxed_191_; lean_object* v_res_192_; 
v_x_2103__boxed_191_ = lean_unbox_usize(v_x_189_);
lean_dec(v_x_189_);
v_res_192_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc_spec__0_spec__0(v_00_u03b2_187_, v_x_188_, v_x_2103__boxed_191_, v_x_190_);
lean_dec_ref(v_x_190_);
lean_dec_ref(v_x_188_);
return v_res_192_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_193_, lean_object* v_keys_194_, lean_object* v_vals_195_, lean_object* v_heq_196_, lean_object* v_k_197_, lean_object* v_miss_198_, size_t v_i_199_){
_start:
{
lean_object* v___x_200_; 
v___x_200_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc_spec__0_spec__0_spec__1___redArg(v_keys_194_, v_vals_195_, v_k_197_, v_miss_198_, v_i_199_);
return v___x_200_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_201_, lean_object* v_keys_202_, lean_object* v_vals_203_, lean_object* v_heq_204_, lean_object* v_k_205_, lean_object* v_miss_206_, lean_object* v_i_207_){
_start:
{
size_t v_i_boxed_208_; lean_object* v_res_209_; 
v_i_boxed_208_ = lean_unbox_usize(v_i_207_);
lean_dec(v_i_207_);
v_res_209_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc_spec__0_spec__0_spec__1(v_00_u03b2_201_, v_keys_202_, v_vals_203_, v_heq_204_, v_k_205_, v_miss_206_, v_i_boxed_208_);
lean_dec(v_miss_206_);
lean_dec_ref(v_k_205_);
lean_dec_ref(v_vals_203_);
lean_dec_ref(v_keys_202_);
return v_res_209_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__0___redArg(lean_object* v_x_210_){
_start:
{
uint8_t v___x_211_; 
v___x_211_ = l_Lean_PersistentHashMap_Node_isEmpty___redArg(v_x_210_);
return v___x_211_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__0___redArg___boxed(lean_object* v_x_212_){
_start:
{
uint8_t v_res_213_; lean_object* v_r_214_; 
v_res_213_ = l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__0___redArg(v_x_212_);
lean_dec_ref(v_x_212_);
v_r_214_ = lean_box(v_res_213_);
return v_r_214_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__0(lean_object* v_00_u03b2_215_, lean_object* v_x_216_){
_start:
{
uint8_t v___x_217_; 
v___x_217_ = l_Lean_PersistentHashMap_Node_isEmpty___redArg(v_x_216_);
return v___x_217_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__0___boxed(lean_object* v_00_u03b2_218_, lean_object* v_x_219_){
_start:
{
uint8_t v_res_220_; lean_object* v_r_221_; 
v_res_220_ = l_Lean_PersistentHashMap_isEmpty___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__0(v_00_u03b2_218_, v_x_219_);
lean_dec_ref(v_x_219_);
v_r_221_ = lean_box(v_res_220_);
return v_r_221_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__10___redArg___lam__0(lean_object* v_x_222_, lean_object* v___y_223_, lean_object* v___y_224_, lean_object* v___y_225_, lean_object* v___y_226_, lean_object* v___y_227_, lean_object* v___y_228_, lean_object* v___y_229_, lean_object* v___y_230_, lean_object* v___y_231_, lean_object* v___y_232_, lean_object* v___y_233_){
_start:
{
lean_object* v___x_235_; 
lean_inc(v___y_229_);
lean_inc_ref(v___y_228_);
lean_inc(v___y_227_);
lean_inc_ref(v___y_226_);
lean_inc(v___y_225_);
lean_inc(v___y_224_);
lean_inc_ref(v___y_223_);
v___x_235_ = lean_apply_12(v_x_222_, v___y_223_, v___y_224_, v___y_225_, v___y_226_, v___y_227_, v___y_228_, v___y_229_, v___y_230_, v___y_231_, v___y_232_, v___y_233_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_235_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_235_);
lean_dec_ref(v___x_235_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__10___redArg___lam__0___boxed(lean_object* v_x_236_, lean_object* v___y_237_, lean_object* v___y_238_, lean_object* v___y_239_, lean_object* v___y_240_, lean_object* v___y_241_, lean_object* v___y_242_, lean_object* v___y_243_, lean_object* v___y_244_, lean_object* v___y_245_, lean_object* v___y_246_, lean_object* v___y_247_, lean_object* v___y_248_){
_start:
{
lean_object* v_res_249_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__10___redArg___lam__0(v_x_236_, v___y_237_, v___y_238_, v___y_239_, v___y_240_, v___y_241_, v___y_242_, v___y_243_, v___y_244_, v___y_245_, v___y_246_, v___y_247_);
v_res_249_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_249_, 0, _res.v0);
}
lean_dec(v___y_243_);
lean_dec_ref(v___y_242_);
lean_dec(v___y_241_);
lean_dec_ref(v___y_240_);
lean_dec(v___y_239_);
lean_dec(v___y_238_);
lean_dec_ref(v___y_237_);
return v_res_249_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__10___redArg(lean_object* v_mvarId_250_, lean_object* v_x_251_, lean_object* v___y_252_, lean_object* v___y_253_, lean_object* v___y_254_, lean_object* v___y_255_, lean_object* v___y_256_, lean_object* v___y_257_, lean_object* v___y_258_, lean_object* v___y_259_, lean_object* v___y_260_, lean_object* v___y_261_, lean_object* v___y_262_){
_start:
{
lean_object* v___f_264_; lean_object* v___y_265_; uint8_t v___y_266_; 
lean_inc(v___y_258_);
lean_inc_ref(v___y_257_);
lean_inc(v___y_256_);
lean_inc_ref(v___y_255_);
lean_inc(v___y_254_);
lean_inc(v___y_253_);
lean_inc_ref(v___y_252_);
v___f_264_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__10___redArg___lam__0___boxed), 13, 8);
lean_closure_set(v___f_264_, 0, v_x_251_);
lean_closure_set(v___f_264_, 1, v___y_252_);
lean_closure_set(v___f_264_, 2, v___y_253_);
lean_closure_set(v___f_264_, 3, v___y_254_);
lean_closure_set(v___f_264_, 4, v___y_255_);
lean_closure_set(v___f_264_, 5, v___y_256_);
lean_closure_set(v___f_264_, 6, v___y_257_);
lean_closure_set(v___f_264_, 7, v___y_258_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_250_, v___f_264_, v___y_259_, v___y_260_, v___y_261_, v___y_262_);
v___y_265_ = _res.v0;
v___y_266_ = _res.v1;
}
if (v___y_266_ == 0)
{
struct lean_results_1 _res = {v___y_265_, v___y_266_};
return _res;
}
else
{
uint8_t v_tag_267_; 
v_tag_267_ = 1;
struct lean_results_1 _res = {v___y_265_, v_tag_267_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__10___redArg___boxed(lean_object* v_mvarId_268_, lean_object* v_x_269_, lean_object* v___y_270_, lean_object* v___y_271_, lean_object* v___y_272_, lean_object* v___y_273_, lean_object* v___y_274_, lean_object* v___y_275_, lean_object* v___y_276_, lean_object* v___y_277_, lean_object* v___y_278_, lean_object* v___y_279_, lean_object* v___y_280_, lean_object* v___y_281_){
_start:
{
lean_object* v_res_282_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__10___redArg(v_mvarId_268_, v_x_269_, v___y_270_, v___y_271_, v___y_272_, v___y_273_, v___y_274_, v___y_275_, v___y_276_, v___y_277_, v___y_278_, v___y_279_, v___y_280_);
v_res_282_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_282_, 0, _res.v0);
}
lean_dec(v___y_280_);
lean_dec_ref(v___y_279_);
lean_dec(v___y_278_);
lean_dec_ref(v___y_277_);
lean_dec(v___y_276_);
lean_dec_ref(v___y_275_);
lean_dec(v___y_274_);
lean_dec_ref(v___y_273_);
lean_dec(v___y_272_);
lean_dec(v___y_271_);
lean_dec_ref(v___y_270_);
return v_res_282_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__10(lean_object* v_00_u03b1_283_, lean_object* v_mvarId_284_, lean_object* v_x_285_, lean_object* v___y_286_, lean_object* v___y_287_, lean_object* v___y_288_, lean_object* v___y_289_, lean_object* v___y_290_, lean_object* v___y_291_, lean_object* v___y_292_, lean_object* v___y_293_, lean_object* v___y_294_, lean_object* v___y_295_, lean_object* v___y_296_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__10___redArg(v_mvarId_284_, v_x_285_, v___y_286_, v___y_287_, v___y_288_, v___y_289_, v___y_290_, v___y_291_, v___y_292_, v___y_293_, v___y_294_, v___y_295_, v___y_296_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__10___boxed(lean_object* v_00_u03b1_300_, lean_object* v_mvarId_301_, lean_object* v_x_302_, lean_object* v___y_303_, lean_object* v___y_304_, lean_object* v___y_305_, lean_object* v___y_306_, lean_object* v___y_307_, lean_object* v___y_308_, lean_object* v___y_309_, lean_object* v___y_310_, lean_object* v___y_311_, lean_object* v___y_312_, lean_object* v___y_313_, lean_object* v___y_314_){
_start:
{
lean_object* v_res_315_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__10(v_00_u03b1_300_, v_mvarId_301_, v_x_302_, v___y_303_, v___y_304_, v___y_305_, v___y_306_, v___y_307_, v___y_308_, v___y_309_, v___y_310_, v___y_311_, v___y_312_, v___y_313_);
v_res_315_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_315_, 0, _res.v0);
}
lean_dec(v___y_313_);
lean_dec_ref(v___y_312_);
lean_dec(v___y_311_);
lean_dec_ref(v___y_310_);
lean_dec(v___y_309_);
lean_dec_ref(v___y_308_);
lean_dec(v___y_307_);
lean_dec_ref(v___y_306_);
lean_dec(v___y_305_);
lean_dec(v___y_304_);
lean_dec_ref(v___y_303_);
return v_res_315_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___lam__2(uint8_t v___x_316_, lean_object* v___f_317_, lean_object* v_____r_318_, lean_object* v___y_319_, lean_object* v___y_320_, lean_object* v___y_321_, lean_object* v___y_322_, lean_object* v___y_323_, lean_object* v___y_324_, lean_object* v___y_325_, lean_object* v___y_326_, lean_object* v___y_327_, lean_object* v___y_328_, lean_object* v___y_329_){
_start:
{
lean_object* v___x_331_; lean_object* v_caches_332_; lean_object* v_typeAnalysis_333_; lean_object* v_target_334_; lean_object* v_hypotheses_335_; lean_object* v_eprBvProblem_336_; lean_object* v___x_338_; uint8_t v_isShared_339_; uint8_t v_isSharedCheck_346_; 
v___x_331_ = lean_st_ref_take(v___y_320_);
v_caches_332_ = lean_ctor_get(v___x_331_, 0);
v_typeAnalysis_333_ = lean_ctor_get(v___x_331_, 1);
v_target_334_ = lean_ctor_get(v___x_331_, 2);
v_hypotheses_335_ = lean_ctor_get(v___x_331_, 3);
v_eprBvProblem_336_ = lean_ctor_get(v___x_331_, 4);
v_isSharedCheck_346_ = !lean_is_exclusive(v___x_331_);
if (v_isSharedCheck_346_ == 0)
{
v___x_338_ = v___x_331_;
v_isShared_339_ = v_isSharedCheck_346_;
goto v_resetjp_337_;
}
else
{
lean_inc(v_eprBvProblem_336_);
lean_inc(v_hypotheses_335_);
lean_inc(v_target_334_);
lean_inc(v_typeAnalysis_333_);
lean_inc(v_caches_332_);
lean_dec(v___x_331_);
v___x_338_ = lean_box(0);
v_isShared_339_ = v_isSharedCheck_346_;
goto v_resetjp_337_;
}
v_resetjp_337_:
{
lean_object* v___x_340_; lean_object* v___x_342_; 
v___x_340_ = lean_box(0);
if (v_isShared_339_ == 0)
{
v___x_342_ = v___x_338_;
goto v_reusejp_341_;
}
else
{
lean_object* v_reuseFailAlloc_345_; 
v_reuseFailAlloc_345_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_345_, 0, v_caches_332_);
lean_ctor_set(v_reuseFailAlloc_345_, 1, v_typeAnalysis_333_);
lean_ctor_set(v_reuseFailAlloc_345_, 2, v_target_334_);
lean_ctor_set(v_reuseFailAlloc_345_, 3, v_hypotheses_335_);
lean_ctor_set(v_reuseFailAlloc_345_, 4, v_eprBvProblem_336_);
v___x_342_ = v_reuseFailAlloc_345_;
goto v_reusejp_341_;
}
v_reusejp_341_:
{
lean_object* v___x_343_; lean_object* v___x_344_; 
lean_ctor_set_uint8(v___x_342_, sizeof(void*)*5, v___x_316_);
v___x_343_ = lean_st_ref_put(v___y_320_, v___x_342_);
lean_inc(v___y_329_);
lean_inc_ref(v___y_328_);
lean_inc(v___y_327_);
lean_inc_ref(v___y_326_);
lean_inc(v___y_325_);
lean_inc_ref(v___y_324_);
lean_inc(v___y_323_);
lean_inc_ref(v___y_322_);
lean_inc(v___y_321_);
lean_inc(v___y_320_);
lean_inc_ref(v___y_319_);
v___x_344_ = lean_apply_13(v___f_317_, v___x_340_, v___y_319_, v___y_320_, v___y_321_, v___y_322_, v___y_323_, v___y_324_, v___y_325_, v___y_326_, v___y_327_, v___y_328_, v___y_329_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_344_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_344_);
lean_dec_ref(v___x_344_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___lam__2___boxed(lean_object* v___x_347_, lean_object* v___f_348_, lean_object* v_____r_349_, lean_object* v___y_350_, lean_object* v___y_351_, lean_object* v___y_352_, lean_object* v___y_353_, lean_object* v___y_354_, lean_object* v___y_355_, lean_object* v___y_356_, lean_object* v___y_357_, lean_object* v___y_358_, lean_object* v___y_359_, lean_object* v___y_360_, lean_object* v___y_361_){
_start:
{
uint8_t v___x_70588__boxed_362_; lean_object* v_res_363_; 
v___x_70588__boxed_362_ = lean_unbox(v___x_347_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___lam__2(v___x_70588__boxed_362_, v___f_348_, v_____r_349_, v___y_350_, v___y_351_, v___y_352_, v___y_353_, v___y_354_, v___y_355_, v___y_356_, v___y_357_, v___y_358_, v___y_359_, v___y_360_);
v_res_363_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_363_, 0, _res.v0);
}
lean_dec(v___y_360_);
lean_dec_ref(v___y_359_);
lean_dec(v___y_358_);
lean_dec_ref(v___y_357_);
lean_dec(v___y_356_);
lean_dec_ref(v___y_355_);
lean_dec(v___y_354_);
lean_dec_ref(v___y_353_);
lean_dec(v___y_352_);
lean_dec(v___y_351_);
lean_dec_ref(v___y_350_);
return v_res_363_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__2_spec__3___redArg(lean_object* v_a_364_, lean_object* v_x_365_){
_start:
{
if (!lean_is_scalar(v_x_365_))
{
lean_object* v_key_367_; lean_object* v_value_368_; lean_object* v_tail_369_; uint8_t v___x_370_; 
v_key_367_ = lean_ctor_get(v_x_365_, 0);
v_value_368_ = lean_ctor_get(v_x_365_, 1);
v_tail_369_ = lean_ctor_get(v_x_365_, 2);
v___x_370_ = lean_nat_dec_eq(v_key_367_, v_a_364_);
if (v___x_370_ == 0)
{
v_x_365_ = v_tail_369_;
goto _start;
}
else
{
lean_object* v___x_372_; 
lean_inc(v_value_368_);
v___x_372_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_372_, 0, v_value_368_);
return v___x_372_;
}
}
else
{
lean_object* v___x_366_; 
v___x_366_ = lean_box(0);
return v___x_366_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__2_spec__3___redArg___boxed(lean_object* v_a_373_, lean_object* v_x_374_){
_start:
{
lean_object* v_res_375_; 
v_res_375_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__2_spec__3___redArg(v_a_373_, v_x_374_);
lean_dec(v_x_374_);
lean_dec(v_a_373_);
return v_res_375_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__2___redArg(lean_object* v_m_376_, lean_object* v_a_377_){
_start:
{
lean_object* v_buckets_378_; lean_object* v___x_379_; uint64_t v___x_380_; uint64_t v___x_381_; uint64_t v___x_382_; uint64_t v_fold_383_; uint64_t v___x_384_; uint64_t v___x_385_; uint64_t v___x_386_; size_t v___x_387_; size_t v___x_388_; size_t v___x_389_; size_t v___x_390_; size_t v___x_391_; lean_object* v___x_392_; lean_object* v___x_393_; 
v_buckets_378_ = lean_ctor_get(v_m_376_, 1);
v___x_379_ = lean_array_get_size(v_buckets_378_);
v___x_380_ = lean_uint64_of_nat(v_a_377_);
v___x_381_ = 32ULL;
v___x_382_ = lean_uint64_shift_right(v___x_380_, v___x_381_);
v_fold_383_ = lean_uint64_xor(v___x_380_, v___x_382_);
v___x_384_ = 16ULL;
v___x_385_ = lean_uint64_shift_right(v_fold_383_, v___x_384_);
v___x_386_ = lean_uint64_xor(v_fold_383_, v___x_385_);
v___x_387_ = lean_uint64_to_usize(v___x_386_);
v___x_388_ = lean_usize_of_nat(v___x_379_);
v___x_389_ = ((size_t)1ULL);
v___x_390_ = lean_usize_sub(v___x_388_, v___x_389_);
v___x_391_ = lean_usize_land(v___x_387_, v___x_390_);
v___x_392_ = lean_array_uget_borrowed(v_buckets_378_, v___x_391_);
v___x_393_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__2_spec__3___redArg(v_a_377_, v___x_392_);
return v___x_393_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__2___redArg___boxed(lean_object* v_m_394_, lean_object* v_a_395_){
_start:
{
lean_object* v_res_396_; 
v_res_396_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__2___redArg(v_m_394_, v_a_395_);
lean_dec(v_a_395_);
lean_dec_ref(v_m_394_);
return v_res_396_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__3_spec__5_spec__7_spec__14(lean_object* v_xs_397_, lean_object* v_v_398_, lean_object* v_i_399_){
_start:
{
lean_object* v___x_400_; uint8_t v___x_401_; 
v___x_400_ = lean_array_get_size(v_xs_397_);
v___x_401_ = lean_nat_dec_lt(v_i_399_, v___x_400_);
if (v___x_401_ == 0)
{
lean_object* v___x_402_; 
lean_dec(v_i_399_);
v___x_402_ = lean_box(0);
return v___x_402_;
}
else
{
lean_object* v___x_403_; size_t v___x_404_; size_t v___x_405_; uint8_t v___x_406_; 
v___x_403_ = lean_array_fget_borrowed(v_xs_397_, v_i_399_);
v___x_404_ = lean_ptr_addr(v___x_403_);
v___x_405_ = lean_ptr_addr(v_v_398_);
v___x_406_ = lean_usize_dec_eq(v___x_404_, v___x_405_);
if (v___x_406_ == 0)
{
lean_object* v___x_407_; lean_object* v___x_408_; 
v___x_407_ = lean_unsigned_to_nat(1u);
v___x_408_ = lean_nat_add(v_i_399_, v___x_407_);
lean_dec(v_i_399_);
v_i_399_ = v___x_408_;
goto _start;
}
else
{
lean_object* v___x_410_; 
v___x_410_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_410_, 0, v_i_399_);
return v___x_410_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__3_spec__5_spec__7_spec__14___boxed(lean_object* v_xs_411_, lean_object* v_v_412_, lean_object* v_i_413_){
_start:
{
lean_object* v_res_414_; 
v_res_414_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__3_spec__5_spec__7_spec__14(v_xs_411_, v_v_412_, v_i_413_);
lean_dec_ref(v_v_412_);
lean_dec_ref(v_xs_411_);
return v_res_414_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__3_spec__5_spec__7(lean_object* v_xs_415_, lean_object* v_v_416_){
_start:
{
lean_object* v___x_417_; lean_object* v___x_418_; 
v___x_417_ = lean_unsigned_to_nat(0u);
v___x_418_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__3_spec__5_spec__7_spec__14(v_xs_415_, v_v_416_, v___x_417_);
return v___x_418_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__3_spec__5_spec__7___boxed(lean_object* v_xs_419_, lean_object* v_v_420_){
_start:
{
lean_object* v_res_421_; 
v_res_421_ = l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__3_spec__5_spec__7(v_xs_419_, v_v_420_);
lean_dec_ref(v_v_420_);
lean_dec_ref(v_xs_419_);
return v_res_421_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__3_spec__5___redArg(lean_object* v_x_422_, size_t v_x_423_, lean_object* v_x_424_){
_start:
{
if (lean_ptr_tag(v_x_422_) == 0)
{
lean_object* v_es_425_; lean_object* v___x_426_; size_t v___x_427_; size_t v___x_428_; lean_object* v_j_429_; lean_object* v_entry_430_; 
v_es_425_ = lean_ctor_get(v_x_422_, 0);
v___x_426_ = lean_box(2);
v___x_427_ = ((size_t)31ULL);
v___x_428_ = lean_usize_land(v_x_423_, v___x_427_);
v_j_429_ = lean_usize_to_nat(v___x_428_);
v_entry_430_ = lean_array_get(v___x_426_, v_es_425_, v_j_429_);
switch(lean_obj_tag(v_entry_430_))
{
case 0:
{
lean_object* v_key_431_; size_t v___x_432_; size_t v___x_433_; uint8_t v___x_434_; 
v_key_431_ = lean_ctor_get(v_entry_430_, 0);
lean_inc(v_key_431_);
lean_dec_ref_known(v_entry_430_, 2);
v___x_432_ = lean_ptr_addr(v_x_424_);
v___x_433_ = lean_ptr_addr(v_key_431_);
lean_dec(v_key_431_);
v___x_434_ = lean_usize_dec_eq(v___x_432_, v___x_433_);
if (v___x_434_ == 0)
{
lean_dec(v_j_429_);
return v_x_422_;
}
else
{
lean_object* v___x_436_; uint8_t v_isShared_437_; uint8_t v_isSharedCheck_442_; 
lean_inc_ref(v_es_425_);
v_isSharedCheck_442_ = !lean_is_exclusive(v_x_422_);
if (v_isSharedCheck_442_ == 0)
{
lean_object* v_unused_443_; 
v_unused_443_ = lean_ctor_get(v_x_422_, 0);
lean_dec(v_unused_443_);
v___x_436_ = v_x_422_;
v_isShared_437_ = v_isSharedCheck_442_;
goto v_resetjp_435_;
}
else
{
lean_dec(v_x_422_);
v___x_436_ = lean_box(0);
v_isShared_437_ = v_isSharedCheck_442_;
goto v_resetjp_435_;
}
v_resetjp_435_:
{
lean_object* v___x_438_; lean_object* v___x_440_; 
v___x_438_ = lean_array_set(v_es_425_, v_j_429_, v___x_426_);
lean_dec(v_j_429_);
if (v_isShared_437_ == 0)
{
lean_ctor_set(v___x_436_, 0, v___x_438_);
v___x_440_ = v___x_436_;
goto v_reusejp_439_;
}
else
{
lean_object* v_reuseFailAlloc_441_; 
v_reuseFailAlloc_441_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_441_, 0, v___x_438_);
v___x_440_ = v_reuseFailAlloc_441_;
goto v_reusejp_439_;
}
v_reusejp_439_:
{
return v___x_440_;
}
}
}
}
case 1:
{
lean_object* v___x_445_; uint8_t v_isShared_446_; uint8_t v_isSharedCheck_478_; 
lean_inc_ref(v_es_425_);
v_isSharedCheck_478_ = !lean_is_exclusive(v_x_422_);
if (v_isSharedCheck_478_ == 0)
{
lean_object* v_unused_479_; 
v_unused_479_ = lean_ctor_get(v_x_422_, 0);
lean_dec(v_unused_479_);
v___x_445_ = v_x_422_;
v_isShared_446_ = v_isSharedCheck_478_;
goto v_resetjp_444_;
}
else
{
lean_dec(v_x_422_);
v___x_445_ = lean_box(0);
v_isShared_446_ = v_isSharedCheck_478_;
goto v_resetjp_444_;
}
v_resetjp_444_:
{
lean_object* v_node_447_; lean_object* v___x_449_; uint8_t v_isShared_450_; uint8_t v_isSharedCheck_477_; 
v_node_447_ = lean_ctor_get(v_entry_430_, 0);
v_isSharedCheck_477_ = !lean_is_exclusive(v_entry_430_);
if (v_isSharedCheck_477_ == 0)
{
v___x_449_ = v_entry_430_;
v_isShared_450_ = v_isSharedCheck_477_;
goto v_resetjp_448_;
}
else
{
lean_inc(v_node_447_);
lean_dec(v_entry_430_);
v___x_449_ = lean_box(0);
v_isShared_450_ = v_isSharedCheck_477_;
goto v_resetjp_448_;
}
v_resetjp_448_:
{
size_t v___x_451_; lean_object* v_entries_452_; size_t v___x_453_; lean_object* v_newNode_454_; lean_object* v___x_455_; 
v___x_451_ = ((size_t)5ULL);
v_entries_452_ = lean_array_set(v_es_425_, v_j_429_, v___x_426_);
v___x_453_ = lean_usize_shift_right(v_x_423_, v___x_451_);
v_newNode_454_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__3_spec__5___redArg(v_node_447_, v___x_453_, v_x_424_);
lean_inc_ref(v_newNode_454_);
v___x_455_ = l_Lean_PersistentHashMap_isUnaryNode___redArg(v_newNode_454_);
if (!lean_is_scalar(v___x_455_))
{
lean_object* v_val_463_; lean_object* v_fst_464_; lean_object* v_snd_465_; lean_object* v___x_467_; uint8_t v_isShared_468_; uint8_t v_isSharedCheck_476_; 
lean_dec_ref(v_newNode_454_);
lean_del_object(v___x_449_);
v_val_463_ = lean_ctor_get(v___x_455_, 0);
lean_inc(v_val_463_);
lean_dec_ref_known(v___x_455_, 1);
v_fst_464_ = lean_ctor_get(v_val_463_, 0);
v_snd_465_ = lean_ctor_get(v_val_463_, 1);
v_isSharedCheck_476_ = !lean_is_exclusive(v_val_463_);
if (v_isSharedCheck_476_ == 0)
{
v___x_467_ = v_val_463_;
v_isShared_468_ = v_isSharedCheck_476_;
goto v_resetjp_466_;
}
else
{
lean_inc(v_snd_465_);
lean_inc(v_fst_464_);
lean_dec(v_val_463_);
v___x_467_ = lean_box(0);
v_isShared_468_ = v_isSharedCheck_476_;
goto v_resetjp_466_;
}
v_resetjp_466_:
{
lean_object* v___x_470_; 
if (v_isShared_468_ == 0)
{
v___x_470_ = v___x_467_;
goto v_reusejp_469_;
}
else
{
lean_object* v_reuseFailAlloc_475_; 
v_reuseFailAlloc_475_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_475_, 0, v_fst_464_);
lean_ctor_set(v_reuseFailAlloc_475_, 1, v_snd_465_);
v___x_470_ = v_reuseFailAlloc_475_;
goto v_reusejp_469_;
}
v_reusejp_469_:
{
lean_object* v___x_471_; lean_object* v___x_473_; 
v___x_471_ = lean_array_set(v_entries_452_, v_j_429_, v___x_470_);
lean_dec(v_j_429_);
if (v_isShared_446_ == 0)
{
lean_ctor_set(v___x_445_, 0, v___x_471_);
v___x_473_ = v___x_445_;
goto v_reusejp_472_;
}
else
{
lean_object* v_reuseFailAlloc_474_; 
v_reuseFailAlloc_474_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_474_, 0, v___x_471_);
v___x_473_ = v_reuseFailAlloc_474_;
goto v_reusejp_472_;
}
v_reusejp_472_:
{
return v___x_473_;
}
}
}
}
else
{
lean_object* v___x_457_; 
if (v_isShared_450_ == 0)
{
lean_ctor_set(v___x_449_, 0, v_newNode_454_);
v___x_457_ = v___x_449_;
goto v_reusejp_456_;
}
else
{
lean_object* v_reuseFailAlloc_462_; 
v_reuseFailAlloc_462_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_462_, 0, v_newNode_454_);
v___x_457_ = v_reuseFailAlloc_462_;
goto v_reusejp_456_;
}
v_reusejp_456_:
{
lean_object* v___x_458_; lean_object* v___x_460_; 
v___x_458_ = lean_array_set(v_entries_452_, v_j_429_, v___x_457_);
lean_dec(v_j_429_);
if (v_isShared_446_ == 0)
{
lean_ctor_set(v___x_445_, 0, v___x_458_);
v___x_460_ = v___x_445_;
goto v_reusejp_459_;
}
else
{
lean_object* v_reuseFailAlloc_461_; 
v_reuseFailAlloc_461_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_461_, 0, v___x_458_);
v___x_460_ = v_reuseFailAlloc_461_;
goto v_reusejp_459_;
}
v_reusejp_459_:
{
return v___x_460_;
}
}
}
}
}
}
case 2:
{
lean_dec(v_j_429_);
return v_x_422_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_480_; lean_object* v_vs_481_; lean_object* v___x_483_; uint8_t v_isShared_484_; uint8_t v_isSharedCheck_495_; 
v_ks_480_ = lean_ctor_get(v_x_422_, 0);
v_vs_481_ = lean_ctor_get(v_x_422_, 1);
v_isSharedCheck_495_ = !lean_is_exclusive(v_x_422_);
if (v_isSharedCheck_495_ == 0)
{
v___x_483_ = v_x_422_;
v_isShared_484_ = v_isSharedCheck_495_;
goto v_resetjp_482_;
}
else
{
lean_inc(v_vs_481_);
lean_inc(v_ks_480_);
lean_dec(v_x_422_);
v___x_483_ = lean_box(0);
v_isShared_484_ = v_isSharedCheck_495_;
goto v_resetjp_482_;
}
v_resetjp_482_:
{
lean_object* v___x_485_; 
v___x_485_ = l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__3_spec__5_spec__7(v_ks_480_, v_x_424_);
if (!lean_is_scalar(v___x_485_))
{
lean_object* v_val_489_; lean_object* v_keys_x27_490_; lean_object* v_vals_x27_491_; lean_object* v___x_493_; 
v_val_489_ = lean_ctor_get(v___x_485_, 0);
lean_inc_n(v_val_489_, 2);
lean_dec_ref_known(v___x_485_, 1);
v_keys_x27_490_ = l_Array_eraseIdx___redArg(v_ks_480_, v_val_489_);
v_vals_x27_491_ = l_Array_eraseIdx___redArg(v_vs_481_, v_val_489_);
if (v_isShared_484_ == 0)
{
lean_ctor_set(v___x_483_, 1, v_vals_x27_491_);
lean_ctor_set(v___x_483_, 0, v_keys_x27_490_);
v___x_493_ = v___x_483_;
goto v_reusejp_492_;
}
else
{
lean_object* v_reuseFailAlloc_494_; 
v_reuseFailAlloc_494_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_494_, 0, v_keys_x27_490_);
lean_ctor_set(v_reuseFailAlloc_494_, 1, v_vals_x27_491_);
v___x_493_ = v_reuseFailAlloc_494_;
goto v_reusejp_492_;
}
v_reusejp_492_:
{
return v___x_493_;
}
}
else
{
lean_object* v___x_487_; 
if (v_isShared_484_ == 0)
{
v___x_487_ = v___x_483_;
goto v_reusejp_486_;
}
else
{
lean_object* v_reuseFailAlloc_488_; 
v_reuseFailAlloc_488_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_488_, 0, v_ks_480_);
lean_ctor_set(v_reuseFailAlloc_488_, 1, v_vs_481_);
v___x_487_ = v_reuseFailAlloc_488_;
goto v_reusejp_486_;
}
v_reusejp_486_:
{
return v___x_487_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__3_spec__5___redArg___boxed(lean_object* v_x_496_, lean_object* v_x_497_, lean_object* v_x_498_){
_start:
{
size_t v_x_70730__boxed_499_; lean_object* v_res_500_; 
v_x_70730__boxed_499_ = lean_unbox_usize(v_x_497_);
lean_dec(v_x_497_);
v_res_500_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__3_spec__5___redArg(v_x_496_, v_x_70730__boxed_499_, v_x_498_);
lean_dec_ref(v_x_498_);
return v_res_500_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__3___redArg(lean_object* v_x_501_, lean_object* v_x_502_){
_start:
{
size_t v___x_503_; size_t v___x_504_; size_t v___x_505_; uint64_t v___x_506_; size_t v_h_507_; lean_object* v___x_508_; 
v___x_503_ = lean_ptr_addr(v_x_502_);
v___x_504_ = ((size_t)3ULL);
v___x_505_ = lean_usize_shift_right(v___x_503_, v___x_504_);
v___x_506_ = lean_usize_to_uint64(v___x_505_);
v_h_507_ = lean_uint64_to_usize(v___x_506_);
v___x_508_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__3_spec__5___redArg(v_x_501_, v_h_507_, v_x_502_);
return v___x_508_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__3___redArg___boxed(lean_object* v_x_509_, lean_object* v_x_510_){
_start:
{
lean_object* v_res_511_; 
v_res_511_ = l_Lean_PersistentHashMap_erase___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__3___redArg(v_x_509_, v_x_510_);
lean_dec_ref(v_x_510_);
return v_res_511_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___lam__0(uint8_t v___x_512_, lean_object* v_x_513_, lean_object* v___y_514_, lean_object* v___y_515_, lean_object* v___y_516_, lean_object* v___y_517_, lean_object* v___y_518_, lean_object* v___y_519_, lean_object* v___y_520_, lean_object* v___y_521_, lean_object* v___y_522_){
_start:
{
lean_object* v___x_524_; uint8_t v_tag_525_; 
v___x_524_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_524_, 0, v___x_512_);
lean_ctor_set_uint8(v___x_524_, 1, v___x_512_);
v_tag_525_ = 0;
struct lean_results_1 _res = {v___x_524_, v_tag_525_};
return _res;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___lam__0___boxed(lean_object* v___x_526_, lean_object* v_x_527_, lean_object* v___y_528_, lean_object* v___y_529_, lean_object* v___y_530_, lean_object* v___y_531_, lean_object* v___y_532_, lean_object* v___y_533_, lean_object* v___y_534_, lean_object* v___y_535_, lean_object* v___y_536_, lean_object* v___y_537_){
_start:
{
uint8_t v___x_70886__boxed_538_; lean_object* v_res_539_; 
v___x_70886__boxed_538_ = lean_unbox(v___x_526_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___lam__0(v___x_70886__boxed_538_, v_x_527_, v___y_528_, v___y_529_, v___y_530_, v___y_531_, v___y_532_, v___y_533_, v___y_534_, v___y_535_, v___y_536_);
v_res_539_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_539_, 0, _res.v0);
}
lean_dec(v___y_536_);
lean_dec_ref(v___y_535_);
lean_dec(v___y_534_);
lean_dec_ref(v___y_533_);
lean_dec(v___y_532_);
lean_dec_ref(v___y_531_);
lean_dec(v___y_530_);
lean_dec_ref(v___y_529_);
lean_dec(v___y_528_);
lean_dec_ref(v_x_527_);
return v_res_539_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___lam__1(lean_object* v_snd_540_, lean_object* v_a_541_, lean_object* v___x_542_, lean_object* v_____r_543_, lean_object* v___y_544_, lean_object* v___y_545_, lean_object* v___y_546_, lean_object* v___y_547_, lean_object* v___y_548_, lean_object* v___y_549_, lean_object* v___y_550_, lean_object* v___y_551_, lean_object* v___y_552_, lean_object* v___y_553_, lean_object* v___y_554_){
_start:
{
lean_object* v___x_556_; lean_object* v___x_557_; lean_object* v___x_558_; uint8_t v_tag_559_; 
v___x_556_ = lean_array_push(v_snd_540_, v_a_541_);
v___x_557_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_557_, 0, v___x_542_);
lean_ctor_set(v___x_557_, 1, v___x_556_);
v___x_558_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_558_, 0, v___x_557_);
v_tag_559_ = 0;
struct lean_results_1 _res = {v___x_558_, v_tag_559_};
return _res;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___lam__1___boxed(lean_object* v_snd_560_, lean_object* v_a_561_, lean_object* v___x_562_, lean_object* v_____r_563_, lean_object* v___y_564_, lean_object* v___y_565_, lean_object* v___y_566_, lean_object* v___y_567_, lean_object* v___y_568_, lean_object* v___y_569_, lean_object* v___y_570_, lean_object* v___y_571_, lean_object* v___y_572_, lean_object* v___y_573_, lean_object* v___y_574_, lean_object* v___y_575_){
_start:
{
lean_object* v_res_576_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___lam__1(v_snd_560_, v_a_561_, v___x_562_, v_____r_563_, v___y_564_, v___y_565_, v___y_566_, v___y_567_, v___y_568_, v___y_569_, v___y_570_, v___y_571_, v___y_572_, v___y_573_, v___y_574_);
v_res_576_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_576_, 0, _res.v0);
}
lean_dec(v___y_574_);
lean_dec_ref(v___y_573_);
lean_dec(v___y_572_);
lean_dec_ref(v___y_571_);
lean_dec(v___y_570_);
lean_dec_ref(v___y_569_);
lean_dec(v___y_568_);
lean_dec_ref(v___y_567_);
lean_dec(v___y_566_);
lean_dec(v___y_565_);
lean_dec_ref(v___y_564_);
return v_res_576_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__1_spec__1(lean_object* v_msgData_577_, lean_object* v___y_578_, lean_object* v___y_579_, lean_object* v___y_580_, lean_object* v___y_581_){
_start:
{
lean_object* v___x_583_; lean_object* v_env_584_; uint8_t v___x_585_; lean_object* v_env_586_; lean_object* v___x_587_; lean_object* v_toCold_588_; lean_object* v_mctx_589_; lean_object* v_lctx_590_; lean_object* v_options_591_; lean_object* v___x_592_; lean_object* v___x_593_; uint8_t v_tag_594_; 
v___x_583_ = lean_st_ref_get(v___y_581_);
v_env_584_ = lean_ctor_get(v___x_583_, 0);
lean_inc_ref(v_env_584_);
lean_dec(v___x_583_);
v___x_585_ = 0;
v_env_586_ = l_Lean_Environment_setRecordingDeps(v_env_584_, v___x_585_);
v___x_587_ = lean_st_ref_get(v___y_579_);
v_toCold_588_ = lean_ctor_get(v___y_580_, 0);
v_mctx_589_ = lean_ctor_get(v___x_587_, 0);
lean_inc_ref(v_mctx_589_);
lean_dec(v___x_587_);
v_lctx_590_ = lean_ctor_get(v___y_578_, 2);
v_options_591_ = lean_ctor_get(v_toCold_588_, 2);
lean_inc_ref(v_options_591_);
lean_inc_ref(v_lctx_590_);
v___x_592_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_592_, 0, v_env_586_);
lean_ctor_set(v___x_592_, 1, v_mctx_589_);
lean_ctor_set(v___x_592_, 2, v_lctx_590_);
lean_ctor_set(v___x_592_, 3, v_options_591_);
v___x_593_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_593_, 0, v___x_592_);
lean_ctor_set(v___x_593_, 1, v_msgData_577_);
v_tag_594_ = 0;
struct lean_results_1 _res = {v___x_593_, v_tag_594_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__1_spec__1___boxed(lean_object* v_msgData_595_, lean_object* v___y_596_, lean_object* v___y_597_, lean_object* v___y_598_, lean_object* v___y_599_, lean_object* v___y_600_){
_start:
{
lean_object* v_res_601_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__1_spec__1(v_msgData_595_, v___y_596_, v___y_597_, v___y_598_, v___y_599_);
v_res_601_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_601_, 0, _res.v0);
}
lean_dec(v___y_599_);
lean_dec_ref(v___y_598_);
lean_dec(v___y_597_);
lean_dec_ref(v___y_596_);
return v_res_601_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__1___redArg(lean_object* v_cls_605_, lean_object* v_msg_606_, lean_object* v___y_607_, lean_object* v___y_608_, lean_object* v___y_609_, lean_object* v___y_610_){
_start:
{
lean_object* v_ref_612_; lean_object* v___y_613_; uint8_t v___y_614_; lean_object* v___x_615_; lean_object* v_traceState_616_; lean_object* v_env_617_; lean_object* v_nextMacroScope_618_; lean_object* v_ngen_619_; lean_object* v_auxDeclNGen_620_; lean_object* v_cache_621_; lean_object* v_recordedDeps_622_; lean_object* v_messages_623_; lean_object* v_infoState_624_; lean_object* v_snapshotTasks_625_; lean_object* v___x_627_; uint8_t v_isShared_628_; uint8_t v_isSharedCheck_653_; 
v_ref_612_ = lean_ctor_get(v___y_609_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__1_spec__1(v_msg_606_, v___y_607_, v___y_608_, v___y_609_, v___y_610_);
v___y_613_ = _res.v0;
v___y_614_ = _res.v1;
}
v___x_615_ = lean_st_ref_take(v___y_610_);
v_traceState_616_ = lean_ctor_get(v___x_615_, 4);
v_env_617_ = lean_ctor_get(v___x_615_, 0);
v_nextMacroScope_618_ = lean_ctor_get(v___x_615_, 1);
v_ngen_619_ = lean_ctor_get(v___x_615_, 2);
v_auxDeclNGen_620_ = lean_ctor_get(v___x_615_, 3);
v_cache_621_ = lean_ctor_get(v___x_615_, 5);
v_recordedDeps_622_ = lean_ctor_get(v___x_615_, 6);
v_messages_623_ = lean_ctor_get(v___x_615_, 7);
v_infoState_624_ = lean_ctor_get(v___x_615_, 8);
v_snapshotTasks_625_ = lean_ctor_get(v___x_615_, 9);
v_isSharedCheck_653_ = !lean_is_exclusive(v___x_615_);
if (v_isSharedCheck_653_ == 0)
{
v___x_627_ = v___x_615_;
v_isShared_628_ = v_isSharedCheck_653_;
goto v_resetjp_626_;
}
else
{
lean_inc(v_snapshotTasks_625_);
lean_inc(v_infoState_624_);
lean_inc(v_messages_623_);
lean_inc(v_recordedDeps_622_);
lean_inc(v_cache_621_);
lean_inc(v_traceState_616_);
lean_inc(v_auxDeclNGen_620_);
lean_inc(v_ngen_619_);
lean_inc(v_nextMacroScope_618_);
lean_inc(v_env_617_);
lean_dec(v___x_615_);
v___x_627_ = lean_box(0);
v_isShared_628_ = v_isSharedCheck_653_;
goto v_resetjp_626_;
}
v_resetjp_626_:
{
uint64_t v_tid_629_; lean_object* v_traces_630_; lean_object* v___x_632_; uint8_t v_isShared_633_; uint8_t v_isSharedCheck_652_; 
v_tid_629_ = lean_ctor_get_uint64(v_traceState_616_, sizeof(void*)*1);
v_traces_630_ = lean_ctor_get(v_traceState_616_, 0);
v_isSharedCheck_652_ = !lean_is_exclusive(v_traceState_616_);
if (v_isSharedCheck_652_ == 0)
{
v___x_632_ = v_traceState_616_;
v_isShared_633_ = v_isSharedCheck_652_;
goto v_resetjp_631_;
}
else
{
lean_inc(v_traces_630_);
lean_dec(v_traceState_616_);
v___x_632_ = lean_box(0);
v_isShared_633_ = v_isSharedCheck_652_;
goto v_resetjp_631_;
}
v_resetjp_631_:
{
lean_object* v___x_634_; lean_object* v___x_635_; double v___x_636_; uint8_t v___x_637_; lean_object* v___x_638_; lean_object* v___x_639_; lean_object* v___x_640_; lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v___x_645_; 
v___x_634_ = lean_box(0);
v___x_635_ = lean_box(0);
v___x_636_ = lean_float_of_bits(0ULL);
v___x_637_ = 0;
v___x_638_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__1___redArg___closed__0));
v___x_639_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_639_, 0, v_cls_605_);
lean_ctor_set(v___x_639_, 1, v___x_635_);
lean_ctor_set(v___x_639_, 2, v___x_638_);
lean_ctor_set_float(v___x_639_, sizeof(void*)*3, v___x_636_);
lean_ctor_set_float(v___x_639_, sizeof(void*)*3 + 8, v___x_636_);
lean_ctor_set_uint8(v___x_639_, sizeof(void*)*3 + 16, v___x_637_);
v___x_640_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__1___redArg___closed__1));
v___x_641_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_641_, 0, v___x_639_);
lean_ctor_set(v___x_641_, 1, v___y_613_);
lean_ctor_set(v___x_641_, 2, v___x_640_);
lean_inc(v_ref_612_);
v___x_642_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_642_, 0, v_ref_612_);
lean_ctor_set(v___x_642_, 1, v___x_641_);
v___x_643_ = l_Lean_PersistentArray_push___redArg(v_traces_630_, v___x_642_);
if (v_isShared_633_ == 0)
{
lean_ctor_set(v___x_632_, 0, v___x_643_);
v___x_645_ = v___x_632_;
goto v_reusejp_644_;
}
else
{
lean_object* v_reuseFailAlloc_651_; 
v_reuseFailAlloc_651_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_651_, 0, v___x_643_);
lean_ctor_set_uint64(v_reuseFailAlloc_651_, sizeof(void*)*1, v_tid_629_);
v___x_645_ = v_reuseFailAlloc_651_;
goto v_reusejp_644_;
}
v_reusejp_644_:
{
lean_object* v___x_647_; 
if (v_isShared_628_ == 0)
{
lean_ctor_set(v___x_627_, 4, v___x_645_);
v___x_647_ = v___x_627_;
goto v_reusejp_646_;
}
else
{
lean_object* v_reuseFailAlloc_650_; 
v_reuseFailAlloc_650_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_650_, 0, v_env_617_);
lean_ctor_set(v_reuseFailAlloc_650_, 1, v_nextMacroScope_618_);
lean_ctor_set(v_reuseFailAlloc_650_, 2, v_ngen_619_);
lean_ctor_set(v_reuseFailAlloc_650_, 3, v_auxDeclNGen_620_);
lean_ctor_set(v_reuseFailAlloc_650_, 4, v___x_645_);
lean_ctor_set(v_reuseFailAlloc_650_, 5, v_cache_621_);
lean_ctor_set(v_reuseFailAlloc_650_, 6, v_recordedDeps_622_);
lean_ctor_set(v_reuseFailAlloc_650_, 7, v_messages_623_);
lean_ctor_set(v_reuseFailAlloc_650_, 8, v_infoState_624_);
lean_ctor_set(v_reuseFailAlloc_650_, 9, v_snapshotTasks_625_);
v___x_647_ = v_reuseFailAlloc_650_;
goto v_reusejp_646_;
}
v_reusejp_646_:
{
lean_object* v___x_648_; uint8_t v_tag_649_; 
v___x_648_ = lean_st_ref_put(v___y_610_, v___x_647_);
v_tag_649_ = 0;
struct lean_results_1 _res = {v___x_634_, v_tag_649_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__1___redArg___boxed(lean_object* v_cls_654_, lean_object* v_msg_655_, lean_object* v___y_656_, lean_object* v___y_657_, lean_object* v___y_658_, lean_object* v___y_659_, lean_object* v___y_660_){
_start:
{
lean_object* v_res_661_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__1___redArg(v_cls_654_, v_msg_655_, v___y_656_, v___y_657_, v___y_658_, v___y_659_);
v_res_661_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_661_, 0, _res.v0);
}
lean_dec(v___y_659_);
lean_dec_ref(v___y_658_);
lean_dec(v___y_657_);
lean_dec_ref(v___y_656_);
return v_res_661_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___closed__5(void){
_start:
{
lean_object* v___x_671_; lean_object* v___x_672_; lean_object* v___x_673_; 
v___x_671_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___closed__2));
v___x_672_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___closed__4));
v___x_673_ = l_Lean_Name_append(v___x_672_, v___x_671_);
return v___x_673_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___closed__7(void){
_start:
{
lean_object* v___x_675_; lean_object* v___x_676_; 
v___x_675_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___closed__6));
v___x_676_ = l_Lean_stringToMessageData(v___x_675_);
return v___x_676_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg(lean_object* v_upperBound_677_, lean_object* v___x_678_, lean_object* v___x_679_, uint8_t v___x_680_, lean_object* v___x_681_, lean_object* v___x_682_, lean_object* v___x_683_, lean_object* v_a_684_, lean_object* v_b_685_, lean_object* v___y_686_, lean_object* v___y_687_, lean_object* v___y_688_, lean_object* v___y_689_, lean_object* v___y_690_, lean_object* v___y_691_, lean_object* v___y_692_, lean_object* v___y_693_, lean_object* v___y_694_, lean_object* v___y_695_, lean_object* v___y_696_){
_start:
{
lean_object* v___y_699_; lean_object* v___y_711_; uint8_t v___x_714_; 
v___x_714_ = lean_nat_dec_lt(v_a_684_, v_upperBound_677_);
if (v___x_714_ == 0)
{
uint8_t v_tag_715_; 
lean_dec(v_a_684_);
lean_dec_ref(v___x_683_);
lean_dec_ref(v___x_681_);
v_tag_715_ = 0;
struct lean_results_1 _res = {v_b_685_, v_tag_715_};
return _res;
}
else
{
lean_object* v_snd_716_; lean_object* v___x_718_; uint8_t v_isShared_719_; uint8_t v_isSharedCheck_775_; 
v_snd_716_ = lean_ctor_get(v_b_685_, 1);
v_isSharedCheck_775_ = !lean_is_exclusive(v_b_685_);
if (v_isSharedCheck_775_ == 0)
{
lean_object* v_unused_776_; 
v_unused_776_ = lean_ctor_get(v_b_685_, 0);
lean_dec(v_unused_776_);
v___x_718_ = v_b_685_;
v_isShared_719_ = v_isSharedCheck_775_;
goto v_resetjp_717_;
}
else
{
lean_inc(v_snd_716_);
lean_dec(v_b_685_);
v___x_718_ = lean_box(0);
v_isShared_719_ = v_isSharedCheck_775_;
goto v_resetjp_717_;
}
v_resetjp_717_:
{
lean_object* v___x_720_; lean_object* v___f_721_; lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___y_725_; lean_object* v___x_772_; 
v___x_720_ = lean_box(v___x_680_);
v___f_721_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___lam__0___boxed), 12, 1);
lean_closure_set(v___f_721_, 0, v___x_720_);
v___x_722_ = lean_box(0);
v___x_723_ = lean_array_fget_borrowed(v___x_678_, v_a_684_);
v___x_772_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__2___redArg(v___x_682_, v_a_684_);
if (lean_obj_tag(v___x_772_) == 1)
{
lean_object* v_val_773_; lean_object* v___x_774_; 
v_val_773_ = lean_ctor_get(v___x_772_, 0);
lean_inc(v_val_773_);
lean_dec_ref_known(v___x_772_, 1);
lean_inc_ref(v___x_683_);
v___x_774_ = l_Lean_PersistentHashMap_erase___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__3___redArg(v___x_683_, v_val_773_);
lean_dec(v_val_773_);
v___y_725_ = v___x_774_;
goto v___jp_724_;
}
else
{
lean_dec(v___x_772_);
lean_inc_ref(v___x_683_);
v___y_725_ = v___x_683_;
goto v___jp_724_;
}
v___jp_724_:
{
lean_object* v_type_726_; uint32_t v___x_727_; lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___y_732_; uint8_t v___y_733_; 
v_type_726_ = lean_ctor_get(v___x_723_, 1);
v___x_727_ = lean_uint32_of_nat(v___x_679_);
v___x_728_ = lean_box_uint32(v___x_727_);
v___x_729_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___boxed), 13, 2);
lean_closure_set(v___x_729_, 0, v___x_728_);
lean_closure_set(v___x_729_, 1, v___y_725_);
v___x_730_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_730_, 0, v___x_729_);
lean_ctor_set(v___x_730_, 1, v___f_721_);
lean_inc_ref(v_type_726_);
v___x_731_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Simp_simp___boxed), 11, 1);
lean_closure_set(v___x_731_, 0, v_type_726_);
lean_inc_ref(v___x_681_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_SimpM_run_x27___redArg(v___x_731_, v___x_730_, v___x_681_, v___y_691_, v___y_692_, v___y_693_, v___y_694_, v___y_695_, v___y_696_);
v___y_732_ = _res.v0;
v___y_733_ = _res.v1;
}
if (v___y_733_ == 0)
{
lean_object* v___y_734_; uint8_t v___y_735_; 
lean_inc(v___x_723_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___redArg(v___x_723_, v___y_732_, v___y_692_, v___y_693_, v___y_694_, v___y_695_, v___y_696_);
v___y_734_ = _res.v0;
v___y_735_ = _res.v1;
}
if (v___y_735_ == 0)
{
lean_object* v_type_736_; lean_object* v_value_737_; uint8_t v___x_738_; 
v_type_736_ = lean_ctor_get(v___y_734_, 1);
v_value_737_ = lean_ctor_get(v___y_734_, 2);
v___x_738_ = l_Lean_Expr_isFalse(v_type_736_);
if (v___x_738_ == 0)
{
lean_object* v___f_739_; uint8_t v___x_740_; 
lean_del_object(v___x_718_);
lean_inc(v___y_734_);
lean_inc(v_snd_716_);
v___f_739_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___lam__1___boxed), 16, 3);
lean_closure_set(v___f_739_, 0, v_snd_716_);
lean_closure_set(v___f_739_, 1, v___y_734_);
lean_closure_set(v___f_739_, 2, v___x_722_);
v___x_740_ = lean_expr_eqv(v_type_726_, v_type_736_);
if (v___x_740_ == 0)
{
lean_object* v_toCold_741_; lean_object* v_options_742_; lean_object* v_inheritedTraceOptions_743_; uint8_t v_hasTrace_744_; lean_object* v___x_745_; lean_object* v___f_746_; 
lean_inc_ref(v_type_736_);
lean_dec(v___y_734_);
lean_dec(v_snd_716_);
v_toCold_741_ = lean_ctor_get(v___y_695_, 0);
v_options_742_ = lean_ctor_get(v_toCold_741_, 2);
v_inheritedTraceOptions_743_ = lean_ctor_get(v_toCold_741_, 11);
v_hasTrace_744_ = lean_ctor_get_uint8(v_options_742_, sizeof(void*)*1);
v___x_745_ = lean_box(v___x_714_);
lean_inc_ref(v___f_739_);
v___f_746_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___lam__2___boxed), 15, 2);
lean_closure_set(v___f_746_, 0, v___x_745_);
lean_closure_set(v___f_746_, 1, v___f_739_);
if (v_hasTrace_744_ == 0)
{
lean_dec_ref(v___f_739_);
lean_dec_ref(v_type_736_);
v___y_711_ = v___f_746_;
goto v___jp_710_;
}
else
{
lean_object* v___x_747_; lean_object* v___x_748_; uint8_t v___x_749_; 
v___x_747_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___closed__2));
v___x_748_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___closed__5, &l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___closed__5_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___closed__5);
v___x_749_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_743_, v_options_742_, v___x_748_);
if (v___x_749_ == 0)
{
lean_dec_ref(v___f_739_);
lean_dec_ref(v_type_736_);
v___y_711_ = v___f_746_;
goto v___jp_710_;
}
else
{
lean_object* v___x_750_; lean_object* v___x_751_; lean_object* v___x_752_; lean_object* v___x_753_; lean_object* v___x_754_; lean_object* v___y_755_; uint8_t v___y_756_; 
lean_dec_ref(v___f_746_);
lean_inc_ref(v_type_726_);
v___x_750_ = l_Lean_MessageData_ofExpr(v_type_726_);
v___x_751_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___closed__7, &l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___closed__7_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___closed__7);
v___x_752_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_752_, 0, v___x_750_);
lean_ctor_set(v___x_752_, 1, v___x_751_);
v___x_753_ = l_Lean_MessageData_ofExpr(v_type_736_);
v___x_754_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_754_, 0, v___x_752_);
lean_ctor_set(v___x_754_, 1, v___x_753_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__1___redArg(v___x_747_, v___x_754_, v___y_693_, v___y_694_, v___y_695_, v___y_696_);
v___y_755_ = _res.v0;
v___y_756_ = _res.v1;
}
if (v___y_756_ == 0)
{
lean_object* v___x_757_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___lam__2(v___x_714_, v___f_739_, v___y_755_, v___y_686_, v___y_687_, v___y_688_, v___y_689_, v___y_690_, v___y_691_, v___y_692_, v___y_693_, v___y_694_, v___y_695_, v___y_696_);
v___x_757_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_757_, 0, _res.v0);
}
v___y_699_ = v___x_757_;
goto v___jp_698_;
}
else
{
uint8_t v_tag_758_; 
lean_dec_ref(v___f_739_);
lean_dec(v_a_684_);
lean_dec_ref(v___x_683_);
lean_dec_ref(v___x_681_);
v_tag_758_ = 1;
struct lean_results_1 _res = {v___y_755_, v_tag_758_};
return _res;
}
}
}
}
else
{
lean_object* v___x_759_; lean_object* v___x_760_; 
lean_dec_ref(v___f_739_);
v___x_759_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___lam__1(v_snd_716_, v___y_734_, v___x_722_, v___x_759_, v___y_686_, v___y_687_, v___y_688_, v___y_689_, v___y_690_, v___y_691_, v___y_692_, v___y_693_, v___y_694_, v___y_695_, v___y_696_);
v___x_760_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_760_, 0, _res.v0);
}
v___y_699_ = v___x_760_;
goto v___jp_698_;
}
}
else
{
lean_object* v___y_761_; uint8_t v___y_762_; 
lean_inc_ref(v_value_737_);
lean_dec(v___y_734_);
lean_dec(v_a_684_);
lean_dec_ref(v___x_683_);
lean_dec_ref(v___x_681_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___redArg(v_value_737_, v___y_687_, v___y_688_, v___y_689_, v___y_690_, v___y_691_, v___y_692_, v___y_693_, v___y_694_, v___y_695_, v___y_696_);
v___y_761_ = _res.v0;
v___y_762_ = _res.v1;
}
if (v___y_762_ == 0)
{
lean_object* v___x_763_; lean_object* v___x_764_; lean_object* v___x_766_; 
lean_dec(v___y_761_);
v___x_763_ = lean_box(v___x_714_);
v___x_764_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_764_, 0, v___x_763_);
if (v_isShared_719_ == 0)
{
lean_ctor_set(v___x_718_, 0, v___x_764_);
v___x_766_ = v___x_718_;
goto v_reusejp_765_;
}
else
{
lean_object* v_reuseFailAlloc_768_; 
v_reuseFailAlloc_768_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_768_, 0, v___x_764_);
lean_ctor_set(v_reuseFailAlloc_768_, 1, v_snd_716_);
v___x_766_ = v_reuseFailAlloc_768_;
goto v_reusejp_765_;
}
v_reusejp_765_:
{
uint8_t v_tag_767_; 
v_tag_767_ = 0;
struct lean_results_1 _res = {v___x_766_, v_tag_767_};
return _res;
}
}
else
{
uint8_t v_tag_769_; 
lean_del_object(v___x_718_);
lean_dec(v_snd_716_);
v_tag_769_ = 1;
struct lean_results_1 _res = {v___y_761_, v_tag_769_};
return _res;
}
}
}
else
{
uint8_t v_tag_770_; 
lean_del_object(v___x_718_);
lean_dec(v_snd_716_);
lean_dec(v_a_684_);
lean_dec_ref(v___x_683_);
lean_dec_ref(v___x_681_);
v_tag_770_ = 1;
struct lean_results_1 _res = {v___y_734_, v_tag_770_};
return _res;
}
}
else
{
uint8_t v_tag_771_; 
lean_del_object(v___x_718_);
lean_dec(v_snd_716_);
lean_dec(v_a_684_);
lean_dec_ref(v___x_683_);
lean_dec_ref(v___x_681_);
v_tag_771_ = 1;
struct lean_results_1 _res = {v___y_732_, v_tag_771_};
return _res;
}
}
}
}
v___jp_698_:
{
if (lean_ptr_tag(v___y_699_) == 0)
{
lean_object* v_a_700_; 
v_a_700_ = lean_ctor_get(v___y_699_, 0);
lean_inc(v_a_700_);
lean_dec_ref_known(v___y_699_, 1);
if (lean_obj_tag(v_a_700_) == 0)
{
lean_object* v_a_701_; uint8_t v_tag_702_; 
lean_dec(v_a_684_);
lean_dec_ref(v___x_683_);
lean_dec_ref(v___x_681_);
v_a_701_ = lean_ctor_get(v_a_700_, 0);
lean_inc(v_a_701_);
lean_dec_ref_known(v_a_700_, 1);
v_tag_702_ = 0;
struct lean_results_1 _res = {v_a_701_, v_tag_702_};
return _res;
}
else
{
lean_object* v_a_703_; lean_object* v___x_704_; lean_object* v___x_705_; 
v_a_703_ = lean_ctor_get(v_a_700_, 0);
lean_inc(v_a_703_);
lean_dec_ref_known(v_a_700_, 1);
v___x_704_ = lean_unsigned_to_nat(1u);
v___x_705_ = lean_nat_add(v_a_684_, v___x_704_);
lean_dec(v_a_684_);
v_a_684_ = v___x_705_;
v_b_685_ = v_a_703_;
goto _start;
}
}
else
{
lean_object* v_a_708_; uint8_t v_tag_709_; 
lean_dec(v_a_684_);
lean_dec_ref(v___x_683_);
lean_dec_ref(v___x_681_);
v_a_708_ = lean_ctor_get(v___y_699_, 0);
lean_inc(v_a_708_);
lean_dec_ref_known(v___y_699_, 1);
v_tag_709_ = 1;
struct lean_results_1 _res = {v_a_708_, v_tag_709_};
return _res;
}
}
v___jp_710_:
{
lean_object* v___x_712_; lean_object* v___x_713_; 
v___x_712_ = lean_box(0);
lean_inc(v___y_696_);
lean_inc_ref(v___y_695_);
lean_inc(v___y_694_);
lean_inc_ref(v___y_693_);
lean_inc(v___y_692_);
lean_inc_ref(v___y_691_);
lean_inc(v___y_690_);
lean_inc_ref(v___y_689_);
lean_inc(v___y_688_);
lean_inc(v___y_687_);
lean_inc_ref(v___y_686_);
v___x_713_ = lean_apply_13(v___y_711_, v___x_712_, v___y_686_, v___y_687_, v___y_688_, v___y_689_, v___y_690_, v___y_691_, v___y_692_, v___y_693_, v___y_694_, v___y_695_, v___y_696_, lean_box(0));
v___y_699_ = v___x_713_;
goto v___jp_698_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___boxed(lean_object** _args){
lean_object* v_upperBound_777_ = _args[0];
lean_object* v___x_778_ = _args[1];
lean_object* v___x_779_ = _args[2];
lean_object* v___x_780_ = _args[3];
lean_object* v___x_781_ = _args[4];
lean_object* v___x_782_ = _args[5];
lean_object* v___x_783_ = _args[6];
lean_object* v_a_784_ = _args[7];
lean_object* v_b_785_ = _args[8];
lean_object* v___y_786_ = _args[9];
lean_object* v___y_787_ = _args[10];
lean_object* v___y_788_ = _args[11];
lean_object* v___y_789_ = _args[12];
lean_object* v___y_790_ = _args[13];
lean_object* v___y_791_ = _args[14];
lean_object* v___y_792_ = _args[15];
lean_object* v___y_793_ = _args[16];
lean_object* v___y_794_ = _args[17];
lean_object* v___y_795_ = _args[18];
lean_object* v___y_796_ = _args[19];
lean_object* v___y_797_ = _args[20];
_start:
{
uint8_t v___x_71145__boxed_798_; lean_object* v_res_799_; 
v___x_71145__boxed_798_ = lean_unbox(v___x_780_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg(v_upperBound_777_, v___x_778_, v___x_779_, v___x_71145__boxed_798_, v___x_781_, v___x_782_, v___x_783_, v_a_784_, v_b_785_, v___y_786_, v___y_787_, v___y_788_, v___y_789_, v___y_790_, v___y_791_, v___y_792_, v___y_793_, v___y_794_, v___y_795_, v___y_796_);
v_res_799_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_799_, 0, _res.v0);
}
lean_dec(v___y_796_);
lean_dec_ref(v___y_795_);
lean_dec(v___y_794_);
lean_dec_ref(v___y_793_);
lean_dec(v___y_792_);
lean_dec_ref(v___y_791_);
lean_dec(v___y_790_);
lean_dec_ref(v___y_789_);
lean_dec(v___y_788_);
lean_dec(v___y_787_);
lean_dec_ref(v___y_786_);
lean_dec_ref(v___x_782_);
lean_dec(v___x_779_);
lean_dec_ref(v___x_778_);
lean_dec(v_upperBound_777_);
return v_res_799_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__5_spec__8___redArg(lean_object* v_a_800_, lean_object* v_x_801_){
_start:
{
if (!lean_is_scalar(v_x_801_))
{
lean_object* v_key_803_; lean_object* v_tail_804_; size_t v___x_805_; size_t v___x_806_; uint8_t v___x_807_; 
v_key_803_ = lean_ctor_get(v_x_801_, 0);
v_tail_804_ = lean_ctor_get(v_x_801_, 2);
v___x_805_ = lean_ptr_addr(v_key_803_);
v___x_806_ = lean_ptr_addr(v_a_800_);
v___x_807_ = lean_usize_dec_eq(v___x_805_, v___x_806_);
if (v___x_807_ == 0)
{
v_x_801_ = v_tail_804_;
goto _start;
}
else
{
return v___x_807_;
}
}
else
{
uint8_t v___x_802_; 
v___x_802_ = 0;
return v___x_802_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__5_spec__8___redArg___boxed(lean_object* v_a_809_, lean_object* v_x_810_){
_start:
{
uint8_t v_res_811_; lean_object* v_r_812_; 
v_res_811_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__5_spec__8___redArg(v_a_809_, v_x_810_);
lean_dec(v_x_810_);
lean_dec_ref(v_a_809_);
v_r_812_ = lean_box(v_res_811_);
return v_r_812_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__5___redArg(lean_object* v_m_813_, lean_object* v_a_814_){
_start:
{
lean_object* v_buckets_815_; lean_object* v___x_816_; size_t v___x_817_; size_t v___x_818_; size_t v___x_819_; uint64_t v___x_820_; uint64_t v___x_821_; uint64_t v___x_822_; uint64_t v_fold_823_; uint64_t v___x_824_; uint64_t v___x_825_; uint64_t v___x_826_; size_t v___x_827_; size_t v___x_828_; size_t v___x_829_; size_t v___x_830_; size_t v___x_831_; lean_object* v___x_832_; uint8_t v___x_833_; 
v_buckets_815_ = lean_ctor_get(v_m_813_, 1);
v___x_816_ = lean_array_get_size(v_buckets_815_);
v___x_817_ = lean_ptr_addr(v_a_814_);
v___x_818_ = ((size_t)3ULL);
v___x_819_ = lean_usize_shift_right(v___x_817_, v___x_818_);
v___x_820_ = lean_usize_to_uint64(v___x_819_);
v___x_821_ = 32ULL;
v___x_822_ = lean_uint64_shift_right(v___x_820_, v___x_821_);
v_fold_823_ = lean_uint64_xor(v___x_820_, v___x_822_);
v___x_824_ = 16ULL;
v___x_825_ = lean_uint64_shift_right(v_fold_823_, v___x_824_);
v___x_826_ = lean_uint64_xor(v_fold_823_, v___x_825_);
v___x_827_ = lean_uint64_to_usize(v___x_826_);
v___x_828_ = lean_usize_of_nat(v___x_816_);
v___x_829_ = ((size_t)1ULL);
v___x_830_ = lean_usize_sub(v___x_828_, v___x_829_);
v___x_831_ = lean_usize_land(v___x_827_, v___x_830_);
v___x_832_ = lean_array_uget_borrowed(v_buckets_815_, v___x_831_);
v___x_833_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__5_spec__8___redArg(v_a_814_, v___x_832_);
return v___x_833_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__5___redArg___boxed(lean_object* v_m_834_, lean_object* v_a_835_){
_start:
{
uint8_t v_res_836_; lean_object* v_r_837_; 
v_res_836_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__5___redArg(v_m_834_, v_a_835_);
lean_dec_ref(v_a_835_);
lean_dec_ref(v_m_834_);
v_r_837_ = lean_box(v_res_836_);
return v_r_837_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__9___redArg___lam__1(lean_object* v_arg_838_, lean_object* v_x_839_){
_start:
{
uint8_t v___x_840_; lean_object* v___x_841_; lean_object* v___x_842_; 
v___x_840_ = 0;
v___x_841_ = lean_box(v___x_840_);
v___x_842_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_842_, 0, v_arg_838_);
lean_ctor_set(v___x_842_, 1, v___x_841_);
return v___x_842_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__7_spec__13_spec__17_spec__22___redArg(lean_object* v_x_843_, lean_object* v_x_844_){
_start:
{
if (!lean_is_scalar(v_x_844_))
{
lean_object* v_key_845_; lean_object* v_value_846_; lean_object* v_tail_847_; lean_object* v___x_849_; uint8_t v_isShared_850_; uint8_t v_isSharedCheck_870_; 
v_key_845_ = lean_ctor_get(v_x_844_, 0);
v_value_846_ = lean_ctor_get(v_x_844_, 1);
v_tail_847_ = lean_ctor_get(v_x_844_, 2);
v_isSharedCheck_870_ = !lean_is_exclusive(v_x_844_);
if (v_isSharedCheck_870_ == 0)
{
v___x_849_ = v_x_844_;
v_isShared_850_ = v_isSharedCheck_870_;
goto v_resetjp_848_;
}
else
{
lean_inc(v_tail_847_);
lean_inc(v_value_846_);
lean_inc(v_key_845_);
lean_dec(v_x_844_);
v___x_849_ = lean_box(0);
v_isShared_850_ = v_isSharedCheck_870_;
goto v_resetjp_848_;
}
v_resetjp_848_:
{
lean_object* v___x_851_; uint64_t v___x_852_; uint64_t v___x_853_; uint64_t v___x_854_; uint64_t v_fold_855_; uint64_t v___x_856_; uint64_t v___x_857_; uint64_t v___x_858_; size_t v___x_859_; size_t v___x_860_; size_t v___x_861_; size_t v___x_862_; size_t v___x_863_; lean_object* v___x_864_; lean_object* v___x_866_; 
v___x_851_ = lean_array_get_size(v_x_843_);
v___x_852_ = lean_uint64_of_nat(v_key_845_);
v___x_853_ = 32ULL;
v___x_854_ = lean_uint64_shift_right(v___x_852_, v___x_853_);
v_fold_855_ = lean_uint64_xor(v___x_852_, v___x_854_);
v___x_856_ = 16ULL;
v___x_857_ = lean_uint64_shift_right(v_fold_855_, v___x_856_);
v___x_858_ = lean_uint64_xor(v_fold_855_, v___x_857_);
v___x_859_ = lean_uint64_to_usize(v___x_858_);
v___x_860_ = lean_usize_of_nat(v___x_851_);
v___x_861_ = ((size_t)1ULL);
v___x_862_ = lean_usize_sub(v___x_860_, v___x_861_);
v___x_863_ = lean_usize_land(v___x_859_, v___x_862_);
v___x_864_ = lean_array_uget_borrowed(v_x_843_, v___x_863_);
lean_inc(v___x_864_);
if (v_isShared_850_ == 0)
{
lean_ctor_set(v___x_849_, 2, v___x_864_);
v___x_866_ = v___x_849_;
goto v_reusejp_865_;
}
else
{
lean_object* v_reuseFailAlloc_869_; 
v_reuseFailAlloc_869_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_869_, 0, v_key_845_);
lean_ctor_set(v_reuseFailAlloc_869_, 1, v_value_846_);
lean_ctor_set(v_reuseFailAlloc_869_, 2, v___x_864_);
v___x_866_ = v_reuseFailAlloc_869_;
goto v_reusejp_865_;
}
v_reusejp_865_:
{
lean_object* v___x_867_; 
v___x_867_ = lean_array_uset(v_x_843_, v___x_863_, v___x_866_);
v_x_843_ = v___x_867_;
v_x_844_ = v_tail_847_;
goto _start;
}
}
}
else
{
return v_x_843_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__7_spec__13_spec__17___redArg(lean_object* v_i_871_, lean_object* v_source_872_, lean_object* v_target_873_){
_start:
{
lean_object* v___x_874_; uint8_t v___x_875_; 
v___x_874_ = lean_array_get_size(v_source_872_);
v___x_875_ = lean_nat_dec_lt(v_i_871_, v___x_874_);
if (v___x_875_ == 0)
{
lean_dec_ref(v_source_872_);
lean_dec(v_i_871_);
return v_target_873_;
}
else
{
lean_object* v_xs_876_; lean_object* v_es_877_; lean_object* v___x_878_; lean_object* v_source_879_; lean_object* v_target_880_; lean_object* v___x_881_; lean_object* v___x_882_; 
v_xs_876_ = lean_ensure_exclusive_array(v_source_872_);
v_es_877_ = lean_array_fget_borrowed(v_xs_876_, v_i_871_);
v___x_878_ = lean_box(0);
v_source_879_ = lean_array_fset_exclusive_no_dec(v_xs_876_, v_i_871_, v___x_878_);
v_target_880_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__7_spec__13_spec__17_spec__22___redArg(v_target_873_, v_es_877_);
v___x_881_ = lean_unsigned_to_nat(1u);
v___x_882_ = lean_nat_add(v_i_871_, v___x_881_);
lean_dec(v_i_871_);
v_i_871_ = v___x_882_;
v_source_872_ = v_source_879_;
v_target_873_ = v_target_880_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__7_spec__13___redArg(lean_object* v_data_884_){
_start:
{
lean_object* v___x_885_; lean_object* v___x_886_; lean_object* v_nbuckets_887_; lean_object* v___x_888_; lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; 
v___x_885_ = lean_array_get_size(v_data_884_);
v___x_886_ = lean_unsigned_to_nat(2u);
v_nbuckets_887_ = lean_nat_mul(v___x_885_, v___x_886_);
v___x_888_ = lean_unsigned_to_nat(0u);
v___x_889_ = lean_box(0);
v___x_890_ = lean_mk_array(v_nbuckets_887_, v___x_889_);
v___x_891_ = lean_array_propagate_mark(v_data_884_, v___x_890_);
v___x_892_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__7_spec__13_spec__17___redArg(v___x_888_, v_data_884_, v___x_891_);
return v___x_892_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__7_spec__12___redArg(lean_object* v_a_893_, lean_object* v_x_894_){
_start:
{
if (!lean_is_scalar(v_x_894_))
{
lean_object* v_key_896_; lean_object* v_tail_897_; uint8_t v___x_898_; 
v_key_896_ = lean_ctor_get(v_x_894_, 0);
v_tail_897_ = lean_ctor_get(v_x_894_, 2);
v___x_898_ = lean_nat_dec_eq(v_key_896_, v_a_893_);
if (v___x_898_ == 0)
{
v_x_894_ = v_tail_897_;
goto _start;
}
else
{
return v___x_898_;
}
}
else
{
uint8_t v___x_895_; 
v___x_895_ = 0;
return v___x_895_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__7_spec__12___redArg___boxed(lean_object* v_a_900_, lean_object* v_x_901_){
_start:
{
uint8_t v_res_902_; lean_object* v_r_903_; 
v_res_902_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__7_spec__12___redArg(v_a_900_, v_x_901_);
lean_dec(v_x_901_);
lean_dec(v_a_900_);
v_r_903_ = lean_box(v_res_902_);
return v_r_903_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__7_spec__14___redArg(lean_object* v_a_904_, lean_object* v_b_905_, lean_object* v_x_906_){
_start:
{
if (!lean_is_scalar(v_x_906_))
{
lean_object* v_key_907_; lean_object* v_value_908_; lean_object* v_tail_909_; lean_object* v___x_911_; uint8_t v_isShared_912_; uint8_t v_isSharedCheck_921_; 
v_key_907_ = lean_ctor_get(v_x_906_, 0);
v_value_908_ = lean_ctor_get(v_x_906_, 1);
v_tail_909_ = lean_ctor_get(v_x_906_, 2);
v_isSharedCheck_921_ = !lean_is_exclusive(v_x_906_);
if (v_isSharedCheck_921_ == 0)
{
v___x_911_ = v_x_906_;
v_isShared_912_ = v_isSharedCheck_921_;
goto v_resetjp_910_;
}
else
{
lean_inc(v_tail_909_);
lean_inc(v_value_908_);
lean_inc(v_key_907_);
lean_dec(v_x_906_);
v___x_911_ = lean_box(0);
v_isShared_912_ = v_isSharedCheck_921_;
goto v_resetjp_910_;
}
v_resetjp_910_:
{
uint8_t v___x_913_; 
v___x_913_ = lean_nat_dec_eq(v_key_907_, v_a_904_);
if (v___x_913_ == 0)
{
lean_object* v___x_914_; lean_object* v___x_916_; 
v___x_914_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__7_spec__14___redArg(v_a_904_, v_b_905_, v_tail_909_);
if (v_isShared_912_ == 0)
{
lean_ctor_set(v___x_911_, 2, v___x_914_);
v___x_916_ = v___x_911_;
goto v_reusejp_915_;
}
else
{
lean_object* v_reuseFailAlloc_917_; 
v_reuseFailAlloc_917_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_917_, 0, v_key_907_);
lean_ctor_set(v_reuseFailAlloc_917_, 1, v_value_908_);
lean_ctor_set(v_reuseFailAlloc_917_, 2, v___x_914_);
v___x_916_ = v_reuseFailAlloc_917_;
goto v_reusejp_915_;
}
v_reusejp_915_:
{
return v___x_916_;
}
}
else
{
lean_object* v___x_919_; 
lean_dec(v_value_908_);
lean_dec(v_key_907_);
if (v_isShared_912_ == 0)
{
lean_ctor_set(v___x_911_, 1, v_b_905_);
lean_ctor_set(v___x_911_, 0, v_a_904_);
v___x_919_ = v___x_911_;
goto v_reusejp_918_;
}
else
{
lean_object* v_reuseFailAlloc_920_; 
v_reuseFailAlloc_920_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_920_, 0, v_a_904_);
lean_ctor_set(v_reuseFailAlloc_920_, 1, v_b_905_);
lean_ctor_set(v_reuseFailAlloc_920_, 2, v_tail_909_);
v___x_919_ = v_reuseFailAlloc_920_;
goto v_reusejp_918_;
}
v_reusejp_918_:
{
return v___x_919_;
}
}
}
}
else
{
lean_dec(v_b_905_);
lean_dec(v_a_904_);
return v_x_906_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__7___redArg(lean_object* v_m_922_, lean_object* v_a_923_, lean_object* v_b_924_){
_start:
{
lean_object* v_size_925_; lean_object* v_buckets_926_; lean_object* v___x_928_; uint8_t v_isShared_929_; uint8_t v_isSharedCheck_969_; 
v_size_925_ = lean_ctor_get(v_m_922_, 0);
v_buckets_926_ = lean_ctor_get(v_m_922_, 1);
v_isSharedCheck_969_ = !lean_is_exclusive(v_m_922_);
if (v_isSharedCheck_969_ == 0)
{
v___x_928_ = v_m_922_;
v_isShared_929_ = v_isSharedCheck_969_;
goto v_resetjp_927_;
}
else
{
lean_inc(v_buckets_926_);
lean_inc(v_size_925_);
lean_dec(v_m_922_);
v___x_928_ = lean_box(0);
v_isShared_929_ = v_isSharedCheck_969_;
goto v_resetjp_927_;
}
v_resetjp_927_:
{
lean_object* v___x_930_; uint64_t v___x_931_; uint64_t v___x_932_; uint64_t v___x_933_; uint64_t v_fold_934_; uint64_t v___x_935_; uint64_t v___x_936_; uint64_t v___x_937_; size_t v___x_938_; size_t v___x_939_; size_t v___x_940_; size_t v___x_941_; size_t v___x_942_; lean_object* v_bkt_943_; uint8_t v___x_944_; 
v___x_930_ = lean_array_get_size(v_buckets_926_);
v___x_931_ = lean_uint64_of_nat(v_a_923_);
v___x_932_ = 32ULL;
v___x_933_ = lean_uint64_shift_right(v___x_931_, v___x_932_);
v_fold_934_ = lean_uint64_xor(v___x_931_, v___x_933_);
v___x_935_ = 16ULL;
v___x_936_ = lean_uint64_shift_right(v_fold_934_, v___x_935_);
v___x_937_ = lean_uint64_xor(v_fold_934_, v___x_936_);
v___x_938_ = lean_uint64_to_usize(v___x_937_);
v___x_939_ = lean_usize_of_nat(v___x_930_);
v___x_940_ = ((size_t)1ULL);
v___x_941_ = lean_usize_sub(v___x_939_, v___x_940_);
v___x_942_ = lean_usize_land(v___x_938_, v___x_941_);
v_bkt_943_ = lean_array_uget_borrowed(v_buckets_926_, v___x_942_);
v___x_944_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__7_spec__12___redArg(v_a_923_, v_bkt_943_);
if (v___x_944_ == 0)
{
lean_object* v___x_945_; lean_object* v_size_x27_946_; lean_object* v___x_947_; lean_object* v_buckets_x27_948_; lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v___x_951_; lean_object* v___x_952_; lean_object* v___x_953_; uint8_t v___x_954_; 
v___x_945_ = lean_unsigned_to_nat(1u);
v_size_x27_946_ = lean_nat_add(v_size_925_, v___x_945_);
lean_dec(v_size_925_);
lean_inc(v_bkt_943_);
v___x_947_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_947_, 0, v_a_923_);
lean_ctor_set(v___x_947_, 1, v_b_924_);
lean_ctor_set(v___x_947_, 2, v_bkt_943_);
v_buckets_x27_948_ = lean_array_uset(v_buckets_926_, v___x_942_, v___x_947_);
v___x_949_ = lean_unsigned_to_nat(4u);
v___x_950_ = lean_nat_mul(v_size_x27_946_, v___x_949_);
v___x_951_ = lean_unsigned_to_nat(3u);
v___x_952_ = lean_nat_div(v___x_950_, v___x_951_);
lean_dec(v___x_950_);
v___x_953_ = lean_array_get_size(v_buckets_x27_948_);
v___x_954_ = lean_nat_dec_le(v___x_952_, v___x_953_);
lean_dec(v___x_952_);
if (v___x_954_ == 0)
{
lean_object* v_val_955_; lean_object* v___x_957_; 
v_val_955_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__7_spec__13___redArg(v_buckets_x27_948_);
if (v_isShared_929_ == 0)
{
lean_ctor_set(v___x_928_, 1, v_val_955_);
lean_ctor_set(v___x_928_, 0, v_size_x27_946_);
v___x_957_ = v___x_928_;
goto v_reusejp_956_;
}
else
{
lean_object* v_reuseFailAlloc_958_; 
v_reuseFailAlloc_958_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_958_, 0, v_size_x27_946_);
lean_ctor_set(v_reuseFailAlloc_958_, 1, v_val_955_);
v___x_957_ = v_reuseFailAlloc_958_;
goto v_reusejp_956_;
}
v_reusejp_956_:
{
return v___x_957_;
}
}
else
{
lean_object* v___x_960_; 
if (v_isShared_929_ == 0)
{
lean_ctor_set(v___x_928_, 1, v_buckets_x27_948_);
lean_ctor_set(v___x_928_, 0, v_size_x27_946_);
v___x_960_ = v___x_928_;
goto v_reusejp_959_;
}
else
{
lean_object* v_reuseFailAlloc_961_; 
v_reuseFailAlloc_961_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_961_, 0, v_size_x27_946_);
lean_ctor_set(v_reuseFailAlloc_961_, 1, v_buckets_x27_948_);
v___x_960_ = v_reuseFailAlloc_961_;
goto v_reusejp_959_;
}
v_reusejp_959_:
{
return v___x_960_;
}
}
}
else
{
lean_object* v___x_962_; lean_object* v_buckets_x27_963_; lean_object* v___x_964_; lean_object* v___x_965_; lean_object* v___x_967_; 
lean_inc(v_bkt_943_);
v___x_962_ = lean_box(0);
v_buckets_x27_963_ = lean_array_uset(v_buckets_926_, v___x_942_, v___x_962_);
v___x_964_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__7_spec__14___redArg(v_a_923_, v_b_924_, v_bkt_943_);
v___x_965_ = lean_array_uset(v_buckets_x27_963_, v___x_942_, v___x_964_);
if (v_isShared_929_ == 0)
{
lean_ctor_set(v___x_928_, 1, v___x_965_);
v___x_967_ = v___x_928_;
goto v_reusejp_966_;
}
else
{
lean_object* v_reuseFailAlloc_968_; 
v_reuseFailAlloc_968_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_968_, 0, v_size_925_);
lean_ctor_set(v_reuseFailAlloc_968_, 1, v___x_965_);
v___x_967_ = v_reuseFailAlloc_968_;
goto v_reusejp_966_;
}
v_reusejp_966_:
{
return v___x_967_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__6_spec__10_spec__13_spec__18___redArg(lean_object* v_x_970_, lean_object* v_x_971_){
_start:
{
if (!lean_is_scalar(v_x_971_))
{
lean_object* v_key_972_; lean_object* v_value_973_; lean_object* v_tail_974_; lean_object* v___x_976_; uint8_t v_isShared_977_; uint8_t v_isSharedCheck_1000_; 
v_key_972_ = lean_ctor_get(v_x_971_, 0);
v_value_973_ = lean_ctor_get(v_x_971_, 1);
v_tail_974_ = lean_ctor_get(v_x_971_, 2);
v_isSharedCheck_1000_ = !lean_is_exclusive(v_x_971_);
if (v_isSharedCheck_1000_ == 0)
{
v___x_976_ = v_x_971_;
v_isShared_977_ = v_isSharedCheck_1000_;
goto v_resetjp_975_;
}
else
{
lean_inc(v_tail_974_);
lean_inc(v_value_973_);
lean_inc(v_key_972_);
lean_dec(v_x_971_);
v___x_976_ = lean_box(0);
v_isShared_977_ = v_isSharedCheck_1000_;
goto v_resetjp_975_;
}
v_resetjp_975_:
{
lean_object* v___x_978_; size_t v___x_979_; size_t v___x_980_; size_t v___x_981_; uint64_t v___x_982_; uint64_t v___x_983_; uint64_t v___x_984_; uint64_t v_fold_985_; uint64_t v___x_986_; uint64_t v___x_987_; uint64_t v___x_988_; size_t v___x_989_; size_t v___x_990_; size_t v___x_991_; size_t v___x_992_; size_t v___x_993_; lean_object* v___x_994_; lean_object* v___x_996_; 
v___x_978_ = lean_array_get_size(v_x_970_);
v___x_979_ = lean_ptr_addr(v_key_972_);
v___x_980_ = ((size_t)3ULL);
v___x_981_ = lean_usize_shift_right(v___x_979_, v___x_980_);
v___x_982_ = lean_usize_to_uint64(v___x_981_);
v___x_983_ = 32ULL;
v___x_984_ = lean_uint64_shift_right(v___x_982_, v___x_983_);
v_fold_985_ = lean_uint64_xor(v___x_982_, v___x_984_);
v___x_986_ = 16ULL;
v___x_987_ = lean_uint64_shift_right(v_fold_985_, v___x_986_);
v___x_988_ = lean_uint64_xor(v_fold_985_, v___x_987_);
v___x_989_ = lean_uint64_to_usize(v___x_988_);
v___x_990_ = lean_usize_of_nat(v___x_978_);
v___x_991_ = ((size_t)1ULL);
v___x_992_ = lean_usize_sub(v___x_990_, v___x_991_);
v___x_993_ = lean_usize_land(v___x_989_, v___x_992_);
v___x_994_ = lean_array_uget_borrowed(v_x_970_, v___x_993_);
lean_inc(v___x_994_);
if (v_isShared_977_ == 0)
{
lean_ctor_set(v___x_976_, 2, v___x_994_);
v___x_996_ = v___x_976_;
goto v_reusejp_995_;
}
else
{
lean_object* v_reuseFailAlloc_999_; 
v_reuseFailAlloc_999_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_999_, 0, v_key_972_);
lean_ctor_set(v_reuseFailAlloc_999_, 1, v_value_973_);
lean_ctor_set(v_reuseFailAlloc_999_, 2, v___x_994_);
v___x_996_ = v_reuseFailAlloc_999_;
goto v_reusejp_995_;
}
v_reusejp_995_:
{
lean_object* v___x_997_; 
v___x_997_ = lean_array_uset(v_x_970_, v___x_993_, v___x_996_);
v_x_970_ = v___x_997_;
v_x_971_ = v_tail_974_;
goto _start;
}
}
}
else
{
return v_x_970_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__6_spec__10_spec__13___redArg(lean_object* v_i_1001_, lean_object* v_source_1002_, lean_object* v_target_1003_){
_start:
{
lean_object* v___x_1004_; uint8_t v___x_1005_; 
v___x_1004_ = lean_array_get_size(v_source_1002_);
v___x_1005_ = lean_nat_dec_lt(v_i_1001_, v___x_1004_);
if (v___x_1005_ == 0)
{
lean_dec_ref(v_source_1002_);
lean_dec(v_i_1001_);
return v_target_1003_;
}
else
{
lean_object* v_xs_1006_; lean_object* v_es_1007_; lean_object* v___x_1008_; lean_object* v_source_1009_; lean_object* v_target_1010_; lean_object* v___x_1011_; lean_object* v___x_1012_; 
v_xs_1006_ = lean_ensure_exclusive_array(v_source_1002_);
v_es_1007_ = lean_array_fget_borrowed(v_xs_1006_, v_i_1001_);
v___x_1008_ = lean_box(0);
v_source_1009_ = lean_array_fset_exclusive_no_dec(v_xs_1006_, v_i_1001_, v___x_1008_);
v_target_1010_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__6_spec__10_spec__13_spec__18___redArg(v_target_1003_, v_es_1007_);
v___x_1011_ = lean_unsigned_to_nat(1u);
v___x_1012_ = lean_nat_add(v_i_1001_, v___x_1011_);
lean_dec(v_i_1001_);
v_i_1001_ = v___x_1012_;
v_source_1002_ = v_source_1009_;
v_target_1003_ = v_target_1010_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__6_spec__10___redArg(lean_object* v_data_1014_){
_start:
{
lean_object* v___x_1015_; lean_object* v___x_1016_; lean_object* v_nbuckets_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; lean_object* v___x_1022_; 
v___x_1015_ = lean_array_get_size(v_data_1014_);
v___x_1016_ = lean_unsigned_to_nat(2u);
v_nbuckets_1017_ = lean_nat_mul(v___x_1015_, v___x_1016_);
v___x_1018_ = lean_unsigned_to_nat(0u);
v___x_1019_ = lean_box(0);
v___x_1020_ = lean_mk_array(v_nbuckets_1017_, v___x_1019_);
v___x_1021_ = lean_array_propagate_mark(v_data_1014_, v___x_1020_);
v___x_1022_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__6_spec__10_spec__13___redArg(v___x_1018_, v_data_1014_, v___x_1021_);
return v___x_1022_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__6___redArg(lean_object* v_m_1023_, lean_object* v_a_1024_, lean_object* v_b_1025_){
_start:
{
lean_object* v_size_1026_; lean_object* v_buckets_1027_; lean_object* v___x_1028_; size_t v___x_1029_; size_t v___x_1030_; size_t v___x_1031_; uint64_t v___x_1032_; uint64_t v___x_1033_; uint64_t v___x_1034_; uint64_t v_fold_1035_; uint64_t v___x_1036_; uint64_t v___x_1037_; uint64_t v___x_1038_; size_t v___x_1039_; size_t v___x_1040_; size_t v___x_1041_; size_t v___x_1042_; size_t v___x_1043_; lean_object* v_bkt_1044_; uint8_t v___x_1045_; 
v_size_1026_ = lean_ctor_get(v_m_1023_, 0);
v_buckets_1027_ = lean_ctor_get(v_m_1023_, 1);
v___x_1028_ = lean_array_get_size(v_buckets_1027_);
v___x_1029_ = lean_ptr_addr(v_a_1024_);
v___x_1030_ = ((size_t)3ULL);
v___x_1031_ = lean_usize_shift_right(v___x_1029_, v___x_1030_);
v___x_1032_ = lean_usize_to_uint64(v___x_1031_);
v___x_1033_ = 32ULL;
v___x_1034_ = lean_uint64_shift_right(v___x_1032_, v___x_1033_);
v_fold_1035_ = lean_uint64_xor(v___x_1032_, v___x_1034_);
v___x_1036_ = 16ULL;
v___x_1037_ = lean_uint64_shift_right(v_fold_1035_, v___x_1036_);
v___x_1038_ = lean_uint64_xor(v_fold_1035_, v___x_1037_);
v___x_1039_ = lean_uint64_to_usize(v___x_1038_);
v___x_1040_ = lean_usize_of_nat(v___x_1028_);
v___x_1041_ = ((size_t)1ULL);
v___x_1042_ = lean_usize_sub(v___x_1040_, v___x_1041_);
v___x_1043_ = lean_usize_land(v___x_1039_, v___x_1042_);
v_bkt_1044_ = lean_array_uget_borrowed(v_buckets_1027_, v___x_1043_);
v___x_1045_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__5_spec__8___redArg(v_a_1024_, v_bkt_1044_);
if (v___x_1045_ == 0)
{
lean_object* v___x_1047_; uint8_t v_isShared_1048_; uint8_t v_isSharedCheck_1066_; 
lean_inc_ref(v_buckets_1027_);
lean_inc(v_size_1026_);
v_isSharedCheck_1066_ = !lean_is_exclusive(v_m_1023_);
if (v_isSharedCheck_1066_ == 0)
{
lean_object* v_unused_1067_; lean_object* v_unused_1068_; 
v_unused_1067_ = lean_ctor_get(v_m_1023_, 1);
lean_dec(v_unused_1067_);
v_unused_1068_ = lean_ctor_get(v_m_1023_, 0);
lean_dec(v_unused_1068_);
v___x_1047_ = v_m_1023_;
v_isShared_1048_ = v_isSharedCheck_1066_;
goto v_resetjp_1046_;
}
else
{
lean_dec(v_m_1023_);
v___x_1047_ = lean_box(0);
v_isShared_1048_ = v_isSharedCheck_1066_;
goto v_resetjp_1046_;
}
v_resetjp_1046_:
{
lean_object* v___x_1049_; lean_object* v_size_x27_1050_; lean_object* v___x_1051_; lean_object* v_buckets_x27_1052_; lean_object* v___x_1053_; lean_object* v___x_1054_; lean_object* v___x_1055_; lean_object* v___x_1056_; lean_object* v___x_1057_; uint8_t v___x_1058_; 
v___x_1049_ = lean_unsigned_to_nat(1u);
v_size_x27_1050_ = lean_nat_add(v_size_1026_, v___x_1049_);
lean_dec(v_size_1026_);
lean_inc(v_bkt_1044_);
v___x_1051_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1051_, 0, v_a_1024_);
lean_ctor_set(v___x_1051_, 1, v_b_1025_);
lean_ctor_set(v___x_1051_, 2, v_bkt_1044_);
v_buckets_x27_1052_ = lean_array_uset(v_buckets_1027_, v___x_1043_, v___x_1051_);
v___x_1053_ = lean_unsigned_to_nat(4u);
v___x_1054_ = lean_nat_mul(v_size_x27_1050_, v___x_1053_);
v___x_1055_ = lean_unsigned_to_nat(3u);
v___x_1056_ = lean_nat_div(v___x_1054_, v___x_1055_);
lean_dec(v___x_1054_);
v___x_1057_ = lean_array_get_size(v_buckets_x27_1052_);
v___x_1058_ = lean_nat_dec_le(v___x_1056_, v___x_1057_);
lean_dec(v___x_1056_);
if (v___x_1058_ == 0)
{
lean_object* v_val_1059_; lean_object* v___x_1061_; 
v_val_1059_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__6_spec__10___redArg(v_buckets_x27_1052_);
if (v_isShared_1048_ == 0)
{
lean_ctor_set(v___x_1047_, 1, v_val_1059_);
lean_ctor_set(v___x_1047_, 0, v_size_x27_1050_);
v___x_1061_ = v___x_1047_;
goto v_reusejp_1060_;
}
else
{
lean_object* v_reuseFailAlloc_1062_; 
v_reuseFailAlloc_1062_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1062_, 0, v_size_x27_1050_);
lean_ctor_set(v_reuseFailAlloc_1062_, 1, v_val_1059_);
v___x_1061_ = v_reuseFailAlloc_1062_;
goto v_reusejp_1060_;
}
v_reusejp_1060_:
{
return v___x_1061_;
}
}
else
{
lean_object* v___x_1064_; 
if (v_isShared_1048_ == 0)
{
lean_ctor_set(v___x_1047_, 1, v_buckets_x27_1052_);
lean_ctor_set(v___x_1047_, 0, v_size_x27_1050_);
v___x_1064_ = v___x_1047_;
goto v_reusejp_1063_;
}
else
{
lean_object* v_reuseFailAlloc_1065_; 
v_reuseFailAlloc_1065_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1065_, 0, v_size_x27_1050_);
lean_ctor_set(v_reuseFailAlloc_1065_, 1, v_buckets_x27_1052_);
v___x_1064_ = v_reuseFailAlloc_1065_;
goto v_reusejp_1063_;
}
v_reusejp_1063_:
{
return v___x_1064_;
}
}
}
}
else
{
lean_dec(v_b_1025_);
lean_dec_ref(v_a_1024_);
return v_m_1023_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__9___redArg___lam__0(lean_object* v_fst_1069_, lean_object* v_snd_1070_, lean_object* v_fst_1071_, lean_object* v_fst_1072_, lean_object* v_x_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_, lean_object* v___y_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_){
_start:
{
lean_object* v___x_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; lean_object* v___x_1089_; uint8_t v_tag_1090_; 
v___x_1086_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1086_, 0, v_fst_1069_);
lean_ctor_set(v___x_1086_, 1, v_snd_1070_);
v___x_1087_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1087_, 0, v_fst_1071_);
lean_ctor_set(v___x_1087_, 1, v___x_1086_);
v___x_1088_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1088_, 0, v_fst_1072_);
lean_ctor_set(v___x_1088_, 1, v___x_1087_);
v___x_1089_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1089_, 0, v___x_1088_);
v_tag_1090_ = 0;
struct lean_results_1 _res = {v___x_1089_, v_tag_1090_};
return _res;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__9___redArg___lam__0___boxed(lean_object** _args){
lean_object* v_fst_1091_ = _args[0];
lean_object* v_snd_1092_ = _args[1];
lean_object* v_fst_1093_ = _args[2];
lean_object* v_fst_1094_ = _args[3];
lean_object* v_x_1095_ = _args[4];
lean_object* v___y_1096_ = _args[5];
lean_object* v___y_1097_ = _args[6];
lean_object* v___y_1098_ = _args[7];
lean_object* v___y_1099_ = _args[8];
lean_object* v___y_1100_ = _args[9];
lean_object* v___y_1101_ = _args[10];
lean_object* v___y_1102_ = _args[11];
lean_object* v___y_1103_ = _args[12];
lean_object* v___y_1104_ = _args[13];
lean_object* v___y_1105_ = _args[14];
lean_object* v___y_1106_ = _args[15];
lean_object* v___y_1107_ = _args[16];
_start:
{
lean_object* v_res_1108_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__9___redArg___lam__0(v_fst_1091_, v_snd_1092_, v_fst_1093_, v_fst_1094_, v_x_1095_, v___y_1096_, v___y_1097_, v___y_1098_, v___y_1099_, v___y_1100_, v___y_1101_, v___y_1102_, v___y_1103_, v___y_1104_, v___y_1105_, v___y_1106_);
v_res_1108_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1108_, 0, _res.v0);
}
lean_dec(v___y_1106_);
lean_dec_ref(v___y_1105_);
lean_dec(v___y_1104_);
lean_dec_ref(v___y_1103_);
lean_dec(v___y_1102_);
lean_dec_ref(v___y_1101_);
lean_dec(v___y_1100_);
lean_dec_ref(v___y_1099_);
lean_dec(v___y_1098_);
lean_dec(v___y_1097_);
lean_dec_ref(v___y_1096_);
return v_res_1108_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8_spec__16_spec__21_spec__26___redArg(lean_object* v_x_1109_, lean_object* v_x_1110_, lean_object* v_x_1111_, lean_object* v_x_1112_){
_start:
{
lean_object* v_ks_1113_; lean_object* v_vs_1114_; lean_object* v___x_1116_; uint8_t v_isShared_1117_; uint8_t v_isSharedCheck_1140_; 
v_ks_1113_ = lean_ctor_get(v_x_1109_, 0);
v_vs_1114_ = lean_ctor_get(v_x_1109_, 1);
v_isSharedCheck_1140_ = !lean_is_exclusive(v_x_1109_);
if (v_isSharedCheck_1140_ == 0)
{
v___x_1116_ = v_x_1109_;
v_isShared_1117_ = v_isSharedCheck_1140_;
goto v_resetjp_1115_;
}
else
{
lean_inc(v_vs_1114_);
lean_inc(v_ks_1113_);
lean_dec(v_x_1109_);
v___x_1116_ = lean_box(0);
v_isShared_1117_ = v_isSharedCheck_1140_;
goto v_resetjp_1115_;
}
v_resetjp_1115_:
{
lean_object* v___x_1118_; uint8_t v___x_1119_; 
v___x_1118_ = lean_array_get_size(v_ks_1113_);
v___x_1119_ = lean_nat_dec_lt(v_x_1110_, v___x_1118_);
if (v___x_1119_ == 0)
{
lean_object* v___x_1120_; lean_object* v___x_1121_; lean_object* v___x_1123_; 
lean_dec(v_x_1110_);
v___x_1120_ = lean_array_push(v_ks_1113_, v_x_1111_);
v___x_1121_ = lean_array_push(v_vs_1114_, v_x_1112_);
if (v_isShared_1117_ == 0)
{
lean_ctor_set(v___x_1116_, 1, v___x_1121_);
lean_ctor_set(v___x_1116_, 0, v___x_1120_);
v___x_1123_ = v___x_1116_;
goto v_reusejp_1122_;
}
else
{
lean_object* v_reuseFailAlloc_1124_; 
v_reuseFailAlloc_1124_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1124_, 0, v___x_1120_);
lean_ctor_set(v_reuseFailAlloc_1124_, 1, v___x_1121_);
v___x_1123_ = v_reuseFailAlloc_1124_;
goto v_reusejp_1122_;
}
v_reusejp_1122_:
{
return v___x_1123_;
}
}
else
{
lean_object* v_k_x27_1125_; size_t v___x_1126_; size_t v___x_1127_; uint8_t v___x_1128_; 
v_k_x27_1125_ = lean_array_fget_borrowed(v_ks_1113_, v_x_1110_);
v___x_1126_ = lean_ptr_addr(v_x_1111_);
v___x_1127_ = lean_ptr_addr(v_k_x27_1125_);
v___x_1128_ = lean_usize_dec_eq(v___x_1126_, v___x_1127_);
if (v___x_1128_ == 0)
{
lean_object* v___x_1130_; 
if (v_isShared_1117_ == 0)
{
v___x_1130_ = v___x_1116_;
goto v_reusejp_1129_;
}
else
{
lean_object* v_reuseFailAlloc_1134_; 
v_reuseFailAlloc_1134_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1134_, 0, v_ks_1113_);
lean_ctor_set(v_reuseFailAlloc_1134_, 1, v_vs_1114_);
v___x_1130_ = v_reuseFailAlloc_1134_;
goto v_reusejp_1129_;
}
v_reusejp_1129_:
{
lean_object* v___x_1131_; lean_object* v___x_1132_; 
v___x_1131_ = lean_unsigned_to_nat(1u);
v___x_1132_ = lean_nat_add(v_x_1110_, v___x_1131_);
lean_dec(v_x_1110_);
v_x_1109_ = v___x_1130_;
v_x_1110_ = v___x_1132_;
goto _start;
}
}
else
{
lean_object* v___x_1135_; lean_object* v___x_1136_; lean_object* v___x_1138_; 
v___x_1135_ = lean_array_fset(v_ks_1113_, v_x_1110_, v_x_1111_);
v___x_1136_ = lean_array_fset(v_vs_1114_, v_x_1110_, v_x_1112_);
lean_dec(v_x_1110_);
if (v_isShared_1117_ == 0)
{
lean_ctor_set(v___x_1116_, 1, v___x_1136_);
lean_ctor_set(v___x_1116_, 0, v___x_1135_);
v___x_1138_ = v___x_1116_;
goto v_reusejp_1137_;
}
else
{
lean_object* v_reuseFailAlloc_1139_; 
v_reuseFailAlloc_1139_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1139_, 0, v___x_1135_);
lean_ctor_set(v_reuseFailAlloc_1139_, 1, v___x_1136_);
v___x_1138_ = v_reuseFailAlloc_1139_;
goto v_reusejp_1137_;
}
v_reusejp_1137_:
{
return v___x_1138_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8_spec__16_spec__21___redArg(lean_object* v_n_1141_, lean_object* v_k_1142_, lean_object* v_v_1143_){
_start:
{
lean_object* v___x_1144_; lean_object* v___x_1145_; 
v___x_1144_ = lean_unsigned_to_nat(0u);
v___x_1145_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8_spec__16_spec__21_spec__26___redArg(v_n_1141_, v___x_1144_, v_k_1142_, v_v_1143_);
return v___x_1145_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8_spec__16___redArg___closed__0(void){
_start:
{
lean_object* v___x_1146_; 
v___x_1146_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_1146_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8_spec__16___redArg(lean_object* v_x_1147_, size_t v_x_1148_, size_t v_x_1149_, lean_object* v_x_1150_, lean_object* v_x_1151_){
_start:
{
if (lean_ptr_tag(v_x_1147_) == 0)
{
lean_object* v_es_1152_; size_t v___x_1153_; size_t v___x_1154_; lean_object* v_j_1155_; lean_object* v___x_1156_; uint8_t v___x_1157_; 
v_es_1152_ = lean_ctor_get(v_x_1147_, 0);
v___x_1153_ = ((size_t)31ULL);
v___x_1154_ = lean_usize_land(v_x_1148_, v___x_1153_);
v_j_1155_ = lean_usize_to_nat(v___x_1154_);
v___x_1156_ = lean_array_get_size(v_es_1152_);
v___x_1157_ = lean_nat_dec_lt(v_j_1155_, v___x_1156_);
if (v___x_1157_ == 0)
{
lean_dec(v_j_1155_);
lean_dec(v_x_1151_);
lean_dec_ref(v_x_1150_);
return v_x_1147_;
}
else
{
lean_object* v___x_1159_; uint8_t v_isShared_1160_; uint8_t v_isSharedCheck_1199_; 
lean_inc_ref(v_es_1152_);
v_isSharedCheck_1199_ = !lean_is_exclusive(v_x_1147_);
if (v_isSharedCheck_1199_ == 0)
{
lean_object* v_unused_1200_; 
v_unused_1200_ = lean_ctor_get(v_x_1147_, 0);
lean_dec(v_unused_1200_);
v___x_1159_ = v_x_1147_;
v_isShared_1160_ = v_isSharedCheck_1199_;
goto v_resetjp_1158_;
}
else
{
lean_dec(v_x_1147_);
v___x_1159_ = lean_box(0);
v_isShared_1160_ = v_isSharedCheck_1199_;
goto v_resetjp_1158_;
}
v_resetjp_1158_:
{
lean_object* v_xs_1161_; lean_object* v_v_1162_; lean_object* v___x_1163_; lean_object* v_xs_x27_1164_; lean_object* v___y_1166_; 
v_xs_1161_ = lean_ensure_exclusive_array(v_es_1152_);
v_v_1162_ = lean_array_fget_borrowed(v_xs_1161_, v_j_1155_);
v___x_1163_ = lean_box(0);
v_xs_x27_1164_ = lean_array_fset_exclusive_no_dec(v_xs_1161_, v_j_1155_, v___x_1163_);
switch(lean_obj_tag(v_v_1162_))
{
case 0:
{
lean_object* v_key_1171_; lean_object* v_val_1172_; lean_object* v___x_1174_; uint8_t v_isShared_1175_; uint8_t v_isSharedCheck_1184_; 
v_key_1171_ = lean_ctor_get(v_v_1162_, 0);
v_val_1172_ = lean_ctor_get(v_v_1162_, 1);
v_isSharedCheck_1184_ = !lean_is_exclusive(v_v_1162_);
if (v_isSharedCheck_1184_ == 0)
{
v___x_1174_ = v_v_1162_;
v_isShared_1175_ = v_isSharedCheck_1184_;
goto v_resetjp_1173_;
}
else
{
lean_inc(v_val_1172_);
lean_inc(v_key_1171_);
lean_dec(v_v_1162_);
v___x_1174_ = lean_box(0);
v_isShared_1175_ = v_isSharedCheck_1184_;
goto v_resetjp_1173_;
}
v_resetjp_1173_:
{
size_t v___x_1176_; size_t v___x_1177_; uint8_t v___x_1178_; 
v___x_1176_ = lean_ptr_addr(v_x_1150_);
v___x_1177_ = lean_ptr_addr(v_key_1171_);
v___x_1178_ = lean_usize_dec_eq(v___x_1176_, v___x_1177_);
if (v___x_1178_ == 0)
{
lean_object* v___x_1179_; lean_object* v___x_1180_; 
lean_del_object(v___x_1174_);
v___x_1179_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1171_, v_val_1172_, v_x_1150_, v_x_1151_);
v___x_1180_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1180_, 0, v___x_1179_);
v___y_1166_ = v___x_1180_;
goto v___jp_1165_;
}
else
{
lean_object* v___x_1182_; 
lean_dec(v_val_1172_);
lean_dec(v_key_1171_);
if (v_isShared_1175_ == 0)
{
lean_ctor_set(v___x_1174_, 1, v_x_1151_);
lean_ctor_set(v___x_1174_, 0, v_x_1150_);
v___x_1182_ = v___x_1174_;
goto v_reusejp_1181_;
}
else
{
lean_object* v_reuseFailAlloc_1183_; 
v_reuseFailAlloc_1183_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1183_, 0, v_x_1150_);
lean_ctor_set(v_reuseFailAlloc_1183_, 1, v_x_1151_);
v___x_1182_ = v_reuseFailAlloc_1183_;
goto v_reusejp_1181_;
}
v_reusejp_1181_:
{
v___y_1166_ = v___x_1182_;
goto v___jp_1165_;
}
}
}
}
case 1:
{
lean_object* v_node_1185_; lean_object* v___x_1187_; uint8_t v_isShared_1188_; uint8_t v_isSharedCheck_1197_; 
v_node_1185_ = lean_ctor_get(v_v_1162_, 0);
v_isSharedCheck_1197_ = !lean_is_exclusive(v_v_1162_);
if (v_isSharedCheck_1197_ == 0)
{
v___x_1187_ = v_v_1162_;
v_isShared_1188_ = v_isSharedCheck_1197_;
goto v_resetjp_1186_;
}
else
{
lean_inc(v_node_1185_);
lean_dec(v_v_1162_);
v___x_1187_ = lean_box(0);
v_isShared_1188_ = v_isSharedCheck_1197_;
goto v_resetjp_1186_;
}
v_resetjp_1186_:
{
size_t v___x_1189_; size_t v___x_1190_; size_t v___x_1191_; size_t v___x_1192_; lean_object* v___x_1193_; lean_object* v___x_1195_; 
v___x_1189_ = ((size_t)5ULL);
v___x_1190_ = lean_usize_shift_right(v_x_1148_, v___x_1189_);
v___x_1191_ = ((size_t)1ULL);
v___x_1192_ = lean_usize_add(v_x_1149_, v___x_1191_);
v___x_1193_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8_spec__16___redArg(v_node_1185_, v___x_1190_, v___x_1192_, v_x_1150_, v_x_1151_);
if (v_isShared_1188_ == 0)
{
lean_ctor_set(v___x_1187_, 0, v___x_1193_);
v___x_1195_ = v___x_1187_;
goto v_reusejp_1194_;
}
else
{
lean_object* v_reuseFailAlloc_1196_; 
v_reuseFailAlloc_1196_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1196_, 0, v___x_1193_);
v___x_1195_ = v_reuseFailAlloc_1196_;
goto v_reusejp_1194_;
}
v_reusejp_1194_:
{
v___y_1166_ = v___x_1195_;
goto v___jp_1165_;
}
}
}
case 2:
{
lean_object* v___x_1198_; 
v___x_1198_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1198_, 0, v_x_1150_);
lean_ctor_set(v___x_1198_, 1, v_x_1151_);
v___y_1166_ = v___x_1198_;
goto v___jp_1165_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1165_:
{
lean_object* v___x_1167_; lean_object* v___x_1169_; 
v___x_1167_ = lean_array_fset(v_xs_x27_1164_, v_j_1155_, v___y_1166_);
lean_dec(v_j_1155_);
if (v_isShared_1160_ == 0)
{
lean_ctor_set(v___x_1159_, 0, v___x_1167_);
v___x_1169_ = v___x_1159_;
goto v_reusejp_1168_;
}
else
{
lean_object* v_reuseFailAlloc_1170_; 
v_reuseFailAlloc_1170_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1170_, 0, v___x_1167_);
v___x_1169_ = v_reuseFailAlloc_1170_;
goto v_reusejp_1168_;
}
v_reusejp_1168_:
{
return v___x_1169_;
}
}
}
}
}
else
{
lean_object* v_ks_1201_; lean_object* v_vs_1202_; lean_object* v___x_1204_; uint8_t v_isShared_1205_; uint8_t v_isSharedCheck_1220_; 
v_ks_1201_ = lean_ctor_get(v_x_1147_, 0);
v_vs_1202_ = lean_ctor_get(v_x_1147_, 1);
v_isSharedCheck_1220_ = !lean_is_exclusive(v_x_1147_);
if (v_isSharedCheck_1220_ == 0)
{
v___x_1204_ = v_x_1147_;
v_isShared_1205_ = v_isSharedCheck_1220_;
goto v_resetjp_1203_;
}
else
{
lean_inc(v_vs_1202_);
lean_inc(v_ks_1201_);
lean_dec(v_x_1147_);
v___x_1204_ = lean_box(0);
v_isShared_1205_ = v_isSharedCheck_1220_;
goto v_resetjp_1203_;
}
v_resetjp_1203_:
{
lean_object* v___x_1207_; 
if (v_isShared_1205_ == 0)
{
v___x_1207_ = v___x_1204_;
goto v_reusejp_1206_;
}
else
{
lean_object* v_reuseFailAlloc_1219_; 
v_reuseFailAlloc_1219_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1219_, 0, v_ks_1201_);
lean_ctor_set(v_reuseFailAlloc_1219_, 1, v_vs_1202_);
v___x_1207_ = v_reuseFailAlloc_1219_;
goto v_reusejp_1206_;
}
v_reusejp_1206_:
{
lean_object* v_newNode_1208_; size_t v___x_1209_; uint8_t v___x_1210_; 
v_newNode_1208_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8_spec__16_spec__21___redArg(v___x_1207_, v_x_1150_, v_x_1151_);
v___x_1209_ = ((size_t)7ULL);
v___x_1210_ = lean_usize_dec_le(v___x_1209_, v_x_1149_);
if (v___x_1210_ == 0)
{
lean_object* v___x_1211_; lean_object* v___x_1212_; uint8_t v___x_1213_; 
v___x_1211_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1208_);
v___x_1212_ = lean_unsigned_to_nat(4u);
v___x_1213_ = lean_nat_dec_lt(v___x_1211_, v___x_1212_);
lean_dec(v___x_1211_);
if (v___x_1213_ == 0)
{
lean_object* v_ks_1214_; lean_object* v_vs_1215_; lean_object* v___x_1216_; lean_object* v___x_1217_; lean_object* v___x_1218_; 
v_ks_1214_ = lean_ctor_get(v_newNode_1208_, 0);
lean_inc_ref(v_ks_1214_);
v_vs_1215_ = lean_ctor_get(v_newNode_1208_, 1);
lean_inc_ref(v_vs_1215_);
lean_dec_ref(v_newNode_1208_);
v___x_1216_ = lean_unsigned_to_nat(0u);
v___x_1217_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8_spec__16___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8_spec__16___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8_spec__16___redArg___closed__0);
v___x_1218_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8_spec__16_spec__22___redArg(v_x_1149_, v_ks_1214_, v_vs_1215_, v___x_1216_, v___x_1217_);
lean_dec_ref(v_vs_1215_);
lean_dec_ref(v_ks_1214_);
return v___x_1218_;
}
else
{
return v_newNode_1208_;
}
}
else
{
return v_newNode_1208_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8_spec__16_spec__22___redArg(size_t v_depth_1221_, lean_object* v_keys_1222_, lean_object* v_vals_1223_, lean_object* v_i_1224_, lean_object* v_entries_1225_){
_start:
{
lean_object* v___x_1226_; uint8_t v___x_1227_; 
v___x_1226_ = lean_array_get_size(v_keys_1222_);
v___x_1227_ = lean_nat_dec_lt(v_i_1224_, v___x_1226_);
if (v___x_1227_ == 0)
{
lean_dec(v_i_1224_);
return v_entries_1225_;
}
else
{
lean_object* v_k_1228_; lean_object* v_v_1229_; size_t v___x_1230_; size_t v___x_1231_; size_t v___x_1232_; uint64_t v___x_1233_; size_t v_h_1234_; size_t v___x_1235_; lean_object* v___x_1236_; size_t v___x_1237_; size_t v___x_1238_; size_t v___x_1239_; size_t v_h_1240_; lean_object* v___x_1241_; lean_object* v___x_1242_; 
v_k_1228_ = lean_array_fget_borrowed(v_keys_1222_, v_i_1224_);
v_v_1229_ = lean_array_fget_borrowed(v_vals_1223_, v_i_1224_);
v___x_1230_ = lean_ptr_addr(v_k_1228_);
v___x_1231_ = ((size_t)3ULL);
v___x_1232_ = lean_usize_shift_right(v___x_1230_, v___x_1231_);
v___x_1233_ = lean_usize_to_uint64(v___x_1232_);
v_h_1234_ = lean_uint64_to_usize(v___x_1233_);
v___x_1235_ = ((size_t)5ULL);
v___x_1236_ = lean_unsigned_to_nat(1u);
v___x_1237_ = ((size_t)1ULL);
v___x_1238_ = lean_usize_sub(v_depth_1221_, v___x_1237_);
v___x_1239_ = lean_usize_mul(v___x_1235_, v___x_1238_);
v_h_1240_ = lean_usize_shift_right(v_h_1234_, v___x_1239_);
v___x_1241_ = lean_nat_add(v_i_1224_, v___x_1236_);
lean_dec(v_i_1224_);
lean_inc(v_v_1229_);
lean_inc(v_k_1228_);
v___x_1242_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8_spec__16___redArg(v_entries_1225_, v_h_1240_, v_depth_1221_, v_k_1228_, v_v_1229_);
v_i_1224_ = v___x_1241_;
v_entries_1225_ = v___x_1242_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8_spec__16_spec__22___redArg___boxed(lean_object* v_depth_1244_, lean_object* v_keys_1245_, lean_object* v_vals_1246_, lean_object* v_i_1247_, lean_object* v_entries_1248_){
_start:
{
size_t v_depth_boxed_1249_; lean_object* v_res_1250_; 
v_depth_boxed_1249_ = lean_unbox_usize(v_depth_1244_);
lean_dec(v_depth_1244_);
v_res_1250_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8_spec__16_spec__22___redArg(v_depth_boxed_1249_, v_keys_1245_, v_vals_1246_, v_i_1247_, v_entries_1248_);
lean_dec_ref(v_vals_1246_);
lean_dec_ref(v_keys_1245_);
return v_res_1250_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8_spec__16___redArg___boxed(lean_object* v_x_1251_, lean_object* v_x_1252_, lean_object* v_x_1253_, lean_object* v_x_1254_, lean_object* v_x_1255_){
_start:
{
size_t v_x_71929__boxed_1256_; size_t v_x_71930__boxed_1257_; lean_object* v_res_1258_; 
v_x_71929__boxed_1256_ = lean_unbox_usize(v_x_1252_);
lean_dec(v_x_1252_);
v_x_71930__boxed_1257_ = lean_unbox_usize(v_x_1253_);
lean_dec(v_x_1253_);
v_res_1258_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8_spec__16___redArg(v_x_1251_, v_x_71929__boxed_1256_, v_x_71930__boxed_1257_, v_x_1254_, v_x_1255_);
return v_res_1258_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8___redArg(lean_object* v_x_1259_, lean_object* v_x_1260_, lean_object* v_x_1261_){
_start:
{
size_t v___x_1262_; size_t v___x_1263_; size_t v___x_1264_; uint64_t v___x_1265_; size_t v___x_1266_; size_t v___x_1267_; lean_object* v___x_1268_; 
v___x_1262_ = lean_ptr_addr(v_x_1260_);
v___x_1263_ = ((size_t)3ULL);
v___x_1264_ = lean_usize_shift_right(v___x_1262_, v___x_1263_);
v___x_1265_ = lean_usize_to_uint64(v___x_1264_);
v___x_1266_ = lean_uint64_to_usize(v___x_1265_);
v___x_1267_ = ((size_t)1ULL);
v___x_1268_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8_spec__16___redArg(v_x_1259_, v___x_1266_, v___x_1267_, v_x_1260_, v_x_1261_);
return v___x_1268_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__9___redArg(lean_object* v_upperBound_1276_, lean_object* v___x_1277_, lean_object* v_a_1278_, lean_object* v_b_1279_, lean_object* v___y_1280_, lean_object* v___y_1281_, lean_object* v___y_1282_, lean_object* v___y_1283_, lean_object* v___y_1284_, lean_object* v___y_1285_, lean_object* v___y_1286_, lean_object* v___y_1287_, lean_object* v___y_1288_, lean_object* v___y_1289_, lean_object* v___y_1290_){
_start:
{
lean_object* v_a_1293_; lean_object* v___y_1299_; uint8_t v___x_1306_; 
v___x_1306_ = lean_nat_dec_lt(v_a_1278_, v_upperBound_1276_);
if (v___x_1306_ == 0)
{
uint8_t v_tag_1307_; 
lean_dec(v_a_1278_);
v_tag_1307_ = 0;
struct lean_results_1 _res = {v_b_1279_, v_tag_1307_};
return _res;
}
else
{
lean_object* v_snd_1308_; lean_object* v_snd_1309_; lean_object* v_fst_1310_; lean_object* v___x_1312_; uint8_t v_isShared_1313_; uint8_t v_isSharedCheck_1399_; 
v_snd_1308_ = lean_ctor_get(v_b_1279_, 1);
lean_inc(v_snd_1308_);
v_snd_1309_ = lean_ctor_get(v_snd_1308_, 1);
lean_inc(v_snd_1309_);
v_fst_1310_ = lean_ctor_get(v_b_1279_, 0);
v_isSharedCheck_1399_ = !lean_is_exclusive(v_b_1279_);
if (v_isSharedCheck_1399_ == 0)
{
lean_object* v_unused_1400_; 
v_unused_1400_ = lean_ctor_get(v_b_1279_, 1);
lean_dec(v_unused_1400_);
v___x_1312_ = v_b_1279_;
v_isShared_1313_ = v_isSharedCheck_1399_;
goto v_resetjp_1311_;
}
else
{
lean_inc(v_fst_1310_);
lean_dec(v_b_1279_);
v___x_1312_ = lean_box(0);
v_isShared_1313_ = v_isSharedCheck_1399_;
goto v_resetjp_1311_;
}
v_resetjp_1311_:
{
lean_object* v_fst_1314_; lean_object* v___x_1316_; uint8_t v_isShared_1317_; uint8_t v_isSharedCheck_1397_; 
v_fst_1314_ = lean_ctor_get(v_snd_1308_, 0);
v_isSharedCheck_1397_ = !lean_is_exclusive(v_snd_1308_);
if (v_isSharedCheck_1397_ == 0)
{
lean_object* v_unused_1398_; 
v_unused_1398_ = lean_ctor_get(v_snd_1308_, 1);
lean_dec(v_unused_1398_);
v___x_1316_ = v_snd_1308_;
v_isShared_1317_ = v_isSharedCheck_1397_;
goto v_resetjp_1315_;
}
else
{
lean_inc(v_fst_1314_);
lean_dec(v_snd_1308_);
v___x_1316_ = lean_box(0);
v_isShared_1317_ = v_isSharedCheck_1397_;
goto v_resetjp_1315_;
}
v_resetjp_1315_:
{
lean_object* v_fst_1318_; lean_object* v_snd_1319_; lean_object* v___x_1321_; uint8_t v_isShared_1322_; uint8_t v_isSharedCheck_1396_; 
v_fst_1318_ = lean_ctor_get(v_snd_1309_, 0);
v_snd_1319_ = lean_ctor_get(v_snd_1309_, 1);
v_isSharedCheck_1396_ = !lean_is_exclusive(v_snd_1309_);
if (v_isSharedCheck_1396_ == 0)
{
v___x_1321_ = v_snd_1309_;
v_isShared_1322_ = v_isSharedCheck_1396_;
goto v_resetjp_1320_;
}
else
{
lean_inc(v_snd_1319_);
lean_inc(v_fst_1318_);
lean_dec(v_snd_1309_);
v___x_1321_ = lean_box(0);
v_isShared_1322_ = v_isSharedCheck_1396_;
goto v_resetjp_1320_;
}
v_resetjp_1320_:
{
lean_object* v___x_1323_; lean_object* v_type_1324_; lean_object* v_value_1325_; lean_object* v___y_1327_; lean_object* v___y_1328_; lean_object* v___y_1329_; uint8_t v___y_1330_; lean_object* v___y_1331_; lean_object* v_fst_1344_; uint8_t v_snd_1345_; lean_object* v___y_1357_; lean_object* v___x_1361_; uint8_t v___x_1362_; 
v___x_1323_ = lean_array_fget_borrowed(v___x_1277_, v_a_1278_);
v_type_1324_ = lean_ctor_get(v___x_1323_, 1);
v_value_1325_ = lean_ctor_get(v___x_1323_, 2);
v___x_1361_ = l_Lean_Expr_cleanupAnnotations(v_type_1324_);
v___x_1362_ = l_Lean_Expr_isApp(v___x_1361_);
if (v___x_1362_ == 0)
{
lean_object* v___x_1363_; lean_object* v___x_1364_; 
lean_dec_ref(v___x_1361_);
lean_del_object(v___x_1321_);
lean_del_object(v___x_1316_);
lean_del_object(v___x_1312_);
v___x_1363_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__9___redArg___lam__0(v_fst_1318_, v_snd_1319_, v_fst_1314_, v_fst_1310_, v___x_1363_, v___y_1280_, v___y_1281_, v___y_1282_, v___y_1283_, v___y_1284_, v___y_1285_, v___y_1286_, v___y_1287_, v___y_1288_, v___y_1289_, v___y_1290_);
v___x_1364_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1364_, 0, _res.v0);
}
v___y_1299_ = v___x_1364_;
goto v___jp_1298_;
}
else
{
lean_object* v___x_1365_; uint8_t v___x_1366_; 
v___x_1365_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1361_);
v___x_1366_ = l_Lean_Expr_isApp(v___x_1365_);
if (v___x_1366_ == 0)
{
lean_object* v___x_1367_; lean_object* v___x_1368_; 
lean_dec_ref(v___x_1365_);
lean_dec_ref(v___x_1361_);
lean_del_object(v___x_1321_);
lean_del_object(v___x_1316_);
lean_del_object(v___x_1312_);
v___x_1367_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__9___redArg___lam__0(v_fst_1318_, v_snd_1319_, v_fst_1314_, v_fst_1310_, v___x_1367_, v___y_1280_, v___y_1281_, v___y_1282_, v___y_1283_, v___y_1284_, v___y_1285_, v___y_1286_, v___y_1287_, v___y_1288_, v___y_1289_, v___y_1290_);
v___x_1368_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1368_, 0, _res.v0);
}
v___y_1299_ = v___x_1368_;
goto v___jp_1298_;
}
else
{
lean_object* v___x_1369_; uint8_t v___x_1370_; 
v___x_1369_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1365_);
v___x_1370_ = l_Lean_Expr_isApp(v___x_1369_);
if (v___x_1370_ == 0)
{
lean_object* v___x_1371_; lean_object* v___x_1372_; 
lean_dec_ref(v___x_1369_);
lean_dec_ref(v___x_1365_);
lean_dec_ref(v___x_1361_);
lean_del_object(v___x_1321_);
lean_del_object(v___x_1316_);
lean_del_object(v___x_1312_);
v___x_1371_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__9___redArg___lam__0(v_fst_1318_, v_snd_1319_, v_fst_1314_, v_fst_1310_, v___x_1371_, v___y_1280_, v___y_1281_, v___y_1282_, v___y_1283_, v___y_1284_, v___y_1285_, v___y_1286_, v___y_1287_, v___y_1288_, v___y_1289_, v___y_1290_);
v___x_1372_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1372_, 0, _res.v0);
}
v___y_1299_ = v___x_1372_;
goto v___jp_1298_;
}
else
{
lean_object* v___x_1373_; lean_object* v___x_1374_; uint8_t v___x_1375_; 
v___x_1373_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1369_);
lean_dec_ref(v___x_1369_);
v___x_1374_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__9___redArg___closed__1));
v___x_1375_ = l_Lean_Expr_isConstOf(v___x_1373_, v___x_1374_);
lean_dec_ref(v___x_1373_);
if (v___x_1375_ == 0)
{
lean_object* v___x_1376_; lean_object* v___x_1377_; 
lean_dec_ref(v___x_1365_);
lean_dec_ref(v___x_1361_);
lean_del_object(v___x_1321_);
lean_del_object(v___x_1316_);
lean_del_object(v___x_1312_);
v___x_1376_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__9___redArg___lam__0(v_fst_1318_, v_snd_1319_, v_fst_1314_, v_fst_1310_, v___x_1376_, v___y_1280_, v___y_1281_, v___y_1282_, v___y_1283_, v___y_1284_, v___y_1285_, v___y_1286_, v___y_1287_, v___y_1288_, v___y_1289_, v___y_1290_);
v___x_1377_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1377_, 0, _res.v0);
}
v___y_1299_ = v___x_1377_;
goto v___jp_1298_;
}
else
{
lean_object* v_arg_1378_; lean_object* v___x_1379_; lean_object* v___x_1380_; uint8_t v___x_1381_; 
v_arg_1378_ = lean_ctor_get(v___x_1361_, 1);
lean_inc_ref(v_arg_1378_);
lean_dec_ref(v___x_1361_);
v___x_1379_ = l_Lean_Expr_cleanupAnnotations(v_arg_1378_);
lean_dec_ref(v_arg_1378_);
v___x_1380_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint_0__Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintProc___redArg___closed__2));
v___x_1381_ = l_Lean_Expr_isConstOf(v___x_1379_, v___x_1380_);
lean_dec_ref(v___x_1379_);
if (v___x_1381_ == 0)
{
lean_object* v___x_1382_; lean_object* v___x_1383_; lean_object* v___x_1384_; 
lean_dec_ref(v___x_1365_);
lean_del_object(v___x_1321_);
lean_del_object(v___x_1316_);
lean_del_object(v___x_1312_);
v___x_1382_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1382_, 0, v_fst_1318_);
lean_ctor_set(v___x_1382_, 1, v_snd_1319_);
v___x_1383_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1383_, 0, v_fst_1314_);
lean_ctor_set(v___x_1383_, 1, v___x_1382_);
v___x_1384_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1384_, 0, v_fst_1310_);
lean_ctor_set(v___x_1384_, 1, v___x_1383_);
v_a_1293_ = v___x_1384_;
goto v___jp_1292_;
}
else
{
lean_object* v_arg_1385_; lean_object* v___x_1386_; uint8_t v___x_1387_; 
v_arg_1385_ = lean_ctor_get(v___x_1365_, 1);
lean_inc_ref(v_arg_1385_);
lean_dec_ref(v___x_1365_);
v___x_1386_ = l_Lean_Expr_cleanupAnnotations(v_arg_1385_);
v___x_1387_ = l_Lean_Expr_isApp(v___x_1386_);
if (v___x_1387_ == 0)
{
lean_object* v___x_1388_; lean_object* v___x_1389_; 
lean_dec_ref(v___x_1386_);
v___x_1388_ = lean_box(0);
v___x_1389_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__9___redArg___lam__1(v_arg_1385_, v___x_1388_);
v___y_1357_ = v___x_1389_;
goto v___jp_1356_;
}
else
{
lean_object* v___x_1390_; lean_object* v___x_1391_; uint8_t v___x_1392_; 
v___x_1390_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1386_);
v___x_1391_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__9___redArg___closed__3));
v___x_1392_ = l_Lean_Expr_isConstOf(v___x_1390_, v___x_1391_);
lean_dec_ref(v___x_1390_);
if (v___x_1392_ == 0)
{
lean_object* v___x_1393_; lean_object* v___x_1394_; 
lean_dec_ref(v___x_1386_);
v___x_1393_ = lean_box(0);
v___x_1394_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__9___redArg___lam__1(v_arg_1385_, v___x_1393_);
v___y_1357_ = v___x_1394_;
goto v___jp_1356_;
}
else
{
lean_object* v_arg_1395_; 
lean_dec_ref(v_arg_1385_);
v_arg_1395_ = lean_ctor_get(v___x_1386_, 1);
lean_inc_ref(v_arg_1395_);
lean_dec_ref(v___x_1386_);
v_fst_1344_ = v_arg_1395_;
v_snd_1345_ = v___x_1392_;
goto v___jp_1343_;
}
}
}
}
}
}
}
v___jp_1326_:
{
lean_object* v___x_1332_; lean_object* v___x_1333_; lean_object* v___x_1335_; 
lean_inc_ref(v_value_1325_);
v___x_1332_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1332_, 0, v_value_1325_);
lean_ctor_set_uint8(v___x_1332_, sizeof(void*)*1, v___y_1330_);
v___x_1333_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8___redArg(v_fst_1310_, v___y_1328_, v___x_1332_);
if (v_isShared_1322_ == 0)
{
lean_ctor_set(v___x_1321_, 1, v___y_1331_);
lean_ctor_set(v___x_1321_, 0, v___y_1327_);
v___x_1335_ = v___x_1321_;
goto v_reusejp_1334_;
}
else
{
lean_object* v_reuseFailAlloc_1342_; 
v_reuseFailAlloc_1342_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1342_, 0, v___y_1327_);
lean_ctor_set(v_reuseFailAlloc_1342_, 1, v___y_1331_);
v___x_1335_ = v_reuseFailAlloc_1342_;
goto v_reusejp_1334_;
}
v_reusejp_1334_:
{
lean_object* v___x_1337_; 
if (v_isShared_1317_ == 0)
{
lean_ctor_set(v___x_1316_, 1, v___x_1335_);
lean_ctor_set(v___x_1316_, 0, v___y_1329_);
v___x_1337_ = v___x_1316_;
goto v_reusejp_1336_;
}
else
{
lean_object* v_reuseFailAlloc_1341_; 
v_reuseFailAlloc_1341_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1341_, 0, v___y_1329_);
lean_ctor_set(v_reuseFailAlloc_1341_, 1, v___x_1335_);
v___x_1337_ = v_reuseFailAlloc_1341_;
goto v_reusejp_1336_;
}
v_reusejp_1336_:
{
lean_object* v___x_1339_; 
if (v_isShared_1313_ == 0)
{
lean_ctor_set(v___x_1312_, 1, v___x_1337_);
lean_ctor_set(v___x_1312_, 0, v___x_1333_);
v___x_1339_ = v___x_1312_;
goto v_reusejp_1338_;
}
else
{
lean_object* v_reuseFailAlloc_1340_; 
v_reuseFailAlloc_1340_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1340_, 0, v___x_1333_);
lean_ctor_set(v_reuseFailAlloc_1340_, 1, v___x_1337_);
v___x_1339_ = v_reuseFailAlloc_1340_;
goto v_reusejp_1338_;
}
v_reusejp_1338_:
{
v_a_1293_ = v___x_1339_;
goto v___jp_1292_;
}
}
}
}
v___jp_1343_:
{
uint8_t v___x_1346_; 
v___x_1346_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__5___redArg(v_fst_1318_, v_fst_1344_);
if (v___x_1346_ == 0)
{
lean_object* v___x_1347_; lean_object* v___x_1348_; lean_object* v___x_1349_; uint32_t v___x_1350_; lean_object* v___x_1351_; uint8_t v___x_1352_; 
v___x_1347_ = lean_box(0);
lean_inc_ref_n(v_fst_1344_, 2);
v___x_1348_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__6___redArg(v_fst_1318_, v_fst_1344_, v___x_1347_);
lean_inc(v_a_1278_);
v___x_1349_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__7___redArg(v_fst_1314_, v_a_1278_, v_fst_1344_);
v___x_1350_ = l_Lean_Expr_approxDepth(v_fst_1344_);
v___x_1351_ = lean_uint32_to_nat(v___x_1350_);
v___x_1352_ = lean_nat_dec_le(v_snd_1319_, v___x_1351_);
if (v___x_1352_ == 0)
{
lean_dec(v_snd_1319_);
v___y_1327_ = v___x_1348_;
v___y_1328_ = v_fst_1344_;
v___y_1329_ = v___x_1349_;
v___y_1330_ = v_snd_1345_;
v___y_1331_ = v___x_1351_;
goto v___jp_1326_;
}
else
{
lean_dec(v___x_1351_);
v___y_1327_ = v___x_1348_;
v___y_1328_ = v_fst_1344_;
v___y_1329_ = v___x_1349_;
v___y_1330_ = v_snd_1345_;
v___y_1331_ = v_snd_1319_;
goto v___jp_1326_;
}
}
else
{
lean_object* v___x_1353_; lean_object* v___x_1354_; lean_object* v___x_1355_; 
lean_dec_ref(v_fst_1344_);
lean_del_object(v___x_1321_);
lean_del_object(v___x_1316_);
lean_del_object(v___x_1312_);
v___x_1353_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1353_, 0, v_fst_1318_);
lean_ctor_set(v___x_1353_, 1, v_snd_1319_);
v___x_1354_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1354_, 0, v_fst_1314_);
lean_ctor_set(v___x_1354_, 1, v___x_1353_);
v___x_1355_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1355_, 0, v_fst_1310_);
lean_ctor_set(v___x_1355_, 1, v___x_1354_);
v_a_1293_ = v___x_1355_;
goto v___jp_1292_;
}
}
v___jp_1356_:
{
lean_object* v_fst_1358_; lean_object* v_snd_1359_; uint8_t v___x_1360_; 
v_fst_1358_ = lean_ctor_get(v___y_1357_, 0);
lean_inc(v_fst_1358_);
v_snd_1359_ = lean_ctor_get(v___y_1357_, 1);
lean_inc(v_snd_1359_);
lean_dec_ref(v___y_1357_);
v___x_1360_ = lean_unbox(v_snd_1359_);
lean_dec(v_snd_1359_);
v_fst_1344_ = v_fst_1358_;
v_snd_1345_ = v___x_1360_;
goto v___jp_1343_;
}
}
}
}
}
v___jp_1292_:
{
lean_object* v___x_1294_; lean_object* v___x_1295_; 
v___x_1294_ = lean_unsigned_to_nat(1u);
v___x_1295_ = lean_nat_add(v_a_1278_, v___x_1294_);
lean_dec(v_a_1278_);
v_a_1278_ = v___x_1295_;
v_b_1279_ = v_a_1293_;
goto _start;
}
v___jp_1298_:
{
if (lean_ptr_tag(v___y_1299_) == 0)
{
lean_object* v_a_1300_; 
v_a_1300_ = lean_ctor_get(v___y_1299_, 0);
lean_inc(v_a_1300_);
lean_dec_ref_known(v___y_1299_, 1);
if (lean_obj_tag(v_a_1300_) == 0)
{
lean_object* v_a_1301_; uint8_t v_tag_1302_; 
lean_dec(v_a_1278_);
v_a_1301_ = lean_ctor_get(v_a_1300_, 0);
lean_inc(v_a_1301_);
lean_dec_ref_known(v_a_1300_, 1);
v_tag_1302_ = 0;
struct lean_results_1 _res = {v_a_1301_, v_tag_1302_};
return _res;
}
else
{
lean_object* v_a_1303_; 
v_a_1303_ = lean_ctor_get(v_a_1300_, 0);
lean_inc(v_a_1303_);
lean_dec_ref_known(v_a_1300_, 1);
v_a_1293_ = v_a_1303_;
goto v___jp_1292_;
}
}
else
{
lean_object* v_a_1304_; uint8_t v_tag_1305_; 
lean_dec(v_a_1278_);
v_a_1304_ = lean_ctor_get(v___y_1299_, 0);
lean_inc(v_a_1304_);
lean_dec_ref_known(v___y_1299_, 1);
v_tag_1305_ = 1;
struct lean_results_1 _res = {v_a_1304_, v_tag_1305_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__9___redArg___boxed(lean_object* v_upperBound_1401_, lean_object* v___x_1402_, lean_object* v_a_1403_, lean_object* v_b_1404_, lean_object* v___y_1405_, lean_object* v___y_1406_, lean_object* v___y_1407_, lean_object* v___y_1408_, lean_object* v___y_1409_, lean_object* v___y_1410_, lean_object* v___y_1411_, lean_object* v___y_1412_, lean_object* v___y_1413_, lean_object* v___y_1414_, lean_object* v___y_1415_, lean_object* v___y_1416_){
_start:
{
lean_object* v_res_1417_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__9___redArg(v_upperBound_1401_, v___x_1402_, v_a_1403_, v_b_1404_, v___y_1405_, v___y_1406_, v___y_1407_, v___y_1408_, v___y_1409_, v___y_1410_, v___y_1411_, v___y_1412_, v___y_1413_, v___y_1414_, v___y_1415_);
v_res_1417_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1417_, 0, _res.v0);
}
lean_dec(v___y_1415_);
lean_dec_ref(v___y_1414_);
lean_dec(v___y_1413_);
lean_dec_ref(v___y_1412_);
lean_dec(v___y_1411_);
lean_dec_ref(v___y_1410_);
lean_dec(v___y_1409_);
lean_dec_ref(v___y_1408_);
lean_dec(v___y_1407_);
lean_dec(v___y_1406_);
lean_dec_ref(v___y_1405_);
lean_dec_ref(v___x_1402_);
lean_dec(v_upperBound_1401_);
return v_res_1417_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__0(void){
_start:
{
lean_object* v___x_1418_; 
v___x_1418_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1418_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1419_; lean_object* v_relevantHypsMap_1420_; 
v___x_1419_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__0, &l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__0);
v_relevantHypsMap_1420_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_relevantHypsMap_1420_, 0, v___x_1419_);
return v_relevantHypsMap_1420_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__2(void){
_start:
{
lean_object* v___x_1421_; lean_object* v___x_1422_; lean_object* v___x_1423_; 
v___x_1421_ = lean_box(0);
v___x_1422_ = lean_unsigned_to_nat(16u);
v___x_1423_ = lean_mk_array(v___x_1422_, v___x_1421_);
return v___x_1423_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__3(void){
_start:
{
lean_object* v___x_1424_; lean_object* v___x_1425_; lean_object* v_relevantHypsIdxMap_1426_; 
v___x_1424_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__2, &l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__2);
v___x_1425_ = lean_unsigned_to_nat(0u);
v_relevantHypsIdxMap_1426_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_relevantHypsIdxMap_1426_, 0, v___x_1425_);
lean_ctor_set(v_relevantHypsIdxMap_1426_, 1, v___x_1424_);
return v_relevantHypsIdxMap_1426_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__4(void){
_start:
{
lean_object* v_minDepth_1427_; lean_object* v_relevantHypsIdxMap_1428_; lean_object* v___x_1429_; 
v_minDepth_1427_ = lean_uint64_to_nat(4294967296ULL);
v_relevantHypsIdxMap_1428_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__3, &l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__3_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__3);
v___x_1429_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1429_, 0, v_relevantHypsIdxMap_1428_);
lean_ctor_set(v___x_1429_, 1, v_minDepth_1427_);
return v___x_1429_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__5(void){
_start:
{
lean_object* v___x_1430_; lean_object* v_relevantHypsIdxMap_1431_; lean_object* v___x_1432_; 
v___x_1430_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__4, &l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__4_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__4);
v_relevantHypsIdxMap_1431_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__3, &l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__3_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__3);
v___x_1432_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1432_, 0, v_relevantHypsIdxMap_1431_);
lean_ctor_set(v___x_1432_, 1, v___x_1430_);
return v___x_1432_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__6(void){
_start:
{
lean_object* v___x_1433_; lean_object* v_relevantHypsMap_1434_; lean_object* v___x_1435_; 
v___x_1433_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__5, &l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__5_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__5);
v_relevantHypsMap_1434_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__1);
v___x_1435_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1435_, 0, v_relevantHypsMap_1434_);
lean_ctor_set(v___x_1435_, 1, v___x_1433_);
return v___x_1435_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__8(void){
_start:
{
lean_object* v___x_1437_; lean_object* v___x_1438_; 
v___x_1437_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__7));
v___x_1438_ = l_Lean_stringToMessageData(v___x_1437_);
return v___x_1438_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0(lean_object* v___y_1439_, lean_object* v___y_1440_, lean_object* v___y_1441_, lean_object* v___y_1442_, lean_object* v___y_1443_, lean_object* v___y_1444_, lean_object* v___y_1445_, lean_object* v___y_1446_, lean_object* v___y_1447_, lean_object* v___y_1448_, lean_object* v___y_1449_){
_start:
{
lean_object* v___x_1451_; lean_object* v_hypotheses_1452_; lean_object* v___x_1453_; lean_object* v___x_1454_; lean_object* v___x_1455_; lean_object* v___y_1456_; uint8_t v___y_1457_; 
v___x_1451_ = lean_st_ref_get(v___y_1440_);
v_hypotheses_1452_ = lean_ctor_get(v___x_1451_, 3);
lean_inc_ref(v_hypotheses_1452_);
lean_dec(v___x_1451_);
v___x_1453_ = lean_unsigned_to_nat(0u);
v___x_1454_ = lean_array_get_size(v_hypotheses_1452_);
v___x_1455_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__6, &l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__6_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__6);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__9___redArg(v___x_1454_, v_hypotheses_1452_, v___x_1453_, v___x_1455_, v___y_1439_, v___y_1440_, v___y_1441_, v___y_1442_, v___y_1443_, v___y_1444_, v___y_1445_, v___y_1446_, v___y_1447_, v___y_1448_, v___y_1449_);
v___y_1456_ = _res.v0;
v___y_1457_ = _res.v1;
}
lean_dec_ref(v_hypotheses_1452_);
if (v___y_1457_ == 0)
{
lean_object* v_snd_1458_; lean_object* v_snd_1459_; lean_object* v_fst_1460_; lean_object* v___x_1462_; uint8_t v_isShared_1463_; uint8_t v_isSharedCheck_1547_; 
v_snd_1458_ = lean_ctor_get(v___y_1456_, 1);
lean_inc(v_snd_1458_);
v_snd_1459_ = lean_ctor_get(v_snd_1458_, 1);
lean_inc(v_snd_1459_);
v_fst_1460_ = lean_ctor_get(v___y_1456_, 0);
v_isSharedCheck_1547_ = !lean_is_exclusive(v___y_1456_);
if (v_isSharedCheck_1547_ == 0)
{
lean_object* v_unused_1548_; 
v_unused_1548_ = lean_ctor_get(v___y_1456_, 1);
lean_dec(v_unused_1548_);
v___x_1462_ = v___y_1456_;
v_isShared_1463_ = v_isSharedCheck_1547_;
goto v_resetjp_1461_;
}
else
{
lean_inc(v_fst_1460_);
lean_dec(v___y_1456_);
v___x_1462_ = lean_box(0);
v_isShared_1463_ = v_isSharedCheck_1547_;
goto v_resetjp_1461_;
}
v_resetjp_1461_:
{
lean_object* v_fst_1464_; lean_object* v___x_1466_; uint8_t v_isShared_1467_; uint8_t v_isSharedCheck_1545_; 
v_fst_1464_ = lean_ctor_get(v_snd_1458_, 0);
v_isSharedCheck_1545_ = !lean_is_exclusive(v_snd_1458_);
if (v_isSharedCheck_1545_ == 0)
{
lean_object* v_unused_1546_; 
v_unused_1546_ = lean_ctor_get(v_snd_1458_, 1);
lean_dec(v_unused_1546_);
v___x_1466_ = v_snd_1458_;
v_isShared_1467_ = v_isSharedCheck_1545_;
goto v_resetjp_1465_;
}
else
{
lean_inc(v_fst_1464_);
lean_dec(v_snd_1458_);
v___x_1466_ = lean_box(0);
v_isShared_1467_ = v_isSharedCheck_1545_;
goto v_resetjp_1465_;
}
v_resetjp_1465_:
{
lean_object* v_snd_1468_; lean_object* v___x_1470_; uint8_t v_isShared_1471_; uint8_t v_isSharedCheck_1543_; 
v_snd_1468_ = lean_ctor_get(v_snd_1459_, 1);
v_isSharedCheck_1543_ = !lean_is_exclusive(v_snd_1459_);
if (v_isSharedCheck_1543_ == 0)
{
lean_object* v_unused_1544_; 
v_unused_1544_ = lean_ctor_get(v_snd_1459_, 0);
lean_dec(v_unused_1544_);
v___x_1470_ = v_snd_1459_;
v_isShared_1471_ = v_isSharedCheck_1543_;
goto v_resetjp_1469_;
}
else
{
lean_inc(v_snd_1468_);
lean_dec(v_snd_1459_);
v___x_1470_ = lean_box(0);
v_isShared_1471_ = v_isSharedCheck_1543_;
goto v_resetjp_1469_;
}
v_resetjp_1469_:
{
lean_object* v___y_1473_; lean_object* v___y_1474_; lean_object* v___y_1475_; lean_object* v___y_1476_; lean_object* v___y_1477_; lean_object* v___y_1478_; lean_object* v___y_1479_; lean_object* v___y_1480_; lean_object* v___y_1481_; lean_object* v___y_1482_; lean_object* v___y_1483_; lean_object* v_toCold_1526_; lean_object* v_options_1527_; uint8_t v_hasTrace_1528_; 
v_toCold_1526_ = lean_ctor_get(v___y_1448_, 0);
v_options_1527_ = lean_ctor_get(v_toCold_1526_, 2);
v_hasTrace_1528_ = lean_ctor_get_uint8(v_options_1527_, sizeof(void*)*1);
if (v_hasTrace_1528_ == 0)
{
lean_del_object(v___x_1462_);
v___y_1473_ = v___y_1439_;
v___y_1474_ = v___y_1440_;
v___y_1475_ = v___y_1441_;
v___y_1476_ = v___y_1442_;
v___y_1477_ = v___y_1443_;
v___y_1478_ = v___y_1444_;
v___y_1479_ = v___y_1445_;
v___y_1480_ = v___y_1446_;
v___y_1481_ = v___y_1447_;
v___y_1482_ = v___y_1448_;
v___y_1483_ = v___y_1449_;
goto v___jp_1472_;
}
else
{
lean_object* v_inheritedTraceOptions_1529_; lean_object* v___x_1530_; lean_object* v___x_1531_; uint8_t v___x_1532_; 
v_inheritedTraceOptions_1529_ = lean_ctor_get(v_toCold_1526_, 11);
v___x_1530_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___closed__2));
v___x_1531_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___closed__5, &l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___closed__5_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg___closed__5);
v___x_1532_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1529_, v_options_1527_, v___x_1531_);
if (v___x_1532_ == 0)
{
lean_del_object(v___x_1462_);
v___y_1473_ = v___y_1439_;
v___y_1474_ = v___y_1440_;
v___y_1475_ = v___y_1441_;
v___y_1476_ = v___y_1442_;
v___y_1477_ = v___y_1443_;
v___y_1478_ = v___y_1444_;
v___y_1479_ = v___y_1445_;
v___y_1480_ = v___y_1446_;
v___y_1481_ = v___y_1447_;
v___y_1482_ = v___y_1448_;
v___y_1483_ = v___y_1449_;
goto v___jp_1472_;
}
else
{
lean_object* v___x_1533_; lean_object* v___x_1534_; lean_object* v___x_1535_; lean_object* v___x_1536_; lean_object* v___x_1538_; 
v___x_1533_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__8, &l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__8_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___closed__8);
v___x_1534_ = l_Nat_reprFast(v_snd_1468_);
v___x_1535_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1535_, 0, v___x_1534_);
v___x_1536_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1536_, 0, v___x_1535_);
if (v_isShared_1463_ == 0)
{
lean_ctor_set_tag(v___x_1462_, 8);
lean_ctor_set(v___x_1462_, 1, v___x_1536_);
lean_ctor_set(v___x_1462_, 0, v___x_1533_);
v___x_1538_ = v___x_1462_;
goto v_reusejp_1537_;
}
else
{
lean_object* v_reuseFailAlloc_1542_; 
v_reuseFailAlloc_1542_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1542_, 0, v___x_1533_);
lean_ctor_set(v_reuseFailAlloc_1542_, 1, v___x_1536_);
v___x_1538_ = v_reuseFailAlloc_1542_;
goto v_reusejp_1537_;
}
v_reusejp_1537_:
{
lean_object* v___y_1539_; uint8_t v___y_1540_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__1___redArg(v___x_1530_, v___x_1538_, v___y_1446_, v___y_1447_, v___y_1448_, v___y_1449_);
v___y_1539_ = _res.v0;
v___y_1540_ = _res.v1;
}
if (v___y_1540_ == 0)
{
lean_dec(v___y_1539_);
v___y_1473_ = v___y_1439_;
v___y_1474_ = v___y_1440_;
v___y_1475_ = v___y_1441_;
v___y_1476_ = v___y_1442_;
v___y_1477_ = v___y_1443_;
v___y_1478_ = v___y_1444_;
v___y_1479_ = v___y_1445_;
v___y_1480_ = v___y_1446_;
v___y_1481_ = v___y_1447_;
v___y_1482_ = v___y_1448_;
v___y_1483_ = v___y_1449_;
goto v___jp_1472_;
}
else
{
uint8_t v_tag_1541_; 
lean_del_object(v___x_1470_);
lean_dec(v_snd_1468_);
lean_del_object(v___x_1466_);
lean_dec(v_fst_1464_);
lean_dec(v_fst_1460_);
v_tag_1541_ = 1;
struct lean_results_1 _res = {v___y_1539_, v_tag_1541_};
return _res;
}
}
}
}
v___jp_1472_:
{
uint8_t v___x_1484_; 
v___x_1484_ = l_Lean_PersistentHashMap_Node_isEmpty___redArg(v_fst_1460_);
if (v___x_1484_ == 0)
{
lean_object* v_config_1485_; lean_object* v_maxSteps_1486_; lean_object* v___x_1487_; lean_object* v___x_1489_; 
v_config_1485_ = lean_ctor_get(v___y_1473_, 0);
v_maxSteps_1486_ = lean_ctor_get(v_config_1485_, 1);
v___x_1487_ = lean_unsigned_to_nat(2u);
lean_inc(v_maxSteps_1486_);
if (v_isShared_1467_ == 0)
{
lean_ctor_set(v___x_1466_, 1, v___x_1487_);
lean_ctor_set(v___x_1466_, 0, v_maxSteps_1486_);
v___x_1489_ = v___x_1466_;
goto v_reusejp_1488_;
}
else
{
lean_object* v_reuseFailAlloc_1522_; 
v_reuseFailAlloc_1522_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1522_, 0, v_maxSteps_1486_);
lean_ctor_set(v_reuseFailAlloc_1522_, 1, v___x_1487_);
v___x_1489_ = v_reuseFailAlloc_1522_;
goto v_reusejp_1488_;
}
v_reusejp_1488_:
{
lean_object* v___x_1490_; lean_object* v_hypotheses_1491_; lean_object* v___x_1492_; lean_object* v_newHyps_1493_; lean_object* v___x_1494_; lean_object* v___x_1496_; 
v___x_1490_ = lean_st_ref_get(v___y_1474_);
v_hypotheses_1491_ = lean_ctor_get(v___x_1490_, 3);
lean_inc_ref(v_hypotheses_1491_);
lean_dec(v___x_1490_);
v___x_1492_ = lean_array_get_size(v_hypotheses_1491_);
v_newHyps_1493_ = lean_mk_empty_array_with_capacity(v___x_1492_);
v___x_1494_ = lean_box(0);
if (v_isShared_1471_ == 0)
{
lean_ctor_set(v___x_1470_, 1, v_newHyps_1493_);
lean_ctor_set(v___x_1470_, 0, v___x_1494_);
v___x_1496_ = v___x_1470_;
goto v_reusejp_1495_;
}
else
{
lean_object* v_reuseFailAlloc_1521_; 
v_reuseFailAlloc_1521_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1521_, 0, v___x_1494_);
lean_ctor_set(v_reuseFailAlloc_1521_, 1, v_newHyps_1493_);
v___x_1496_ = v_reuseFailAlloc_1521_;
goto v_reusejp_1495_;
}
v_reusejp_1495_:
{
lean_object* v___y_1497_; uint8_t v___y_1498_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg(v___x_1492_, v_hypotheses_1491_, v_snd_1468_, v___x_1484_, v___x_1489_, v_fst_1464_, v_fst_1460_, v___x_1453_, v___x_1496_, v___y_1473_, v___y_1474_, v___y_1475_, v___y_1476_, v___y_1477_, v___y_1478_, v___y_1479_, v___y_1480_, v___y_1481_, v___y_1482_, v___y_1483_);
v___y_1497_ = _res.v0;
v___y_1498_ = _res.v1;
}
lean_dec(v_fst_1464_);
lean_dec(v_snd_1468_);
lean_dec_ref(v_hypotheses_1491_);
if (v___y_1498_ == 0)
{
lean_object* v_fst_1499_; 
v_fst_1499_ = lean_ctor_get(v___y_1497_, 0);
if (!lean_is_scalar(v_fst_1499_))
{
lean_object* v_val_1518_; uint8_t v_tag_1519_; 
lean_inc_ref(v_fst_1499_);
lean_dec(v___y_1497_);
v_val_1518_ = lean_ctor_get(v_fst_1499_, 0);
lean_inc(v_val_1518_);
lean_dec_ref_known(v_fst_1499_, 1);
v_tag_1519_ = 0;
struct lean_results_1 _res = {v_val_1518_, v_tag_1519_};
return _res;
}
else
{
lean_object* v_snd_1500_; lean_object* v___x_1501_; lean_object* v_caches_1502_; lean_object* v_typeAnalysis_1503_; lean_object* v_target_1504_; uint8_t v_didChange_1505_; lean_object* v_eprBvProblem_1506_; lean_object* v___x_1508_; uint8_t v_isShared_1509_; uint8_t v_isSharedCheck_1516_; 
v_snd_1500_ = lean_ctor_get(v___y_1497_, 1);
lean_inc(v_snd_1500_);
lean_dec(v___y_1497_);
v___x_1501_ = lean_st_ref_take(v___y_1474_);
v_caches_1502_ = lean_ctor_get(v___x_1501_, 0);
v_typeAnalysis_1503_ = lean_ctor_get(v___x_1501_, 1);
v_target_1504_ = lean_ctor_get(v___x_1501_, 2);
v_didChange_1505_ = lean_ctor_get_uint8(v___x_1501_, sizeof(void*)*5);
v_eprBvProblem_1506_ = lean_ctor_get(v___x_1501_, 4);
v_isSharedCheck_1516_ = !lean_is_exclusive(v___x_1501_);
if (v_isSharedCheck_1516_ == 0)
{
lean_object* v_unused_1517_; 
v_unused_1517_ = lean_ctor_get(v___x_1501_, 3);
lean_dec(v_unused_1517_);
v___x_1508_ = v___x_1501_;
v_isShared_1509_ = v_isSharedCheck_1516_;
goto v_resetjp_1507_;
}
else
{
lean_inc(v_eprBvProblem_1506_);
lean_inc(v_target_1504_);
lean_inc(v_typeAnalysis_1503_);
lean_inc(v_caches_1502_);
lean_dec(v___x_1501_);
v___x_1508_ = lean_box(0);
v_isShared_1509_ = v_isSharedCheck_1516_;
goto v_resetjp_1507_;
}
v_resetjp_1507_:
{
lean_object* v___x_1511_; 
if (v_isShared_1509_ == 0)
{
lean_ctor_set(v___x_1508_, 3, v_snd_1500_);
v___x_1511_ = v___x_1508_;
goto v_reusejp_1510_;
}
else
{
lean_object* v_reuseFailAlloc_1515_; 
v_reuseFailAlloc_1515_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1515_, 0, v_caches_1502_);
lean_ctor_set(v_reuseFailAlloc_1515_, 1, v_typeAnalysis_1503_);
lean_ctor_set(v_reuseFailAlloc_1515_, 2, v_target_1504_);
lean_ctor_set(v_reuseFailAlloc_1515_, 3, v_snd_1500_);
lean_ctor_set(v_reuseFailAlloc_1515_, 4, v_eprBvProblem_1506_);
lean_ctor_set_uint8(v_reuseFailAlloc_1515_, sizeof(void*)*5, v_didChange_1505_);
v___x_1511_ = v_reuseFailAlloc_1515_;
goto v_reusejp_1510_;
}
v_reusejp_1510_:
{
lean_object* v___x_1512_; uint8_t v_tag_1513_; lean_object* v___x_1514_; 
v___x_1512_ = lean_st_ref_put(v___y_1474_, v___x_1511_);
v_tag_1513_ = 0;
v___x_1514_ = lean_box(v___x_1484_);
struct lean_results_1 _res = {v___x_1514_, v_tag_1513_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1520_; 
v_tag_1520_ = 1;
struct lean_results_1 _res = {v___y_1497_, v_tag_1520_};
return _res;
}
}
}
}
else
{
uint8_t v___x_1523_; uint8_t v_tag_1524_; lean_object* v___x_1525_; 
lean_del_object(v___x_1470_);
lean_dec(v_snd_1468_);
lean_del_object(v___x_1466_);
lean_dec(v_fst_1464_);
lean_dec(v_fst_1460_);
v___x_1523_ = 0;
v_tag_1524_ = 0;
v___x_1525_ = lean_box(v___x_1523_);
struct lean_results_1 _res = {v___x_1525_, v_tag_1524_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_1549_; 
v_tag_1549_ = 1;
struct lean_results_1 _res = {v___y_1456_, v_tag_1549_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0___boxed(lean_object* v___y_1550_, lean_object* v___y_1551_, lean_object* v___y_1552_, lean_object* v___y_1553_, lean_object* v___y_1554_, lean_object* v___y_1555_, lean_object* v___y_1556_, lean_object* v___y_1557_, lean_object* v___y_1558_, lean_object* v___y_1559_, lean_object* v___y_1560_, lean_object* v___y_1561_){
_start:
{
lean_object* v_res_1562_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__0(v___y_1550_, v___y_1551_, v___y_1552_, v___y_1553_, v___y_1554_, v___y_1555_, v___y_1556_, v___y_1557_, v___y_1558_, v___y_1559_, v___y_1560_);
v_res_1562_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1562_, 0, _res.v0);
}
lean_dec(v___y_1560_);
lean_dec_ref(v___y_1559_);
lean_dec(v___y_1558_);
lean_dec_ref(v___y_1557_);
lean_dec(v___y_1556_);
lean_dec_ref(v___y_1555_);
lean_dec(v___y_1554_);
lean_dec_ref(v___y_1553_);
lean_dec(v___y_1552_);
lean_dec(v___y_1551_);
lean_dec_ref(v___y_1550_);
return v_res_1562_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__1(lean_object* v___f_1563_, lean_object* v___y_1564_, lean_object* v___y_1565_, lean_object* v___y_1566_, lean_object* v___y_1567_, lean_object* v___y_1568_, lean_object* v___y_1569_, lean_object* v___y_1570_, lean_object* v___y_1571_, lean_object* v___y_1572_, lean_object* v___y_1573_, lean_object* v___y_1574_){
_start:
{
lean_object* v___x_1576_; lean_object* v_target_1577_; lean_object* v___x_1578_; 
v___x_1576_ = lean_st_ref_get(v___y_1565_);
v_target_1577_ = lean_ctor_get(v___x_1576_, 2);
lean_inc_ref(v_target_1577_);
lean_dec(v___x_1576_);
v___x_1578_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Target_mvarId(v_target_1577_);
lean_dec_ref(v_target_1577_);
return l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__10___redArg(v___x_1578_, v___f_1563_, v___y_1564_, v___y_1565_, v___y_1566_, v___y_1567_, v___y_1568_, v___y_1569_, v___y_1570_, v___y_1571_, v___y_1572_, v___y_1573_, v___y_1574_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__1___boxed(lean_object* v___f_1581_, lean_object* v___y_1582_, lean_object* v___y_1583_, lean_object* v___y_1584_, lean_object* v___y_1585_, lean_object* v___y_1586_, lean_object* v___y_1587_, lean_object* v___y_1588_, lean_object* v___y_1589_, lean_object* v___y_1590_, lean_object* v___y_1591_, lean_object* v___y_1592_, lean_object* v___y_1593_){
_start:
{
lean_object* v_res_1594_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass___lam__1(v___f_1581_, v___y_1582_, v___y_1583_, v___y_1584_, v___y_1585_, v___y_1586_, v___y_1587_, v___y_1588_, v___y_1589_, v___y_1590_, v___y_1591_, v___y_1592_);
v_res_1594_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1594_, 0, _res.v0);
}
lean_dec(v___y_1592_);
lean_dec_ref(v___y_1591_);
lean_dec(v___y_1590_);
lean_dec_ref(v___y_1589_);
lean_dec(v___y_1588_);
lean_dec_ref(v___y_1587_);
lean_dec(v___y_1586_);
lean_dec_ref(v___y_1585_);
lean_dec(v___y_1584_);
lean_dec(v___y_1583_);
lean_dec_ref(v___y_1582_);
return v_res_1594_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__1(lean_object* v_cls_1605_, lean_object* v_msg_1606_, lean_object* v___y_1607_, lean_object* v___y_1608_, lean_object* v___y_1609_, lean_object* v___y_1610_, lean_object* v___y_1611_, lean_object* v___y_1612_, lean_object* v___y_1613_, lean_object* v___y_1614_, lean_object* v___y_1615_, lean_object* v___y_1616_, lean_object* v___y_1617_){
_start:
{
return l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__1___redArg(v_cls_1605_, v_msg_1606_, v___y_1614_, v___y_1615_, v___y_1616_, v___y_1617_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__1___boxed(lean_object* v_cls_1621_, lean_object* v_msg_1622_, lean_object* v___y_1623_, lean_object* v___y_1624_, lean_object* v___y_1625_, lean_object* v___y_1626_, lean_object* v___y_1627_, lean_object* v___y_1628_, lean_object* v___y_1629_, lean_object* v___y_1630_, lean_object* v___y_1631_, lean_object* v___y_1632_, lean_object* v___y_1633_, lean_object* v___y_1634_){
_start:
{
lean_object* v_res_1635_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__1(v_cls_1621_, v_msg_1622_, v___y_1623_, v___y_1624_, v___y_1625_, v___y_1626_, v___y_1627_, v___y_1628_, v___y_1629_, v___y_1630_, v___y_1631_, v___y_1632_, v___y_1633_);
v_res_1635_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1635_, 0, _res.v0);
}
lean_dec(v___y_1633_);
lean_dec_ref(v___y_1632_);
lean_dec(v___y_1631_);
lean_dec_ref(v___y_1630_);
lean_dec(v___y_1629_);
lean_dec_ref(v___y_1628_);
lean_dec(v___y_1627_);
lean_dec_ref(v___y_1626_);
lean_dec(v___y_1625_);
lean_dec(v___y_1624_);
lean_dec_ref(v___y_1623_);
return v_res_1635_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__2(lean_object* v_00_u03b2_1636_, lean_object* v_m_1637_, lean_object* v_a_1638_){
_start:
{
lean_object* v___x_1639_; 
v___x_1639_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__2___redArg(v_m_1637_, v_a_1638_);
return v___x_1639_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__2___boxed(lean_object* v_00_u03b2_1640_, lean_object* v_m_1641_, lean_object* v_a_1642_){
_start:
{
lean_object* v_res_1643_; 
v_res_1643_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__2(v_00_u03b2_1640_, v_m_1641_, v_a_1642_);
lean_dec(v_a_1642_);
lean_dec_ref(v_m_1641_);
return v_res_1643_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__3(lean_object* v_00_u03b2_1644_, lean_object* v_x_1645_, lean_object* v_x_1646_){
_start:
{
lean_object* v___x_1647_; 
v___x_1647_ = l_Lean_PersistentHashMap_erase___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__3___redArg(v_x_1645_, v_x_1646_);
return v___x_1647_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__3___boxed(lean_object* v_00_u03b2_1648_, lean_object* v_x_1649_, lean_object* v_x_1650_){
_start:
{
lean_object* v_res_1651_; 
v_res_1651_ = l_Lean_PersistentHashMap_erase___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__3(v_00_u03b2_1648_, v_x_1649_, v_x_1650_);
lean_dec_ref(v_x_1650_);
return v_res_1651_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4(lean_object* v_upperBound_1652_, lean_object* v___x_1653_, lean_object* v___x_1654_, uint8_t v___x_1655_, lean_object* v___x_1656_, lean_object* v___x_1657_, lean_object* v___x_1658_, lean_object* v_inst_1659_, lean_object* v_R_1660_, lean_object* v_a_1661_, lean_object* v_b_1662_, lean_object* v_c_1663_, lean_object* v___y_1664_, lean_object* v___y_1665_, lean_object* v___y_1666_, lean_object* v___y_1667_, lean_object* v___y_1668_, lean_object* v___y_1669_, lean_object* v___y_1670_, lean_object* v___y_1671_, lean_object* v___y_1672_, lean_object* v___y_1673_, lean_object* v___y_1674_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___redArg(v_upperBound_1652_, v___x_1653_, v___x_1654_, v___x_1655_, v___x_1656_, v___x_1657_, v___x_1658_, v_a_1661_, v_b_1662_, v___y_1664_, v___y_1665_, v___y_1666_, v___y_1667_, v___y_1668_, v___y_1669_, v___y_1670_, v___y_1671_, v___y_1672_, v___y_1673_, v___y_1674_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4___boxed(lean_object** _args){
lean_object* v_upperBound_1678_ = _args[0];
lean_object* v___x_1679_ = _args[1];
lean_object* v___x_1680_ = _args[2];
lean_object* v___x_1681_ = _args[3];
lean_object* v___x_1682_ = _args[4];
lean_object* v___x_1683_ = _args[5];
lean_object* v___x_1684_ = _args[6];
lean_object* v_inst_1685_ = _args[7];
lean_object* v_R_1686_ = _args[8];
lean_object* v_a_1687_ = _args[9];
lean_object* v_b_1688_ = _args[10];
lean_object* v_c_1689_ = _args[11];
lean_object* v___y_1690_ = _args[12];
lean_object* v___y_1691_ = _args[13];
lean_object* v___y_1692_ = _args[14];
lean_object* v___y_1693_ = _args[15];
lean_object* v___y_1694_ = _args[16];
lean_object* v___y_1695_ = _args[17];
lean_object* v___y_1696_ = _args[18];
lean_object* v___y_1697_ = _args[19];
lean_object* v___y_1698_ = _args[20];
lean_object* v___y_1699_ = _args[21];
lean_object* v___y_1700_ = _args[22];
lean_object* v___y_1701_ = _args[23];
_start:
{
uint8_t v___x_72784__boxed_1702_; lean_object* v_res_1703_; 
v___x_72784__boxed_1702_ = lean_unbox(v___x_1681_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__4(v_upperBound_1678_, v___x_1679_, v___x_1680_, v___x_72784__boxed_1702_, v___x_1682_, v___x_1683_, v___x_1684_, v_inst_1685_, v_R_1686_, v_a_1687_, v_b_1688_, v_c_1689_, v___y_1690_, v___y_1691_, v___y_1692_, v___y_1693_, v___y_1694_, v___y_1695_, v___y_1696_, v___y_1697_, v___y_1698_, v___y_1699_, v___y_1700_);
v_res_1703_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1703_, 0, _res.v0);
}
lean_dec(v___y_1700_);
lean_dec_ref(v___y_1699_);
lean_dec(v___y_1698_);
lean_dec_ref(v___y_1697_);
lean_dec(v___y_1696_);
lean_dec_ref(v___y_1695_);
lean_dec(v___y_1694_);
lean_dec_ref(v___y_1693_);
lean_dec(v___y_1692_);
lean_dec(v___y_1691_);
lean_dec_ref(v___y_1690_);
lean_dec_ref(v___x_1683_);
lean_dec(v___x_1680_);
lean_dec_ref(v___x_1679_);
lean_dec(v_upperBound_1678_);
return v_res_1703_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__5(lean_object* v_00_u03b2_1704_, lean_object* v_m_1705_, lean_object* v_a_1706_){
_start:
{
uint8_t v___x_1707_; 
v___x_1707_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__5___redArg(v_m_1705_, v_a_1706_);
return v___x_1707_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__5___boxed(lean_object* v_00_u03b2_1708_, lean_object* v_m_1709_, lean_object* v_a_1710_){
_start:
{
uint8_t v_res_1711_; lean_object* v_r_1712_; 
v_res_1711_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__5(v_00_u03b2_1708_, v_m_1709_, v_a_1710_);
lean_dec_ref(v_a_1710_);
lean_dec_ref(v_m_1709_);
v_r_1712_ = lean_box(v_res_1711_);
return v_r_1712_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__6(lean_object* v_00_u03b2_1713_, lean_object* v_m_1714_, lean_object* v_a_1715_, lean_object* v_b_1716_){
_start:
{
lean_object* v___x_1717_; 
v___x_1717_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__6___redArg(v_m_1714_, v_a_1715_, v_b_1716_);
return v___x_1717_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__7(lean_object* v_00_u03b2_1718_, lean_object* v_m_1719_, lean_object* v_a_1720_, lean_object* v_b_1721_){
_start:
{
lean_object* v___x_1722_; 
v___x_1722_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__7___redArg(v_m_1719_, v_a_1720_, v_b_1721_);
return v___x_1722_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8(lean_object* v_00_u03b2_1723_, lean_object* v_x_1724_, lean_object* v_x_1725_, lean_object* v_x_1726_){
_start:
{
lean_object* v___x_1727_; 
v___x_1727_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8___redArg(v_x_1724_, v_x_1725_, v_x_1726_);
return v___x_1727_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__9(lean_object* v_upperBound_1728_, lean_object* v___x_1729_, lean_object* v_inst_1730_, lean_object* v_R_1731_, lean_object* v_a_1732_, lean_object* v_b_1733_, lean_object* v_c_1734_, lean_object* v___y_1735_, lean_object* v___y_1736_, lean_object* v___y_1737_, lean_object* v___y_1738_, lean_object* v___y_1739_, lean_object* v___y_1740_, lean_object* v___y_1741_, lean_object* v___y_1742_, lean_object* v___y_1743_, lean_object* v___y_1744_, lean_object* v___y_1745_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__9___redArg(v_upperBound_1728_, v___x_1729_, v_a_1732_, v_b_1733_, v___y_1735_, v___y_1736_, v___y_1737_, v___y_1738_, v___y_1739_, v___y_1740_, v___y_1741_, v___y_1742_, v___y_1743_, v___y_1744_, v___y_1745_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__9___boxed(lean_object** _args){
lean_object* v_upperBound_1749_ = _args[0];
lean_object* v___x_1750_ = _args[1];
lean_object* v_inst_1751_ = _args[2];
lean_object* v_R_1752_ = _args[3];
lean_object* v_a_1753_ = _args[4];
lean_object* v_b_1754_ = _args[5];
lean_object* v_c_1755_ = _args[6];
lean_object* v___y_1756_ = _args[7];
lean_object* v___y_1757_ = _args[8];
lean_object* v___y_1758_ = _args[9];
lean_object* v___y_1759_ = _args[10];
lean_object* v___y_1760_ = _args[11];
lean_object* v___y_1761_ = _args[12];
lean_object* v___y_1762_ = _args[13];
lean_object* v___y_1763_ = _args[14];
lean_object* v___y_1764_ = _args[15];
lean_object* v___y_1765_ = _args[16];
lean_object* v___y_1766_ = _args[17];
lean_object* v___y_1767_ = _args[18];
_start:
{
lean_object* v_res_1768_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__9(v_upperBound_1749_, v___x_1750_, v_inst_1751_, v_R_1752_, v_a_1753_, v_b_1754_, v_c_1755_, v___y_1756_, v___y_1757_, v___y_1758_, v___y_1759_, v___y_1760_, v___y_1761_, v___y_1762_, v___y_1763_, v___y_1764_, v___y_1765_, v___y_1766_);
v_res_1768_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1768_, 0, _res.v0);
}
lean_dec(v___y_1766_);
lean_dec_ref(v___y_1765_);
lean_dec(v___y_1764_);
lean_dec_ref(v___y_1763_);
lean_dec(v___y_1762_);
lean_dec_ref(v___y_1761_);
lean_dec(v___y_1760_);
lean_dec_ref(v___y_1759_);
lean_dec(v___y_1758_);
lean_dec(v___y_1757_);
lean_dec_ref(v___y_1756_);
lean_dec_ref(v___x_1750_);
lean_dec(v_upperBound_1749_);
return v_res_1768_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__2_spec__3(lean_object* v_00_u03b2_1769_, lean_object* v_a_1770_, lean_object* v_x_1771_){
_start:
{
lean_object* v___x_1772_; 
v___x_1772_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__2_spec__3___redArg(v_a_1770_, v_x_1771_);
return v___x_1772_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__2_spec__3___boxed(lean_object* v_00_u03b2_1773_, lean_object* v_a_1774_, lean_object* v_x_1775_){
_start:
{
lean_object* v_res_1776_; 
v_res_1776_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__2_spec__3(v_00_u03b2_1773_, v_a_1774_, v_x_1775_);
lean_dec(v_x_1775_);
lean_dec(v_a_1774_);
return v_res_1776_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__3_spec__5(lean_object* v_00_u03b2_1777_, lean_object* v_x_1778_, size_t v_x_1779_, lean_object* v_x_1780_){
_start:
{
lean_object* v___x_1781_; 
v___x_1781_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__3_spec__5___redArg(v_x_1778_, v_x_1779_, v_x_1780_);
return v___x_1781_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__3_spec__5___boxed(lean_object* v_00_u03b2_1782_, lean_object* v_x_1783_, lean_object* v_x_1784_, lean_object* v_x_1785_){
_start:
{
size_t v_x_72916__boxed_1786_; lean_object* v_res_1787_; 
v_x_72916__boxed_1786_ = lean_unbox_usize(v_x_1784_);
lean_dec(v_x_1784_);
v_res_1787_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__3_spec__5(v_00_u03b2_1782_, v_x_1783_, v_x_72916__boxed_1786_, v_x_1785_);
lean_dec_ref(v_x_1785_);
return v_res_1787_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__5_spec__8(lean_object* v_00_u03b2_1788_, lean_object* v_a_1789_, lean_object* v_x_1790_){
_start:
{
uint8_t v___x_1791_; 
v___x_1791_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__5_spec__8___redArg(v_a_1789_, v_x_1790_);
return v___x_1791_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__5_spec__8___boxed(lean_object* v_00_u03b2_1792_, lean_object* v_a_1793_, lean_object* v_x_1794_){
_start:
{
uint8_t v_res_1795_; lean_object* v_r_1796_; 
v_res_1795_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__5_spec__8(v_00_u03b2_1792_, v_a_1793_, v_x_1794_);
lean_dec(v_x_1794_);
lean_dec_ref(v_a_1793_);
v_r_1796_ = lean_box(v_res_1795_);
return v_r_1796_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__6_spec__10(lean_object* v_00_u03b2_1797_, lean_object* v_data_1798_){
_start:
{
lean_object* v___x_1799_; 
v___x_1799_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__6_spec__10___redArg(v_data_1798_);
return v___x_1799_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__7_spec__12(lean_object* v_00_u03b2_1800_, lean_object* v_a_1801_, lean_object* v_x_1802_){
_start:
{
uint8_t v___x_1803_; 
v___x_1803_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__7_spec__12___redArg(v_a_1801_, v_x_1802_);
return v___x_1803_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__7_spec__12___boxed(lean_object* v_00_u03b2_1804_, lean_object* v_a_1805_, lean_object* v_x_1806_){
_start:
{
uint8_t v_res_1807_; lean_object* v_r_1808_; 
v_res_1807_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__7_spec__12(v_00_u03b2_1804_, v_a_1805_, v_x_1806_);
lean_dec(v_x_1806_);
lean_dec(v_a_1805_);
v_r_1808_ = lean_box(v_res_1807_);
return v_r_1808_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__7_spec__13(lean_object* v_00_u03b2_1809_, lean_object* v_data_1810_){
_start:
{
lean_object* v___x_1811_; 
v___x_1811_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__7_spec__13___redArg(v_data_1810_);
return v___x_1811_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__7_spec__14(lean_object* v_00_u03b2_1812_, lean_object* v_a_1813_, lean_object* v_b_1814_, lean_object* v_x_1815_){
_start:
{
lean_object* v___x_1816_; 
v___x_1816_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__7_spec__14___redArg(v_a_1813_, v_b_1814_, v_x_1815_);
return v___x_1816_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8_spec__16(lean_object* v_00_u03b2_1817_, lean_object* v_x_1818_, size_t v_x_1819_, size_t v_x_1820_, lean_object* v_x_1821_, lean_object* v_x_1822_){
_start:
{
lean_object* v___x_1823_; 
v___x_1823_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8_spec__16___redArg(v_x_1818_, v_x_1819_, v_x_1820_, v_x_1821_, v_x_1822_);
return v___x_1823_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8_spec__16___boxed(lean_object* v_00_u03b2_1824_, lean_object* v_x_1825_, lean_object* v_x_1826_, lean_object* v_x_1827_, lean_object* v_x_1828_, lean_object* v_x_1829_){
_start:
{
size_t v_x_72945__boxed_1830_; size_t v_x_72946__boxed_1831_; lean_object* v_res_1832_; 
v_x_72945__boxed_1830_ = lean_unbox_usize(v_x_1826_);
lean_dec(v_x_1826_);
v_x_72946__boxed_1831_ = lean_unbox_usize(v_x_1827_);
lean_dec(v_x_1827_);
v_res_1832_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8_spec__16(v_00_u03b2_1824_, v_x_1825_, v_x_72945__boxed_1830_, v_x_72946__boxed_1831_, v_x_1828_, v_x_1829_);
return v_res_1832_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__6_spec__10_spec__13(lean_object* v_00_u03b2_1833_, lean_object* v_i_1834_, lean_object* v_source_1835_, lean_object* v_target_1836_){
_start:
{
lean_object* v___x_1837_; 
v___x_1837_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__6_spec__10_spec__13___redArg(v_i_1834_, v_source_1835_, v_target_1836_);
return v___x_1837_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__7_spec__13_spec__17(lean_object* v_00_u03b2_1838_, lean_object* v_i_1839_, lean_object* v_source_1840_, lean_object* v_target_1841_){
_start:
{
lean_object* v___x_1842_; 
v___x_1842_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__7_spec__13_spec__17___redArg(v_i_1839_, v_source_1840_, v_target_1841_);
return v___x_1842_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8_spec__16_spec__21(lean_object* v_00_u03b2_1843_, lean_object* v_n_1844_, lean_object* v_k_1845_, lean_object* v_v_1846_){
_start:
{
lean_object* v___x_1847_; 
v___x_1847_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8_spec__16_spec__21___redArg(v_n_1844_, v_k_1845_, v_v_1846_);
return v___x_1847_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8_spec__16_spec__22(lean_object* v_00_u03b2_1848_, size_t v_depth_1849_, lean_object* v_keys_1850_, lean_object* v_vals_1851_, lean_object* v_heq_1852_, lean_object* v_i_1853_, lean_object* v_entries_1854_){
_start:
{
lean_object* v___x_1855_; 
v___x_1855_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8_spec__16_spec__22___redArg(v_depth_1849_, v_keys_1850_, v_vals_1851_, v_i_1853_, v_entries_1854_);
return v___x_1855_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8_spec__16_spec__22___boxed(lean_object* v_00_u03b2_1856_, lean_object* v_depth_1857_, lean_object* v_keys_1858_, lean_object* v_vals_1859_, lean_object* v_heq_1860_, lean_object* v_i_1861_, lean_object* v_entries_1862_){
_start:
{
size_t v_depth_boxed_1863_; lean_object* v_res_1864_; 
v_depth_boxed_1863_ = lean_unbox_usize(v_depth_1857_);
lean_dec(v_depth_1857_);
v_res_1864_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8_spec__16_spec__22(v_00_u03b2_1856_, v_depth_boxed_1863_, v_keys_1858_, v_vals_1859_, v_heq_1860_, v_i_1861_, v_entries_1862_);
lean_dec_ref(v_vals_1859_);
lean_dec_ref(v_keys_1858_);
return v_res_1864_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__6_spec__10_spec__13_spec__18(lean_object* v_00_u03b2_1865_, lean_object* v_x_1866_, lean_object* v_x_1867_){
_start:
{
lean_object* v___x_1868_; 
v___x_1868_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__6_spec__10_spec__13_spec__18___redArg(v_x_1866_, v_x_1867_);
return v___x_1868_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__7_spec__13_spec__17_spec__22(lean_object* v_00_u03b2_1869_, lean_object* v_x_1870_, lean_object* v_x_1871_){
_start:
{
lean_object* v___x_1872_; 
v___x_1872_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__7_spec__13_spec__17_spec__22___redArg(v_x_1870_, v_x_1871_);
return v___x_1872_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8_spec__16_spec__21_spec__26(lean_object* v_00_u03b2_1873_, lean_object* v_x_1874_, lean_object* v_x_1875_, lean_object* v_x_1876_, lean_object* v_x_1877_){
_start:
{
lean_object* v___x_1878_; 
v___x_1878_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass_spec__8_spec__16_spec__21_spec__26___redArg(v_x_1874_, v_x_1875_, v_x_1876_, v_x_1877_);
return v___x_1878_;
}
}
lean_object* runtime_initialize_Std_Tactic_BVDecide_Normalize_Bool(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Tactic_BVDecide_Normalize_Bool(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Tactic_BVDecide_Normalize_Bool(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_Normalize_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Tactic_BVDecide_Normalize_Bool(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_Normalize_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint(builtin);
}
#ifdef __cplusplus
}
#endif
