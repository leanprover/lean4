// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.Arith.Cutsat.Var
// Imports: public import Lean.Meta.Tactic.Grind.Arith.Cutsat.Types import Lean.Meta.Tactic.Grind.Arith.Cutsat.Nat import Lean.Meta.IntInstTesters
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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstHMulInt___redArg(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getConfig___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_reportIssue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getIntValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
uint64_t lean_uint64_of_nat(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
struct lean_results_1 l_Lean_Meta_Structural_isInstHAddInt___redArg(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint64_t lean_usize_to_uint64(size_t);
lean_object* lean_nat_to_int(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(lean_object*, lean_object*);
lean_object* l_outOfBounds___redArg(lean_object*);
lean_object* l_Lean_PersistentArray_get_x21___redArg(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Grind_Arith_Cutsat_cutsatExt;
struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_SolverExtension_markTerm___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_assertNonneg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isIntValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstHDivInt___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstHModInt___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstHPowInt___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isNatValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_mkNatVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getGeneration___redArg(lean_object*, lean_object*);
lean_object* lean_grind_internalize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_grind_cutsat_mk_var(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
uint8_t lean_int_dec_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstHSubInt___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstNegInt___redArg(lean_object*, lean_object*);
uint8_t l_Int_Internal_Linear_Poly_isZero(lean_object*);
lean_object* lean_cutsat_propagate_nonlinear(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateNonlinearTerm___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_grind_cutsat_reactivate_var(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reactivateVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HPow"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hPow"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 188, 136, 200, 106, 253, 76, 178)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__1_value),LEAN_SCALAR_PTR_LITERAL(32, 63, 208, 57, 56, 184, 164, 144)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HMod"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hMod"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__3_value),LEAN_SCALAR_PTR_LITERAL(93, 4, 3, 35, 188, 254, 191, 190)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__4_value),LEAN_SCALAR_PTR_LITERAL(120, 199, 142, 238, 9, 44, 94, 134)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__5_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HDiv"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__6_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hDiv"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__7_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__6_value),LEAN_SCALAR_PTR_LITERAL(74, 223, 78, 88, 255, 236, 144, 164)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__8_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__7_value),LEAN_SCALAR_PTR_LITERAL(26, 183, 188, 240, 156, 118, 170, 84)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__8_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HMul"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__9_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hMul"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__10 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__10_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__9_value),LEAN_SCALAR_PTR_LITERAL(254, 113, 255, 140, 142, 9, 169, 40)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__11_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__10_value),LEAN_SCALAR_PTR_LITERAL(248, 227, 200, 215, 229, 255, 92, 22)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__11 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__11_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0_spec__0_spec__1_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0_spec__0___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0_spec__0_spec__2___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_elem___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_elem___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__2_spec__3_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__2_spec__3_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__2_spec__3___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__2_spec__3(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0_spec__0_spec__2(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__2_spec__3_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__2_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0_spec__0_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOccsAt_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOccsAt_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOccsAt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOccsAt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_assertVarFacts(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertVarFacts___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__1_spec__2_spec__4_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__1_spec__2___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__1_spec__2_spec__5___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__1_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__1___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___lam__0___closed__0;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___lam__0___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__2___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__2___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__2___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__2___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__2___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "grind"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "debug"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__1_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "lia"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__2_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "internalize"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__1_value),LEAN_SCALAR_PTR_LITERAL(92, 174, 15, 22, 76, 124, 59, 78)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__4_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__2_value),LEAN_SCALAR_PTR_LITERAL(87, 130, 109, 65, 232, 6, 169, 172)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__4_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__3_value),LEAN_SCALAR_PTR_LITERAL(34, 238, 188, 187, 128, 53, 130, 20)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__4_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__5_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__5_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__6_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__7;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 4, .m_data = " ↦ #"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__8 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__8_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__9;
LEAN_EXPORT lean_object* lean_grind_cutsat_mk_var(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__1_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__1_spec__2_spec__5(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__1_spec__2_spec__4_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_isInt___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Int"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isInt___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_isInt___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_isInt___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_isInt___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isInt___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_isInt___redArg___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_isInt___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isInt___redArg___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_isInt___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isInt___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_isInt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isInt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_isAdd_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HAdd"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isAdd_x3f___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_isAdd_x3f___redArg___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_isAdd_x3f___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hAdd"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isAdd_x3f___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_isAdd_x3f___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_isAdd_x3f___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_isAdd_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(221, 239, 47, 196, 170, 166, 59, 144)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_isAdd_x3f___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_isAdd_x3f___redArg___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_isAdd_x3f___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(134, 172, 115, 219, 189, 252, 56, 148)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isAdd_x3f___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_isAdd_x3f___redArg___closed__2_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_isAdd_x3f___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "found term with non-standard instance"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isAdd_x3f___redArg___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_isAdd_x3f___redArg___closed__3_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_isAdd_x3f___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isAdd_x3f___redArg___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_isAdd_x3f___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isAdd_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_isAdd_x3f(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isAdd_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_isAdd___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isAdd___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_isAdd(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isAdd___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_isMul_x3f___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isMul_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_isMul_x3f(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isMul_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_isMul___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isMul___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_isMul(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isMul___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_addMonomial___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_addMonomial___closed__0;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_addMonomial___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "monomial expected, found numeral"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_addMonomial___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_addMonomial___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_addMonomial___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_addMonomial___closed__2;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_addMonomial___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "\ninternalizing as variable"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_addMonomial___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_addMonomial___closed__3_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_addMonomial___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_addMonomial___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_addMonomial(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_addMonomial___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_toPoly_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_toPoly_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_toPoly___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_toPoly___closed__0;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_toPoly___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_toPoly___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_toPoly(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_toPoly___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Neg"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "neg"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(94, 4, 109, 108, 64, 81, 153, 133)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(105, 26, 70, 221, 245, 238, 127, 238)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "OfNat"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ofNat"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(135, 241, 166, 108, 243, 216, 193, 244)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(2, 108, 58, 34, 100, 49, 50, 216)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg___closed__5_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HSub"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg___closed__6_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hSub"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg___closed__7_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg___closed__6_value),LEAN_SCALAR_PTR_LITERAL(121, 130, 45, 212, 110, 237, 236, 233)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg___closed__8_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(231, 253, 204, 163, 168, 77, 27, 58)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg___closed__8_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_toPoly_x3f_monomial_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_toPoly_x3f_monomial_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_toPoly_x3f_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_toPoly_x3f_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_toPoly_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_toPoly_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateNonlinearTerm___boxed(lean_object* v_y_14_, lean_object* v_x_15_, lean_object* v_a_16_, lean_object* v_a_17_, lean_object* v_a_18_, lean_object* v_a_19_, lean_object* v_a_20_, lean_object* v_a_21_, lean_object* v_a_22_, lean_object* v_a_23_, lean_object* v_a_24_, lean_object* v_a_25_, lean_object* v_a_00___x40___internal___hyg_26_){
_start:
{
lean_object* v_res_27_; 
v_res_27_ = lean_cutsat_propagate_nonlinear(v_y_14_, v_x_15_, v_a_16_, v_a_17_, v_a_18_, v_a_19_, v_a_20_, v_a_21_, v_a_22_, v_a_23_, v_a_24_, v_a_25_);
lean_dec(v_a_25_);
lean_dec_ref(v_a_24_);
lean_dec(v_a_23_);
lean_dec_ref(v_a_22_);
lean_dec(v_a_21_);
lean_dec_ref(v_a_20_);
lean_dec(v_a_19_);
lean_dec_ref(v_a_18_);
lean_dec(v_a_17_);
lean_dec(v_a_16_);
return v_res_27_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reactivateVar___boxed(lean_object* v_x_40_, lean_object* v_a_41_, lean_object* v_a_42_, lean_object* v_a_43_, lean_object* v_a_44_, lean_object* v_a_45_, lean_object* v_a_46_, lean_object* v_a_47_, lean_object* v_a_48_, lean_object* v_a_49_, lean_object* v_a_50_, lean_object* v_a_00___x40___internal___hyg_51_){
_start:
{
lean_object* v_res_52_; 
v_res_52_ = lean_grind_cutsat_reactivate_var(v_x_40_, v_a_41_, v_a_42_, v_a_43_, v_a_44_, v_a_45_, v_a_46_, v_a_47_, v_a_48_, v_a_49_, v_a_50_);
lean_dec(v_a_50_);
lean_dec_ref(v_a_49_);
lean_dec(v_a_48_);
lean_dec_ref(v_a_47_);
lean_dec(v_a_46_);
lean_dec_ref(v_a_45_);
lean_dec(v_a_44_);
lean_dec_ref(v_a_43_);
lean_dec(v_a_42_);
lean_dec(v_a_41_);
return v_res_52_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm(lean_object* v_e_73_, lean_object* v_a_74_, lean_object* v_a_75_, lean_object* v_a_76_, lean_object* v_a_77_){
_start:
{
lean_object* v___y_83_; uint8_t v___y_84_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_73_, v_a_75_);
v___y_83_ = _res.v0;
v___y_84_ = _res.v1;
}
if (v___y_84_ == 0)
{
lean_object* v___x_85_; uint8_t v___x_86_; 
v___x_85_ = l_Lean_Expr_cleanupAnnotations(v___y_83_);
lean_dec(v___y_83_);
v___x_86_ = l_Lean_Expr_isApp(v___x_85_);
if (v___x_86_ == 0)
{
lean_dec_ref(v___x_85_);
goto v___jp_79_;
}
else
{
lean_object* v___x_87_; uint8_t v___x_88_; 
v___x_87_ = l_Lean_Expr_appFnCleanup___redArg(v___x_85_);
v___x_88_ = l_Lean_Expr_isApp(v___x_87_);
if (v___x_88_ == 0)
{
lean_dec_ref(v___x_87_);
lean_dec_ref(v___x_85_);
goto v___jp_79_;
}
else
{
lean_object* v___x_89_; uint8_t v___x_90_; 
v___x_89_ = l_Lean_Expr_appFnCleanup___redArg(v___x_87_);
v___x_90_ = l_Lean_Expr_isApp(v___x_89_);
if (v___x_90_ == 0)
{
lean_dec_ref(v___x_89_);
lean_dec_ref(v___x_87_);
lean_dec_ref(v___x_85_);
goto v___jp_79_;
}
else
{
lean_object* v___x_91_; uint8_t v___x_92_; 
v___x_91_ = l_Lean_Expr_appFnCleanup___redArg(v___x_89_);
v___x_92_ = l_Lean_Expr_isApp(v___x_91_);
if (v___x_92_ == 0)
{
lean_dec_ref(v___x_91_);
lean_dec_ref(v___x_89_);
lean_dec_ref(v___x_87_);
lean_dec_ref(v___x_85_);
goto v___jp_79_;
}
else
{
lean_object* v___x_93_; uint8_t v___x_94_; 
v___x_93_ = l_Lean_Expr_appFnCleanup___redArg(v___x_91_);
lean_dec_ref(v___x_91_);
v___x_94_ = l_Lean_Expr_isApp(v___x_93_);
if (v___x_94_ == 0)
{
lean_dec_ref(v___x_93_);
lean_dec_ref(v___x_89_);
lean_dec_ref(v___x_87_);
lean_dec_ref(v___x_85_);
goto v___jp_79_;
}
else
{
lean_object* v___x_95_; uint8_t v___x_96_; 
v___x_95_ = l_Lean_Expr_appFnCleanup___redArg(v___x_93_);
lean_dec_ref(v___x_93_);
v___x_96_ = l_Lean_Expr_isApp(v___x_95_);
if (v___x_96_ == 0)
{
lean_dec_ref(v___x_95_);
lean_dec_ref(v___x_89_);
lean_dec_ref(v___x_87_);
lean_dec_ref(v___x_85_);
goto v___jp_79_;
}
else
{
lean_object* v_arg_97_; lean_object* v_arg_98_; lean_object* v___x_99_; lean_object* v___x_100_; uint8_t v___x_101_; 
v_arg_97_ = lean_ctor_get(v___x_85_, 1);
lean_inc_ref(v_arg_97_);
lean_dec_ref(v___x_85_);
v_arg_98_ = lean_ctor_get(v___x_89_, 1);
lean_inc_ref(v_arg_98_);
lean_dec_ref(v___x_89_);
v___x_99_ = l_Lean_Expr_appFnCleanup___redArg(v___x_95_);
lean_dec_ref(v___x_95_);
v___x_100_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__2));
v___x_101_ = l_Lean_Expr_isConstOf(v___x_99_, v___x_100_);
if (v___x_101_ == 0)
{
lean_object* v___x_102_; uint8_t v___x_103_; 
lean_dec_ref(v___x_87_);
v___x_102_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__5));
v___x_103_ = l_Lean_Expr_isConstOf(v___x_99_, v___x_102_);
if (v___x_103_ == 0)
{
lean_object* v___x_104_; uint8_t v___x_105_; 
v___x_104_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__8));
v___x_105_ = l_Lean_Expr_isConstOf(v___x_99_, v___x_104_);
if (v___x_105_ == 0)
{
lean_object* v___x_106_; uint8_t v___x_107_; 
lean_dec_ref(v_arg_97_);
v___x_106_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__11));
v___x_107_ = l_Lean_Expr_isConstOf(v___x_99_, v___x_106_);
lean_dec_ref(v___x_99_);
if (v___x_107_ == 0)
{
lean_dec_ref(v_arg_98_);
goto v___jp_79_;
}
else
{
return l_Lean_Meta_Structural_isInstHMulInt___redArg(v_arg_98_, v_a_75_);
}
}
else
{
lean_object* v___y_110_; uint8_t v___y_111_; 
lean_dec_ref(v___x_99_);
{
struct lean_results_1 _res = l_Lean_Meta_isIntValue(v_arg_97_, v_a_74_, v_a_75_, v_a_76_, v_a_77_);
v___y_110_ = _res.v0;
v___y_111_ = _res.v1;
}
if (v___y_111_ == 0)
{
uint8_t v___x_112_; 
v___x_112_ = lean_unbox(v___y_110_);
lean_dec(v___y_110_);
if (v___x_112_ == 0)
{
return l_Lean_Meta_Structural_isInstHDivInt___redArg(v_arg_98_, v_a_75_);
}
else
{
uint8_t v_tag_115_; lean_object* v___x_116_; 
lean_dec_ref(v_arg_98_);
v_tag_115_ = 0;
v___x_116_ = lean_box(v___x_103_);
struct lean_results_1 _res = {v___x_116_, v_tag_115_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_98_);
struct lean_results_1 _res = {v___y_110_, v___y_111_};
return _res;
}
}
}
else
{
lean_object* v___y_117_; uint8_t v___y_118_; 
lean_dec_ref(v___x_99_);
{
struct lean_results_1 _res = l_Lean_Meta_isIntValue(v_arg_97_, v_a_74_, v_a_75_, v_a_76_, v_a_77_);
v___y_117_ = _res.v0;
v___y_118_ = _res.v1;
}
if (v___y_118_ == 0)
{
uint8_t v___x_119_; 
v___x_119_ = lean_unbox(v___y_117_);
lean_dec(v___y_117_);
if (v___x_119_ == 0)
{
return l_Lean_Meta_Structural_isInstHModInt___redArg(v_arg_98_, v_a_75_);
}
else
{
uint8_t v_tag_122_; lean_object* v___x_123_; 
lean_dec_ref(v_arg_98_);
v_tag_122_ = 0;
v___x_123_ = lean_box(v___x_101_);
struct lean_results_1 _res = {v___x_123_, v_tag_122_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_98_);
struct lean_results_1 _res = {v___y_117_, v___y_118_};
return _res;
}
}
}
else
{
lean_object* v_arg_124_; lean_object* v___y_125_; uint8_t v___y_126_; 
lean_dec_ref(v___x_99_);
v_arg_124_ = lean_ctor_get(v___x_87_, 1);
lean_inc_ref(v_arg_124_);
lean_dec_ref(v___x_87_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHPowInt___redArg(v_arg_98_, v_a_75_);
v___y_125_ = _res.v0;
v___y_126_ = _res.v1;
}
if (v___y_126_ == 0)
{
uint8_t v___x_127_; 
v___x_127_ = lean_unbox(v___y_125_);
if (v___x_127_ == 0)
{
lean_dec_ref(v_arg_124_);
lean_dec_ref(v_arg_97_);
struct lean_results_1 _res = {v___y_125_, v___y_126_};
return _res;
}
else
{
lean_object* v___y_128_; uint8_t v___y_129_; 
{
struct lean_results_1 _res = l_Lean_Meta_isIntValue(v_arg_124_, v_a_74_, v_a_75_, v_a_76_, v_a_77_);
v___y_128_ = _res.v0;
v___y_129_ = _res.v1;
}
if (v___y_129_ == 0)
{
uint8_t v___x_130_; 
v___x_130_ = lean_unbox(v___y_128_);
lean_dec(v___y_128_);
if (v___x_130_ == 0)
{
uint8_t v_tag_131_; 
lean_dec_ref(v_arg_97_);
v_tag_131_ = 0;
struct lean_results_1 _res = {v___y_125_, v_tag_131_};
return _res;
}
else
{
uint8_t v___x_132_; lean_object* v___y_133_; uint8_t v___y_134_; 
v___x_132_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_isIntValue(v_arg_97_, v_a_74_, v_a_75_, v_a_76_, v_a_77_);
v___y_133_ = _res.v0;
v___y_134_ = _res.v1;
}
if (v___y_134_ == 0)
{
uint8_t v___x_135_; 
v___x_135_ = lean_unbox(v___y_133_);
lean_dec(v___y_133_);
if (v___x_135_ == 0)
{
uint8_t v_tag_136_; 
v_tag_136_ = 0;
struct lean_results_1 _res = {v___y_125_, v_tag_136_};
return _res;
}
else
{
uint8_t v_tag_137_; lean_object* v___x_138_; 
lean_dec(v___y_125_);
v_tag_137_ = 0;
v___x_138_ = lean_box(v___x_132_);
struct lean_results_1 _res = {v___x_138_, v_tag_137_};
return _res;
}
}
else
{
lean_dec(v___y_125_);
struct lean_results_1 _res = {v___y_133_, v___y_134_};
return _res;
}
}
}
else
{
lean_dec(v___y_125_);
lean_dec_ref(v_arg_97_);
struct lean_results_1 _res = {v___y_128_, v___y_129_};
return _res;
}
}
}
else
{
lean_dec_ref(v_arg_124_);
lean_dec_ref(v_arg_97_);
struct lean_results_1 _res = {v___y_125_, v___y_126_};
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
else
{
uint8_t v_tag_139_; 
v_tag_139_ = 1;
struct lean_results_1 _res = {v___y_83_, v_tag_139_};
return _res;
}
v___jp_79_:
{
uint8_t v___x_80_; uint8_t v_tag_81_; lean_object* v___x_82_; 
v___x_80_ = 0;
v_tag_81_ = 0;
v___x_82_ = lean_box(v___x_80_);
struct lean_results_1 _res = {v___x_82_, v_tag_81_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___boxed(lean_object* v_e_140_, lean_object* v_a_141_, lean_object* v_a_142_, lean_object* v_a_143_, lean_object* v_a_144_, lean_object* v_a_145_){
_start:
{
lean_object* v_res_146_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm(v_e_140_, v_a_141_, v_a_142_, v_a_143_, v_a_144_);
v_res_146_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_146_, 0, _res.v0);
}
lean_dec(v_a_144_);
lean_dec_ref(v_a_143_);
lean_dec(v_a_142_);
lean_dec_ref(v_a_141_);
return v_res_146_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0_spec__0_spec__1_spec__4___redArg(lean_object* v_x_147_, lean_object* v_x_148_, lean_object* v_x_149_, lean_object* v_x_150_){
_start:
{
lean_object* v_ks_151_; lean_object* v_vs_152_; lean_object* v___x_154_; uint8_t v_isShared_155_; uint8_t v_isSharedCheck_176_; 
v_ks_151_ = lean_ctor_get(v_x_147_, 0);
v_vs_152_ = lean_ctor_get(v_x_147_, 1);
v_isSharedCheck_176_ = !lean_is_exclusive(v_x_147_);
if (v_isSharedCheck_176_ == 0)
{
v___x_154_ = v_x_147_;
v_isShared_155_ = v_isSharedCheck_176_;
goto v_resetjp_153_;
}
else
{
lean_inc(v_vs_152_);
lean_inc(v_ks_151_);
lean_dec(v_x_147_);
v___x_154_ = lean_box(0);
v_isShared_155_ = v_isSharedCheck_176_;
goto v_resetjp_153_;
}
v_resetjp_153_:
{
lean_object* v___x_156_; uint8_t v___x_157_; 
v___x_156_ = lean_array_get_size(v_ks_151_);
v___x_157_ = lean_nat_dec_lt(v_x_148_, v___x_156_);
if (v___x_157_ == 0)
{
lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___x_161_; 
lean_dec(v_x_148_);
v___x_158_ = lean_array_push(v_ks_151_, v_x_149_);
v___x_159_ = lean_array_push(v_vs_152_, v_x_150_);
if (v_isShared_155_ == 0)
{
lean_ctor_set(v___x_154_, 1, v___x_159_);
lean_ctor_set(v___x_154_, 0, v___x_158_);
v___x_161_ = v___x_154_;
goto v_reusejp_160_;
}
else
{
lean_object* v_reuseFailAlloc_162_; 
v_reuseFailAlloc_162_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_162_, 0, v___x_158_);
lean_ctor_set(v_reuseFailAlloc_162_, 1, v___x_159_);
v___x_161_ = v_reuseFailAlloc_162_;
goto v_reusejp_160_;
}
v_reusejp_160_:
{
return v___x_161_;
}
}
else
{
lean_object* v_k_x27_163_; uint8_t v___x_164_; 
v_k_x27_163_ = lean_array_fget_borrowed(v_ks_151_, v_x_148_);
v___x_164_ = lean_nat_dec_eq(v_x_149_, v_k_x27_163_);
if (v___x_164_ == 0)
{
lean_object* v___x_166_; 
if (v_isShared_155_ == 0)
{
v___x_166_ = v___x_154_;
goto v_reusejp_165_;
}
else
{
lean_object* v_reuseFailAlloc_170_; 
v_reuseFailAlloc_170_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_170_, 0, v_ks_151_);
lean_ctor_set(v_reuseFailAlloc_170_, 1, v_vs_152_);
v___x_166_ = v_reuseFailAlloc_170_;
goto v_reusejp_165_;
}
v_reusejp_165_:
{
lean_object* v___x_167_; lean_object* v___x_168_; 
v___x_167_ = lean_unsigned_to_nat(1u);
v___x_168_ = lean_nat_add(v_x_148_, v___x_167_);
lean_dec(v_x_148_);
v_x_147_ = v___x_166_;
v_x_148_ = v___x_168_;
goto _start;
}
}
else
{
lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_174_; 
v___x_171_ = lean_array_fset(v_ks_151_, v_x_148_, v_x_149_);
v___x_172_ = lean_array_fset(v_vs_152_, v_x_148_, v_x_150_);
lean_dec(v_x_148_);
if (v_isShared_155_ == 0)
{
lean_ctor_set(v___x_154_, 1, v___x_172_);
lean_ctor_set(v___x_154_, 0, v___x_171_);
v___x_174_ = v___x_154_;
goto v_reusejp_173_;
}
else
{
lean_object* v_reuseFailAlloc_175_; 
v_reuseFailAlloc_175_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_175_, 0, v___x_171_);
lean_ctor_set(v_reuseFailAlloc_175_, 1, v___x_172_);
v___x_174_ = v_reuseFailAlloc_175_;
goto v_reusejp_173_;
}
v_reusejp_173_:
{
return v___x_174_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0_spec__0_spec__1___redArg(lean_object* v_n_177_, lean_object* v_k_178_, lean_object* v_v_179_){
_start:
{
lean_object* v___x_180_; lean_object* v___x_181_; 
v___x_180_ = lean_unsigned_to_nat(0u);
v___x_181_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0_spec__0_spec__1_spec__4___redArg(v_n_177_, v___x_180_, v_k_178_, v_v_179_);
return v___x_181_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_182_; 
v___x_182_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_182_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0_spec__0___redArg(lean_object* v_x_183_, size_t v_x_184_, size_t v_x_185_, lean_object* v_x_186_, lean_object* v_x_187_){
_start:
{
if (lean_ptr_tag(v_x_183_) == 0)
{
lean_object* v_es_188_; size_t v___x_189_; size_t v___x_190_; lean_object* v_j_191_; lean_object* v___x_192_; uint8_t v___x_193_; 
v_es_188_ = lean_ctor_get(v_x_183_, 0);
v___x_189_ = ((size_t)31ULL);
v___x_190_ = lean_usize_land(v_x_184_, v___x_189_);
v_j_191_ = lean_usize_to_nat(v___x_190_);
v___x_192_ = lean_array_get_size(v_es_188_);
v___x_193_ = lean_nat_dec_lt(v_j_191_, v___x_192_);
if (v___x_193_ == 0)
{
lean_dec(v_j_191_);
lean_dec(v_x_187_);
lean_dec(v_x_186_);
return v_x_183_;
}
else
{
lean_object* v___x_195_; uint8_t v_isShared_196_; uint8_t v_isSharedCheck_233_; 
lean_inc_ref(v_es_188_);
v_isSharedCheck_233_ = !lean_is_exclusive(v_x_183_);
if (v_isSharedCheck_233_ == 0)
{
lean_object* v_unused_234_; 
v_unused_234_ = lean_ctor_get(v_x_183_, 0);
lean_dec(v_unused_234_);
v___x_195_ = v_x_183_;
v_isShared_196_ = v_isSharedCheck_233_;
goto v_resetjp_194_;
}
else
{
lean_dec(v_x_183_);
v___x_195_ = lean_box(0);
v_isShared_196_ = v_isSharedCheck_233_;
goto v_resetjp_194_;
}
v_resetjp_194_:
{
lean_object* v_xs_197_; lean_object* v_v_198_; lean_object* v___x_199_; lean_object* v_xs_x27_200_; lean_object* v___y_202_; 
v_xs_197_ = lean_ensure_exclusive_array(v_es_188_);
v_v_198_ = lean_array_fget_borrowed(v_xs_197_, v_j_191_);
v___x_199_ = lean_box(0);
v_xs_x27_200_ = lean_array_fset_exclusive_no_dec(v_xs_197_, v_j_191_, v___x_199_);
switch(lean_obj_tag(v_v_198_))
{
case 0:
{
lean_object* v_key_207_; lean_object* v_val_208_; lean_object* v___x_210_; uint8_t v_isShared_211_; uint8_t v_isSharedCheck_218_; 
v_key_207_ = lean_ctor_get(v_v_198_, 0);
v_val_208_ = lean_ctor_get(v_v_198_, 1);
v_isSharedCheck_218_ = !lean_is_exclusive(v_v_198_);
if (v_isSharedCheck_218_ == 0)
{
v___x_210_ = v_v_198_;
v_isShared_211_ = v_isSharedCheck_218_;
goto v_resetjp_209_;
}
else
{
lean_inc(v_val_208_);
lean_inc(v_key_207_);
lean_dec(v_v_198_);
v___x_210_ = lean_box(0);
v_isShared_211_ = v_isSharedCheck_218_;
goto v_resetjp_209_;
}
v_resetjp_209_:
{
uint8_t v___x_212_; 
v___x_212_ = lean_nat_dec_eq(v_x_186_, v_key_207_);
if (v___x_212_ == 0)
{
lean_object* v___x_213_; lean_object* v___x_214_; 
lean_del_object(v___x_210_);
v___x_213_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_207_, v_val_208_, v_x_186_, v_x_187_);
v___x_214_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_214_, 0, v___x_213_);
v___y_202_ = v___x_214_;
goto v___jp_201_;
}
else
{
lean_object* v___x_216_; 
lean_dec(v_val_208_);
lean_dec(v_key_207_);
if (v_isShared_211_ == 0)
{
lean_ctor_set(v___x_210_, 1, v_x_187_);
lean_ctor_set(v___x_210_, 0, v_x_186_);
v___x_216_ = v___x_210_;
goto v_reusejp_215_;
}
else
{
lean_object* v_reuseFailAlloc_217_; 
v_reuseFailAlloc_217_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_217_, 0, v_x_186_);
lean_ctor_set(v_reuseFailAlloc_217_, 1, v_x_187_);
v___x_216_ = v_reuseFailAlloc_217_;
goto v_reusejp_215_;
}
v_reusejp_215_:
{
v___y_202_ = v___x_216_;
goto v___jp_201_;
}
}
}
}
case 1:
{
lean_object* v_node_219_; lean_object* v___x_221_; uint8_t v_isShared_222_; uint8_t v_isSharedCheck_231_; 
v_node_219_ = lean_ctor_get(v_v_198_, 0);
v_isSharedCheck_231_ = !lean_is_exclusive(v_v_198_);
if (v_isSharedCheck_231_ == 0)
{
v___x_221_ = v_v_198_;
v_isShared_222_ = v_isSharedCheck_231_;
goto v_resetjp_220_;
}
else
{
lean_inc(v_node_219_);
lean_dec(v_v_198_);
v___x_221_ = lean_box(0);
v_isShared_222_ = v_isSharedCheck_231_;
goto v_resetjp_220_;
}
v_resetjp_220_:
{
size_t v___x_223_; size_t v___x_224_; size_t v___x_225_; size_t v___x_226_; lean_object* v___x_227_; lean_object* v___x_229_; 
v___x_223_ = ((size_t)5ULL);
v___x_224_ = lean_usize_shift_right(v_x_184_, v___x_223_);
v___x_225_ = ((size_t)1ULL);
v___x_226_ = lean_usize_add(v_x_185_, v___x_225_);
v___x_227_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0_spec__0___redArg(v_node_219_, v___x_224_, v___x_226_, v_x_186_, v_x_187_);
if (v_isShared_222_ == 0)
{
lean_ctor_set(v___x_221_, 0, v___x_227_);
v___x_229_ = v___x_221_;
goto v_reusejp_228_;
}
else
{
lean_object* v_reuseFailAlloc_230_; 
v_reuseFailAlloc_230_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_230_, 0, v___x_227_);
v___x_229_ = v_reuseFailAlloc_230_;
goto v_reusejp_228_;
}
v_reusejp_228_:
{
v___y_202_ = v___x_229_;
goto v___jp_201_;
}
}
}
case 2:
{
lean_object* v___x_232_; 
v___x_232_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_232_, 0, v_x_186_);
lean_ctor_set(v___x_232_, 1, v_x_187_);
v___y_202_ = v___x_232_;
goto v___jp_201_;
}
default: LEAN_UNREACHABLE();
}
v___jp_201_:
{
lean_object* v___x_203_; lean_object* v___x_205_; 
v___x_203_ = lean_array_fset(v_xs_x27_200_, v_j_191_, v___y_202_);
lean_dec(v_j_191_);
if (v_isShared_196_ == 0)
{
lean_ctor_set(v___x_195_, 0, v___x_203_);
v___x_205_ = v___x_195_;
goto v_reusejp_204_;
}
else
{
lean_object* v_reuseFailAlloc_206_; 
v_reuseFailAlloc_206_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_206_, 0, v___x_203_);
v___x_205_ = v_reuseFailAlloc_206_;
goto v_reusejp_204_;
}
v_reusejp_204_:
{
return v___x_205_;
}
}
}
}
}
else
{
lean_object* v_ks_235_; lean_object* v_vs_236_; lean_object* v___x_238_; uint8_t v_isShared_239_; uint8_t v_isSharedCheck_254_; 
v_ks_235_ = lean_ctor_get(v_x_183_, 0);
v_vs_236_ = lean_ctor_get(v_x_183_, 1);
v_isSharedCheck_254_ = !lean_is_exclusive(v_x_183_);
if (v_isSharedCheck_254_ == 0)
{
v___x_238_ = v_x_183_;
v_isShared_239_ = v_isSharedCheck_254_;
goto v_resetjp_237_;
}
else
{
lean_inc(v_vs_236_);
lean_inc(v_ks_235_);
lean_dec(v_x_183_);
v___x_238_ = lean_box(0);
v_isShared_239_ = v_isSharedCheck_254_;
goto v_resetjp_237_;
}
v_resetjp_237_:
{
lean_object* v___x_241_; 
if (v_isShared_239_ == 0)
{
v___x_241_ = v___x_238_;
goto v_reusejp_240_;
}
else
{
lean_object* v_reuseFailAlloc_253_; 
v_reuseFailAlloc_253_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_253_, 0, v_ks_235_);
lean_ctor_set(v_reuseFailAlloc_253_, 1, v_vs_236_);
v___x_241_ = v_reuseFailAlloc_253_;
goto v_reusejp_240_;
}
v_reusejp_240_:
{
lean_object* v_newNode_242_; size_t v___x_243_; uint8_t v___x_244_; 
v_newNode_242_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0_spec__0_spec__1___redArg(v___x_241_, v_x_186_, v_x_187_);
v___x_243_ = ((size_t)7ULL);
v___x_244_ = lean_usize_dec_le(v___x_243_, v_x_185_);
if (v___x_244_ == 0)
{
lean_object* v___x_245_; lean_object* v___x_246_; uint8_t v___x_247_; 
v___x_245_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_242_);
v___x_246_ = lean_unsigned_to_nat(4u);
v___x_247_ = lean_nat_dec_lt(v___x_245_, v___x_246_);
lean_dec(v___x_245_);
if (v___x_247_ == 0)
{
lean_object* v_ks_248_; lean_object* v_vs_249_; lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; 
v_ks_248_ = lean_ctor_get(v_newNode_242_, 0);
lean_inc_ref(v_ks_248_);
v_vs_249_ = lean_ctor_get(v_newNode_242_, 1);
lean_inc_ref(v_vs_249_);
lean_dec_ref(v_newNode_242_);
v___x_250_ = lean_unsigned_to_nat(0u);
v___x_251_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0_spec__0___redArg___closed__0);
v___x_252_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0_spec__0_spec__2___redArg(v_x_185_, v_ks_248_, v_vs_249_, v___x_250_, v___x_251_);
lean_dec_ref(v_vs_249_);
lean_dec_ref(v_ks_248_);
return v___x_252_;
}
else
{
return v_newNode_242_;
}
}
else
{
return v_newNode_242_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0_spec__0_spec__2___redArg(size_t v_depth_255_, lean_object* v_keys_256_, lean_object* v_vals_257_, lean_object* v_i_258_, lean_object* v_entries_259_){
_start:
{
lean_object* v___x_260_; uint8_t v___x_261_; 
v___x_260_ = lean_array_get_size(v_keys_256_);
v___x_261_ = lean_nat_dec_lt(v_i_258_, v___x_260_);
if (v___x_261_ == 0)
{
lean_dec(v_i_258_);
return v_entries_259_;
}
else
{
lean_object* v_k_262_; lean_object* v_v_263_; uint64_t v___x_264_; size_t v_h_265_; size_t v___x_266_; lean_object* v___x_267_; size_t v___x_268_; size_t v___x_269_; size_t v___x_270_; size_t v_h_271_; lean_object* v___x_272_; lean_object* v___x_273_; 
v_k_262_ = lean_array_fget_borrowed(v_keys_256_, v_i_258_);
v_v_263_ = lean_array_fget_borrowed(v_vals_257_, v_i_258_);
v___x_264_ = lean_uint64_of_nat(v_k_262_);
v_h_265_ = lean_uint64_to_usize(v___x_264_);
v___x_266_ = ((size_t)5ULL);
v___x_267_ = lean_unsigned_to_nat(1u);
v___x_268_ = ((size_t)1ULL);
v___x_269_ = lean_usize_sub(v_depth_255_, v___x_268_);
v___x_270_ = lean_usize_mul(v___x_266_, v___x_269_);
v_h_271_ = lean_usize_shift_right(v_h_265_, v___x_270_);
v___x_272_ = lean_nat_add(v_i_258_, v___x_267_);
lean_dec(v_i_258_);
lean_inc(v_v_263_);
lean_inc(v_k_262_);
v___x_273_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0_spec__0___redArg(v_entries_259_, v_h_271_, v_depth_255_, v_k_262_, v_v_263_);
v_i_258_ = v___x_272_;
v_entries_259_ = v___x_273_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_depth_275_, lean_object* v_keys_276_, lean_object* v_vals_277_, lean_object* v_i_278_, lean_object* v_entries_279_){
_start:
{
size_t v_depth_boxed_280_; lean_object* v_res_281_; 
v_depth_boxed_280_ = lean_unbox_usize(v_depth_275_);
lean_dec(v_depth_275_);
v_res_281_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0_spec__0_spec__2___redArg(v_depth_boxed_280_, v_keys_276_, v_vals_277_, v_i_278_, v_entries_279_);
lean_dec_ref(v_vals_277_);
lean_dec_ref(v_keys_276_);
return v_res_281_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0_spec__0___redArg___boxed(lean_object* v_x_282_, lean_object* v_x_283_, lean_object* v_x_284_, lean_object* v_x_285_, lean_object* v_x_286_){
_start:
{
size_t v_x_7584__boxed_287_; size_t v_x_7585__boxed_288_; lean_object* v_res_289_; 
v_x_7584__boxed_287_ = lean_unbox_usize(v_x_283_);
lean_dec(v_x_283_);
v_x_7585__boxed_288_ = lean_unbox_usize(v_x_284_);
lean_dec(v_x_284_);
v_res_289_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0_spec__0___redArg(v_x_282_, v_x_7584__boxed_287_, v_x_7585__boxed_288_, v_x_285_, v_x_286_);
return v_res_289_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0___redArg(lean_object* v_x_290_, lean_object* v_x_291_, lean_object* v_x_292_){
_start:
{
uint64_t v___x_293_; size_t v___x_294_; size_t v___x_295_; lean_object* v___x_296_; 
v___x_293_ = lean_uint64_of_nat(v_x_291_);
v___x_294_ = lean_uint64_to_usize(v___x_293_);
v___x_295_ = ((size_t)1ULL);
v___x_296_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0_spec__0___redArg(v_x_290_, v___x_294_, v___x_295_, v_x_291_, v_x_292_);
return v___x_296_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc___lam__0(lean_object* v_x_297_, lean_object* v___y_298_, lean_object* v_a_299_, lean_object* v_s_300_){
_start:
{
lean_object* v_vars_301_; lean_object* v_varMap_302_; lean_object* v_varsHistory_303_; lean_object* v_natToIntMap_304_; lean_object* v_natDef_305_; lean_object* v_dvds_306_; lean_object* v_lowers_307_; lean_object* v_uppers_308_; lean_object* v_diseqs_309_; lean_object* v_elimEqs_310_; lean_object* v_active_311_; lean_object* v_elimStack_312_; lean_object* v_occurs_313_; lean_object* v_assignment_314_; lean_object* v_nextCnstrId_315_; uint8_t v_caseSplits_316_; lean_object* v_steps_317_; lean_object* v_penalties_318_; lean_object* v_numReorderRequests_319_; lean_object* v_conflict_x3f_320_; lean_object* v_diseqSplits_321_; lean_object* v_divMod_322_; uint8_t v_usedCommRing_323_; lean_object* v_nonlinearOccs_324_; lean_object* v___x_326_; uint8_t v_isShared_327_; uint8_t v_isSharedCheck_333_; 
v_vars_301_ = lean_ctor_get(v_s_300_, 0);
v_varMap_302_ = lean_ctor_get(v_s_300_, 1);
v_varsHistory_303_ = lean_ctor_get(v_s_300_, 2);
v_natToIntMap_304_ = lean_ctor_get(v_s_300_, 3);
v_natDef_305_ = lean_ctor_get(v_s_300_, 4);
v_dvds_306_ = lean_ctor_get(v_s_300_, 5);
v_lowers_307_ = lean_ctor_get(v_s_300_, 6);
v_uppers_308_ = lean_ctor_get(v_s_300_, 7);
v_diseqs_309_ = lean_ctor_get(v_s_300_, 8);
v_elimEqs_310_ = lean_ctor_get(v_s_300_, 9);
v_active_311_ = lean_ctor_get(v_s_300_, 10);
v_elimStack_312_ = lean_ctor_get(v_s_300_, 11);
v_occurs_313_ = lean_ctor_get(v_s_300_, 12);
v_assignment_314_ = lean_ctor_get(v_s_300_, 13);
v_nextCnstrId_315_ = lean_ctor_get(v_s_300_, 14);
v_caseSplits_316_ = lean_ctor_get_uint8(v_s_300_, sizeof(void*)*22);
v_steps_317_ = lean_ctor_get(v_s_300_, 15);
v_penalties_318_ = lean_ctor_get(v_s_300_, 16);
v_numReorderRequests_319_ = lean_ctor_get(v_s_300_, 17);
v_conflict_x3f_320_ = lean_ctor_get(v_s_300_, 18);
v_diseqSplits_321_ = lean_ctor_get(v_s_300_, 19);
v_divMod_322_ = lean_ctor_get(v_s_300_, 20);
v_usedCommRing_323_ = lean_ctor_get_uint8(v_s_300_, sizeof(void*)*22 + 1);
v_nonlinearOccs_324_ = lean_ctor_get(v_s_300_, 21);
v_isSharedCheck_333_ = !lean_is_exclusive(v_s_300_);
if (v_isSharedCheck_333_ == 0)
{
v___x_326_ = v_s_300_;
v_isShared_327_ = v_isSharedCheck_333_;
goto v_resetjp_325_;
}
else
{
lean_inc(v_nonlinearOccs_324_);
lean_inc(v_divMod_322_);
lean_inc(v_diseqSplits_321_);
lean_inc(v_conflict_x3f_320_);
lean_inc(v_numReorderRequests_319_);
lean_inc(v_penalties_318_);
lean_inc(v_steps_317_);
lean_inc(v_nextCnstrId_315_);
lean_inc(v_assignment_314_);
lean_inc(v_occurs_313_);
lean_inc(v_elimStack_312_);
lean_inc(v_active_311_);
lean_inc(v_elimEqs_310_);
lean_inc(v_diseqs_309_);
lean_inc(v_uppers_308_);
lean_inc(v_lowers_307_);
lean_inc(v_dvds_306_);
lean_inc(v_natDef_305_);
lean_inc(v_natToIntMap_304_);
lean_inc(v_varsHistory_303_);
lean_inc(v_varMap_302_);
lean_inc(v_vars_301_);
lean_dec(v_s_300_);
v___x_326_ = lean_box(0);
v_isShared_327_ = v_isSharedCheck_333_;
goto v_resetjp_325_;
}
v_resetjp_325_:
{
lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___x_331_; 
v___x_328_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_328_, 0, v_x_297_);
lean_ctor_set(v___x_328_, 1, v___y_298_);
v___x_329_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0___redArg(v_nonlinearOccs_324_, v_a_299_, v___x_328_);
if (v_isShared_327_ == 0)
{
lean_ctor_set(v___x_326_, 21, v___x_329_);
v___x_331_ = v___x_326_;
goto v_reusejp_330_;
}
else
{
lean_object* v_reuseFailAlloc_332_; 
v_reuseFailAlloc_332_ = lean_alloc_ctor(0, 22, 2);
lean_ctor_set(v_reuseFailAlloc_332_, 0, v_vars_301_);
lean_ctor_set(v_reuseFailAlloc_332_, 1, v_varMap_302_);
lean_ctor_set(v_reuseFailAlloc_332_, 2, v_varsHistory_303_);
lean_ctor_set(v_reuseFailAlloc_332_, 3, v_natToIntMap_304_);
lean_ctor_set(v_reuseFailAlloc_332_, 4, v_natDef_305_);
lean_ctor_set(v_reuseFailAlloc_332_, 5, v_dvds_306_);
lean_ctor_set(v_reuseFailAlloc_332_, 6, v_lowers_307_);
lean_ctor_set(v_reuseFailAlloc_332_, 7, v_uppers_308_);
lean_ctor_set(v_reuseFailAlloc_332_, 8, v_diseqs_309_);
lean_ctor_set(v_reuseFailAlloc_332_, 9, v_elimEqs_310_);
lean_ctor_set(v_reuseFailAlloc_332_, 10, v_active_311_);
lean_ctor_set(v_reuseFailAlloc_332_, 11, v_elimStack_312_);
lean_ctor_set(v_reuseFailAlloc_332_, 12, v_occurs_313_);
lean_ctor_set(v_reuseFailAlloc_332_, 13, v_assignment_314_);
lean_ctor_set(v_reuseFailAlloc_332_, 14, v_nextCnstrId_315_);
lean_ctor_set(v_reuseFailAlloc_332_, 15, v_steps_317_);
lean_ctor_set(v_reuseFailAlloc_332_, 16, v_penalties_318_);
lean_ctor_set(v_reuseFailAlloc_332_, 17, v_numReorderRequests_319_);
lean_ctor_set(v_reuseFailAlloc_332_, 18, v_conflict_x3f_320_);
lean_ctor_set(v_reuseFailAlloc_332_, 19, v_diseqSplits_321_);
lean_ctor_set(v_reuseFailAlloc_332_, 20, v_divMod_322_);
lean_ctor_set(v_reuseFailAlloc_332_, 21, v___x_329_);
lean_ctor_set_uint8(v_reuseFailAlloc_332_, sizeof(void*)*22, v_caseSplits_316_);
lean_ctor_set_uint8(v_reuseFailAlloc_332_, sizeof(void*)*22 + 1, v_usedCommRing_323_);
v___x_331_ = v_reuseFailAlloc_332_;
goto v_reusejp_330_;
}
v_reusejp_330_:
{
return v___x_331_;
}
}
}
}
LEAN_EXPORT uint8_t l_List_elem___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__1(lean_object* v_a_334_, lean_object* v_x_335_){
_start:
{
if (!lean_is_scalar(v_x_335_))
{
lean_object* v_head_337_; lean_object* v_tail_338_; uint8_t v___x_339_; 
v_head_337_ = lean_ctor_get(v_x_335_, 0);
v_tail_338_ = lean_ctor_get(v_x_335_, 1);
v___x_339_ = lean_nat_dec_eq(v_a_334_, v_head_337_);
if (v___x_339_ == 0)
{
v_x_335_ = v_tail_338_;
goto _start;
}
else
{
return v___x_339_;
}
}
else
{
uint8_t v___x_336_; 
v___x_336_ = 0;
return v___x_336_;
}
}
}
LEAN_EXPORT lean_object* l_List_elem___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__1___boxed(lean_object* v_a_341_, lean_object* v_x_342_){
_start:
{
uint8_t v_res_343_; lean_object* v_r_344_; 
v_res_343_ = l_List_elem___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__1(v_a_341_, v_x_342_);
lean_dec(v_x_342_);
lean_dec(v_a_341_);
v_r_344_ = lean_box(v_res_343_);
return v_r_344_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__2_spec__3_spec__6___redArg(lean_object* v_keys_345_, lean_object* v_vals_346_, lean_object* v_k_347_, lean_object* v_miss_348_, size_t v_i_349_){
_start:
{
size_t v___x_350_; uint8_t v___x_351_; 
v___x_350_ = lean_array_size(v_keys_345_);
v___x_351_ = lean_usize_dec_lt(v_i_349_, v___x_350_);
if (v___x_351_ == 0)
{
lean_inc(v_miss_348_);
return v_miss_348_;
}
else
{
lean_object* v_key_352_; uint8_t v___x_353_; 
v_key_352_ = lean_array_uget_borrowed(v_keys_345_, v_i_349_);
v___x_353_ = lean_nat_dec_eq(v_k_347_, v_key_352_);
if (v___x_353_ == 0)
{
size_t v___x_354_; size_t v___x_355_; 
v___x_354_ = ((size_t)1ULL);
v___x_355_ = lean_usize_add(v_i_349_, v___x_354_);
v_i_349_ = v___x_355_;
goto _start;
}
else
{
lean_object* v___x_357_; lean_object* v___x_358_; 
v___x_357_ = lean_array_uget_borrowed(v_vals_346_, v_i_349_);
lean_inc(v___x_357_);
v___x_358_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_358_, 0, v___x_357_);
return v___x_358_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__2_spec__3_spec__6___redArg___boxed(lean_object* v_keys_359_, lean_object* v_vals_360_, lean_object* v_k_361_, lean_object* v_miss_362_, lean_object* v_i_363_){
_start:
{
size_t v_i_boxed_364_; lean_object* v_res_365_; 
v_i_boxed_364_ = lean_unbox_usize(v_i_363_);
lean_dec(v_i_363_);
v_res_365_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__2_spec__3_spec__6___redArg(v_keys_359_, v_vals_360_, v_k_361_, v_miss_362_, v_i_boxed_364_);
lean_dec(v_miss_362_);
lean_dec(v_k_361_);
lean_dec_ref(v_vals_360_);
lean_dec_ref(v_keys_359_);
return v_res_365_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__2_spec__3___redArg(lean_object* v_x_366_, size_t v_x_367_, lean_object* v_x_368_){
_start:
{
if (lean_ptr_tag(v_x_366_) == 0)
{
lean_object* v_es_369_; lean_object* v___x_370_; size_t v___x_371_; size_t v___x_372_; lean_object* v_j_373_; lean_object* v___x_374_; 
v_es_369_ = lean_ctor_get(v_x_366_, 0);
v___x_370_ = lean_box(2);
v___x_371_ = ((size_t)31ULL);
v___x_372_ = lean_usize_land(v_x_367_, v___x_371_);
v_j_373_ = lean_usize_to_nat(v___x_372_);
v___x_374_ = lean_array_get_borrowed(v___x_370_, v_es_369_, v_j_373_);
lean_dec(v_j_373_);
switch(lean_obj_tag(v___x_374_))
{
case 0:
{
lean_object* v_key_375_; lean_object* v_val_376_; uint8_t v___x_377_; 
v_key_375_ = lean_ctor_get(v___x_374_, 0);
v_val_376_ = lean_ctor_get(v___x_374_, 1);
v___x_377_ = lean_nat_dec_eq(v_x_368_, v_key_375_);
if (v___x_377_ == 0)
{
lean_object* v___x_378_; 
v___x_378_ = lean_box(0);
return v___x_378_;
}
else
{
lean_object* v___x_379_; 
lean_inc(v_val_376_);
v___x_379_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_379_, 0, v_val_376_);
return v___x_379_;
}
}
case 1:
{
lean_object* v_node_380_; size_t v___x_381_; size_t v___x_382_; 
v_node_380_ = lean_ctor_get(v___x_374_, 0);
v___x_381_ = ((size_t)5ULL);
v___x_382_ = lean_usize_shift_right(v_x_367_, v___x_381_);
v_x_366_ = v_node_380_;
v_x_367_ = v___x_382_;
goto _start;
}
case 2:
{
lean_object* v___x_384_; 
v___x_384_ = lean_box(0);
return v___x_384_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_385_; lean_object* v_vs_386_; lean_object* v___x_387_; size_t v_i_388_; lean_object* v___x_389_; 
v_ks_385_ = lean_ctor_get(v_x_366_, 0);
v_vs_386_ = lean_ctor_get(v_x_366_, 1);
v___x_387_ = lean_box(0);
v_i_388_ = ((size_t)0ULL);
v___x_389_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__2_spec__3_spec__6___redArg(v_ks_385_, v_vs_386_, v_x_368_, v___x_387_, v_i_388_);
return v___x_389_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__2_spec__3___redArg___boxed(lean_object* v_x_390_, lean_object* v_x_391_, lean_object* v_x_392_){
_start:
{
size_t v_x_7803__boxed_393_; lean_object* v_res_394_; 
v_x_7803__boxed_393_ = lean_unbox_usize(v_x_391_);
lean_dec(v_x_391_);
v_res_394_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__2_spec__3___redArg(v_x_390_, v_x_7803__boxed_393_, v_x_392_);
lean_dec(v_x_392_);
lean_dec_ref(v_x_390_);
return v_res_394_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__2___redArg(lean_object* v_x_395_, lean_object* v_x_396_){
_start:
{
uint64_t v___x_397_; size_t v___x_398_; lean_object* v___x_399_; 
v___x_397_ = lean_uint64_of_nat(v_x_396_);
v___x_398_ = lean_uint64_to_usize(v___x_397_);
v___x_399_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__2_spec__3___redArg(v_x_395_, v___x_398_, v_x_396_);
return v___x_399_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__2___redArg___boxed(lean_object* v_x_400_, lean_object* v_x_401_){
_start:
{
lean_object* v_res_402_; 
v_res_402_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__2___redArg(v_x_400_, v_x_401_);
lean_dec(v_x_401_);
lean_dec_ref(v_x_400_);
return v_res_402_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc(lean_object* v_arg_403_, lean_object* v_x_404_, lean_object* v_a_405_, lean_object* v_a_406_, lean_object* v_a_407_, lean_object* v_a_408_, lean_object* v_a_409_, lean_object* v_a_410_, lean_object* v_a_411_, lean_object* v_a_412_, lean_object* v_a_413_, lean_object* v_a_414_){
_start:
{
lean_object* v___x_416_; lean_object* v___x_417_; 
v___x_416_ = lean_box(0);
v___x_417_ = lean_grind_cutsat_mk_var(v_arg_403_, v_a_405_, v_a_406_, v_a_407_, v_a_408_, v_a_409_, v_a_410_, v_a_411_, v_a_412_, v_a_413_, v_a_414_);
if (lean_ptr_tag(v___x_417_) == 0)
{
lean_object* v_a_418_; lean_object* v___y_420_; lean_object* v___y_421_; lean_object* v___y_430_; lean_object* v___y_431_; lean_object* v___y_439_; uint8_t v___y_440_; 
v_a_418_ = lean_ctor_get(v___x_417_, 0);
lean_inc(v_a_418_);
lean_dec_ref_known(v___x_417_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v_a_405_, v_a_413_);
v___y_439_ = _res.v0;
v___y_440_ = _res.v1;
}
if (v___y_440_ == 0)
{
lean_object* v___y_442_; lean_object* v_elimEqs_450_; lean_object* v_size_451_; uint8_t v___x_452_; 
v_elimEqs_450_ = lean_ctor_get(v___y_439_, 9);
lean_inc_ref(v_elimEqs_450_);
lean_dec(v___y_439_);
v_size_451_ = lean_ctor_get(v_elimEqs_450_, 2);
v___x_452_ = lean_nat_dec_lt(v_a_418_, v_size_451_);
if (v___x_452_ == 0)
{
lean_object* v___x_453_; 
lean_dec_ref(v_elimEqs_450_);
v___x_453_ = l_outOfBounds___redArg(v___x_416_);
v___y_442_ = v___x_453_;
goto v___jp_441_;
}
else
{
lean_object* v___x_454_; 
v___x_454_ = l_Lean_PersistentArray_get_x21___redArg(v___x_416_, v_elimEqs_450_, v_a_418_);
lean_dec_ref(v_elimEqs_450_);
v___y_442_ = v___x_454_;
goto v___jp_441_;
}
v___jp_441_:
{
if (!lean_is_scalar(v___y_442_))
{
lean_object* v___x_443_; 
lean_dec_ref_known(v___y_442_, 1);
lean_inc(v_x_404_);
lean_inc(v_a_418_);
v___x_443_ = lean_cutsat_propagate_nonlinear(v_a_418_, v_x_404_, v_a_405_, v_a_406_, v_a_407_, v_a_408_, v_a_409_, v_a_410_, v_a_411_, v_a_412_, v_a_413_, v_a_414_);
if (lean_ptr_tag(v___x_443_) == 0)
{
lean_object* v_a_444_; uint8_t v___x_445_; 
v_a_444_ = lean_ctor_get(v___x_443_, 0);
lean_inc(v_a_444_);
lean_dec_ref_known(v___x_443_, 1);
v___x_445_ = lean_unbox(v_a_444_);
lean_dec(v_a_444_);
if (v___x_445_ == 0)
{
v___y_430_ = v_a_405_;
v___y_431_ = v_a_413_;
goto v___jp_429_;
}
else
{
lean_object* v___x_446_; uint8_t v_tag_447_; 
lean_dec(v_a_418_);
lean_dec(v_x_404_);
v___x_446_ = lean_box(0);
v_tag_447_ = 0;
struct lean_results_1 _res = {v___x_446_, v_tag_447_};
return _res;
}
}
else
{
lean_object* v_a_448_; uint8_t v_tag_449_; 
lean_dec(v_a_418_);
lean_dec(v_x_404_);
v_a_448_ = lean_ctor_get(v___x_443_, 0);
lean_inc(v_a_448_);
lean_dec_ref_known(v___x_443_, 1);
v_tag_449_ = 1;
struct lean_results_1 _res = {v_a_448_, v_tag_449_};
return _res;
}
}
else
{
v___y_430_ = v_a_405_;
v___y_431_ = v_a_413_;
goto v___jp_429_;
}
}
}
else
{
uint8_t v_tag_455_; 
lean_dec(v_a_418_);
lean_dec(v_x_404_);
v_tag_455_ = 1;
struct lean_results_1 _res = {v___y_439_, v_tag_455_};
return _res;
}
v___jp_419_:
{
uint8_t v___x_422_; 
v___x_422_ = l_List_elem___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__1(v_x_404_, v___y_421_);
if (v___x_422_ == 0)
{
lean_object* v___f_423_; lean_object* v___x_424_; 
v___f_423_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc___lam__0), 4, 3);
lean_closure_set(v___f_423_, 0, v_x_404_);
lean_closure_set(v___f_423_, 1, v___y_421_);
lean_closure_set(v___f_423_, 2, v_a_418_);
v___x_424_ = l_Lean_Meta_Grind_Arith_Cutsat_cutsatExt;
return l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_424_, v___f_423_, v___y_420_);
}
else
{
lean_object* v___x_427_; uint8_t v_tag_428_; 
lean_dec(v___y_421_);
lean_dec(v_a_418_);
lean_dec(v_x_404_);
v___x_427_ = lean_box(0);
v_tag_428_ = 0;
struct lean_results_1 _res = {v___x_427_, v_tag_428_};
return _res;
}
}
v___jp_429_:
{
lean_object* v___y_432_; uint8_t v___y_433_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v___y_430_, v___y_431_);
v___y_432_ = _res.v0;
v___y_433_ = _res.v1;
}
if (v___y_433_ == 0)
{
lean_object* v_nonlinearOccs_434_; lean_object* v___x_435_; 
v_nonlinearOccs_434_ = lean_ctor_get(v___y_432_, 21);
lean_inc_ref(v_nonlinearOccs_434_);
lean_dec(v___y_432_);
v___x_435_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__2___redArg(v_nonlinearOccs_434_, v_a_418_);
lean_dec_ref(v_nonlinearOccs_434_);
if (!lean_is_scalar(v___x_435_))
{
lean_object* v_val_437_; 
v_val_437_ = lean_ctor_get(v___x_435_, 0);
lean_inc(v_val_437_);
lean_dec_ref_known(v___x_435_, 1);
v___y_420_ = v___y_430_;
v___y_421_ = v_val_437_;
goto v___jp_419_;
}
else
{
lean_object* v___x_436_; 
v___x_436_ = lean_box(0);
v___y_420_ = v___y_430_;
v___y_421_ = v___x_436_;
goto v___jp_419_;
}
}
else
{
uint8_t v_tag_438_; 
lean_dec(v_a_418_);
lean_dec(v_x_404_);
v_tag_438_ = 1;
struct lean_results_1 _res = {v___y_432_, v_tag_438_};
return _res;
}
}
}
else
{
lean_object* v_a_456_; uint8_t v_tag_457_; 
lean_dec(v_x_404_);
v_a_456_ = lean_ctor_get(v___x_417_, 0);
lean_inc(v_a_456_);
lean_dec_ref_known(v___x_417_, 1);
v_tag_457_ = 1;
struct lean_results_1 _res = {v_a_456_, v_tag_457_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc___boxed(lean_object* v_arg_458_, lean_object* v_x_459_, lean_object* v_a_460_, lean_object* v_a_461_, lean_object* v_a_462_, lean_object* v_a_463_, lean_object* v_a_464_, lean_object* v_a_465_, lean_object* v_a_466_, lean_object* v_a_467_, lean_object* v_a_468_, lean_object* v_a_469_, lean_object* v_a_470_){
_start:
{
lean_object* v_res_471_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc(v_arg_458_, v_x_459_, v_a_460_, v_a_461_, v_a_462_, v_a_463_, v_a_464_, v_a_465_, v_a_466_, v_a_467_, v_a_468_, v_a_469_);
v_res_471_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_471_, 0, _res.v0);
}
lean_dec(v_a_469_);
lean_dec_ref(v_a_468_);
lean_dec(v_a_467_);
lean_dec_ref(v_a_466_);
lean_dec(v_a_465_);
lean_dec_ref(v_a_464_);
lean_dec(v_a_463_);
lean_dec_ref(v_a_462_);
lean_dec(v_a_461_);
lean_dec(v_a_460_);
return v_res_471_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0(lean_object* v_00_u03b2_472_, lean_object* v_x_473_, lean_object* v_x_474_, lean_object* v_x_475_){
_start:
{
lean_object* v___x_476_; 
v___x_476_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0___redArg(v_x_473_, v_x_474_, v_x_475_);
return v___x_476_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__2(lean_object* v_00_u03b2_477_, lean_object* v_x_478_, lean_object* v_x_479_){
_start:
{
lean_object* v___x_480_; 
v___x_480_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__2___redArg(v_x_478_, v_x_479_);
return v___x_480_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__2___boxed(lean_object* v_00_u03b2_481_, lean_object* v_x_482_, lean_object* v_x_483_){
_start:
{
lean_object* v_res_484_; 
v_res_484_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__2(v_00_u03b2_481_, v_x_482_, v_x_483_);
lean_dec(v_x_483_);
lean_dec_ref(v_x_482_);
return v_res_484_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0_spec__0(lean_object* v_00_u03b2_485_, lean_object* v_x_486_, size_t v_x_487_, size_t v_x_488_, lean_object* v_x_489_, lean_object* v_x_490_){
_start:
{
lean_object* v___x_491_; 
v___x_491_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0_spec__0___redArg(v_x_486_, v_x_487_, v_x_488_, v_x_489_, v_x_490_);
return v___x_491_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0_spec__0___boxed(lean_object* v_00_u03b2_492_, lean_object* v_x_493_, lean_object* v_x_494_, lean_object* v_x_495_, lean_object* v_x_496_, lean_object* v_x_497_){
_start:
{
size_t v_x_7972__boxed_498_; size_t v_x_7973__boxed_499_; lean_object* v_res_500_; 
v_x_7972__boxed_498_ = lean_unbox_usize(v_x_494_);
lean_dec(v_x_494_);
v_x_7973__boxed_499_ = lean_unbox_usize(v_x_495_);
lean_dec(v_x_495_);
v_res_500_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0_spec__0(v_00_u03b2_492_, v_x_493_, v_x_7972__boxed_498_, v_x_7973__boxed_499_, v_x_496_, v_x_497_);
return v_res_500_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__2_spec__3(lean_object* v_00_u03b2_501_, lean_object* v_x_502_, size_t v_x_503_, lean_object* v_x_504_){
_start:
{
lean_object* v___x_505_; 
v___x_505_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__2_spec__3___redArg(v_x_502_, v_x_503_, v_x_504_);
return v___x_505_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__2_spec__3___boxed(lean_object* v_00_u03b2_506_, lean_object* v_x_507_, lean_object* v_x_508_, lean_object* v_x_509_){
_start:
{
size_t v_x_7989__boxed_510_; lean_object* v_res_511_; 
v_x_7989__boxed_510_ = lean_unbox_usize(v_x_508_);
lean_dec(v_x_508_);
v_res_511_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__2_spec__3(v_00_u03b2_506_, v_x_507_, v_x_7989__boxed_510_, v_x_509_);
lean_dec(v_x_509_);
lean_dec_ref(v_x_507_);
return v_res_511_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_512_, lean_object* v_n_513_, lean_object* v_k_514_, lean_object* v_v_515_){
_start:
{
lean_object* v___x_516_; 
v___x_516_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0_spec__0_spec__1___redArg(v_n_513_, v_k_514_, v_v_515_);
return v___x_516_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_517_, size_t v_depth_518_, lean_object* v_keys_519_, lean_object* v_vals_520_, lean_object* v_heq_521_, lean_object* v_i_522_, lean_object* v_entries_523_){
_start:
{
lean_object* v___x_524_; 
v___x_524_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0_spec__0_spec__2___redArg(v_depth_518_, v_keys_519_, v_vals_520_, v_i_522_, v_entries_523_);
return v___x_524_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_525_, lean_object* v_depth_526_, lean_object* v_keys_527_, lean_object* v_vals_528_, lean_object* v_heq_529_, lean_object* v_i_530_, lean_object* v_entries_531_){
_start:
{
size_t v_depth_boxed_532_; lean_object* v_res_533_; 
v_depth_boxed_532_ = lean_unbox_usize(v_depth_526_);
lean_dec(v_depth_526_);
v_res_533_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0_spec__0_spec__2(v_00_u03b2_525_, v_depth_boxed_532_, v_keys_527_, v_vals_528_, v_heq_529_, v_i_530_, v_entries_531_);
lean_dec_ref(v_vals_528_);
lean_dec_ref(v_keys_527_);
return v_res_533_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__2_spec__3_spec__6(lean_object* v_00_u03b2_534_, lean_object* v_keys_535_, lean_object* v_vals_536_, lean_object* v_heq_537_, lean_object* v_k_538_, lean_object* v_miss_539_, size_t v_i_540_){
_start:
{
lean_object* v___x_541_; 
v___x_541_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__2_spec__3_spec__6___redArg(v_keys_535_, v_vals_536_, v_k_538_, v_miss_539_, v_i_540_);
return v___x_541_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__2_spec__3_spec__6___boxed(lean_object* v_00_u03b2_542_, lean_object* v_keys_543_, lean_object* v_vals_544_, lean_object* v_heq_545_, lean_object* v_k_546_, lean_object* v_miss_547_, lean_object* v_i_548_){
_start:
{
size_t v_i_boxed_549_; lean_object* v_res_550_; 
v_i_boxed_549_ = lean_unbox_usize(v_i_548_);
lean_dec(v_i_548_);
v_res_550_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__2_spec__3_spec__6(v_00_u03b2_542_, v_keys_543_, v_vals_544_, v_heq_545_, v_k_546_, v_miss_547_, v_i_boxed_549_);
lean_dec(v_miss_547_);
lean_dec(v_k_546_);
lean_dec_ref(v_vals_544_);
lean_dec_ref(v_keys_543_);
return v_res_550_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0_spec__0_spec__1_spec__4(lean_object* v_00_u03b2_551_, lean_object* v_x_552_, lean_object* v_x_553_, lean_object* v_x_554_, lean_object* v_x_555_){
_start:
{
lean_object* v___x_556_; 
v___x_556_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0_spec__0_spec__1_spec__4___redArg(v_x_552_, v_x_553_, v_x_554_, v_x_555_);
return v___x_556_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOccsAt_go(lean_object* v_x_557_, lean_object* v_e_558_, lean_object* v_a_559_, lean_object* v_a_560_, lean_object* v_a_561_, lean_object* v_a_562_, lean_object* v_a_563_, lean_object* v_a_564_, lean_object* v_a_565_, lean_object* v_a_566_, lean_object* v_a_567_, lean_object* v_a_568_){
_start:
{
lean_object* v___y_570_; uint8_t v___y_571_; 
lean_inc_ref(v_e_558_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_558_, v_a_566_);
v___y_570_ = _res.v0;
v___y_571_ = _res.v1;
}
if (v___y_571_ == 0)
{
lean_object* v___x_572_; uint8_t v___x_573_; 
v___x_572_ = l_Lean_Expr_cleanupAnnotations(v___y_570_);
lean_dec(v___y_570_);
v___x_573_ = l_Lean_Expr_isApp(v___x_572_);
if (v___x_573_ == 0)
{
lean_dec_ref(v___x_572_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc(v_e_558_, v_x_557_, v_a_559_, v_a_560_, v_a_561_, v_a_562_, v_a_563_, v_a_564_, v_a_565_, v_a_566_, v_a_567_, v_a_568_);
}
else
{
lean_object* v___x_576_; uint8_t v___x_577_; 
v___x_576_ = l_Lean_Expr_appFnCleanup___redArg(v___x_572_);
v___x_577_ = l_Lean_Expr_isApp(v___x_576_);
if (v___x_577_ == 0)
{
lean_dec_ref(v___x_576_);
lean_dec_ref(v___x_572_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc(v_e_558_, v_x_557_, v_a_559_, v_a_560_, v_a_561_, v_a_562_, v_a_563_, v_a_564_, v_a_565_, v_a_566_, v_a_567_, v_a_568_);
}
else
{
lean_object* v___x_580_; uint8_t v___x_581_; 
v___x_580_ = l_Lean_Expr_appFnCleanup___redArg(v___x_576_);
v___x_581_ = l_Lean_Expr_isApp(v___x_580_);
if (v___x_581_ == 0)
{
lean_dec_ref(v___x_580_);
lean_dec_ref(v___x_576_);
lean_dec_ref(v___x_572_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc(v_e_558_, v_x_557_, v_a_559_, v_a_560_, v_a_561_, v_a_562_, v_a_563_, v_a_564_, v_a_565_, v_a_566_, v_a_567_, v_a_568_);
}
else
{
lean_object* v___x_584_; uint8_t v___x_585_; 
v___x_584_ = l_Lean_Expr_appFnCleanup___redArg(v___x_580_);
v___x_585_ = l_Lean_Expr_isApp(v___x_584_);
if (v___x_585_ == 0)
{
lean_dec_ref(v___x_584_);
lean_dec_ref(v___x_580_);
lean_dec_ref(v___x_576_);
lean_dec_ref(v___x_572_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc(v_e_558_, v_x_557_, v_a_559_, v_a_560_, v_a_561_, v_a_562_, v_a_563_, v_a_564_, v_a_565_, v_a_566_, v_a_567_, v_a_568_);
}
else
{
lean_object* v___x_588_; uint8_t v___x_589_; 
v___x_588_ = l_Lean_Expr_appFnCleanup___redArg(v___x_584_);
lean_dec_ref(v___x_584_);
v___x_589_ = l_Lean_Expr_isApp(v___x_588_);
if (v___x_589_ == 0)
{
lean_dec_ref(v___x_588_);
lean_dec_ref(v___x_580_);
lean_dec_ref(v___x_576_);
lean_dec_ref(v___x_572_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc(v_e_558_, v_x_557_, v_a_559_, v_a_560_, v_a_561_, v_a_562_, v_a_563_, v_a_564_, v_a_565_, v_a_566_, v_a_567_, v_a_568_);
}
else
{
lean_object* v___x_592_; uint8_t v___x_593_; 
v___x_592_ = l_Lean_Expr_appFnCleanup___redArg(v___x_588_);
lean_dec_ref(v___x_588_);
v___x_593_ = l_Lean_Expr_isApp(v___x_592_);
if (v___x_593_ == 0)
{
lean_dec_ref(v___x_592_);
lean_dec_ref(v___x_580_);
lean_dec_ref(v___x_576_);
lean_dec_ref(v___x_572_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc(v_e_558_, v_x_557_, v_a_559_, v_a_560_, v_a_561_, v_a_562_, v_a_563_, v_a_564_, v_a_565_, v_a_566_, v_a_567_, v_a_568_);
}
else
{
lean_object* v___x_596_; lean_object* v___x_597_; uint8_t v___x_598_; 
v___x_596_ = l_Lean_Expr_appFnCleanup___redArg(v___x_592_);
lean_dec_ref(v___x_592_);
v___x_597_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__11));
v___x_598_ = l_Lean_Expr_isConstOf(v___x_596_, v___x_597_);
lean_dec_ref(v___x_596_);
if (v___x_598_ == 0)
{
lean_dec_ref(v___x_580_);
lean_dec_ref(v___x_576_);
lean_dec_ref(v___x_572_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc(v_e_558_, v_x_557_, v_a_559_, v_a_560_, v_a_561_, v_a_562_, v_a_563_, v_a_564_, v_a_565_, v_a_566_, v_a_567_, v_a_568_);
}
else
{
lean_object* v_arg_601_; lean_object* v_arg_602_; lean_object* v_arg_603_; lean_object* v___y_604_; uint8_t v___y_605_; 
v_arg_601_ = lean_ctor_get(v___x_572_, 1);
lean_inc_ref(v_arg_601_);
lean_dec_ref(v___x_572_);
v_arg_602_ = lean_ctor_get(v___x_576_, 1);
lean_inc_ref(v_arg_602_);
lean_dec_ref(v___x_576_);
v_arg_603_ = lean_ctor_get(v___x_580_, 1);
lean_inc_ref(v_arg_603_);
lean_dec_ref(v___x_580_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHMulInt___redArg(v_arg_603_, v_a_566_);
v___y_604_ = _res.v0;
v___y_605_ = _res.v1;
}
if (v___y_605_ == 0)
{
uint8_t v___x_606_; 
v___x_606_ = lean_unbox(v___y_604_);
lean_dec(v___y_604_);
if (v___x_606_ == 0)
{
lean_dec_ref(v_arg_602_);
lean_dec_ref(v_arg_601_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc(v_e_558_, v_x_557_, v_a_559_, v_a_560_, v_a_561_, v_a_562_, v_a_563_, v_a_564_, v_a_565_, v_a_566_, v_a_567_, v_a_568_);
}
else
{
lean_object* v___y_609_; uint8_t v___y_610_; 
lean_dec_ref(v_e_558_);
lean_inc(v_x_557_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOccsAt_go(v_x_557_, v_arg_602_, v_a_559_, v_a_560_, v_a_561_, v_a_562_, v_a_563_, v_a_564_, v_a_565_, v_a_566_, v_a_567_, v_a_568_);
v___y_609_ = _res.v0;
v___y_610_ = _res.v1;
}
if (v___y_610_ == 0)
{
lean_dec(v___y_609_);
v_e_558_ = v_arg_601_;
goto _start;
}
else
{
lean_dec_ref(v_arg_601_);
lean_dec(v_x_557_);
struct lean_results_1 _res = {v___y_609_, v___y_610_};
return _res;
}
}
}
else
{
uint8_t v_tag_613_; 
lean_dec_ref(v_arg_602_);
lean_dec_ref(v_arg_601_);
lean_dec_ref(v_e_558_);
lean_dec(v_x_557_);
v_tag_613_ = 1;
struct lean_results_1 _res = {v___y_604_, v_tag_613_};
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
else
{
uint8_t v_tag_614_; 
lean_dec_ref(v_e_558_);
lean_dec(v_x_557_);
v_tag_614_ = 1;
struct lean_results_1 _res = {v___y_570_, v_tag_614_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOccsAt_go___boxed(lean_object* v_x_615_, lean_object* v_e_616_, lean_object* v_a_617_, lean_object* v_a_618_, lean_object* v_a_619_, lean_object* v_a_620_, lean_object* v_a_621_, lean_object* v_a_622_, lean_object* v_a_623_, lean_object* v_a_624_, lean_object* v_a_625_, lean_object* v_a_626_, lean_object* v_a_627_){
_start:
{
lean_object* v_res_628_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOccsAt_go(v_x_615_, v_e_616_, v_a_617_, v_a_618_, v_a_619_, v_a_620_, v_a_621_, v_a_622_, v_a_623_, v_a_624_, v_a_625_, v_a_626_);
v_res_628_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_628_, 0, _res.v0);
}
lean_dec(v_a_626_);
lean_dec_ref(v_a_625_);
lean_dec(v_a_624_);
lean_dec_ref(v_a_623_);
lean_dec(v_a_622_);
lean_dec_ref(v_a_621_);
lean_dec(v_a_620_);
lean_dec_ref(v_a_619_);
lean_dec(v_a_618_);
lean_dec(v_a_617_);
return v_res_628_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOccsAt(lean_object* v_e_629_, lean_object* v_x_630_, lean_object* v_a_631_, lean_object* v_a_632_, lean_object* v_a_633_, lean_object* v_a_634_, lean_object* v_a_635_, lean_object* v_a_636_, lean_object* v_a_637_, lean_object* v_a_638_, lean_object* v_a_639_, lean_object* v_a_640_){
_start:
{
lean_object* v___y_648_; uint8_t v___y_649_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_629_, v_a_638_);
v___y_648_ = _res.v0;
v___y_649_ = _res.v1;
}
if (v___y_649_ == 0)
{
lean_object* v___x_650_; uint8_t v___x_651_; 
v___x_650_ = l_Lean_Expr_cleanupAnnotations(v___y_648_);
lean_dec(v___y_648_);
v___x_651_ = l_Lean_Expr_isApp(v___x_650_);
if (v___x_651_ == 0)
{
lean_dec_ref(v___x_650_);
lean_dec(v_x_630_);
goto v___jp_645_;
}
else
{
lean_object* v___x_652_; uint8_t v___x_653_; 
v___x_652_ = l_Lean_Expr_appFnCleanup___redArg(v___x_650_);
v___x_653_ = l_Lean_Expr_isApp(v___x_652_);
if (v___x_653_ == 0)
{
lean_dec_ref(v___x_652_);
lean_dec_ref(v___x_650_);
lean_dec(v_x_630_);
goto v___jp_645_;
}
else
{
lean_object* v___x_654_; uint8_t v___x_655_; 
v___x_654_ = l_Lean_Expr_appFnCleanup___redArg(v___x_652_);
v___x_655_ = l_Lean_Expr_isApp(v___x_654_);
if (v___x_655_ == 0)
{
lean_dec_ref(v___x_654_);
lean_dec_ref(v___x_652_);
lean_dec_ref(v___x_650_);
lean_dec(v_x_630_);
goto v___jp_645_;
}
else
{
lean_object* v___x_656_; uint8_t v___x_657_; 
v___x_656_ = l_Lean_Expr_appFnCleanup___redArg(v___x_654_);
lean_dec_ref(v___x_654_);
v___x_657_ = l_Lean_Expr_isApp(v___x_656_);
if (v___x_657_ == 0)
{
lean_dec_ref(v___x_656_);
lean_dec_ref(v___x_652_);
lean_dec_ref(v___x_650_);
lean_dec(v_x_630_);
goto v___jp_645_;
}
else
{
lean_object* v___x_658_; uint8_t v___x_659_; 
v___x_658_ = l_Lean_Expr_appFnCleanup___redArg(v___x_656_);
lean_dec_ref(v___x_656_);
v___x_659_ = l_Lean_Expr_isApp(v___x_658_);
if (v___x_659_ == 0)
{
lean_dec_ref(v___x_658_);
lean_dec_ref(v___x_652_);
lean_dec_ref(v___x_650_);
lean_dec(v_x_630_);
goto v___jp_645_;
}
else
{
lean_object* v___x_660_; uint8_t v___x_661_; 
v___x_660_ = l_Lean_Expr_appFnCleanup___redArg(v___x_658_);
lean_dec_ref(v___x_658_);
v___x_661_ = l_Lean_Expr_isApp(v___x_660_);
if (v___x_661_ == 0)
{
lean_dec_ref(v___x_660_);
lean_dec_ref(v___x_652_);
lean_dec_ref(v___x_650_);
lean_dec(v_x_630_);
goto v___jp_645_;
}
else
{
lean_object* v_arg_662_; lean_object* v___y_664_; lean_object* v___y_665_; lean_object* v___y_666_; lean_object* v___y_667_; lean_object* v___y_668_; lean_object* v___y_669_; lean_object* v___y_670_; lean_object* v___y_671_; lean_object* v___y_672_; lean_object* v___y_673_; lean_object* v_arg_693_; lean_object* v___x_694_; lean_object* v___x_695_; uint8_t v___x_696_; 
v_arg_662_ = lean_ctor_get(v___x_650_, 1);
lean_inc_ref(v_arg_662_);
lean_dec_ref(v___x_650_);
v_arg_693_ = lean_ctor_get(v___x_652_, 1);
lean_inc_ref(v_arg_693_);
lean_dec_ref(v___x_652_);
v___x_694_ = l_Lean_Expr_appFnCleanup___redArg(v___x_660_);
lean_dec_ref(v___x_660_);
v___x_695_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__2));
v___x_696_ = l_Lean_Expr_isConstOf(v___x_694_, v___x_695_);
if (v___x_696_ == 0)
{
lean_object* v___x_697_; uint8_t v___x_698_; 
v___x_697_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__5));
v___x_698_ = l_Lean_Expr_isConstOf(v___x_694_, v___x_697_);
if (v___x_698_ == 0)
{
lean_object* v___x_699_; uint8_t v___x_700_; 
v___x_699_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__8));
v___x_700_ = l_Lean_Expr_isConstOf(v___x_694_, v___x_699_);
if (v___x_700_ == 0)
{
lean_object* v___x_701_; uint8_t v___x_702_; 
v___x_701_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__11));
v___x_702_ = l_Lean_Expr_isConstOf(v___x_694_, v___x_701_);
lean_dec_ref(v___x_694_);
if (v___x_702_ == 0)
{
lean_dec_ref(v_arg_693_);
lean_dec_ref(v_arg_662_);
lean_dec(v_x_630_);
goto v___jp_645_;
}
else
{
lean_object* v___y_703_; uint8_t v___y_704_; 
lean_inc(v_x_630_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOccsAt_go(v_x_630_, v_arg_693_, v_a_631_, v_a_632_, v_a_633_, v_a_634_, v_a_635_, v_a_636_, v_a_637_, v_a_638_, v_a_639_, v_a_640_);
v___y_703_ = _res.v0;
v___y_704_ = _res.v1;
}
if (v___y_704_ == 0)
{
lean_dec(v___y_703_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOccsAt_go(v_x_630_, v_arg_662_, v_a_631_, v_a_632_, v_a_633_, v_a_634_, v_a_635_, v_a_636_, v_a_637_, v_a_638_, v_a_639_, v_a_640_);
}
else
{
lean_dec_ref(v_arg_662_);
lean_dec(v_x_630_);
struct lean_results_1 _res = {v___y_703_, v___y_704_};
return _res;
}
}
}
else
{
lean_dec_ref(v___x_694_);
lean_dec_ref(v_arg_693_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc(v_arg_662_, v_x_630_, v_a_631_, v_a_632_, v_a_633_, v_a_634_, v_a_635_, v_a_636_, v_a_637_, v_a_638_, v_a_639_, v_a_640_);
}
}
else
{
lean_dec_ref(v___x_694_);
lean_dec_ref(v_arg_693_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc(v_arg_662_, v_x_630_, v_a_631_, v_a_632_, v_a_633_, v_a_634_, v_a_635_, v_a_636_, v_a_637_, v_a_638_, v_a_639_, v_a_640_);
}
}
else
{
lean_object* v___y_711_; uint8_t v___y_712_; 
lean_dec_ref(v___x_694_);
lean_inc_ref(v_arg_693_);
{
struct lean_results_1 _res = l_Lean_Meta_isIntValue(v_arg_693_, v_a_637_, v_a_638_, v_a_639_, v_a_640_);
v___y_711_ = _res.v0;
v___y_712_ = _res.v1;
}
if (v___y_712_ == 0)
{
uint8_t v___x_713_; 
v___x_713_ = lean_unbox(v___y_711_);
lean_dec(v___y_711_);
if (v___x_713_ == 0)
{
lean_object* v___y_714_; uint8_t v___y_715_; 
lean_inc(v_x_630_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc(v_arg_693_, v_x_630_, v_a_631_, v_a_632_, v_a_633_, v_a_634_, v_a_635_, v_a_636_, v_a_637_, v_a_638_, v_a_639_, v_a_640_);
v___y_714_ = _res.v0;
v___y_715_ = _res.v1;
}
if (v___y_715_ == 0)
{
lean_dec(v___y_714_);
v___y_664_ = v_a_631_;
v___y_665_ = v_a_632_;
v___y_666_ = v_a_633_;
v___y_667_ = v_a_634_;
v___y_668_ = v_a_635_;
v___y_669_ = v_a_636_;
v___y_670_ = v_a_637_;
v___y_671_ = v_a_638_;
v___y_672_ = v_a_639_;
v___y_673_ = v_a_640_;
goto v___jp_663_;
}
else
{
lean_dec_ref(v_arg_662_);
lean_dec(v_x_630_);
struct lean_results_1 _res = {v___y_714_, v___y_715_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_693_);
v___y_664_ = v_a_631_;
v___y_665_ = v_a_632_;
v___y_666_ = v_a_633_;
v___y_667_ = v_a_634_;
v___y_668_ = v_a_635_;
v___y_669_ = v_a_636_;
v___y_670_ = v_a_637_;
v___y_671_ = v_a_638_;
v___y_672_ = v_a_639_;
v___y_673_ = v_a_640_;
goto v___jp_663_;
}
}
else
{
uint8_t v_tag_716_; 
lean_dec_ref(v_arg_693_);
lean_dec_ref(v_arg_662_);
lean_dec(v_x_630_);
v_tag_716_ = 1;
struct lean_results_1 _res = {v___y_711_, v_tag_716_};
return _res;
}
}
v___jp_663_:
{
lean_object* v___y_674_; uint8_t v___y_675_; 
lean_inc_ref(v_arg_662_);
{
struct lean_results_1 _res = l_Lean_Meta_isIntValue(v_arg_662_, v___y_670_, v___y_671_, v___y_672_, v___y_673_);
v___y_674_ = _res.v0;
v___y_675_ = _res.v1;
}
if (v___y_675_ == 0)
{
uint8_t v___x_676_; 
v___x_676_ = lean_unbox(v___y_674_);
lean_dec(v___y_674_);
if (v___x_676_ == 0)
{
lean_object* v___y_677_; uint8_t v___y_678_; 
{
struct lean_results_1 _res = l_Lean_Meta_isNatValue(v_arg_662_, v___y_670_, v___y_671_, v___y_672_, v___y_673_);
v___y_677_ = _res.v0;
v___y_678_ = _res.v1;
}
if (v___y_678_ == 0)
{
uint8_t v___x_679_; 
v___x_679_ = lean_unbox(v___y_677_);
lean_dec(v___y_677_);
if (v___x_679_ == 0)
{
lean_object* v___y_680_; uint8_t v___y_681_; 
lean_inc_ref(v_arg_662_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_mkNatVar(v_arg_662_, v___y_664_, v___y_665_, v___y_666_, v___y_667_, v___y_668_, v___y_669_, v___y_670_, v___y_671_, v___y_672_, v___y_673_);
v___y_680_ = _res.v0;
v___y_681_ = _res.v1;
}
if (v___y_681_ == 0)
{
lean_object* v_fst_682_; lean_object* v___y_683_; uint8_t v___y_684_; 
v_fst_682_ = lean_ctor_get(v___y_680_, 0);
lean_inc(v_fst_682_);
lean_dec(v___y_680_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v_arg_662_, v___y_664_);
v___y_683_ = _res.v0;
v___y_684_ = _res.v1;
}
lean_dec_ref(v_arg_662_);
if (v___y_684_ == 0)
{
lean_object* v___x_685_; lean_object* v___x_686_; 
v___x_685_ = lean_box(0);
lean_inc(v_fst_682_);
v___x_686_ = lean_grind_internalize(v_fst_682_, v___y_683_, v___x_685_, v___y_664_, v___y_665_, v___y_666_, v___y_667_, v___y_668_, v___y_669_, v___y_670_, v___y_671_, v___y_672_, v___y_673_);
if (lean_ptr_tag(v___x_686_) == 0)
{
lean_dec_ref_known(v___x_686_, 1);
return l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc(v_fst_682_, v_x_630_, v___y_664_, v___y_665_, v___y_666_, v___y_667_, v___y_668_, v___y_669_, v___y_670_, v___y_671_, v___y_672_, v___y_673_);
}
else
{
lean_dec(v_fst_682_);
lean_dec(v_x_630_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_686_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_686_);
lean_dec_ref(v___x_686_);
return _res;
}
}
else
{
uint8_t v_tag_689_; 
lean_dec(v_fst_682_);
lean_dec(v_x_630_);
v_tag_689_ = 1;
struct lean_results_1 _res = {v___y_683_, v_tag_689_};
return _res;
}
}
else
{
uint8_t v_tag_690_; 
lean_dec_ref(v_arg_662_);
lean_dec(v_x_630_);
v_tag_690_ = 1;
struct lean_results_1 _res = {v___y_680_, v_tag_690_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_662_);
lean_dec(v_x_630_);
goto v___jp_642_;
}
}
else
{
uint8_t v_tag_691_; 
lean_dec_ref(v_arg_662_);
lean_dec(v_x_630_);
v_tag_691_ = 1;
struct lean_results_1 _res = {v___y_677_, v_tag_691_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_662_);
lean_dec(v_x_630_);
goto v___jp_642_;
}
}
else
{
uint8_t v_tag_692_; 
lean_dec_ref(v_arg_662_);
lean_dec(v_x_630_);
v_tag_692_ = 1;
struct lean_results_1 _res = {v___y_674_, v_tag_692_};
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
else
{
uint8_t v_tag_717_; 
lean_dec(v_x_630_);
v_tag_717_ = 1;
struct lean_results_1 _res = {v___y_648_, v_tag_717_};
return _res;
}
v___jp_642_:
{
lean_object* v___x_643_; uint8_t v_tag_644_; 
v___x_643_ = lean_box(0);
v_tag_644_ = 0;
struct lean_results_1 _res = {v___x_643_, v_tag_644_};
return _res;
}
v___jp_645_:
{
lean_object* v___x_646_; uint8_t v_tag_647_; 
v___x_646_ = lean_box(0);
v_tag_647_ = 0;
struct lean_results_1 _res = {v___x_646_, v_tag_647_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOccsAt___boxed(lean_object* v_e_718_, lean_object* v_x_719_, lean_object* v_a_720_, lean_object* v_a_721_, lean_object* v_a_722_, lean_object* v_a_723_, lean_object* v_a_724_, lean_object* v_a_725_, lean_object* v_a_726_, lean_object* v_a_727_, lean_object* v_a_728_, lean_object* v_a_729_, lean_object* v_a_730_){
_start:
{
lean_object* v_res_731_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOccsAt(v_e_718_, v_x_719_, v_a_720_, v_a_721_, v_a_722_, v_a_723_, v_a_724_, v_a_725_, v_a_726_, v_a_727_, v_a_728_, v_a_729_);
v_res_731_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_731_, 0, _res.v0);
}
lean_dec(v_a_729_);
lean_dec_ref(v_a_728_);
lean_dec(v_a_727_);
lean_dec_ref(v_a_726_);
lean_dec(v_a_725_);
lean_dec_ref(v_a_724_);
lean_dec(v_a_723_);
lean_dec_ref(v_a_722_);
lean_dec(v_a_721_);
lean_dec(v_a_720_);
return v_res_731_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_assertVarFacts(lean_object* v_e_732_, lean_object* v_x_733_, lean_object* v_a_734_, lean_object* v_a_735_, lean_object* v_a_736_, lean_object* v_a_737_, lean_object* v_a_738_, lean_object* v_a_739_, lean_object* v_a_740_, lean_object* v_a_741_, lean_object* v_a_742_, lean_object* v_a_743_){
_start:
{
lean_object* v___y_745_; uint8_t v___y_746_; 
lean_inc(v_x_733_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast(v_e_732_, v_x_733_, v_a_734_, v_a_735_, v_a_736_, v_a_737_, v_a_738_, v_a_739_, v_a_740_, v_a_741_, v_a_742_, v_a_743_);
v___y_745_ = _res.v0;
v___y_746_ = _res.v1;
}
if (v___y_746_ == 0)
{
lean_object* v___y_747_; uint8_t v___y_748_; 
lean_dec(v___y_745_);
lean_inc(v_x_733_);
lean_inc_ref(v_e_732_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_assertNonneg(v_e_732_, v_x_733_, v_a_734_, v_a_735_, v_a_736_, v_a_737_, v_a_738_, v_a_739_, v_a_740_, v_a_741_, v_a_742_, v_a_743_);
v___y_747_ = _res.v0;
v___y_748_ = _res.v1;
}
if (v___y_748_ == 0)
{
lean_object* v___y_749_; uint8_t v___y_750_; 
lean_dec(v___y_747_);
lean_inc_ref(v_e_732_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm(v_e_732_, v_a_740_, v_a_741_, v_a_742_, v_a_743_);
v___y_749_ = _res.v0;
v___y_750_ = _res.v1;
}
if (v___y_750_ == 0)
{
uint8_t v___x_751_; 
v___x_751_ = lean_unbox(v___y_749_);
lean_dec(v___y_749_);
if (v___x_751_ == 0)
{
lean_object* v___x_752_; uint8_t v_tag_753_; 
lean_dec(v_x_733_);
lean_dec_ref(v_e_732_);
v___x_752_ = lean_box(0);
v_tag_753_ = 0;
struct lean_results_1 _res = {v___x_752_, v_tag_753_};
return _res;
}
else
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOccsAt(v_e_732_, v_x_733_, v_a_734_, v_a_735_, v_a_736_, v_a_737_, v_a_738_, v_a_739_, v_a_740_, v_a_741_, v_a_742_, v_a_743_);
}
}
else
{
uint8_t v_tag_756_; 
lean_dec(v_x_733_);
lean_dec_ref(v_e_732_);
v_tag_756_ = 1;
struct lean_results_1 _res = {v___y_749_, v_tag_756_};
return _res;
}
}
else
{
lean_dec(v_x_733_);
lean_dec_ref(v_e_732_);
struct lean_results_1 _res = {v___y_747_, v___y_748_};
return _res;
}
}
else
{
lean_dec(v_x_733_);
lean_dec_ref(v_e_732_);
struct lean_results_1 _res = {v___y_745_, v___y_746_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertVarFacts___boxed(lean_object* v_e_757_, lean_object* v_x_758_, lean_object* v_a_759_, lean_object* v_a_760_, lean_object* v_a_761_, lean_object* v_a_762_, lean_object* v_a_763_, lean_object* v_a_764_, lean_object* v_a_765_, lean_object* v_a_766_, lean_object* v_a_767_, lean_object* v_a_768_, lean_object* v_a_769_){
_start:
{
lean_object* v_res_770_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_assertVarFacts(v_e_757_, v_x_758_, v_a_759_, v_a_760_, v_a_761_, v_a_762_, v_a_763_, v_a_764_, v_a_765_, v_a_766_, v_a_767_, v_a_768_);
v_res_770_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_770_, 0, _res.v0);
}
lean_dec(v_a_768_);
lean_dec_ref(v_a_767_);
lean_dec(v_a_766_);
lean_dec_ref(v_a_765_);
lean_dec(v_a_764_);
lean_dec_ref(v_a_763_);
lean_dec(v_a_762_);
lean_dec_ref(v_a_761_);
lean_dec(v_a_760_);
lean_dec(v_a_759_);
return v_res_770_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__1_spec__2_spec__4_spec__7___redArg(lean_object* v_x_771_, lean_object* v_x_772_, lean_object* v_x_773_, lean_object* v_x_774_){
_start:
{
lean_object* v_ks_775_; lean_object* v_vs_776_; lean_object* v___x_778_; uint8_t v_isShared_779_; uint8_t v_isSharedCheck_802_; 
v_ks_775_ = lean_ctor_get(v_x_771_, 0);
v_vs_776_ = lean_ctor_get(v_x_771_, 1);
v_isSharedCheck_802_ = !lean_is_exclusive(v_x_771_);
if (v_isSharedCheck_802_ == 0)
{
v___x_778_ = v_x_771_;
v_isShared_779_ = v_isSharedCheck_802_;
goto v_resetjp_777_;
}
else
{
lean_inc(v_vs_776_);
lean_inc(v_ks_775_);
lean_dec(v_x_771_);
v___x_778_ = lean_box(0);
v_isShared_779_ = v_isSharedCheck_802_;
goto v_resetjp_777_;
}
v_resetjp_777_:
{
lean_object* v___x_780_; uint8_t v___x_781_; 
v___x_780_ = lean_array_get_size(v_ks_775_);
v___x_781_ = lean_nat_dec_lt(v_x_772_, v___x_780_);
if (v___x_781_ == 0)
{
lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v___x_785_; 
lean_dec(v_x_772_);
v___x_782_ = lean_array_push(v_ks_775_, v_x_773_);
v___x_783_ = lean_array_push(v_vs_776_, v_x_774_);
if (v_isShared_779_ == 0)
{
lean_ctor_set(v___x_778_, 1, v___x_783_);
lean_ctor_set(v___x_778_, 0, v___x_782_);
v___x_785_ = v___x_778_;
goto v_reusejp_784_;
}
else
{
lean_object* v_reuseFailAlloc_786_; 
v_reuseFailAlloc_786_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_786_, 0, v___x_782_);
lean_ctor_set(v_reuseFailAlloc_786_, 1, v___x_783_);
v___x_785_ = v_reuseFailAlloc_786_;
goto v_reusejp_784_;
}
v_reusejp_784_:
{
return v___x_785_;
}
}
else
{
lean_object* v_k_x27_787_; size_t v___x_788_; size_t v___x_789_; uint8_t v___x_790_; 
v_k_x27_787_ = lean_array_fget_borrowed(v_ks_775_, v_x_772_);
v___x_788_ = lean_ptr_addr(v_x_773_);
v___x_789_ = lean_ptr_addr(v_k_x27_787_);
v___x_790_ = lean_usize_dec_eq(v___x_788_, v___x_789_);
if (v___x_790_ == 0)
{
lean_object* v___x_792_; 
if (v_isShared_779_ == 0)
{
v___x_792_ = v___x_778_;
goto v_reusejp_791_;
}
else
{
lean_object* v_reuseFailAlloc_796_; 
v_reuseFailAlloc_796_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_796_, 0, v_ks_775_);
lean_ctor_set(v_reuseFailAlloc_796_, 1, v_vs_776_);
v___x_792_ = v_reuseFailAlloc_796_;
goto v_reusejp_791_;
}
v_reusejp_791_:
{
lean_object* v___x_793_; lean_object* v___x_794_; 
v___x_793_ = lean_unsigned_to_nat(1u);
v___x_794_ = lean_nat_add(v_x_772_, v___x_793_);
lean_dec(v_x_772_);
v_x_771_ = v___x_792_;
v_x_772_ = v___x_794_;
goto _start;
}
}
else
{
lean_object* v___x_797_; lean_object* v___x_798_; lean_object* v___x_800_; 
v___x_797_ = lean_array_fset(v_ks_775_, v_x_772_, v_x_773_);
v___x_798_ = lean_array_fset(v_vs_776_, v_x_772_, v_x_774_);
lean_dec(v_x_772_);
if (v_isShared_779_ == 0)
{
lean_ctor_set(v___x_778_, 1, v___x_798_);
lean_ctor_set(v___x_778_, 0, v___x_797_);
v___x_800_ = v___x_778_;
goto v_reusejp_799_;
}
else
{
lean_object* v_reuseFailAlloc_801_; 
v_reuseFailAlloc_801_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_801_, 0, v___x_797_);
lean_ctor_set(v_reuseFailAlloc_801_, 1, v___x_798_);
v___x_800_ = v_reuseFailAlloc_801_;
goto v_reusejp_799_;
}
v_reusejp_799_:
{
return v___x_800_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__1_spec__2_spec__4___redArg(lean_object* v_n_803_, lean_object* v_k_804_, lean_object* v_v_805_){
_start:
{
lean_object* v___x_806_; lean_object* v___x_807_; 
v___x_806_ = lean_unsigned_to_nat(0u);
v___x_807_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__1_spec__2_spec__4_spec__7___redArg(v_n_803_, v___x_806_, v_k_804_, v_v_805_);
return v___x_807_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__1_spec__2___redArg(lean_object* v_x_808_, size_t v_x_809_, size_t v_x_810_, lean_object* v_x_811_, lean_object* v_x_812_){
_start:
{
if (lean_ptr_tag(v_x_808_) == 0)
{
lean_object* v_es_813_; size_t v___x_814_; size_t v___x_815_; lean_object* v_j_816_; lean_object* v___x_817_; uint8_t v___x_818_; 
v_es_813_ = lean_ctor_get(v_x_808_, 0);
v___x_814_ = ((size_t)31ULL);
v___x_815_ = lean_usize_land(v_x_809_, v___x_814_);
v_j_816_ = lean_usize_to_nat(v___x_815_);
v___x_817_ = lean_array_get_size(v_es_813_);
v___x_818_ = lean_nat_dec_lt(v_j_816_, v___x_817_);
if (v___x_818_ == 0)
{
lean_dec(v_j_816_);
lean_dec(v_x_812_);
lean_dec_ref(v_x_811_);
return v_x_808_;
}
else
{
lean_object* v___x_820_; uint8_t v_isShared_821_; uint8_t v_isSharedCheck_860_; 
lean_inc_ref(v_es_813_);
v_isSharedCheck_860_ = !lean_is_exclusive(v_x_808_);
if (v_isSharedCheck_860_ == 0)
{
lean_object* v_unused_861_; 
v_unused_861_ = lean_ctor_get(v_x_808_, 0);
lean_dec(v_unused_861_);
v___x_820_ = v_x_808_;
v_isShared_821_ = v_isSharedCheck_860_;
goto v_resetjp_819_;
}
else
{
lean_dec(v_x_808_);
v___x_820_ = lean_box(0);
v_isShared_821_ = v_isSharedCheck_860_;
goto v_resetjp_819_;
}
v_resetjp_819_:
{
lean_object* v_xs_822_; lean_object* v_v_823_; lean_object* v___x_824_; lean_object* v_xs_x27_825_; lean_object* v___y_827_; 
v_xs_822_ = lean_ensure_exclusive_array(v_es_813_);
v_v_823_ = lean_array_fget_borrowed(v_xs_822_, v_j_816_);
v___x_824_ = lean_box(0);
v_xs_x27_825_ = lean_array_fset_exclusive_no_dec(v_xs_822_, v_j_816_, v___x_824_);
switch(lean_obj_tag(v_v_823_))
{
case 0:
{
lean_object* v_key_832_; lean_object* v_val_833_; lean_object* v___x_835_; uint8_t v_isShared_836_; uint8_t v_isSharedCheck_845_; 
v_key_832_ = lean_ctor_get(v_v_823_, 0);
v_val_833_ = lean_ctor_get(v_v_823_, 1);
v_isSharedCheck_845_ = !lean_is_exclusive(v_v_823_);
if (v_isSharedCheck_845_ == 0)
{
v___x_835_ = v_v_823_;
v_isShared_836_ = v_isSharedCheck_845_;
goto v_resetjp_834_;
}
else
{
lean_inc(v_val_833_);
lean_inc(v_key_832_);
lean_dec(v_v_823_);
v___x_835_ = lean_box(0);
v_isShared_836_ = v_isSharedCheck_845_;
goto v_resetjp_834_;
}
v_resetjp_834_:
{
size_t v___x_837_; size_t v___x_838_; uint8_t v___x_839_; 
v___x_837_ = lean_ptr_addr(v_x_811_);
v___x_838_ = lean_ptr_addr(v_key_832_);
v___x_839_ = lean_usize_dec_eq(v___x_837_, v___x_838_);
if (v___x_839_ == 0)
{
lean_object* v___x_840_; lean_object* v___x_841_; 
lean_del_object(v___x_835_);
v___x_840_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_832_, v_val_833_, v_x_811_, v_x_812_);
v___x_841_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_841_, 0, v___x_840_);
v___y_827_ = v___x_841_;
goto v___jp_826_;
}
else
{
lean_object* v___x_843_; 
lean_dec(v_val_833_);
lean_dec(v_key_832_);
if (v_isShared_836_ == 0)
{
lean_ctor_set(v___x_835_, 1, v_x_812_);
lean_ctor_set(v___x_835_, 0, v_x_811_);
v___x_843_ = v___x_835_;
goto v_reusejp_842_;
}
else
{
lean_object* v_reuseFailAlloc_844_; 
v_reuseFailAlloc_844_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_844_, 0, v_x_811_);
lean_ctor_set(v_reuseFailAlloc_844_, 1, v_x_812_);
v___x_843_ = v_reuseFailAlloc_844_;
goto v_reusejp_842_;
}
v_reusejp_842_:
{
v___y_827_ = v___x_843_;
goto v___jp_826_;
}
}
}
}
case 1:
{
lean_object* v_node_846_; lean_object* v___x_848_; uint8_t v_isShared_849_; uint8_t v_isSharedCheck_858_; 
v_node_846_ = lean_ctor_get(v_v_823_, 0);
v_isSharedCheck_858_ = !lean_is_exclusive(v_v_823_);
if (v_isSharedCheck_858_ == 0)
{
v___x_848_ = v_v_823_;
v_isShared_849_ = v_isSharedCheck_858_;
goto v_resetjp_847_;
}
else
{
lean_inc(v_node_846_);
lean_dec(v_v_823_);
v___x_848_ = lean_box(0);
v_isShared_849_ = v_isSharedCheck_858_;
goto v_resetjp_847_;
}
v_resetjp_847_:
{
size_t v___x_850_; size_t v___x_851_; size_t v___x_852_; size_t v___x_853_; lean_object* v___x_854_; lean_object* v___x_856_; 
v___x_850_ = ((size_t)5ULL);
v___x_851_ = lean_usize_shift_right(v_x_809_, v___x_850_);
v___x_852_ = ((size_t)1ULL);
v___x_853_ = lean_usize_add(v_x_810_, v___x_852_);
v___x_854_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__1_spec__2___redArg(v_node_846_, v___x_851_, v___x_853_, v_x_811_, v_x_812_);
if (v_isShared_849_ == 0)
{
lean_ctor_set(v___x_848_, 0, v___x_854_);
v___x_856_ = v___x_848_;
goto v_reusejp_855_;
}
else
{
lean_object* v_reuseFailAlloc_857_; 
v_reuseFailAlloc_857_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_857_, 0, v___x_854_);
v___x_856_ = v_reuseFailAlloc_857_;
goto v_reusejp_855_;
}
v_reusejp_855_:
{
v___y_827_ = v___x_856_;
goto v___jp_826_;
}
}
}
case 2:
{
lean_object* v___x_859_; 
v___x_859_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_859_, 0, v_x_811_);
lean_ctor_set(v___x_859_, 1, v_x_812_);
v___y_827_ = v___x_859_;
goto v___jp_826_;
}
default: LEAN_UNREACHABLE();
}
v___jp_826_:
{
lean_object* v___x_828_; lean_object* v___x_830_; 
v___x_828_ = lean_array_fset(v_xs_x27_825_, v_j_816_, v___y_827_);
lean_dec(v_j_816_);
if (v_isShared_821_ == 0)
{
lean_ctor_set(v___x_820_, 0, v___x_828_);
v___x_830_ = v___x_820_;
goto v_reusejp_829_;
}
else
{
lean_object* v_reuseFailAlloc_831_; 
v_reuseFailAlloc_831_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_831_, 0, v___x_828_);
v___x_830_ = v_reuseFailAlloc_831_;
goto v_reusejp_829_;
}
v_reusejp_829_:
{
return v___x_830_;
}
}
}
}
}
else
{
lean_object* v_ks_862_; lean_object* v_vs_863_; lean_object* v___x_865_; uint8_t v_isShared_866_; uint8_t v_isSharedCheck_881_; 
v_ks_862_ = lean_ctor_get(v_x_808_, 0);
v_vs_863_ = lean_ctor_get(v_x_808_, 1);
v_isSharedCheck_881_ = !lean_is_exclusive(v_x_808_);
if (v_isSharedCheck_881_ == 0)
{
v___x_865_ = v_x_808_;
v_isShared_866_ = v_isSharedCheck_881_;
goto v_resetjp_864_;
}
else
{
lean_inc(v_vs_863_);
lean_inc(v_ks_862_);
lean_dec(v_x_808_);
v___x_865_ = lean_box(0);
v_isShared_866_ = v_isSharedCheck_881_;
goto v_resetjp_864_;
}
v_resetjp_864_:
{
lean_object* v___x_868_; 
if (v_isShared_866_ == 0)
{
v___x_868_ = v___x_865_;
goto v_reusejp_867_;
}
else
{
lean_object* v_reuseFailAlloc_880_; 
v_reuseFailAlloc_880_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_880_, 0, v_ks_862_);
lean_ctor_set(v_reuseFailAlloc_880_, 1, v_vs_863_);
v___x_868_ = v_reuseFailAlloc_880_;
goto v_reusejp_867_;
}
v_reusejp_867_:
{
lean_object* v_newNode_869_; size_t v___x_870_; uint8_t v___x_871_; 
v_newNode_869_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__1_spec__2_spec__4___redArg(v___x_868_, v_x_811_, v_x_812_);
v___x_870_ = ((size_t)7ULL);
v___x_871_ = lean_usize_dec_le(v___x_870_, v_x_810_);
if (v___x_871_ == 0)
{
lean_object* v___x_872_; lean_object* v___x_873_; uint8_t v___x_874_; 
v___x_872_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_869_);
v___x_873_ = lean_unsigned_to_nat(4u);
v___x_874_ = lean_nat_dec_lt(v___x_872_, v___x_873_);
lean_dec(v___x_872_);
if (v___x_874_ == 0)
{
lean_object* v_ks_875_; lean_object* v_vs_876_; lean_object* v___x_877_; lean_object* v___x_878_; lean_object* v___x_879_; 
v_ks_875_ = lean_ctor_get(v_newNode_869_, 0);
lean_inc_ref(v_ks_875_);
v_vs_876_ = lean_ctor_get(v_newNode_869_, 1);
lean_inc_ref(v_vs_876_);
lean_dec_ref(v_newNode_869_);
v___x_877_ = lean_unsigned_to_nat(0u);
v___x_878_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_registerNonlinearOcc_spec__0_spec__0___redArg___closed__0);
v___x_879_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__1_spec__2_spec__5___redArg(v_x_810_, v_ks_875_, v_vs_876_, v___x_877_, v___x_878_);
lean_dec_ref(v_vs_876_);
lean_dec_ref(v_ks_875_);
return v___x_879_;
}
else
{
return v_newNode_869_;
}
}
else
{
return v_newNode_869_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__1_spec__2_spec__5___redArg(size_t v_depth_882_, lean_object* v_keys_883_, lean_object* v_vals_884_, lean_object* v_i_885_, lean_object* v_entries_886_){
_start:
{
lean_object* v___x_887_; uint8_t v___x_888_; 
v___x_887_ = lean_array_get_size(v_keys_883_);
v___x_888_ = lean_nat_dec_lt(v_i_885_, v___x_887_);
if (v___x_888_ == 0)
{
lean_dec(v_i_885_);
return v_entries_886_;
}
else
{
lean_object* v_k_889_; lean_object* v_v_890_; size_t v___x_891_; size_t v___x_892_; size_t v___x_893_; uint64_t v___x_894_; size_t v_h_895_; size_t v___x_896_; lean_object* v___x_897_; size_t v___x_898_; size_t v___x_899_; size_t v___x_900_; size_t v_h_901_; lean_object* v___x_902_; lean_object* v___x_903_; 
v_k_889_ = lean_array_fget_borrowed(v_keys_883_, v_i_885_);
v_v_890_ = lean_array_fget_borrowed(v_vals_884_, v_i_885_);
v___x_891_ = lean_ptr_addr(v_k_889_);
v___x_892_ = ((size_t)3ULL);
v___x_893_ = lean_usize_shift_right(v___x_891_, v___x_892_);
v___x_894_ = lean_usize_to_uint64(v___x_893_);
v_h_895_ = lean_uint64_to_usize(v___x_894_);
v___x_896_ = ((size_t)5ULL);
v___x_897_ = lean_unsigned_to_nat(1u);
v___x_898_ = ((size_t)1ULL);
v___x_899_ = lean_usize_sub(v_depth_882_, v___x_898_);
v___x_900_ = lean_usize_mul(v___x_896_, v___x_899_);
v_h_901_ = lean_usize_shift_right(v_h_895_, v___x_900_);
v___x_902_ = lean_nat_add(v_i_885_, v___x_897_);
lean_dec(v_i_885_);
lean_inc(v_v_890_);
lean_inc(v_k_889_);
v___x_903_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__1_spec__2___redArg(v_entries_886_, v_h_901_, v_depth_882_, v_k_889_, v_v_890_);
v_i_885_ = v___x_902_;
v_entries_886_ = v___x_903_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__1_spec__2_spec__5___redArg___boxed(lean_object* v_depth_905_, lean_object* v_keys_906_, lean_object* v_vals_907_, lean_object* v_i_908_, lean_object* v_entries_909_){
_start:
{
size_t v_depth_boxed_910_; lean_object* v_res_911_; 
v_depth_boxed_910_ = lean_unbox_usize(v_depth_905_);
lean_dec(v_depth_905_);
v_res_911_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__1_spec__2_spec__5___redArg(v_depth_boxed_910_, v_keys_906_, v_vals_907_, v_i_908_, v_entries_909_);
lean_dec_ref(v_vals_907_);
lean_dec_ref(v_keys_906_);
return v_res_911_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__1_spec__2___redArg___boxed(lean_object* v_x_912_, lean_object* v_x_913_, lean_object* v_x_914_, lean_object* v_x_915_, lean_object* v_x_916_){
_start:
{
size_t v_x_23096__boxed_917_; size_t v_x_23097__boxed_918_; lean_object* v_res_919_; 
v_x_23096__boxed_917_ = lean_unbox_usize(v_x_913_);
lean_dec(v_x_913_);
v_x_23097__boxed_918_ = lean_unbox_usize(v_x_914_);
lean_dec(v_x_914_);
v_res_919_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__1_spec__2___redArg(v_x_912_, v_x_23096__boxed_917_, v_x_23097__boxed_918_, v_x_915_, v_x_916_);
return v_res_919_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__1___redArg(lean_object* v_x_920_, lean_object* v_x_921_, lean_object* v_x_922_){
_start:
{
size_t v___x_923_; size_t v___x_924_; size_t v___x_925_; uint64_t v___x_926_; size_t v___x_927_; size_t v___x_928_; lean_object* v___x_929_; 
v___x_923_ = lean_ptr_addr(v_x_921_);
v___x_924_ = ((size_t)3ULL);
v___x_925_ = lean_usize_shift_right(v___x_923_, v___x_924_);
v___x_926_ = lean_usize_to_uint64(v___x_925_);
v___x_927_ = lean_uint64_to_usize(v___x_926_);
v___x_928_ = ((size_t)1ULL);
v___x_929_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__1_spec__2___redArg(v_x_920_, v___x_927_, v___x_928_, v_x_921_, v_x_922_);
return v___x_929_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___lam__0___closed__0(void){
_start:
{
lean_object* v___x_930_; lean_object* v___x_931_; lean_object* v___x_932_; 
v___x_930_ = lean_unsigned_to_nat(32u);
v___x_931_ = lean_mk_empty_array_with_capacity(v___x_930_);
v___x_932_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_932_, 0, v___x_931_);
return v___x_932_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___lam__0___closed__1(void){
_start:
{
size_t v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; 
v___x_933_ = ((size_t)5ULL);
v___x_934_ = lean_unsigned_to_nat(0u);
v___x_935_ = lean_unsigned_to_nat(32u);
v___x_936_ = lean_mk_empty_array_with_capacity(v___x_935_);
v___x_937_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___lam__0___closed__0, &l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___lam__0___closed__0_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___lam__0___closed__0);
v___x_938_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_938_, 0, v___x_937_);
lean_ctor_set(v___x_938_, 1, v___x_936_);
lean_ctor_set(v___x_938_, 2, v___x_934_);
lean_ctor_set(v___x_938_, 3, v___x_934_);
lean_ctor_set_usize(v___x_938_, 4, v___x_933_);
return v___x_938_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___lam__0(lean_object* v_expr_939_, lean_object* v_size_940_, lean_object* v_s_941_){
_start:
{
lean_object* v_vars_942_; lean_object* v_varMap_943_; lean_object* v_varsHistory_944_; lean_object* v_natToIntMap_945_; lean_object* v_natDef_946_; lean_object* v_dvds_947_; lean_object* v_lowers_948_; lean_object* v_uppers_949_; lean_object* v_diseqs_950_; lean_object* v_elimEqs_951_; lean_object* v_active_952_; lean_object* v_elimStack_953_; lean_object* v_occurs_954_; lean_object* v_assignment_955_; lean_object* v_nextCnstrId_956_; uint8_t v_caseSplits_957_; lean_object* v_steps_958_; lean_object* v_penalties_959_; lean_object* v_numReorderRequests_960_; lean_object* v_conflict_x3f_961_; lean_object* v_diseqSplits_962_; lean_object* v_divMod_963_; uint8_t v_usedCommRing_964_; lean_object* v_nonlinearOccs_965_; lean_object* v___x_967_; uint8_t v_isShared_968_; uint8_t v_isSharedCheck_986_; 
v_vars_942_ = lean_ctor_get(v_s_941_, 0);
v_varMap_943_ = lean_ctor_get(v_s_941_, 1);
v_varsHistory_944_ = lean_ctor_get(v_s_941_, 2);
v_natToIntMap_945_ = lean_ctor_get(v_s_941_, 3);
v_natDef_946_ = lean_ctor_get(v_s_941_, 4);
v_dvds_947_ = lean_ctor_get(v_s_941_, 5);
v_lowers_948_ = lean_ctor_get(v_s_941_, 6);
v_uppers_949_ = lean_ctor_get(v_s_941_, 7);
v_diseqs_950_ = lean_ctor_get(v_s_941_, 8);
v_elimEqs_951_ = lean_ctor_get(v_s_941_, 9);
v_active_952_ = lean_ctor_get(v_s_941_, 10);
v_elimStack_953_ = lean_ctor_get(v_s_941_, 11);
v_occurs_954_ = lean_ctor_get(v_s_941_, 12);
v_assignment_955_ = lean_ctor_get(v_s_941_, 13);
v_nextCnstrId_956_ = lean_ctor_get(v_s_941_, 14);
v_caseSplits_957_ = lean_ctor_get_uint8(v_s_941_, sizeof(void*)*22);
v_steps_958_ = lean_ctor_get(v_s_941_, 15);
v_penalties_959_ = lean_ctor_get(v_s_941_, 16);
v_numReorderRequests_960_ = lean_ctor_get(v_s_941_, 17);
v_conflict_x3f_961_ = lean_ctor_get(v_s_941_, 18);
v_diseqSplits_962_ = lean_ctor_get(v_s_941_, 19);
v_divMod_963_ = lean_ctor_get(v_s_941_, 20);
v_usedCommRing_964_ = lean_ctor_get_uint8(v_s_941_, sizeof(void*)*22 + 1);
v_nonlinearOccs_965_ = lean_ctor_get(v_s_941_, 21);
v_isSharedCheck_986_ = !lean_is_exclusive(v_s_941_);
if (v_isSharedCheck_986_ == 0)
{
v___x_967_ = v_s_941_;
v_isShared_968_ = v_isSharedCheck_986_;
goto v_resetjp_966_;
}
else
{
lean_inc(v_nonlinearOccs_965_);
lean_inc(v_divMod_963_);
lean_inc(v_diseqSplits_962_);
lean_inc(v_conflict_x3f_961_);
lean_inc(v_numReorderRequests_960_);
lean_inc(v_penalties_959_);
lean_inc(v_steps_958_);
lean_inc(v_nextCnstrId_956_);
lean_inc(v_assignment_955_);
lean_inc(v_occurs_954_);
lean_inc(v_elimStack_953_);
lean_inc(v_active_952_);
lean_inc(v_elimEqs_951_);
lean_inc(v_diseqs_950_);
lean_inc(v_uppers_949_);
lean_inc(v_lowers_948_);
lean_inc(v_dvds_947_);
lean_inc(v_natDef_946_);
lean_inc(v_natToIntMap_945_);
lean_inc(v_varsHistory_944_);
lean_inc(v_varMap_943_);
lean_inc(v_vars_942_);
lean_dec(v_s_941_);
v___x_967_ = lean_box(0);
v_isShared_968_ = v_isSharedCheck_986_;
goto v_resetjp_966_;
}
v_resetjp_966_:
{
lean_object* v___x_969_; lean_object* v___x_970_; lean_object* v___x_971_; lean_object* v___x_972_; lean_object* v___x_973_; lean_object* v___x_974_; lean_object* v___x_975_; lean_object* v___x_976_; lean_object* v___x_977_; uint8_t v___x_978_; lean_object* v___x_979_; lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v___x_984_; 
lean_inc_ref(v_expr_939_);
v___x_969_ = l_Lean_PersistentArray_push___redArg(v_vars_942_, v_expr_939_);
v___x_970_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__1___redArg(v_varMap_943_, v_expr_939_, v_size_940_);
v___x_971_ = lean_box(0);
v___x_972_ = l_Lean_PersistentArray_push___redArg(v_dvds_947_, v___x_971_);
v___x_973_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___lam__0___closed__1, &l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___lam__0___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___lam__0___closed__1);
v___x_974_ = l_Lean_PersistentArray_push___redArg(v_lowers_948_, v___x_973_);
v___x_975_ = l_Lean_PersistentArray_push___redArg(v_uppers_949_, v___x_973_);
v___x_976_ = l_Lean_PersistentArray_push___redArg(v_diseqs_950_, v___x_973_);
v___x_977_ = l_Lean_PersistentArray_push___redArg(v_elimEqs_951_, v___x_971_);
v___x_978_ = 1;
v___x_979_ = lean_box(v___x_978_);
v___x_980_ = l_Lean_PersistentArray_push___redArg(v_active_952_, v___x_979_);
v___x_981_ = lean_box(1);
v___x_982_ = l_Lean_PersistentArray_push___redArg(v_occurs_954_, v___x_981_);
if (v_isShared_968_ == 0)
{
lean_ctor_set(v___x_967_, 12, v___x_982_);
lean_ctor_set(v___x_967_, 10, v___x_980_);
lean_ctor_set(v___x_967_, 9, v___x_977_);
lean_ctor_set(v___x_967_, 8, v___x_976_);
lean_ctor_set(v___x_967_, 7, v___x_975_);
lean_ctor_set(v___x_967_, 6, v___x_974_);
lean_ctor_set(v___x_967_, 5, v___x_972_);
lean_ctor_set(v___x_967_, 1, v___x_970_);
lean_ctor_set(v___x_967_, 0, v___x_969_);
v___x_984_ = v___x_967_;
goto v_reusejp_983_;
}
else
{
lean_object* v_reuseFailAlloc_985_; 
v_reuseFailAlloc_985_ = lean_alloc_ctor(0, 22, 2);
lean_ctor_set(v_reuseFailAlloc_985_, 0, v___x_969_);
lean_ctor_set(v_reuseFailAlloc_985_, 1, v___x_970_);
lean_ctor_set(v_reuseFailAlloc_985_, 2, v_varsHistory_944_);
lean_ctor_set(v_reuseFailAlloc_985_, 3, v_natToIntMap_945_);
lean_ctor_set(v_reuseFailAlloc_985_, 4, v_natDef_946_);
lean_ctor_set(v_reuseFailAlloc_985_, 5, v___x_972_);
lean_ctor_set(v_reuseFailAlloc_985_, 6, v___x_974_);
lean_ctor_set(v_reuseFailAlloc_985_, 7, v___x_975_);
lean_ctor_set(v_reuseFailAlloc_985_, 8, v___x_976_);
lean_ctor_set(v_reuseFailAlloc_985_, 9, v___x_977_);
lean_ctor_set(v_reuseFailAlloc_985_, 10, v___x_980_);
lean_ctor_set(v_reuseFailAlloc_985_, 11, v_elimStack_953_);
lean_ctor_set(v_reuseFailAlloc_985_, 12, v___x_982_);
lean_ctor_set(v_reuseFailAlloc_985_, 13, v_assignment_955_);
lean_ctor_set(v_reuseFailAlloc_985_, 14, v_nextCnstrId_956_);
lean_ctor_set(v_reuseFailAlloc_985_, 15, v_steps_958_);
lean_ctor_set(v_reuseFailAlloc_985_, 16, v_penalties_959_);
lean_ctor_set(v_reuseFailAlloc_985_, 17, v_numReorderRequests_960_);
lean_ctor_set(v_reuseFailAlloc_985_, 18, v_conflict_x3f_961_);
lean_ctor_set(v_reuseFailAlloc_985_, 19, v_diseqSplits_962_);
lean_ctor_set(v_reuseFailAlloc_985_, 20, v_divMod_963_);
lean_ctor_set(v_reuseFailAlloc_985_, 21, v_nonlinearOccs_965_);
lean_ctor_set_uint8(v_reuseFailAlloc_985_, sizeof(void*)*22, v_caseSplits_957_);
lean_ctor_set_uint8(v_reuseFailAlloc_985_, sizeof(void*)*22 + 1, v_usedCommRing_964_);
v___x_984_ = v_reuseFailAlloc_985_;
goto v_reusejp_983_;
}
v_reusejp_983_:
{
return v___x_984_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_987_, lean_object* v_vals_988_, lean_object* v_k_989_, lean_object* v_miss_990_, size_t v_i_991_){
_start:
{
size_t v___x_992_; uint8_t v___x_993_; 
v___x_992_ = lean_array_size(v_keys_987_);
v___x_993_ = lean_usize_dec_lt(v_i_991_, v___x_992_);
if (v___x_993_ == 0)
{
lean_inc(v_miss_990_);
return v_miss_990_;
}
else
{
lean_object* v_key_994_; size_t v___x_995_; size_t v___x_996_; uint8_t v___x_997_; 
v_key_994_ = lean_array_uget_borrowed(v_keys_987_, v_i_991_);
v___x_995_ = lean_ptr_addr(v_k_989_);
v___x_996_ = lean_ptr_addr(v_key_994_);
v___x_997_ = lean_usize_dec_eq(v___x_995_, v___x_996_);
if (v___x_997_ == 0)
{
size_t v___x_998_; size_t v___x_999_; 
v___x_998_ = ((size_t)1ULL);
v___x_999_ = lean_usize_add(v_i_991_, v___x_998_);
v_i_991_ = v___x_999_;
goto _start;
}
else
{
lean_object* v___x_1001_; lean_object* v___x_1002_; 
v___x_1001_ = lean_array_uget_borrowed(v_vals_988_, v_i_991_);
lean_inc(v___x_1001_);
v___x_1002_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1002_, 0, v___x_1001_);
return v___x_1002_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_1003_, lean_object* v_vals_1004_, lean_object* v_k_1005_, lean_object* v_miss_1006_, lean_object* v_i_1007_){
_start:
{
size_t v_i_boxed_1008_; lean_object* v_res_1009_; 
v_i_boxed_1008_ = lean_unbox_usize(v_i_1007_);
lean_dec(v_i_1007_);
v_res_1009_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__0_spec__0_spec__1___redArg(v_keys_1003_, v_vals_1004_, v_k_1005_, v_miss_1006_, v_i_boxed_1008_);
lean_dec(v_miss_1006_);
lean_dec_ref(v_k_1005_);
lean_dec_ref(v_vals_1004_);
lean_dec_ref(v_keys_1003_);
return v_res_1009_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__0_spec__0___redArg(lean_object* v_x_1010_, size_t v_x_1011_, lean_object* v_x_1012_){
_start:
{
if (lean_ptr_tag(v_x_1010_) == 0)
{
lean_object* v_es_1013_; lean_object* v___x_1014_; size_t v___x_1015_; size_t v___x_1016_; lean_object* v_j_1017_; lean_object* v___x_1018_; 
v_es_1013_ = lean_ctor_get(v_x_1010_, 0);
v___x_1014_ = lean_box(2);
v___x_1015_ = ((size_t)31ULL);
v___x_1016_ = lean_usize_land(v_x_1011_, v___x_1015_);
v_j_1017_ = lean_usize_to_nat(v___x_1016_);
v___x_1018_ = lean_array_get_borrowed(v___x_1014_, v_es_1013_, v_j_1017_);
lean_dec(v_j_1017_);
switch(lean_obj_tag(v___x_1018_))
{
case 0:
{
lean_object* v_key_1019_; lean_object* v_val_1020_; size_t v___x_1021_; size_t v___x_1022_; uint8_t v___x_1023_; 
v_key_1019_ = lean_ctor_get(v___x_1018_, 0);
v_val_1020_ = lean_ctor_get(v___x_1018_, 1);
v___x_1021_ = lean_ptr_addr(v_x_1012_);
v___x_1022_ = lean_ptr_addr(v_key_1019_);
v___x_1023_ = lean_usize_dec_eq(v___x_1021_, v___x_1022_);
if (v___x_1023_ == 0)
{
lean_object* v___x_1024_; 
v___x_1024_ = lean_box(0);
return v___x_1024_;
}
else
{
lean_object* v___x_1025_; 
lean_inc(v_val_1020_);
v___x_1025_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1025_, 0, v_val_1020_);
return v___x_1025_;
}
}
case 1:
{
lean_object* v_node_1026_; size_t v___x_1027_; size_t v___x_1028_; 
v_node_1026_ = lean_ctor_get(v___x_1018_, 0);
v___x_1027_ = ((size_t)5ULL);
v___x_1028_ = lean_usize_shift_right(v_x_1011_, v___x_1027_);
v_x_1010_ = v_node_1026_;
v_x_1011_ = v___x_1028_;
goto _start;
}
case 2:
{
lean_object* v___x_1030_; 
v___x_1030_ = lean_box(0);
return v___x_1030_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_1031_; lean_object* v_vs_1032_; lean_object* v___x_1033_; size_t v_i_1034_; lean_object* v___x_1035_; 
v_ks_1031_ = lean_ctor_get(v_x_1010_, 0);
v_vs_1032_ = lean_ctor_get(v_x_1010_, 1);
v___x_1033_ = lean_box(0);
v_i_1034_ = ((size_t)0ULL);
v___x_1035_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__0_spec__0_spec__1___redArg(v_ks_1031_, v_vs_1032_, v_x_1012_, v___x_1033_, v_i_1034_);
return v___x_1035_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__0_spec__0___redArg___boxed(lean_object* v_x_1036_, lean_object* v_x_1037_, lean_object* v_x_1038_){
_start:
{
size_t v_x_23367__boxed_1039_; lean_object* v_res_1040_; 
v_x_23367__boxed_1039_ = lean_unbox_usize(v_x_1037_);
lean_dec(v_x_1037_);
v_res_1040_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__0_spec__0___redArg(v_x_1036_, v_x_23367__boxed_1039_, v_x_1038_);
lean_dec_ref(v_x_1038_);
lean_dec_ref(v_x_1036_);
return v_res_1040_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__0___redArg(lean_object* v_x_1041_, lean_object* v_x_1042_){
_start:
{
size_t v___x_1043_; size_t v___x_1044_; size_t v___x_1045_; uint64_t v___x_1046_; size_t v___x_1047_; lean_object* v___x_1048_; 
v___x_1043_ = lean_ptr_addr(v_x_1042_);
v___x_1044_ = ((size_t)3ULL);
v___x_1045_ = lean_usize_shift_right(v___x_1043_, v___x_1044_);
v___x_1046_ = lean_usize_to_uint64(v___x_1045_);
v___x_1047_ = lean_uint64_to_usize(v___x_1046_);
v___x_1048_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__0_spec__0___redArg(v_x_1041_, v___x_1047_, v_x_1042_);
return v___x_1048_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__0___redArg___boxed(lean_object* v_x_1049_, lean_object* v_x_1050_){
_start:
{
lean_object* v_res_1051_; 
v_res_1051_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__0___redArg(v_x_1049_, v_x_1050_);
lean_dec_ref(v_x_1050_);
lean_dec_ref(v_x_1049_);
return v_res_1051_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__2_spec__4(lean_object* v_msgData_1052_, lean_object* v___y_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_, lean_object* v___y_1056_){
_start:
{
lean_object* v___x_1058_; lean_object* v_env_1059_; uint8_t v___x_1060_; lean_object* v_env_1061_; lean_object* v___x_1062_; lean_object* v_toCold_1063_; lean_object* v_mctx_1064_; lean_object* v_lctx_1065_; lean_object* v_options_1066_; lean_object* v___x_1067_; lean_object* v___x_1068_; uint8_t v_tag_1069_; 
v___x_1058_ = lean_st_ref_get(v___y_1056_);
v_env_1059_ = lean_ctor_get(v___x_1058_, 0);
lean_inc_ref(v_env_1059_);
lean_dec(v___x_1058_);
v___x_1060_ = 0;
v_env_1061_ = l_Lean_Environment_setRecordingDeps(v_env_1059_, v___x_1060_);
v___x_1062_ = lean_st_ref_get(v___y_1054_);
v_toCold_1063_ = lean_ctor_get(v___y_1055_, 0);
v_mctx_1064_ = lean_ctor_get(v___x_1062_, 0);
lean_inc_ref(v_mctx_1064_);
lean_dec(v___x_1062_);
v_lctx_1065_ = lean_ctor_get(v___y_1053_, 2);
v_options_1066_ = lean_ctor_get(v_toCold_1063_, 2);
lean_inc_ref(v_options_1066_);
lean_inc_ref(v_lctx_1065_);
v___x_1067_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1067_, 0, v_env_1061_);
lean_ctor_set(v___x_1067_, 1, v_mctx_1064_);
lean_ctor_set(v___x_1067_, 2, v_lctx_1065_);
lean_ctor_set(v___x_1067_, 3, v_options_1066_);
v___x_1068_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1068_, 0, v___x_1067_);
lean_ctor_set(v___x_1068_, 1, v_msgData_1052_);
v_tag_1069_ = 0;
struct lean_results_1 _res = {v___x_1068_, v_tag_1069_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__2_spec__4___boxed(lean_object* v_msgData_1070_, lean_object* v___y_1071_, lean_object* v___y_1072_, lean_object* v___y_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_){
_start:
{
lean_object* v_res_1076_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__2_spec__4(v_msgData_1070_, v___y_1071_, v___y_1072_, v___y_1073_, v___y_1074_);
v_res_1076_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1076_, 0, _res.v0);
}
lean_dec(v___y_1074_);
lean_dec_ref(v___y_1073_);
lean_dec(v___y_1072_);
lean_dec_ref(v___y_1071_);
return v_res_1076_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__2___redArg(lean_object* v_cls_1080_, lean_object* v_msg_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_){
_start:
{
lean_object* v_ref_1087_; lean_object* v___y_1088_; uint8_t v___y_1089_; lean_object* v___x_1090_; lean_object* v_traceState_1091_; lean_object* v_env_1092_; lean_object* v_nextMacroScope_1093_; lean_object* v_ngen_1094_; lean_object* v_auxDeclNGen_1095_; lean_object* v_cache_1096_; lean_object* v_recordedDeps_1097_; lean_object* v_messages_1098_; lean_object* v_infoState_1099_; lean_object* v_snapshotTasks_1100_; lean_object* v___x_1102_; uint8_t v_isShared_1103_; uint8_t v_isSharedCheck_1128_; 
v_ref_1087_ = lean_ctor_get(v___y_1084_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__2_spec__4(v_msg_1081_, v___y_1082_, v___y_1083_, v___y_1084_, v___y_1085_);
v___y_1088_ = _res.v0;
v___y_1089_ = _res.v1;
}
v___x_1090_ = lean_st_ref_take(v___y_1085_);
v_traceState_1091_ = lean_ctor_get(v___x_1090_, 4);
v_env_1092_ = lean_ctor_get(v___x_1090_, 0);
v_nextMacroScope_1093_ = lean_ctor_get(v___x_1090_, 1);
v_ngen_1094_ = lean_ctor_get(v___x_1090_, 2);
v_auxDeclNGen_1095_ = lean_ctor_get(v___x_1090_, 3);
v_cache_1096_ = lean_ctor_get(v___x_1090_, 5);
v_recordedDeps_1097_ = lean_ctor_get(v___x_1090_, 6);
v_messages_1098_ = lean_ctor_get(v___x_1090_, 7);
v_infoState_1099_ = lean_ctor_get(v___x_1090_, 8);
v_snapshotTasks_1100_ = lean_ctor_get(v___x_1090_, 9);
v_isSharedCheck_1128_ = !lean_is_exclusive(v___x_1090_);
if (v_isSharedCheck_1128_ == 0)
{
v___x_1102_ = v___x_1090_;
v_isShared_1103_ = v_isSharedCheck_1128_;
goto v_resetjp_1101_;
}
else
{
lean_inc(v_snapshotTasks_1100_);
lean_inc(v_infoState_1099_);
lean_inc(v_messages_1098_);
lean_inc(v_recordedDeps_1097_);
lean_inc(v_cache_1096_);
lean_inc(v_traceState_1091_);
lean_inc(v_auxDeclNGen_1095_);
lean_inc(v_ngen_1094_);
lean_inc(v_nextMacroScope_1093_);
lean_inc(v_env_1092_);
lean_dec(v___x_1090_);
v___x_1102_ = lean_box(0);
v_isShared_1103_ = v_isSharedCheck_1128_;
goto v_resetjp_1101_;
}
v_resetjp_1101_:
{
uint64_t v_tid_1104_; lean_object* v_traces_1105_; lean_object* v___x_1107_; uint8_t v_isShared_1108_; uint8_t v_isSharedCheck_1127_; 
v_tid_1104_ = lean_ctor_get_uint64(v_traceState_1091_, sizeof(void*)*1);
v_traces_1105_ = lean_ctor_get(v_traceState_1091_, 0);
v_isSharedCheck_1127_ = !lean_is_exclusive(v_traceState_1091_);
if (v_isSharedCheck_1127_ == 0)
{
v___x_1107_ = v_traceState_1091_;
v_isShared_1108_ = v_isSharedCheck_1127_;
goto v_resetjp_1106_;
}
else
{
lean_inc(v_traces_1105_);
lean_dec(v_traceState_1091_);
v___x_1107_ = lean_box(0);
v_isShared_1108_ = v_isSharedCheck_1127_;
goto v_resetjp_1106_;
}
v_resetjp_1106_:
{
lean_object* v___x_1109_; lean_object* v___x_1110_; double v___x_1111_; uint8_t v___x_1112_; lean_object* v___x_1113_; lean_object* v___x_1114_; lean_object* v___x_1115_; lean_object* v___x_1116_; lean_object* v___x_1117_; lean_object* v___x_1118_; lean_object* v___x_1120_; 
v___x_1109_ = lean_box(0);
v___x_1110_ = lean_box(0);
v___x_1111_ = lean_float_of_bits(0ULL);
v___x_1112_ = 0;
v___x_1113_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__2___redArg___closed__0));
v___x_1114_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1114_, 0, v_cls_1080_);
lean_ctor_set(v___x_1114_, 1, v___x_1110_);
lean_ctor_set(v___x_1114_, 2, v___x_1113_);
lean_ctor_set_float(v___x_1114_, sizeof(void*)*3, v___x_1111_);
lean_ctor_set_float(v___x_1114_, sizeof(void*)*3 + 8, v___x_1111_);
lean_ctor_set_uint8(v___x_1114_, sizeof(void*)*3 + 16, v___x_1112_);
v___x_1115_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__2___redArg___closed__1));
v___x_1116_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1116_, 0, v___x_1114_);
lean_ctor_set(v___x_1116_, 1, v___y_1088_);
lean_ctor_set(v___x_1116_, 2, v___x_1115_);
lean_inc(v_ref_1087_);
v___x_1117_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1117_, 0, v_ref_1087_);
lean_ctor_set(v___x_1117_, 1, v___x_1116_);
v___x_1118_ = l_Lean_PersistentArray_push___redArg(v_traces_1105_, v___x_1117_);
if (v_isShared_1108_ == 0)
{
lean_ctor_set(v___x_1107_, 0, v___x_1118_);
v___x_1120_ = v___x_1107_;
goto v_reusejp_1119_;
}
else
{
lean_object* v_reuseFailAlloc_1126_; 
v_reuseFailAlloc_1126_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1126_, 0, v___x_1118_);
lean_ctor_set_uint64(v_reuseFailAlloc_1126_, sizeof(void*)*1, v_tid_1104_);
v___x_1120_ = v_reuseFailAlloc_1126_;
goto v_reusejp_1119_;
}
v_reusejp_1119_:
{
lean_object* v___x_1122_; 
if (v_isShared_1103_ == 0)
{
lean_ctor_set(v___x_1102_, 4, v___x_1120_);
v___x_1122_ = v___x_1102_;
goto v_reusejp_1121_;
}
else
{
lean_object* v_reuseFailAlloc_1125_; 
v_reuseFailAlloc_1125_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1125_, 0, v_env_1092_);
lean_ctor_set(v_reuseFailAlloc_1125_, 1, v_nextMacroScope_1093_);
lean_ctor_set(v_reuseFailAlloc_1125_, 2, v_ngen_1094_);
lean_ctor_set(v_reuseFailAlloc_1125_, 3, v_auxDeclNGen_1095_);
lean_ctor_set(v_reuseFailAlloc_1125_, 4, v___x_1120_);
lean_ctor_set(v_reuseFailAlloc_1125_, 5, v_cache_1096_);
lean_ctor_set(v_reuseFailAlloc_1125_, 6, v_recordedDeps_1097_);
lean_ctor_set(v_reuseFailAlloc_1125_, 7, v_messages_1098_);
lean_ctor_set(v_reuseFailAlloc_1125_, 8, v_infoState_1099_);
lean_ctor_set(v_reuseFailAlloc_1125_, 9, v_snapshotTasks_1100_);
v___x_1122_ = v_reuseFailAlloc_1125_;
goto v_reusejp_1121_;
}
v_reusejp_1121_:
{
lean_object* v___x_1123_; uint8_t v_tag_1124_; 
v___x_1123_ = lean_st_ref_put(v___y_1085_, v___x_1122_);
v_tag_1124_ = 0;
struct lean_results_1 _res = {v___x_1109_, v_tag_1124_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__2___redArg___boxed(lean_object* v_cls_1129_, lean_object* v_msg_1130_, lean_object* v___y_1131_, lean_object* v___y_1132_, lean_object* v___y_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_){
_start:
{
lean_object* v_res_1136_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__2___redArg(v_cls_1129_, v_msg_1130_, v___y_1131_, v___y_1132_, v___y_1133_, v___y_1134_);
v_res_1136_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1136_, 0, _res.v0);
}
lean_dec(v___y_1134_);
lean_dec_ref(v___y_1133_);
lean_dec(v___y_1132_);
lean_dec_ref(v___y_1131_);
return v_res_1136_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__7(void){
_start:
{
lean_object* v___x_1149_; lean_object* v___x_1150_; lean_object* v___x_1151_; 
v___x_1149_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__4));
v___x_1150_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__6));
v___x_1151_ = l_Lean_Name_append(v___x_1150_, v___x_1149_);
return v___x_1151_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__9(void){
_start:
{
lean_object* v___x_1153_; lean_object* v___x_1154_; 
v___x_1153_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__8));
v___x_1154_ = l_Lean_stringToMessageData(v___x_1153_);
return v___x_1154_;
}
}
LEAN_EXPORT lean_object* lean_grind_cutsat_mk_var(lean_object* v_expr_1155_, lean_object* v_a_1156_, lean_object* v_a_1157_, lean_object* v_a_1158_, lean_object* v_a_1159_, lean_object* v_a_1160_, lean_object* v_a_1161_, lean_object* v_a_1162_, lean_object* v_a_1163_, lean_object* v_a_1164_, lean_object* v_a_1165_){
_start:
{
uint8_t v___x_1167_; lean_object* v___y_1168_; uint8_t v___y_1169_; 
v___x_1167_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v_a_1156_, v_a_1164_);
v___y_1168_ = _res.v0;
v___y_1169_ = _res.v1;
}
if (v___y_1169_ == 0)
{
lean_object* v_varMap_1170_; lean_object* v___x_1171_; 
v_varMap_1170_ = lean_ctor_get(v___y_1168_, 1);
lean_inc_ref(v_varMap_1170_);
lean_dec(v___y_1168_);
v___x_1171_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__0___redArg(v_varMap_1170_, v_expr_1155_);
lean_dec_ref(v_varMap_1170_);
if (lean_obj_tag(v___x_1171_) == 1)
{
lean_object* v_val_1172_; lean_object* v___x_1174_; uint8_t v_isShared_1175_; uint8_t v_isSharedCheck_1212_; 
lean_dec_ref(v_expr_1155_);
v_val_1172_ = lean_ctor_get(v___x_1171_, 0);
v_isSharedCheck_1212_ = !lean_is_exclusive(v___x_1171_);
if (v_isSharedCheck_1212_ == 0)
{
v___x_1174_ = v___x_1171_;
v_isShared_1175_ = v_isSharedCheck_1212_;
goto v_resetjp_1173_;
}
else
{
lean_inc(v_val_1172_);
lean_dec(v___x_1171_);
v___x_1174_ = lean_box(0);
v_isShared_1175_ = v_isSharedCheck_1212_;
goto v_resetjp_1173_;
}
v_resetjp_1173_:
{
lean_object* v___y_1176_; uint8_t v___y_1177_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v_a_1156_, v_a_1164_);
v___y_1176_ = _res.v0;
v___y_1177_ = _res.v1;
}
if (v___y_1177_ == 0)
{
uint8_t v___y_1179_; lean_object* v_active_1200_; lean_object* v_size_1201_; uint8_t v___x_1202_; 
v_active_1200_ = lean_ctor_get(v___y_1176_, 10);
lean_inc_ref(v_active_1200_);
lean_dec(v___y_1176_);
v_size_1201_ = lean_ctor_get(v_active_1200_, 2);
v___x_1202_ = lean_nat_dec_lt(v_val_1172_, v_size_1201_);
if (v___x_1202_ == 0)
{
lean_object* v___x_1203_; lean_object* v___x_1204_; uint8_t v___x_1205_; 
lean_dec_ref(v_active_1200_);
v___x_1203_ = lean_box(v___x_1167_);
v___x_1204_ = l_outOfBounds___redArg(v___x_1203_);
lean_dec(v___x_1203_);
v___x_1205_ = lean_unbox(v___x_1204_);
lean_dec(v___x_1204_);
v___y_1179_ = v___x_1205_;
goto v___jp_1178_;
}
else
{
lean_object* v___x_1206_; lean_object* v___x_1207_; uint8_t v___x_1208_; 
v___x_1206_ = lean_box(v___x_1167_);
v___x_1207_ = l_Lean_PersistentArray_get_x21___redArg(v___x_1206_, v_active_1200_, v_val_1172_);
lean_dec_ref(v_active_1200_);
lean_dec(v___x_1206_);
v___x_1208_ = lean_unbox(v___x_1207_);
lean_dec(v___x_1207_);
v___y_1179_ = v___x_1208_;
goto v___jp_1178_;
}
v___jp_1178_:
{
if (v___y_1179_ == 0)
{
lean_object* v___x_1180_; 
lean_del_object(v___x_1174_);
lean_inc(v_val_1172_);
v___x_1180_ = lean_grind_cutsat_reactivate_var(v_val_1172_, v_a_1156_, v_a_1157_, v_a_1158_, v_a_1159_, v_a_1160_, v_a_1161_, v_a_1162_, v_a_1163_, v_a_1164_, v_a_1165_);
if (lean_ptr_tag(v___x_1180_) == 0)
{
lean_object* v___x_1182_; uint8_t v_isShared_1183_; uint8_t v_isSharedCheck_1187_; 
v_isSharedCheck_1187_ = !lean_is_exclusive(v___x_1180_);
if (v_isSharedCheck_1187_ == 0)
{
lean_object* v_unused_1188_; 
v_unused_1188_ = lean_ctor_get(v___x_1180_, 0);
lean_dec(v_unused_1188_);
v___x_1182_ = v___x_1180_;
v_isShared_1183_ = v_isSharedCheck_1187_;
goto v_resetjp_1181_;
}
else
{
lean_dec(v___x_1180_);
v___x_1182_ = lean_box(0);
v_isShared_1183_ = v_isSharedCheck_1187_;
goto v_resetjp_1181_;
}
v_resetjp_1181_:
{
lean_object* v___x_1185_; 
if (v_isShared_1183_ == 0)
{
lean_ctor_set(v___x_1182_, 0, v_val_1172_);
v___x_1185_ = v___x_1182_;
goto v_reusejp_1184_;
}
else
{
lean_object* v_reuseFailAlloc_1186_; 
v_reuseFailAlloc_1186_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1186_, 0, v_val_1172_);
v___x_1185_ = v_reuseFailAlloc_1186_;
goto v_reusejp_1184_;
}
v_reusejp_1184_:
{
return v___x_1185_;
}
}
}
else
{
lean_object* v_a_1189_; lean_object* v___x_1191_; uint8_t v_isShared_1192_; uint8_t v_isSharedCheck_1196_; 
lean_dec(v_val_1172_);
v_a_1189_ = lean_ctor_get(v___x_1180_, 0);
v_isSharedCheck_1196_ = !lean_is_exclusive(v___x_1180_);
if (v_isSharedCheck_1196_ == 0)
{
v___x_1191_ = v___x_1180_;
v_isShared_1192_ = v_isSharedCheck_1196_;
goto v_resetjp_1190_;
}
else
{
lean_inc(v_a_1189_);
lean_dec(v___x_1180_);
v___x_1191_ = lean_box(0);
v_isShared_1192_ = v_isSharedCheck_1196_;
goto v_resetjp_1190_;
}
v_resetjp_1190_:
{
lean_object* v___x_1194_; 
if (v_isShared_1192_ == 0)
{
v___x_1194_ = v___x_1191_;
goto v_reusejp_1193_;
}
else
{
lean_object* v_reuseFailAlloc_1195_; 
v_reuseFailAlloc_1195_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1195_, 0, v_a_1189_);
v___x_1194_ = v_reuseFailAlloc_1195_;
goto v_reusejp_1193_;
}
v_reusejp_1193_:
{
return v___x_1194_;
}
}
}
}
else
{
lean_object* v___x_1198_; 
if (v_isShared_1175_ == 0)
{
lean_ctor_set_tag(v___x_1174_, 0);
v___x_1198_ = v___x_1174_;
goto v_reusejp_1197_;
}
else
{
lean_object* v_reuseFailAlloc_1199_; 
v_reuseFailAlloc_1199_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1199_, 0, v_val_1172_);
v___x_1198_ = v_reuseFailAlloc_1199_;
goto v_reusejp_1197_;
}
v_reusejp_1197_:
{
return v___x_1198_;
}
}
}
}
else
{
lean_object* v___x_1210_; 
lean_dec(v_val_1172_);
if (v_isShared_1175_ == 0)
{
lean_ctor_set(v___x_1174_, 0, v___y_1176_);
v___x_1210_ = v___x_1174_;
goto v_reusejp_1209_;
}
else
{
lean_object* v_reuseFailAlloc_1211_; 
v_reuseFailAlloc_1211_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1211_, 0, v___y_1176_);
v___x_1210_ = v_reuseFailAlloc_1211_;
goto v_reusejp_1209_;
}
v_reusejp_1209_:
{
return v___x_1210_;
}
}
}
}
else
{
lean_object* v___y_1213_; uint8_t v___y_1214_; 
lean_dec(v___x_1171_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v_a_1156_, v_a_1164_);
v___y_1213_ = _res.v0;
v___y_1214_ = _res.v1;
}
if (v___y_1214_ == 0)
{
lean_object* v_vars_1215_; lean_object* v_toCold_1216_; lean_object* v_options_1217_; lean_object* v_size_1218_; lean_object* v_inheritedTraceOptions_1219_; uint8_t v_hasTrace_1220_; lean_object* v___f_1221_; lean_object* v___y_1223_; lean_object* v___y_1224_; lean_object* v___y_1225_; lean_object* v___y_1226_; lean_object* v___y_1227_; lean_object* v___y_1228_; lean_object* v___y_1229_; lean_object* v___y_1230_; lean_object* v___y_1231_; lean_object* v___y_1232_; 
v_vars_1215_ = lean_ctor_get(v___y_1213_, 0);
lean_inc_ref(v_vars_1215_);
lean_dec(v___y_1213_);
v_toCold_1216_ = lean_ctor_get(v_a_1164_, 0);
v_options_1217_ = lean_ctor_get(v_toCold_1216_, 2);
v_size_1218_ = lean_ctor_get(v_vars_1215_, 2);
lean_inc_n(v_size_1218_, 2);
lean_dec_ref(v_vars_1215_);
v_inheritedTraceOptions_1219_ = lean_ctor_get(v_toCold_1216_, 11);
v_hasTrace_1220_ = lean_ctor_get_uint8(v_options_1217_, sizeof(void*)*1);
lean_inc_ref(v_expr_1155_);
v___f_1221_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___lam__0), 3, 2);
lean_closure_set(v___f_1221_, 0, v_expr_1155_);
lean_closure_set(v___f_1221_, 1, v_size_1218_);
if (v_hasTrace_1220_ == 0)
{
v___y_1223_ = v_a_1156_;
v___y_1224_ = v_a_1157_;
v___y_1225_ = v_a_1158_;
v___y_1226_ = v_a_1159_;
v___y_1227_ = v_a_1160_;
v___y_1228_ = v_a_1161_;
v___y_1229_ = v_a_1162_;
v___y_1230_ = v_a_1163_;
v___y_1231_ = v_a_1164_;
v___y_1232_ = v_a_1165_;
goto v___jp_1222_;
}
else
{
lean_object* v___x_1244_; lean_object* v___x_1245_; uint8_t v___x_1246_; 
v___x_1244_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__4));
v___x_1245_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__7, &l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__7_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__7);
v___x_1246_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1219_, v_options_1217_, v___x_1245_);
if (v___x_1246_ == 0)
{
v___y_1223_ = v_a_1156_;
v___y_1224_ = v_a_1157_;
v___y_1225_ = v_a_1158_;
v___y_1226_ = v_a_1159_;
v___y_1227_ = v_a_1160_;
v___y_1228_ = v_a_1161_;
v___y_1229_ = v_a_1162_;
v___y_1230_ = v_a_1163_;
v___y_1231_ = v_a_1164_;
v___y_1232_ = v_a_1165_;
goto v___jp_1222_;
}
else
{
lean_object* v___x_1247_; lean_object* v___x_1248_; lean_object* v___x_1249_; lean_object* v___x_1250_; lean_object* v___x_1251_; lean_object* v___x_1252_; lean_object* v___x_1253_; lean_object* v___y_1254_; uint8_t v___y_1255_; 
lean_inc_ref(v_expr_1155_);
v___x_1247_ = l_Lean_MessageData_ofExpr(v_expr_1155_);
v___x_1248_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__9, &l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__9_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___closed__9);
v___x_1249_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1249_, 0, v___x_1247_);
lean_ctor_set(v___x_1249_, 1, v___x_1248_);
v___x_1250_ = l_Nat_reprFast(v_size_1218_);
v___x_1251_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1251_, 0, v___x_1250_);
v___x_1252_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1252_, 0, v___x_1251_);
v___x_1253_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1253_, 0, v___x_1249_);
lean_ctor_set(v___x_1253_, 1, v___x_1252_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__2___redArg(v___x_1244_, v___x_1253_, v_a_1162_, v_a_1163_, v_a_1164_, v_a_1165_);
v___y_1254_ = _res.v0;
v___y_1255_ = _res.v1;
}
if (v___y_1255_ == 0)
{
lean_dec(v___y_1254_);
v___y_1223_ = v_a_1156_;
v___y_1224_ = v_a_1157_;
v___y_1225_ = v_a_1158_;
v___y_1226_ = v_a_1159_;
v___y_1227_ = v_a_1160_;
v___y_1228_ = v_a_1161_;
v___y_1229_ = v_a_1162_;
v___y_1230_ = v_a_1163_;
v___y_1231_ = v_a_1164_;
v___y_1232_ = v_a_1165_;
goto v___jp_1222_;
}
else
{
lean_object* v___x_1256_; 
lean_dec_ref(v___f_1221_);
lean_dec(v_size_1218_);
lean_dec_ref(v_expr_1155_);
v___x_1256_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1256_, 0, v___y_1254_);
return v___x_1256_;
}
}
}
v___jp_1222_:
{
lean_object* v___x_1233_; lean_object* v___y_1234_; uint8_t v___y_1235_; 
v___x_1233_ = l_Lean_Meta_Grind_Arith_Cutsat_cutsatExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_1233_, v___f_1221_, v___y_1223_);
v___y_1234_ = _res.v0;
v___y_1235_ = _res.v1;
}
if (v___y_1235_ == 0)
{
lean_object* v___y_1236_; uint8_t v___y_1237_; 
lean_dec(v___y_1234_);
lean_inc_ref(v_expr_1155_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_SolverExtension_markTerm___redArg(v___x_1233_, v_expr_1155_, v___y_1223_, v___y_1224_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_, v___y_1230_, v___y_1231_, v___y_1232_);
v___y_1236_ = _res.v0;
v___y_1237_ = _res.v1;
}
if (v___y_1237_ == 0)
{
lean_object* v___y_1238_; uint8_t v___y_1239_; 
lean_dec(v___y_1236_);
lean_inc(v_size_1218_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_assertVarFacts(v_expr_1155_, v_size_1218_, v___y_1223_, v___y_1224_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_, v___y_1230_, v___y_1231_, v___y_1232_);
v___y_1238_ = _res.v0;
v___y_1239_ = _res.v1;
}
if (v___y_1239_ == 0)
{
lean_object* v___x_1240_; 
lean_dec(v___y_1238_);
v___x_1240_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1240_, 0, v_size_1218_);
return v___x_1240_;
}
else
{
lean_object* v___x_1241_; 
lean_dec(v_size_1218_);
v___x_1241_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1241_, 0, v___y_1238_);
return v___x_1241_;
}
}
else
{
lean_object* v___x_1242_; 
lean_dec(v_size_1218_);
lean_dec_ref(v_expr_1155_);
v___x_1242_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1242_, 0, v___y_1236_);
return v___x_1242_;
}
}
else
{
lean_object* v___x_1243_; 
lean_dec(v_size_1218_);
lean_dec_ref(v_expr_1155_);
v___x_1243_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1243_, 0, v___y_1234_);
return v___x_1243_;
}
}
}
else
{
lean_object* v___x_1257_; 
lean_dec_ref(v_expr_1155_);
v___x_1257_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1257_, 0, v___y_1213_);
return v___x_1257_;
}
}
}
else
{
lean_object* v___x_1258_; 
lean_dec_ref(v_expr_1155_);
v___x_1258_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1258_, 0, v___y_1168_);
return v___x_1258_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkVarImpl___boxed(lean_object* v_expr_1259_, lean_object* v_a_1260_, lean_object* v_a_1261_, lean_object* v_a_1262_, lean_object* v_a_1263_, lean_object* v_a_1264_, lean_object* v_a_1265_, lean_object* v_a_1266_, lean_object* v_a_1267_, lean_object* v_a_1268_, lean_object* v_a_1269_, lean_object* v_a_1270_){
_start:
{
lean_object* v_res_1271_; 
v_res_1271_ = lean_grind_cutsat_mk_var(v_expr_1259_, v_a_1260_, v_a_1261_, v_a_1262_, v_a_1263_, v_a_1264_, v_a_1265_, v_a_1266_, v_a_1267_, v_a_1268_, v_a_1269_);
lean_dec(v_a_1269_);
lean_dec_ref(v_a_1268_);
lean_dec(v_a_1267_);
lean_dec_ref(v_a_1266_);
lean_dec(v_a_1265_);
lean_dec_ref(v_a_1264_);
lean_dec(v_a_1263_);
lean_dec_ref(v_a_1262_);
lean_dec(v_a_1261_);
lean_dec(v_a_1260_);
return v_res_1271_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__0(lean_object* v_00_u03b2_1272_, lean_object* v_x_1273_, lean_object* v_x_1274_){
_start:
{
lean_object* v___x_1275_; 
v___x_1275_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__0___redArg(v_x_1273_, v_x_1274_);
return v___x_1275_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__0___boxed(lean_object* v_00_u03b2_1276_, lean_object* v_x_1277_, lean_object* v_x_1278_){
_start:
{
lean_object* v_res_1279_; 
v_res_1279_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__0(v_00_u03b2_1276_, v_x_1277_, v_x_1278_);
lean_dec_ref(v_x_1278_);
lean_dec_ref(v_x_1277_);
return v_res_1279_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__1(lean_object* v_00_u03b2_1280_, lean_object* v_x_1281_, lean_object* v_x_1282_, lean_object* v_x_1283_){
_start:
{
lean_object* v___x_1284_; 
v___x_1284_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__1___redArg(v_x_1281_, v_x_1282_, v_x_1283_);
return v___x_1284_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__2(lean_object* v_cls_1285_, lean_object* v_msg_1286_, lean_object* v___y_1287_, lean_object* v___y_1288_, lean_object* v___y_1289_, lean_object* v___y_1290_, lean_object* v___y_1291_, lean_object* v___y_1292_, lean_object* v___y_1293_, lean_object* v___y_1294_, lean_object* v___y_1295_, lean_object* v___y_1296_){
_start:
{
return l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__2___redArg(v_cls_1285_, v_msg_1286_, v___y_1293_, v___y_1294_, v___y_1295_, v___y_1296_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__2___boxed(lean_object* v_cls_1300_, lean_object* v_msg_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_, lean_object* v___y_1305_, lean_object* v___y_1306_, lean_object* v___y_1307_, lean_object* v___y_1308_, lean_object* v___y_1309_, lean_object* v___y_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_){
_start:
{
lean_object* v_res_1313_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__2(v_cls_1300_, v_msg_1301_, v___y_1302_, v___y_1303_, v___y_1304_, v___y_1305_, v___y_1306_, v___y_1307_, v___y_1308_, v___y_1309_, v___y_1310_, v___y_1311_);
v_res_1313_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1313_, 0, _res.v0);
}
lean_dec(v___y_1311_);
lean_dec_ref(v___y_1310_);
lean_dec(v___y_1309_);
lean_dec_ref(v___y_1308_);
lean_dec(v___y_1307_);
lean_dec_ref(v___y_1306_);
lean_dec(v___y_1305_);
lean_dec_ref(v___y_1304_);
lean_dec(v___y_1303_);
lean_dec(v___y_1302_);
return v_res_1313_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__0_spec__0(lean_object* v_00_u03b2_1314_, lean_object* v_x_1315_, size_t v_x_1316_, lean_object* v_x_1317_){
_start:
{
lean_object* v___x_1318_; 
v___x_1318_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__0_spec__0___redArg(v_x_1315_, v_x_1316_, v_x_1317_);
return v___x_1318_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1319_, lean_object* v_x_1320_, lean_object* v_x_1321_, lean_object* v_x_1322_){
_start:
{
size_t v_x_23842__boxed_1323_; lean_object* v_res_1324_; 
v_x_23842__boxed_1323_ = lean_unbox_usize(v_x_1321_);
lean_dec(v_x_1321_);
v_res_1324_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__0_spec__0(v_00_u03b2_1319_, v_x_1320_, v_x_23842__boxed_1323_, v_x_1322_);
lean_dec_ref(v_x_1322_);
lean_dec_ref(v_x_1320_);
return v_res_1324_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__1_spec__2(lean_object* v_00_u03b2_1325_, lean_object* v_x_1326_, size_t v_x_1327_, size_t v_x_1328_, lean_object* v_x_1329_, lean_object* v_x_1330_){
_start:
{
lean_object* v___x_1331_; 
v___x_1331_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__1_spec__2___redArg(v_x_1326_, v_x_1327_, v_x_1328_, v_x_1329_, v_x_1330_);
return v___x_1331_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__1_spec__2___boxed(lean_object* v_00_u03b2_1332_, lean_object* v_x_1333_, lean_object* v_x_1334_, lean_object* v_x_1335_, lean_object* v_x_1336_, lean_object* v_x_1337_){
_start:
{
size_t v_x_23853__boxed_1338_; size_t v_x_23854__boxed_1339_; lean_object* v_res_1340_; 
v_x_23853__boxed_1338_ = lean_unbox_usize(v_x_1334_);
lean_dec(v_x_1334_);
v_x_23854__boxed_1339_ = lean_unbox_usize(v_x_1335_);
lean_dec(v_x_1335_);
v_res_1340_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__1_spec__2(v_00_u03b2_1332_, v_x_1333_, v_x_23853__boxed_1338_, v_x_23854__boxed_1339_, v_x_1336_, v_x_1337_);
return v_res_1340_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1341_, lean_object* v_keys_1342_, lean_object* v_vals_1343_, lean_object* v_heq_1344_, lean_object* v_k_1345_, lean_object* v_miss_1346_, size_t v_i_1347_){
_start:
{
lean_object* v___x_1348_; 
v___x_1348_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__0_spec__0_spec__1___redArg(v_keys_1342_, v_vals_1343_, v_k_1345_, v_miss_1346_, v_i_1347_);
return v___x_1348_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1349_, lean_object* v_keys_1350_, lean_object* v_vals_1351_, lean_object* v_heq_1352_, lean_object* v_k_1353_, lean_object* v_miss_1354_, lean_object* v_i_1355_){
_start:
{
size_t v_i_boxed_1356_; lean_object* v_res_1357_; 
v_i_boxed_1356_ = lean_unbox_usize(v_i_1355_);
lean_dec(v_i_1355_);
v_res_1357_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__0_spec__0_spec__1(v_00_u03b2_1349_, v_keys_1350_, v_vals_1351_, v_heq_1352_, v_k_1353_, v_miss_1354_, v_i_boxed_1356_);
lean_dec(v_miss_1354_);
lean_dec_ref(v_k_1353_);
lean_dec_ref(v_vals_1351_);
lean_dec_ref(v_keys_1350_);
return v_res_1357_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_1358_, lean_object* v_n_1359_, lean_object* v_k_1360_, lean_object* v_v_1361_){
_start:
{
lean_object* v___x_1362_; 
v___x_1362_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__1_spec__2_spec__4___redArg(v_n_1359_, v_k_1360_, v_v_1361_);
return v___x_1362_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__1_spec__2_spec__5(lean_object* v_00_u03b2_1363_, size_t v_depth_1364_, lean_object* v_keys_1365_, lean_object* v_vals_1366_, lean_object* v_heq_1367_, lean_object* v_i_1368_, lean_object* v_entries_1369_){
_start:
{
lean_object* v___x_1370_; 
v___x_1370_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__1_spec__2_spec__5___redArg(v_depth_1364_, v_keys_1365_, v_vals_1366_, v_i_1368_, v_entries_1369_);
return v___x_1370_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__1_spec__2_spec__5___boxed(lean_object* v_00_u03b2_1371_, lean_object* v_depth_1372_, lean_object* v_keys_1373_, lean_object* v_vals_1374_, lean_object* v_heq_1375_, lean_object* v_i_1376_, lean_object* v_entries_1377_){
_start:
{
size_t v_depth_boxed_1378_; lean_object* v_res_1379_; 
v_depth_boxed_1378_ = lean_unbox_usize(v_depth_1372_);
lean_dec(v_depth_1372_);
v_res_1379_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__1_spec__2_spec__5(v_00_u03b2_1371_, v_depth_boxed_1378_, v_keys_1373_, v_vals_1374_, v_heq_1375_, v_i_1376_, v_entries_1377_);
lean_dec_ref(v_vals_1374_);
lean_dec_ref(v_keys_1373_);
return v_res_1379_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__1_spec__2_spec__4_spec__7(lean_object* v_00_u03b2_1380_, lean_object* v_x_1381_, lean_object* v_x_1382_, lean_object* v_x_1383_, lean_object* v_x_1384_){
_start:
{
lean_object* v___x_1385_; 
v___x_1385_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkVarImpl_spec__1_spec__2_spec__4_spec__7___redArg(v_x_1381_, v_x_1382_, v_x_1383_, v_x_1384_);
return v___x_1385_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_isInt___redArg___closed__2(void){
_start:
{
lean_object* v___x_1389_; lean_object* v___x_1390_; lean_object* v___x_1391_; 
v___x_1389_ = lean_box(0);
v___x_1390_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_isInt___redArg___closed__1));
v___x_1391_ = l_Lean_mkConst(v___x_1390_, v___x_1389_);
return v___x_1391_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_isInt___redArg(lean_object* v_e_1392_, lean_object* v_a_1393_, lean_object* v_a_1394_, lean_object* v_a_1395_, lean_object* v_a_1396_){
_start:
{
lean_object* v___x_1398_; 
v___x_1398_ = lean_infer_type(v_e_1392_, v_a_1393_, v_a_1394_, v_a_1395_, v_a_1396_);
if (lean_ptr_tag(v___x_1398_) == 0)
{
lean_object* v_a_1399_; lean_object* v___x_1400_; 
v_a_1399_ = lean_ctor_get(v___x_1398_, 0);
lean_inc(v_a_1399_);
lean_dec_ref_known(v___x_1398_, 1);
v___x_1400_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_isInt___redArg___closed__2, &l_Lean_Meta_Grind_Arith_Cutsat_isInt___redArg___closed__2_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_isInt___redArg___closed__2);
return l_Lean_Meta_isExprDefEq(v_a_1399_, v___x_1400_, v_a_1393_, v_a_1394_, v_a_1395_, v_a_1396_);
}
else
{
lean_object* v_a_1403_; uint8_t v_tag_1404_; 
v_a_1403_ = lean_ctor_get(v___x_1398_, 0);
lean_inc(v_a_1403_);
lean_dec_ref_known(v___x_1398_, 1);
v_tag_1404_ = 1;
struct lean_results_1 _res = {v_a_1403_, v_tag_1404_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isInt___redArg___boxed(lean_object* v_e_1405_, lean_object* v_a_1406_, lean_object* v_a_1407_, lean_object* v_a_1408_, lean_object* v_a_1409_, lean_object* v_a_1410_){
_start:
{
lean_object* v_res_1411_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_isInt___redArg(v_e_1405_, v_a_1406_, v_a_1407_, v_a_1408_, v_a_1409_);
v_res_1411_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1411_, 0, _res.v0);
}
lean_dec(v_a_1409_);
lean_dec_ref(v_a_1408_);
lean_dec(v_a_1407_);
lean_dec_ref(v_a_1406_);
return v_res_1411_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_isInt(lean_object* v_e_1412_, lean_object* v_a_1413_, lean_object* v_a_1414_, lean_object* v_a_1415_, lean_object* v_a_1416_, lean_object* v_a_1417_, lean_object* v_a_1418_, lean_object* v_a_1419_, lean_object* v_a_1420_, lean_object* v_a_1421_, lean_object* v_a_1422_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_isInt___redArg(v_e_1412_, v_a_1419_, v_a_1420_, v_a_1421_, v_a_1422_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isInt___boxed(lean_object* v_e_1426_, lean_object* v_a_1427_, lean_object* v_a_1428_, lean_object* v_a_1429_, lean_object* v_a_1430_, lean_object* v_a_1431_, lean_object* v_a_1432_, lean_object* v_a_1433_, lean_object* v_a_1434_, lean_object* v_a_1435_, lean_object* v_a_1436_, lean_object* v_a_1437_){
_start:
{
lean_object* v_res_1438_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_isInt(v_e_1426_, v_a_1427_, v_a_1428_, v_a_1429_, v_a_1430_, v_a_1431_, v_a_1432_, v_a_1433_, v_a_1434_, v_a_1435_, v_a_1436_);
v_res_1438_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1438_, 0, _res.v0);
}
lean_dec(v_a_1436_);
lean_dec_ref(v_a_1435_);
lean_dec(v_a_1434_);
lean_dec_ref(v_a_1433_);
lean_dec(v_a_1432_);
lean_dec_ref(v_a_1431_);
lean_dec(v_a_1430_);
lean_dec_ref(v_a_1429_);
lean_dec(v_a_1428_);
lean_dec(v_a_1427_);
return v_res_1438_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_isAdd_x3f___redArg___closed__4(void){
_start:
{
lean_object* v___x_1445_; lean_object* v___x_1446_; 
v___x_1445_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_isAdd_x3f___redArg___closed__3));
v___x_1446_ = l_Lean_stringToMessageData(v___x_1445_);
return v___x_1446_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_isAdd_x3f___redArg(lean_object* v_e_1447_, uint8_t v_report_1448_, lean_object* v_a_1449_, lean_object* v_a_1450_, lean_object* v_a_1451_, lean_object* v_a_1452_, lean_object* v_a_1453_, lean_object* v_a_1454_){
_start:
{
lean_object* v___y_1462_; uint8_t v___y_1463_; 
lean_inc_ref(v_e_1447_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_1447_, v_a_1452_);
v___y_1462_ = _res.v0;
v___y_1463_ = _res.v1;
}
if (v___y_1463_ == 0)
{
lean_object* v___x_1464_; uint8_t v___x_1465_; 
v___x_1464_ = l_Lean_Expr_cleanupAnnotations(v___y_1462_);
lean_dec(v___y_1462_);
v___x_1465_ = l_Lean_Expr_isApp(v___x_1464_);
if (v___x_1465_ == 0)
{
lean_dec_ref(v___x_1464_);
lean_dec_ref(v_e_1447_);
goto v___jp_1456_;
}
else
{
lean_object* v___x_1466_; uint8_t v___x_1467_; 
v___x_1466_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1464_);
v___x_1467_ = l_Lean_Expr_isApp(v___x_1466_);
if (v___x_1467_ == 0)
{
lean_dec_ref(v___x_1466_);
lean_dec_ref(v___x_1464_);
lean_dec_ref(v_e_1447_);
goto v___jp_1456_;
}
else
{
lean_object* v___x_1468_; uint8_t v___x_1469_; 
v___x_1468_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1466_);
v___x_1469_ = l_Lean_Expr_isApp(v___x_1468_);
if (v___x_1469_ == 0)
{
lean_dec_ref(v___x_1468_);
lean_dec_ref(v___x_1466_);
lean_dec_ref(v___x_1464_);
lean_dec_ref(v_e_1447_);
goto v___jp_1456_;
}
else
{
lean_object* v___x_1470_; uint8_t v___x_1471_; 
v___x_1470_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1468_);
v___x_1471_ = l_Lean_Expr_isApp(v___x_1470_);
if (v___x_1471_ == 0)
{
lean_dec_ref(v___x_1470_);
lean_dec_ref(v___x_1468_);
lean_dec_ref(v___x_1466_);
lean_dec_ref(v___x_1464_);
lean_dec_ref(v_e_1447_);
goto v___jp_1456_;
}
else
{
lean_object* v___x_1472_; uint8_t v___x_1473_; 
v___x_1472_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1470_);
lean_dec_ref(v___x_1470_);
v___x_1473_ = l_Lean_Expr_isApp(v___x_1472_);
if (v___x_1473_ == 0)
{
lean_dec_ref(v___x_1472_);
lean_dec_ref(v___x_1468_);
lean_dec_ref(v___x_1466_);
lean_dec_ref(v___x_1464_);
lean_dec_ref(v_e_1447_);
goto v___jp_1456_;
}
else
{
lean_object* v___x_1474_; uint8_t v___x_1475_; 
v___x_1474_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1472_);
lean_dec_ref(v___x_1472_);
v___x_1475_ = l_Lean_Expr_isApp(v___x_1474_);
if (v___x_1475_ == 0)
{
lean_dec_ref(v___x_1474_);
lean_dec_ref(v___x_1468_);
lean_dec_ref(v___x_1466_);
lean_dec_ref(v___x_1464_);
lean_dec_ref(v_e_1447_);
goto v___jp_1456_;
}
else
{
lean_object* v___x_1476_; lean_object* v___x_1477_; uint8_t v___x_1478_; 
v___x_1476_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1474_);
lean_dec_ref(v___x_1474_);
v___x_1477_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_isAdd_x3f___redArg___closed__2));
v___x_1478_ = l_Lean_Expr_isConstOf(v___x_1476_, v___x_1477_);
lean_dec_ref(v___x_1476_);
if (v___x_1478_ == 0)
{
lean_dec_ref(v___x_1468_);
lean_dec_ref(v___x_1466_);
lean_dec_ref(v___x_1464_);
lean_dec_ref(v_e_1447_);
goto v___jp_1456_;
}
else
{
lean_object* v_arg_1479_; lean_object* v_arg_1480_; lean_object* v_arg_1481_; lean_object* v___y_1482_; uint8_t v___y_1483_; 
v_arg_1479_ = lean_ctor_get(v___x_1464_, 1);
lean_inc_ref(v_arg_1479_);
lean_dec_ref(v___x_1464_);
v_arg_1480_ = lean_ctor_get(v___x_1466_, 1);
lean_inc_ref(v_arg_1480_);
lean_dec_ref(v___x_1466_);
v_arg_1481_ = lean_ctor_get(v___x_1468_, 1);
lean_inc_ref(v_arg_1481_);
lean_dec_ref(v___x_1468_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHAddInt___redArg(v_arg_1481_, v_a_1452_);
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
lean_dec_ref(v_arg_1480_);
lean_dec_ref(v_arg_1479_);
if (v_report_1448_ == 0)
{
lean_dec_ref(v_e_1447_);
goto v___jp_1459_;
}
else
{
lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v___x_1487_; lean_object* v___y_1488_; uint8_t v___y_1489_; 
v___x_1485_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_isAdd_x3f___redArg___closed__4, &l_Lean_Meta_Grind_Arith_Cutsat_isAdd_x3f___redArg___closed__4_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_isAdd_x3f___redArg___closed__4);
v___x_1486_ = l_Lean_indentExpr(v_e_1447_);
v___x_1487_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1487_, 0, v___x_1485_);
lean_ctor_set(v___x_1487_, 1, v___x_1486_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getConfig___redArg(v_a_1449_);
v___y_1488_ = _res.v0;
v___y_1489_ = _res.v1;
}
if (v___y_1489_ == 0)
{
uint8_t v_verbose_1490_; 
v_verbose_1490_ = lean_ctor_get_uint8(v___y_1488_, 0);
lean_dec(v___y_1488_);
if (v_verbose_1490_ == 0)
{
lean_dec_ref_known(v___x_1487_, 2);
goto v___jp_1459_;
}
else
{
lean_object* v___y_1491_; uint8_t v___y_1492_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reportIssue(v___x_1487_, v_a_1449_, v_a_1450_, v_a_1451_, v_a_1452_, v_a_1453_, v_a_1454_);
v___y_1491_ = _res.v0;
v___y_1492_ = _res.v1;
}
if (v___y_1492_ == 0)
{
lean_dec(v___y_1491_);
goto v___jp_1459_;
}
else
{
uint8_t v_tag_1493_; 
v_tag_1493_ = 1;
struct lean_results_1 _res = {v___y_1491_, v_tag_1493_};
return _res;
}
}
}
else
{
uint8_t v_tag_1494_; 
lean_dec_ref_known(v___x_1487_, 2);
v_tag_1494_ = 1;
struct lean_results_1 _res = {v___y_1488_, v_tag_1494_};
return _res;
}
}
}
else
{
lean_object* v___x_1495_; lean_object* v___x_1496_; uint8_t v_tag_1497_; 
lean_dec_ref(v_e_1447_);
v___x_1495_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1495_, 0, v_arg_1480_);
lean_ctor_set(v___x_1495_, 1, v_arg_1479_);
v___x_1496_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1496_, 0, v___x_1495_);
v_tag_1497_ = 0;
struct lean_results_1 _res = {v___x_1496_, v_tag_1497_};
return _res;
}
}
else
{
uint8_t v_tag_1498_; 
lean_dec_ref(v_arg_1480_);
lean_dec_ref(v_arg_1479_);
lean_dec_ref(v_e_1447_);
v_tag_1498_ = 1;
struct lean_results_1 _res = {v___y_1482_, v_tag_1498_};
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
else
{
uint8_t v_tag_1499_; 
lean_dec_ref(v_e_1447_);
v_tag_1499_ = 1;
struct lean_results_1 _res = {v___y_1462_, v_tag_1499_};
return _res;
}
v___jp_1456_:
{
lean_object* v___x_1457_; uint8_t v_tag_1458_; 
v___x_1457_ = lean_box(0);
v_tag_1458_ = 0;
struct lean_results_1 _res = {v___x_1457_, v_tag_1458_};
return _res;
}
v___jp_1459_:
{
lean_object* v___x_1460_; uint8_t v_tag_1461_; 
v___x_1460_ = lean_box(0);
v_tag_1461_ = 0;
struct lean_results_1 _res = {v___x_1460_, v_tag_1461_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isAdd_x3f___redArg___boxed(lean_object* v_e_1500_, lean_object* v_report_1501_, lean_object* v_a_1502_, lean_object* v_a_1503_, lean_object* v_a_1504_, lean_object* v_a_1505_, lean_object* v_a_1506_, lean_object* v_a_1507_, lean_object* v_a_1508_){
_start:
{
uint8_t v_report_boxed_1509_; lean_object* v_res_1510_; 
v_report_boxed_1509_ = lean_unbox(v_report_1501_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_isAdd_x3f___redArg(v_e_1500_, v_report_boxed_1509_, v_a_1502_, v_a_1503_, v_a_1504_, v_a_1505_, v_a_1506_, v_a_1507_);
v_res_1510_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1510_, 0, _res.v0);
}
lean_dec(v_a_1507_);
lean_dec_ref(v_a_1506_);
lean_dec(v_a_1505_);
lean_dec_ref(v_a_1504_);
lean_dec(v_a_1503_);
lean_dec_ref(v_a_1502_);
return v_res_1510_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_isAdd_x3f(lean_object* v_e_1511_, uint8_t v_report_1512_, lean_object* v_a_1513_, lean_object* v_a_1514_, lean_object* v_a_1515_, lean_object* v_a_1516_, lean_object* v_a_1517_, lean_object* v_a_1518_, lean_object* v_a_1519_, lean_object* v_a_1520_, lean_object* v_a_1521_, lean_object* v_a_1522_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_isAdd_x3f___redArg(v_e_1511_, v_report_1512_, v_a_1517_, v_a_1518_, v_a_1519_, v_a_1520_, v_a_1521_, v_a_1522_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isAdd_x3f___boxed(lean_object* v_e_1526_, lean_object* v_report_1527_, lean_object* v_a_1528_, lean_object* v_a_1529_, lean_object* v_a_1530_, lean_object* v_a_1531_, lean_object* v_a_1532_, lean_object* v_a_1533_, lean_object* v_a_1534_, lean_object* v_a_1535_, lean_object* v_a_1536_, lean_object* v_a_1537_, lean_object* v_a_1538_){
_start:
{
uint8_t v_report_boxed_1539_; lean_object* v_res_1540_; 
v_report_boxed_1539_ = lean_unbox(v_report_1527_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_isAdd_x3f(v_e_1526_, v_report_boxed_1539_, v_a_1528_, v_a_1529_, v_a_1530_, v_a_1531_, v_a_1532_, v_a_1533_, v_a_1534_, v_a_1535_, v_a_1536_, v_a_1537_);
v_res_1540_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1540_, 0, _res.v0);
}
lean_dec(v_a_1537_);
lean_dec_ref(v_a_1536_);
lean_dec(v_a_1535_);
lean_dec_ref(v_a_1534_);
lean_dec(v_a_1533_);
lean_dec_ref(v_a_1532_);
lean_dec(v_a_1531_);
lean_dec_ref(v_a_1530_);
lean_dec(v_a_1529_);
lean_dec(v_a_1528_);
return v_res_1540_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_isAdd___redArg(lean_object* v_e_1541_, lean_object* v_a_1542_, lean_object* v_a_1543_, lean_object* v_a_1544_, lean_object* v_a_1545_, lean_object* v_a_1546_, lean_object* v_a_1547_){
_start:
{
uint8_t v___x_1549_; lean_object* v___y_1550_; uint8_t v___y_1551_; 
v___x_1549_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_isAdd_x3f___redArg(v_e_1541_, v___x_1549_, v_a_1542_, v_a_1543_, v_a_1544_, v_a_1545_, v_a_1546_, v_a_1547_);
v___y_1550_ = _res.v0;
v___y_1551_ = _res.v1;
}
if (v___y_1551_ == 0)
{
if (!lean_is_scalar(v___y_1550_))
{
uint8_t v___x_1554_; uint8_t v_tag_1555_; lean_object* v___x_1556_; 
lean_dec_ref_known(v___y_1550_, 1);
v___x_1554_ = 1;
v_tag_1555_ = 0;
v___x_1556_ = lean_box(v___x_1554_);
struct lean_results_1 _res = {v___x_1556_, v_tag_1555_};
return _res;
}
else
{
uint8_t v_tag_1552_; lean_object* v___x_1553_; 
v_tag_1552_ = 0;
v___x_1553_ = lean_box(v___x_1549_);
struct lean_results_1 _res = {v___x_1553_, v_tag_1552_};
return _res;
}
}
else
{
uint8_t v_tag_1557_; 
v_tag_1557_ = 1;
struct lean_results_1 _res = {v___y_1550_, v_tag_1557_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isAdd___redArg___boxed(lean_object* v_e_1558_, lean_object* v_a_1559_, lean_object* v_a_1560_, lean_object* v_a_1561_, lean_object* v_a_1562_, lean_object* v_a_1563_, lean_object* v_a_1564_, lean_object* v_a_1565_){
_start:
{
lean_object* v_res_1566_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_isAdd___redArg(v_e_1558_, v_a_1559_, v_a_1560_, v_a_1561_, v_a_1562_, v_a_1563_, v_a_1564_);
v_res_1566_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1566_, 0, _res.v0);
}
lean_dec(v_a_1564_);
lean_dec_ref(v_a_1563_);
lean_dec(v_a_1562_);
lean_dec_ref(v_a_1561_);
lean_dec(v_a_1560_);
lean_dec_ref(v_a_1559_);
return v_res_1566_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_isAdd(lean_object* v_e_1567_, lean_object* v_a_1568_, lean_object* v_a_1569_, lean_object* v_a_1570_, lean_object* v_a_1571_, lean_object* v_a_1572_, lean_object* v_a_1573_, lean_object* v_a_1574_, lean_object* v_a_1575_, lean_object* v_a_1576_, lean_object* v_a_1577_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_isAdd___redArg(v_e_1567_, v_a_1572_, v_a_1573_, v_a_1574_, v_a_1575_, v_a_1576_, v_a_1577_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isAdd___boxed(lean_object* v_e_1581_, lean_object* v_a_1582_, lean_object* v_a_1583_, lean_object* v_a_1584_, lean_object* v_a_1585_, lean_object* v_a_1586_, lean_object* v_a_1587_, lean_object* v_a_1588_, lean_object* v_a_1589_, lean_object* v_a_1590_, lean_object* v_a_1591_, lean_object* v_a_1592_){
_start:
{
lean_object* v_res_1593_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_isAdd(v_e_1581_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_, v_a_1586_, v_a_1587_, v_a_1588_, v_a_1589_, v_a_1590_, v_a_1591_);
v_res_1593_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1593_, 0, _res.v0);
}
lean_dec(v_a_1591_);
lean_dec_ref(v_a_1590_);
lean_dec(v_a_1589_);
lean_dec_ref(v_a_1588_);
lean_dec(v_a_1587_);
lean_dec_ref(v_a_1586_);
lean_dec(v_a_1585_);
lean_dec_ref(v_a_1584_);
lean_dec(v_a_1583_);
lean_dec(v_a_1582_);
return v_res_1593_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_isMul_x3f___redArg(lean_object* v_e_1594_, uint8_t v_report_1595_, lean_object* v_a_1596_, lean_object* v_a_1597_, lean_object* v_a_1598_, lean_object* v_a_1599_, lean_object* v_a_1600_, lean_object* v_a_1601_){
_start:
{
lean_object* v___y_1609_; uint8_t v___y_1610_; 
lean_inc_ref(v_e_1594_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_1594_, v_a_1599_);
v___y_1609_ = _res.v0;
v___y_1610_ = _res.v1;
}
if (v___y_1610_ == 0)
{
lean_object* v___x_1611_; uint8_t v___x_1612_; 
v___x_1611_ = l_Lean_Expr_cleanupAnnotations(v___y_1609_);
lean_dec(v___y_1609_);
v___x_1612_ = l_Lean_Expr_isApp(v___x_1611_);
if (v___x_1612_ == 0)
{
lean_dec_ref(v___x_1611_);
lean_dec_ref(v_e_1594_);
goto v___jp_1603_;
}
else
{
lean_object* v___x_1613_; uint8_t v___x_1614_; 
v___x_1613_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1611_);
v___x_1614_ = l_Lean_Expr_isApp(v___x_1613_);
if (v___x_1614_ == 0)
{
lean_dec_ref(v___x_1613_);
lean_dec_ref(v___x_1611_);
lean_dec_ref(v_e_1594_);
goto v___jp_1603_;
}
else
{
lean_object* v___x_1615_; uint8_t v___x_1616_; 
v___x_1615_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1613_);
v___x_1616_ = l_Lean_Expr_isApp(v___x_1615_);
if (v___x_1616_ == 0)
{
lean_dec_ref(v___x_1615_);
lean_dec_ref(v___x_1613_);
lean_dec_ref(v___x_1611_);
lean_dec_ref(v_e_1594_);
goto v___jp_1603_;
}
else
{
lean_object* v___x_1617_; uint8_t v___x_1618_; 
v___x_1617_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1615_);
v___x_1618_ = l_Lean_Expr_isApp(v___x_1617_);
if (v___x_1618_ == 0)
{
lean_dec_ref(v___x_1617_);
lean_dec_ref(v___x_1615_);
lean_dec_ref(v___x_1613_);
lean_dec_ref(v___x_1611_);
lean_dec_ref(v_e_1594_);
goto v___jp_1603_;
}
else
{
lean_object* v___x_1619_; uint8_t v___x_1620_; 
v___x_1619_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1617_);
lean_dec_ref(v___x_1617_);
v___x_1620_ = l_Lean_Expr_isApp(v___x_1619_);
if (v___x_1620_ == 0)
{
lean_dec_ref(v___x_1619_);
lean_dec_ref(v___x_1615_);
lean_dec_ref(v___x_1613_);
lean_dec_ref(v___x_1611_);
lean_dec_ref(v_e_1594_);
goto v___jp_1603_;
}
else
{
lean_object* v___x_1621_; uint8_t v___x_1622_; 
v___x_1621_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1619_);
lean_dec_ref(v___x_1619_);
v___x_1622_ = l_Lean_Expr_isApp(v___x_1621_);
if (v___x_1622_ == 0)
{
lean_dec_ref(v___x_1621_);
lean_dec_ref(v___x_1615_);
lean_dec_ref(v___x_1613_);
lean_dec_ref(v___x_1611_);
lean_dec_ref(v_e_1594_);
goto v___jp_1603_;
}
else
{
lean_object* v___x_1623_; lean_object* v___x_1624_; uint8_t v___x_1625_; 
v___x_1623_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1621_);
lean_dec_ref(v___x_1621_);
v___x_1624_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__11));
v___x_1625_ = l_Lean_Expr_isConstOf(v___x_1623_, v___x_1624_);
lean_dec_ref(v___x_1623_);
if (v___x_1625_ == 0)
{
lean_dec_ref(v___x_1615_);
lean_dec_ref(v___x_1613_);
lean_dec_ref(v___x_1611_);
lean_dec_ref(v_e_1594_);
goto v___jp_1603_;
}
else
{
lean_object* v_arg_1626_; lean_object* v_arg_1627_; lean_object* v_arg_1628_; lean_object* v___y_1629_; uint8_t v___y_1630_; 
v_arg_1626_ = lean_ctor_get(v___x_1611_, 1);
lean_inc_ref(v_arg_1626_);
lean_dec_ref(v___x_1611_);
v_arg_1627_ = lean_ctor_get(v___x_1613_, 1);
lean_inc_ref(v_arg_1627_);
lean_dec_ref(v___x_1613_);
v_arg_1628_ = lean_ctor_get(v___x_1615_, 1);
lean_inc_ref(v_arg_1628_);
lean_dec_ref(v___x_1615_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHMulInt___redArg(v_arg_1628_, v_a_1599_);
v___y_1629_ = _res.v0;
v___y_1630_ = _res.v1;
}
if (v___y_1630_ == 0)
{
uint8_t v___x_1631_; 
v___x_1631_ = lean_unbox(v___y_1629_);
lean_dec(v___y_1629_);
if (v___x_1631_ == 0)
{
lean_dec_ref(v_arg_1627_);
lean_dec_ref(v_arg_1626_);
if (v_report_1595_ == 0)
{
lean_dec_ref(v_e_1594_);
goto v___jp_1606_;
}
else
{
lean_object* v___x_1632_; lean_object* v___x_1633_; lean_object* v___x_1634_; lean_object* v___y_1635_; uint8_t v___y_1636_; 
v___x_1632_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_isAdd_x3f___redArg___closed__4, &l_Lean_Meta_Grind_Arith_Cutsat_isAdd_x3f___redArg___closed__4_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_isAdd_x3f___redArg___closed__4);
v___x_1633_ = l_Lean_indentExpr(v_e_1594_);
v___x_1634_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1634_, 0, v___x_1632_);
lean_ctor_set(v___x_1634_, 1, v___x_1633_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getConfig___redArg(v_a_1596_);
v___y_1635_ = _res.v0;
v___y_1636_ = _res.v1;
}
if (v___y_1636_ == 0)
{
uint8_t v_verbose_1637_; 
v_verbose_1637_ = lean_ctor_get_uint8(v___y_1635_, 0);
lean_dec(v___y_1635_);
if (v_verbose_1637_ == 0)
{
lean_dec_ref_known(v___x_1634_, 2);
goto v___jp_1606_;
}
else
{
lean_object* v___y_1638_; uint8_t v___y_1639_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reportIssue(v___x_1634_, v_a_1596_, v_a_1597_, v_a_1598_, v_a_1599_, v_a_1600_, v_a_1601_);
v___y_1638_ = _res.v0;
v___y_1639_ = _res.v1;
}
if (v___y_1639_ == 0)
{
lean_dec(v___y_1638_);
goto v___jp_1606_;
}
else
{
uint8_t v_tag_1640_; 
v_tag_1640_ = 1;
struct lean_results_1 _res = {v___y_1638_, v_tag_1640_};
return _res;
}
}
}
else
{
uint8_t v_tag_1641_; 
lean_dec_ref_known(v___x_1634_, 2);
v_tag_1641_ = 1;
struct lean_results_1 _res = {v___y_1635_, v_tag_1641_};
return _res;
}
}
}
else
{
lean_object* v___y_1642_; uint8_t v___y_1643_; 
lean_dec_ref(v_e_1594_);
{
struct lean_results_1 _res = l_Lean_Meta_getIntValue_x3f(v_arg_1627_, v_a_1598_, v_a_1599_, v_a_1600_, v_a_1601_);
v___y_1642_ = _res.v0;
v___y_1643_ = _res.v1;
}
if (v___y_1643_ == 0)
{
if (lean_obj_tag(v___y_1642_) == 1)
{
lean_object* v_val_1644_; lean_object* v___x_1646_; uint8_t v_isShared_1647_; uint8_t v_isSharedCheck_1653_; 
v_val_1644_ = lean_ctor_get(v___y_1642_, 0);
v_isSharedCheck_1653_ = !lean_is_exclusive(v___y_1642_);
if (v_isSharedCheck_1653_ == 0)
{
v___x_1646_ = v___y_1642_;
v_isShared_1647_ = v_isSharedCheck_1653_;
goto v_resetjp_1645_;
}
else
{
lean_inc(v_val_1644_);
lean_dec(v___y_1642_);
v___x_1646_ = lean_box(0);
v_isShared_1647_ = v_isSharedCheck_1653_;
goto v_resetjp_1645_;
}
v_resetjp_1645_:
{
lean_object* v___x_1648_; lean_object* v___x_1650_; 
v___x_1648_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1648_, 0, v_val_1644_);
lean_ctor_set(v___x_1648_, 1, v_arg_1626_);
if (v_isShared_1647_ == 0)
{
lean_ctor_set(v___x_1646_, 0, v___x_1648_);
v___x_1650_ = v___x_1646_;
goto v_reusejp_1649_;
}
else
{
lean_object* v_reuseFailAlloc_1652_; 
v_reuseFailAlloc_1652_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1652_, 0, v___x_1648_);
v___x_1650_ = v_reuseFailAlloc_1652_;
goto v_reusejp_1649_;
}
v_reusejp_1649_:
{
uint8_t v_tag_1651_; 
v_tag_1651_ = 0;
struct lean_results_1 _res = {v___x_1650_, v_tag_1651_};
return _res;
}
}
}
else
{
lean_object* v___x_1654_; uint8_t v_tag_1655_; 
lean_dec(v___y_1642_);
lean_dec_ref(v_arg_1626_);
v___x_1654_ = lean_box(0);
v_tag_1655_ = 0;
struct lean_results_1 _res = {v___x_1654_, v_tag_1655_};
return _res;
}
}
else
{
uint8_t v_tag_1656_; 
lean_dec_ref(v_arg_1626_);
v_tag_1656_ = 1;
struct lean_results_1 _res = {v___y_1642_, v_tag_1656_};
return _res;
}
}
}
else
{
uint8_t v_tag_1657_; 
lean_dec_ref(v_arg_1627_);
lean_dec_ref(v_arg_1626_);
lean_dec_ref(v_e_1594_);
v_tag_1657_ = 1;
struct lean_results_1 _res = {v___y_1629_, v_tag_1657_};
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
else
{
uint8_t v_tag_1658_; 
lean_dec_ref(v_e_1594_);
v_tag_1658_ = 1;
struct lean_results_1 _res = {v___y_1609_, v_tag_1658_};
return _res;
}
v___jp_1603_:
{
lean_object* v___x_1604_; uint8_t v_tag_1605_; 
v___x_1604_ = lean_box(0);
v_tag_1605_ = 0;
struct lean_results_1 _res = {v___x_1604_, v_tag_1605_};
return _res;
}
v___jp_1606_:
{
lean_object* v___x_1607_; uint8_t v_tag_1608_; 
v___x_1607_ = lean_box(0);
v_tag_1608_ = 0;
struct lean_results_1 _res = {v___x_1607_, v_tag_1608_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isMul_x3f___redArg___boxed(lean_object* v_e_1659_, lean_object* v_report_1660_, lean_object* v_a_1661_, lean_object* v_a_1662_, lean_object* v_a_1663_, lean_object* v_a_1664_, lean_object* v_a_1665_, lean_object* v_a_1666_, lean_object* v_a_1667_){
_start:
{
uint8_t v_report_boxed_1668_; lean_object* v_res_1669_; 
v_report_boxed_1668_ = lean_unbox(v_report_1660_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_isMul_x3f___redArg(v_e_1659_, v_report_boxed_1668_, v_a_1661_, v_a_1662_, v_a_1663_, v_a_1664_, v_a_1665_, v_a_1666_);
v_res_1669_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1669_, 0, _res.v0);
}
lean_dec(v_a_1666_);
lean_dec_ref(v_a_1665_);
lean_dec(v_a_1664_);
lean_dec_ref(v_a_1663_);
lean_dec(v_a_1662_);
lean_dec_ref(v_a_1661_);
return v_res_1669_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_isMul_x3f(lean_object* v_e_1670_, uint8_t v_report_1671_, lean_object* v_a_1672_, lean_object* v_a_1673_, lean_object* v_a_1674_, lean_object* v_a_1675_, lean_object* v_a_1676_, lean_object* v_a_1677_, lean_object* v_a_1678_, lean_object* v_a_1679_, lean_object* v_a_1680_, lean_object* v_a_1681_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_isMul_x3f___redArg(v_e_1670_, v_report_1671_, v_a_1676_, v_a_1677_, v_a_1678_, v_a_1679_, v_a_1680_, v_a_1681_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isMul_x3f___boxed(lean_object* v_e_1685_, lean_object* v_report_1686_, lean_object* v_a_1687_, lean_object* v_a_1688_, lean_object* v_a_1689_, lean_object* v_a_1690_, lean_object* v_a_1691_, lean_object* v_a_1692_, lean_object* v_a_1693_, lean_object* v_a_1694_, lean_object* v_a_1695_, lean_object* v_a_1696_, lean_object* v_a_1697_){
_start:
{
uint8_t v_report_boxed_1698_; lean_object* v_res_1699_; 
v_report_boxed_1698_ = lean_unbox(v_report_1686_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_isMul_x3f(v_e_1685_, v_report_boxed_1698_, v_a_1687_, v_a_1688_, v_a_1689_, v_a_1690_, v_a_1691_, v_a_1692_, v_a_1693_, v_a_1694_, v_a_1695_, v_a_1696_);
v_res_1699_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1699_, 0, _res.v0);
}
lean_dec(v_a_1696_);
lean_dec_ref(v_a_1695_);
lean_dec(v_a_1694_);
lean_dec_ref(v_a_1693_);
lean_dec(v_a_1692_);
lean_dec_ref(v_a_1691_);
lean_dec(v_a_1690_);
lean_dec_ref(v_a_1689_);
lean_dec(v_a_1688_);
lean_dec(v_a_1687_);
return v_res_1699_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_isMul___redArg(lean_object* v_e_1700_, lean_object* v_a_1701_, lean_object* v_a_1702_, lean_object* v_a_1703_, lean_object* v_a_1704_, lean_object* v_a_1705_, lean_object* v_a_1706_){
_start:
{
uint8_t v___x_1708_; lean_object* v___y_1709_; uint8_t v___y_1710_; 
v___x_1708_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_isMul_x3f___redArg(v_e_1700_, v___x_1708_, v_a_1701_, v_a_1702_, v_a_1703_, v_a_1704_, v_a_1705_, v_a_1706_);
v___y_1709_ = _res.v0;
v___y_1710_ = _res.v1;
}
if (v___y_1710_ == 0)
{
if (!lean_is_scalar(v___y_1709_))
{
uint8_t v___x_1713_; uint8_t v_tag_1714_; lean_object* v___x_1715_; 
lean_dec_ref_known(v___y_1709_, 1);
v___x_1713_ = 1;
v_tag_1714_ = 0;
v___x_1715_ = lean_box(v___x_1713_);
struct lean_results_1 _res = {v___x_1715_, v_tag_1714_};
return _res;
}
else
{
uint8_t v_tag_1711_; lean_object* v___x_1712_; 
v_tag_1711_ = 0;
v___x_1712_ = lean_box(v___x_1708_);
struct lean_results_1 _res = {v___x_1712_, v_tag_1711_};
return _res;
}
}
else
{
uint8_t v_tag_1716_; 
v_tag_1716_ = 1;
struct lean_results_1 _res = {v___y_1709_, v_tag_1716_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isMul___redArg___boxed(lean_object* v_e_1717_, lean_object* v_a_1718_, lean_object* v_a_1719_, lean_object* v_a_1720_, lean_object* v_a_1721_, lean_object* v_a_1722_, lean_object* v_a_1723_, lean_object* v_a_1724_){
_start:
{
lean_object* v_res_1725_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_isMul___redArg(v_e_1717_, v_a_1718_, v_a_1719_, v_a_1720_, v_a_1721_, v_a_1722_, v_a_1723_);
v_res_1725_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1725_, 0, _res.v0);
}
lean_dec(v_a_1723_);
lean_dec_ref(v_a_1722_);
lean_dec(v_a_1721_);
lean_dec_ref(v_a_1720_);
lean_dec(v_a_1719_);
lean_dec_ref(v_a_1718_);
return v_res_1725_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_isMul(lean_object* v_e_1726_, lean_object* v_a_1727_, lean_object* v_a_1728_, lean_object* v_a_1729_, lean_object* v_a_1730_, lean_object* v_a_1731_, lean_object* v_a_1732_, lean_object* v_a_1733_, lean_object* v_a_1734_, lean_object* v_a_1735_, lean_object* v_a_1736_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_isMul___redArg(v_e_1726_, v_a_1731_, v_a_1732_, v_a_1733_, v_a_1734_, v_a_1735_, v_a_1736_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isMul___boxed(lean_object* v_e_1740_, lean_object* v_a_1741_, lean_object* v_a_1742_, lean_object* v_a_1743_, lean_object* v_a_1744_, lean_object* v_a_1745_, lean_object* v_a_1746_, lean_object* v_a_1747_, lean_object* v_a_1748_, lean_object* v_a_1749_, lean_object* v_a_1750_, lean_object* v_a_1751_){
_start:
{
lean_object* v_res_1752_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_isMul(v_e_1740_, v_a_1741_, v_a_1742_, v_a_1743_, v_a_1744_, v_a_1745_, v_a_1746_, v_a_1747_, v_a_1748_, v_a_1749_, v_a_1750_);
v_res_1752_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1752_, 0, _res.v0);
}
lean_dec(v_a_1750_);
lean_dec_ref(v_a_1749_);
lean_dec(v_a_1748_);
lean_dec_ref(v_a_1747_);
lean_dec(v_a_1746_);
lean_dec_ref(v_a_1745_);
lean_dec(v_a_1744_);
lean_dec_ref(v_a_1743_);
lean_dec(v_a_1742_);
lean_dec(v_a_1741_);
return v_res_1752_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_addMonomial___closed__0(void){
_start:
{
lean_object* v___x_1753_; lean_object* v___x_1754_; 
v___x_1753_ = lean_unsigned_to_nat(1u);
v___x_1754_ = lean_nat_to_int(v___x_1753_);
return v___x_1754_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_addMonomial___closed__2(void){
_start:
{
lean_object* v___x_1756_; lean_object* v___x_1757_; 
v___x_1756_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_addMonomial___closed__1));
v___x_1757_ = l_Lean_stringToMessageData(v___x_1756_);
return v___x_1757_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_addMonomial___closed__4(void){
_start:
{
lean_object* v___x_1759_; lean_object* v___x_1760_; 
v___x_1759_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_addMonomial___closed__3));
v___x_1760_ = l_Lean_stringToMessageData(v___x_1759_);
return v___x_1760_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_addMonomial(lean_object* v_e_1761_, lean_object* v_p_1762_, lean_object* v_a_1763_, lean_object* v_a_1764_, lean_object* v_a_1765_, lean_object* v_a_1766_, lean_object* v_a_1767_, lean_object* v_a_1768_, lean_object* v_a_1769_, lean_object* v_a_1770_, lean_object* v_a_1771_, lean_object* v_a_1772_){
_start:
{
lean_object* v___y_1775_; lean_object* v___y_1776_; lean_object* v___y_1777_; lean_object* v___y_1778_; lean_object* v___y_1779_; lean_object* v___y_1780_; lean_object* v___y_1781_; lean_object* v___y_1782_; lean_object* v___y_1783_; lean_object* v___y_1784_; uint8_t v___x_1792_; lean_object* v___y_1793_; uint8_t v___y_1794_; 
v___x_1792_ = 1;
lean_inc_ref(v_e_1761_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_isMul_x3f___redArg(v_e_1761_, v___x_1792_, v_a_1767_, v_a_1768_, v_a_1769_, v_a_1770_, v_a_1771_, v_a_1772_);
v___y_1793_ = _res.v0;
v___y_1794_ = _res.v1;
}
if (v___y_1794_ == 0)
{
if (lean_obj_tag(v___y_1793_) == 1)
{
lean_object* v_val_1795_; lean_object* v_fst_1796_; lean_object* v_snd_1797_; lean_object* v___x_1798_; 
lean_dec_ref(v_e_1761_);
v_val_1795_ = lean_ctor_get(v___y_1793_, 0);
lean_inc(v_val_1795_);
lean_dec_ref_known(v___y_1793_, 1);
v_fst_1796_ = lean_ctor_get(v_val_1795_, 0);
lean_inc(v_fst_1796_);
v_snd_1797_ = lean_ctor_get(v_val_1795_, 1);
lean_inc(v_snd_1797_);
lean_dec(v_val_1795_);
v___x_1798_ = lean_grind_cutsat_mk_var(v_snd_1797_, v_a_1763_, v_a_1764_, v_a_1765_, v_a_1766_, v_a_1767_, v_a_1768_, v_a_1769_, v_a_1770_, v_a_1771_, v_a_1772_);
if (lean_ptr_tag(v___x_1798_) == 0)
{
lean_object* v_a_1799_; lean_object* v___x_1800_; uint8_t v_tag_1801_; 
v_a_1799_ = lean_ctor_get(v___x_1798_, 0);
lean_inc(v_a_1799_);
lean_dec_ref_known(v___x_1798_, 1);
v___x_1800_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1800_, 0, v_fst_1796_);
lean_ctor_set(v___x_1800_, 1, v_a_1799_);
lean_ctor_set(v___x_1800_, 2, v_p_1762_);
v_tag_1801_ = 0;
struct lean_results_1 _res = {v___x_1800_, v_tag_1801_};
return _res;
}
else
{
lean_object* v_a_1802_; uint8_t v_tag_1803_; 
lean_dec(v_fst_1796_);
lean_dec_ref(v_p_1762_);
v_a_1802_ = lean_ctor_get(v___x_1798_, 0);
lean_inc(v_a_1802_);
lean_dec_ref_known(v___x_1798_, 1);
v_tag_1803_ = 1;
struct lean_results_1 _res = {v_a_1802_, v_tag_1803_};
return _res;
}
}
else
{
lean_object* v___y_1804_; uint8_t v___y_1805_; 
lean_dec(v___y_1793_);
lean_inc_ref(v_e_1761_);
{
struct lean_results_1 _res = l_Lean_Meta_getIntValue_x3f(v_e_1761_, v_a_1769_, v_a_1770_, v_a_1771_, v_a_1772_);
v___y_1804_ = _res.v0;
v___y_1805_ = _res.v1;
}
if (v___y_1805_ == 0)
{
if (lean_obj_tag(v___y_1804_) == 1)
{
lean_object* v_val_1806_; lean_object* v___x_1808_; uint8_t v_isShared_1809_; uint8_t v_isSharedCheck_1827_; 
v_val_1806_ = lean_ctor_get(v___y_1804_, 0);
v_isSharedCheck_1827_ = !lean_is_exclusive(v___y_1804_);
if (v_isSharedCheck_1827_ == 0)
{
v___x_1808_ = v___y_1804_;
v_isShared_1809_ = v_isSharedCheck_1827_;
goto v_resetjp_1807_;
}
else
{
lean_inc(v_val_1806_);
lean_dec(v___y_1804_);
v___x_1808_ = lean_box(0);
v_isShared_1809_ = v_isSharedCheck_1827_;
goto v_resetjp_1807_;
}
v_resetjp_1807_:
{
uint8_t v___x_1810_; 
v___x_1810_ = l_Int_Internal_Linear_Poly_isZero(v_p_1762_);
if (v___x_1810_ == 0)
{
lean_object* v___x_1811_; lean_object* v___x_1812_; lean_object* v___x_1813_; lean_object* v___x_1814_; lean_object* v___x_1815_; lean_object* v___y_1816_; uint8_t v___y_1817_; 
lean_del_object(v___x_1808_);
lean_dec(v_val_1806_);
v___x_1811_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_addMonomial___closed__2, &l_Lean_Meta_Grind_Arith_Cutsat_addMonomial___closed__2_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_addMonomial___closed__2);
lean_inc_ref(v_e_1761_);
v___x_1812_ = l_Lean_indentExpr(v_e_1761_);
v___x_1813_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1813_, 0, v___x_1811_);
lean_ctor_set(v___x_1813_, 1, v___x_1812_);
v___x_1814_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_addMonomial___closed__4, &l_Lean_Meta_Grind_Arith_Cutsat_addMonomial___closed__4_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_addMonomial___closed__4);
v___x_1815_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1815_, 0, v___x_1813_);
lean_ctor_set(v___x_1815_, 1, v___x_1814_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getConfig___redArg(v_a_1767_);
v___y_1816_ = _res.v0;
v___y_1817_ = _res.v1;
}
if (v___y_1817_ == 0)
{
uint8_t v_verbose_1818_; 
v_verbose_1818_ = lean_ctor_get_uint8(v___y_1816_, 0);
lean_dec(v___y_1816_);
if (v_verbose_1818_ == 0)
{
lean_dec_ref_known(v___x_1815_, 2);
v___y_1775_ = v_a_1763_;
v___y_1776_ = v_a_1764_;
v___y_1777_ = v_a_1765_;
v___y_1778_ = v_a_1766_;
v___y_1779_ = v_a_1767_;
v___y_1780_ = v_a_1768_;
v___y_1781_ = v_a_1769_;
v___y_1782_ = v_a_1770_;
v___y_1783_ = v_a_1771_;
v___y_1784_ = v_a_1772_;
goto v___jp_1774_;
}
else
{
lean_object* v___y_1819_; uint8_t v___y_1820_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reportIssue(v___x_1815_, v_a_1767_, v_a_1768_, v_a_1769_, v_a_1770_, v_a_1771_, v_a_1772_);
v___y_1819_ = _res.v0;
v___y_1820_ = _res.v1;
}
if (v___y_1820_ == 0)
{
lean_dec(v___y_1819_);
v___y_1775_ = v_a_1763_;
v___y_1776_ = v_a_1764_;
v___y_1777_ = v_a_1765_;
v___y_1778_ = v_a_1766_;
v___y_1779_ = v_a_1767_;
v___y_1780_ = v_a_1768_;
v___y_1781_ = v_a_1769_;
v___y_1782_ = v_a_1770_;
v___y_1783_ = v_a_1771_;
v___y_1784_ = v_a_1772_;
goto v___jp_1774_;
}
else
{
uint8_t v_tag_1821_; 
lean_dec_ref(v_p_1762_);
lean_dec_ref(v_e_1761_);
v_tag_1821_ = 1;
struct lean_results_1 _res = {v___y_1819_, v_tag_1821_};
return _res;
}
}
}
else
{
uint8_t v_tag_1822_; 
lean_dec_ref_known(v___x_1815_, 2);
lean_dec_ref(v_p_1762_);
lean_dec_ref(v_e_1761_);
v_tag_1822_ = 1;
struct lean_results_1 _res = {v___y_1816_, v_tag_1822_};
return _res;
}
}
else
{
lean_object* v___x_1824_; 
lean_dec_ref(v_p_1762_);
lean_dec_ref(v_e_1761_);
if (v_isShared_1809_ == 0)
{
lean_ctor_set_tag(v___x_1808_, 0);
v___x_1824_ = v___x_1808_;
goto v_reusejp_1823_;
}
else
{
lean_object* v_reuseFailAlloc_1826_; 
v_reuseFailAlloc_1826_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1826_, 0, v_val_1806_);
v___x_1824_ = v_reuseFailAlloc_1826_;
goto v_reusejp_1823_;
}
v_reusejp_1823_:
{
uint8_t v_tag_1825_; 
v_tag_1825_ = 0;
struct lean_results_1 _res = {v___x_1824_, v_tag_1825_};
return _res;
}
}
}
}
else
{
lean_dec(v___y_1804_);
v___y_1775_ = v_a_1763_;
v___y_1776_ = v_a_1764_;
v___y_1777_ = v_a_1765_;
v___y_1778_ = v_a_1766_;
v___y_1779_ = v_a_1767_;
v___y_1780_ = v_a_1768_;
v___y_1781_ = v_a_1769_;
v___y_1782_ = v_a_1770_;
v___y_1783_ = v_a_1771_;
v___y_1784_ = v_a_1772_;
goto v___jp_1774_;
}
}
else
{
uint8_t v_tag_1828_; 
lean_dec_ref(v_p_1762_);
lean_dec_ref(v_e_1761_);
v_tag_1828_ = 1;
struct lean_results_1 _res = {v___y_1804_, v_tag_1828_};
return _res;
}
}
}
else
{
uint8_t v_tag_1829_; 
lean_dec_ref(v_p_1762_);
lean_dec_ref(v_e_1761_);
v_tag_1829_ = 1;
struct lean_results_1 _res = {v___y_1793_, v_tag_1829_};
return _res;
}
v___jp_1774_:
{
lean_object* v___x_1785_; 
v___x_1785_ = lean_grind_cutsat_mk_var(v_e_1761_, v___y_1775_, v___y_1776_, v___y_1777_, v___y_1778_, v___y_1779_, v___y_1780_, v___y_1781_, v___y_1782_, v___y_1783_, v___y_1784_);
if (lean_ptr_tag(v___x_1785_) == 0)
{
lean_object* v_a_1786_; lean_object* v___x_1787_; lean_object* v___x_1788_; uint8_t v_tag_1789_; 
v_a_1786_ = lean_ctor_get(v___x_1785_, 0);
lean_inc(v_a_1786_);
lean_dec_ref_known(v___x_1785_, 1);
v___x_1787_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_addMonomial___closed__0, &l_Lean_Meta_Grind_Arith_Cutsat_addMonomial___closed__0_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_addMonomial___closed__0);
v___x_1788_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1788_, 0, v___x_1787_);
lean_ctor_set(v___x_1788_, 1, v_a_1786_);
lean_ctor_set(v___x_1788_, 2, v_p_1762_);
v_tag_1789_ = 0;
struct lean_results_1 _res = {v___x_1788_, v_tag_1789_};
return _res;
}
else
{
lean_object* v_a_1790_; uint8_t v_tag_1791_; 
lean_dec_ref(v_p_1762_);
v_a_1790_ = lean_ctor_get(v___x_1785_, 0);
lean_inc(v_a_1790_);
lean_dec_ref_known(v___x_1785_, 1);
v_tag_1791_ = 1;
struct lean_results_1 _res = {v_a_1790_, v_tag_1791_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_addMonomial___boxed(lean_object* v_e_1830_, lean_object* v_p_1831_, lean_object* v_a_1832_, lean_object* v_a_1833_, lean_object* v_a_1834_, lean_object* v_a_1835_, lean_object* v_a_1836_, lean_object* v_a_1837_, lean_object* v_a_1838_, lean_object* v_a_1839_, lean_object* v_a_1840_, lean_object* v_a_1841_, lean_object* v_a_1842_){
_start:
{
lean_object* v_res_1843_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_addMonomial(v_e_1830_, v_p_1831_, v_a_1832_, v_a_1833_, v_a_1834_, v_a_1835_, v_a_1836_, v_a_1837_, v_a_1838_, v_a_1839_, v_a_1840_, v_a_1841_);
v_res_1843_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1843_, 0, _res.v0);
}
lean_dec(v_a_1841_);
lean_dec_ref(v_a_1840_);
lean_dec(v_a_1839_);
lean_dec_ref(v_a_1838_);
lean_dec(v_a_1837_);
lean_dec_ref(v_a_1836_);
lean_dec(v_a_1835_);
lean_dec_ref(v_a_1834_);
lean_dec(v_a_1833_);
lean_dec(v_a_1832_);
return v_res_1843_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_toPoly_go(lean_object* v_e_1844_, lean_object* v_p_1845_, lean_object* v_a_1846_, lean_object* v_a_1847_, lean_object* v_a_1848_, lean_object* v_a_1849_, lean_object* v_a_1850_, lean_object* v_a_1851_, lean_object* v_a_1852_, lean_object* v_a_1853_, lean_object* v_a_1854_, lean_object* v_a_1855_){
_start:
{
uint8_t v___x_1857_; lean_object* v___y_1858_; uint8_t v___y_1859_; 
v___x_1857_ = 1;
lean_inc_ref(v_e_1844_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_isAdd_x3f___redArg(v_e_1844_, v___x_1857_, v_a_1850_, v_a_1851_, v_a_1852_, v_a_1853_, v_a_1854_, v_a_1855_);
v___y_1858_ = _res.v0;
v___y_1859_ = _res.v1;
}
if (v___y_1859_ == 0)
{
if (lean_obj_tag(v___y_1858_) == 1)
{
lean_object* v_val_1860_; lean_object* v_fst_1861_; lean_object* v_snd_1862_; lean_object* v___y_1863_; uint8_t v___y_1864_; 
lean_dec_ref(v_e_1844_);
v_val_1860_ = lean_ctor_get(v___y_1858_, 0);
lean_inc(v_val_1860_);
lean_dec_ref_known(v___y_1858_, 1);
v_fst_1861_ = lean_ctor_get(v_val_1860_, 0);
lean_inc(v_fst_1861_);
v_snd_1862_ = lean_ctor_get(v_val_1860_, 1);
lean_inc(v_snd_1862_);
lean_dec(v_val_1860_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_addMonomial(v_snd_1862_, v_p_1845_, v_a_1846_, v_a_1847_, v_a_1848_, v_a_1849_, v_a_1850_, v_a_1851_, v_a_1852_, v_a_1853_, v_a_1854_, v_a_1855_);
v___y_1863_ = _res.v0;
v___y_1864_ = _res.v1;
}
if (v___y_1864_ == 0)
{
v_e_1844_ = v_fst_1861_;
v_p_1845_ = v___y_1863_;
goto _start;
}
else
{
lean_dec(v_fst_1861_);
struct lean_results_1 _res = {v___y_1863_, v___y_1864_};
return _res;
}
}
else
{
lean_dec(v___y_1858_);
return l_Lean_Meta_Grind_Arith_Cutsat_addMonomial(v_e_1844_, v_p_1845_, v_a_1846_, v_a_1847_, v_a_1848_, v_a_1849_, v_a_1850_, v_a_1851_, v_a_1852_, v_a_1853_, v_a_1854_, v_a_1855_);
}
}
else
{
uint8_t v_tag_1869_; 
lean_dec_ref(v_p_1845_);
lean_dec_ref(v_e_1844_);
v_tag_1869_ = 1;
struct lean_results_1 _res = {v___y_1858_, v_tag_1869_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_toPoly_go___boxed(lean_object* v_e_1870_, lean_object* v_p_1871_, lean_object* v_a_1872_, lean_object* v_a_1873_, lean_object* v_a_1874_, lean_object* v_a_1875_, lean_object* v_a_1876_, lean_object* v_a_1877_, lean_object* v_a_1878_, lean_object* v_a_1879_, lean_object* v_a_1880_, lean_object* v_a_1881_, lean_object* v_a_1882_){
_start:
{
lean_object* v_res_1883_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_toPoly_go(v_e_1870_, v_p_1871_, v_a_1872_, v_a_1873_, v_a_1874_, v_a_1875_, v_a_1876_, v_a_1877_, v_a_1878_, v_a_1879_, v_a_1880_, v_a_1881_);
v_res_1883_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1883_, 0, _res.v0);
}
lean_dec(v_a_1881_);
lean_dec_ref(v_a_1880_);
lean_dec(v_a_1879_);
lean_dec_ref(v_a_1878_);
lean_dec(v_a_1877_);
lean_dec_ref(v_a_1876_);
lean_dec(v_a_1875_);
lean_dec_ref(v_a_1874_);
lean_dec(v_a_1873_);
lean_dec(v_a_1872_);
return v_res_1883_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_toPoly___closed__0(void){
_start:
{
lean_object* v___x_1884_; lean_object* v___x_1885_; 
v___x_1884_ = lean_unsigned_to_nat(0u);
v___x_1885_ = lean_nat_to_int(v___x_1884_);
return v___x_1885_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_toPoly___closed__1(void){
_start:
{
lean_object* v___x_1886_; lean_object* v___x_1887_; 
v___x_1886_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_toPoly___closed__0, &l_Lean_Meta_Grind_Arith_Cutsat_toPoly___closed__0_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_toPoly___closed__0);
v___x_1887_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1887_, 0, v___x_1886_);
return v___x_1887_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_toPoly(lean_object* v_e_1888_, lean_object* v_a_1889_, lean_object* v_a_1890_, lean_object* v_a_1891_, lean_object* v_a_1892_, lean_object* v_a_1893_, lean_object* v_a_1894_, lean_object* v_a_1895_, lean_object* v_a_1896_, lean_object* v_a_1897_, lean_object* v_a_1898_){
_start:
{
uint8_t v___x_1900_; lean_object* v___y_1901_; uint8_t v___y_1902_; 
v___x_1900_ = 1;
lean_inc_ref(v_e_1888_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_isAdd_x3f___redArg(v_e_1888_, v___x_1900_, v_a_1893_, v_a_1894_, v_a_1895_, v_a_1896_, v_a_1897_, v_a_1898_);
v___y_1901_ = _res.v0;
v___y_1902_ = _res.v1;
}
if (v___y_1902_ == 0)
{
if (lean_obj_tag(v___y_1901_) == 1)
{
lean_object* v_val_1903_; lean_object* v_fst_1904_; lean_object* v_snd_1905_; lean_object* v___x_1906_; lean_object* v___y_1907_; uint8_t v___y_1908_; 
lean_dec_ref(v_e_1888_);
v_val_1903_ = lean_ctor_get(v___y_1901_, 0);
lean_inc(v_val_1903_);
lean_dec_ref_known(v___y_1901_, 1);
v_fst_1904_ = lean_ctor_get(v_val_1903_, 0);
lean_inc(v_fst_1904_);
v_snd_1905_ = lean_ctor_get(v_val_1903_, 1);
lean_inc(v_snd_1905_);
lean_dec(v_val_1903_);
v___x_1906_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_toPoly___closed__1, &l_Lean_Meta_Grind_Arith_Cutsat_toPoly___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_toPoly___closed__1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_addMonomial(v_snd_1905_, v___x_1906_, v_a_1889_, v_a_1890_, v_a_1891_, v_a_1892_, v_a_1893_, v_a_1894_, v_a_1895_, v_a_1896_, v_a_1897_, v_a_1898_);
v___y_1907_ = _res.v0;
v___y_1908_ = _res.v1;
}
if (v___y_1908_ == 0)
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_toPoly_go(v_fst_1904_, v___y_1907_, v_a_1889_, v_a_1890_, v_a_1891_, v_a_1892_, v_a_1893_, v_a_1894_, v_a_1895_, v_a_1896_, v_a_1897_, v_a_1898_);
}
else
{
lean_dec(v_fst_1904_);
struct lean_results_1 _res = {v___y_1907_, v___y_1908_};
return _res;
}
}
else
{
lean_object* v___x_1911_; 
lean_dec(v___y_1901_);
v___x_1911_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_toPoly___closed__1, &l_Lean_Meta_Grind_Arith_Cutsat_toPoly___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_toPoly___closed__1);
return l_Lean_Meta_Grind_Arith_Cutsat_addMonomial(v_e_1888_, v___x_1911_, v_a_1889_, v_a_1890_, v_a_1891_, v_a_1892_, v_a_1893_, v_a_1894_, v_a_1895_, v_a_1896_, v_a_1897_, v_a_1898_);
}
}
else
{
uint8_t v_tag_1914_; 
lean_dec_ref(v_e_1888_);
v_tag_1914_ = 1;
struct lean_results_1 _res = {v___y_1901_, v_tag_1914_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_toPoly___boxed(lean_object* v_e_1915_, lean_object* v_a_1916_, lean_object* v_a_1917_, lean_object* v_a_1918_, lean_object* v_a_1919_, lean_object* v_a_1920_, lean_object* v_a_1921_, lean_object* v_a_1922_, lean_object* v_a_1923_, lean_object* v_a_1924_, lean_object* v_a_1925_, lean_object* v_a_1926_){
_start:
{
lean_object* v_res_1927_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_toPoly(v_e_1915_, v_a_1916_, v_a_1917_, v_a_1918_, v_a_1919_, v_a_1920_, v_a_1921_, v_a_1922_, v_a_1923_, v_a_1924_, v_a_1925_);
v_res_1927_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1927_, 0, _res.v0);
}
lean_dec(v_a_1925_);
lean_dec_ref(v_a_1924_);
lean_dec(v_a_1923_);
lean_dec_ref(v_a_1922_);
lean_dec(v_a_1921_);
lean_dec_ref(v_a_1920_);
lean_dec(v_a_1919_);
lean_dec_ref(v_a_1918_);
lean_dec(v_a_1917_);
lean_dec(v_a_1916_);
return v_res_1927_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg(lean_object* v_e_1943_, lean_object* v_a_1944_, lean_object* v_a_1945_, lean_object* v_a_1946_, lean_object* v_a_1947_){
_start:
{
lean_object* v___y_1953_; uint8_t v___y_1954_; 
lean_inc_ref(v_e_1943_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_1943_, v_a_1945_);
v___y_1953_ = _res.v0;
v___y_1954_ = _res.v1;
}
if (v___y_1954_ == 0)
{
lean_object* v___x_1955_; uint8_t v___x_1956_; 
v___x_1955_ = l_Lean_Expr_cleanupAnnotations(v___y_1953_);
lean_dec(v___y_1953_);
v___x_1956_ = l_Lean_Expr_isApp(v___x_1955_);
if (v___x_1956_ == 0)
{
lean_dec_ref(v___x_1955_);
lean_dec_ref(v_e_1943_);
goto v___jp_1949_;
}
else
{
lean_object* v___x_1957_; uint8_t v___x_1958_; 
v___x_1957_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1955_);
v___x_1958_ = l_Lean_Expr_isApp(v___x_1957_);
if (v___x_1958_ == 0)
{
lean_dec_ref(v___x_1957_);
lean_dec_ref(v___x_1955_);
lean_dec_ref(v_e_1943_);
goto v___jp_1949_;
}
else
{
lean_object* v___x_1959_; uint8_t v___x_1960_; 
v___x_1959_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1957_);
v___x_1960_ = l_Lean_Expr_isApp(v___x_1959_);
if (v___x_1960_ == 0)
{
lean_dec_ref(v___x_1959_);
lean_dec_ref(v___x_1957_);
lean_dec_ref(v___x_1955_);
lean_dec_ref(v_e_1943_);
goto v___jp_1949_;
}
else
{
lean_object* v_arg_1961_; lean_object* v___x_1962_; lean_object* v___x_1963_; uint8_t v___x_1964_; 
v_arg_1961_ = lean_ctor_get(v___x_1957_, 1);
lean_inc_ref(v_arg_1961_);
lean_dec_ref(v___x_1957_);
v___x_1962_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1959_);
v___x_1963_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg___closed__2));
v___x_1964_ = l_Lean_Expr_isConstOf(v___x_1962_, v___x_1963_);
if (v___x_1964_ == 0)
{
lean_object* v___x_1965_; uint8_t v___x_1966_; 
v___x_1965_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg___closed__5));
v___x_1966_ = l_Lean_Expr_isConstOf(v___x_1962_, v___x_1965_);
if (v___x_1966_ == 0)
{
uint8_t v___x_1967_; 
lean_dec_ref(v_e_1943_);
v___x_1967_ = l_Lean_Expr_isApp(v___x_1962_);
if (v___x_1967_ == 0)
{
lean_dec_ref(v___x_1962_);
lean_dec_ref(v_arg_1961_);
lean_dec_ref(v___x_1959_);
lean_dec_ref(v___x_1955_);
goto v___jp_1949_;
}
else
{
lean_object* v___x_1968_; uint8_t v___x_1969_; 
v___x_1968_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1962_);
lean_dec_ref(v___x_1962_);
v___x_1969_ = l_Lean_Expr_isApp(v___x_1968_);
if (v___x_1969_ == 0)
{
lean_dec_ref(v___x_1968_);
lean_dec_ref(v_arg_1961_);
lean_dec_ref(v___x_1959_);
lean_dec_ref(v___x_1955_);
goto v___jp_1949_;
}
else
{
lean_object* v___x_1970_; uint8_t v___x_1971_; 
v___x_1970_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1968_);
lean_dec_ref(v___x_1968_);
v___x_1971_ = l_Lean_Expr_isApp(v___x_1970_);
if (v___x_1971_ == 0)
{
lean_dec_ref(v___x_1970_);
lean_dec_ref(v_arg_1961_);
lean_dec_ref(v___x_1959_);
lean_dec_ref(v___x_1955_);
goto v___jp_1949_;
}
else
{
lean_object* v_arg_1972_; lean_object* v___x_1973_; lean_object* v___x_1974_; uint8_t v___x_1975_; 
v_arg_1972_ = lean_ctor_get(v___x_1959_, 1);
lean_inc_ref(v_arg_1972_);
lean_dec_ref(v___x_1959_);
v___x_1973_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1970_);
lean_dec_ref(v___x_1970_);
v___x_1974_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isNonlinearTerm___closed__11));
v___x_1975_ = l_Lean_Expr_isConstOf(v___x_1973_, v___x_1974_);
if (v___x_1975_ == 0)
{
lean_object* v___x_1976_; uint8_t v___x_1977_; 
lean_dec_ref(v_arg_1961_);
lean_dec_ref(v___x_1955_);
v___x_1976_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg___closed__8));
v___x_1977_ = l_Lean_Expr_isConstOf(v___x_1973_, v___x_1976_);
if (v___x_1977_ == 0)
{
lean_object* v___x_1978_; uint8_t v___x_1979_; 
v___x_1978_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_isAdd_x3f___redArg___closed__2));
v___x_1979_ = l_Lean_Expr_isConstOf(v___x_1973_, v___x_1978_);
lean_dec_ref(v___x_1973_);
if (v___x_1979_ == 0)
{
lean_dec_ref(v_arg_1972_);
goto v___jp_1949_;
}
else
{
return l_Lean_Meta_Structural_isInstHAddInt___redArg(v_arg_1972_, v_a_1945_);
}
}
else
{
lean_dec_ref(v___x_1973_);
return l_Lean_Meta_Structural_isInstHSubInt___redArg(v_arg_1972_, v_a_1945_);
}
}
else
{
lean_object* v_arg_1984_; lean_object* v___y_1985_; uint8_t v___y_1986_; 
lean_dec_ref(v___x_1973_);
v_arg_1984_ = lean_ctor_get(v___x_1955_, 1);
lean_inc_ref(v_arg_1984_);
lean_dec_ref(v___x_1955_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHMulInt___redArg(v_arg_1972_, v_a_1945_);
v___y_1985_ = _res.v0;
v___y_1986_ = _res.v1;
}
if (v___y_1986_ == 0)
{
uint8_t v___x_1987_; 
v___x_1987_ = lean_unbox(v___y_1985_);
if (v___x_1987_ == 0)
{
lean_dec_ref(v_arg_1984_);
lean_dec_ref(v_arg_1961_);
struct lean_results_1 _res = {v___y_1985_, v___y_1986_};
return _res;
}
else
{
lean_object* v___y_1988_; uint8_t v___y_1989_; 
lean_dec(v___y_1985_);
{
struct lean_results_1 _res = l_Lean_Meta_isIntValue(v_arg_1961_, v_a_1944_, v_a_1945_, v_a_1946_, v_a_1947_);
v___y_1988_ = _res.v0;
v___y_1989_ = _res.v1;
}
if (v___y_1989_ == 0)
{
uint8_t v___x_1990_; 
v___x_1990_ = lean_unbox(v___y_1988_);
if (v___x_1990_ == 0)
{
lean_dec(v___y_1988_);
return l_Lean_Meta_isIntValue(v_arg_1984_, v_a_1944_, v_a_1945_, v_a_1946_, v_a_1947_);
}
else
{
lean_dec_ref(v_arg_1984_);
struct lean_results_1 _res = {v___y_1988_, v___y_1989_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_1984_);
struct lean_results_1 _res = {v___y_1988_, v___y_1989_};
return _res;
}
}
}
else
{
lean_dec_ref(v_arg_1984_);
lean_dec_ref(v_arg_1961_);
struct lean_results_1 _res = {v___y_1985_, v___y_1986_};
return _res;
}
}
}
}
}
}
else
{
lean_dec_ref(v___x_1962_);
lean_dec_ref(v_arg_1961_);
lean_dec_ref(v___x_1959_);
lean_dec_ref(v___x_1955_);
return l_Lean_Meta_isIntValue(v_e_1943_, v_a_1944_, v_a_1945_, v_a_1946_, v_a_1947_);
}
}
else
{
lean_dec_ref(v___x_1962_);
lean_dec_ref(v___x_1959_);
lean_dec_ref(v___x_1955_);
lean_dec_ref(v_e_1943_);
return l_Lean_Meta_Structural_isInstNegInt___redArg(v_arg_1961_, v_a_1945_);
}
}
}
}
}
else
{
uint8_t v_tag_1997_; 
lean_dec_ref(v_e_1943_);
v_tag_1997_ = 1;
struct lean_results_1 _res = {v___y_1953_, v_tag_1997_};
return _res;
}
v___jp_1949_:
{
uint8_t v___x_1950_; uint8_t v_tag_1951_; lean_object* v___x_1952_; 
v___x_1950_ = 0;
v_tag_1951_ = 0;
v___x_1952_ = lean_box(v___x_1950_);
struct lean_results_1 _res = {v___x_1952_, v_tag_1951_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg___boxed(lean_object* v_e_1998_, lean_object* v_a_1999_, lean_object* v_a_2000_, lean_object* v_a_2001_, lean_object* v_a_2002_, lean_object* v_a_2003_){
_start:
{
lean_object* v_res_2004_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg(v_e_1998_, v_a_1999_, v_a_2000_, v_a_2001_, v_a_2002_);
v_res_2004_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2004_, 0, _res.v0);
}
lean_dec(v_a_2002_);
lean_dec_ref(v_a_2001_);
lean_dec(v_a_2000_);
lean_dec_ref(v_a_1999_);
return v_res_2004_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith(lean_object* v_e_2005_, lean_object* v_a_2006_, lean_object* v_a_2007_, lean_object* v_a_2008_, lean_object* v_a_2009_, lean_object* v_a_2010_, lean_object* v_a_2011_, lean_object* v_a_2012_, lean_object* v_a_2013_, lean_object* v_a_2014_, lean_object* v_a_2015_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg(v_e_2005_, v_a_2012_, v_a_2013_, v_a_2014_, v_a_2015_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___boxed(lean_object* v_e_2019_, lean_object* v_a_2020_, lean_object* v_a_2021_, lean_object* v_a_2022_, lean_object* v_a_2023_, lean_object* v_a_2024_, lean_object* v_a_2025_, lean_object* v_a_2026_, lean_object* v_a_2027_, lean_object* v_a_2028_, lean_object* v_a_2029_, lean_object* v_a_2030_){
_start:
{
lean_object* v_res_2031_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith(v_e_2019_, v_a_2020_, v_a_2021_, v_a_2022_, v_a_2023_, v_a_2024_, v_a_2025_, v_a_2026_, v_a_2027_, v_a_2028_, v_a_2029_);
v_res_2031_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2031_, 0, _res.v0);
}
lean_dec(v_a_2029_);
lean_dec_ref(v_a_2028_);
lean_dec(v_a_2027_);
lean_dec_ref(v_a_2026_);
lean_dec(v_a_2025_);
lean_dec_ref(v_a_2024_);
lean_dec(v_a_2023_);
lean_dec_ref(v_a_2022_);
lean_dec(v_a_2021_);
lean_dec(v_a_2020_);
return v_res_2031_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_toPoly_x3f_monomial_x3f(lean_object* v_e_2032_, lean_object* v_p_2033_, lean_object* v_a_2034_, lean_object* v_a_2035_, lean_object* v_a_2036_, lean_object* v_a_2037_, lean_object* v_a_2038_, lean_object* v_a_2039_, lean_object* v_a_2040_, lean_object* v_a_2041_, lean_object* v_a_2042_, lean_object* v_a_2043_){
_start:
{
uint8_t v___x_2045_; lean_object* v___y_2046_; uint8_t v___y_2047_; 
v___x_2045_ = 1;
lean_inc_ref(v_e_2032_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_isMul_x3f___redArg(v_e_2032_, v___x_2045_, v_a_2038_, v_a_2039_, v_a_2040_, v_a_2041_, v_a_2042_, v_a_2043_);
v___y_2046_ = _res.v0;
v___y_2047_ = _res.v1;
}
if (v___y_2047_ == 0)
{
if (lean_obj_tag(v___y_2046_) == 1)
{
lean_object* v_val_2048_; lean_object* v___x_2050_; uint8_t v_isShared_2051_; uint8_t v_isSharedCheck_2074_; 
lean_dec_ref(v_e_2032_);
v_val_2048_ = lean_ctor_get(v___y_2046_, 0);
v_isSharedCheck_2074_ = !lean_is_exclusive(v___y_2046_);
if (v_isSharedCheck_2074_ == 0)
{
v___x_2050_ = v___y_2046_;
v_isShared_2051_ = v_isSharedCheck_2074_;
goto v_resetjp_2049_;
}
else
{
lean_inc(v_val_2048_);
lean_dec(v___y_2046_);
v___x_2050_ = lean_box(0);
v_isShared_2051_ = v_isSharedCheck_2074_;
goto v_resetjp_2049_;
}
v_resetjp_2049_:
{
lean_object* v_fst_2052_; lean_object* v_snd_2053_; lean_object* v___y_2054_; uint8_t v___y_2055_; 
v_fst_2052_ = lean_ctor_get(v_val_2048_, 0);
lean_inc(v_fst_2052_);
v_snd_2053_ = lean_ctor_get(v_val_2048_, 1);
lean_inc_n(v_snd_2053_, 2);
lean_dec(v_val_2048_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg(v_snd_2053_, v_a_2040_, v_a_2041_, v_a_2042_, v_a_2043_);
v___y_2054_ = _res.v0;
v___y_2055_ = _res.v1;
}
if (v___y_2055_ == 0)
{
lean_object* v___x_2059_; uint8_t v___x_2060_; 
v___x_2059_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_toPoly___closed__0, &l_Lean_Meta_Grind_Arith_Cutsat_toPoly___closed__0_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_toPoly___closed__0);
v___x_2060_ = lean_int_dec_eq(v_fst_2052_, v___x_2059_);
if (v___x_2060_ == 0)
{
lean_object* v___x_2061_; uint8_t v___x_2062_; 
v___x_2061_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_addMonomial___closed__0, &l_Lean_Meta_Grind_Arith_Cutsat_addMonomial___closed__0_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_addMonomial___closed__0);
v___x_2062_ = lean_int_dec_eq(v_fst_2052_, v___x_2061_);
if (v___x_2062_ == 0)
{
uint8_t v___x_2063_; 
v___x_2063_ = lean_unbox(v___y_2054_);
lean_dec(v___y_2054_);
if (v___x_2063_ == 0)
{
lean_object* v___x_2064_; 
v___x_2064_ = lean_grind_cutsat_mk_var(v_snd_2053_, v_a_2034_, v_a_2035_, v_a_2036_, v_a_2037_, v_a_2038_, v_a_2039_, v_a_2040_, v_a_2041_, v_a_2042_, v_a_2043_);
if (lean_ptr_tag(v___x_2064_) == 0)
{
lean_object* v_a_2065_; lean_object* v___x_2066_; lean_object* v___x_2068_; 
v_a_2065_ = lean_ctor_get(v___x_2064_, 0);
lean_inc(v_a_2065_);
lean_dec_ref_known(v___x_2064_, 1);
v___x_2066_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2066_, 0, v_fst_2052_);
lean_ctor_set(v___x_2066_, 1, v_a_2065_);
lean_ctor_set(v___x_2066_, 2, v_p_2033_);
if (v_isShared_2051_ == 0)
{
lean_ctor_set(v___x_2050_, 0, v___x_2066_);
v___x_2068_ = v___x_2050_;
goto v_reusejp_2067_;
}
else
{
lean_object* v_reuseFailAlloc_2070_; 
v_reuseFailAlloc_2070_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2070_, 0, v___x_2066_);
v___x_2068_ = v_reuseFailAlloc_2070_;
goto v_reusejp_2067_;
}
v_reusejp_2067_:
{
uint8_t v_tag_2069_; 
v_tag_2069_ = 0;
struct lean_results_1 _res = {v___x_2068_, v_tag_2069_};
return _res;
}
}
else
{
lean_object* v_a_2071_; uint8_t v_tag_2072_; 
lean_dec(v_fst_2052_);
lean_del_object(v___x_2050_);
lean_dec_ref(v_p_2033_);
v_a_2071_ = lean_ctor_get(v___x_2064_, 0);
lean_inc(v_a_2071_);
lean_dec_ref_known(v___x_2064_, 1);
v_tag_2072_ = 1;
struct lean_results_1 _res = {v_a_2071_, v_tag_2072_};
return _res;
}
}
else
{
lean_dec(v_snd_2053_);
lean_dec(v_fst_2052_);
lean_del_object(v___x_2050_);
lean_dec_ref(v_p_2033_);
goto v___jp_2056_;
}
}
else
{
lean_dec(v___y_2054_);
lean_dec(v_snd_2053_);
lean_dec(v_fst_2052_);
lean_del_object(v___x_2050_);
lean_dec_ref(v_p_2033_);
goto v___jp_2056_;
}
}
else
{
lean_dec(v___y_2054_);
lean_dec(v_snd_2053_);
lean_dec(v_fst_2052_);
lean_del_object(v___x_2050_);
lean_dec_ref(v_p_2033_);
goto v___jp_2056_;
}
v___jp_2056_:
{
lean_object* v___x_2057_; uint8_t v_tag_2058_; 
v___x_2057_ = lean_box(0);
v_tag_2058_ = 0;
struct lean_results_1 _res = {v___x_2057_, v_tag_2058_};
return _res;
}
}
else
{
uint8_t v_tag_2073_; 
lean_dec(v_snd_2053_);
lean_dec(v_fst_2052_);
lean_del_object(v___x_2050_);
lean_dec_ref(v_p_2033_);
v_tag_2073_ = 1;
struct lean_results_1 _res = {v___y_2054_, v_tag_2073_};
return _res;
}
}
}
else
{
lean_object* v___y_2075_; uint8_t v___y_2076_; 
lean_dec(v___y_2046_);
lean_inc_ref(v_e_2032_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_isLinearArith___redArg(v_e_2032_, v_a_2040_, v_a_2041_, v_a_2042_, v_a_2043_);
v___y_2075_ = _res.v0;
v___y_2076_ = _res.v1;
}
if (v___y_2076_ == 0)
{
uint8_t v___x_2077_; 
v___x_2077_ = lean_unbox(v___y_2075_);
lean_dec(v___y_2075_);
if (v___x_2077_ == 0)
{
lean_object* v___x_2078_; 
v___x_2078_ = lean_grind_cutsat_mk_var(v_e_2032_, v_a_2034_, v_a_2035_, v_a_2036_, v_a_2037_, v_a_2038_, v_a_2039_, v_a_2040_, v_a_2041_, v_a_2042_, v_a_2043_);
if (lean_ptr_tag(v___x_2078_) == 0)
{
lean_object* v_a_2079_; lean_object* v___x_2081_; uint8_t v_isShared_2082_; uint8_t v_isSharedCheck_2089_; 
v_a_2079_ = lean_ctor_get(v___x_2078_, 0);
v_isSharedCheck_2089_ = !lean_is_exclusive(v___x_2078_);
if (v_isSharedCheck_2089_ == 0)
{
v___x_2081_ = v___x_2078_;
v_isShared_2082_ = v_isSharedCheck_2089_;
goto v_resetjp_2080_;
}
else
{
lean_inc(v_a_2079_);
lean_dec(v___x_2078_);
v___x_2081_ = lean_box(0);
v_isShared_2082_ = v_isSharedCheck_2089_;
goto v_resetjp_2080_;
}
v_resetjp_2080_:
{
lean_object* v___x_2083_; lean_object* v___x_2084_; lean_object* v___x_2086_; 
v___x_2083_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_addMonomial___closed__0, &l_Lean_Meta_Grind_Arith_Cutsat_addMonomial___closed__0_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_addMonomial___closed__0);
v___x_2084_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2084_, 0, v___x_2083_);
lean_ctor_set(v___x_2084_, 1, v_a_2079_);
lean_ctor_set(v___x_2084_, 2, v_p_2033_);
if (v_isShared_2082_ == 0)
{
lean_ctor_set_tag(v___x_2081_, 1);
lean_ctor_set(v___x_2081_, 0, v___x_2084_);
v___x_2086_ = v___x_2081_;
goto v_reusejp_2085_;
}
else
{
lean_object* v_reuseFailAlloc_2088_; 
v_reuseFailAlloc_2088_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2088_, 0, v___x_2084_);
v___x_2086_ = v_reuseFailAlloc_2088_;
goto v_reusejp_2085_;
}
v_reusejp_2085_:
{
uint8_t v_tag_2087_; 
v_tag_2087_ = 0;
struct lean_results_1 _res = {v___x_2086_, v_tag_2087_};
return _res;
}
}
}
else
{
lean_object* v_a_2090_; uint8_t v_tag_2091_; 
lean_dec_ref(v_p_2033_);
v_a_2090_ = lean_ctor_get(v___x_2078_, 0);
lean_inc(v_a_2090_);
lean_dec_ref_known(v___x_2078_, 1);
v_tag_2091_ = 1;
struct lean_results_1 _res = {v_a_2090_, v_tag_2091_};
return _res;
}
}
else
{
lean_object* v___x_2092_; uint8_t v_tag_2093_; 
lean_dec_ref(v_p_2033_);
lean_dec_ref(v_e_2032_);
v___x_2092_ = lean_box(0);
v_tag_2093_ = 0;
struct lean_results_1 _res = {v___x_2092_, v_tag_2093_};
return _res;
}
}
else
{
uint8_t v_tag_2094_; 
lean_dec_ref(v_p_2033_);
lean_dec_ref(v_e_2032_);
v_tag_2094_ = 1;
struct lean_results_1 _res = {v___y_2075_, v_tag_2094_};
return _res;
}
}
}
else
{
uint8_t v_tag_2095_; 
lean_dec_ref(v_p_2033_);
lean_dec_ref(v_e_2032_);
v_tag_2095_ = 1;
struct lean_results_1 _res = {v___y_2046_, v_tag_2095_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_toPoly_x3f_monomial_x3f___boxed(lean_object* v_e_2096_, lean_object* v_p_2097_, lean_object* v_a_2098_, lean_object* v_a_2099_, lean_object* v_a_2100_, lean_object* v_a_2101_, lean_object* v_a_2102_, lean_object* v_a_2103_, lean_object* v_a_2104_, lean_object* v_a_2105_, lean_object* v_a_2106_, lean_object* v_a_2107_, lean_object* v_a_2108_){
_start:
{
lean_object* v_res_2109_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_toPoly_x3f_monomial_x3f(v_e_2096_, v_p_2097_, v_a_2098_, v_a_2099_, v_a_2100_, v_a_2101_, v_a_2102_, v_a_2103_, v_a_2104_, v_a_2105_, v_a_2106_, v_a_2107_);
v_res_2109_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2109_, 0, _res.v0);
}
lean_dec(v_a_2107_);
lean_dec_ref(v_a_2106_);
lean_dec(v_a_2105_);
lean_dec_ref(v_a_2104_);
lean_dec(v_a_2103_);
lean_dec_ref(v_a_2102_);
lean_dec(v_a_2101_);
lean_dec_ref(v_a_2100_);
lean_dec(v_a_2099_);
lean_dec(v_a_2098_);
return v_res_2109_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_toPoly_x3f_go(lean_object* v_e_2110_, lean_object* v_p_2111_, lean_object* v_a_2112_, lean_object* v_a_2113_, lean_object* v_a_2114_, lean_object* v_a_2115_, lean_object* v_a_2116_, lean_object* v_a_2117_, lean_object* v_a_2118_, lean_object* v_a_2119_, lean_object* v_a_2120_, lean_object* v_a_2121_){
_start:
{
uint8_t v___x_2123_; lean_object* v___y_2124_; uint8_t v___y_2125_; 
v___x_2123_ = 1;
lean_inc_ref(v_e_2110_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_isAdd_x3f___redArg(v_e_2110_, v___x_2123_, v_a_2116_, v_a_2117_, v_a_2118_, v_a_2119_, v_a_2120_, v_a_2121_);
v___y_2124_ = _res.v0;
v___y_2125_ = _res.v1;
}
if (v___y_2125_ == 0)
{
if (lean_obj_tag(v___y_2124_) == 1)
{
lean_object* v_val_2126_; lean_object* v_fst_2127_; lean_object* v_snd_2128_; lean_object* v___y_2129_; uint8_t v___y_2130_; 
lean_dec_ref(v_e_2110_);
v_val_2126_ = lean_ctor_get(v___y_2124_, 0);
lean_inc(v_val_2126_);
lean_dec_ref_known(v___y_2124_, 1);
v_fst_2127_ = lean_ctor_get(v_val_2126_, 0);
lean_inc(v_fst_2127_);
v_snd_2128_ = lean_ctor_get(v_val_2126_, 1);
lean_inc(v_snd_2128_);
lean_dec(v_val_2126_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_toPoly_x3f_monomial_x3f(v_snd_2128_, v_p_2111_, v_a_2112_, v_a_2113_, v_a_2114_, v_a_2115_, v_a_2116_, v_a_2117_, v_a_2118_, v_a_2119_, v_a_2120_, v_a_2121_);
v___y_2129_ = _res.v0;
v___y_2130_ = _res.v1;
}
if (v___y_2130_ == 0)
{
if (lean_obj_tag(v___y_2129_) == 1)
{
lean_object* v_val_2131_; 
v_val_2131_ = lean_ctor_get(v___y_2129_, 0);
lean_inc(v_val_2131_);
lean_dec_ref_known(v___y_2129_, 1);
v_e_2110_ = v_fst_2127_;
v_p_2111_ = v_val_2131_;
goto _start;
}
else
{
lean_object* v___x_2134_; uint8_t v_tag_2135_; 
lean_dec(v___y_2129_);
lean_dec(v_fst_2127_);
v___x_2134_ = lean_box(0);
v_tag_2135_ = 0;
struct lean_results_1 _res = {v___x_2134_, v_tag_2135_};
return _res;
}
}
else
{
lean_dec(v_fst_2127_);
struct lean_results_1 _res = {v___y_2129_, v___y_2130_};
return _res;
}
}
else
{
lean_dec(v___y_2124_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_toPoly_x3f_monomial_x3f(v_e_2110_, v_p_2111_, v_a_2112_, v_a_2113_, v_a_2114_, v_a_2115_, v_a_2116_, v_a_2117_, v_a_2118_, v_a_2119_, v_a_2120_, v_a_2121_);
}
}
else
{
uint8_t v_tag_2138_; 
lean_dec_ref(v_p_2111_);
lean_dec_ref(v_e_2110_);
v_tag_2138_ = 1;
struct lean_results_1 _res = {v___y_2124_, v_tag_2138_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_toPoly_x3f_go___boxed(lean_object* v_e_2139_, lean_object* v_p_2140_, lean_object* v_a_2141_, lean_object* v_a_2142_, lean_object* v_a_2143_, lean_object* v_a_2144_, lean_object* v_a_2145_, lean_object* v_a_2146_, lean_object* v_a_2147_, lean_object* v_a_2148_, lean_object* v_a_2149_, lean_object* v_a_2150_, lean_object* v_a_2151_){
_start:
{
lean_object* v_res_2152_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_toPoly_x3f_go(v_e_2139_, v_p_2140_, v_a_2141_, v_a_2142_, v_a_2143_, v_a_2144_, v_a_2145_, v_a_2146_, v_a_2147_, v_a_2148_, v_a_2149_, v_a_2150_);
v_res_2152_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2152_, 0, _res.v0);
}
lean_dec(v_a_2150_);
lean_dec_ref(v_a_2149_);
lean_dec(v_a_2148_);
lean_dec_ref(v_a_2147_);
lean_dec(v_a_2146_);
lean_dec_ref(v_a_2145_);
lean_dec(v_a_2144_);
lean_dec_ref(v_a_2143_);
lean_dec(v_a_2142_);
lean_dec(v_a_2141_);
return v_res_2152_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_toPoly_x3f(lean_object* v_e_2153_, lean_object* v_a_2154_, lean_object* v_a_2155_, lean_object* v_a_2156_, lean_object* v_a_2157_, lean_object* v_a_2158_, lean_object* v_a_2159_, lean_object* v_a_2160_, lean_object* v_a_2161_, lean_object* v_a_2162_, lean_object* v_a_2163_){
_start:
{
lean_object* v___y_2165_; uint8_t v___y_2166_; 
lean_inc_ref(v_e_2153_);
{
struct lean_results_1 _res = l_Lean_Meta_getIntValue_x3f(v_e_2153_, v_a_2160_, v_a_2161_, v_a_2162_, v_a_2163_);
v___y_2165_ = _res.v0;
v___y_2166_ = _res.v1;
}
if (v___y_2166_ == 0)
{
if (lean_obj_tag(v___y_2165_) == 1)
{
lean_object* v_val_2167_; lean_object* v___x_2169_; uint8_t v_isShared_2170_; uint8_t v_isSharedCheck_2176_; 
lean_dec_ref(v_e_2153_);
v_val_2167_ = lean_ctor_get(v___y_2165_, 0);
v_isSharedCheck_2176_ = !lean_is_exclusive(v___y_2165_);
if (v_isSharedCheck_2176_ == 0)
{
v___x_2169_ = v___y_2165_;
v_isShared_2170_ = v_isSharedCheck_2176_;
goto v_resetjp_2168_;
}
else
{
lean_inc(v_val_2167_);
lean_dec(v___y_2165_);
v___x_2169_ = lean_box(0);
v_isShared_2170_ = v_isSharedCheck_2176_;
goto v_resetjp_2168_;
}
v_resetjp_2168_:
{
lean_object* v___x_2171_; lean_object* v___x_2173_; 
v___x_2171_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2171_, 0, v_val_2167_);
if (v_isShared_2170_ == 0)
{
lean_ctor_set(v___x_2169_, 0, v___x_2171_);
v___x_2173_ = v___x_2169_;
goto v_reusejp_2172_;
}
else
{
lean_object* v_reuseFailAlloc_2175_; 
v_reuseFailAlloc_2175_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2175_, 0, v___x_2171_);
v___x_2173_ = v_reuseFailAlloc_2175_;
goto v_reusejp_2172_;
}
v_reusejp_2172_:
{
uint8_t v_tag_2174_; 
v_tag_2174_ = 0;
struct lean_results_1 _res = {v___x_2173_, v_tag_2174_};
return _res;
}
}
}
else
{
uint8_t v___x_2177_; lean_object* v___y_2178_; uint8_t v___y_2179_; 
lean_dec(v___y_2165_);
v___x_2177_ = 1;
lean_inc_ref(v_e_2153_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_isAdd_x3f___redArg(v_e_2153_, v___x_2177_, v_a_2158_, v_a_2159_, v_a_2160_, v_a_2161_, v_a_2162_, v_a_2163_);
v___y_2178_ = _res.v0;
v___y_2179_ = _res.v1;
}
if (v___y_2179_ == 0)
{
if (lean_obj_tag(v___y_2178_) == 1)
{
lean_object* v_val_2180_; lean_object* v_fst_2181_; lean_object* v_snd_2182_; lean_object* v___y_2183_; uint8_t v___y_2184_; 
lean_dec_ref(v_e_2153_);
v_val_2180_ = lean_ctor_get(v___y_2178_, 0);
lean_inc(v_val_2180_);
lean_dec_ref_known(v___y_2178_, 1);
v_fst_2181_ = lean_ctor_get(v_val_2180_, 0);
lean_inc(v_fst_2181_);
v_snd_2182_ = lean_ctor_get(v_val_2180_, 1);
lean_inc_n(v_snd_2182_, 2);
lean_dec(v_val_2180_);
{
struct lean_results_1 _res = l_Lean_Meta_getIntValue_x3f(v_snd_2182_, v_a_2160_, v_a_2161_, v_a_2162_, v_a_2163_);
v___y_2183_ = _res.v0;
v___y_2184_ = _res.v1;
}
if (v___y_2184_ == 0)
{
if (lean_obj_tag(v___y_2183_) == 1)
{
lean_object* v_val_2185_; lean_object* v___x_2187_; uint8_t v_isShared_2188_; uint8_t v_isSharedCheck_2198_; 
lean_dec(v_snd_2182_);
v_val_2185_ = lean_ctor_get(v___y_2183_, 0);
v_isSharedCheck_2198_ = !lean_is_exclusive(v___y_2183_);
if (v_isSharedCheck_2198_ == 0)
{
v___x_2187_ = v___y_2183_;
v_isShared_2188_ = v_isSharedCheck_2198_;
goto v_resetjp_2186_;
}
else
{
lean_inc(v_val_2185_);
lean_dec(v___y_2183_);
v___x_2187_ = lean_box(0);
v_isShared_2188_ = v_isSharedCheck_2198_;
goto v_resetjp_2186_;
}
v_resetjp_2186_:
{
lean_object* v___x_2189_; uint8_t v___x_2190_; 
v___x_2189_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_toPoly___closed__0, &l_Lean_Meta_Grind_Arith_Cutsat_toPoly___closed__0_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_toPoly___closed__0);
v___x_2190_ = lean_int_dec_eq(v_val_2185_, v___x_2189_);
if (v___x_2190_ == 0)
{
lean_object* v___x_2192_; 
if (v_isShared_2188_ == 0)
{
lean_ctor_set_tag(v___x_2187_, 0);
v___x_2192_ = v___x_2187_;
goto v_reusejp_2191_;
}
else
{
lean_object* v_reuseFailAlloc_2195_; 
v_reuseFailAlloc_2195_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2195_, 0, v_val_2185_);
v___x_2192_ = v_reuseFailAlloc_2195_;
goto v_reusejp_2191_;
}
v_reusejp_2191_:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_toPoly_x3f_go(v_fst_2181_, v___x_2192_, v_a_2154_, v_a_2155_, v_a_2156_, v_a_2157_, v_a_2158_, v_a_2159_, v_a_2160_, v_a_2161_, v_a_2162_, v_a_2163_);
}
}
else
{
lean_object* v___x_2196_; uint8_t v_tag_2197_; 
lean_del_object(v___x_2187_);
lean_dec(v_val_2185_);
lean_dec(v_fst_2181_);
v___x_2196_ = lean_box(0);
v_tag_2197_ = 0;
struct lean_results_1 _res = {v___x_2196_, v_tag_2197_};
return _res;
}
}
}
else
{
lean_object* v___x_2199_; lean_object* v___y_2200_; uint8_t v___y_2201_; 
lean_dec(v___y_2183_);
v___x_2199_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_toPoly___closed__1, &l_Lean_Meta_Grind_Arith_Cutsat_toPoly___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_toPoly___closed__1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_toPoly_x3f_monomial_x3f(v_snd_2182_, v___x_2199_, v_a_2154_, v_a_2155_, v_a_2156_, v_a_2157_, v_a_2158_, v_a_2159_, v_a_2160_, v_a_2161_, v_a_2162_, v_a_2163_);
v___y_2200_ = _res.v0;
v___y_2201_ = _res.v1;
}
if (v___y_2201_ == 0)
{
if (lean_obj_tag(v___y_2200_) == 1)
{
lean_object* v_val_2202_; 
v_val_2202_ = lean_ctor_get(v___y_2200_, 0);
lean_inc(v_val_2202_);
lean_dec_ref_known(v___y_2200_, 1);
return l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_toPoly_x3f_go(v_fst_2181_, v_val_2202_, v_a_2154_, v_a_2155_, v_a_2156_, v_a_2157_, v_a_2158_, v_a_2159_, v_a_2160_, v_a_2161_, v_a_2162_, v_a_2163_);
}
else
{
lean_object* v___x_2205_; uint8_t v_tag_2206_; 
lean_dec(v___y_2200_);
lean_dec(v_fst_2181_);
v___x_2205_ = lean_box(0);
v_tag_2206_ = 0;
struct lean_results_1 _res = {v___x_2205_, v_tag_2206_};
return _res;
}
}
else
{
lean_dec(v_fst_2181_);
struct lean_results_1 _res = {v___y_2200_, v___y_2201_};
return _res;
}
}
}
else
{
uint8_t v_tag_2207_; 
lean_dec(v_snd_2182_);
lean_dec(v_fst_2181_);
v_tag_2207_ = 1;
struct lean_results_1 _res = {v___y_2183_, v_tag_2207_};
return _res;
}
}
else
{
lean_object* v___x_2208_; 
lean_dec(v___y_2178_);
v___x_2208_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_toPoly___closed__1, &l_Lean_Meta_Grind_Arith_Cutsat_toPoly___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_toPoly___closed__1);
return l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var_0__Lean_Meta_Grind_Arith_Cutsat_toPoly_x3f_monomial_x3f(v_e_2153_, v___x_2208_, v_a_2154_, v_a_2155_, v_a_2156_, v_a_2157_, v_a_2158_, v_a_2159_, v_a_2160_, v_a_2161_, v_a_2162_, v_a_2163_);
}
}
else
{
uint8_t v_tag_2211_; 
lean_dec_ref(v_e_2153_);
v_tag_2211_ = 1;
struct lean_results_1 _res = {v___y_2178_, v_tag_2211_};
return _res;
}
}
}
else
{
uint8_t v_tag_2212_; 
lean_dec_ref(v_e_2153_);
v_tag_2212_ = 1;
struct lean_results_1 _res = {v___y_2165_, v_tag_2212_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_toPoly_x3f___boxed(lean_object* v_e_2213_, lean_object* v_a_2214_, lean_object* v_a_2215_, lean_object* v_a_2216_, lean_object* v_a_2217_, lean_object* v_a_2218_, lean_object* v_a_2219_, lean_object* v_a_2220_, lean_object* v_a_2221_, lean_object* v_a_2222_, lean_object* v_a_2223_, lean_object* v_a_2224_){
_start:
{
lean_object* v_res_2225_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_toPoly_x3f(v_e_2213_, v_a_2214_, v_a_2215_, v_a_2216_, v_a_2217_, v_a_2218_, v_a_2219_, v_a_2220_, v_a_2221_, v_a_2222_, v_a_2223_);
v_res_2225_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2225_, 0, _res.v0);
}
lean_dec(v_a_2223_);
lean_dec_ref(v_a_2222_);
lean_dec(v_a_2221_);
lean_dec_ref(v_a_2220_);
lean_dec(v_a_2219_);
lean_dec_ref(v_a_2218_);
lean_dec(v_a_2217_);
lean_dec_ref(v_a_2216_);
lean_dec(v_a_2215_);
lean_dec(v_a_2214_);
return v_res_2225_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Types(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_IntInstTesters(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_IntInstTesters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Types(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat(uint8_t builtin);
lean_object* initialize_Lean_Meta_IntInstTesters(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_IntInstTesters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var(builtin);
}
#ifdef __cplusplus
}
#endif
