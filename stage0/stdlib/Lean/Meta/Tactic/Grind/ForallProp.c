// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.ForallProp
// Imports: public import Init.Grind.Propagator import Init.Simproc import Init.Grind.Norm import Lean.Meta.Tactic.Grind.ForallAnd import Lean.Meta.Tactic.Grind.Internalize import Lean.Meta.Tactic.Grind.Anchor import Lean.Meta.Tactic.Grind.EqResolution import Lean.Meta.Tactic.Grind.SynthInstance public import Lean.Meta.Tactic.Grind.PropagatorAttr import Init.Grind.Lemmas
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
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Simp_Simprocs_add(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
struct lean_results_1 l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_constLevels_x21(lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_synthInstanceMeta_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAnd(lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
lean_object* l_Lean_mkLambda(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_mkOr(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_registerBuiltinSimproc(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Lean_mkSort(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_activateTheorem(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_mkEMatchTheoremWithKind_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_isEqFalse___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_isEqTrue___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_mkEqTrueProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_mkEqFalseProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_pushEqFalse___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_pushEqTrue___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_pushEqCore___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_alreadyInternalized___redArg(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getAnchorRefs___redArg(lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getAnchor(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Meta_Grind_AnchorRef_matches(lean_object*, uint64_t);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_name_append_index_after(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_forallImpAnd_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_expr_lift_loose_bvars(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkForall(lean_object*, uint8_t, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkNot(lean_object*);
lean_object* l_Lean_Meta_mkOfEqTrueCore(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkExpectedPropHint(lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getConfig___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_reportIssue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getGeneration___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getSymbolPriorities___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_mkEMatchTheoremUsingSingletonPatterns(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_eqResolution(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_addNewRawFact___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_updateLastTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_Expr_bvar___override(lean_object*);
lean_object* l_Lean_Expr_headBeta(lean_object*);
lean_object* l_Lean_Meta_mkOfEqFalseCore(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_registerBuiltinDownwardPropagator(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_Result_getProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_grind_preprocess(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_grind_internalize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Grind"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "eq_false_of_imp_eq_true"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(87, 135, 203, 106, 42, 89, 33, 54)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__3_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__4;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "imp_eq_of_eq_true_right"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__5_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__6_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__5_value),LEAN_SCALAR_PTR_LITERAL(142, 104, 37, 206, 110, 37, 230, 45)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__6_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__7;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "imp_eq_of_eq_true_left"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__8_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__9_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__9_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__8_value),LEAN_SCALAR_PTR_LITERAL(71, 219, 112, 102, 237, 48, 138, 234)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__9_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__10;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "imp_eq_of_eq_false_left"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__11 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__11_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__12_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__12_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__12_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__11_value),LEAN_SCALAR_PTR_LITERAL(71, 59, 221, 124, 3, 234, 184, 248)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__12 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__12_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__13;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateForallPropUp___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Meta_Grind_propagateForallPropUp___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateForallPropUp___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateForallPropUp___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateForallPropUp___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Meta_Grind_propagateForallPropUp___lam__0___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateForallPropUp___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateForallPropUp___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateForallPropUp___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_propagateForallPropUp_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_propagateForallPropUp_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Meta_Grind_propagateForallPropUp_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_propagateForallPropUp_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Grind_propagateForallPropUp_spec__0___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Meta_Grind_propagateForallPropUp_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_propagateForallPropUp_spec__0___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Grind_propagateForallPropUp_spec__0___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_propagateForallPropUp_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_propagateForallPropUp_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateForallPropUp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "forall_propagator"};
static const lean_object* l_Lean_Meta_Grind_propagateForallPropUp___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateForallPropUp___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateForallPropUp___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateForallPropUp___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateForallPropUp___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateForallPropUp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateForallPropUp___closed__1_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateForallPropUp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(91, 98, 167, 92, 43, 63, 200, 147)}};
static const lean_object* l_Lean_Meta_Grind_propagateForallPropUp___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateForallPropUp___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateForallPropUp___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateForallPropUp___closed__2;
static const lean_string_object l_Lean_Meta_Grind_propagateForallPropUp___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "grind"};
static const lean_object* l_Lean_Meta_Grind_propagateForallPropUp___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_propagateForallPropUp___closed__3_value;
static const lean_string_object l_Lean_Meta_Grind_propagateForallPropUp___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "debug"};
static const lean_object* l_Lean_Meta_Grind_propagateForallPropUp___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_propagateForallPropUp___closed__4_value;
static const lean_string_object l_Lean_Meta_Grind_propagateForallPropUp___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "forallPropagator"};
static const lean_object* l_Lean_Meta_Grind_propagateForallPropUp___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_propagateForallPropUp___closed__5_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateForallPropUp___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateForallPropUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateForallPropUp___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateForallPropUp___closed__6_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateForallPropUp___closed__4_value),LEAN_SCALAR_PTR_LITERAL(92, 174, 15, 22, 76, 124, 59, 78)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateForallPropUp___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateForallPropUp___closed__6_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateForallPropUp___closed__5_value),LEAN_SCALAR_PTR_LITERAL(62, 20, 227, 217, 136, 128, 93, 131)}};
static const lean_object* l_Lean_Meta_Grind_propagateForallPropUp___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_propagateForallPropUp___closed__6_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateForallPropUp___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateForallPropUp___closed__7;
static const lean_string_object l_Lean_Meta_Grind_propagateForallPropUp___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "q': "};
static const lean_object* l_Lean_Meta_Grind_propagateForallPropUp___closed__8 = (const lean_object*)&l_Lean_Meta_Grind_propagateForallPropUp___closed__8_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateForallPropUp___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateForallPropUp___closed__9;
static const lean_string_object l_Lean_Meta_Grind_propagateForallPropUp___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " for"};
static const lean_object* l_Lean_Meta_Grind_propagateForallPropUp___closed__10 = (const lean_object*)&l_Lean_Meta_Grind_propagateForallPropUp___closed__10_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateForallPropUp___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateForallPropUp___closed__11;
static const lean_string_object l_Lean_Meta_Grind_propagateForallPropUp___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "isEqTrue, "};
static const lean_object* l_Lean_Meta_Grind_propagateForallPropUp___closed__12 = (const lean_object*)&l_Lean_Meta_Grind_propagateForallPropUp___closed__12_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateForallPropUp___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateForallPropUp___closed__13;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateForallPropUp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateForallPropUp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_propagateForallPropUp_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_propagateForallPropUp_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_mkEMatchTheoremWithKind_x27_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_mkEMatchTheoremWithKind_x27_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_mkEMatchTheoremWithKind_x27_x3f___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_mkEMatchTheoremWithKind_x27_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_mkEMatchTheoremWithKind_x27_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_beq___at___00__private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isNewPat_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_beq___at___00__private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isNewPat_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isNewPat_spec__1(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isNewPat_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isNewPat(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isNewPat___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_getOrigin___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "local"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_getOrigin___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_getOrigin___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_getOrigin___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_getOrigin___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(120, 104, 189, 185, 38, 81, 44, 71)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_getOrigin___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_getOrigin___redArg___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_getOrigin___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "eq_true"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_getOrigin___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_getOrigin___redArg___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_getOrigin___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_getOrigin___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(50, 213, 255, 45, 151, 209, 83, 175)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_getOrigin___redArg___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_getOrigin___redArg___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_getOrigin___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_getOrigin___redArg___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_getOrigin___redArg___closed__4_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_getOrigin___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "mp"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_getOrigin___redArg___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_getOrigin___redArg___closed__5_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_getOrigin___redArg___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_getOrigin___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_getOrigin___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_getOrigin___redArg___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_getOrigin___redArg___closed__5_value),LEAN_SCALAR_PTR_LITERAL(183, 66, 254, 161, 210, 133, 94, 78)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_getOrigin___redArg___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_getOrigin___redArg___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_getOrigin___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_getOrigin___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_getOrigin(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_getOrigin___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_Grind_checkAnchorRefsEMatchTheoremProof_spec__0(uint64_t, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_Grind_checkAnchorRefsEMatchTheoremProof_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_checkAnchorRefsEMatchTheoremProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_checkAnchorRefsEMatchTheoremProof___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_addLocalEMatchTheorems_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_addLocalEMatchTheorems_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_addLocalEMatchTheorems___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "failed to create E-match local theorem for"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_addLocalEMatchTheorems___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_addLocalEMatchTheorems___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_addLocalEMatchTheorems___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_addLocalEMatchTheorems___closed__1;
static const lean_array_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_addLocalEMatchTheorems___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_addLocalEMatchTheorems___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_addLocalEMatchTheorems___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_addLocalEMatchTheorems___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 8}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_addLocalEMatchTheorems___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_addLocalEMatchTheorems___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_addLocalEMatchTheorems(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_addLocalEMatchTheorems___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateForallPropDown___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "eqResolution"};
static const lean_object* l_Lean_Meta_Grind_propagateForallPropDown___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateForallPropDown___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateForallPropDown___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateForallPropUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateForallPropDown___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateForallPropDown___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateForallPropDown___closed__0_value),LEAN_SCALAR_PTR_LITERAL(69, 23, 253, 34, 8, 106, 124, 207)}};
static const lean_object* l_Lean_Meta_Grind_propagateForallPropDown___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateForallPropDown___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateForallPropDown___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateForallPropDown___closed__2;
static const lean_string_object l_Lean_Meta_Grind_propagateForallPropDown___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l_Lean_Meta_Grind_propagateForallPropDown___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_propagateForallPropDown___closed__3_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateForallPropDown___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateForallPropDown___closed__4;
static const lean_string_object l_Lean_Meta_Grind_propagateForallPropDown___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Exists"};
static const lean_object* l_Lean_Meta_Grind_propagateForallPropDown___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_propagateForallPropDown___closed__5_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateForallPropDown___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateForallPropDown___closed__5_value),LEAN_SCALAR_PTR_LITERAL(65, 29, 48, 135, 199, 176, 149, 70)}};
static const lean_object* l_Lean_Meta_Grind_propagateForallPropDown___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_propagateForallPropDown___closed__6_value;
static const lean_string_object l_Lean_Meta_Grind_propagateForallPropDown___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "of_forall_eq_false"};
static const lean_object* l_Lean_Meta_Grind_propagateForallPropDown___closed__7 = (const lean_object*)&l_Lean_Meta_Grind_propagateForallPropDown___closed__7_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateForallPropDown___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateForallPropDown___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateForallPropDown___closed__8_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateForallPropDown___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateForallPropDown___closed__8_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateForallPropDown___closed__7_value),LEAN_SCALAR_PTR_LITERAL(173, 140, 239, 244, 206, 215, 220, 192)}};
static const lean_object* l_Lean_Meta_Grind_propagateForallPropDown___closed__8 = (const lean_object*)&l_Lean_Meta_Grind_propagateForallPropDown___closed__8_value;
static const lean_string_object l_Lean_Meta_Grind_propagateForallPropDown___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "eq_true_of_imp_eq_false"};
static const lean_object* l_Lean_Meta_Grind_propagateForallPropDown___closed__9 = (const lean_object*)&l_Lean_Meta_Grind_propagateForallPropDown___closed__9_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateForallPropDown___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateForallPropDown___closed__10_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateForallPropDown___closed__10_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateForallPropDown___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateForallPropDown___closed__10_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateForallPropDown___closed__9_value),LEAN_SCALAR_PTR_LITERAL(78, 202, 44, 200, 3, 215, 155, 153)}};
static const lean_object* l_Lean_Meta_Grind_propagateForallPropDown___closed__10 = (const lean_object*)&l_Lean_Meta_Grind_propagateForallPropDown___closed__10_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateForallPropDown___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateForallPropDown___closed__11;
static const lean_string_object l_Lean_Meta_Grind_propagateForallPropDown___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "eq_false_of_imp_eq_false"};
static const lean_object* l_Lean_Meta_Grind_propagateForallPropDown___closed__12 = (const lean_object*)&l_Lean_Meta_Grind_propagateForallPropDown___closed__12_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateForallPropDown___closed__13_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateForallPropDown___closed__13_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateForallPropDown___closed__13_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateForallPropDown___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateForallPropDown___closed__13_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateForallPropDown___closed__12_value),LEAN_SCALAR_PTR_LITERAL(224, 133, 152, 168, 210, 40, 234, 100)}};
static const lean_object* l_Lean_Meta_Grind_propagateForallPropDown___closed__13 = (const lean_object*)&l_Lean_Meta_Grind_propagateForallPropDown___closed__13_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateForallPropDown___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateForallPropDown___closed__14;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateForallPropDown(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateForallPropDown___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateExistsDown___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Not"};
static const lean_object* l_Lean_Meta_Grind_propagateExistsDown___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateExistsDown___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateExistsDown___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateExistsDown___closed__0_value),LEAN_SCALAR_PTR_LITERAL(185, 11, 203, 55, 27, 192, 137, 230)}};
static const lean_object* l_Lean_Meta_Grind_propagateExistsDown___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateExistsDown___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateExistsDown___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateExistsDown___closed__2;
static lean_once_cell_t l_Lean_Meta_Grind_propagateExistsDown___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateExistsDown___closed__3;
static const lean_string_object l_Lean_Meta_Grind_propagateExistsDown___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "x"};
static const lean_object* l_Lean_Meta_Grind_propagateExistsDown___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_propagateExistsDown___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateExistsDown___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateExistsDown___closed__4_value),LEAN_SCALAR_PTR_LITERAL(243, 101, 181, 186, 114, 114, 131, 189)}};
static const lean_object* l_Lean_Meta_Grind_propagateExistsDown___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_propagateExistsDown___closed__5_value;
static const lean_string_object l_Lean_Meta_Grind_propagateExistsDown___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "forall_not_of_not_exists"};
static const lean_object* l_Lean_Meta_Grind_propagateExistsDown___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_propagateExistsDown___closed__6_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateExistsDown___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateExistsDown___closed__6_value),LEAN_SCALAR_PTR_LITERAL(64, 176, 52, 188, 216, 118, 163, 15)}};
static const lean_object* l_Lean_Meta_Grind_propagateExistsDown___closed__7 = (const lean_object*)&l_Lean_Meta_Grind_propagateExistsDown___closed__7_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateExistsDown(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateExistsDown___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateExistsDown___regBuiltin_Lean_Meta_Grind_propagateExistsDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_ForallProp_1871237267____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateExistsDown___regBuiltin_Lean_Meta_Grind_propagateExistsDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_ForallProp_1871237267____hygCtx___hyg_9____boxed(lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isForallOrNot_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "a"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isForallOrNot_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isForallOrNot_x3f___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isForallOrNot_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isForallOrNot_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(247, 80, 99, 121, 74, 33, 203, 108)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isForallOrNot_x3f___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isForallOrNot_x3f___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isForallOrNot_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "False"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isForallOrNot_x3f___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isForallOrNot_x3f___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isForallOrNot_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isForallOrNot_x3f___closed__2_value),LEAN_SCALAR_PTR_LITERAL(227, 122, 176, 177, 50, 175, 152, 12)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isForallOrNot_x3f___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isForallOrNot_x3f___closed__3_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isForallOrNot_x3f___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isForallOrNot_x3f___closed__4;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isForallOrNot_x3f(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isForallOrNot_x3f___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_simpForall___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_simpForall___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_simpForall_spec__0_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_simpForall_spec__0_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_simpForall_spec__0_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_simpForall_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_simpForall_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_simpForall_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_Grind_simpForall___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 2}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Grind_simpForall___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_simpForall___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_simpForall___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Or"};
static const lean_object* l_Lean_Meta_Grind_simpForall___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_simpForall___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Grind_simpForall___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_simpForall___closed__1_value),LEAN_SCALAR_PTR_LITERAL(34, 237, 162, 225, 217, 98, 205, 196)}};
static const lean_object* l_Lean_Meta_Grind_simpForall___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_simpForall___closed__2_value;
static const lean_string_object l_Lean_Meta_Grind_simpForall___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "forall_forall_or"};
static const lean_object* l_Lean_Meta_Grind_simpForall___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_simpForall___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Grind_simpForall___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_simpForall___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_simpForall___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_simpForall___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_simpForall___closed__4_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_simpForall___closed__3_value),LEAN_SCALAR_PTR_LITERAL(117, 112, 166, 94, 237, 48, 167, 129)}};
static const lean_object* l_Lean_Meta_Grind_simpForall___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_simpForall___closed__4_value;
static const lean_string_object l_Lean_Meta_Grind_simpForall___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "forall_or_forall"};
static const lean_object* l_Lean_Meta_Grind_simpForall___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_simpForall___closed__5_value;
static const lean_ctor_object l_Lean_Meta_Grind_simpForall___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_simpForall___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_simpForall___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_simpForall___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_simpForall___closed__6_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_simpForall___closed__5_value),LEAN_SCALAR_PTR_LITERAL(121, 14, 212, 131, 198, 226, 199, 154)}};
static const lean_object* l_Lean_Meta_Grind_simpForall___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_simpForall___closed__6_value;
static const lean_string_object l_Lean_Meta_Grind_simpForall___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "True"};
static const lean_object* l_Lean_Meta_Grind_simpForall___closed__7 = (const lean_object*)&l_Lean_Meta_Grind_simpForall___closed__7_value;
static const lean_ctor_object l_Lean_Meta_Grind_simpForall___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_simpForall___closed__7_value),LEAN_SCALAR_PTR_LITERAL(78, 21, 103, 131, 118, 13, 187, 164)}};
static const lean_object* l_Lean_Meta_Grind_simpForall___closed__8 = (const lean_object*)&l_Lean_Meta_Grind_simpForall___closed__8_value;
static lean_once_cell_t l_Lean_Meta_Grind_simpForall___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_simpForall___closed__9;
static const lean_string_object l_Lean_Meta_Grind_simpForall___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "imp_self_eq"};
static const lean_object* l_Lean_Meta_Grind_simpForall___closed__10 = (const lean_object*)&l_Lean_Meta_Grind_simpForall___closed__10_value;
static const lean_ctor_object l_Lean_Meta_Grind_simpForall___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_simpForall___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_simpForall___closed__11_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_simpForall___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_simpForall___closed__11_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_simpForall___closed__10_value),LEAN_SCALAR_PTR_LITERAL(166, 96, 8, 70, 216, 37, 74, 175)}};
static const lean_object* l_Lean_Meta_Grind_simpForall___closed__11 = (const lean_object*)&l_Lean_Meta_Grind_simpForall___closed__11_value;
static lean_once_cell_t l_Lean_Meta_Grind_simpForall___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_simpForall___closed__12;
static const lean_string_object l_Lean_Meta_Grind_simpForall___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "implies_true"};
static const lean_object* l_Lean_Meta_Grind_simpForall___closed__13 = (const lean_object*)&l_Lean_Meta_Grind_simpForall___closed__13_value;
static const lean_ctor_object l_Lean_Meta_Grind_simpForall___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_simpForall___closed__13_value),LEAN_SCALAR_PTR_LITERAL(104, 135, 195, 91, 224, 240, 122, 198)}};
static const lean_object* l_Lean_Meta_Grind_simpForall___closed__14 = (const lean_object*)&l_Lean_Meta_Grind_simpForall___closed__14_value;
static const lean_string_object l_Lean_Meta_Grind_simpForall___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "imp_false_eq"};
static const lean_object* l_Lean_Meta_Grind_simpForall___closed__15 = (const lean_object*)&l_Lean_Meta_Grind_simpForall___closed__15_value;
static const lean_ctor_object l_Lean_Meta_Grind_simpForall___closed__16_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_simpForall___closed__16_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_simpForall___closed__16_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_simpForall___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_simpForall___closed__16_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_simpForall___closed__15_value),LEAN_SCALAR_PTR_LITERAL(217, 93, 174, 85, 201, 7, 0, 65)}};
static const lean_object* l_Lean_Meta_Grind_simpForall___closed__16 = (const lean_object*)&l_Lean_Meta_Grind_simpForall___closed__16_value;
static lean_once_cell_t l_Lean_Meta_Grind_simpForall___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_simpForall___closed__17;
static const lean_string_object l_Lean_Meta_Grind_simpForall___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "true_imp_eq"};
static const lean_object* l_Lean_Meta_Grind_simpForall___closed__18 = (const lean_object*)&l_Lean_Meta_Grind_simpForall___closed__18_value;
static const lean_ctor_object l_Lean_Meta_Grind_simpForall___closed__19_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_simpForall___closed__19_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_simpForall___closed__19_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_simpForall___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_simpForall___closed__19_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_simpForall___closed__18_value),LEAN_SCALAR_PTR_LITERAL(20, 154, 121, 57, 70, 129, 111, 154)}};
static const lean_object* l_Lean_Meta_Grind_simpForall___closed__19 = (const lean_object*)&l_Lean_Meta_Grind_simpForall___closed__19_value;
static lean_once_cell_t l_Lean_Meta_Grind_simpForall___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_simpForall___closed__20;
static const lean_string_object l_Lean_Meta_Grind_simpForall___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "false_imp_eq"};
static const lean_object* l_Lean_Meta_Grind_simpForall___closed__21 = (const lean_object*)&l_Lean_Meta_Grind_simpForall___closed__21_value;
static const lean_ctor_object l_Lean_Meta_Grind_simpForall___closed__22_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_simpForall___closed__22_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_simpForall___closed__22_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_simpForall___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_simpForall___closed__22_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_simpForall___closed__21_value),LEAN_SCALAR_PTR_LITERAL(127, 143, 249, 102, 140, 8, 231, 12)}};
static const lean_object* l_Lean_Meta_Grind_simpForall___closed__22 = (const lean_object*)&l_Lean_Meta_Grind_simpForall___closed__22_value;
static lean_once_cell_t l_Lean_Meta_Grind_simpForall___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_simpForall___closed__23;
static const lean_string_object l_Lean_Meta_Grind_simpForall___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "intro"};
static const lean_object* l_Lean_Meta_Grind_simpForall___closed__24 = (const lean_object*)&l_Lean_Meta_Grind_simpForall___closed__24_value;
static const lean_ctor_object l_Lean_Meta_Grind_simpForall___closed__25_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_simpForall___closed__7_value),LEAN_SCALAR_PTR_LITERAL(78, 21, 103, 131, 118, 13, 187, 164)}};
static const lean_ctor_object l_Lean_Meta_Grind_simpForall___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_simpForall___closed__25_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_simpForall___closed__24_value),LEAN_SCALAR_PTR_LITERAL(177, 152, 123, 219, 220, 182, 189, 250)}};
static const lean_object* l_Lean_Meta_Grind_simpForall___closed__25 = (const lean_object*)&l_Lean_Meta_Grind_simpForall___closed__25_value;
static lean_once_cell_t l_Lean_Meta_Grind_simpForall___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_simpForall___closed__26;
static const lean_string_object l_Lean_Meta_Grind_simpForall___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "forall_true"};
static const lean_object* l_Lean_Meta_Grind_simpForall___closed__27 = (const lean_object*)&l_Lean_Meta_Grind_simpForall___closed__27_value;
static const lean_ctor_object l_Lean_Meta_Grind_simpForall___closed__28_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_simpForall___closed__28_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_simpForall___closed__28_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_simpForall___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_simpForall___closed__28_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_simpForall___closed__27_value),LEAN_SCALAR_PTR_LITERAL(87, 243, 84, 112, 33, 203, 156, 65)}};
static const lean_object* l_Lean_Meta_Grind_simpForall___closed__28 = (const lean_object*)&l_Lean_Meta_Grind_simpForall___closed__28_value;
static lean_once_cell_t l_Lean_Meta_Grind_simpForall___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_simpForall___closed__29;
static lean_once_cell_t l_Lean_Meta_Grind_simpForall___closed__30_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_simpForall___closed__30;
static lean_once_cell_t l_Lean_Meta_Grind_simpForall___closed__31_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_simpForall___closed__31;
static const lean_string_object l_Lean_Meta_Grind_simpForall___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "forall_false"};
static const lean_object* l_Lean_Meta_Grind_simpForall___closed__32 = (const lean_object*)&l_Lean_Meta_Grind_simpForall___closed__32_value;
static const lean_ctor_object l_Lean_Meta_Grind_simpForall___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_simpForall___closed__32_value),LEAN_SCALAR_PTR_LITERAL(12, 96, 31, 202, 138, 131, 44, 134)}};
static const lean_object* l_Lean_Meta_Grind_simpForall___closed__33 = (const lean_object*)&l_Lean_Meta_Grind_simpForall___closed__33_value;
static lean_once_cell_t l_Lean_Meta_Grind_simpForall___closed__34_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_simpForall___closed__34;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_simpForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_simpForall___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_simpForall_spec__0_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_simpForall_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_simpForall_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_simpForall_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpForall_declare__35___closed__0_00___x40_Lean_Meta_Tactic_Grind_ForallProp_200448206____hygCtx___hyg_12__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpForall_declare__35___closed__0_00___x40_Lean_Meta_Tactic_Grind_ForallProp_200448206____hygCtx___hyg_12_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpForall_declare__35___closed__0_00___x40_Lean_Meta_Tactic_Grind_ForallProp_200448206____hygCtx___hyg_12__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpForall_declare__35___closed__1_00___x40_Lean_Meta_Tactic_Grind_ForallProp_200448206____hygCtx___hyg_12__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "simpForall"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpForall_declare__35___closed__1_00___x40_Lean_Meta_Tactic_Grind_ForallProp_200448206____hygCtx___hyg_12_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpForall_declare__35___closed__1_00___x40_Lean_Meta_Tactic_Grind_ForallProp_200448206____hygCtx___hyg_12__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpForall_declare__35___closed__2_00___x40_Lean_Meta_Tactic_Grind_ForallProp_200448206____hygCtx___hyg_12__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpForall_declare__35___closed__2_00___x40_Lean_Meta_Tactic_Grind_ForallProp_200448206____hygCtx___hyg_12__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpForall_declare__35___closed__2_00___x40_Lean_Meta_Tactic_Grind_ForallProp_200448206____hygCtx___hyg_12__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpForall_declare__35___closed__0_00___x40_Lean_Meta_Tactic_Grind_ForallProp_200448206____hygCtx___hyg_12__value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpForall_declare__35___closed__2_00___x40_Lean_Meta_Tactic_Grind_ForallProp_200448206____hygCtx___hyg_12__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpForall_declare__35___closed__2_00___x40_Lean_Meta_Tactic_Grind_ForallProp_200448206____hygCtx___hyg_12__value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__1_value),LEAN_SCALAR_PTR_LITERAL(160, 56, 216, 97, 9, 85, 52, 211)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpForall_declare__35___closed__2_00___x40_Lean_Meta_Tactic_Grind_ForallProp_200448206____hygCtx___hyg_12__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpForall_declare__35___closed__2_00___x40_Lean_Meta_Tactic_Grind_ForallProp_200448206____hygCtx___hyg_12__value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpForall_declare__35___closed__1_00___x40_Lean_Meta_Tactic_Grind_ForallProp_200448206____hygCtx___hyg_12__value),LEAN_SCALAR_PTR_LITERAL(207, 161, 230, 164, 57, 132, 181, 21)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpForall_declare__35___closed__2_00___x40_Lean_Meta_Tactic_Grind_ForallProp_200448206____hygCtx___hyg_12_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpForall_declare__35___closed__2_00___x40_Lean_Meta_Tactic_Grind_ForallProp_200448206____hygCtx___hyg_12__value;
static const lean_array_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpForall_declare__35___closed__3_00___x40_Lean_Meta_Tactic_Grind_ForallProp_200448206____hygCtx___hyg_12__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 246}, .m_size = 2, .m_capacity = 2, .m_data = {((lean_object*)(((size_t)(5) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpForall_declare__35___closed__3_00___x40_Lean_Meta_Tactic_Grind_ForallProp_200448206____hygCtx___hyg_12_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpForall_declare__35___closed__3_00___x40_Lean_Meta_Tactic_Grind_ForallProp_200448206____hygCtx___hyg_12__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpForall_declare__35_00___x40_Lean_Meta_Tactic_Grind_ForallProp_200448206____hygCtx___hyg_12_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpForall_declare__35_00___x40_Lean_Meta_Tactic_Grind_ForallProp_200448206____hygCtx___hyg_12____boxed(lean_object*);
static const lean_string_object l_Lean_Meta_Grind_simpExists___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Nonempty"};
static const lean_object* l_Lean_Meta_Grind_simpExists___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_simpExists___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_simpExists___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_simpExists___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(142, 191, 110, 220, 210, 100, 152, 183)}};
static const lean_object* l_Lean_Meta_Grind_simpExists___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_simpExists___redArg___closed__1_value;
static const lean_string_object l_Lean_Meta_Grind_simpExists___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "exists_const"};
static const lean_object* l_Lean_Meta_Grind_simpExists___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_simpExists___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Grind_simpExists___redArg___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_simpExists___redArg___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_simpExists___redArg___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_simpExists___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_simpExists___redArg___closed__3_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_simpExists___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(48, 209, 190, 134, 241, 243, 173, 71)}};
static const lean_object* l_Lean_Meta_Grind_simpExists___redArg___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_simpExists___redArg___closed__3_value;
static const lean_string_object l_Lean_Meta_Grind_simpExists___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "exists_prop"};
static const lean_object* l_Lean_Meta_Grind_simpExists___redArg___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_simpExists___redArg___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Grind_simpExists___redArg___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_simpExists___redArg___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_simpExists___redArg___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_simpExists___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_simpExists___redArg___closed__5_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_simpExists___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(210, 14, 159, 153, 168, 50, 182, 0)}};
static const lean_object* l_Lean_Meta_Grind_simpExists___redArg___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_simpExists___redArg___closed__5_value;
static lean_once_cell_t l_Lean_Meta_Grind_simpExists___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_simpExists___redArg___closed__6;
static const lean_string_object l_Lean_Meta_Grind_simpExists___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "And"};
static const lean_object* l_Lean_Meta_Grind_simpExists___redArg___closed__7 = (const lean_object*)&l_Lean_Meta_Grind_simpExists___redArg___closed__7_value;
static const lean_ctor_object l_Lean_Meta_Grind_simpExists___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_simpExists___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(49, 220, 212, 156, 122, 214, 55, 135)}};
static const lean_object* l_Lean_Meta_Grind_simpExists___redArg___closed__8 = (const lean_object*)&l_Lean_Meta_Grind_simpExists___redArg___closed__8_value;
static const lean_string_object l_Lean_Meta_Grind_simpExists___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "exists_and_left"};
static const lean_object* l_Lean_Meta_Grind_simpExists___redArg___closed__9 = (const lean_object*)&l_Lean_Meta_Grind_simpExists___redArg___closed__9_value;
static const lean_ctor_object l_Lean_Meta_Grind_simpExists___redArg___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_simpExists___redArg___closed__10_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_simpExists___redArg___closed__10_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_simpExists___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_simpExists___redArg___closed__10_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_simpExists___redArg___closed__9_value),LEAN_SCALAR_PTR_LITERAL(211, 136, 99, 9, 218, 202, 25, 69)}};
static const lean_object* l_Lean_Meta_Grind_simpExists___redArg___closed__10 = (const lean_object*)&l_Lean_Meta_Grind_simpExists___redArg___closed__10_value;
static const lean_string_object l_Lean_Meta_Grind_simpExists___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "exists_and_right"};
static const lean_object* l_Lean_Meta_Grind_simpExists___redArg___closed__11 = (const lean_object*)&l_Lean_Meta_Grind_simpExists___redArg___closed__11_value;
static const lean_ctor_object l_Lean_Meta_Grind_simpExists___redArg___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_simpExists___redArg___closed__12_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_simpExists___redArg___closed__12_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_simpExists___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_simpExists___redArg___closed__12_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_simpExists___redArg___closed__11_value),LEAN_SCALAR_PTR_LITERAL(70, 93, 78, 251, 76, 254, 187, 237)}};
static const lean_object* l_Lean_Meta_Grind_simpExists___redArg___closed__12 = (const lean_object*)&l_Lean_Meta_Grind_simpExists___redArg___closed__12_value;
static const lean_string_object l_Lean_Meta_Grind_simpExists___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "exists_or"};
static const lean_object* l_Lean_Meta_Grind_simpExists___redArg___closed__13 = (const lean_object*)&l_Lean_Meta_Grind_simpExists___redArg___closed__13_value;
static const lean_ctor_object l_Lean_Meta_Grind_simpExists___redArg___closed__14_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_simpExists___redArg___closed__14_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_simpExists___redArg___closed__14_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_simpExists___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_simpExists___redArg___closed__14_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_simpExists___redArg___closed__13_value),LEAN_SCALAR_PTR_LITERAL(161, 112, 226, 203, 229, 162, 152, 185)}};
static const lean_object* l_Lean_Meta_Grind_simpExists___redArg___closed__14 = (const lean_object*)&l_Lean_Meta_Grind_simpExists___redArg___closed__14_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_simpExists___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_simpExists___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_simpExists(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_simpExists___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpExists_declare__40___closed__0_00___x40_Lean_Meta_Tactic_Grind_ForallProp_173604616____hygCtx___hyg_11__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "simpExists"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpExists_declare__40___closed__0_00___x40_Lean_Meta_Tactic_Grind_ForallProp_173604616____hygCtx___hyg_11_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpExists_declare__40___closed__0_00___x40_Lean_Meta_Tactic_Grind_ForallProp_173604616____hygCtx___hyg_11__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpExists_declare__40___closed__1_00___x40_Lean_Meta_Tactic_Grind_ForallProp_173604616____hygCtx___hyg_11__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpExists_declare__40___closed__1_00___x40_Lean_Meta_Tactic_Grind_ForallProp_173604616____hygCtx___hyg_11__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpExists_declare__40___closed__1_00___x40_Lean_Meta_Tactic_Grind_ForallProp_173604616____hygCtx___hyg_11__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpForall_declare__35___closed__0_00___x40_Lean_Meta_Tactic_Grind_ForallProp_200448206____hygCtx___hyg_12__value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpExists_declare__40___closed__1_00___x40_Lean_Meta_Tactic_Grind_ForallProp_173604616____hygCtx___hyg_11__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpExists_declare__40___closed__1_00___x40_Lean_Meta_Tactic_Grind_ForallProp_173604616____hygCtx___hyg_11__value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__1_value),LEAN_SCALAR_PTR_LITERAL(160, 56, 216, 97, 9, 85, 52, 211)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpExists_declare__40___closed__1_00___x40_Lean_Meta_Tactic_Grind_ForallProp_173604616____hygCtx___hyg_11__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpExists_declare__40___closed__1_00___x40_Lean_Meta_Tactic_Grind_ForallProp_173604616____hygCtx___hyg_11__value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpExists_declare__40___closed__0_00___x40_Lean_Meta_Tactic_Grind_ForallProp_173604616____hygCtx___hyg_11__value),LEAN_SCALAR_PTR_LITERAL(220, 43, 168, 20, 165, 143, 80, 231)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpExists_declare__40___closed__1_00___x40_Lean_Meta_Tactic_Grind_ForallProp_173604616____hygCtx___hyg_11_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpExists_declare__40___closed__1_00___x40_Lean_Meta_Tactic_Grind_ForallProp_173604616____hygCtx___hyg_11__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpExists_declare__40___closed__2_00___x40_Lean_Meta_Tactic_Grind_ForallProp_173604616____hygCtx___hyg_11__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateForallPropDown___closed__6_value),((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpExists_declare__40___closed__2_00___x40_Lean_Meta_Tactic_Grind_ForallProp_173604616____hygCtx___hyg_11_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpExists_declare__40___closed__2_00___x40_Lean_Meta_Tactic_Grind_ForallProp_173604616____hygCtx___hyg_11__value;
static const lean_array_object l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpExists_declare__40___closed__3_00___x40_Lean_Meta_Tactic_Grind_ForallProp_173604616____hygCtx___hyg_11__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 246}, .m_size = 3, .m_capacity = 3, .m_data = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpExists_declare__40___closed__2_00___x40_Lean_Meta_Tactic_Grind_ForallProp_173604616____hygCtx___hyg_11__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpExists_declare__40___closed__3_00___x40_Lean_Meta_Tactic_Grind_ForallProp_173604616____hygCtx___hyg_11_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpExists_declare__40___closed__3_00___x40_Lean_Meta_Tactic_Grind_ForallProp_173604616____hygCtx___hyg_11__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpExists_declare__40_00___x40_Lean_Meta_Tactic_Grind_ForallProp_173604616____hygCtx___hyg_11_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpExists_declare__40_00___x40_Lean_Meta_Tactic_Grind_ForallProp_173604616____hygCtx___hyg_11____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_addForallSimproc(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_addForallSimproc___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__4(void){
_start:
{
lean_object* v___x_8_; lean_object* v___x_9_; lean_object* v___x_10_; 
v___x_8_ = lean_box(0);
v___x_9_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__3));
v___x_10_ = l_Lean_mkConst(v___x_9_, v___x_8_);
return v___x_10_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__7(void){
_start:
{
lean_object* v___x_16_; lean_object* v___x_17_; lean_object* v___x_18_; 
v___x_16_ = lean_box(0);
v___x_17_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__6));
v___x_18_ = l_Lean_mkConst(v___x_17_, v___x_16_);
return v___x_18_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__10(void){
_start:
{
lean_object* v___x_24_; lean_object* v___x_25_; lean_object* v___x_26_; 
v___x_24_ = lean_box(0);
v___x_25_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__9));
v___x_26_ = l_Lean_mkConst(v___x_25_, v___x_24_);
return v___x_26_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__13(void){
_start:
{
lean_object* v___x_32_; lean_object* v___x_33_; lean_object* v___x_34_; 
v___x_32_ = lean_box(0);
v___x_33_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__12));
v___x_34_ = l_Lean_mkConst(v___x_33_, v___x_32_);
return v___x_34_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp(lean_object* v_e_35_, lean_object* v_a_36_, lean_object* v_b_37_, lean_object* v_a_38_, lean_object* v_a_39_, lean_object* v_a_40_, lean_object* v_a_41_, lean_object* v_a_42_, lean_object* v_a_43_, lean_object* v_a_44_, lean_object* v_a_45_, lean_object* v_a_46_, lean_object* v_a_47_){
_start:
{
uint8_t v_a_92_; lean_object* v___y_108_; uint8_t v___y_109_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_b_37_, v_a_38_);
v___y_108_ = _res.v0;
v___y_109_ = _res.v1;
}
if (v___y_109_ == 0)
{
uint8_t v___x_110_; 
v___x_110_ = lean_unbox(v___y_108_);
lean_dec(v___y_108_);
if (v___x_110_ == 0)
{
lean_object* v___x_111_; uint8_t v_tag_112_; 
lean_dec_ref(v_b_37_);
lean_dec_ref(v_a_36_);
lean_dec_ref(v_e_35_);
v___x_111_ = lean_box(0);
v_tag_112_ = 0;
struct lean_results_1 _res = {v___x_111_, v_tag_112_};
return _res;
}
else
{
lean_object* v___y_113_; uint8_t v___y_114_; 
lean_inc_ref(v_a_36_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqFalse___redArg(v_a_36_, v_a_38_, v_a_42_, v_a_44_, v_a_45_, v_a_46_, v_a_47_);
v___y_113_ = _res.v0;
v___y_114_ = _res.v1;
}
if (v___y_114_ == 0)
{
uint8_t v___x_115_; 
v___x_115_ = lean_unbox(v___y_113_);
if (v___x_115_ == 0)
{
uint8_t v___x_116_; 
v___x_116_ = lean_unbox(v___y_113_);
lean_dec(v___y_113_);
v_a_92_ = v___x_116_;
goto v___jp_91_;
}
else
{
lean_object* v___y_117_; uint8_t v___y_118_; 
lean_dec(v___y_113_);
lean_inc_ref(v_b_37_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_b_37_, v_a_44_, v_a_45_, v_a_46_, v_a_47_);
v___y_117_ = _res.v0;
v___y_118_ = _res.v1;
}
if (v___y_118_ == 0)
{
uint8_t v___x_119_; 
v___x_119_ = lean_unbox(v___y_117_);
if (v___x_119_ == 0)
{
uint8_t v___x_120_; 
v___x_120_ = lean_unbox(v___y_117_);
lean_dec(v___y_117_);
v_a_92_ = v___x_120_;
goto v___jp_91_;
}
else
{
lean_object* v___y_121_; uint8_t v___y_122_; 
lean_dec(v___y_117_);
lean_inc_ref(v_a_36_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqFalseProof(v_a_36_, v_a_38_, v_a_39_, v_a_40_, v_a_41_, v_a_42_, v_a_43_, v_a_44_, v_a_45_, v_a_46_, v_a_47_);
v___y_121_ = _res.v0;
v___y_122_ = _res.v1;
}
if (v___y_122_ == 0)
{
lean_object* v___x_123_; lean_object* v___x_124_; 
v___x_123_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__13, &l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__13_once, _init_l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__13);
v___x_124_ = l_Lean_mkApp3(v___x_123_, v_a_36_, v_b_37_, v___y_121_);
return l_Lean_Meta_Grind_pushEqTrue___redArg(v_e_35_, v___x_124_, v_a_38_, v_a_40_, v_a_42_, v_a_44_, v_a_45_, v_a_46_, v_a_47_);
}
else
{
uint8_t v_tag_127_; 
lean_dec_ref(v_b_37_);
lean_dec_ref(v_a_36_);
lean_dec_ref(v_e_35_);
v_tag_127_ = 1;
struct lean_results_1 _res = {v___y_121_, v_tag_127_};
return _res;
}
}
}
else
{
uint8_t v_tag_128_; 
lean_dec_ref(v_b_37_);
lean_dec_ref(v_a_36_);
lean_dec_ref(v_e_35_);
v_tag_128_ = 1;
struct lean_results_1 _res = {v___y_117_, v_tag_128_};
return _res;
}
}
}
else
{
uint8_t v_tag_129_; 
lean_dec_ref(v_b_37_);
lean_dec_ref(v_a_36_);
lean_dec_ref(v_e_35_);
v_tag_129_ = 1;
struct lean_results_1 _res = {v___y_113_, v_tag_129_};
return _res;
}
}
}
else
{
uint8_t v_tag_130_; 
lean_dec_ref(v_b_37_);
lean_dec_ref(v_a_36_);
lean_dec_ref(v_e_35_);
v_tag_130_ = 1;
struct lean_results_1 _res = {v___y_108_, v_tag_130_};
return _res;
}
v___jp_49_:
{
lean_object* v___x_50_; uint8_t v_tag_51_; 
v___x_50_ = lean_box(0);
v_tag_51_ = 0;
struct lean_results_1 _res = {v___x_50_, v_tag_51_};
return _res;
}
v___jp_52_:
{
lean_object* v___y_53_; uint8_t v___y_54_; 
lean_inc_ref(v_b_37_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqFalse___redArg(v_b_37_, v_a_38_, v_a_42_, v_a_44_, v_a_45_, v_a_46_, v_a_47_);
v___y_53_ = _res.v0;
v___y_54_ = _res.v1;
}
if (v___y_54_ == 0)
{
uint8_t v___x_55_; 
v___x_55_ = lean_unbox(v___y_53_);
lean_dec(v___y_53_);
if (v___x_55_ == 0)
{
lean_dec_ref(v_b_37_);
lean_dec_ref(v_a_36_);
lean_dec_ref(v_e_35_);
goto v___jp_49_;
}
else
{
lean_object* v___y_56_; uint8_t v___y_57_; 
lean_inc_ref(v_e_35_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqTrue___redArg(v_e_35_, v_a_38_, v_a_42_, v_a_44_, v_a_45_, v_a_46_, v_a_47_);
v___y_56_ = _res.v0;
v___y_57_ = _res.v1;
}
if (v___y_57_ == 0)
{
uint8_t v___x_58_; 
v___x_58_ = lean_unbox(v___y_56_);
lean_dec(v___y_56_);
if (v___x_58_ == 0)
{
lean_dec_ref(v_b_37_);
lean_dec_ref(v_a_36_);
lean_dec_ref(v_e_35_);
goto v___jp_49_;
}
else
{
lean_object* v___y_59_; uint8_t v___y_60_; 
lean_inc_ref(v_a_36_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_a_36_, v_a_44_, v_a_45_, v_a_46_, v_a_47_);
v___y_59_ = _res.v0;
v___y_60_ = _res.v1;
}
if (v___y_60_ == 0)
{
uint8_t v___x_61_; 
v___x_61_ = lean_unbox(v___y_59_);
lean_dec(v___y_59_);
if (v___x_61_ == 0)
{
lean_dec_ref(v_b_37_);
lean_dec_ref(v_a_36_);
lean_dec_ref(v_e_35_);
goto v___jp_49_;
}
else
{
lean_object* v___y_62_; uint8_t v___y_63_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqTrueProof(v_e_35_, v_a_38_, v_a_39_, v_a_40_, v_a_41_, v_a_42_, v_a_43_, v_a_44_, v_a_45_, v_a_46_, v_a_47_);
v___y_62_ = _res.v0;
v___y_63_ = _res.v1;
}
if (v___y_63_ == 0)
{
lean_object* v___y_64_; uint8_t v___y_65_; 
lean_inc_ref(v_b_37_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqFalseProof(v_b_37_, v_a_38_, v_a_39_, v_a_40_, v_a_41_, v_a_42_, v_a_43_, v_a_44_, v_a_45_, v_a_46_, v_a_47_);
v___y_64_ = _res.v0;
v___y_65_ = _res.v1;
}
if (v___y_65_ == 0)
{
lean_object* v___x_66_; lean_object* v___x_67_; 
v___x_66_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__4, &l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__4);
lean_inc_ref(v_a_36_);
v___x_67_ = l_Lean_mkApp4(v___x_66_, v_a_36_, v_b_37_, v___y_62_, v___y_64_);
return l_Lean_Meta_Grind_pushEqFalse___redArg(v_a_36_, v___x_67_, v_a_38_, v_a_40_, v_a_42_, v_a_44_, v_a_45_, v_a_46_, v_a_47_);
}
else
{
uint8_t v_tag_70_; 
lean_dec(v___y_62_);
lean_dec_ref(v_b_37_);
lean_dec_ref(v_a_36_);
v_tag_70_ = 1;
struct lean_results_1 _res = {v___y_64_, v_tag_70_};
return _res;
}
}
else
{
uint8_t v_tag_71_; 
lean_dec_ref(v_b_37_);
lean_dec_ref(v_a_36_);
v_tag_71_ = 1;
struct lean_results_1 _res = {v___y_62_, v_tag_71_};
return _res;
}
}
}
else
{
uint8_t v_tag_72_; 
lean_dec_ref(v_b_37_);
lean_dec_ref(v_a_36_);
lean_dec_ref(v_e_35_);
v_tag_72_ = 1;
struct lean_results_1 _res = {v___y_59_, v_tag_72_};
return _res;
}
}
}
else
{
uint8_t v_tag_73_; 
lean_dec_ref(v_b_37_);
lean_dec_ref(v_a_36_);
lean_dec_ref(v_e_35_);
v_tag_73_ = 1;
struct lean_results_1 _res = {v___y_56_, v_tag_73_};
return _res;
}
}
}
else
{
uint8_t v_tag_74_; 
lean_dec_ref(v_b_37_);
lean_dec_ref(v_a_36_);
lean_dec_ref(v_e_35_);
v_tag_74_ = 1;
struct lean_results_1 _res = {v___y_53_, v_tag_74_};
return _res;
}
}
v___jp_75_:
{
lean_object* v___y_76_; uint8_t v___y_77_; 
lean_inc_ref(v_b_37_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqTrue___redArg(v_b_37_, v_a_38_, v_a_42_, v_a_44_, v_a_45_, v_a_46_, v_a_47_);
v___y_76_ = _res.v0;
v___y_77_ = _res.v1;
}
if (v___y_77_ == 0)
{
uint8_t v___x_78_; 
v___x_78_ = lean_unbox(v___y_76_);
lean_dec(v___y_76_);
if (v___x_78_ == 0)
{
goto v___jp_52_;
}
else
{
lean_object* v___y_79_; uint8_t v___y_80_; 
lean_inc_ref(v_a_36_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_a_36_, v_a_44_, v_a_45_, v_a_46_, v_a_47_);
v___y_79_ = _res.v0;
v___y_80_ = _res.v1;
}
if (v___y_80_ == 0)
{
uint8_t v___x_81_; 
v___x_81_ = lean_unbox(v___y_79_);
lean_dec(v___y_79_);
if (v___x_81_ == 0)
{
goto v___jp_52_;
}
else
{
lean_object* v___y_82_; uint8_t v___y_83_; 
lean_inc_ref(v_b_37_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqTrueProof(v_b_37_, v_a_38_, v_a_39_, v_a_40_, v_a_41_, v_a_42_, v_a_43_, v_a_44_, v_a_45_, v_a_46_, v_a_47_);
v___y_82_ = _res.v0;
v___y_83_ = _res.v1;
}
if (v___y_83_ == 0)
{
lean_object* v___x_84_; lean_object* v___x_85_; 
v___x_84_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__7, &l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__7_once, _init_l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__7);
v___x_85_ = l_Lean_mkApp3(v___x_84_, v_a_36_, v_b_37_, v___y_82_);
return l_Lean_Meta_Grind_pushEqTrue___redArg(v_e_35_, v___x_85_, v_a_38_, v_a_40_, v_a_42_, v_a_44_, v_a_45_, v_a_46_, v_a_47_);
}
else
{
uint8_t v_tag_88_; 
lean_dec_ref(v_b_37_);
lean_dec_ref(v_a_36_);
lean_dec_ref(v_e_35_);
v_tag_88_ = 1;
struct lean_results_1 _res = {v___y_82_, v_tag_88_};
return _res;
}
}
}
else
{
uint8_t v_tag_89_; 
lean_dec_ref(v_b_37_);
lean_dec_ref(v_a_36_);
lean_dec_ref(v_e_35_);
v_tag_89_ = 1;
struct lean_results_1 _res = {v___y_79_, v_tag_89_};
return _res;
}
}
}
else
{
uint8_t v_tag_90_; 
lean_dec_ref(v_b_37_);
lean_dec_ref(v_a_36_);
lean_dec_ref(v_e_35_);
v_tag_90_ = 1;
struct lean_results_1 _res = {v___y_76_, v_tag_90_};
return _res;
}
}
v___jp_91_:
{
lean_object* v___y_93_; uint8_t v___y_94_; 
lean_inc_ref(v_a_36_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqTrue___redArg(v_a_36_, v_a_38_, v_a_42_, v_a_44_, v_a_45_, v_a_46_, v_a_47_);
v___y_93_ = _res.v0;
v___y_94_ = _res.v1;
}
if (v___y_94_ == 0)
{
uint8_t v___x_95_; 
v___x_95_ = lean_unbox(v___y_93_);
lean_dec(v___y_93_);
if (v___x_95_ == 0)
{
goto v___jp_75_;
}
else
{
lean_object* v___y_96_; uint8_t v___y_97_; 
lean_inc_ref(v_b_37_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_b_37_, v_a_44_, v_a_45_, v_a_46_, v_a_47_);
v___y_96_ = _res.v0;
v___y_97_ = _res.v1;
}
if (v___y_97_ == 0)
{
uint8_t v___x_98_; 
v___x_98_ = lean_unbox(v___y_96_);
lean_dec(v___y_96_);
if (v___x_98_ == 0)
{
goto v___jp_75_;
}
else
{
lean_object* v___y_99_; uint8_t v___y_100_; 
lean_inc_ref(v_a_36_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqTrueProof(v_a_36_, v_a_38_, v_a_39_, v_a_40_, v_a_41_, v_a_42_, v_a_43_, v_a_44_, v_a_45_, v_a_46_, v_a_47_);
v___y_99_ = _res.v0;
v___y_100_ = _res.v1;
}
if (v___y_100_ == 0)
{
lean_object* v___x_101_; lean_object* v___x_102_; 
v___x_101_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__10, &l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__10_once, _init_l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__10);
lean_inc_ref(v_b_37_);
v___x_102_ = l_Lean_mkApp3(v___x_101_, v_a_36_, v_b_37_, v___y_99_);
return l_Lean_Meta_Grind_pushEqCore___redArg(v_e_35_, v_b_37_, v___x_102_, v_a_92_, v_a_38_, v_a_40_, v_a_44_, v_a_45_, v_a_46_, v_a_47_);
}
else
{
uint8_t v_tag_105_; 
lean_dec_ref(v_b_37_);
lean_dec_ref(v_a_36_);
lean_dec_ref(v_e_35_);
v_tag_105_ = 1;
struct lean_results_1 _res = {v___y_99_, v_tag_105_};
return _res;
}
}
}
else
{
uint8_t v_tag_106_; 
lean_dec_ref(v_b_37_);
lean_dec_ref(v_a_36_);
lean_dec_ref(v_e_35_);
v_tag_106_ = 1;
struct lean_results_1 _res = {v___y_96_, v_tag_106_};
return _res;
}
}
}
else
{
uint8_t v_tag_107_; 
lean_dec_ref(v_b_37_);
lean_dec_ref(v_a_36_);
lean_dec_ref(v_e_35_);
v_tag_107_ = 1;
struct lean_results_1 _res = {v___y_93_, v_tag_107_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___boxed(lean_object* v_e_131_, lean_object* v_a_132_, lean_object* v_b_133_, lean_object* v_a_134_, lean_object* v_a_135_, lean_object* v_a_136_, lean_object* v_a_137_, lean_object* v_a_138_, lean_object* v_a_139_, lean_object* v_a_140_, lean_object* v_a_141_, lean_object* v_a_142_, lean_object* v_a_143_, lean_object* v_a_144_){
_start:
{
lean_object* v_res_145_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp(v_e_131_, v_a_132_, v_b_133_, v_a_134_, v_a_135_, v_a_136_, v_a_137_, v_a_138_, v_a_139_, v_a_140_, v_a_141_, v_a_142_, v_a_143_);
v_res_145_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_145_, 0, _res.v0);
}
lean_dec(v_a_143_);
lean_dec_ref(v_a_142_);
lean_dec(v_a_141_);
lean_dec_ref(v_a_140_);
lean_dec(v_a_139_);
lean_dec_ref(v_a_138_);
lean_dec(v_a_137_);
lean_dec_ref(v_a_136_);
lean_dec(v_a_135_);
lean_dec(v_a_134_);
return v_res_145_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateForallPropUp___lam__0(lean_object* v_cls_149_, lean_object* v_____do__lift_150_, lean_object* v___y_151_, lean_object* v___y_152_, lean_object* v___y_153_, lean_object* v___y_154_, lean_object* v___y_155_, lean_object* v___y_156_, lean_object* v___y_157_, lean_object* v___y_158_, lean_object* v___y_159_, lean_object* v___y_160_){
_start:
{
lean_object* v_toCold_162_; lean_object* v_options_163_; uint8_t v_hasTrace_164_; 
v_toCold_162_ = lean_ctor_get(v___y_159_, 0);
v_options_163_ = lean_ctor_get(v_toCold_162_, 2);
v_hasTrace_164_ = lean_ctor_get_uint8(v_options_163_, sizeof(void*)*1);
if (v_hasTrace_164_ == 0)
{
uint8_t v_tag_165_; lean_object* v___x_166_; 
lean_dec(v_cls_149_);
v_tag_165_ = 0;
v___x_166_ = lean_box(v_hasTrace_164_);
struct lean_results_1 _res = {v___x_166_, v_tag_165_};
return _res;
}
else
{
lean_object* v___x_167_; lean_object* v___x_168_; uint8_t v___x_169_; uint8_t v_tag_170_; lean_object* v___x_171_; 
v___x_167_ = ((lean_object*)(l_Lean_Meta_Grind_propagateForallPropUp___lam__0___closed__1));
v___x_168_ = l_Lean_Name_append(v___x_167_, v_cls_149_);
v___x_169_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_____do__lift_150_, v_options_163_, v___x_168_);
lean_dec(v___x_168_);
v_tag_170_ = 0;
v___x_171_ = lean_box(v___x_169_);
struct lean_results_1 _res = {v___x_171_, v_tag_170_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateForallPropUp___lam__0___boxed(lean_object* v_cls_172_, lean_object* v_____do__lift_173_, lean_object* v___y_174_, lean_object* v___y_175_, lean_object* v___y_176_, lean_object* v___y_177_, lean_object* v___y_178_, lean_object* v___y_179_, lean_object* v___y_180_, lean_object* v___y_181_, lean_object* v___y_182_, lean_object* v___y_183_, lean_object* v___y_184_){
_start:
{
lean_object* v_res_185_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateForallPropUp___lam__0(v_cls_172_, v_____do__lift_173_, v___y_174_, v___y_175_, v___y_176_, v___y_177_, v___y_178_, v___y_179_, v___y_180_, v___y_181_, v___y_182_, v___y_183_);
v_res_185_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_185_, 0, _res.v0);
}
lean_dec(v___y_183_);
lean_dec_ref(v___y_182_);
lean_dec(v___y_181_);
lean_dec_ref(v___y_180_);
lean_dec(v___y_179_);
lean_dec_ref(v___y_178_);
lean_dec(v___y_177_);
lean_dec_ref(v___y_176_);
lean_dec(v___y_175_);
lean_dec(v___y_174_);
lean_dec_ref(v_____do__lift_173_);
return v_res_185_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_propagateForallPropUp_spec__0_spec__0(lean_object* v_msgData_186_, lean_object* v___y_187_, lean_object* v___y_188_, lean_object* v___y_189_, lean_object* v___y_190_){
_start:
{
lean_object* v___x_192_; lean_object* v_env_193_; uint8_t v___x_194_; lean_object* v_env_195_; lean_object* v___x_196_; lean_object* v_toCold_197_; lean_object* v_mctx_198_; lean_object* v_lctx_199_; lean_object* v_options_200_; lean_object* v___x_201_; lean_object* v___x_202_; uint8_t v_tag_203_; 
v___x_192_ = lean_st_ref_get(v___y_190_);
v_env_193_ = lean_ctor_get(v___x_192_, 0);
lean_inc_ref(v_env_193_);
lean_dec(v___x_192_);
v___x_194_ = 0;
v_env_195_ = l_Lean_Environment_setRecordingDeps(v_env_193_, v___x_194_);
v___x_196_ = lean_st_ref_get(v___y_188_);
v_toCold_197_ = lean_ctor_get(v___y_189_, 0);
v_mctx_198_ = lean_ctor_get(v___x_196_, 0);
lean_inc_ref(v_mctx_198_);
lean_dec(v___x_196_);
v_lctx_199_ = lean_ctor_get(v___y_187_, 2);
v_options_200_ = lean_ctor_get(v_toCold_197_, 2);
lean_inc_ref(v_options_200_);
lean_inc_ref(v_lctx_199_);
v___x_201_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_201_, 0, v_env_195_);
lean_ctor_set(v___x_201_, 1, v_mctx_198_);
lean_ctor_set(v___x_201_, 2, v_lctx_199_);
lean_ctor_set(v___x_201_, 3, v_options_200_);
v___x_202_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_202_, 0, v___x_201_);
lean_ctor_set(v___x_202_, 1, v_msgData_186_);
v_tag_203_ = 0;
struct lean_results_1 _res = {v___x_202_, v_tag_203_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_propagateForallPropUp_spec__0_spec__0___boxed(lean_object* v_msgData_204_, lean_object* v___y_205_, lean_object* v___y_206_, lean_object* v___y_207_, lean_object* v___y_208_, lean_object* v___y_209_){
_start:
{
lean_object* v_res_210_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_propagateForallPropUp_spec__0_spec__0(v_msgData_204_, v___y_205_, v___y_206_, v___y_207_, v___y_208_);
v_res_210_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_210_, 0, _res.v0);
}
lean_dec(v___y_208_);
lean_dec_ref(v___y_207_);
lean_dec(v___y_206_);
lean_dec_ref(v___y_205_);
return v_res_210_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_propagateForallPropUp_spec__0___redArg(lean_object* v_cls_214_, lean_object* v_msg_215_, lean_object* v___y_216_, lean_object* v___y_217_, lean_object* v___y_218_, lean_object* v___y_219_){
_start:
{
lean_object* v_ref_221_; lean_object* v___y_222_; uint8_t v___y_223_; lean_object* v___x_224_; lean_object* v_traceState_225_; lean_object* v_env_226_; lean_object* v_nextMacroScope_227_; lean_object* v_ngen_228_; lean_object* v_auxDeclNGen_229_; lean_object* v_cache_230_; lean_object* v_recordedDeps_231_; lean_object* v_messages_232_; lean_object* v_infoState_233_; lean_object* v_snapshotTasks_234_; lean_object* v___x_236_; uint8_t v_isShared_237_; uint8_t v_isSharedCheck_262_; 
v_ref_221_ = lean_ctor_get(v___y_218_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_propagateForallPropUp_spec__0_spec__0(v_msg_215_, v___y_216_, v___y_217_, v___y_218_, v___y_219_);
v___y_222_ = _res.v0;
v___y_223_ = _res.v1;
}
v___x_224_ = lean_st_ref_take(v___y_219_);
v_traceState_225_ = lean_ctor_get(v___x_224_, 4);
v_env_226_ = lean_ctor_get(v___x_224_, 0);
v_nextMacroScope_227_ = lean_ctor_get(v___x_224_, 1);
v_ngen_228_ = lean_ctor_get(v___x_224_, 2);
v_auxDeclNGen_229_ = lean_ctor_get(v___x_224_, 3);
v_cache_230_ = lean_ctor_get(v___x_224_, 5);
v_recordedDeps_231_ = lean_ctor_get(v___x_224_, 6);
v_messages_232_ = lean_ctor_get(v___x_224_, 7);
v_infoState_233_ = lean_ctor_get(v___x_224_, 8);
v_snapshotTasks_234_ = lean_ctor_get(v___x_224_, 9);
v_isSharedCheck_262_ = !lean_is_exclusive(v___x_224_);
if (v_isSharedCheck_262_ == 0)
{
v___x_236_ = v___x_224_;
v_isShared_237_ = v_isSharedCheck_262_;
goto v_resetjp_235_;
}
else
{
lean_inc(v_snapshotTasks_234_);
lean_inc(v_infoState_233_);
lean_inc(v_messages_232_);
lean_inc(v_recordedDeps_231_);
lean_inc(v_cache_230_);
lean_inc(v_traceState_225_);
lean_inc(v_auxDeclNGen_229_);
lean_inc(v_ngen_228_);
lean_inc(v_nextMacroScope_227_);
lean_inc(v_env_226_);
lean_dec(v___x_224_);
v___x_236_ = lean_box(0);
v_isShared_237_ = v_isSharedCheck_262_;
goto v_resetjp_235_;
}
v_resetjp_235_:
{
uint64_t v_tid_238_; lean_object* v_traces_239_; lean_object* v___x_241_; uint8_t v_isShared_242_; uint8_t v_isSharedCheck_261_; 
v_tid_238_ = lean_ctor_get_uint64(v_traceState_225_, sizeof(void*)*1);
v_traces_239_ = lean_ctor_get(v_traceState_225_, 0);
v_isSharedCheck_261_ = !lean_is_exclusive(v_traceState_225_);
if (v_isSharedCheck_261_ == 0)
{
v___x_241_ = v_traceState_225_;
v_isShared_242_ = v_isSharedCheck_261_;
goto v_resetjp_240_;
}
else
{
lean_inc(v_traces_239_);
lean_dec(v_traceState_225_);
v___x_241_ = lean_box(0);
v_isShared_242_ = v_isSharedCheck_261_;
goto v_resetjp_240_;
}
v_resetjp_240_:
{
lean_object* v___x_243_; lean_object* v___x_244_; double v___x_245_; uint8_t v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_254_; 
v___x_243_ = lean_box(0);
v___x_244_ = lean_box(0);
v___x_245_ = lean_float_of_bits(0ULL);
v___x_246_ = 0;
v___x_247_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Grind_propagateForallPropUp_spec__0___redArg___closed__0));
v___x_248_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_248_, 0, v_cls_214_);
lean_ctor_set(v___x_248_, 1, v___x_244_);
lean_ctor_set(v___x_248_, 2, v___x_247_);
lean_ctor_set_float(v___x_248_, sizeof(void*)*3, v___x_245_);
lean_ctor_set_float(v___x_248_, sizeof(void*)*3 + 8, v___x_245_);
lean_ctor_set_uint8(v___x_248_, sizeof(void*)*3 + 16, v___x_246_);
v___x_249_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Grind_propagateForallPropUp_spec__0___redArg___closed__1));
v___x_250_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_250_, 0, v___x_248_);
lean_ctor_set(v___x_250_, 1, v___y_222_);
lean_ctor_set(v___x_250_, 2, v___x_249_);
lean_inc(v_ref_221_);
v___x_251_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_251_, 0, v_ref_221_);
lean_ctor_set(v___x_251_, 1, v___x_250_);
v___x_252_ = l_Lean_PersistentArray_push___redArg(v_traces_239_, v___x_251_);
if (v_isShared_242_ == 0)
{
lean_ctor_set(v___x_241_, 0, v___x_252_);
v___x_254_ = v___x_241_;
goto v_reusejp_253_;
}
else
{
lean_object* v_reuseFailAlloc_260_; 
v_reuseFailAlloc_260_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_260_, 0, v___x_252_);
lean_ctor_set_uint64(v_reuseFailAlloc_260_, sizeof(void*)*1, v_tid_238_);
v___x_254_ = v_reuseFailAlloc_260_;
goto v_reusejp_253_;
}
v_reusejp_253_:
{
lean_object* v___x_256_; 
if (v_isShared_237_ == 0)
{
lean_ctor_set(v___x_236_, 4, v___x_254_);
v___x_256_ = v___x_236_;
goto v_reusejp_255_;
}
else
{
lean_object* v_reuseFailAlloc_259_; 
v_reuseFailAlloc_259_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_259_, 0, v_env_226_);
lean_ctor_set(v_reuseFailAlloc_259_, 1, v_nextMacroScope_227_);
lean_ctor_set(v_reuseFailAlloc_259_, 2, v_ngen_228_);
lean_ctor_set(v_reuseFailAlloc_259_, 3, v_auxDeclNGen_229_);
lean_ctor_set(v_reuseFailAlloc_259_, 4, v___x_254_);
lean_ctor_set(v_reuseFailAlloc_259_, 5, v_cache_230_);
lean_ctor_set(v_reuseFailAlloc_259_, 6, v_recordedDeps_231_);
lean_ctor_set(v_reuseFailAlloc_259_, 7, v_messages_232_);
lean_ctor_set(v_reuseFailAlloc_259_, 8, v_infoState_233_);
lean_ctor_set(v_reuseFailAlloc_259_, 9, v_snapshotTasks_234_);
v___x_256_ = v_reuseFailAlloc_259_;
goto v_reusejp_255_;
}
v_reusejp_255_:
{
lean_object* v___x_257_; uint8_t v_tag_258_; 
v___x_257_ = lean_st_ref_put(v___y_219_, v___x_256_);
v_tag_258_ = 0;
struct lean_results_1 _res = {v___x_243_, v_tag_258_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_propagateForallPropUp_spec__0___redArg___boxed(lean_object* v_cls_263_, lean_object* v_msg_264_, lean_object* v___y_265_, lean_object* v___y_266_, lean_object* v___y_267_, lean_object* v___y_268_, lean_object* v___y_269_){
_start:
{
lean_object* v_res_270_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_propagateForallPropUp_spec__0___redArg(v_cls_263_, v_msg_264_, v___y_265_, v___y_266_, v___y_267_, v___y_268_);
v_res_270_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_270_, 0, _res.v0);
}
lean_dec(v___y_268_);
lean_dec_ref(v___y_267_);
lean_dec(v___y_266_);
lean_dec_ref(v___y_265_);
return v_res_270_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateForallPropUp___closed__2(void){
_start:
{
lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; 
v___x_276_ = lean_box(0);
v___x_277_ = ((lean_object*)(l_Lean_Meta_Grind_propagateForallPropUp___closed__1));
v___x_278_ = l_Lean_mkConst(v___x_277_, v___x_276_);
return v___x_278_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateForallPropUp___closed__7(void){
_start:
{
lean_object* v_cls_286_; lean_object* v___x_287_; lean_object* v___x_288_; 
v_cls_286_ = ((lean_object*)(l_Lean_Meta_Grind_propagateForallPropUp___closed__6));
v___x_287_ = ((lean_object*)(l_Lean_Meta_Grind_propagateForallPropUp___lam__0___closed__1));
v___x_288_ = l_Lean_Name_append(v___x_287_, v_cls_286_);
return v___x_288_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateForallPropUp___closed__9(void){
_start:
{
lean_object* v___x_290_; lean_object* v___x_291_; 
v___x_290_ = ((lean_object*)(l_Lean_Meta_Grind_propagateForallPropUp___closed__8));
v___x_291_ = l_Lean_stringToMessageData(v___x_290_);
return v___x_291_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateForallPropUp___closed__11(void){
_start:
{
lean_object* v___x_293_; lean_object* v___x_294_; 
v___x_293_ = ((lean_object*)(l_Lean_Meta_Grind_propagateForallPropUp___closed__10));
v___x_294_ = l_Lean_stringToMessageData(v___x_293_);
return v___x_294_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateForallPropUp___closed__13(void){
_start:
{
lean_object* v___x_296_; lean_object* v___x_297_; 
v___x_296_ = ((lean_object*)(l_Lean_Meta_Grind_propagateForallPropUp___closed__12));
v___x_297_ = l_Lean_stringToMessageData(v___x_296_);
return v___x_297_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateForallPropUp(lean_object* v_e_298_, lean_object* v_a_299_, lean_object* v_a_300_, lean_object* v_a_301_, lean_object* v_a_302_, lean_object* v_a_303_, lean_object* v_a_304_, lean_object* v_a_305_, lean_object* v_a_306_, lean_object* v_a_307_, lean_object* v_a_308_){
_start:
{
if (lean_ptr_tag(v_e_298_) == 7)
{
lean_object* v_binderName_310_; lean_object* v_binderType_311_; lean_object* v_body_312_; uint8_t v_binderInfo_313_; uint8_t v___y_315_; lean_object* v___y_316_; lean_object* v___y_317_; lean_object* v___y_318_; lean_object* v___y_319_; lean_object* v___y_320_; lean_object* v___y_321_; lean_object* v___y_322_; lean_object* v___y_323_; lean_object* v___y_324_; lean_object* v___y_325_; lean_object* v_toCold_333_; lean_object* v_inheritedTraceOptions_334_; lean_object* v_cls_335_; uint8_t v___y_337_; lean_object* v___y_338_; lean_object* v___y_339_; lean_object* v___y_340_; lean_object* v___y_341_; lean_object* v___y_342_; lean_object* v___y_343_; lean_object* v___y_344_; lean_object* v___y_345_; lean_object* v___y_346_; lean_object* v___y_347_; lean_object* v___y_382_; lean_object* v___y_383_; lean_object* v___y_384_; lean_object* v___y_385_; lean_object* v___y_386_; lean_object* v___y_387_; lean_object* v___y_388_; lean_object* v___y_389_; lean_object* v___y_390_; lean_object* v___y_391_; lean_object* v___y_414_; uint8_t v___y_415_; uint8_t v___x_416_; 
v_binderName_310_ = lean_ctor_get(v_e_298_, 0);
v_binderType_311_ = lean_ctor_get(v_e_298_, 1);
v_body_312_ = lean_ctor_get(v_e_298_, 2);
v_binderInfo_313_ = lean_ctor_get_uint8(v_e_298_, sizeof(void*)*3 + 8);
v_toCold_333_ = lean_ctor_get(v_a_307_, 0);
v_inheritedTraceOptions_334_ = lean_ctor_get(v_toCold_333_, 11);
v_cls_335_ = ((lean_object*)(l_Lean_Meta_Grind_propagateForallPropUp___closed__6));
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateForallPropUp___lam__0(v_cls_335_, v_inheritedTraceOptions_334_, v_a_299_, v_a_300_, v_a_301_, v_a_302_, v_a_303_, v_a_304_, v_a_305_, v_a_306_, v_a_307_, v_a_308_);
v___y_414_ = _res.v0;
v___y_415_ = _res.v1;
}
v___x_416_ = lean_unbox(v___y_414_);
lean_dec(v___y_414_);
if (v___x_416_ == 0)
{
v___y_382_ = v_a_299_;
v___y_383_ = v_a_300_;
v___y_384_ = v_a_301_;
v___y_385_ = v_a_302_;
v___y_386_ = v_a_303_;
v___y_387_ = v_a_304_;
v___y_388_ = v_a_305_;
v___y_389_ = v_a_306_;
v___y_390_ = v_a_307_;
v___y_391_ = v_a_308_;
goto v___jp_381_;
}
else
{
lean_object* v___y_417_; uint8_t v___y_418_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_updateLastTag(v_a_299_, v_a_300_, v_a_301_, v_a_302_, v_a_303_, v_a_304_, v_a_305_, v_a_306_, v_a_307_, v_a_308_);
v___y_417_ = _res.v0;
v___y_418_ = _res.v1;
}
if (v___y_418_ == 0)
{
lean_object* v___x_419_; lean_object* v___y_420_; uint8_t v___y_421_; 
lean_dec(v___y_417_);
lean_inc_ref(v_e_298_);
v___x_419_ = l_Lean_MessageData_ofExpr(v_e_298_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_propagateForallPropUp_spec__0___redArg(v_cls_335_, v___x_419_, v_a_305_, v_a_306_, v_a_307_, v_a_308_);
v___y_420_ = _res.v0;
v___y_421_ = _res.v1;
}
if (v___y_421_ == 0)
{
lean_dec(v___y_420_);
v___y_382_ = v_a_299_;
v___y_383_ = v_a_300_;
v___y_384_ = v_a_301_;
v___y_385_ = v_a_302_;
v___y_386_ = v_a_303_;
v___y_387_ = v_a_304_;
v___y_388_ = v_a_305_;
v___y_389_ = v_a_306_;
v___y_390_ = v_a_307_;
v___y_391_ = v_a_308_;
goto v___jp_381_;
}
else
{
lean_dec_ref_known(v_e_298_, 3);
struct lean_results_1 _res = {v___y_420_, v___y_421_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_298_, 3);
struct lean_results_1 _res = {v___y_417_, v___y_418_};
return _res;
}
}
v___jp_314_:
{
lean_object* v___y_326_; uint8_t v___y_327_; 
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Result_getProof(v___y_317_, v___y_322_, v___y_323_, v___y_324_, v___y_325_);
v___y_326_ = _res.v0;
v___y_327_ = _res.v1;
}
if (v___y_327_ == 0)
{
lean_object* v___x_328_; lean_object* v___x_329_; 
v___x_328_ = lean_obj_once(&l_Lean_Meta_Grind_propagateForallPropUp___closed__2, &l_Lean_Meta_Grind_propagateForallPropUp___closed__2_once, _init_l_Lean_Meta_Grind_propagateForallPropUp___closed__2);
lean_inc_ref(v___y_319_);
lean_inc_ref(v_binderType_311_);
v___x_329_ = l_Lean_mkApp5(v___x_328_, v_binderType_311_, v___y_318_, v___y_319_, v___y_316_, v___y_326_);
return l_Lean_Meta_Grind_pushEqCore___redArg(v_e_298_, v___y_319_, v___x_329_, v___y_315_, v___y_320_, v___y_321_, v___y_322_, v___y_323_, v___y_324_, v___y_325_);
}
else
{
uint8_t v_tag_332_; 
lean_dec_ref(v___y_319_);
lean_dec_ref(v___y_318_);
lean_dec_ref(v___y_316_);
lean_dec_ref_known(v_e_298_, 3);
v_tag_332_ = 1;
struct lean_results_1 _res = {v___y_326_, v_tag_332_};
return _res;
}
}
v___jp_336_:
{
lean_object* v___y_348_; uint8_t v___y_349_; 
lean_inc_ref(v_binderType_311_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqTrueProof(v_binderType_311_, v___y_338_, v___y_339_, v___y_340_, v___y_341_, v___y_342_, v___y_343_, v___y_344_, v___y_345_, v___y_346_, v___y_347_);
v___y_348_ = _res.v0;
v___y_349_ = _res.v1;
}
if (v___y_349_ == 0)
{
lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; 
lean_inc(v___y_348_);
lean_inc_ref(v_binderType_311_);
v___x_350_ = l_Lean_Meta_mkOfEqTrueCore(v_binderType_311_, v___y_348_);
v___x_351_ = lean_expr_instantiate1(v_body_312_, v___x_350_);
lean_dec_ref(v___x_350_);
v___x_352_ = lean_grind_preprocess(v___x_351_, v___y_338_, v___y_339_, v___y_340_, v___y_341_, v___y_342_, v___y_343_, v___y_344_, v___y_345_, v___y_346_, v___y_347_);
if (lean_ptr_tag(v___x_352_) == 0)
{
lean_object* v_a_353_; lean_object* v_expr_354_; lean_object* v___x_355_; lean_object* v___y_356_; uint8_t v___y_357_; 
v_a_353_ = lean_ctor_get(v___x_352_, 0);
lean_inc(v_a_353_);
lean_dec_ref_known(v___x_352_, 1);
v_expr_354_ = lean_ctor_get(v_a_353_, 0);
lean_inc_ref(v_expr_354_);
lean_inc_ref(v_body_312_);
lean_inc_ref(v_binderType_311_);
lean_inc(v_binderName_310_);
v___x_355_ = l_Lean_mkLambda(v_binderName_310_, v_binderInfo_313_, v_binderType_311_, v_body_312_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v_e_298_, v___y_338_);
v___y_356_ = _res.v0;
v___y_357_ = _res.v1;
}
if (v___y_357_ == 0)
{
lean_object* v___x_358_; lean_object* v___x_359_; 
v___x_358_ = lean_box(0);
lean_inc_ref(v_expr_354_);
v___x_359_ = lean_grind_internalize(v_expr_354_, v___y_356_, v___x_358_, v___y_338_, v___y_339_, v___y_340_, v___y_341_, v___y_342_, v___y_343_, v___y_344_, v___y_345_, v___y_346_, v___y_347_);
if (lean_ptr_tag(v___x_359_) == 0)
{
lean_object* v_toCold_360_; lean_object* v_options_361_; uint8_t v_hasTrace_362_; 
lean_dec_ref_known(v___x_359_, 1);
v_toCold_360_ = lean_ctor_get(v___y_346_, 0);
v_options_361_ = lean_ctor_get(v_toCold_360_, 2);
v_hasTrace_362_ = lean_ctor_get_uint8(v_options_361_, sizeof(void*)*1);
if (v_hasTrace_362_ == 0)
{
v___y_315_ = v___y_337_;
v___y_316_ = v___y_348_;
v___y_317_ = v_a_353_;
v___y_318_ = v___x_355_;
v___y_319_ = v_expr_354_;
v___y_320_ = v___y_338_;
v___y_321_ = v___y_340_;
v___y_322_ = v___y_344_;
v___y_323_ = v___y_345_;
v___y_324_ = v___y_346_;
v___y_325_ = v___y_347_;
goto v___jp_314_;
}
else
{
lean_object* v_inheritedTraceOptions_363_; lean_object* v___x_364_; uint8_t v___x_365_; 
v_inheritedTraceOptions_363_ = lean_ctor_get(v_toCold_360_, 11);
v___x_364_ = lean_obj_once(&l_Lean_Meta_Grind_propagateForallPropUp___closed__7, &l_Lean_Meta_Grind_propagateForallPropUp___closed__7_once, _init_l_Lean_Meta_Grind_propagateForallPropUp___closed__7);
v___x_365_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_363_, v_options_361_, v___x_364_);
if (v___x_365_ == 0)
{
v___y_315_ = v___y_337_;
v___y_316_ = v___y_348_;
v___y_317_ = v_a_353_;
v___y_318_ = v___x_355_;
v___y_319_ = v_expr_354_;
v___y_320_ = v___y_338_;
v___y_321_ = v___y_340_;
v___y_322_ = v___y_344_;
v___y_323_ = v___y_345_;
v___y_324_ = v___y_346_;
v___y_325_ = v___y_347_;
goto v___jp_314_;
}
else
{
lean_object* v___y_366_; uint8_t v___y_367_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_updateLastTag(v___y_338_, v___y_339_, v___y_340_, v___y_341_, v___y_342_, v___y_343_, v___y_344_, v___y_345_, v___y_346_, v___y_347_);
v___y_366_ = _res.v0;
v___y_367_ = _res.v1;
}
if (v___y_367_ == 0)
{
lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___y_375_; uint8_t v___y_376_; 
lean_dec(v___y_366_);
v___x_368_ = lean_obj_once(&l_Lean_Meta_Grind_propagateForallPropUp___closed__9, &l_Lean_Meta_Grind_propagateForallPropUp___closed__9_once, _init_l_Lean_Meta_Grind_propagateForallPropUp___closed__9);
lean_inc_ref(v_expr_354_);
v___x_369_ = l_Lean_MessageData_ofExpr(v_expr_354_);
v___x_370_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_370_, 0, v___x_368_);
lean_ctor_set(v___x_370_, 1, v___x_369_);
v___x_371_ = lean_obj_once(&l_Lean_Meta_Grind_propagateForallPropUp___closed__11, &l_Lean_Meta_Grind_propagateForallPropUp___closed__11_once, _init_l_Lean_Meta_Grind_propagateForallPropUp___closed__11);
v___x_372_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_372_, 0, v___x_370_);
lean_ctor_set(v___x_372_, 1, v___x_371_);
lean_inc_ref(v_e_298_);
v___x_373_ = l_Lean_indentExpr(v_e_298_);
v___x_374_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_374_, 0, v___x_372_);
lean_ctor_set(v___x_374_, 1, v___x_373_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_propagateForallPropUp_spec__0___redArg(v_cls_335_, v___x_374_, v___y_344_, v___y_345_, v___y_346_, v___y_347_);
v___y_375_ = _res.v0;
v___y_376_ = _res.v1;
}
if (v___y_376_ == 0)
{
lean_dec(v___y_375_);
v___y_315_ = v___y_337_;
v___y_316_ = v___y_348_;
v___y_317_ = v_a_353_;
v___y_318_ = v___x_355_;
v___y_319_ = v_expr_354_;
v___y_320_ = v___y_338_;
v___y_321_ = v___y_340_;
v___y_322_ = v___y_344_;
v___y_323_ = v___y_345_;
v___y_324_ = v___y_346_;
v___y_325_ = v___y_347_;
goto v___jp_314_;
}
else
{
lean_dec_ref(v___x_355_);
lean_dec_ref(v_expr_354_);
lean_dec(v_a_353_);
lean_dec(v___y_348_);
lean_dec_ref_known(v_e_298_, 3);
struct lean_results_1 _res = {v___y_375_, v___y_376_};
return _res;
}
}
else
{
lean_dec_ref(v___x_355_);
lean_dec_ref(v_expr_354_);
lean_dec(v_a_353_);
lean_dec(v___y_348_);
lean_dec_ref_known(v_e_298_, 3);
struct lean_results_1 _res = {v___y_366_, v___y_367_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v___x_355_);
lean_dec_ref(v_expr_354_);
lean_dec(v_a_353_);
lean_dec(v___y_348_);
lean_dec_ref_known(v_e_298_, 3);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_359_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_359_);
lean_dec_ref(v___x_359_);
return _res;
}
}
else
{
uint8_t v_tag_377_; 
lean_dec_ref(v___x_355_);
lean_dec_ref(v_expr_354_);
lean_dec(v_a_353_);
lean_dec(v___y_348_);
lean_dec_ref_known(v_e_298_, 3);
v_tag_377_ = 1;
struct lean_results_1 _res = {v___y_356_, v_tag_377_};
return _res;
}
}
else
{
lean_object* v_a_378_; uint8_t v_tag_379_; 
lean_dec(v___y_348_);
lean_dec_ref_known(v_e_298_, 3);
v_a_378_ = lean_ctor_get(v___x_352_, 0);
lean_inc(v_a_378_);
lean_dec_ref_known(v___x_352_, 1);
v_tag_379_ = 1;
struct lean_results_1 _res = {v_a_378_, v_tag_379_};
return _res;
}
}
else
{
uint8_t v_tag_380_; 
lean_dec_ref_known(v_e_298_, 3);
v_tag_380_ = 1;
struct lean_results_1 _res = {v___y_348_, v_tag_380_};
return _res;
}
}
v___jp_381_:
{
uint8_t v___x_392_; 
v___x_392_ = l_Lean_Expr_hasLooseBVars(v_body_312_);
if (v___x_392_ == 0)
{
lean_inc_ref(v_body_312_);
lean_inc_ref(v_binderType_311_);
return l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp(v_e_298_, v_binderType_311_, v_body_312_, v___y_382_, v___y_383_, v___y_384_, v___y_385_, v___y_386_, v___y_387_, v___y_388_, v___y_389_, v___y_390_, v___y_391_);
}
else
{
uint8_t v___x_395_; lean_object* v___y_396_; uint8_t v___y_397_; 
v___x_395_ = 0;
lean_inc_ref(v_binderType_311_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqTrue___redArg(v_binderType_311_, v___y_382_, v___y_386_, v___y_388_, v___y_389_, v___y_390_, v___y_391_);
v___y_396_ = _res.v0;
v___y_397_ = _res.v1;
}
if (v___y_397_ == 0)
{
uint8_t v___x_398_; 
v___x_398_ = lean_unbox(v___y_396_);
lean_dec(v___y_396_);
if (v___x_398_ == 0)
{
lean_object* v___x_399_; uint8_t v_tag_400_; 
lean_dec_ref_known(v_e_298_, 3);
v___x_399_ = lean_box(0);
v_tag_400_ = 0;
struct lean_results_1 _res = {v___x_399_, v_tag_400_};
return _res;
}
else
{
lean_object* v_toCold_401_; lean_object* v_inheritedTraceOptions_402_; lean_object* v___y_403_; uint8_t v___y_404_; uint8_t v___x_405_; 
v_toCold_401_ = lean_ctor_get(v___y_390_, 0);
v_inheritedTraceOptions_402_ = lean_ctor_get(v_toCold_401_, 11);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateForallPropUp___lam__0(v_cls_335_, v_inheritedTraceOptions_402_, v___y_382_, v___y_383_, v___y_384_, v___y_385_, v___y_386_, v___y_387_, v___y_388_, v___y_389_, v___y_390_, v___y_391_);
v___y_403_ = _res.v0;
v___y_404_ = _res.v1;
}
v___x_405_ = lean_unbox(v___y_403_);
lean_dec(v___y_403_);
if (v___x_405_ == 0)
{
v___y_337_ = v___x_395_;
v___y_338_ = v___y_382_;
v___y_339_ = v___y_383_;
v___y_340_ = v___y_384_;
v___y_341_ = v___y_385_;
v___y_342_ = v___y_386_;
v___y_343_ = v___y_387_;
v___y_344_ = v___y_388_;
v___y_345_ = v___y_389_;
v___y_346_ = v___y_390_;
v___y_347_ = v___y_391_;
goto v___jp_336_;
}
else
{
lean_object* v___y_406_; uint8_t v___y_407_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_updateLastTag(v___y_382_, v___y_383_, v___y_384_, v___y_385_, v___y_386_, v___y_387_, v___y_388_, v___y_389_, v___y_390_, v___y_391_);
v___y_406_ = _res.v0;
v___y_407_ = _res.v1;
}
if (v___y_407_ == 0)
{
lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; lean_object* v___y_411_; uint8_t v___y_412_; 
lean_dec(v___y_406_);
v___x_408_ = lean_obj_once(&l_Lean_Meta_Grind_propagateForallPropUp___closed__13, &l_Lean_Meta_Grind_propagateForallPropUp___closed__13_once, _init_l_Lean_Meta_Grind_propagateForallPropUp___closed__13);
lean_inc_ref(v_e_298_);
v___x_409_ = l_Lean_MessageData_ofExpr(v_e_298_);
v___x_410_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_410_, 0, v___x_408_);
lean_ctor_set(v___x_410_, 1, v___x_409_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_propagateForallPropUp_spec__0___redArg(v_cls_335_, v___x_410_, v___y_388_, v___y_389_, v___y_390_, v___y_391_);
v___y_411_ = _res.v0;
v___y_412_ = _res.v1;
}
if (v___y_412_ == 0)
{
lean_dec(v___y_411_);
v___y_337_ = v___x_395_;
v___y_338_ = v___y_382_;
v___y_339_ = v___y_383_;
v___y_340_ = v___y_384_;
v___y_341_ = v___y_385_;
v___y_342_ = v___y_386_;
v___y_343_ = v___y_387_;
v___y_344_ = v___y_388_;
v___y_345_ = v___y_389_;
v___y_346_ = v___y_390_;
v___y_347_ = v___y_391_;
goto v___jp_336_;
}
else
{
lean_dec_ref_known(v_e_298_, 3);
struct lean_results_1 _res = {v___y_411_, v___y_412_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_298_, 3);
struct lean_results_1 _res = {v___y_406_, v___y_407_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_413_; 
lean_dec_ref_known(v_e_298_, 3);
v_tag_413_ = 1;
struct lean_results_1 _res = {v___y_396_, v_tag_413_};
return _res;
}
}
}
}
else
{
lean_object* v___x_422_; uint8_t v_tag_423_; 
lean_dec_ref(v_e_298_);
v___x_422_ = lean_box(0);
v_tag_423_ = 0;
struct lean_results_1 _res = {v___x_422_, v_tag_423_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateForallPropUp___boxed(lean_object* v_e_424_, lean_object* v_a_425_, lean_object* v_a_426_, lean_object* v_a_427_, lean_object* v_a_428_, lean_object* v_a_429_, lean_object* v_a_430_, lean_object* v_a_431_, lean_object* v_a_432_, lean_object* v_a_433_, lean_object* v_a_434_, lean_object* v_a_435_){
_start:
{
lean_object* v_res_436_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateForallPropUp(v_e_424_, v_a_425_, v_a_426_, v_a_427_, v_a_428_, v_a_429_, v_a_430_, v_a_431_, v_a_432_, v_a_433_, v_a_434_);
v_res_436_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_436_, 0, _res.v0);
}
lean_dec(v_a_434_);
lean_dec_ref(v_a_433_);
lean_dec(v_a_432_);
lean_dec_ref(v_a_431_);
lean_dec(v_a_430_);
lean_dec_ref(v_a_429_);
lean_dec(v_a_428_);
lean_dec_ref(v_a_427_);
lean_dec(v_a_426_);
lean_dec(v_a_425_);
return v_res_436_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_propagateForallPropUp_spec__0(lean_object* v_cls_437_, lean_object* v_msg_438_, lean_object* v___y_439_, lean_object* v___y_440_, lean_object* v___y_441_, lean_object* v___y_442_, lean_object* v___y_443_, lean_object* v___y_444_, lean_object* v___y_445_, lean_object* v___y_446_, lean_object* v___y_447_, lean_object* v___y_448_){
_start:
{
return l_Lean_addTrace___at___00Lean_Meta_Grind_propagateForallPropUp_spec__0___redArg(v_cls_437_, v_msg_438_, v___y_445_, v___y_446_, v___y_447_, v___y_448_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_propagateForallPropUp_spec__0___boxed(lean_object* v_cls_452_, lean_object* v_msg_453_, lean_object* v___y_454_, lean_object* v___y_455_, lean_object* v___y_456_, lean_object* v___y_457_, lean_object* v___y_458_, lean_object* v___y_459_, lean_object* v___y_460_, lean_object* v___y_461_, lean_object* v___y_462_, lean_object* v___y_463_, lean_object* v___y_464_){
_start:
{
lean_object* v_res_465_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_propagateForallPropUp_spec__0(v_cls_452_, v_msg_453_, v___y_454_, v___y_455_, v___y_456_, v___y_457_, v___y_458_, v___y_459_, v___y_460_, v___y_461_, v___y_462_, v___y_463_);
v_res_465_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_465_, 0, _res.v0);
}
lean_dec(v___y_463_);
lean_dec_ref(v___y_462_);
lean_dec(v___y_461_);
lean_dec_ref(v___y_460_);
lean_dec(v___y_459_);
lean_dec_ref(v___y_458_);
lean_dec(v___y_457_);
lean_dec_ref(v___y_456_);
lean_dec(v___y_455_);
lean_dec(v___y_454_);
return v_res_465_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_mkEMatchTheoremWithKind_x27_x3f(lean_object* v_origin_468_, lean_object* v_proof_469_, lean_object* v_kind_470_, lean_object* v_prios_471_, lean_object* v_a_472_, lean_object* v_a_473_, lean_object* v_a_474_, lean_object* v_a_475_){
_start:
{
lean_object* v___x_477_; uint8_t v___x_478_; uint8_t v___x_479_; lean_object* v___y_480_; uint8_t v___y_481_; 
v___x_477_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_mkEMatchTheoremWithKind_x27_x3f___closed__0));
v___x_478_ = 0;
v___x_479_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEMatchTheoremWithKind_x3f(v_origin_468_, v___x_477_, v_proof_469_, v_kind_470_, v_prios_471_, v___x_478_, v___x_478_, v___x_479_, v_a_472_, v_a_473_, v_a_474_, v_a_475_);
v___y_480_ = _res.v0;
v___y_481_ = _res.v1;
}
if (v___y_481_ == 0)
{
struct lean_results_1 _res = {v___y_480_, v___y_481_};
return _res;
}
else
{
uint8_t v___x_482_; 
v___x_482_ = l_Lean_Exception_isInterrupt(v___y_480_);
if (v___x_482_ == 0)
{
uint8_t v___x_483_; 
lean_inc(v___y_480_);
v___x_483_ = l_Lean_Exception_isRuntime(v___y_480_);
if (v___x_483_ == 0)
{
lean_object* v___x_484_; uint8_t v_tag_485_; 
lean_dec(v___y_480_);
v___x_484_ = lean_box(0);
v_tag_485_ = 0;
struct lean_results_1 _res = {v___x_484_, v_tag_485_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_480_, v___y_481_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_480_, v___y_481_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_mkEMatchTheoremWithKind_x27_x3f___boxed(lean_object* v_origin_486_, lean_object* v_proof_487_, lean_object* v_kind_488_, lean_object* v_prios_489_, lean_object* v_a_490_, lean_object* v_a_491_, lean_object* v_a_492_, lean_object* v_a_493_, lean_object* v_a_494_){
_start:
{
lean_object* v_res_495_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_mkEMatchTheoremWithKind_x27_x3f(v_origin_486_, v_proof_487_, v_kind_488_, v_prios_489_, v_a_490_, v_a_491_, v_a_492_, v_a_493_);
v_res_495_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_495_, 0, _res.v0);
}
lean_dec(v_a_493_);
lean_dec_ref(v_a_492_);
lean_dec(v_a_491_);
lean_dec_ref(v_a_490_);
return v_res_495_;
}
}
LEAN_EXPORT uint8_t l_List_beq___at___00__private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isNewPat_spec__0(lean_object* v_x_496_, lean_object* v_x_497_){
_start:
{
if (!lean_is_scalar(v_x_496_))
{
if (!lean_is_scalar(v_x_497_))
{
lean_object* v_head_501_; lean_object* v_tail_502_; lean_object* v_head_503_; lean_object* v_tail_504_; uint8_t v___x_505_; 
v_head_501_ = lean_ctor_get(v_x_496_, 0);
v_tail_502_ = lean_ctor_get(v_x_496_, 1);
v_head_503_ = lean_ctor_get(v_x_497_, 0);
v_tail_504_ = lean_ctor_get(v_x_497_, 1);
v___x_505_ = lean_expr_eqv(v_head_501_, v_head_503_);
if (v___x_505_ == 0)
{
return v___x_505_;
}
else
{
v_x_496_ = v_tail_502_;
v_x_497_ = v_tail_504_;
goto _start;
}
}
else
{
uint8_t v___x_500_; 
v___x_500_ = 0;
return v___x_500_;
}
}
else
{
if (!lean_is_scalar(v_x_497_))
{
uint8_t v___x_499_; 
v___x_499_ = 0;
return v___x_499_;
}
else
{
uint8_t v___x_498_; 
v___x_498_ = 1;
return v___x_498_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_beq___at___00__private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isNewPat_spec__0___boxed(lean_object* v_x_507_, lean_object* v_x_508_){
_start:
{
uint8_t v_res_509_; lean_object* v_r_510_; 
v_res_509_ = l_List_beq___at___00__private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isNewPat_spec__0(v_x_507_, v_x_508_);
lean_dec(v_x_508_);
lean_dec(v_x_507_);
v_r_510_ = lean_box(v_res_509_);
return v_r_510_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isNewPat_spec__1(lean_object* v_thm_x27_511_, lean_object* v_as_512_, size_t v_i_513_, size_t v_stop_514_){
_start:
{
uint8_t v___x_515_; 
v___x_515_ = lean_usize_dec_eq(v_i_513_, v_stop_514_);
if (v___x_515_ == 0)
{
lean_object* v_patterns_516_; lean_object* v___x_517_; uint8_t v___x_518_; 
v_patterns_516_ = lean_ctor_get(v_thm_x27_511_, 3);
v___x_517_ = lean_array_uget_borrowed(v_as_512_, v_i_513_);
v___x_518_ = l_List_beq___at___00__private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isNewPat_spec__0(v_patterns_516_, v___x_517_);
if (v___x_518_ == 0)
{
size_t v___x_519_; size_t v___x_520_; 
v___x_519_ = ((size_t)1ULL);
v___x_520_ = lean_usize_add(v_i_513_, v___x_519_);
v_i_513_ = v___x_520_;
goto _start;
}
else
{
return v___x_518_;
}
}
else
{
uint8_t v___x_522_; 
v___x_522_ = 0;
return v___x_522_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isNewPat_spec__1___boxed(lean_object* v_thm_x27_523_, lean_object* v_as_524_, lean_object* v_i_525_, lean_object* v_stop_526_){
_start:
{
size_t v_i_boxed_527_; size_t v_stop_boxed_528_; uint8_t v_res_529_; lean_object* v_r_530_; 
v_i_boxed_527_ = lean_unbox_usize(v_i_525_);
lean_dec(v_i_525_);
v_stop_boxed_528_ = lean_unbox_usize(v_stop_526_);
lean_dec(v_stop_526_);
v_res_529_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isNewPat_spec__1(v_thm_x27_523_, v_as_524_, v_i_boxed_527_, v_stop_boxed_528_);
lean_dec_ref(v_as_524_);
lean_dec_ref(v_thm_x27_523_);
v_r_530_ = lean_box(v_res_529_);
return v_r_530_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isNewPat(lean_object* v_patternsFoundSoFar_531_, lean_object* v_thm_x27_532_){
_start:
{
lean_object* v___x_533_; lean_object* v___x_534_; uint8_t v___x_535_; 
v___x_533_ = lean_unsigned_to_nat(0u);
v___x_534_ = lean_array_get_size(v_patternsFoundSoFar_531_);
v___x_535_ = lean_nat_dec_lt(v___x_533_, v___x_534_);
if (v___x_535_ == 0)
{
uint8_t v___x_536_; 
v___x_536_ = 1;
return v___x_536_;
}
else
{
if (v___x_535_ == 0)
{
return v___x_535_;
}
else
{
size_t v___x_537_; size_t v___x_538_; uint8_t v___x_539_; 
v___x_537_ = ((size_t)0ULL);
v___x_538_ = lean_usize_of_nat(v___x_534_);
v___x_539_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isNewPat_spec__1(v_thm_x27_532_, v_patternsFoundSoFar_531_, v___x_537_, v___x_538_);
if (v___x_539_ == 0)
{
return v___x_535_;
}
else
{
uint8_t v___x_540_; 
v___x_540_ = 0;
return v___x_540_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isNewPat___boxed(lean_object* v_patternsFoundSoFar_541_, lean_object* v_thm_x27_542_){
_start:
{
uint8_t v_res_543_; lean_object* v_r_544_; 
v_res_543_ = l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isNewPat(v_patternsFoundSoFar_541_, v_thm_x27_542_);
lean_dec_ref(v_thm_x27_542_);
lean_dec_ref(v_patternsFoundSoFar_541_);
v_r_544_ = lean_box(v_res_543_);
return v_r_544_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_getOrigin___redArg(lean_object* v_proof_556_, lean_object* v_a_557_, lean_object* v_a_558_){
_start:
{
lean_object* v___y_561_; lean_object* v___y_633_; uint8_t v___y_634_; 
lean_inc_ref(v_proof_556_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_proof_556_, v_a_558_);
v___y_633_ = _res.v0;
v___y_634_ = _res.v1;
}
if (v___y_634_ == 0)
{
lean_object* v___x_635_; uint8_t v___x_636_; 
v___x_635_ = l_Lean_Expr_cleanupAnnotations(v___y_633_);
lean_dec(v___y_633_);
v___x_636_ = l_Lean_Expr_isApp(v___x_635_);
if (v___x_636_ == 0)
{
lean_dec_ref(v___x_635_);
v___y_561_ = v_a_557_;
goto v___jp_560_;
}
else
{
lean_object* v___x_637_; uint8_t v___x_638_; 
v___x_637_ = l_Lean_Expr_appFnCleanup___redArg(v___x_635_);
v___x_638_ = l_Lean_Expr_isApp(v___x_637_);
if (v___x_638_ == 0)
{
lean_dec_ref(v___x_637_);
lean_dec_ref(v___x_635_);
v___y_561_ = v_a_557_;
goto v___jp_560_;
}
else
{
lean_object* v_arg_639_; lean_object* v___x_640_; lean_object* v___x_641_; uint8_t v___x_642_; 
v_arg_639_ = lean_ctor_get(v___x_635_, 1);
lean_inc_ref(v_arg_639_);
lean_dec_ref(v___x_635_);
v___x_640_ = l_Lean_Expr_appFnCleanup___redArg(v___x_637_);
lean_dec_ref(v___x_637_);
v___x_641_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_getOrigin___redArg___closed__3));
v___x_642_ = l_Lean_Expr_isConstOf(v___x_640_, v___x_641_);
if (v___x_642_ == 0)
{
uint8_t v___x_643_; 
v___x_643_ = l_Lean_Expr_isApp(v___x_640_);
if (v___x_643_ == 0)
{
lean_dec_ref(v___x_640_);
lean_dec_ref(v_arg_639_);
v___y_561_ = v_a_557_;
goto v___jp_560_;
}
else
{
lean_object* v___x_644_; uint8_t v___x_645_; 
v___x_644_ = l_Lean_Expr_appFnCleanup___redArg(v___x_640_);
lean_dec_ref(v___x_640_);
v___x_645_ = l_Lean_Expr_isApp(v___x_644_);
if (v___x_645_ == 0)
{
lean_dec_ref(v___x_644_);
lean_dec_ref(v_arg_639_);
v___y_561_ = v_a_557_;
goto v___jp_560_;
}
else
{
lean_object* v___x_646_; lean_object* v___x_647_; uint8_t v___x_648_; 
v___x_646_ = l_Lean_Expr_appFnCleanup___redArg(v___x_644_);
lean_dec_ref(v___x_644_);
v___x_647_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_getOrigin___redArg___closed__6));
v___x_648_ = l_Lean_Expr_isConstOf(v___x_646_, v___x_647_);
lean_dec_ref(v___x_646_);
if (v___x_648_ == 0)
{
lean_dec_ref(v_arg_639_);
v___y_561_ = v_a_557_;
goto v___jp_560_;
}
else
{
lean_dec_ref(v_proof_556_);
v_proof_556_ = v_arg_639_;
goto _start;
}
}
}
}
else
{
lean_dec_ref(v___x_640_);
lean_dec_ref(v_proof_556_);
v_proof_556_ = v_arg_639_;
goto _start;
}
}
}
}
else
{
uint8_t v_tag_653_; 
lean_dec_ref(v_proof_556_);
v_tag_653_ = 1;
struct lean_results_1 _res = {v___y_633_, v_tag_653_};
return _res;
}
v___jp_560_:
{
if (lean_ptr_tag(v_proof_556_) == 1)
{
lean_object* v_fvarId_562_; lean_object* v___x_563_; uint8_t v_tag_564_; 
v_fvarId_562_ = lean_ctor_get(v_proof_556_, 0);
lean_inc(v_fvarId_562_);
lean_dec_ref_known(v_proof_556_, 1);
v___x_563_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_563_, 0, v_fvarId_562_);
v_tag_564_ = 0;
struct lean_results_1 _res = {v___x_563_, v_tag_564_};
return _res;
}
else
{
lean_object* v___x_565_; lean_object* v_toGoalState_566_; lean_object* v_ematch_567_; lean_object* v_mvarId_568_; lean_object* v___x_570_; uint8_t v_isShared_571_; uint8_t v_isSharedCheck_631_; 
lean_dec_ref(v_proof_556_);
v___x_565_ = lean_st_ref_take(v___y_561_);
v_toGoalState_566_ = lean_ctor_get(v___x_565_, 0);
lean_inc_ref(v_toGoalState_566_);
v_ematch_567_ = lean_ctor_get(v_toGoalState_566_, 14);
lean_inc_ref(v_ematch_567_);
v_mvarId_568_ = lean_ctor_get(v___x_565_, 1);
v_isSharedCheck_631_ = !lean_is_exclusive(v___x_565_);
if (v_isSharedCheck_631_ == 0)
{
lean_object* v_unused_632_; 
v_unused_632_ = lean_ctor_get(v___x_565_, 0);
lean_dec(v_unused_632_);
v___x_570_ = v___x_565_;
v_isShared_571_ = v_isSharedCheck_631_;
goto v_resetjp_569_;
}
else
{
lean_inc(v_mvarId_568_);
lean_dec(v___x_565_);
v___x_570_ = lean_box(0);
v_isShared_571_ = v_isSharedCheck_631_;
goto v_resetjp_569_;
}
v_resetjp_569_:
{
lean_object* v_nextDeclIdx_572_; lean_object* v_enodeMap_573_; lean_object* v_exprs_574_; lean_object* v_parents_575_; lean_object* v_congrTable_576_; lean_object* v_appMap_577_; lean_object* v_indicesFound_578_; lean_object* v_toProcess_579_; lean_object* v_internalizing_580_; uint8_t v_inconsistent_581_; lean_object* v_nextIdx_582_; lean_object* v_newRawFacts_583_; lean_object* v_facts_584_; lean_object* v_extThms_585_; lean_object* v_numExtInstances_586_; lean_object* v_inj_587_; lean_object* v_split_588_; lean_object* v_clean_589_; lean_object* v_sstates_590_; lean_object* v_goalStack_591_; uint64_t v_introBase_592_; lean_object* v_numIntros_593_; lean_object* v_relevance_594_; lean_object* v___x_596_; uint8_t v_isShared_597_; uint8_t v_isSharedCheck_629_; 
v_nextDeclIdx_572_ = lean_ctor_get(v_toGoalState_566_, 0);
v_enodeMap_573_ = lean_ctor_get(v_toGoalState_566_, 1);
v_exprs_574_ = lean_ctor_get(v_toGoalState_566_, 2);
v_parents_575_ = lean_ctor_get(v_toGoalState_566_, 3);
v_congrTable_576_ = lean_ctor_get(v_toGoalState_566_, 4);
v_appMap_577_ = lean_ctor_get(v_toGoalState_566_, 5);
v_indicesFound_578_ = lean_ctor_get(v_toGoalState_566_, 6);
v_toProcess_579_ = lean_ctor_get(v_toGoalState_566_, 7);
v_internalizing_580_ = lean_ctor_get(v_toGoalState_566_, 8);
v_inconsistent_581_ = lean_ctor_get_uint8(v_toGoalState_566_, sizeof(void*)*22 + 8);
v_nextIdx_582_ = lean_ctor_get(v_toGoalState_566_, 9);
v_newRawFacts_583_ = lean_ctor_get(v_toGoalState_566_, 10);
v_facts_584_ = lean_ctor_get(v_toGoalState_566_, 11);
v_extThms_585_ = lean_ctor_get(v_toGoalState_566_, 12);
v_numExtInstances_586_ = lean_ctor_get(v_toGoalState_566_, 13);
v_inj_587_ = lean_ctor_get(v_toGoalState_566_, 15);
v_split_588_ = lean_ctor_get(v_toGoalState_566_, 16);
v_clean_589_ = lean_ctor_get(v_toGoalState_566_, 17);
v_sstates_590_ = lean_ctor_get(v_toGoalState_566_, 18);
v_goalStack_591_ = lean_ctor_get(v_toGoalState_566_, 19);
v_introBase_592_ = lean_ctor_get_uint64(v_toGoalState_566_, sizeof(void*)*22);
v_numIntros_593_ = lean_ctor_get(v_toGoalState_566_, 20);
v_relevance_594_ = lean_ctor_get(v_toGoalState_566_, 21);
v_isSharedCheck_629_ = !lean_is_exclusive(v_toGoalState_566_);
if (v_isSharedCheck_629_ == 0)
{
lean_object* v_unused_630_; 
v_unused_630_ = lean_ctor_get(v_toGoalState_566_, 14);
lean_dec(v_unused_630_);
v___x_596_ = v_toGoalState_566_;
v_isShared_597_ = v_isSharedCheck_629_;
goto v_resetjp_595_;
}
else
{
lean_inc(v_relevance_594_);
lean_inc(v_numIntros_593_);
lean_inc(v_goalStack_591_);
lean_inc(v_sstates_590_);
lean_inc(v_clean_589_);
lean_inc(v_split_588_);
lean_inc(v_inj_587_);
lean_inc(v_numExtInstances_586_);
lean_inc(v_extThms_585_);
lean_inc(v_facts_584_);
lean_inc(v_newRawFacts_583_);
lean_inc(v_nextIdx_582_);
lean_inc(v_internalizing_580_);
lean_inc(v_toProcess_579_);
lean_inc(v_indicesFound_578_);
lean_inc(v_appMap_577_);
lean_inc(v_congrTable_576_);
lean_inc(v_parents_575_);
lean_inc(v_exprs_574_);
lean_inc(v_enodeMap_573_);
lean_inc(v_nextDeclIdx_572_);
lean_dec(v_toGoalState_566_);
v___x_596_ = lean_box(0);
v_isShared_597_ = v_isSharedCheck_629_;
goto v_resetjp_595_;
}
v_resetjp_595_:
{
lean_object* v_thmMap_598_; lean_object* v_gmt_599_; lean_object* v_thms_600_; lean_object* v_newThms_601_; lean_object* v_numInstances_602_; lean_object* v_numDelayedInstances_603_; lean_object* v_num_604_; lean_object* v_preInstances_605_; lean_object* v_nextThmIdx_606_; lean_object* v_matchEqNames_607_; lean_object* v_delayedThmInsts_608_; lean_object* v___x_610_; uint8_t v_isShared_611_; uint8_t v_isSharedCheck_628_; 
v_thmMap_598_ = lean_ctor_get(v_ematch_567_, 0);
v_gmt_599_ = lean_ctor_get(v_ematch_567_, 1);
v_thms_600_ = lean_ctor_get(v_ematch_567_, 2);
v_newThms_601_ = lean_ctor_get(v_ematch_567_, 3);
v_numInstances_602_ = lean_ctor_get(v_ematch_567_, 4);
v_numDelayedInstances_603_ = lean_ctor_get(v_ematch_567_, 5);
v_num_604_ = lean_ctor_get(v_ematch_567_, 6);
v_preInstances_605_ = lean_ctor_get(v_ematch_567_, 7);
v_nextThmIdx_606_ = lean_ctor_get(v_ematch_567_, 8);
v_matchEqNames_607_ = lean_ctor_get(v_ematch_567_, 9);
v_delayedThmInsts_608_ = lean_ctor_get(v_ematch_567_, 10);
v_isSharedCheck_628_ = !lean_is_exclusive(v_ematch_567_);
if (v_isSharedCheck_628_ == 0)
{
v___x_610_ = v_ematch_567_;
v_isShared_611_ = v_isSharedCheck_628_;
goto v_resetjp_609_;
}
else
{
lean_inc(v_delayedThmInsts_608_);
lean_inc(v_matchEqNames_607_);
lean_inc(v_nextThmIdx_606_);
lean_inc(v_preInstances_605_);
lean_inc(v_num_604_);
lean_inc(v_numDelayedInstances_603_);
lean_inc(v_numInstances_602_);
lean_inc(v_newThms_601_);
lean_inc(v_thms_600_);
lean_inc(v_gmt_599_);
lean_inc(v_thmMap_598_);
lean_dec(v_ematch_567_);
v___x_610_ = lean_box(0);
v_isShared_611_ = v_isSharedCheck_628_;
goto v_resetjp_609_;
}
v_resetjp_609_:
{
lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_615_; 
v___x_612_ = lean_unsigned_to_nat(1u);
v___x_613_ = lean_nat_add(v_nextThmIdx_606_, v___x_612_);
if (v_isShared_611_ == 0)
{
lean_ctor_set(v___x_610_, 8, v___x_613_);
v___x_615_ = v___x_610_;
goto v_reusejp_614_;
}
else
{
lean_object* v_reuseFailAlloc_627_; 
v_reuseFailAlloc_627_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_627_, 0, v_thmMap_598_);
lean_ctor_set(v_reuseFailAlloc_627_, 1, v_gmt_599_);
lean_ctor_set(v_reuseFailAlloc_627_, 2, v_thms_600_);
lean_ctor_set(v_reuseFailAlloc_627_, 3, v_newThms_601_);
lean_ctor_set(v_reuseFailAlloc_627_, 4, v_numInstances_602_);
lean_ctor_set(v_reuseFailAlloc_627_, 5, v_numDelayedInstances_603_);
lean_ctor_set(v_reuseFailAlloc_627_, 6, v_num_604_);
lean_ctor_set(v_reuseFailAlloc_627_, 7, v_preInstances_605_);
lean_ctor_set(v_reuseFailAlloc_627_, 8, v___x_613_);
lean_ctor_set(v_reuseFailAlloc_627_, 9, v_matchEqNames_607_);
lean_ctor_set(v_reuseFailAlloc_627_, 10, v_delayedThmInsts_608_);
v___x_615_ = v_reuseFailAlloc_627_;
goto v_reusejp_614_;
}
v_reusejp_614_:
{
lean_object* v___x_617_; 
if (v_isShared_597_ == 0)
{
lean_ctor_set(v___x_596_, 14, v___x_615_);
v___x_617_ = v___x_596_;
goto v_reusejp_616_;
}
else
{
lean_object* v_reuseFailAlloc_626_; 
v_reuseFailAlloc_626_ = lean_alloc_ctor(0, 22, 9);
lean_ctor_set(v_reuseFailAlloc_626_, 0, v_nextDeclIdx_572_);
lean_ctor_set(v_reuseFailAlloc_626_, 1, v_enodeMap_573_);
lean_ctor_set(v_reuseFailAlloc_626_, 2, v_exprs_574_);
lean_ctor_set(v_reuseFailAlloc_626_, 3, v_parents_575_);
lean_ctor_set(v_reuseFailAlloc_626_, 4, v_congrTable_576_);
lean_ctor_set(v_reuseFailAlloc_626_, 5, v_appMap_577_);
lean_ctor_set(v_reuseFailAlloc_626_, 6, v_indicesFound_578_);
lean_ctor_set(v_reuseFailAlloc_626_, 7, v_toProcess_579_);
lean_ctor_set(v_reuseFailAlloc_626_, 8, v_internalizing_580_);
lean_ctor_set(v_reuseFailAlloc_626_, 9, v_nextIdx_582_);
lean_ctor_set(v_reuseFailAlloc_626_, 10, v_newRawFacts_583_);
lean_ctor_set(v_reuseFailAlloc_626_, 11, v_facts_584_);
lean_ctor_set(v_reuseFailAlloc_626_, 12, v_extThms_585_);
lean_ctor_set(v_reuseFailAlloc_626_, 13, v_numExtInstances_586_);
lean_ctor_set(v_reuseFailAlloc_626_, 14, v___x_615_);
lean_ctor_set(v_reuseFailAlloc_626_, 15, v_inj_587_);
lean_ctor_set(v_reuseFailAlloc_626_, 16, v_split_588_);
lean_ctor_set(v_reuseFailAlloc_626_, 17, v_clean_589_);
lean_ctor_set(v_reuseFailAlloc_626_, 18, v_sstates_590_);
lean_ctor_set(v_reuseFailAlloc_626_, 19, v_goalStack_591_);
lean_ctor_set(v_reuseFailAlloc_626_, 20, v_numIntros_593_);
lean_ctor_set(v_reuseFailAlloc_626_, 21, v_relevance_594_);
lean_ctor_set_uint8(v_reuseFailAlloc_626_, sizeof(void*)*22 + 8, v_inconsistent_581_);
lean_ctor_set_uint64(v_reuseFailAlloc_626_, sizeof(void*)*22, v_introBase_592_);
v___x_617_ = v_reuseFailAlloc_626_;
goto v_reusejp_616_;
}
v_reusejp_616_:
{
lean_object* v___x_619_; 
if (v_isShared_571_ == 0)
{
lean_ctor_set(v___x_570_, 0, v___x_617_);
v___x_619_ = v___x_570_;
goto v_reusejp_618_;
}
else
{
lean_object* v_reuseFailAlloc_625_; 
v_reuseFailAlloc_625_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_625_, 0, v___x_617_);
lean_ctor_set(v_reuseFailAlloc_625_, 1, v_mvarId_568_);
v___x_619_ = v_reuseFailAlloc_625_;
goto v_reusejp_618_;
}
v_reusejp_618_:
{
lean_object* v___x_620_; lean_object* v___x_621_; lean_object* v___x_622_; lean_object* v___x_623_; uint8_t v_tag_624_; 
v___x_620_ = lean_st_ref_put(v___y_561_, v___x_619_);
v___x_621_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_getOrigin___redArg___closed__1));
v___x_622_ = lean_name_append_index_after(v___x_621_, v_nextThmIdx_606_);
v___x_623_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_623_, 0, v___x_622_);
v_tag_624_ = 0;
struct lean_results_1 _res = {v___x_623_, v_tag_624_};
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
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_getOrigin___redArg___boxed(lean_object* v_proof_654_, lean_object* v_a_655_, lean_object* v_a_656_, lean_object* v_a_657_){
_start:
{
lean_object* v_res_658_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_getOrigin___redArg(v_proof_654_, v_a_655_, v_a_656_);
v_res_658_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_658_, 0, _res.v0);
}
lean_dec(v_a_656_);
lean_dec(v_a_655_);
return v_res_658_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_getOrigin(lean_object* v_proof_659_, lean_object* v_a_660_, lean_object* v_a_661_, lean_object* v_a_662_, lean_object* v_a_663_, lean_object* v_a_664_, lean_object* v_a_665_, lean_object* v_a_666_, lean_object* v_a_667_, lean_object* v_a_668_, lean_object* v_a_669_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_getOrigin___redArg(v_proof_659_, v_a_660_, v_a_667_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_getOrigin___boxed(lean_object* v_proof_673_, lean_object* v_a_674_, lean_object* v_a_675_, lean_object* v_a_676_, lean_object* v_a_677_, lean_object* v_a_678_, lean_object* v_a_679_, lean_object* v_a_680_, lean_object* v_a_681_, lean_object* v_a_682_, lean_object* v_a_683_, lean_object* v_a_684_){
_start:
{
lean_object* v_res_685_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_getOrigin(v_proof_673_, v_a_674_, v_a_675_, v_a_676_, v_a_677_, v_a_678_, v_a_679_, v_a_680_, v_a_681_, v_a_682_, v_a_683_);
v_res_685_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_685_, 0, _res.v0);
}
lean_dec(v_a_683_);
lean_dec_ref(v_a_682_);
lean_dec(v_a_681_);
lean_dec_ref(v_a_680_);
lean_dec(v_a_679_);
lean_dec_ref(v_a_678_);
lean_dec(v_a_677_);
lean_dec_ref(v_a_676_);
lean_dec(v_a_675_);
lean_dec(v_a_674_);
return v_res_685_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_Grind_checkAnchorRefsEMatchTheoremProof_spec__0(uint64_t v_a_686_, lean_object* v_as_687_, size_t v_i_688_, size_t v_stop_689_){
_start:
{
uint8_t v___x_690_; 
v___x_690_ = lean_usize_dec_eq(v_i_688_, v_stop_689_);
if (v___x_690_ == 0)
{
lean_object* v___x_691_; uint8_t v___x_692_; 
v___x_691_ = lean_array_uget_borrowed(v_as_687_, v_i_688_);
v___x_692_ = l_Lean_Meta_Grind_AnchorRef_matches(v___x_691_, v_a_686_);
if (v___x_692_ == 0)
{
size_t v___x_693_; size_t v___x_694_; 
v___x_693_ = ((size_t)1ULL);
v___x_694_ = lean_usize_add(v_i_688_, v___x_693_);
v_i_688_ = v___x_694_;
goto _start;
}
else
{
return v___x_692_;
}
}
else
{
uint8_t v___x_696_; 
v___x_696_ = 0;
return v___x_696_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_Grind_checkAnchorRefsEMatchTheoremProof_spec__0___boxed(lean_object* v_a_697_, lean_object* v_as_698_, lean_object* v_i_699_, lean_object* v_stop_700_){
_start:
{
uint64_t v_a_3279__boxed_701_; size_t v_i_boxed_702_; size_t v_stop_boxed_703_; uint8_t v_res_704_; lean_object* v_r_705_; 
v_a_3279__boxed_701_ = lean_unbox_uint64(v_a_697_);
lean_dec_ref(v_a_697_);
v_i_boxed_702_ = lean_unbox_usize(v_i_699_);
lean_dec(v_i_699_);
v_stop_boxed_703_ = lean_unbox_usize(v_stop_700_);
lean_dec(v_stop_700_);
v_res_704_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_Grind_checkAnchorRefsEMatchTheoremProof_spec__0(v_a_3279__boxed_701_, v_as_698_, v_i_boxed_702_, v_stop_boxed_703_);
lean_dec_ref(v_as_698_);
v_r_705_ = lean_box(v_res_704_);
return v_r_705_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_checkAnchorRefsEMatchTheoremProof(lean_object* v_proof_706_, lean_object* v_a_707_, lean_object* v_a_708_, lean_object* v_a_709_, lean_object* v_a_710_, lean_object* v_a_711_, lean_object* v_a_712_, lean_object* v_a_713_, lean_object* v_a_714_, lean_object* v_a_715_){
_start:
{
lean_object* v___y_717_; uint8_t v___y_718_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getAnchorRefs___redArg(v_a_708_);
v___y_717_ = _res.v0;
v___y_718_ = _res.v1;
}
if (v___y_718_ == 0)
{
if (lean_obj_tag(v___y_717_) == 1)
{
lean_object* v_val_719_; lean_object* v___x_720_; 
v_val_719_ = lean_ctor_get(v___y_717_, 0);
lean_inc(v_val_719_);
lean_dec_ref_known(v___y_717_, 1);
v___x_720_ = lean_infer_type(v_proof_706_, v_a_712_, v_a_713_, v_a_714_, v_a_715_);
if (lean_ptr_tag(v___x_720_) == 0)
{
lean_object* v_a_721_; lean_object* v___y_722_; uint8_t v___y_723_; 
v_a_721_ = lean_ctor_get(v___x_720_, 0);
lean_inc(v_a_721_);
lean_dec_ref_known(v___x_720_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getAnchor(v_a_721_, v_a_707_, v_a_708_, v_a_709_, v_a_710_, v_a_711_, v_a_712_, v_a_713_, v_a_714_, v_a_715_);
v___y_722_ = _res.v0;
v___y_723_ = _res.v1;
}
if (v___y_723_ == 0)
{
lean_object* v___x_724_; lean_object* v___x_725_; uint8_t v___x_726_; 
v___x_724_ = lean_unsigned_to_nat(0u);
v___x_725_ = lean_array_get_size(v_val_719_);
v___x_726_ = lean_nat_dec_lt(v___x_724_, v___x_725_);
if (v___x_726_ == 0)
{
uint8_t v_tag_727_; lean_object* v___x_728_; 
lean_dec(v___y_722_);
lean_dec(v_val_719_);
v_tag_727_ = 0;
v___x_728_ = lean_box(v___x_726_);
struct lean_results_1 _res = {v___x_728_, v_tag_727_};
return _res;
}
else
{
if (v___x_726_ == 0)
{
uint8_t v_tag_729_; lean_object* v___x_730_; 
lean_dec(v___y_722_);
lean_dec(v_val_719_);
v_tag_729_ = 0;
v___x_730_ = lean_box(v___x_726_);
struct lean_results_1 _res = {v___x_730_, v_tag_729_};
return _res;
}
else
{
size_t v___x_731_; size_t v___x_732_; uint64_t v___x_733_; uint8_t v___x_734_; uint8_t v_tag_735_; lean_object* v___x_736_; 
v___x_731_ = ((size_t)0ULL);
v___x_732_ = lean_usize_of_nat(v___x_725_);
v___x_733_ = lean_unbox_uint64(v___y_722_);
lean_dec(v___y_722_);
v___x_734_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_Grind_checkAnchorRefsEMatchTheoremProof_spec__0(v___x_733_, v_val_719_, v___x_731_, v___x_732_);
lean_dec(v_val_719_);
v_tag_735_ = 0;
v___x_736_ = lean_box(v___x_734_);
struct lean_results_1 _res = {v___x_736_, v_tag_735_};
return _res;
}
}
}
else
{
uint8_t v_tag_737_; 
lean_dec(v_val_719_);
v_tag_737_ = 1;
struct lean_results_1 _res = {v___y_722_, v_tag_737_};
return _res;
}
}
else
{
lean_object* v_a_738_; uint8_t v_tag_739_; 
lean_dec(v_val_719_);
v_a_738_ = lean_ctor_get(v___x_720_, 0);
lean_inc(v_a_738_);
lean_dec_ref_known(v___x_720_, 1);
v_tag_739_ = 1;
struct lean_results_1 _res = {v_a_738_, v_tag_739_};
return _res;
}
}
else
{
uint8_t v___x_740_; uint8_t v_tag_741_; lean_object* v___x_742_; 
lean_dec(v___y_717_);
lean_dec_ref(v_proof_706_);
v___x_740_ = 1;
v_tag_741_ = 0;
v___x_742_ = lean_box(v___x_740_);
struct lean_results_1 _res = {v___x_742_, v_tag_741_};
return _res;
}
}
else
{
uint8_t v_tag_743_; 
lean_dec_ref(v_proof_706_);
v_tag_743_ = 1;
struct lean_results_1 _res = {v___y_717_, v_tag_743_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_checkAnchorRefsEMatchTheoremProof___boxed(lean_object* v_proof_744_, lean_object* v_a_745_, lean_object* v_a_746_, lean_object* v_a_747_, lean_object* v_a_748_, lean_object* v_a_749_, lean_object* v_a_750_, lean_object* v_a_751_, lean_object* v_a_752_, lean_object* v_a_753_, lean_object* v_a_754_){
_start:
{
lean_object* v_res_755_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_checkAnchorRefsEMatchTheoremProof(v_proof_744_, v_a_745_, v_a_746_, v_a_747_, v_a_748_, v_a_749_, v_a_750_, v_a_751_, v_a_752_, v_a_753_);
v_res_755_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_755_, 0, _res.v0);
}
lean_dec(v_a_753_);
lean_dec_ref(v_a_752_);
lean_dec(v_a_751_);
lean_dec_ref(v_a_750_);
lean_dec(v_a_749_);
lean_dec_ref(v_a_748_);
lean_dec(v_a_747_);
lean_dec_ref(v_a_746_);
lean_dec(v_a_745_);
return v_res_755_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_addLocalEMatchTheorems_spec__0(lean_object* v_a_756_, lean_object* v_as_757_, size_t v_sz_758_, size_t v_i_759_, lean_object* v_b_760_, lean_object* v___y_761_, lean_object* v___y_762_, lean_object* v___y_763_, lean_object* v___y_764_, lean_object* v___y_765_, lean_object* v___y_766_, lean_object* v___y_767_, lean_object* v___y_768_, lean_object* v___y_769_, lean_object* v___y_770_){
_start:
{
lean_object* v_a_773_; uint8_t v___x_778_; 
v___x_778_ = lean_usize_dec_lt(v_i_759_, v_sz_758_);
if (v___x_778_ == 0)
{
uint8_t v_tag_779_; 
lean_dec(v_a_756_);
v_tag_779_ = 0;
struct lean_results_1 _res = {v_b_760_, v_tag_779_};
return _res;
}
else
{
lean_object* v_a_780_; uint8_t v___x_781_; 
v_a_780_ = lean_array_uget_borrowed(v_as_757_, v_i_759_);
v___x_781_ = l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isNewPat(v_b_760_, v_a_780_);
if (v___x_781_ == 0)
{
v_a_773_ = v_b_760_;
goto v___jp_772_;
}
else
{
lean_object* v___y_782_; uint8_t v___y_783_; 
lean_inc(v_a_756_);
lean_inc(v_a_780_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_activateTheorem(v_a_780_, v_a_756_, v___y_761_, v___y_762_, v___y_763_, v___y_764_, v___y_765_, v___y_766_, v___y_767_, v___y_768_, v___y_769_, v___y_770_);
v___y_782_ = _res.v0;
v___y_783_ = _res.v1;
}
if (v___y_783_ == 0)
{
lean_object* v_patterns_784_; lean_object* v___x_785_; 
lean_dec(v___y_782_);
v_patterns_784_ = lean_ctor_get(v_a_780_, 3);
lean_inc(v_patterns_784_);
v___x_785_ = lean_array_push(v_b_760_, v_patterns_784_);
v_a_773_ = v___x_785_;
goto v___jp_772_;
}
else
{
uint8_t v_tag_786_; 
lean_dec_ref(v_b_760_);
lean_dec(v_a_756_);
v_tag_786_ = 1;
struct lean_results_1 _res = {v___y_782_, v_tag_786_};
return _res;
}
}
}
v___jp_772_:
{
size_t v___x_774_; size_t v___x_775_; 
v___x_774_ = ((size_t)1ULL);
v___x_775_ = lean_usize_add(v_i_759_, v___x_774_);
v_i_759_ = v___x_775_;
v_b_760_ = v_a_773_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_addLocalEMatchTheorems_spec__0___boxed(lean_object* v_a_787_, lean_object* v_as_788_, lean_object* v_sz_789_, lean_object* v_i_790_, lean_object* v_b_791_, lean_object* v___y_792_, lean_object* v___y_793_, lean_object* v___y_794_, lean_object* v___y_795_, lean_object* v___y_796_, lean_object* v___y_797_, lean_object* v___y_798_, lean_object* v___y_799_, lean_object* v___y_800_, lean_object* v___y_801_, lean_object* v___y_802_){
_start:
{
size_t v_sz_boxed_803_; size_t v_i_boxed_804_; lean_object* v_res_805_; 
v_sz_boxed_803_ = lean_unbox_usize(v_sz_789_);
lean_dec(v_sz_789_);
v_i_boxed_804_ = lean_unbox_usize(v_i_790_);
lean_dec(v_i_790_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_addLocalEMatchTheorems_spec__0(v_a_787_, v_as_788_, v_sz_boxed_803_, v_i_boxed_804_, v_b_791_, v___y_792_, v___y_793_, v___y_794_, v___y_795_, v___y_796_, v___y_797_, v___y_798_, v___y_799_, v___y_800_, v___y_801_);
v_res_805_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_805_, 0, _res.v0);
}
lean_dec(v___y_801_);
lean_dec_ref(v___y_800_);
lean_dec(v___y_799_);
lean_dec_ref(v___y_798_);
lean_dec(v___y_797_);
lean_dec_ref(v___y_796_);
lean_dec(v___y_795_);
lean_dec_ref(v___y_794_);
lean_dec(v___y_793_);
lean_dec(v___y_792_);
lean_dec_ref(v_as_788_);
return v_res_805_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_addLocalEMatchTheorems___closed__1(void){
_start:
{
lean_object* v___x_807_; lean_object* v___x_808_; 
v___x_807_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_addLocalEMatchTheorems___closed__0));
v___x_808_ = l_Lean_stringToMessageData(v___x_807_);
return v___x_808_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_addLocalEMatchTheorems(lean_object* v_e_813_, lean_object* v_a_814_, lean_object* v_a_815_, lean_object* v_a_816_, lean_object* v_a_817_, lean_object* v_a_818_, lean_object* v_a_819_, lean_object* v_a_820_, lean_object* v_a_821_, lean_object* v_a_822_, lean_object* v_a_823_){
_start:
{
lean_object* v___y_825_; uint8_t v___y_826_; 
lean_inc_ref(v_e_813_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqTrueProof(v_e_813_, v_a_814_, v_a_815_, v_a_816_, v_a_817_, v_a_818_, v_a_819_, v_a_820_, v_a_821_, v_a_822_, v_a_823_);
v___y_825_ = _res.v0;
v___y_826_ = _res.v1;
}
if (v___y_826_ == 0)
{
lean_object* v___y_827_; uint8_t v___y_828_; 
lean_inc(v___y_825_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_getOrigin___redArg(v___y_825_, v_a_814_, v_a_821_);
v___y_827_ = _res.v0;
v___y_828_ = _res.v1;
}
if (v___y_828_ == 0)
{
lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v___y_831_; uint8_t v___y_832_; 
lean_inc_ref_n(v_e_813_, 2);
v___x_829_ = l_Lean_Meta_mkOfEqTrueCore(v_e_813_, v___y_825_);
v___x_830_ = l_Lean_Meta_mkExpectedPropHint(v___x_829_, v_e_813_);
lean_inc_ref(v___x_830_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_checkAnchorRefsEMatchTheoremProof(v___x_830_, v_a_815_, v_a_816_, v_a_817_, v_a_818_, v_a_819_, v_a_820_, v_a_821_, v_a_822_, v_a_823_);
v___y_831_ = _res.v0;
v___y_832_ = _res.v1;
}
if (v___y_832_ == 0)
{
uint8_t v___x_833_; 
v___x_833_ = lean_unbox(v___y_831_);
lean_dec(v___y_831_);
if (v___x_833_ == 0)
{
lean_object* v___x_834_; uint8_t v_tag_835_; 
lean_dec_ref(v___x_830_);
lean_dec(v___y_827_);
lean_dec_ref(v_e_813_);
v___x_834_ = lean_box(0);
v_tag_835_ = 0;
struct lean_results_1 _res = {v___x_834_, v_tag_835_};
return _res;
}
else
{
lean_object* v___x_836_; lean_object* v_toGoalState_837_; lean_object* v_ematch_838_; lean_object* v_newThms_839_; lean_object* v_size_840_; lean_object* v___y_842_; lean_object* v___y_843_; lean_object* v___y_844_; lean_object* v___y_845_; lean_object* v___y_846_; lean_object* v___y_847_; lean_object* v___y_848_; lean_object* v___y_875_; uint8_t v___y_876_; 
v___x_836_ = lean_st_ref_get(v_a_814_);
v_toGoalState_837_ = lean_ctor_get(v___x_836_, 0);
lean_inc_ref(v_toGoalState_837_);
lean_dec(v___x_836_);
v_ematch_838_ = lean_ctor_get(v_toGoalState_837_, 14);
lean_inc_ref(v_ematch_838_);
lean_dec_ref(v_toGoalState_837_);
v_newThms_839_ = lean_ctor_get(v_ematch_838_, 3);
lean_inc_ref(v_newThms_839_);
lean_dec_ref(v_ematch_838_);
v_size_840_ = lean_ctor_get(v_newThms_839_, 2);
lean_inc(v_size_840_);
lean_dec_ref(v_newThms_839_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v_e_813_, v_a_814_);
v___y_875_ = _res.v0;
v___y_876_ = _res.v1;
}
if (v___y_876_ == 0)
{
lean_object* v___x_877_; lean_object* v___y_878_; uint8_t v___y_879_; 
v___x_877_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_addLocalEMatchTheorems___closed__2));
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getSymbolPriorities___redArg(v_a_816_);
v___y_878_ = _res.v0;
v___y_879_ = _res.v1;
}
if (v___y_879_ == 0)
{
lean_object* v___x_880_; uint8_t v___x_881_; lean_object* v___y_883_; lean_object* v___y_884_; lean_object* v___y_885_; lean_object* v___y_886_; lean_object* v___y_887_; lean_object* v___y_888_; lean_object* v___y_889_; lean_object* v___y_890_; lean_object* v___y_891_; lean_object* v___y_892_; lean_object* v_patternsFoundSoFar_907_; lean_object* v___y_908_; lean_object* v___y_909_; lean_object* v___y_910_; lean_object* v___y_911_; lean_object* v___y_912_; lean_object* v___y_913_; lean_object* v___y_914_; lean_object* v___y_915_; lean_object* v___y_916_; lean_object* v___y_917_; lean_object* v___y_926_; uint8_t v___y_927_; 
v___x_880_ = lean_unsigned_to_nat(1000u);
v___x_881_ = 0;
lean_inc(v___y_878_);
lean_inc_ref(v___x_830_);
lean_inc(v___y_827_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEMatchTheoremUsingSingletonPatterns(v___y_827_, v___x_877_, v___x_830_, v___x_880_, v___y_878_, v___x_881_, v_a_820_, v_a_821_, v_a_822_, v_a_823_);
v___y_926_ = _res.v0;
v___y_927_ = _res.v1;
}
if (v___y_927_ == 0)
{
size_t v_sz_928_; size_t v___x_929_; lean_object* v___y_930_; uint8_t v___y_931_; 
v_sz_928_ = lean_array_size(v___y_926_);
v___x_929_ = ((size_t)0ULL);
lean_inc(v___y_875_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_addLocalEMatchTheorems_spec__0(v___y_875_, v___y_926_, v_sz_928_, v___x_929_, v___x_877_, v_a_814_, v_a_815_, v_a_816_, v_a_817_, v_a_818_, v_a_819_, v_a_820_, v_a_821_, v_a_822_, v_a_823_);
v___y_930_ = _res.v0;
v___y_931_ = _res.v1;
}
lean_dec(v___y_926_);
if (v___y_931_ == 0)
{
lean_object* v___x_932_; lean_object* v___y_933_; uint8_t v___y_934_; 
v___x_932_ = lean_box(6);
lean_inc(v___y_878_);
lean_inc_ref(v___x_830_);
lean_inc(v___y_827_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_mkEMatchTheoremWithKind_x27_x3f(v___y_827_, v___x_830_, v___x_932_, v___y_878_, v_a_820_, v_a_821_, v_a_822_, v_a_823_);
v___y_933_ = _res.v0;
v___y_934_ = _res.v1;
}
if (v___y_934_ == 0)
{
if (lean_obj_tag(v___y_933_) == 1)
{
lean_object* v_val_935_; uint8_t v___x_936_; 
v_val_935_ = lean_ctor_get(v___y_933_, 0);
lean_inc(v_val_935_);
lean_dec_ref_known(v___y_933_, 1);
v___x_936_ = l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isNewPat(v___y_930_, v_val_935_);
if (v___x_936_ == 0)
{
lean_dec(v_val_935_);
v_patternsFoundSoFar_907_ = v___y_930_;
v___y_908_ = v_a_814_;
v___y_909_ = v_a_815_;
v___y_910_ = v_a_816_;
v___y_911_ = v_a_817_;
v___y_912_ = v_a_818_;
v___y_913_ = v_a_819_;
v___y_914_ = v_a_820_;
v___y_915_ = v_a_821_;
v___y_916_ = v_a_822_;
v___y_917_ = v_a_823_;
goto v___jp_906_;
}
else
{
lean_object* v___y_937_; uint8_t v___y_938_; 
lean_inc(v___y_875_);
lean_inc(v_val_935_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_activateTheorem(v_val_935_, v___y_875_, v_a_814_, v_a_815_, v_a_816_, v_a_817_, v_a_818_, v_a_819_, v_a_820_, v_a_821_, v_a_822_, v_a_823_);
v___y_937_ = _res.v0;
v___y_938_ = _res.v1;
}
if (v___y_938_ == 0)
{
lean_object* v_patterns_939_; lean_object* v___x_940_; 
lean_dec(v___y_937_);
v_patterns_939_ = lean_ctor_get(v_val_935_, 3);
lean_inc(v_patterns_939_);
lean_dec(v_val_935_);
v___x_940_ = lean_array_push(v___y_930_, v_patterns_939_);
v_patternsFoundSoFar_907_ = v___x_940_;
v___y_908_ = v_a_814_;
v___y_909_ = v_a_815_;
v___y_910_ = v_a_816_;
v___y_911_ = v_a_817_;
v___y_912_ = v_a_818_;
v___y_913_ = v_a_819_;
v___y_914_ = v_a_820_;
v___y_915_ = v_a_821_;
v___y_916_ = v_a_822_;
v___y_917_ = v_a_823_;
goto v___jp_906_;
}
else
{
lean_dec(v_val_935_);
lean_dec(v___y_930_);
lean_dec(v___y_878_);
lean_dec(v___y_875_);
lean_dec(v_size_840_);
lean_dec_ref(v___x_830_);
lean_dec(v___y_827_);
lean_dec_ref(v_e_813_);
struct lean_results_1 _res = {v___y_937_, v___y_938_};
return _res;
}
}
}
else
{
lean_dec(v___y_933_);
v_patternsFoundSoFar_907_ = v___y_930_;
v___y_908_ = v_a_814_;
v___y_909_ = v_a_815_;
v___y_910_ = v_a_816_;
v___y_911_ = v_a_817_;
v___y_912_ = v_a_818_;
v___y_913_ = v_a_819_;
v___y_914_ = v_a_820_;
v___y_915_ = v_a_821_;
v___y_916_ = v_a_822_;
v___y_917_ = v_a_823_;
goto v___jp_906_;
}
}
else
{
uint8_t v_tag_941_; 
lean_dec(v___y_930_);
lean_dec(v___y_878_);
lean_dec(v___y_875_);
lean_dec(v_size_840_);
lean_dec_ref(v___x_830_);
lean_dec(v___y_827_);
lean_dec_ref(v_e_813_);
v_tag_941_ = 1;
struct lean_results_1 _res = {v___y_933_, v_tag_941_};
return _res;
}
}
else
{
uint8_t v_tag_942_; 
lean_dec(v___y_878_);
lean_dec(v___y_875_);
lean_dec(v_size_840_);
lean_dec_ref(v___x_830_);
lean_dec(v___y_827_);
lean_dec_ref(v_e_813_);
v_tag_942_ = 1;
struct lean_results_1 _res = {v___y_930_, v_tag_942_};
return _res;
}
}
else
{
uint8_t v_tag_943_; 
lean_dec(v___y_878_);
lean_dec(v___y_875_);
lean_dec(v_size_840_);
lean_dec_ref(v___x_830_);
lean_dec(v___y_827_);
lean_dec_ref(v_e_813_);
v_tag_943_ = 1;
struct lean_results_1 _res = {v___y_926_, v_tag_943_};
return _res;
}
v___jp_882_:
{
lean_object* v___x_893_; lean_object* v_toGoalState_894_; lean_object* v_ematch_895_; lean_object* v_newThms_896_; lean_object* v_size_897_; uint8_t v___x_898_; 
v___x_893_ = lean_st_ref_get(v___y_883_);
v_toGoalState_894_ = lean_ctor_get(v___x_893_, 0);
lean_inc_ref(v_toGoalState_894_);
lean_dec(v___x_893_);
v_ematch_895_ = lean_ctor_get(v_toGoalState_894_, 14);
lean_inc_ref(v_ematch_895_);
lean_dec_ref(v_toGoalState_894_);
v_newThms_896_ = lean_ctor_get(v_ematch_895_, 3);
lean_inc_ref(v_newThms_896_);
lean_dec_ref(v_ematch_895_);
v_size_897_ = lean_ctor_get(v_newThms_896_, 2);
lean_inc(v_size_897_);
lean_dec_ref(v_newThms_896_);
v___x_898_ = lean_nat_dec_eq(v_size_897_, v_size_840_);
lean_dec(v_size_897_);
if (v___x_898_ == 0)
{
lean_dec(v___y_878_);
lean_dec(v___y_875_);
lean_dec_ref(v___x_830_);
lean_dec(v___y_827_);
v___y_842_ = v___y_883_;
v___y_843_ = v___y_887_;
v___y_844_ = v___y_888_;
v___y_845_ = v___y_889_;
v___y_846_ = v___y_890_;
v___y_847_ = v___y_891_;
v___y_848_ = v___y_892_;
goto v___jp_841_;
}
else
{
lean_object* v___x_899_; lean_object* v___y_900_; uint8_t v___y_901_; 
v___x_899_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_addLocalEMatchTheorems___closed__3));
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_mkEMatchTheoremWithKind_x27_x3f(v___y_827_, v___x_830_, v___x_899_, v___y_878_, v___y_889_, v___y_890_, v___y_891_, v___y_892_);
v___y_900_ = _res.v0;
v___y_901_ = _res.v1;
}
if (v___y_901_ == 0)
{
if (lean_obj_tag(v___y_900_) == 1)
{
lean_object* v_val_902_; lean_object* v___y_903_; uint8_t v___y_904_; 
v_val_902_ = lean_ctor_get(v___y_900_, 0);
lean_inc(v_val_902_);
lean_dec_ref_known(v___y_900_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_activateTheorem(v_val_902_, v___y_875_, v___y_883_, v___y_884_, v___y_885_, v___y_886_, v___y_887_, v___y_888_, v___y_889_, v___y_890_, v___y_891_, v___y_892_);
v___y_903_ = _res.v0;
v___y_904_ = _res.v1;
}
if (v___y_904_ == 0)
{
lean_dec(v___y_903_);
v___y_842_ = v___y_883_;
v___y_843_ = v___y_887_;
v___y_844_ = v___y_888_;
v___y_845_ = v___y_889_;
v___y_846_ = v___y_890_;
v___y_847_ = v___y_891_;
v___y_848_ = v___y_892_;
goto v___jp_841_;
}
else
{
lean_dec(v_size_840_);
lean_dec_ref(v_e_813_);
struct lean_results_1 _res = {v___y_903_, v___y_904_};
return _res;
}
}
else
{
lean_dec(v___y_900_);
lean_dec(v___y_875_);
v___y_842_ = v___y_883_;
v___y_843_ = v___y_887_;
v___y_844_ = v___y_888_;
v___y_845_ = v___y_889_;
v___y_846_ = v___y_890_;
v___y_847_ = v___y_891_;
v___y_848_ = v___y_892_;
goto v___jp_841_;
}
}
else
{
uint8_t v_tag_905_; 
lean_dec(v___y_875_);
lean_dec(v_size_840_);
lean_dec_ref(v_e_813_);
v_tag_905_ = 1;
struct lean_results_1 _res = {v___y_900_, v_tag_905_};
return _res;
}
}
}
v___jp_906_:
{
lean_object* v___x_918_; lean_object* v___y_919_; uint8_t v___y_920_; 
v___x_918_ = lean_box(7);
lean_inc(v___y_878_);
lean_inc_ref(v___x_830_);
lean_inc(v___y_827_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_mkEMatchTheoremWithKind_x27_x3f(v___y_827_, v___x_830_, v___x_918_, v___y_878_, v___y_914_, v___y_915_, v___y_916_, v___y_917_);
v___y_919_ = _res.v0;
v___y_920_ = _res.v1;
}
if (v___y_920_ == 0)
{
if (lean_obj_tag(v___y_919_) == 1)
{
lean_object* v_val_921_; uint8_t v___x_922_; 
v_val_921_ = lean_ctor_get(v___y_919_, 0);
lean_inc(v_val_921_);
lean_dec_ref_known(v___y_919_, 1);
v___x_922_ = l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isNewPat(v_patternsFoundSoFar_907_, v_val_921_);
lean_dec_ref(v_patternsFoundSoFar_907_);
if (v___x_922_ == 0)
{
lean_dec(v_val_921_);
v___y_883_ = v___y_908_;
v___y_884_ = v___y_909_;
v___y_885_ = v___y_910_;
v___y_886_ = v___y_911_;
v___y_887_ = v___y_912_;
v___y_888_ = v___y_913_;
v___y_889_ = v___y_914_;
v___y_890_ = v___y_915_;
v___y_891_ = v___y_916_;
v___y_892_ = v___y_917_;
goto v___jp_882_;
}
else
{
lean_object* v___y_923_; uint8_t v___y_924_; 
lean_inc(v___y_875_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_activateTheorem(v_val_921_, v___y_875_, v___y_908_, v___y_909_, v___y_910_, v___y_911_, v___y_912_, v___y_913_, v___y_914_, v___y_915_, v___y_916_, v___y_917_);
v___y_923_ = _res.v0;
v___y_924_ = _res.v1;
}
if (v___y_924_ == 0)
{
lean_dec(v___y_923_);
v___y_883_ = v___y_908_;
v___y_884_ = v___y_909_;
v___y_885_ = v___y_910_;
v___y_886_ = v___y_911_;
v___y_887_ = v___y_912_;
v___y_888_ = v___y_913_;
v___y_889_ = v___y_914_;
v___y_890_ = v___y_915_;
v___y_891_ = v___y_916_;
v___y_892_ = v___y_917_;
goto v___jp_882_;
}
else
{
lean_dec(v___y_878_);
lean_dec(v___y_875_);
lean_dec(v_size_840_);
lean_dec_ref(v___x_830_);
lean_dec(v___y_827_);
lean_dec_ref(v_e_813_);
struct lean_results_1 _res = {v___y_923_, v___y_924_};
return _res;
}
}
}
else
{
lean_dec(v___y_919_);
lean_dec_ref(v_patternsFoundSoFar_907_);
v___y_883_ = v___y_908_;
v___y_884_ = v___y_909_;
v___y_885_ = v___y_910_;
v___y_886_ = v___y_911_;
v___y_887_ = v___y_912_;
v___y_888_ = v___y_913_;
v___y_889_ = v___y_914_;
v___y_890_ = v___y_915_;
v___y_891_ = v___y_916_;
v___y_892_ = v___y_917_;
goto v___jp_882_;
}
}
else
{
uint8_t v_tag_925_; 
lean_dec_ref(v_patternsFoundSoFar_907_);
lean_dec(v___y_878_);
lean_dec(v___y_875_);
lean_dec(v_size_840_);
lean_dec_ref(v___x_830_);
lean_dec(v___y_827_);
lean_dec_ref(v_e_813_);
v_tag_925_ = 1;
struct lean_results_1 _res = {v___y_919_, v_tag_925_};
return _res;
}
}
}
else
{
uint8_t v_tag_944_; 
lean_dec(v___y_875_);
lean_dec(v_size_840_);
lean_dec_ref(v___x_830_);
lean_dec(v___y_827_);
lean_dec_ref(v_e_813_);
v_tag_944_ = 1;
struct lean_results_1 _res = {v___y_878_, v_tag_944_};
return _res;
}
}
else
{
uint8_t v_tag_945_; 
lean_dec(v_size_840_);
lean_dec_ref(v___x_830_);
lean_dec(v___y_827_);
lean_dec_ref(v_e_813_);
v_tag_945_ = 1;
struct lean_results_1 _res = {v___y_875_, v_tag_945_};
return _res;
}
v___jp_841_:
{
lean_object* v___x_849_; lean_object* v_toGoalState_850_; lean_object* v___x_852_; uint8_t v_isShared_853_; uint8_t v_isSharedCheck_873_; 
v___x_849_ = lean_st_ref_get(v___y_842_);
v_toGoalState_850_ = lean_ctor_get(v___x_849_, 0);
v_isSharedCheck_873_ = !lean_is_exclusive(v___x_849_);
if (v_isSharedCheck_873_ == 0)
{
lean_object* v_unused_874_; 
v_unused_874_ = lean_ctor_get(v___x_849_, 1);
lean_dec(v_unused_874_);
v___x_852_ = v___x_849_;
v_isShared_853_ = v_isSharedCheck_873_;
goto v_resetjp_851_;
}
else
{
lean_inc(v_toGoalState_850_);
lean_dec(v___x_849_);
v___x_852_ = lean_box(0);
v_isShared_853_ = v_isSharedCheck_873_;
goto v_resetjp_851_;
}
v_resetjp_851_:
{
lean_object* v_ematch_854_; lean_object* v_newThms_855_; lean_object* v_size_856_; uint8_t v___x_857_; 
v_ematch_854_ = lean_ctor_get(v_toGoalState_850_, 14);
lean_inc_ref(v_ematch_854_);
lean_dec_ref(v_toGoalState_850_);
v_newThms_855_ = lean_ctor_get(v_ematch_854_, 3);
lean_inc_ref(v_newThms_855_);
lean_dec_ref(v_ematch_854_);
v_size_856_ = lean_ctor_get(v_newThms_855_, 2);
lean_inc(v_size_856_);
lean_dec_ref(v_newThms_855_);
v___x_857_ = lean_nat_dec_eq(v_size_856_, v_size_840_);
lean_dec(v_size_840_);
lean_dec(v_size_856_);
if (v___x_857_ == 0)
{
lean_object* v___x_858_; uint8_t v_tag_859_; 
lean_del_object(v___x_852_);
lean_dec_ref(v_e_813_);
v___x_858_ = lean_box(0);
v_tag_859_ = 0;
struct lean_results_1 _res = {v___x_858_, v_tag_859_};
return _res;
}
else
{
lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___x_863_; 
v___x_860_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_addLocalEMatchTheorems___closed__1, &l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_addLocalEMatchTheorems___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_addLocalEMatchTheorems___closed__1);
v___x_861_ = l_Lean_indentExpr(v_e_813_);
if (v_isShared_853_ == 0)
{
lean_ctor_set_tag(v___x_852_, 8);
lean_ctor_set(v___x_852_, 1, v___x_861_);
lean_ctor_set(v___x_852_, 0, v___x_860_);
v___x_863_ = v___x_852_;
goto v_reusejp_862_;
}
else
{
lean_object* v_reuseFailAlloc_872_; 
v_reuseFailAlloc_872_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_872_, 0, v___x_860_);
lean_ctor_set(v_reuseFailAlloc_872_, 1, v___x_861_);
v___x_863_ = v_reuseFailAlloc_872_;
goto v_reusejp_862_;
}
v_reusejp_862_:
{
lean_object* v___y_864_; uint8_t v___y_865_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getConfig___redArg(v___y_843_);
v___y_864_ = _res.v0;
v___y_865_ = _res.v1;
}
if (v___y_865_ == 0)
{
uint8_t v_verbose_866_; 
v_verbose_866_ = lean_ctor_get_uint8(v___y_864_, 0);
lean_dec(v___y_864_);
if (v_verbose_866_ == 0)
{
lean_object* v___x_867_; uint8_t v_tag_868_; 
lean_dec_ref(v___x_863_);
v___x_867_ = lean_box(0);
v_tag_868_ = 0;
struct lean_results_1 _res = {v___x_867_, v_tag_868_};
return _res;
}
else
{
return l_Lean_Meta_Sym_reportIssue(v___x_863_, v___y_843_, v___y_844_, v___y_845_, v___y_846_, v___y_847_, v___y_848_);
}
}
else
{
uint8_t v_tag_871_; 
lean_dec_ref(v___x_863_);
v_tag_871_ = 1;
struct lean_results_1 _res = {v___y_864_, v_tag_871_};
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
uint8_t v_tag_946_; 
lean_dec_ref(v___x_830_);
lean_dec(v___y_827_);
lean_dec_ref(v_e_813_);
v_tag_946_ = 1;
struct lean_results_1 _res = {v___y_831_, v_tag_946_};
return _res;
}
}
else
{
uint8_t v_tag_947_; 
lean_dec(v___y_825_);
lean_dec_ref(v_e_813_);
v_tag_947_ = 1;
struct lean_results_1 _res = {v___y_827_, v_tag_947_};
return _res;
}
}
else
{
uint8_t v_tag_948_; 
lean_dec_ref(v_e_813_);
v_tag_948_ = 1;
struct lean_results_1 _res = {v___y_825_, v_tag_948_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_addLocalEMatchTheorems___boxed(lean_object* v_e_949_, lean_object* v_a_950_, lean_object* v_a_951_, lean_object* v_a_952_, lean_object* v_a_953_, lean_object* v_a_954_, lean_object* v_a_955_, lean_object* v_a_956_, lean_object* v_a_957_, lean_object* v_a_958_, lean_object* v_a_959_, lean_object* v_a_960_){
_start:
{
lean_object* v_res_961_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_addLocalEMatchTheorems(v_e_949_, v_a_950_, v_a_951_, v_a_952_, v_a_953_, v_a_954_, v_a_955_, v_a_956_, v_a_957_, v_a_958_, v_a_959_);
v_res_961_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_961_, 0, _res.v0);
}
lean_dec(v_a_959_);
lean_dec_ref(v_a_958_);
lean_dec(v_a_957_);
lean_dec_ref(v_a_956_);
lean_dec(v_a_955_);
lean_dec_ref(v_a_954_);
lean_dec(v_a_953_);
lean_dec_ref(v_a_952_);
lean_dec(v_a_951_);
lean_dec(v_a_950_);
return v_res_961_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateForallPropDown___closed__2(void){
_start:
{
lean_object* v___x_966_; lean_object* v___x_967_; lean_object* v___x_968_; 
v___x_966_ = ((lean_object*)(l_Lean_Meta_Grind_propagateForallPropDown___closed__1));
v___x_967_ = ((lean_object*)(l_Lean_Meta_Grind_propagateForallPropUp___lam__0___closed__1));
v___x_968_ = l_Lean_Name_append(v___x_967_, v___x_966_);
return v___x_968_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateForallPropDown___closed__4(void){
_start:
{
lean_object* v___x_970_; lean_object* v___x_971_; 
v___x_970_ = ((lean_object*)(l_Lean_Meta_Grind_propagateForallPropDown___closed__3));
v___x_971_ = l_Lean_stringToMessageData(v___x_970_);
return v___x_971_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateForallPropDown___closed__11(void){
_start:
{
lean_object* v___x_985_; lean_object* v___x_986_; lean_object* v___x_987_; 
v___x_985_ = lean_box(0);
v___x_986_ = ((lean_object*)(l_Lean_Meta_Grind_propagateForallPropDown___closed__10));
v___x_987_ = l_Lean_mkConst(v___x_986_, v___x_985_);
return v___x_987_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateForallPropDown___closed__14(void){
_start:
{
lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; 
v___x_993_ = lean_box(0);
v___x_994_ = ((lean_object*)(l_Lean_Meta_Grind_propagateForallPropDown___closed__13));
v___x_995_ = l_Lean_mkConst(v___x_994_, v___x_993_);
return v___x_995_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateForallPropDown(lean_object* v_e_996_, lean_object* v_a_997_, lean_object* v_a_998_, lean_object* v_a_999_, lean_object* v_a_1000_, lean_object* v_a_1001_, lean_object* v_a_1002_, lean_object* v_a_1003_, lean_object* v_a_1004_, lean_object* v_a_1005_, lean_object* v_a_1006_){
_start:
{
if (lean_ptr_tag(v_e_996_) == 7)
{
lean_object* v_binderName_1011_; lean_object* v_binderType_1012_; lean_object* v_body_1013_; uint8_t v_binderInfo_1014_; lean_object* v___y_1016_; lean_object* v___y_1017_; lean_object* v___y_1018_; lean_object* v___y_1019_; lean_object* v___y_1020_; lean_object* v___y_1021_; lean_object* v___y_1022_; lean_object* v___y_1023_; lean_object* v___y_1024_; lean_object* v___y_1025_; lean_object* v___y_1059_; uint8_t v___y_1060_; 
v_binderName_1011_ = lean_ctor_get(v_e_996_, 0);
v_binderType_1012_ = lean_ctor_get(v_e_996_, 1);
v_body_1013_ = lean_ctor_get(v_e_996_, 2);
v_binderInfo_1014_ = lean_ctor_get_uint8(v_e_996_, sizeof(void*)*3 + 8);
lean_inc_ref(v_e_996_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqFalse___redArg(v_e_996_, v_a_997_, v_a_1001_, v_a_1003_, v_a_1004_, v_a_1005_, v_a_1006_);
v___y_1059_ = _res.v0;
v___y_1060_ = _res.v1;
}
if (v___y_1060_ == 0)
{
uint8_t v___x_1061_; 
v___x_1061_ = lean_unbox(v___y_1059_);
lean_dec(v___y_1059_);
if (v___x_1061_ == 0)
{
lean_object* v___y_1062_; uint8_t v___y_1063_; 
lean_inc_ref(v_e_996_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqTrue___redArg(v_e_996_, v_a_997_, v_a_1001_, v_a_1003_, v_a_1004_, v_a_1005_, v_a_1006_);
v___y_1062_ = _res.v0;
v___y_1063_ = _res.v1;
}
if (v___y_1063_ == 0)
{
uint8_t v___x_1064_; 
v___x_1064_ = lean_unbox(v___y_1062_);
lean_dec(v___y_1062_);
if (v___x_1064_ == 0)
{
lean_object* v___x_1065_; uint8_t v_tag_1066_; 
lean_dec_ref_known(v_e_996_, 3);
v___x_1065_ = lean_box(0);
v_tag_1066_ = 0;
struct lean_results_1 _res = {v___x_1065_, v_tag_1066_};
return _res;
}
else
{
lean_object* v___y_1067_; uint8_t v___y_1068_; 
lean_inc_ref(v_e_996_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_eqResolution(v_e_996_, v_a_1003_, v_a_1004_, v_a_1005_, v_a_1006_);
v___y_1067_ = _res.v0;
v___y_1068_ = _res.v1;
}
if (v___y_1068_ == 0)
{
if (lean_obj_tag(v___y_1067_) == 1)
{
lean_object* v_val_1069_; lean_object* v___x_1071_; uint8_t v_isShared_1072_; uint8_t v_isSharedCheck_1122_; 
v_val_1069_ = lean_ctor_get(v___y_1067_, 0);
v_isSharedCheck_1122_ = !lean_is_exclusive(v___y_1067_);
if (v_isSharedCheck_1122_ == 0)
{
v___x_1071_ = v___y_1067_;
v_isShared_1072_ = v_isSharedCheck_1122_;
goto v_resetjp_1070_;
}
else
{
lean_inc(v_val_1069_);
lean_dec(v___y_1067_);
v___x_1071_ = lean_box(0);
v_isShared_1072_ = v_isSharedCheck_1122_;
goto v_resetjp_1070_;
}
v_resetjp_1070_:
{
lean_object* v_fst_1073_; lean_object* v_snd_1074_; lean_object* v___x_1076_; uint8_t v_isShared_1077_; uint8_t v_isSharedCheck_1121_; 
v_fst_1073_ = lean_ctor_get(v_val_1069_, 0);
v_snd_1074_ = lean_ctor_get(v_val_1069_, 1);
v_isSharedCheck_1121_ = !lean_is_exclusive(v_val_1069_);
if (v_isSharedCheck_1121_ == 0)
{
v___x_1076_ = v_val_1069_;
v_isShared_1077_ = v_isSharedCheck_1121_;
goto v_resetjp_1075_;
}
else
{
lean_inc(v_snd_1074_);
lean_inc(v_fst_1073_);
lean_dec(v_val_1069_);
v___x_1076_ = lean_box(0);
v_isShared_1077_ = v_isSharedCheck_1121_;
goto v_resetjp_1075_;
}
v_resetjp_1075_:
{
lean_object* v___y_1079_; lean_object* v___y_1080_; lean_object* v___y_1081_; lean_object* v___y_1082_; lean_object* v___y_1083_; lean_object* v___y_1084_; lean_object* v___y_1085_; lean_object* v___y_1086_; lean_object* v___y_1087_; lean_object* v___y_1088_; lean_object* v_toCold_1103_; lean_object* v_options_1104_; uint8_t v_hasTrace_1105_; 
v_toCold_1103_ = lean_ctor_get(v_a_1005_, 0);
v_options_1104_ = lean_ctor_get(v_toCold_1103_, 2);
v_hasTrace_1105_ = lean_ctor_get_uint8(v_options_1104_, sizeof(void*)*1);
if (v_hasTrace_1105_ == 0)
{
lean_del_object(v___x_1076_);
v___y_1079_ = v_a_997_;
v___y_1080_ = v_a_998_;
v___y_1081_ = v_a_999_;
v___y_1082_ = v_a_1000_;
v___y_1083_ = v_a_1001_;
v___y_1084_ = v_a_1002_;
v___y_1085_ = v_a_1003_;
v___y_1086_ = v_a_1004_;
v___y_1087_ = v_a_1005_;
v___y_1088_ = v_a_1006_;
goto v___jp_1078_;
}
else
{
lean_object* v_inheritedTraceOptions_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; uint8_t v___x_1109_; 
v_inheritedTraceOptions_1106_ = lean_ctor_get(v_toCold_1103_, 11);
v___x_1107_ = ((lean_object*)(l_Lean_Meta_Grind_propagateForallPropDown___closed__1));
v___x_1108_ = lean_obj_once(&l_Lean_Meta_Grind_propagateForallPropDown___closed__2, &l_Lean_Meta_Grind_propagateForallPropDown___closed__2_once, _init_l_Lean_Meta_Grind_propagateForallPropDown___closed__2);
v___x_1109_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1106_, v_options_1104_, v___x_1108_);
if (v___x_1109_ == 0)
{
lean_del_object(v___x_1076_);
v___y_1079_ = v_a_997_;
v___y_1080_ = v_a_998_;
v___y_1081_ = v_a_999_;
v___y_1082_ = v_a_1000_;
v___y_1083_ = v_a_1001_;
v___y_1084_ = v_a_1002_;
v___y_1085_ = v_a_1003_;
v___y_1086_ = v_a_1004_;
v___y_1087_ = v_a_1005_;
v___y_1088_ = v_a_1006_;
goto v___jp_1078_;
}
else
{
lean_object* v___y_1110_; uint8_t v___y_1111_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_updateLastTag(v_a_997_, v_a_998_, v_a_999_, v_a_1000_, v_a_1001_, v_a_1002_, v_a_1003_, v_a_1004_, v_a_1005_, v_a_1006_);
v___y_1110_ = _res.v0;
v___y_1111_ = _res.v1;
}
if (v___y_1111_ == 0)
{
lean_object* v___x_1112_; lean_object* v___x_1113_; lean_object* v___x_1115_; 
lean_dec(v___y_1110_);
lean_inc_ref(v_e_996_);
v___x_1112_ = l_Lean_MessageData_ofExpr(v_e_996_);
v___x_1113_ = lean_obj_once(&l_Lean_Meta_Grind_propagateForallPropDown___closed__4, &l_Lean_Meta_Grind_propagateForallPropDown___closed__4_once, _init_l_Lean_Meta_Grind_propagateForallPropDown___closed__4);
if (v_isShared_1077_ == 0)
{
lean_ctor_set_tag(v___x_1076_, 8);
lean_ctor_set(v___x_1076_, 1, v___x_1113_);
lean_ctor_set(v___x_1076_, 0, v___x_1112_);
v___x_1115_ = v___x_1076_;
goto v_reusejp_1114_;
}
else
{
lean_object* v_reuseFailAlloc_1120_; 
v_reuseFailAlloc_1120_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1120_, 0, v___x_1112_);
lean_ctor_set(v_reuseFailAlloc_1120_, 1, v___x_1113_);
v___x_1115_ = v_reuseFailAlloc_1120_;
goto v_reusejp_1114_;
}
v_reusejp_1114_:
{
lean_object* v___x_1116_; lean_object* v___x_1117_; lean_object* v___y_1118_; uint8_t v___y_1119_; 
lean_inc(v_fst_1073_);
v___x_1116_ = l_Lean_MessageData_ofExpr(v_fst_1073_);
v___x_1117_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1117_, 0, v___x_1115_);
lean_ctor_set(v___x_1117_, 1, v___x_1116_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_propagateForallPropUp_spec__0___redArg(v___x_1107_, v___x_1117_, v_a_1003_, v_a_1004_, v_a_1005_, v_a_1006_);
v___y_1118_ = _res.v0;
v___y_1119_ = _res.v1;
}
if (v___y_1119_ == 0)
{
lean_dec(v___y_1118_);
v___y_1079_ = v_a_997_;
v___y_1080_ = v_a_998_;
v___y_1081_ = v_a_999_;
v___y_1082_ = v_a_1000_;
v___y_1083_ = v_a_1001_;
v___y_1084_ = v_a_1002_;
v___y_1085_ = v_a_1003_;
v___y_1086_ = v_a_1004_;
v___y_1087_ = v_a_1005_;
v___y_1088_ = v_a_1006_;
goto v___jp_1078_;
}
else
{
lean_dec(v_snd_1074_);
lean_dec(v_fst_1073_);
lean_del_object(v___x_1071_);
lean_dec_ref_known(v_e_996_, 3);
struct lean_results_1 _res = {v___y_1118_, v___y_1119_};
return _res;
}
}
}
else
{
lean_del_object(v___x_1076_);
lean_dec(v_snd_1074_);
lean_dec(v_fst_1073_);
lean_del_object(v___x_1071_);
lean_dec_ref_known(v_e_996_, 3);
struct lean_results_1 _res = {v___y_1110_, v___y_1111_};
return _res;
}
}
}
v___jp_1078_:
{
lean_object* v___y_1089_; uint8_t v___y_1090_; 
lean_inc_ref(v_e_996_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqTrueProof(v_e_996_, v___y_1079_, v___y_1080_, v___y_1081_, v___y_1082_, v___y_1083_, v___y_1084_, v___y_1085_, v___y_1086_, v___y_1087_, v___y_1088_);
v___y_1089_ = _res.v0;
v___y_1090_ = _res.v1;
}
if (v___y_1090_ == 0)
{
lean_object* v___x_1091_; lean_object* v___x_1092_; lean_object* v___y_1093_; uint8_t v___y_1094_; 
lean_inc_ref(v_e_996_);
v___x_1091_ = l_Lean_Meta_mkOfEqTrueCore(v_e_996_, v___y_1089_);
v___x_1092_ = l_Lean_Expr_app___override(v_snd_1074_, v___x_1091_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v_e_996_, v___y_1079_);
v___y_1093_ = _res.v0;
v___y_1094_ = _res.v1;
}
if (v___y_1094_ == 0)
{
lean_object* v___x_1096_; 
lean_inc_ref(v_e_996_);
if (v_isShared_1072_ == 0)
{
lean_ctor_set_tag(v___x_1071_, 4);
lean_ctor_set(v___x_1071_, 0, v_e_996_);
v___x_1096_ = v___x_1071_;
goto v_reusejp_1095_;
}
else
{
lean_object* v_reuseFailAlloc_1100_; 
v_reuseFailAlloc_1100_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1100_, 0, v_e_996_);
v___x_1096_ = v_reuseFailAlloc_1100_;
goto v_reusejp_1095_;
}
v_reusejp_1095_:
{
lean_object* v___x_1097_; lean_object* v___y_1098_; uint8_t v___y_1099_; 
v___x_1097_ = lean_box(1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_addNewRawFact___redArg(v___x_1092_, v_fst_1073_, v___y_1093_, v___x_1096_, v___x_1097_, v___y_1079_, v___y_1081_, v___y_1085_, v___y_1086_, v___y_1087_, v___y_1088_);
v___y_1098_ = _res.v0;
v___y_1099_ = _res.v1;
}
if (v___y_1099_ == 0)
{
lean_dec(v___y_1098_);
v___y_1016_ = v___y_1079_;
v___y_1017_ = v___y_1080_;
v___y_1018_ = v___y_1081_;
v___y_1019_ = v___y_1082_;
v___y_1020_ = v___y_1083_;
v___y_1021_ = v___y_1084_;
v___y_1022_ = v___y_1085_;
v___y_1023_ = v___y_1086_;
v___y_1024_ = v___y_1087_;
v___y_1025_ = v___y_1088_;
goto v___jp_1015_;
}
else
{
lean_dec_ref_known(v_e_996_, 3);
struct lean_results_1 _res = {v___y_1098_, v___y_1099_};
return _res;
}
}
}
else
{
uint8_t v_tag_1101_; 
lean_dec_ref(v___x_1092_);
lean_dec(v_fst_1073_);
lean_del_object(v___x_1071_);
lean_dec_ref_known(v_e_996_, 3);
v_tag_1101_ = 1;
struct lean_results_1 _res = {v___y_1093_, v_tag_1101_};
return _res;
}
}
else
{
uint8_t v_tag_1102_; 
lean_dec(v_snd_1074_);
lean_dec(v_fst_1073_);
lean_del_object(v___x_1071_);
lean_dec_ref_known(v_e_996_, 3);
v_tag_1102_ = 1;
struct lean_results_1 _res = {v___y_1089_, v_tag_1102_};
return _res;
}
}
}
}
}
else
{
lean_dec(v___y_1067_);
v___y_1016_ = v_a_997_;
v___y_1017_ = v_a_998_;
v___y_1018_ = v_a_999_;
v___y_1019_ = v_a_1000_;
v___y_1020_ = v_a_1001_;
v___y_1021_ = v_a_1002_;
v___y_1022_ = v_a_1003_;
v___y_1023_ = v_a_1004_;
v___y_1024_ = v_a_1005_;
v___y_1025_ = v_a_1006_;
goto v___jp_1015_;
}
}
else
{
uint8_t v_tag_1123_; 
lean_dec_ref_known(v_e_996_, 3);
v_tag_1123_ = 1;
struct lean_results_1 _res = {v___y_1067_, v_tag_1123_};
return _res;
}
}
}
else
{
uint8_t v_tag_1124_; 
lean_dec_ref_known(v_e_996_, 3);
v_tag_1124_ = 1;
struct lean_results_1 _res = {v___y_1062_, v_tag_1124_};
return _res;
}
}
else
{
lean_object* v___y_1125_; uint8_t v___y_1126_; 
lean_inc_ref(v_binderType_1012_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_binderType_1012_, v_a_1003_, v_a_1004_, v_a_1005_, v_a_1006_);
v___y_1125_ = _res.v0;
v___y_1126_ = _res.v1;
}
if (v___y_1126_ == 0)
{
uint8_t v___x_1152_; 
v___x_1152_ = l_Lean_Expr_hasLooseBVars(v_body_1013_);
if (v___x_1152_ == 0)
{
uint8_t v___x_1153_; 
v___x_1153_ = lean_unbox(v___y_1125_);
lean_dec(v___y_1125_);
if (v___x_1153_ == 0)
{
goto v___jp_1127_;
}
else
{
lean_object* v___y_1154_; uint8_t v___y_1155_; 
lean_inc_ref(v_body_1013_);
lean_inc_ref(v_binderType_1012_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqFalseProof(v_e_996_, v_a_997_, v_a_998_, v_a_999_, v_a_1000_, v_a_1001_, v_a_1002_, v_a_1003_, v_a_1004_, v_a_1005_, v_a_1006_);
v___y_1154_ = _res.v0;
v___y_1155_ = _res.v1;
}
if (v___y_1155_ == 0)
{
lean_object* v___x_1156_; lean_object* v___x_1157_; lean_object* v___y_1158_; uint8_t v___y_1159_; 
v___x_1156_ = lean_obj_once(&l_Lean_Meta_Grind_propagateForallPropDown___closed__11, &l_Lean_Meta_Grind_propagateForallPropDown___closed__11_once, _init_l_Lean_Meta_Grind_propagateForallPropDown___closed__11);
lean_inc(v___y_1154_);
lean_inc_ref(v_body_1013_);
lean_inc_ref_n(v_binderType_1012_, 2);
v___x_1157_ = l_Lean_mkApp3(v___x_1156_, v_binderType_1012_, v_body_1013_, v___y_1154_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_pushEqTrue___redArg(v_binderType_1012_, v___x_1157_, v_a_997_, v_a_999_, v_a_1001_, v_a_1003_, v_a_1004_, v_a_1005_, v_a_1006_);
v___y_1158_ = _res.v0;
v___y_1159_ = _res.v1;
}
if (v___y_1159_ == 0)
{
lean_object* v___x_1160_; lean_object* v___x_1161_; 
lean_dec(v___y_1158_);
v___x_1160_ = lean_obj_once(&l_Lean_Meta_Grind_propagateForallPropDown___closed__14, &l_Lean_Meta_Grind_propagateForallPropDown___closed__14_once, _init_l_Lean_Meta_Grind_propagateForallPropDown___closed__14);
lean_inc_ref(v_body_1013_);
v___x_1161_ = l_Lean_mkApp3(v___x_1160_, v_binderType_1012_, v_body_1013_, v___y_1154_);
return l_Lean_Meta_Grind_pushEqFalse___redArg(v_body_1013_, v___x_1161_, v_a_997_, v_a_999_, v_a_1001_, v_a_1003_, v_a_1004_, v_a_1005_, v_a_1006_);
}
else
{
lean_dec(v___y_1154_);
lean_dec_ref(v_body_1013_);
lean_dec_ref(v_binderType_1012_);
struct lean_results_1 _res = {v___y_1158_, v___y_1159_};
return _res;
}
}
else
{
uint8_t v_tag_1164_; 
lean_dec_ref(v_body_1013_);
lean_dec_ref(v_binderType_1012_);
v_tag_1164_ = 1;
struct lean_results_1 _res = {v___y_1154_, v_tag_1164_};
return _res;
}
}
}
else
{
lean_dec(v___y_1125_);
goto v___jp_1127_;
}
v___jp_1127_:
{
lean_object* v___y_1128_; uint8_t v___y_1129_; 
lean_inc_ref(v_binderType_1012_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_binderType_1012_, v_a_1003_, v_a_1004_, v_a_1005_, v_a_1006_);
v___y_1128_ = _res.v0;
v___y_1129_ = _res.v1;
}
if (v___y_1129_ == 0)
{
lean_object* v___x_1130_; lean_object* v___x_1131_; lean_object* v___x_1132_; lean_object* v___x_1133_; lean_object* v___x_1134_; lean_object* v___x_1135_; lean_object* v___x_1136_; lean_object* v___y_1137_; uint8_t v___y_1138_; 
v___x_1130_ = ((lean_object*)(l_Lean_Meta_Grind_propagateForallPropDown___closed__6));
v___x_1131_ = lean_box(0);
v___x_1132_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1132_, 0, v___y_1128_);
lean_ctor_set(v___x_1132_, 1, v___x_1131_);
lean_inc_ref(v___x_1132_);
v___x_1133_ = l_Lean_mkConst(v___x_1130_, v___x_1132_);
lean_inc_ref(v_body_1013_);
v___x_1134_ = l_Lean_mkNot(v_body_1013_);
lean_inc_ref_n(v_binderType_1012_, 2);
lean_inc(v_binderName_1011_);
v___x_1135_ = l_Lean_mkLambda(v_binderName_1011_, v_binderInfo_1014_, v_binderType_1012_, v___x_1134_);
v___x_1136_ = l_Lean_mkAppB(v___x_1133_, v_binderType_1012_, v___x_1135_);
lean_inc_ref(v_e_996_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqFalseProof(v_e_996_, v_a_997_, v_a_998_, v_a_999_, v_a_1000_, v_a_1001_, v_a_1002_, v_a_1003_, v_a_1004_, v_a_1005_, v_a_1006_);
v___y_1137_ = _res.v0;
v___y_1138_ = _res.v1;
}
if (v___y_1138_ == 0)
{
lean_object* v___x_1139_; lean_object* v___x_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; lean_object* v___y_1143_; uint8_t v___y_1144_; 
v___x_1139_ = ((lean_object*)(l_Lean_Meta_Grind_propagateForallPropDown___closed__8));
v___x_1140_ = l_Lean_mkConst(v___x_1139_, v___x_1132_);
lean_inc_ref(v_body_1013_);
lean_inc_ref_n(v_binderType_1012_, 2);
lean_inc(v_binderName_1011_);
v___x_1141_ = l_Lean_mkLambda(v_binderName_1011_, v_binderInfo_1014_, v_binderType_1012_, v_body_1013_);
v___x_1142_ = l_Lean_mkApp3(v___x_1140_, v_binderType_1012_, v___x_1141_, v___y_1137_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v_e_996_, v_a_997_);
v___y_1143_ = _res.v0;
v___y_1144_ = _res.v1;
}
if (v___y_1144_ == 0)
{
lean_object* v___x_1145_; lean_object* v___x_1146_; 
v___x_1145_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1145_, 0, v_e_996_);
v___x_1146_ = lean_box(1);
return l_Lean_Meta_Grind_addNewRawFact___redArg(v___x_1142_, v___x_1136_, v___y_1143_, v___x_1145_, v___x_1146_, v_a_997_, v_a_999_, v_a_1003_, v_a_1004_, v_a_1005_, v_a_1006_);
}
else
{
uint8_t v_tag_1149_; 
lean_dec_ref(v___x_1142_);
lean_dec_ref(v___x_1136_);
lean_dec_ref_known(v_e_996_, 3);
v_tag_1149_ = 1;
struct lean_results_1 _res = {v___y_1143_, v_tag_1149_};
return _res;
}
}
else
{
uint8_t v_tag_1150_; 
lean_dec_ref(v___x_1136_);
lean_dec_ref_known(v___x_1132_, 2);
lean_dec_ref_known(v_e_996_, 3);
v_tag_1150_ = 1;
struct lean_results_1 _res = {v___y_1137_, v_tag_1150_};
return _res;
}
}
else
{
uint8_t v_tag_1151_; 
lean_dec_ref_known(v_e_996_, 3);
v_tag_1151_ = 1;
struct lean_results_1 _res = {v___y_1128_, v_tag_1151_};
return _res;
}
}
}
else
{
uint8_t v_tag_1165_; 
lean_dec_ref_known(v_e_996_, 3);
v_tag_1165_ = 1;
struct lean_results_1 _res = {v___y_1125_, v_tag_1165_};
return _res;
}
}
}
else
{
uint8_t v_tag_1166_; 
lean_dec_ref_known(v_e_996_, 3);
v_tag_1166_ = 1;
struct lean_results_1 _res = {v___y_1059_, v_tag_1166_};
return _res;
}
v___jp_1015_:
{
uint8_t v___x_1026_; 
v___x_1026_ = l_Lean_Expr_hasLooseBVars(v_body_1013_);
if (v___x_1026_ == 0)
{
lean_object* v___y_1027_; uint8_t v___y_1028_; 
lean_inc_ref(v_body_1013_);
lean_inc_ref(v_binderType_1012_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_body_1013_, v___y_1016_);
v___y_1027_ = _res.v0;
v___y_1028_ = _res.v1;
}
if (v___y_1028_ == 0)
{
uint8_t v___x_1029_; 
v___x_1029_ = lean_unbox(v___y_1027_);
lean_dec(v___y_1027_);
if (v___x_1029_ == 0)
{
lean_object* v___x_1030_; uint8_t v_tag_1031_; 
lean_dec_ref(v_body_1013_);
lean_dec_ref(v_binderType_1012_);
lean_dec_ref_known(v_e_996_, 3);
v___x_1030_ = lean_box(0);
v_tag_1031_ = 0;
struct lean_results_1 _res = {v___x_1030_, v_tag_1031_};
return _res;
}
else
{
lean_object* v___y_1032_; uint8_t v___y_1033_; 
lean_inc_ref(v_body_1013_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqFalse___redArg(v_body_1013_, v___y_1016_, v___y_1020_, v___y_1022_, v___y_1023_, v___y_1024_, v___y_1025_);
v___y_1032_ = _res.v0;
v___y_1033_ = _res.v1;
}
if (v___y_1033_ == 0)
{
uint8_t v___x_1034_; 
v___x_1034_ = lean_unbox(v___y_1032_);
lean_dec(v___y_1032_);
if (v___x_1034_ == 0)
{
lean_dec_ref(v_body_1013_);
lean_dec_ref(v_binderType_1012_);
lean_dec_ref_known(v_e_996_, 3);
goto v___jp_1008_;
}
else
{
lean_object* v___y_1035_; uint8_t v___y_1036_; 
lean_inc_ref(v_binderType_1012_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_binderType_1012_, v___y_1022_, v___y_1023_, v___y_1024_, v___y_1025_);
v___y_1035_ = _res.v0;
v___y_1036_ = _res.v1;
}
if (v___y_1036_ == 0)
{
uint8_t v___x_1037_; 
v___x_1037_ = lean_unbox(v___y_1035_);
lean_dec(v___y_1035_);
if (v___x_1037_ == 0)
{
lean_dec_ref(v_body_1013_);
lean_dec_ref(v_binderType_1012_);
lean_dec_ref_known(v_e_996_, 3);
goto v___jp_1008_;
}
else
{
lean_object* v___y_1038_; uint8_t v___y_1039_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqTrueProof(v_e_996_, v___y_1016_, v___y_1017_, v___y_1018_, v___y_1019_, v___y_1020_, v___y_1021_, v___y_1022_, v___y_1023_, v___y_1024_, v___y_1025_);
v___y_1038_ = _res.v0;
v___y_1039_ = _res.v1;
}
if (v___y_1039_ == 0)
{
lean_object* v___y_1040_; uint8_t v___y_1041_; 
lean_inc_ref(v_body_1013_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqFalseProof(v_body_1013_, v___y_1016_, v___y_1017_, v___y_1018_, v___y_1019_, v___y_1020_, v___y_1021_, v___y_1022_, v___y_1023_, v___y_1024_, v___y_1025_);
v___y_1040_ = _res.v0;
v___y_1041_ = _res.v1;
}
if (v___y_1041_ == 0)
{
lean_object* v___x_1042_; lean_object* v___x_1043_; 
v___x_1042_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__4, &l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateForallPropUp_propagateImpliesUp___closed__4);
lean_inc_ref(v_binderType_1012_);
v___x_1043_ = l_Lean_mkApp4(v___x_1042_, v_binderType_1012_, v_body_1013_, v___y_1038_, v___y_1040_);
return l_Lean_Meta_Grind_pushEqFalse___redArg(v_binderType_1012_, v___x_1043_, v___y_1016_, v___y_1018_, v___y_1020_, v___y_1022_, v___y_1023_, v___y_1024_, v___y_1025_);
}
else
{
uint8_t v_tag_1046_; 
lean_dec(v___y_1038_);
lean_dec_ref(v_body_1013_);
lean_dec_ref(v_binderType_1012_);
v_tag_1046_ = 1;
struct lean_results_1 _res = {v___y_1040_, v_tag_1046_};
return _res;
}
}
else
{
uint8_t v_tag_1047_; 
lean_dec_ref(v_body_1013_);
lean_dec_ref(v_binderType_1012_);
v_tag_1047_ = 1;
struct lean_results_1 _res = {v___y_1038_, v_tag_1047_};
return _res;
}
}
}
else
{
uint8_t v_tag_1048_; 
lean_dec_ref(v_body_1013_);
lean_dec_ref(v_binderType_1012_);
lean_dec_ref_known(v_e_996_, 3);
v_tag_1048_ = 1;
struct lean_results_1 _res = {v___y_1035_, v_tag_1048_};
return _res;
}
}
}
else
{
uint8_t v_tag_1049_; 
lean_dec_ref(v_body_1013_);
lean_dec_ref(v_binderType_1012_);
lean_dec_ref_known(v_e_996_, 3);
v_tag_1049_ = 1;
struct lean_results_1 _res = {v___y_1032_, v_tag_1049_};
return _res;
}
}
}
else
{
uint8_t v_tag_1050_; 
lean_dec_ref(v_body_1013_);
lean_dec_ref(v_binderType_1012_);
lean_dec_ref_known(v_e_996_, 3);
v_tag_1050_ = 1;
struct lean_results_1 _res = {v___y_1027_, v_tag_1050_};
return _res;
}
}
else
{
lean_object* v___y_1051_; uint8_t v___y_1052_; 
lean_inc_ref(v_binderType_1012_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_binderType_1012_, v___y_1022_, v___y_1023_, v___y_1024_, v___y_1025_);
v___y_1051_ = _res.v0;
v___y_1052_ = _res.v1;
}
if (v___y_1052_ == 0)
{
uint8_t v___x_1053_; 
v___x_1053_ = lean_unbox(v___y_1051_);
lean_dec(v___y_1051_);
if (v___x_1053_ == 0)
{
return l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_addLocalEMatchTheorems(v_e_996_, v___y_1016_, v___y_1017_, v___y_1018_, v___y_1019_, v___y_1020_, v___y_1021_, v___y_1022_, v___y_1023_, v___y_1024_, v___y_1025_);
}
else
{
lean_object* v___x_1056_; uint8_t v_tag_1057_; 
lean_dec_ref_known(v_e_996_, 3);
v___x_1056_ = lean_box(0);
v_tag_1057_ = 0;
struct lean_results_1 _res = {v___x_1056_, v_tag_1057_};
return _res;
}
}
else
{
uint8_t v_tag_1058_; 
lean_dec_ref_known(v_e_996_, 3);
v_tag_1058_ = 1;
struct lean_results_1 _res = {v___y_1051_, v_tag_1058_};
return _res;
}
}
}
}
else
{
lean_object* v___x_1167_; uint8_t v_tag_1168_; 
lean_dec_ref(v_e_996_);
v___x_1167_ = lean_box(0);
v_tag_1168_ = 0;
struct lean_results_1 _res = {v___x_1167_, v_tag_1168_};
return _res;
}
v___jp_1008_:
{
lean_object* v___x_1009_; uint8_t v_tag_1010_; 
v___x_1009_ = lean_box(0);
v_tag_1010_ = 0;
struct lean_results_1 _res = {v___x_1009_, v_tag_1010_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateForallPropDown___boxed(lean_object* v_e_1169_, lean_object* v_a_1170_, lean_object* v_a_1171_, lean_object* v_a_1172_, lean_object* v_a_1173_, lean_object* v_a_1174_, lean_object* v_a_1175_, lean_object* v_a_1176_, lean_object* v_a_1177_, lean_object* v_a_1178_, lean_object* v_a_1179_, lean_object* v_a_1180_){
_start:
{
lean_object* v_res_1181_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateForallPropDown(v_e_1169_, v_a_1170_, v_a_1171_, v_a_1172_, v_a_1173_, v_a_1174_, v_a_1175_, v_a_1176_, v_a_1177_, v_a_1178_, v_a_1179_);
v_res_1181_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1181_, 0, _res.v0);
}
lean_dec(v_a_1179_);
lean_dec_ref(v_a_1178_);
lean_dec(v_a_1177_);
lean_dec_ref(v_a_1176_);
lean_dec(v_a_1175_);
lean_dec_ref(v_a_1174_);
lean_dec(v_a_1173_);
lean_dec_ref(v_a_1172_);
lean_dec(v_a_1171_);
lean_dec(v_a_1170_);
return v_res_1181_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateExistsDown___closed__2(void){
_start:
{
lean_object* v___x_1185_; lean_object* v___x_1186_; lean_object* v___x_1187_; 
v___x_1185_ = lean_box(0);
v___x_1186_ = ((lean_object*)(l_Lean_Meta_Grind_propagateExistsDown___closed__1));
v___x_1187_ = l_Lean_mkConst(v___x_1186_, v___x_1185_);
return v___x_1187_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateExistsDown___closed__3(void){
_start:
{
lean_object* v___x_1188_; lean_object* v___x_1189_; 
v___x_1188_ = lean_unsigned_to_nat(0u);
v___x_1189_ = l_Lean_Expr_bvar___override(v___x_1188_);
return v___x_1189_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateExistsDown(lean_object* v_e_1196_, lean_object* v_a_1197_, lean_object* v_a_1198_, lean_object* v_a_1199_, lean_object* v_a_1200_, lean_object* v_a_1201_, lean_object* v_a_1202_, lean_object* v_a_1203_, lean_object* v_a_1204_, lean_object* v_a_1205_, lean_object* v_a_1206_){
_start:
{
lean_object* v___y_1211_; uint8_t v___y_1212_; 
lean_inc_ref(v_e_1196_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqFalse___redArg(v_e_1196_, v_a_1197_, v_a_1201_, v_a_1203_, v_a_1204_, v_a_1205_, v_a_1206_);
v___y_1211_ = _res.v0;
v___y_1212_ = _res.v1;
}
if (v___y_1212_ == 0)
{
uint8_t v___x_1213_; 
v___x_1213_ = lean_unbox(v___y_1211_);
lean_dec(v___y_1211_);
if (v___x_1213_ == 0)
{
lean_object* v___x_1214_; uint8_t v_tag_1215_; 
lean_dec_ref(v_e_1196_);
v___x_1214_ = lean_box(0);
v_tag_1215_ = 0;
struct lean_results_1 _res = {v___x_1214_, v_tag_1215_};
return _res;
}
else
{
lean_object* v___x_1216_; uint8_t v___x_1217_; 
v___x_1216_ = l_Lean_Expr_cleanupAnnotations(v_e_1196_);
v___x_1217_ = l_Lean_Expr_isApp(v___x_1216_);
if (v___x_1217_ == 0)
{
lean_dec_ref(v___x_1216_);
lean_dec_ref(v_e_1196_);
goto v___jp_1208_;
}
else
{
lean_object* v___x_1218_; uint8_t v___x_1219_; 
v___x_1218_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1216_);
v___x_1219_ = l_Lean_Expr_isApp(v___x_1218_);
if (v___x_1219_ == 0)
{
lean_dec_ref(v___x_1218_);
lean_dec_ref(v___x_1216_);
lean_dec_ref(v_e_1196_);
goto v___jp_1208_;
}
else
{
lean_object* v___x_1220_; lean_object* v___x_1221_; uint8_t v___x_1222_; 
v___x_1220_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1218_);
v___x_1221_ = ((lean_object*)(l_Lean_Meta_Grind_propagateForallPropDown___closed__6));
v___x_1222_ = l_Lean_Expr_isConstOf(v___x_1220_, v___x_1221_);
if (v___x_1222_ == 0)
{
lean_dec_ref(v___x_1220_);
lean_dec_ref(v___x_1218_);
lean_dec_ref(v___x_1216_);
lean_dec_ref(v_e_1196_);
goto v___jp_1208_;
}
else
{
lean_object* v_arg_1223_; lean_object* v_arg_1224_; lean_object* v___x_1225_; lean_object* v___x_1226_; lean_object* v___x_1227_; lean_object* v___x_1228_; lean_object* v___x_1229_; lean_object* v___x_1230_; lean_object* v___x_1231_; uint8_t v___x_1232_; lean_object* v___x_1233_; lean_object* v___y_1234_; uint8_t v___y_1235_; 
v_arg_1223_ = lean_ctor_get(v___x_1216_, 1);
lean_inc_ref_n(v_arg_1223_, 2);
lean_dec_ref(v___x_1216_);
v_arg_1224_ = lean_ctor_get(v___x_1218_, 1);
lean_inc_ref_n(v_arg_1224_, 2);
lean_dec_ref(v___x_1218_);
v___x_1225_ = l_Lean_Expr_constLevels_x21(v___x_1220_);
lean_dec_ref(v___x_1220_);
v___x_1226_ = lean_obj_once(&l_Lean_Meta_Grind_propagateExistsDown___closed__2, &l_Lean_Meta_Grind_propagateExistsDown___closed__2_once, _init_l_Lean_Meta_Grind_propagateExistsDown___closed__2);
v___x_1227_ = lean_obj_once(&l_Lean_Meta_Grind_propagateExistsDown___closed__3, &l_Lean_Meta_Grind_propagateExistsDown___closed__3_once, _init_l_Lean_Meta_Grind_propagateExistsDown___closed__3);
v___x_1228_ = l_Lean_Expr_app___override(v_arg_1223_, v___x_1227_);
v___x_1229_ = l_Lean_Expr_headBeta(v___x_1228_);
lean_dec_ref(v___x_1228_);
v___x_1230_ = l_Lean_Expr_app___override(v___x_1226_, v___x_1229_);
v___x_1231_ = ((lean_object*)(l_Lean_Meta_Grind_propagateExistsDown___closed__5));
v___x_1232_ = 0;
v___x_1233_ = l_Lean_mkForall(v___x_1231_, v___x_1232_, v_arg_1224_, v___x_1230_);
lean_inc_ref(v_e_1196_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqFalseProof(v_e_1196_, v_a_1197_, v_a_1198_, v_a_1199_, v_a_1200_, v_a_1201_, v_a_1202_, v_a_1203_, v_a_1204_, v_a_1205_, v_a_1206_);
v___y_1234_ = _res.v0;
v___y_1235_ = _res.v1;
}
if (v___y_1235_ == 0)
{
lean_object* v___x_1236_; lean_object* v___x_1237_; lean_object* v___x_1238_; lean_object* v___x_1239_; lean_object* v___y_1240_; uint8_t v___y_1241_; 
v___x_1236_ = ((lean_object*)(l_Lean_Meta_Grind_propagateExistsDown___closed__7));
v___x_1237_ = l_Lean_mkConst(v___x_1236_, v___x_1225_);
lean_inc_ref(v_e_1196_);
v___x_1238_ = l_Lean_Meta_mkOfEqFalseCore(v_e_1196_, v___y_1234_);
v___x_1239_ = l_Lean_mkApp3(v___x_1237_, v_arg_1224_, v_arg_1223_, v___x_1238_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v_e_1196_, v_a_1197_);
v___y_1240_ = _res.v0;
v___y_1241_ = _res.v1;
}
if (v___y_1241_ == 0)
{
lean_object* v___x_1242_; lean_object* v___x_1243_; 
v___x_1242_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_1242_, 0, v_e_1196_);
v___x_1243_ = lean_box(1);
return l_Lean_Meta_Grind_addNewRawFact___redArg(v___x_1239_, v___x_1233_, v___y_1240_, v___x_1242_, v___x_1243_, v_a_1197_, v_a_1199_, v_a_1203_, v_a_1204_, v_a_1205_, v_a_1206_);
}
else
{
uint8_t v_tag_1246_; 
lean_dec_ref(v___x_1239_);
lean_dec_ref(v___x_1233_);
lean_dec_ref(v_e_1196_);
v_tag_1246_ = 1;
struct lean_results_1 _res = {v___y_1240_, v_tag_1246_};
return _res;
}
}
else
{
uint8_t v_tag_1247_; 
lean_dec_ref(v___x_1233_);
lean_dec(v___x_1225_);
lean_dec_ref(v_arg_1224_);
lean_dec_ref(v_arg_1223_);
lean_dec_ref(v_e_1196_);
v_tag_1247_ = 1;
struct lean_results_1 _res = {v___y_1234_, v_tag_1247_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_1248_; 
lean_dec_ref(v_e_1196_);
v_tag_1248_ = 1;
struct lean_results_1 _res = {v___y_1211_, v_tag_1248_};
return _res;
}
v___jp_1208_:
{
lean_object* v___x_1209_; uint8_t v_tag_1210_; 
v___x_1209_ = lean_box(0);
v_tag_1210_ = 0;
struct lean_results_1 _res = {v___x_1209_, v_tag_1210_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateExistsDown___boxed(lean_object* v_e_1249_, lean_object* v_a_1250_, lean_object* v_a_1251_, lean_object* v_a_1252_, lean_object* v_a_1253_, lean_object* v_a_1254_, lean_object* v_a_1255_, lean_object* v_a_1256_, lean_object* v_a_1257_, lean_object* v_a_1258_, lean_object* v_a_1259_, lean_object* v_a_1260_){
_start:
{
lean_object* v_res_1261_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateExistsDown(v_e_1249_, v_a_1250_, v_a_1251_, v_a_1252_, v_a_1253_, v_a_1254_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_, v_a_1259_);
v_res_1261_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1261_, 0, _res.v0);
}
lean_dec(v_a_1259_);
lean_dec_ref(v_a_1258_);
lean_dec(v_a_1257_);
lean_dec_ref(v_a_1256_);
lean_dec(v_a_1255_);
lean_dec_ref(v_a_1254_);
lean_dec(v_a_1253_);
lean_dec_ref(v_a_1252_);
lean_dec(v_a_1251_);
lean_dec(v_a_1250_);
return v_res_1261_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateExistsDown___regBuiltin_Lean_Meta_Grind_propagateExistsDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_ForallProp_1871237267____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_1263_; lean_object* v___x_1264_; 
v___x_1263_ = ((lean_object*)(l_Lean_Meta_Grind_propagateForallPropDown___closed__6));
v___x_1264_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateExistsDown___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinDownwardPropagator(v___x_1263_, v___x_1264_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateExistsDown___regBuiltin_Lean_Meta_Grind_propagateExistsDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_ForallProp_1871237267____hygCtx___hyg_9____boxed(lean_object* v_a_1267_){
_start:
{
lean_object* v_res_1268_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateExistsDown___regBuiltin_Lean_Meta_Grind_propagateExistsDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_ForallProp_1871237267____hygCtx___hyg_9_();
v_res_1268_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1268_, 0, _res.v0);
}
return v_res_1268_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isForallOrNot_x3f___closed__4(void){
_start:
{
lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; 
v___x_1275_ = lean_box(0);
v___x_1276_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isForallOrNot_x3f___closed__3));
v___x_1277_ = l_Lean_mkConst(v___x_1276_, v___x_1275_);
return v___x_1277_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isForallOrNot_x3f(lean_object* v_e_1278_){
_start:
{
if (lean_ptr_tag(v_e_1278_) == 7)
{
lean_object* v_binderName_1279_; lean_object* v_binderType_1280_; lean_object* v_body_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; lean_object* v___x_1284_; 
v_binderName_1279_ = lean_ctor_get(v_e_1278_, 0);
v_binderType_1280_ = lean_ctor_get(v_e_1278_, 1);
v_body_1281_ = lean_ctor_get(v_e_1278_, 2);
lean_inc_ref(v_body_1281_);
lean_inc_ref(v_binderType_1280_);
v___x_1282_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1282_, 0, v_binderType_1280_);
lean_ctor_set(v___x_1282_, 1, v_body_1281_);
lean_inc(v_binderName_1279_);
v___x_1283_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1283_, 0, v_binderName_1279_);
lean_ctor_set(v___x_1283_, 1, v___x_1282_);
v___x_1284_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1284_, 0, v___x_1283_);
return v___x_1284_;
}
else
{
lean_object* v___x_1285_; lean_object* v___x_1286_; uint8_t v___x_1287_; 
v___x_1285_ = ((lean_object*)(l_Lean_Meta_Grind_propagateExistsDown___closed__1));
v___x_1286_ = lean_unsigned_to_nat(1u);
v___x_1287_ = l_Lean_Expr_isAppOfArity(v_e_1278_, v___x_1285_, v___x_1286_);
if (v___x_1287_ == 0)
{
lean_object* v___x_1288_; 
v___x_1288_ = lean_box(0);
return v___x_1288_;
}
else
{
lean_object* v___x_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; lean_object* v___x_1293_; lean_object* v___x_1294_; 
v___x_1289_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isForallOrNot_x3f___closed__1));
v___x_1290_ = l_Lean_Expr_appArg_x21(v_e_1278_);
v___x_1291_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isForallOrNot_x3f___closed__4, &l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isForallOrNot_x3f___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isForallOrNot_x3f___closed__4);
v___x_1292_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1292_, 0, v___x_1290_);
lean_ctor_set(v___x_1292_, 1, v___x_1291_);
v___x_1293_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1293_, 0, v___x_1289_);
lean_ctor_set(v___x_1293_, 1, v___x_1292_);
v___x_1294_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1294_, 0, v___x_1293_);
return v___x_1294_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isForallOrNot_x3f___boxed(lean_object* v_e_1295_){
_start:
{
lean_object* v_res_1296_; 
v_res_1296_ = l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isForallOrNot_x3f(v_e_1295_);
lean_dec_ref(v_e_1295_);
return v_res_1296_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_simpForall___lam__0(lean_object* v_fst_1297_, lean_object* v_a_1298_, lean_object* v___y_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_, lean_object* v___y_1305_){
_start:
{
lean_object* v___x_1307_; 
v___x_1307_ = lean_expr_instantiate1(v_fst_1297_, v_a_1298_);
return l_Lean_Meta_getLevel(v___x_1307_, v___y_1302_, v___y_1303_, v___y_1304_, v___y_1305_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_simpForall___lam__0___boxed(lean_object* v_fst_1310_, lean_object* v_a_1311_, lean_object* v___y_1312_, lean_object* v___y_1313_, lean_object* v___y_1314_, lean_object* v___y_1315_, lean_object* v___y_1316_, lean_object* v___y_1317_, lean_object* v___y_1318_, lean_object* v___y_1319_){
_start:
{
lean_object* v_res_1320_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_simpForall___lam__0(v_fst_1310_, v_a_1311_, v___y_1312_, v___y_1313_, v___y_1314_, v___y_1315_, v___y_1316_, v___y_1317_, v___y_1318_);
v_res_1320_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1320_, 0, _res.v0);
}
lean_dec(v___y_1318_);
lean_dec_ref(v___y_1317_);
lean_dec(v___y_1316_);
lean_dec_ref(v___y_1315_);
lean_dec(v___y_1314_);
lean_dec_ref(v___y_1313_);
lean_dec(v___y_1312_);
lean_dec_ref(v_a_1311_);
lean_dec_ref(v_fst_1310_);
return v_res_1320_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_simpForall_spec__0_spec__0___redArg___lam__0(lean_object* v_k_1321_, lean_object* v___y_1322_, lean_object* v___y_1323_, lean_object* v___y_1324_, lean_object* v_b_1325_, lean_object* v___y_1326_, lean_object* v___y_1327_, lean_object* v___y_1328_, lean_object* v___y_1329_){
_start:
{
lean_object* v___x_1331_; 
lean_inc(v___y_1329_);
lean_inc_ref(v___y_1328_);
lean_inc(v___y_1327_);
lean_inc_ref(v___y_1326_);
lean_inc(v___y_1324_);
lean_inc_ref(v___y_1323_);
lean_inc(v___y_1322_);
v___x_1331_ = lean_apply_9(v_k_1321_, v_b_1325_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1326_, v___y_1327_, v___y_1328_, v___y_1329_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1331_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1331_);
lean_dec_ref(v___x_1331_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_simpForall_spec__0_spec__0___redArg___lam__0___boxed(lean_object* v_k_1332_, lean_object* v___y_1333_, lean_object* v___y_1334_, lean_object* v___y_1335_, lean_object* v_b_1336_, lean_object* v___y_1337_, lean_object* v___y_1338_, lean_object* v___y_1339_, lean_object* v___y_1340_, lean_object* v___y_1341_){
_start:
{
lean_object* v_res_1342_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_simpForall_spec__0_spec__0___redArg___lam__0(v_k_1332_, v___y_1333_, v___y_1334_, v___y_1335_, v_b_1336_, v___y_1337_, v___y_1338_, v___y_1339_, v___y_1340_);
v_res_1342_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1342_, 0, _res.v0);
}
lean_dec(v___y_1340_);
lean_dec_ref(v___y_1339_);
lean_dec(v___y_1338_);
lean_dec_ref(v___y_1337_);
lean_dec(v___y_1335_);
lean_dec_ref(v___y_1334_);
lean_dec(v___y_1333_);
return v_res_1342_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_simpForall_spec__0_spec__0___redArg(lean_object* v_name_1343_, uint8_t v_bi_1344_, lean_object* v_type_1345_, lean_object* v_k_1346_, uint8_t v_kind_1347_, lean_object* v___y_1348_, lean_object* v___y_1349_, lean_object* v___y_1350_, lean_object* v___y_1351_, lean_object* v___y_1352_, lean_object* v___y_1353_, lean_object* v___y_1354_){
_start:
{
lean_object* v___f_1356_; lean_object* v___y_1357_; uint8_t v___y_1358_; 
lean_inc(v___y_1350_);
lean_inc_ref(v___y_1349_);
lean_inc(v___y_1348_);
v___f_1356_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_simpForall_spec__0_spec__0___redArg___lam__0___boxed), 10, 4);
lean_closure_set(v___f_1356_, 0, v_k_1346_);
lean_closure_set(v___f_1356_, 1, v___y_1348_);
lean_closure_set(v___f_1356_, 2, v___y_1349_);
lean_closure_set(v___f_1356_, 3, v___y_1350_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_1343_, v_bi_1344_, v_type_1345_, v___f_1356_, v_kind_1347_, v___y_1351_, v___y_1352_, v___y_1353_, v___y_1354_);
v___y_1357_ = _res.v0;
v___y_1358_ = _res.v1;
}
if (v___y_1358_ == 0)
{
struct lean_results_1 _res = {v___y_1357_, v___y_1358_};
return _res;
}
else
{
uint8_t v_tag_1359_; 
v_tag_1359_ = 1;
struct lean_results_1 _res = {v___y_1357_, v_tag_1359_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_simpForall_spec__0_spec__0___redArg___boxed(lean_object* v_name_1360_, lean_object* v_bi_1361_, lean_object* v_type_1362_, lean_object* v_k_1363_, lean_object* v_kind_1364_, lean_object* v___y_1365_, lean_object* v___y_1366_, lean_object* v___y_1367_, lean_object* v___y_1368_, lean_object* v___y_1369_, lean_object* v___y_1370_, lean_object* v___y_1371_, lean_object* v___y_1372_){
_start:
{
uint8_t v_bi_boxed_1373_; uint8_t v_kind_boxed_1374_; lean_object* v_res_1375_; 
v_bi_boxed_1373_ = lean_unbox(v_bi_1361_);
v_kind_boxed_1374_ = lean_unbox(v_kind_1364_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_simpForall_spec__0_spec__0___redArg(v_name_1360_, v_bi_boxed_1373_, v_type_1362_, v_k_1363_, v_kind_boxed_1374_, v___y_1365_, v___y_1366_, v___y_1367_, v___y_1368_, v___y_1369_, v___y_1370_, v___y_1371_);
v_res_1375_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1375_, 0, _res.v0);
}
lean_dec(v___y_1371_);
lean_dec_ref(v___y_1370_);
lean_dec(v___y_1369_);
lean_dec_ref(v___y_1368_);
lean_dec(v___y_1367_);
lean_dec_ref(v___y_1366_);
lean_dec(v___y_1365_);
return v_res_1375_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_simpForall_spec__0___redArg(lean_object* v_name_1376_, lean_object* v_type_1377_, lean_object* v_k_1378_, lean_object* v___y_1379_, lean_object* v___y_1380_, lean_object* v___y_1381_, lean_object* v___y_1382_, lean_object* v___y_1383_, lean_object* v___y_1384_, lean_object* v___y_1385_){
_start:
{
uint8_t v___x_1387_; uint8_t v___x_1388_; 
v___x_1387_ = 0;
v___x_1388_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_simpForall_spec__0_spec__0___redArg(v_name_1376_, v___x_1387_, v_type_1377_, v_k_1378_, v___x_1388_, v___y_1379_, v___y_1380_, v___y_1381_, v___y_1382_, v___y_1383_, v___y_1384_, v___y_1385_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_simpForall_spec__0___redArg___boxed(lean_object* v_name_1391_, lean_object* v_type_1392_, lean_object* v_k_1393_, lean_object* v___y_1394_, lean_object* v___y_1395_, lean_object* v___y_1396_, lean_object* v___y_1397_, lean_object* v___y_1398_, lean_object* v___y_1399_, lean_object* v___y_1400_, lean_object* v___y_1401_){
_start:
{
lean_object* v_res_1402_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_simpForall_spec__0___redArg(v_name_1391_, v_type_1392_, v_k_1393_, v___y_1394_, v___y_1395_, v___y_1396_, v___y_1397_, v___y_1398_, v___y_1399_, v___y_1400_);
v_res_1402_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1402_, 0, _res.v0);
}
lean_dec(v___y_1400_);
lean_dec_ref(v___y_1399_);
lean_dec(v___y_1398_);
lean_dec_ref(v___y_1397_);
lean_dec(v___y_1396_);
lean_dec_ref(v___y_1395_);
lean_dec(v___y_1394_);
return v_res_1402_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_simpForall___closed__9(void){
_start:
{
lean_object* v___x_1421_; lean_object* v___x_1422_; lean_object* v___x_1423_; 
v___x_1421_ = lean_box(0);
v___x_1422_ = ((lean_object*)(l_Lean_Meta_Grind_simpForall___closed__8));
v___x_1423_ = l_Lean_mkConst(v___x_1422_, v___x_1421_);
return v___x_1423_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_simpForall___closed__12(void){
_start:
{
lean_object* v___x_1429_; lean_object* v___x_1430_; lean_object* v___x_1431_; 
v___x_1429_ = lean_box(0);
v___x_1430_ = ((lean_object*)(l_Lean_Meta_Grind_simpForall___closed__11));
v___x_1431_ = l_Lean_mkConst(v___x_1430_, v___x_1429_);
return v___x_1431_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_simpForall___closed__17(void){
_start:
{
lean_object* v___x_1440_; lean_object* v___x_1441_; lean_object* v___x_1442_; 
v___x_1440_ = lean_box(0);
v___x_1441_ = ((lean_object*)(l_Lean_Meta_Grind_simpForall___closed__16));
v___x_1442_ = l_Lean_mkConst(v___x_1441_, v___x_1440_);
return v___x_1442_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_simpForall___closed__20(void){
_start:
{
lean_object* v___x_1448_; lean_object* v___x_1449_; lean_object* v___x_1450_; 
v___x_1448_ = lean_box(0);
v___x_1449_ = ((lean_object*)(l_Lean_Meta_Grind_simpForall___closed__19));
v___x_1450_ = l_Lean_mkConst(v___x_1449_, v___x_1448_);
return v___x_1450_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_simpForall___closed__23(void){
_start:
{
lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; 
v___x_1456_ = lean_box(0);
v___x_1457_ = ((lean_object*)(l_Lean_Meta_Grind_simpForall___closed__22));
v___x_1458_ = l_Lean_mkConst(v___x_1457_, v___x_1456_);
return v___x_1458_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_simpForall___closed__26(void){
_start:
{
lean_object* v___x_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; 
v___x_1463_ = lean_box(0);
v___x_1464_ = ((lean_object*)(l_Lean_Meta_Grind_simpForall___closed__25));
v___x_1465_ = l_Lean_mkConst(v___x_1464_, v___x_1463_);
return v___x_1465_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_simpForall___closed__29(void){
_start:
{
lean_object* v___x_1471_; lean_object* v___x_1472_; lean_object* v___x_1473_; 
v___x_1471_ = lean_box(0);
v___x_1472_ = ((lean_object*)(l_Lean_Meta_Grind_simpForall___closed__28));
v___x_1473_ = l_Lean_mkConst(v___x_1472_, v___x_1471_);
return v___x_1473_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_simpForall___closed__30(void){
_start:
{
lean_object* v___x_1474_; lean_object* v___x_1475_; 
v___x_1474_ = lean_unsigned_to_nat(0u);
v___x_1475_ = l_Lean_Level_ofNat(v___x_1474_);
return v___x_1475_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_simpForall___closed__31(void){
_start:
{
lean_object* v___x_1476_; lean_object* v___x_1477_; 
v___x_1476_ = lean_obj_once(&l_Lean_Meta_Grind_simpForall___closed__30, &l_Lean_Meta_Grind_simpForall___closed__30_once, _init_l_Lean_Meta_Grind_simpForall___closed__30);
v___x_1477_ = l_Lean_mkSort(v___x_1476_);
return v___x_1477_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_simpForall___closed__34(void){
_start:
{
lean_object* v___x_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; 
v___x_1481_ = lean_box(0);
v___x_1482_ = ((lean_object*)(l_Lean_Meta_Grind_simpForall___closed__33));
v___x_1483_ = l_Lean_mkConst(v___x_1482_, v___x_1481_);
return v___x_1483_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_simpForall(lean_object* v_e_1484_, lean_object* v_a_1485_, lean_object* v_a_1486_, lean_object* v_a_1487_, lean_object* v_a_1488_, lean_object* v_a_1489_, lean_object* v_a_1490_, lean_object* v_a_1491_){
_start:
{
lean_object* v___y_1494_; lean_object* v___y_1495_; lean_object* v___y_1496_; lean_object* v___y_1497_; 
if (lean_ptr_tag(v_e_1484_) == 7)
{
lean_object* v_binderName_1520_; lean_object* v_binderType_1521_; lean_object* v_body_1522_; uint8_t v_binderInfo_1523_; lean_object* v___y_1525_; lean_object* v___y_1526_; lean_object* v___y_1527_; lean_object* v___y_1528_; lean_object* v___y_1529_; lean_object* v___y_1530_; lean_object* v___y_1531_; uint8_t v___x_1649_; 
v_binderName_1520_ = lean_ctor_get(v_e_1484_, 0);
v_binderType_1521_ = lean_ctor_get(v_e_1484_, 1);
v_body_1522_ = lean_ctor_get(v_e_1484_, 2);
v_binderInfo_1523_ = lean_ctor_get_uint8(v_e_1484_, sizeof(void*)*3 + 8);
v___x_1649_ = l_Lean_Expr_hasLooseBVars(v_body_1522_);
if (v___x_1649_ == 0)
{
uint8_t v___x_1650_; lean_object* v___y_1651_; uint8_t v___y_1652_; 
v___x_1650_ = 1;
lean_inc_ref(v_binderType_1521_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_binderType_1521_, v_a_1489_);
v___y_1651_ = _res.v0;
v___y_1652_ = _res.v1;
}
if (v___y_1652_ == 0)
{
lean_object* v___x_1653_; lean_object* v___x_1654_; uint8_t v___x_1655_; 
v___x_1653_ = l_Lean_Expr_cleanupAnnotations(v___y_1651_);
lean_dec(v___y_1651_);
v___x_1654_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isForallOrNot_x3f___closed__3));
v___x_1655_ = l_Lean_Expr_isConstOf(v___x_1653_, v___x_1654_);
if (v___x_1655_ == 0)
{
lean_object* v___x_1656_; uint8_t v___x_1657_; 
v___x_1656_ = ((lean_object*)(l_Lean_Meta_Grind_simpForall___closed__8));
v___x_1657_ = l_Lean_Expr_isConstOf(v___x_1653_, v___x_1656_);
lean_dec_ref(v___x_1653_);
if (v___x_1657_ == 0)
{
lean_object* v___y_1658_; uint8_t v___y_1659_; 
lean_inc_ref(v_body_1522_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_body_1522_, v_a_1489_);
v___y_1658_ = _res.v0;
v___y_1659_ = _res.v1;
}
if (v___y_1659_ == 0)
{
lean_object* v___x_1660_; uint8_t v___x_1661_; 
v___x_1660_ = l_Lean_Expr_cleanupAnnotations(v___y_1658_);
lean_dec(v___y_1658_);
v___x_1661_ = l_Lean_Expr_isConstOf(v___x_1660_, v___x_1654_);
if (v___x_1661_ == 0)
{
uint8_t v___x_1662_; 
v___x_1662_ = l_Lean_Expr_isConstOf(v___x_1660_, v___x_1656_);
lean_dec_ref(v___x_1660_);
if (v___x_1662_ == 0)
{
lean_object* v___y_1663_; uint8_t v___y_1664_; 
lean_inc_ref(v_binderType_1521_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_binderType_1521_, v_a_1488_, v_a_1489_, v_a_1490_, v_a_1491_);
v___y_1663_ = _res.v0;
v___y_1664_ = _res.v1;
}
if (v___y_1664_ == 0)
{
uint8_t v___x_1665_; 
v___x_1665_ = lean_unbox(v___y_1663_);
lean_dec(v___y_1663_);
if (v___x_1665_ == 0)
{
v___y_1525_ = v_a_1485_;
v___y_1526_ = v_a_1486_;
v___y_1527_ = v_a_1487_;
v___y_1528_ = v_a_1488_;
v___y_1529_ = v_a_1489_;
v___y_1530_ = v_a_1490_;
v___y_1531_ = v_a_1491_;
goto v___jp_1524_;
}
else
{
lean_object* v___y_1666_; uint8_t v___y_1667_; 
lean_inc_ref(v_body_1522_);
lean_inc_ref(v_binderType_1521_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_binderType_1521_, v_body_1522_, v_a_1488_, v_a_1489_, v_a_1490_, v_a_1491_);
v___y_1666_ = _res.v0;
v___y_1667_ = _res.v1;
}
if (v___y_1667_ == 0)
{
uint8_t v___x_1668_; 
v___x_1668_ = lean_unbox(v___y_1666_);
lean_dec(v___y_1666_);
if (v___x_1668_ == 0)
{
v___y_1525_ = v_a_1485_;
v___y_1526_ = v_a_1486_;
v___y_1527_ = v_a_1487_;
v___y_1528_ = v_a_1488_;
v___y_1529_ = v_a_1489_;
v___y_1530_ = v_a_1490_;
v___y_1531_ = v_a_1491_;
goto v___jp_1524_;
}
else
{
lean_object* v___x_1669_; lean_object* v___x_1670_; lean_object* v___x_1671_; lean_object* v___x_1672_; lean_object* v___x_1673_; lean_object* v___x_1674_; uint8_t v_tag_1675_; 
lean_inc_ref(v_binderType_1521_);
lean_dec_ref_known(v_e_1484_, 3);
v___x_1669_ = lean_obj_once(&l_Lean_Meta_Grind_simpForall___closed__9, &l_Lean_Meta_Grind_simpForall___closed__9_once, _init_l_Lean_Meta_Grind_simpForall___closed__9);
v___x_1670_ = lean_obj_once(&l_Lean_Meta_Grind_simpForall___closed__12, &l_Lean_Meta_Grind_simpForall___closed__12_once, _init_l_Lean_Meta_Grind_simpForall___closed__12);
v___x_1671_ = l_Lean_Expr_app___override(v___x_1670_, v_binderType_1521_);
v___x_1672_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1672_, 0, v___x_1671_);
v___x_1673_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1673_, 0, v___x_1669_);
lean_ctor_set(v___x_1673_, 1, v___x_1672_);
lean_ctor_set_uint8(v___x_1673_, sizeof(void*)*2, v___x_1650_);
v___x_1674_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1674_, 0, v___x_1673_);
v_tag_1675_ = 0;
struct lean_results_1 _res = {v___x_1674_, v_tag_1675_};
return _res;
}
}
else
{
uint8_t v_tag_1676_; 
lean_dec_ref_known(v_e_1484_, 3);
v_tag_1676_ = 1;
struct lean_results_1 _res = {v___y_1666_, v_tag_1676_};
return _res;
}
}
}
else
{
uint8_t v_tag_1677_; 
lean_dec_ref_known(v_e_1484_, 3);
v_tag_1677_ = 1;
struct lean_results_1 _res = {v___y_1663_, v_tag_1677_};
return _res;
}
}
else
{
lean_object* v___y_1678_; uint8_t v___y_1679_; 
lean_inc_ref_n(v_binderType_1521_, 2);
lean_dec_ref_known(v_e_1484_, 3);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_binderType_1521_, v_a_1488_, v_a_1489_, v_a_1490_, v_a_1491_);
v___y_1678_ = _res.v0;
v___y_1679_ = _res.v1;
}
if (v___y_1679_ == 0)
{
lean_object* v___x_1680_; lean_object* v___x_1681_; lean_object* v___x_1682_; lean_object* v___x_1683_; lean_object* v___x_1684_; lean_object* v___x_1685_; lean_object* v___x_1686_; lean_object* v___x_1687_; lean_object* v___x_1688_; uint8_t v_tag_1689_; 
v___x_1680_ = lean_box(0);
v___x_1681_ = lean_obj_once(&l_Lean_Meta_Grind_simpForall___closed__9, &l_Lean_Meta_Grind_simpForall___closed__9_once, _init_l_Lean_Meta_Grind_simpForall___closed__9);
v___x_1682_ = ((lean_object*)(l_Lean_Meta_Grind_simpForall___closed__14));
v___x_1683_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1683_, 0, v___y_1678_);
lean_ctor_set(v___x_1683_, 1, v___x_1680_);
v___x_1684_ = l_Lean_mkConst(v___x_1682_, v___x_1683_);
v___x_1685_ = l_Lean_Expr_app___override(v___x_1684_, v_binderType_1521_);
v___x_1686_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1686_, 0, v___x_1685_);
v___x_1687_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1687_, 0, v___x_1681_);
lean_ctor_set(v___x_1687_, 1, v___x_1686_);
lean_ctor_set_uint8(v___x_1687_, sizeof(void*)*2, v___x_1650_);
v___x_1688_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1688_, 0, v___x_1687_);
v_tag_1689_ = 0;
struct lean_results_1 _res = {v___x_1688_, v_tag_1689_};
return _res;
}
else
{
uint8_t v_tag_1690_; 
lean_dec_ref(v_binderType_1521_);
v_tag_1690_ = 1;
struct lean_results_1 _res = {v___y_1678_, v_tag_1690_};
return _res;
}
}
}
else
{
lean_object* v___y_1691_; uint8_t v___y_1692_; 
lean_dec_ref(v___x_1660_);
lean_inc_ref(v_binderType_1521_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_binderType_1521_, v_a_1488_, v_a_1489_, v_a_1490_, v_a_1491_);
v___y_1691_ = _res.v0;
v___y_1692_ = _res.v1;
}
if (v___y_1692_ == 0)
{
uint8_t v___x_1693_; 
v___x_1693_ = lean_unbox(v___y_1691_);
lean_dec(v___y_1691_);
if (v___x_1693_ == 0)
{
v___y_1525_ = v_a_1485_;
v___y_1526_ = v_a_1486_;
v___y_1527_ = v_a_1487_;
v___y_1528_ = v_a_1488_;
v___y_1529_ = v_a_1489_;
v___y_1530_ = v_a_1490_;
v___y_1531_ = v_a_1491_;
goto v___jp_1524_;
}
else
{
lean_object* v___x_1694_; lean_object* v___x_1695_; lean_object* v___x_1696_; lean_object* v___x_1697_; lean_object* v___x_1698_; lean_object* v___x_1699_; uint8_t v_tag_1700_; 
lean_inc_ref_n(v_binderType_1521_, 2);
lean_dec_ref_known(v_e_1484_, 3);
v___x_1694_ = l_Lean_mkNot(v_binderType_1521_);
v___x_1695_ = lean_obj_once(&l_Lean_Meta_Grind_simpForall___closed__17, &l_Lean_Meta_Grind_simpForall___closed__17_once, _init_l_Lean_Meta_Grind_simpForall___closed__17);
v___x_1696_ = l_Lean_Expr_app___override(v___x_1695_, v_binderType_1521_);
v___x_1697_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1697_, 0, v___x_1696_);
v___x_1698_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1698_, 0, v___x_1694_);
lean_ctor_set(v___x_1698_, 1, v___x_1697_);
lean_ctor_set_uint8(v___x_1698_, sizeof(void*)*2, v___x_1650_);
v___x_1699_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1699_, 0, v___x_1698_);
v_tag_1700_ = 0;
struct lean_results_1 _res = {v___x_1699_, v_tag_1700_};
return _res;
}
}
else
{
uint8_t v_tag_1701_; 
lean_dec_ref_known(v_e_1484_, 3);
v_tag_1701_ = 1;
struct lean_results_1 _res = {v___y_1691_, v_tag_1701_};
return _res;
}
}
}
else
{
uint8_t v_tag_1702_; 
lean_dec_ref_known(v_e_1484_, 3);
v_tag_1702_ = 1;
struct lean_results_1 _res = {v___y_1658_, v_tag_1702_};
return _res;
}
}
else
{
lean_object* v___y_1703_; uint8_t v___y_1704_; 
lean_inc_ref(v_body_1522_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_body_1522_, v_a_1488_, v_a_1489_, v_a_1490_, v_a_1491_);
v___y_1703_ = _res.v0;
v___y_1704_ = _res.v1;
}
if (v___y_1704_ == 0)
{
uint8_t v___x_1705_; 
v___x_1705_ = lean_unbox(v___y_1703_);
lean_dec(v___y_1703_);
if (v___x_1705_ == 0)
{
v___y_1525_ = v_a_1485_;
v___y_1526_ = v_a_1486_;
v___y_1527_ = v_a_1487_;
v___y_1528_ = v_a_1488_;
v___y_1529_ = v_a_1489_;
v___y_1530_ = v_a_1490_;
v___y_1531_ = v_a_1491_;
goto v___jp_1524_;
}
else
{
lean_object* v___x_1706_; lean_object* v___x_1707_; lean_object* v___x_1708_; lean_object* v___x_1709_; lean_object* v___x_1710_; uint8_t v_tag_1711_; 
lean_inc_ref_n(v_body_1522_, 2);
lean_dec_ref_known(v_e_1484_, 3);
v___x_1706_ = lean_obj_once(&l_Lean_Meta_Grind_simpForall___closed__20, &l_Lean_Meta_Grind_simpForall___closed__20_once, _init_l_Lean_Meta_Grind_simpForall___closed__20);
v___x_1707_ = l_Lean_Expr_app___override(v___x_1706_, v_body_1522_);
v___x_1708_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1708_, 0, v___x_1707_);
v___x_1709_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1709_, 0, v_body_1522_);
lean_ctor_set(v___x_1709_, 1, v___x_1708_);
lean_ctor_set_uint8(v___x_1709_, sizeof(void*)*2, v___x_1650_);
v___x_1710_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1710_, 0, v___x_1709_);
v_tag_1711_ = 0;
struct lean_results_1 _res = {v___x_1710_, v_tag_1711_};
return _res;
}
}
else
{
uint8_t v_tag_1712_; 
lean_dec_ref_known(v_e_1484_, 3);
v_tag_1712_ = 1;
struct lean_results_1 _res = {v___y_1703_, v_tag_1712_};
return _res;
}
}
}
else
{
lean_object* v___y_1713_; uint8_t v___y_1714_; 
lean_dec_ref(v___x_1653_);
lean_inc_ref(v_body_1522_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_body_1522_, v_a_1488_, v_a_1489_, v_a_1490_, v_a_1491_);
v___y_1713_ = _res.v0;
v___y_1714_ = _res.v1;
}
if (v___y_1714_ == 0)
{
uint8_t v___x_1715_; 
v___x_1715_ = lean_unbox(v___y_1713_);
lean_dec(v___y_1713_);
if (v___x_1715_ == 0)
{
v___y_1525_ = v_a_1485_;
v___y_1526_ = v_a_1486_;
v___y_1527_ = v_a_1487_;
v___y_1528_ = v_a_1488_;
v___y_1529_ = v_a_1489_;
v___y_1530_ = v_a_1490_;
v___y_1531_ = v_a_1491_;
goto v___jp_1524_;
}
else
{
lean_object* v___x_1716_; lean_object* v___x_1717_; lean_object* v___x_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; lean_object* v___x_1721_; uint8_t v_tag_1722_; 
lean_inc_ref(v_body_1522_);
lean_dec_ref_known(v_e_1484_, 3);
v___x_1716_ = lean_obj_once(&l_Lean_Meta_Grind_simpForall___closed__9, &l_Lean_Meta_Grind_simpForall___closed__9_once, _init_l_Lean_Meta_Grind_simpForall___closed__9);
v___x_1717_ = lean_obj_once(&l_Lean_Meta_Grind_simpForall___closed__23, &l_Lean_Meta_Grind_simpForall___closed__23_once, _init_l_Lean_Meta_Grind_simpForall___closed__23);
v___x_1718_ = l_Lean_Expr_app___override(v___x_1717_, v_body_1522_);
v___x_1719_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1719_, 0, v___x_1718_);
v___x_1720_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1720_, 0, v___x_1716_);
lean_ctor_set(v___x_1720_, 1, v___x_1719_);
lean_ctor_set_uint8(v___x_1720_, sizeof(void*)*2, v___x_1650_);
v___x_1721_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1721_, 0, v___x_1720_);
v_tag_1722_ = 0;
struct lean_results_1 _res = {v___x_1721_, v_tag_1722_};
return _res;
}
}
else
{
uint8_t v_tag_1723_; 
lean_dec_ref_known(v_e_1484_, 3);
v_tag_1723_ = 1;
struct lean_results_1 _res = {v___y_1713_, v_tag_1723_};
return _res;
}
}
}
else
{
uint8_t v_tag_1724_; 
lean_dec_ref_known(v_e_1484_, 3);
v_tag_1724_ = 1;
struct lean_results_1 _res = {v___y_1651_, v_tag_1724_};
return _res;
}
}
else
{
lean_object* v___y_1725_; uint8_t v___y_1726_; 
lean_inc_ref(v_binderType_1521_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_binderType_1521_, v_a_1489_);
v___y_1725_ = _res.v0;
v___y_1726_ = _res.v1;
}
if (v___y_1726_ == 0)
{
lean_object* v___x_1727_; lean_object* v___x_1728_; uint8_t v___x_1729_; 
v___x_1727_ = l_Lean_Expr_cleanupAnnotations(v___y_1725_);
lean_dec(v___y_1725_);
v___x_1728_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isForallOrNot_x3f___closed__3));
v___x_1729_ = l_Lean_Expr_isConstOf(v___x_1727_, v___x_1728_);
if (v___x_1729_ == 0)
{
lean_object* v___x_1730_; uint8_t v___x_1731_; 
v___x_1730_ = ((lean_object*)(l_Lean_Meta_Grind_simpForall___closed__8));
v___x_1731_ = l_Lean_Expr_isConstOf(v___x_1727_, v___x_1730_);
lean_dec_ref(v___x_1727_);
if (v___x_1731_ == 0)
{
v___y_1525_ = v_a_1485_;
v___y_1526_ = v_a_1486_;
v___y_1527_ = v_a_1487_;
v___y_1528_ = v_a_1488_;
v___y_1529_ = v_a_1489_;
v___y_1530_ = v_a_1490_;
v___y_1531_ = v_a_1491_;
goto v___jp_1524_;
}
else
{
lean_object* v___x_1732_; lean_object* v___x_1733_; lean_object* v___y_1734_; uint8_t v___y_1735_; 
v___x_1732_ = lean_obj_once(&l_Lean_Meta_Grind_simpForall___closed__26, &l_Lean_Meta_Grind_simpForall___closed__26_once, _init_l_Lean_Meta_Grind_simpForall___closed__26);
v___x_1733_ = lean_expr_instantiate1(v_body_1522_, v___x_1732_);
lean_inc_ref(v___x_1733_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v___x_1733_, v_a_1488_, v_a_1489_, v_a_1490_, v_a_1491_);
v___y_1734_ = _res.v0;
v___y_1735_ = _res.v1;
}
if (v___y_1735_ == 0)
{
uint8_t v___x_1736_; 
v___x_1736_ = lean_unbox(v___y_1734_);
lean_dec(v___y_1734_);
if (v___x_1736_ == 0)
{
lean_dec_ref(v___x_1733_);
v___y_1525_ = v_a_1485_;
v___y_1526_ = v_a_1486_;
v___y_1527_ = v_a_1487_;
v___y_1528_ = v_a_1488_;
v___y_1529_ = v_a_1489_;
v___y_1530_ = v_a_1490_;
v___y_1531_ = v_a_1491_;
goto v___jp_1524_;
}
else
{
lean_object* v___x_1737_; lean_object* v___x_1738_; lean_object* v___x_1739_; lean_object* v___x_1740_; lean_object* v___x_1741_; lean_object* v___x_1742_; uint8_t v_tag_1743_; 
lean_inc_ref(v_body_1522_);
lean_inc_ref(v_binderType_1521_);
lean_inc(v_binderName_1520_);
lean_dec_ref_known(v_e_1484_, 3);
v___x_1737_ = l_Lean_mkLambda(v_binderName_1520_, v_binderInfo_1523_, v_binderType_1521_, v_body_1522_);
v___x_1738_ = lean_obj_once(&l_Lean_Meta_Grind_simpForall___closed__29, &l_Lean_Meta_Grind_simpForall___closed__29_once, _init_l_Lean_Meta_Grind_simpForall___closed__29);
v___x_1739_ = l_Lean_Expr_app___override(v___x_1738_, v___x_1737_);
v___x_1740_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1740_, 0, v___x_1739_);
v___x_1741_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1741_, 0, v___x_1733_);
lean_ctor_set(v___x_1741_, 1, v___x_1740_);
lean_ctor_set_uint8(v___x_1741_, sizeof(void*)*2, v___x_1649_);
v___x_1742_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1742_, 0, v___x_1741_);
v_tag_1743_ = 0;
struct lean_results_1 _res = {v___x_1742_, v_tag_1743_};
return _res;
}
}
else
{
uint8_t v_tag_1744_; 
lean_dec_ref(v___x_1733_);
lean_dec_ref_known(v_e_1484_, 3);
v_tag_1744_ = 1;
struct lean_results_1 _res = {v___y_1734_, v_tag_1744_};
return _res;
}
}
}
else
{
lean_object* v___x_1745_; lean_object* v___x_1746_; 
lean_dec_ref(v___x_1727_);
lean_inc_ref(v_body_1522_);
lean_inc_ref(v_binderType_1521_);
lean_inc(v_binderName_1520_);
v___x_1745_ = l_Lean_mkLambda(v_binderName_1520_, v_binderInfo_1523_, v_binderType_1521_, v_body_1522_);
lean_inc_ref(v___x_1745_);
v___x_1746_ = lean_infer_type(v___x_1745_, v_a_1488_, v_a_1489_, v_a_1490_, v_a_1491_);
if (lean_ptr_tag(v___x_1746_) == 0)
{
lean_object* v_a_1747_; lean_object* v___x_1749_; uint8_t v_isShared_1750_; uint8_t v_isSharedCheck_1766_; 
v_a_1747_ = lean_ctor_get(v___x_1746_, 0);
v_isSharedCheck_1766_ = !lean_is_exclusive(v___x_1746_);
if (v_isSharedCheck_1766_ == 0)
{
v___x_1749_ = v___x_1746_;
v_isShared_1750_ = v_isSharedCheck_1766_;
goto v_resetjp_1748_;
}
else
{
lean_inc(v_a_1747_);
lean_dec(v___x_1746_);
v___x_1749_ = lean_box(0);
v_isShared_1750_ = v_isSharedCheck_1766_;
goto v_resetjp_1748_;
}
v_resetjp_1748_:
{
lean_object* v___x_1751_; lean_object* v___x_1752_; lean_object* v___y_1753_; uint8_t v___y_1754_; 
v___x_1751_ = lean_obj_once(&l_Lean_Meta_Grind_simpForall___closed__31, &l_Lean_Meta_Grind_simpForall___closed__31_once, _init_l_Lean_Meta_Grind_simpForall___closed__31);
lean_inc_ref(v_binderType_1521_);
lean_inc(v_binderName_1520_);
v___x_1752_ = l_Lean_mkForall(v_binderName_1520_, v_binderInfo_1523_, v_binderType_1521_, v___x_1751_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_a_1747_, v___x_1752_, v_a_1488_, v_a_1489_, v_a_1490_, v_a_1491_);
v___y_1753_ = _res.v0;
v___y_1754_ = _res.v1;
}
if (v___y_1754_ == 0)
{
uint8_t v___x_1755_; 
v___x_1755_ = lean_unbox(v___y_1753_);
lean_dec(v___y_1753_);
if (v___x_1755_ == 0)
{
lean_del_object(v___x_1749_);
lean_dec_ref(v___x_1745_);
v___y_1525_ = v_a_1485_;
v___y_1526_ = v_a_1486_;
v___y_1527_ = v_a_1487_;
v___y_1528_ = v_a_1488_;
v___y_1529_ = v_a_1489_;
v___y_1530_ = v_a_1490_;
v___y_1531_ = v_a_1491_;
goto v___jp_1524_;
}
else
{
lean_object* v___x_1756_; lean_object* v___x_1757_; lean_object* v___x_1758_; lean_object* v___x_1760_; 
lean_dec_ref_known(v_e_1484_, 3);
v___x_1756_ = lean_obj_once(&l_Lean_Meta_Grind_simpForall___closed__9, &l_Lean_Meta_Grind_simpForall___closed__9_once, _init_l_Lean_Meta_Grind_simpForall___closed__9);
v___x_1757_ = lean_obj_once(&l_Lean_Meta_Grind_simpForall___closed__34, &l_Lean_Meta_Grind_simpForall___closed__34_once, _init_l_Lean_Meta_Grind_simpForall___closed__34);
v___x_1758_ = l_Lean_Expr_app___override(v___x_1757_, v___x_1745_);
if (v_isShared_1750_ == 0)
{
lean_ctor_set_tag(v___x_1749_, 1);
lean_ctor_set(v___x_1749_, 0, v___x_1758_);
v___x_1760_ = v___x_1749_;
goto v_reusejp_1759_;
}
else
{
lean_object* v_reuseFailAlloc_1764_; 
v_reuseFailAlloc_1764_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1764_, 0, v___x_1758_);
v___x_1760_ = v_reuseFailAlloc_1764_;
goto v_reusejp_1759_;
}
v_reusejp_1759_:
{
lean_object* v___x_1761_; lean_object* v___x_1762_; uint8_t v_tag_1763_; 
v___x_1761_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1761_, 0, v___x_1756_);
lean_ctor_set(v___x_1761_, 1, v___x_1760_);
lean_ctor_set_uint8(v___x_1761_, sizeof(void*)*2, v___x_1649_);
v___x_1762_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1762_, 0, v___x_1761_);
v_tag_1763_ = 0;
struct lean_results_1 _res = {v___x_1762_, v_tag_1763_};
return _res;
}
}
}
else
{
uint8_t v_tag_1765_; 
lean_del_object(v___x_1749_);
lean_dec_ref(v___x_1745_);
lean_dec_ref_known(v_e_1484_, 3);
v_tag_1765_ = 1;
struct lean_results_1 _res = {v___y_1753_, v_tag_1765_};
return _res;
}
}
}
else
{
lean_object* v_a_1767_; uint8_t v_tag_1768_; 
lean_dec_ref(v___x_1745_);
lean_dec_ref_known(v_e_1484_, 3);
v_a_1767_ = lean_ctor_get(v___x_1746_, 0);
lean_inc(v_a_1767_);
lean_dec_ref_known(v___x_1746_, 1);
v_tag_1768_ = 1;
struct lean_results_1 _res = {v_a_1767_, v_tag_1768_};
return _res;
}
}
}
else
{
uint8_t v_tag_1769_; 
lean_dec_ref_known(v_e_1484_, 3);
v_tag_1769_ = 1;
struct lean_results_1 _res = {v___y_1725_, v_tag_1769_};
return _res;
}
}
v___jp_1524_:
{
uint8_t v___x_1532_; 
v___x_1532_ = l_Lean_Expr_isApp(v_body_1522_);
if (v___x_1532_ == 0)
{
v___y_1494_ = v___y_1528_;
v___y_1495_ = v___y_1529_;
v___y_1496_ = v___y_1530_;
v___y_1497_ = v___y_1531_;
goto v___jp_1493_;
}
else
{
lean_object* v___x_1533_; lean_object* v___x_1534_; uint8_t v___x_1535_; 
v___x_1533_ = l_Lean_Expr_getAppNumArgs(v_body_1522_);
v___x_1534_ = lean_unsigned_to_nat(2u);
v___x_1535_ = lean_nat_dec_eq(v___x_1533_, v___x_1534_);
lean_dec(v___x_1533_);
if (v___x_1535_ == 0)
{
v___y_1494_ = v___y_1528_;
v___y_1495_ = v___y_1529_;
v___y_1496_ = v___y_1530_;
v___y_1497_ = v___y_1531_;
goto v___jp_1493_;
}
else
{
lean_object* v___x_1536_; lean_object* v___x_1537_; 
v___x_1536_ = l_Lean_Expr_appFn_x21(v_body_1522_);
v___x_1537_ = l_Lean_Expr_appFn_x21(v___x_1536_);
if (lean_ptr_tag(v___x_1537_) == 4)
{
lean_object* v_declName_1538_; lean_object* v___x_1539_; uint8_t v___x_1540_; 
v_declName_1538_ = lean_ctor_get(v___x_1537_, 0);
lean_inc(v_declName_1538_);
lean_dec_ref_known(v___x_1537_, 2);
v___x_1539_ = ((lean_object*)(l_Lean_Meta_Grind_simpForall___closed__2));
v___x_1540_ = lean_name_eq(v_declName_1538_, v___x_1539_);
lean_dec(v_declName_1538_);
if (v___x_1540_ == 0)
{
lean_dec_ref(v___x_1536_);
v___y_1494_ = v___y_1528_;
v___y_1495_ = v___y_1529_;
v___y_1496_ = v___y_1530_;
v___y_1497_ = v___y_1531_;
goto v___jp_1493_;
}
else
{
lean_object* v_pRaw_1541_; lean_object* v_pRaw_1542_; lean_object* v___x_1543_; 
v_pRaw_1541_ = l_Lean_Expr_appArg_x21(v___x_1536_);
lean_dec_ref(v___x_1536_);
v_pRaw_1542_ = l_Lean_Expr_appArg_x21(v_body_1522_);
v___x_1543_ = l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isForallOrNot_x3f(v_pRaw_1541_);
if (lean_obj_tag(v___x_1543_) == 1)
{
lean_object* v_val_1544_; lean_object* v___x_1546_; uint8_t v_isShared_1547_; uint8_t v_isSharedCheck_1594_; 
lean_inc_ref(v_binderType_1521_);
lean_inc(v_binderName_1520_);
lean_dec_ref(v_pRaw_1541_);
lean_dec_ref_known(v_e_1484_, 3);
v_val_1544_ = lean_ctor_get(v___x_1543_, 0);
v_isSharedCheck_1594_ = !lean_is_exclusive(v___x_1543_);
if (v_isSharedCheck_1594_ == 0)
{
v___x_1546_ = v___x_1543_;
v_isShared_1547_ = v_isSharedCheck_1594_;
goto v_resetjp_1545_;
}
else
{
lean_inc(v_val_1544_);
lean_dec(v___x_1543_);
v___x_1546_ = lean_box(0);
v_isShared_1547_ = v_isSharedCheck_1594_;
goto v_resetjp_1545_;
}
v_resetjp_1545_:
{
lean_object* v_snd_1548_; lean_object* v_fst_1549_; lean_object* v___x_1551_; uint8_t v_isShared_1552_; uint8_t v_isSharedCheck_1593_; 
v_snd_1548_ = lean_ctor_get(v_val_1544_, 1);
v_fst_1549_ = lean_ctor_get(v_val_1544_, 0);
v_isSharedCheck_1593_ = !lean_is_exclusive(v_val_1544_);
if (v_isSharedCheck_1593_ == 0)
{
v___x_1551_ = v_val_1544_;
v_isShared_1552_ = v_isSharedCheck_1593_;
goto v_resetjp_1550_;
}
else
{
lean_inc(v_snd_1548_);
lean_inc(v_fst_1549_);
lean_dec(v_val_1544_);
v___x_1551_ = lean_box(0);
v_isShared_1552_ = v_isSharedCheck_1593_;
goto v_resetjp_1550_;
}
v_resetjp_1550_:
{
lean_object* v_fst_1553_; lean_object* v_snd_1554_; lean_object* v___x_1556_; uint8_t v_isShared_1557_; uint8_t v_isSharedCheck_1592_; 
v_fst_1553_ = lean_ctor_get(v_snd_1548_, 0);
v_snd_1554_ = lean_ctor_get(v_snd_1548_, 1);
v_isSharedCheck_1592_ = !lean_is_exclusive(v_snd_1548_);
if (v_isSharedCheck_1592_ == 0)
{
v___x_1556_ = v_snd_1548_;
v_isShared_1557_ = v_isSharedCheck_1592_;
goto v_resetjp_1555_;
}
else
{
lean_inc(v_snd_1554_);
lean_inc(v_fst_1553_);
lean_dec(v_snd_1548_);
v___x_1556_ = lean_box(0);
v_isShared_1557_ = v_isSharedCheck_1592_;
goto v_resetjp_1555_;
}
v_resetjp_1555_:
{
lean_object* v___f_1558_; lean_object* v_p_1559_; uint8_t v___x_1560_; lean_object* v___x_1561_; lean_object* v_q_1562_; lean_object* v_00_u03b2_1563_; lean_object* v___y_1564_; uint8_t v___y_1565_; 
lean_inc_n(v_fst_1553_, 3);
v___f_1558_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_simpForall___lam__0___boxed), 10, 1);
lean_closure_set(v___f_1558_, 0, v_fst_1553_);
lean_inc_ref(v_pRaw_1542_);
lean_inc_ref_n(v_binderType_1521_, 4);
lean_inc_n(v_binderName_1520_, 3);
v_p_1559_ = l_Lean_mkLambda(v_binderName_1520_, v_binderInfo_1523_, v_binderType_1521_, v_pRaw_1542_);
v___x_1560_ = 0;
lean_inc(v_snd_1554_);
lean_inc(v_fst_1549_);
v___x_1561_ = l_Lean_mkLambda(v_fst_1549_, v___x_1560_, v_fst_1553_, v_snd_1554_);
v_q_1562_ = l_Lean_mkLambda(v_binderName_1520_, v_binderInfo_1523_, v_binderType_1521_, v___x_1561_);
v_00_u03b2_1563_ = l_Lean_mkLambda(v_binderName_1520_, v_binderInfo_1523_, v_binderType_1521_, v_fst_1553_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_binderType_1521_, v___y_1528_, v___y_1529_, v___y_1530_, v___y_1531_);
v___y_1564_ = _res.v0;
v___y_1565_ = _res.v1;
}
if (v___y_1565_ == 0)
{
lean_object* v___y_1566_; uint8_t v___y_1567_; 
lean_inc_ref(v_binderType_1521_);
lean_inc(v_binderName_1520_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_simpForall_spec__0___redArg(v_binderName_1520_, v_binderType_1521_, v___f_1558_, v___y_1525_, v___y_1526_, v___y_1527_, v___y_1528_, v___y_1529_, v___y_1530_, v___y_1531_);
v___y_1566_ = _res.v0;
v___y_1567_ = _res.v1;
}
if (v___y_1567_ == 0)
{
lean_object* v___x_1568_; lean_object* v___x_1569_; lean_object* v___x_1570_; lean_object* v___x_1571_; lean_object* v___x_1572_; lean_object* v___x_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; lean_object* v___x_1577_; 
v___x_1568_ = lean_unsigned_to_nat(0u);
v___x_1569_ = lean_unsigned_to_nat(1u);
v___x_1570_ = lean_expr_lift_loose_bvars(v_pRaw_1542_, v___x_1568_, v___x_1569_);
lean_dec_ref(v_pRaw_1542_);
v___x_1571_ = l_Lean_mkOr(v_snd_1554_, v___x_1570_);
v___x_1572_ = l_Lean_mkForall(v_fst_1549_, v___x_1560_, v_fst_1553_, v___x_1571_);
lean_inc_ref(v_binderType_1521_);
v___x_1573_ = l_Lean_mkForall(v_binderName_1520_, v_binderInfo_1523_, v_binderType_1521_, v___x_1572_);
v___x_1574_ = ((lean_object*)(l_Lean_Meta_Grind_simpForall___closed__4));
v___x_1575_ = lean_box(0);
if (v_isShared_1557_ == 0)
{
lean_ctor_set_tag(v___x_1556_, 1);
lean_ctor_set(v___x_1556_, 1, v___x_1575_);
lean_ctor_set(v___x_1556_, 0, v___y_1566_);
v___x_1577_ = v___x_1556_;
goto v_reusejp_1576_;
}
else
{
lean_object* v_reuseFailAlloc_1589_; 
v_reuseFailAlloc_1589_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1589_, 0, v___y_1566_);
lean_ctor_set(v_reuseFailAlloc_1589_, 1, v___x_1575_);
v___x_1577_ = v_reuseFailAlloc_1589_;
goto v_reusejp_1576_;
}
v_reusejp_1576_:
{
lean_object* v___x_1579_; 
if (v_isShared_1552_ == 0)
{
lean_ctor_set_tag(v___x_1551_, 1);
lean_ctor_set(v___x_1551_, 1, v___x_1577_);
lean_ctor_set(v___x_1551_, 0, v___y_1564_);
v___x_1579_ = v___x_1551_;
goto v_reusejp_1578_;
}
else
{
lean_object* v_reuseFailAlloc_1588_; 
v_reuseFailAlloc_1588_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1588_, 0, v___y_1564_);
lean_ctor_set(v_reuseFailAlloc_1588_, 1, v___x_1577_);
v___x_1579_ = v_reuseFailAlloc_1588_;
goto v_reusejp_1578_;
}
v_reusejp_1578_:
{
lean_object* v___x_1580_; lean_object* v___x_1581_; lean_object* v___x_1583_; 
v___x_1580_ = l_Lean_mkConst(v___x_1574_, v___x_1579_);
v___x_1581_ = l_Lean_mkApp4(v___x_1580_, v_binderType_1521_, v_00_u03b2_1563_, v_p_1559_, v_q_1562_);
if (v_isShared_1547_ == 0)
{
lean_ctor_set(v___x_1546_, 0, v___x_1581_);
v___x_1583_ = v___x_1546_;
goto v_reusejp_1582_;
}
else
{
lean_object* v_reuseFailAlloc_1587_; 
v_reuseFailAlloc_1587_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1587_, 0, v___x_1581_);
v___x_1583_ = v_reuseFailAlloc_1587_;
goto v_reusejp_1582_;
}
v_reusejp_1582_:
{
lean_object* v___x_1584_; lean_object* v___x_1585_; uint8_t v_tag_1586_; 
v___x_1584_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1584_, 0, v___x_1573_);
lean_ctor_set(v___x_1584_, 1, v___x_1583_);
lean_ctor_set_uint8(v___x_1584_, sizeof(void*)*2, v___x_1532_);
v___x_1585_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1585_, 0, v___x_1584_);
v_tag_1586_ = 0;
struct lean_results_1 _res = {v___x_1585_, v_tag_1586_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1590_; 
lean_dec(v___y_1564_);
lean_dec_ref(v_00_u03b2_1563_);
lean_dec_ref(v_q_1562_);
lean_dec_ref(v_p_1559_);
lean_del_object(v___x_1556_);
lean_dec(v_snd_1554_);
lean_dec(v_fst_1553_);
lean_del_object(v___x_1551_);
lean_dec(v_fst_1549_);
lean_del_object(v___x_1546_);
lean_dec_ref(v_pRaw_1542_);
lean_dec_ref(v_binderType_1521_);
lean_dec(v_binderName_1520_);
v_tag_1590_ = 1;
struct lean_results_1 _res = {v___y_1566_, v_tag_1590_};
return _res;
}
}
else
{
uint8_t v_tag_1591_; 
lean_dec_ref(v_00_u03b2_1563_);
lean_dec_ref(v_q_1562_);
lean_dec_ref(v_p_1559_);
lean_dec_ref(v___f_1558_);
lean_del_object(v___x_1556_);
lean_dec(v_snd_1554_);
lean_dec(v_fst_1553_);
lean_del_object(v___x_1551_);
lean_dec(v_fst_1549_);
lean_del_object(v___x_1546_);
lean_dec_ref(v_pRaw_1542_);
lean_dec_ref(v_binderType_1521_);
lean_dec(v_binderName_1520_);
v_tag_1591_ = 1;
struct lean_results_1 _res = {v___y_1564_, v_tag_1591_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_1595_; 
lean_dec(v___x_1543_);
v___x_1595_ = l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_isForallOrNot_x3f(v_pRaw_1542_);
lean_dec_ref(v_pRaw_1542_);
if (lean_obj_tag(v___x_1595_) == 1)
{
lean_object* v_val_1596_; lean_object* v___x_1598_; uint8_t v_isShared_1599_; uint8_t v_isSharedCheck_1646_; 
lean_inc_ref(v_binderType_1521_);
lean_inc(v_binderName_1520_);
lean_dec_ref_known(v_e_1484_, 3);
v_val_1596_ = lean_ctor_get(v___x_1595_, 0);
v_isSharedCheck_1646_ = !lean_is_exclusive(v___x_1595_);
if (v_isSharedCheck_1646_ == 0)
{
v___x_1598_ = v___x_1595_;
v_isShared_1599_ = v_isSharedCheck_1646_;
goto v_resetjp_1597_;
}
else
{
lean_inc(v_val_1596_);
lean_dec(v___x_1595_);
v___x_1598_ = lean_box(0);
v_isShared_1599_ = v_isSharedCheck_1646_;
goto v_resetjp_1597_;
}
v_resetjp_1597_:
{
lean_object* v_snd_1600_; lean_object* v_fst_1601_; lean_object* v___x_1603_; uint8_t v_isShared_1604_; uint8_t v_isSharedCheck_1645_; 
v_snd_1600_ = lean_ctor_get(v_val_1596_, 1);
v_fst_1601_ = lean_ctor_get(v_val_1596_, 0);
v_isSharedCheck_1645_ = !lean_is_exclusive(v_val_1596_);
if (v_isSharedCheck_1645_ == 0)
{
v___x_1603_ = v_val_1596_;
v_isShared_1604_ = v_isSharedCheck_1645_;
goto v_resetjp_1602_;
}
else
{
lean_inc(v_snd_1600_);
lean_inc(v_fst_1601_);
lean_dec(v_val_1596_);
v___x_1603_ = lean_box(0);
v_isShared_1604_ = v_isSharedCheck_1645_;
goto v_resetjp_1602_;
}
v_resetjp_1602_:
{
lean_object* v_fst_1605_; lean_object* v_snd_1606_; lean_object* v___x_1608_; uint8_t v_isShared_1609_; uint8_t v_isSharedCheck_1644_; 
v_fst_1605_ = lean_ctor_get(v_snd_1600_, 0);
v_snd_1606_ = lean_ctor_get(v_snd_1600_, 1);
v_isSharedCheck_1644_ = !lean_is_exclusive(v_snd_1600_);
if (v_isSharedCheck_1644_ == 0)
{
v___x_1608_ = v_snd_1600_;
v_isShared_1609_ = v_isSharedCheck_1644_;
goto v_resetjp_1607_;
}
else
{
lean_inc(v_snd_1606_);
lean_inc(v_fst_1605_);
lean_dec(v_snd_1600_);
v___x_1608_ = lean_box(0);
v_isShared_1609_ = v_isSharedCheck_1644_;
goto v_resetjp_1607_;
}
v_resetjp_1607_:
{
lean_object* v___f_1610_; lean_object* v_p_1611_; uint8_t v___x_1612_; lean_object* v___x_1613_; lean_object* v_q_1614_; lean_object* v_00_u03b2_1615_; lean_object* v___y_1616_; uint8_t v___y_1617_; 
lean_inc_n(v_fst_1605_, 3);
v___f_1610_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_simpForall___lam__0___boxed), 10, 1);
lean_closure_set(v___f_1610_, 0, v_fst_1605_);
lean_inc_ref(v_pRaw_1541_);
lean_inc_ref_n(v_binderType_1521_, 4);
lean_inc_n(v_binderName_1520_, 3);
v_p_1611_ = l_Lean_mkLambda(v_binderName_1520_, v_binderInfo_1523_, v_binderType_1521_, v_pRaw_1541_);
v___x_1612_ = 0;
lean_inc(v_snd_1606_);
lean_inc(v_fst_1601_);
v___x_1613_ = l_Lean_mkLambda(v_fst_1601_, v___x_1612_, v_fst_1605_, v_snd_1606_);
v_q_1614_ = l_Lean_mkLambda(v_binderName_1520_, v_binderInfo_1523_, v_binderType_1521_, v___x_1613_);
v_00_u03b2_1615_ = l_Lean_mkLambda(v_binderName_1520_, v_binderInfo_1523_, v_binderType_1521_, v_fst_1605_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_binderType_1521_, v___y_1528_, v___y_1529_, v___y_1530_, v___y_1531_);
v___y_1616_ = _res.v0;
v___y_1617_ = _res.v1;
}
if (v___y_1617_ == 0)
{
lean_object* v___y_1618_; uint8_t v___y_1619_; 
lean_inc_ref(v_binderType_1521_);
lean_inc(v_binderName_1520_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_simpForall_spec__0___redArg(v_binderName_1520_, v_binderType_1521_, v___f_1610_, v___y_1525_, v___y_1526_, v___y_1527_, v___y_1528_, v___y_1529_, v___y_1530_, v___y_1531_);
v___y_1618_ = _res.v0;
v___y_1619_ = _res.v1;
}
if (v___y_1619_ == 0)
{
lean_object* v___x_1620_; lean_object* v___x_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; lean_object* v___x_1624_; lean_object* v___x_1625_; lean_object* v___x_1626_; lean_object* v___x_1627_; lean_object* v___x_1629_; 
v___x_1620_ = lean_unsigned_to_nat(0u);
v___x_1621_ = lean_unsigned_to_nat(1u);
v___x_1622_ = lean_expr_lift_loose_bvars(v_pRaw_1541_, v___x_1620_, v___x_1621_);
lean_dec_ref(v_pRaw_1541_);
v___x_1623_ = l_Lean_mkOr(v___x_1622_, v_snd_1606_);
v___x_1624_ = l_Lean_mkForall(v_fst_1601_, v___x_1612_, v_fst_1605_, v___x_1623_);
lean_inc_ref(v_binderType_1521_);
v___x_1625_ = l_Lean_mkForall(v_binderName_1520_, v_binderInfo_1523_, v_binderType_1521_, v___x_1624_);
v___x_1626_ = ((lean_object*)(l_Lean_Meta_Grind_simpForall___closed__6));
v___x_1627_ = lean_box(0);
if (v_isShared_1609_ == 0)
{
lean_ctor_set_tag(v___x_1608_, 1);
lean_ctor_set(v___x_1608_, 1, v___x_1627_);
lean_ctor_set(v___x_1608_, 0, v___y_1618_);
v___x_1629_ = v___x_1608_;
goto v_reusejp_1628_;
}
else
{
lean_object* v_reuseFailAlloc_1641_; 
v_reuseFailAlloc_1641_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1641_, 0, v___y_1618_);
lean_ctor_set(v_reuseFailAlloc_1641_, 1, v___x_1627_);
v___x_1629_ = v_reuseFailAlloc_1641_;
goto v_reusejp_1628_;
}
v_reusejp_1628_:
{
lean_object* v___x_1631_; 
if (v_isShared_1604_ == 0)
{
lean_ctor_set_tag(v___x_1603_, 1);
lean_ctor_set(v___x_1603_, 1, v___x_1629_);
lean_ctor_set(v___x_1603_, 0, v___y_1616_);
v___x_1631_ = v___x_1603_;
goto v_reusejp_1630_;
}
else
{
lean_object* v_reuseFailAlloc_1640_; 
v_reuseFailAlloc_1640_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1640_, 0, v___y_1616_);
lean_ctor_set(v_reuseFailAlloc_1640_, 1, v___x_1629_);
v___x_1631_ = v_reuseFailAlloc_1640_;
goto v_reusejp_1630_;
}
v_reusejp_1630_:
{
lean_object* v___x_1632_; lean_object* v___x_1633_; lean_object* v___x_1635_; 
v___x_1632_ = l_Lean_mkConst(v___x_1626_, v___x_1631_);
v___x_1633_ = l_Lean_mkApp4(v___x_1632_, v_binderType_1521_, v_00_u03b2_1615_, v_p_1611_, v_q_1614_);
if (v_isShared_1599_ == 0)
{
lean_ctor_set(v___x_1598_, 0, v___x_1633_);
v___x_1635_ = v___x_1598_;
goto v_reusejp_1634_;
}
else
{
lean_object* v_reuseFailAlloc_1639_; 
v_reuseFailAlloc_1639_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1639_, 0, v___x_1633_);
v___x_1635_ = v_reuseFailAlloc_1639_;
goto v_reusejp_1634_;
}
v_reusejp_1634_:
{
lean_object* v___x_1636_; lean_object* v___x_1637_; uint8_t v_tag_1638_; 
v___x_1636_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1636_, 0, v___x_1625_);
lean_ctor_set(v___x_1636_, 1, v___x_1635_);
lean_ctor_set_uint8(v___x_1636_, sizeof(void*)*2, v___x_1532_);
v___x_1637_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1637_, 0, v___x_1636_);
v_tag_1638_ = 0;
struct lean_results_1 _res = {v___x_1637_, v_tag_1638_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1642_; 
lean_dec(v___y_1616_);
lean_dec_ref(v_00_u03b2_1615_);
lean_dec_ref(v_q_1614_);
lean_dec_ref(v_p_1611_);
lean_del_object(v___x_1608_);
lean_dec(v_snd_1606_);
lean_dec(v_fst_1605_);
lean_del_object(v___x_1603_);
lean_dec(v_fst_1601_);
lean_del_object(v___x_1598_);
lean_dec_ref(v_pRaw_1541_);
lean_dec_ref(v_binderType_1521_);
lean_dec(v_binderName_1520_);
v_tag_1642_ = 1;
struct lean_results_1 _res = {v___y_1618_, v_tag_1642_};
return _res;
}
}
else
{
uint8_t v_tag_1643_; 
lean_dec_ref(v_00_u03b2_1615_);
lean_dec_ref(v_q_1614_);
lean_dec_ref(v_p_1611_);
lean_dec_ref(v___f_1610_);
lean_del_object(v___x_1608_);
lean_dec(v_snd_1606_);
lean_dec(v_fst_1605_);
lean_del_object(v___x_1603_);
lean_dec(v_fst_1601_);
lean_del_object(v___x_1598_);
lean_dec_ref(v_pRaw_1541_);
lean_dec_ref(v_binderType_1521_);
lean_dec(v_binderName_1520_);
v_tag_1643_ = 1;
struct lean_results_1 _res = {v___y_1616_, v_tag_1643_};
return _res;
}
}
}
}
}
else
{
lean_dec(v___x_1595_);
lean_dec_ref(v_pRaw_1541_);
v___y_1494_ = v___y_1528_;
v___y_1495_ = v___y_1529_;
v___y_1496_ = v___y_1530_;
v___y_1497_ = v___y_1531_;
goto v___jp_1493_;
}
}
}
}
else
{
lean_object* v___x_1647_; uint8_t v_tag_1648_; 
lean_dec_ref(v___x_1537_);
lean_dec_ref(v___x_1536_);
lean_dec_ref_known(v_e_1484_, 3);
v___x_1647_ = ((lean_object*)(l_Lean_Meta_Grind_simpForall___closed__0));
v_tag_1648_ = 0;
struct lean_results_1 _res = {v___x_1647_, v_tag_1648_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_1770_; uint8_t v_tag_1771_; 
lean_dec_ref(v_e_1484_);
v___x_1770_ = ((lean_object*)(l_Lean_Meta_Grind_simpForall___closed__0));
v_tag_1771_ = 0;
struct lean_results_1 _res = {v___x_1770_, v_tag_1771_};
return _res;
}
v___jp_1493_:
{
lean_object* v___y_1498_; uint8_t v___y_1499_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_forallImpAnd_x3f(v_e_1484_, v___y_1494_, v___y_1495_, v___y_1496_, v___y_1497_);
v___y_1498_ = _res.v0;
v___y_1499_ = _res.v1;
}
if (v___y_1499_ == 0)
{
if (lean_obj_tag(v___y_1498_) == 1)
{
lean_object* v_val_1500_; lean_object* v___x_1502_; uint8_t v_isShared_1503_; uint8_t v_isSharedCheck_1516_; 
v_val_1500_ = lean_ctor_get(v___y_1498_, 0);
v_isSharedCheck_1516_ = !lean_is_exclusive(v___y_1498_);
if (v_isSharedCheck_1516_ == 0)
{
v___x_1502_ = v___y_1498_;
v_isShared_1503_ = v_isSharedCheck_1516_;
goto v_resetjp_1501_;
}
else
{
lean_inc(v_val_1500_);
lean_dec(v___y_1498_);
v___x_1502_ = lean_box(0);
v_isShared_1503_ = v_isSharedCheck_1516_;
goto v_resetjp_1501_;
}
v_resetjp_1501_:
{
lean_object* v_snd_1504_; lean_object* v_fst_1505_; lean_object* v_fst_1506_; lean_object* v_snd_1507_; lean_object* v___x_1508_; lean_object* v___x_1510_; 
v_snd_1504_ = lean_ctor_get(v_val_1500_, 1);
lean_inc(v_snd_1504_);
v_fst_1505_ = lean_ctor_get(v_val_1500_, 0);
lean_inc(v_fst_1505_);
lean_dec(v_val_1500_);
v_fst_1506_ = lean_ctor_get(v_snd_1504_, 0);
lean_inc(v_fst_1506_);
v_snd_1507_ = lean_ctor_get(v_snd_1504_, 1);
lean_inc(v_snd_1507_);
lean_dec(v_snd_1504_);
v___x_1508_ = l_Lean_mkAnd(v_fst_1505_, v_fst_1506_);
if (v_isShared_1503_ == 0)
{
lean_ctor_set(v___x_1502_, 0, v_snd_1507_);
v___x_1510_ = v___x_1502_;
goto v_reusejp_1509_;
}
else
{
lean_object* v_reuseFailAlloc_1515_; 
v_reuseFailAlloc_1515_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1515_, 0, v_snd_1507_);
v___x_1510_ = v_reuseFailAlloc_1515_;
goto v_reusejp_1509_;
}
v_reusejp_1509_:
{
uint8_t v___x_1511_; lean_object* v___x_1512_; lean_object* v___x_1513_; uint8_t v_tag_1514_; 
v___x_1511_ = 1;
v___x_1512_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1512_, 0, v___x_1508_);
lean_ctor_set(v___x_1512_, 1, v___x_1510_);
lean_ctor_set_uint8(v___x_1512_, sizeof(void*)*2, v___x_1511_);
v___x_1513_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1513_, 0, v___x_1512_);
v_tag_1514_ = 0;
struct lean_results_1 _res = {v___x_1513_, v_tag_1514_};
return _res;
}
}
}
else
{
lean_object* v___x_1517_; uint8_t v_tag_1518_; 
lean_dec(v___y_1498_);
v___x_1517_ = ((lean_object*)(l_Lean_Meta_Grind_simpForall___closed__0));
v_tag_1518_ = 0;
struct lean_results_1 _res = {v___x_1517_, v_tag_1518_};
return _res;
}
}
else
{
uint8_t v_tag_1519_; 
v_tag_1519_ = 1;
struct lean_results_1 _res = {v___y_1498_, v_tag_1519_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_simpForall___boxed(lean_object* v_e_1772_, lean_object* v_a_1773_, lean_object* v_a_1774_, lean_object* v_a_1775_, lean_object* v_a_1776_, lean_object* v_a_1777_, lean_object* v_a_1778_, lean_object* v_a_1779_, lean_object* v_a_1780_){
_start:
{
lean_object* v_res_1781_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_simpForall(v_e_1772_, v_a_1773_, v_a_1774_, v_a_1775_, v_a_1776_, v_a_1777_, v_a_1778_, v_a_1779_);
v_res_1781_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1781_, 0, _res.v0);
}
lean_dec(v_a_1779_);
lean_dec_ref(v_a_1778_);
lean_dec(v_a_1777_);
lean_dec_ref(v_a_1776_);
lean_dec(v_a_1775_);
lean_dec_ref(v_a_1774_);
lean_dec(v_a_1773_);
return v_res_1781_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_simpForall_spec__0_spec__0(lean_object* v_00_u03b1_1782_, lean_object* v_name_1783_, uint8_t v_bi_1784_, lean_object* v_type_1785_, lean_object* v_k_1786_, uint8_t v_kind_1787_, lean_object* v___y_1788_, lean_object* v___y_1789_, lean_object* v___y_1790_, lean_object* v___y_1791_, lean_object* v___y_1792_, lean_object* v___y_1793_, lean_object* v___y_1794_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_simpForall_spec__0_spec__0___redArg(v_name_1783_, v_bi_1784_, v_type_1785_, v_k_1786_, v_kind_1787_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_, v___y_1792_, v___y_1793_, v___y_1794_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_simpForall_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1798_, lean_object* v_name_1799_, lean_object* v_bi_1800_, lean_object* v_type_1801_, lean_object* v_k_1802_, lean_object* v_kind_1803_, lean_object* v___y_1804_, lean_object* v___y_1805_, lean_object* v___y_1806_, lean_object* v___y_1807_, lean_object* v___y_1808_, lean_object* v___y_1809_, lean_object* v___y_1810_, lean_object* v___y_1811_){
_start:
{
uint8_t v_bi_boxed_1812_; uint8_t v_kind_boxed_1813_; lean_object* v_res_1814_; 
v_bi_boxed_1812_ = lean_unbox(v_bi_1800_);
v_kind_boxed_1813_ = lean_unbox(v_kind_1803_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_simpForall_spec__0_spec__0(v_00_u03b1_1798_, v_name_1799_, v_bi_boxed_1812_, v_type_1801_, v_k_1802_, v_kind_boxed_1813_, v___y_1804_, v___y_1805_, v___y_1806_, v___y_1807_, v___y_1808_, v___y_1809_, v___y_1810_);
v_res_1814_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1814_, 0, _res.v0);
}
lean_dec(v___y_1810_);
lean_dec_ref(v___y_1809_);
lean_dec(v___y_1808_);
lean_dec_ref(v___y_1807_);
lean_dec(v___y_1806_);
lean_dec_ref(v___y_1805_);
lean_dec(v___y_1804_);
return v_res_1814_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_simpForall_spec__0(lean_object* v_00_u03b1_1815_, lean_object* v_name_1816_, lean_object* v_type_1817_, lean_object* v_k_1818_, lean_object* v___y_1819_, lean_object* v___y_1820_, lean_object* v___y_1821_, lean_object* v___y_1822_, lean_object* v___y_1823_, lean_object* v___y_1824_, lean_object* v___y_1825_){
_start:
{
return l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_simpForall_spec__0___redArg(v_name_1816_, v_type_1817_, v_k_1818_, v___y_1819_, v___y_1820_, v___y_1821_, v___y_1822_, v___y_1823_, v___y_1824_, v___y_1825_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_simpForall_spec__0___boxed(lean_object* v_00_u03b1_1829_, lean_object* v_name_1830_, lean_object* v_type_1831_, lean_object* v_k_1832_, lean_object* v___y_1833_, lean_object* v___y_1834_, lean_object* v___y_1835_, lean_object* v___y_1836_, lean_object* v___y_1837_, lean_object* v___y_1838_, lean_object* v___y_1839_, lean_object* v___y_1840_){
_start:
{
lean_object* v_res_1841_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_simpForall_spec__0(v_00_u03b1_1829_, v_name_1830_, v_type_1831_, v_k_1832_, v___y_1833_, v___y_1834_, v___y_1835_, v___y_1836_, v___y_1837_, v___y_1838_, v___y_1839_);
v_res_1841_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1841_, 0, _res.v0);
}
lean_dec(v___y_1839_);
lean_dec_ref(v___y_1838_);
lean_dec(v___y_1837_);
lean_dec_ref(v___y_1836_);
lean_dec(v___y_1835_);
lean_dec_ref(v___y_1834_);
lean_dec(v___y_1833_);
return v_res_1841_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpForall_declare__35_00___x40_Lean_Meta_Tactic_Grind_ForallProp_200448206____hygCtx___hyg_12_(){
_start:
{
lean_object* v___x_1856_; lean_object* v___x_1857_; lean_object* v___x_1858_; 
v___x_1856_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpForall_declare__35___closed__2_00___x40_Lean_Meta_Tactic_Grind_ForallProp_200448206____hygCtx___hyg_12_));
v___x_1857_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpForall_declare__35___closed__3_00___x40_Lean_Meta_Tactic_Grind_ForallProp_200448206____hygCtx___hyg_12_));
v___x_1858_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_simpForall___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinSimproc(v___x_1856_, v___x_1857_, v___x_1858_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpForall_declare__35_00___x40_Lean_Meta_Tactic_Grind_ForallProp_200448206____hygCtx___hyg_12____boxed(lean_object* v_a_1861_){
_start:
{
lean_object* v_res_1862_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpForall_declare__35_00___x40_Lean_Meta_Tactic_Grind_ForallProp_200448206____hygCtx___hyg_12_();
v_res_1862_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1862_, 0, _res.v0);
}
return v_res_1862_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_simpExists___redArg___closed__6(void){
_start:
{
lean_object* v___x_1876_; lean_object* v___x_1877_; lean_object* v___x_1878_; 
v___x_1876_ = lean_box(0);
v___x_1877_ = ((lean_object*)(l_Lean_Meta_Grind_simpExists___redArg___closed__5));
v___x_1878_ = l_Lean_mkConst(v___x_1877_, v___x_1876_);
return v___x_1878_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_simpExists___redArg(lean_object* v_e_1897_, lean_object* v_a_1898_, lean_object* v_a_1899_, lean_object* v_a_1900_, lean_object* v_a_1901_){
_start:
{
lean_object* v___x_1909_; uint8_t v___x_1910_; 
v___x_1909_ = l_Lean_Expr_cleanupAnnotations(v_e_1897_);
v___x_1910_ = l_Lean_Expr_isApp(v___x_1909_);
if (v___x_1910_ == 0)
{
lean_dec_ref(v___x_1909_);
goto v___jp_1906_;
}
else
{
lean_object* v___x_1911_; uint8_t v___x_1912_; 
v___x_1911_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1909_);
v___x_1912_ = l_Lean_Expr_isApp(v___x_1911_);
if (v___x_1912_ == 0)
{
lean_dec_ref(v___x_1911_);
lean_dec_ref(v___x_1909_);
goto v___jp_1906_;
}
else
{
lean_object* v___x_1913_; lean_object* v___x_1914_; uint8_t v___x_1915_; 
v___x_1913_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1911_);
v___x_1914_ = ((lean_object*)(l_Lean_Meta_Grind_propagateForallPropDown___closed__6));
v___x_1915_ = l_Lean_Expr_isConstOf(v___x_1913_, v___x_1914_);
if (v___x_1915_ == 0)
{
lean_dec_ref(v___x_1913_);
lean_dec_ref(v___x_1911_);
lean_dec_ref(v___x_1909_);
goto v___jp_1906_;
}
else
{
lean_object* v_arg_1916_; 
v_arg_1916_ = lean_ctor_get(v___x_1909_, 1);
lean_inc_ref(v_arg_1916_);
lean_dec_ref(v___x_1909_);
if (lean_ptr_tag(v_arg_1916_) == 6)
{
lean_object* v_binderName_1917_; lean_object* v_body_1918_; lean_object* v_arg_1919_; lean_object* v___y_1921_; lean_object* v___y_1922_; lean_object* v___y_1923_; lean_object* v___y_1924_; uint8_t v___x_1958_; 
v_binderName_1917_ = lean_ctor_get(v_arg_1916_, 0);
lean_inc(v_binderName_1917_);
v_body_1918_ = lean_ctor_get(v_arg_1916_, 2);
lean_inc_ref(v_body_1918_);
lean_dec_ref_known(v_arg_1916_, 3);
v_arg_1919_ = lean_ctor_get(v___x_1911_, 1);
lean_inc_ref(v_arg_1919_);
lean_dec_ref(v___x_1911_);
v___x_1958_ = l_Lean_Expr_isApp(v_body_1918_);
if (v___x_1958_ == 0)
{
lean_dec(v_binderName_1917_);
v___y_1921_ = v_a_1898_;
v___y_1922_ = v_a_1899_;
v___y_1923_ = v_a_1900_;
v___y_1924_ = v_a_1901_;
goto v___jp_1920_;
}
else
{
lean_object* v___x_1959_; lean_object* v___x_1960_; uint8_t v___x_1961_; 
v___x_1959_ = l_Lean_Expr_getAppNumArgs(v_body_1918_);
v___x_1960_ = lean_unsigned_to_nat(2u);
v___x_1961_ = lean_nat_dec_eq(v___x_1959_, v___x_1960_);
lean_dec(v___x_1959_);
if (v___x_1961_ == 0)
{
lean_dec(v_binderName_1917_);
v___y_1921_ = v_a_1898_;
v___y_1922_ = v_a_1899_;
v___y_1923_ = v_a_1900_;
v___y_1924_ = v_a_1901_;
goto v___jp_1920_;
}
else
{
lean_object* v___x_1962_; lean_object* v___x_1963_; 
v___x_1962_ = l_Lean_Expr_appFn_x21(v_body_1918_);
v___x_1963_ = l_Lean_Expr_appFn_x21(v___x_1962_);
if (lean_ptr_tag(v___x_1963_) == 4)
{
lean_object* v_declName_1964_; lean_object* v___x_1965_; uint8_t v___x_1966_; 
v_declName_1964_ = lean_ctor_get(v___x_1963_, 0);
lean_inc(v_declName_1964_);
lean_dec_ref_known(v___x_1963_, 2);
v___x_1965_ = ((lean_object*)(l_Lean_Meta_Grind_simpForall___closed__2));
v___x_1966_ = lean_name_eq(v_declName_1964_, v___x_1965_);
if (v___x_1966_ == 0)
{
lean_object* v___x_1967_; uint8_t v___x_1968_; 
v___x_1967_ = ((lean_object*)(l_Lean_Meta_Grind_simpExists___redArg___closed__8));
v___x_1968_ = lean_name_eq(v_declName_1964_, v___x_1967_);
lean_dec(v_declName_1964_);
if (v___x_1968_ == 0)
{
lean_dec_ref(v___x_1962_);
lean_dec(v_binderName_1917_);
v___y_1921_ = v_a_1898_;
v___y_1922_ = v_a_1899_;
v___y_1923_ = v_a_1900_;
v___y_1924_ = v_a_1901_;
goto v___jp_1920_;
}
else
{
lean_object* v_b_1969_; lean_object* v_b_1970_; uint8_t v___x_1971_; 
v_b_1969_ = l_Lean_Expr_appArg_x21(v___x_1962_);
lean_dec_ref(v___x_1962_);
v_b_1970_ = l_Lean_Expr_appArg_x21(v_body_1918_);
v___x_1971_ = l_Lean_Expr_hasLooseBVars(v_b_1969_);
if (v___x_1971_ == 0)
{
uint8_t v___x_1972_; lean_object* v_p_1973_; lean_object* v___x_1974_; lean_object* v_expr_1975_; lean_object* v_u_1976_; lean_object* v___x_1977_; lean_object* v___x_1978_; lean_object* v___x_1979_; lean_object* v___x_1980_; lean_object* v___x_1981_; lean_object* v___x_1982_; uint8_t v_tag_1983_; 
lean_dec_ref(v_body_1918_);
v___x_1972_ = 0;
lean_inc_ref_n(v_arg_1919_, 2);
v_p_1973_ = l_Lean_mkLambda(v_binderName_1917_, v___x_1972_, v_arg_1919_, v_b_1970_);
lean_inc_ref(v_p_1973_);
lean_inc_ref(v___x_1913_);
v___x_1974_ = l_Lean_mkAppB(v___x_1913_, v_arg_1919_, v_p_1973_);
lean_inc_ref(v_b_1969_);
v_expr_1975_ = l_Lean_mkAnd(v_b_1969_, v___x_1974_);
v_u_1976_ = l_Lean_Expr_constLevels_x21(v___x_1913_);
lean_dec_ref(v___x_1913_);
v___x_1977_ = ((lean_object*)(l_Lean_Meta_Grind_simpExists___redArg___closed__10));
v___x_1978_ = l_Lean_mkConst(v___x_1977_, v_u_1976_);
v___x_1979_ = l_Lean_mkApp3(v___x_1978_, v_arg_1919_, v_p_1973_, v_b_1969_);
v___x_1980_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1980_, 0, v___x_1979_);
v___x_1981_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1981_, 0, v_expr_1975_);
lean_ctor_set(v___x_1981_, 1, v___x_1980_);
lean_ctor_set_uint8(v___x_1981_, sizeof(void*)*2, v___x_1915_);
v___x_1982_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1982_, 0, v___x_1981_);
v_tag_1983_ = 0;
struct lean_results_1 _res = {v___x_1982_, v_tag_1983_};
return _res;
}
else
{
uint8_t v___x_1984_; 
v___x_1984_ = l_Lean_Expr_hasLooseBVars(v_b_1970_);
if (v___x_1984_ == 0)
{
uint8_t v___x_1985_; lean_object* v_p_1986_; lean_object* v___x_1987_; lean_object* v_expr_1988_; lean_object* v_u_1989_; lean_object* v___x_1990_; lean_object* v___x_1991_; lean_object* v___x_1992_; lean_object* v___x_1993_; lean_object* v___x_1994_; lean_object* v___x_1995_; uint8_t v_tag_1996_; 
lean_dec_ref(v_body_1918_);
v___x_1985_ = 0;
lean_inc_ref_n(v_arg_1919_, 2);
v_p_1986_ = l_Lean_mkLambda(v_binderName_1917_, v___x_1985_, v_arg_1919_, v_b_1969_);
lean_inc_ref(v_p_1986_);
lean_inc_ref(v___x_1913_);
v___x_1987_ = l_Lean_mkAppB(v___x_1913_, v_arg_1919_, v_p_1986_);
lean_inc_ref(v_b_1970_);
v_expr_1988_ = l_Lean_mkAnd(v___x_1987_, v_b_1970_);
v_u_1989_ = l_Lean_Expr_constLevels_x21(v___x_1913_);
lean_dec_ref(v___x_1913_);
v___x_1990_ = ((lean_object*)(l_Lean_Meta_Grind_simpExists___redArg___closed__12));
v___x_1991_ = l_Lean_mkConst(v___x_1990_, v_u_1989_);
v___x_1992_ = l_Lean_mkApp3(v___x_1991_, v_arg_1919_, v_p_1986_, v_b_1970_);
v___x_1993_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1993_, 0, v___x_1992_);
v___x_1994_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1994_, 0, v_expr_1988_);
lean_ctor_set(v___x_1994_, 1, v___x_1993_);
lean_ctor_set_uint8(v___x_1994_, sizeof(void*)*2, v___x_1915_);
v___x_1995_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1995_, 0, v___x_1994_);
v_tag_1996_ = 0;
struct lean_results_1 _res = {v___x_1995_, v_tag_1996_};
return _res;
}
else
{
lean_dec_ref(v_b_1970_);
lean_dec_ref(v_b_1969_);
lean_dec(v_binderName_1917_);
v___y_1921_ = v_a_1898_;
v___y_1922_ = v_a_1899_;
v___y_1923_ = v_a_1900_;
v___y_1924_ = v_a_1901_;
goto v___jp_1920_;
}
}
}
}
else
{
lean_object* v_pRaw_1997_; lean_object* v_qRaw_1998_; uint8_t v___x_1999_; lean_object* v_p_2000_; lean_object* v_q_2001_; lean_object* v_u_2002_; lean_object* v___x_2003_; lean_object* v___x_2004_; lean_object* v_expr_2005_; lean_object* v___x_2006_; lean_object* v___x_2007_; lean_object* v___x_2008_; lean_object* v___x_2009_; lean_object* v___x_2010_; lean_object* v___x_2011_; uint8_t v_tag_2012_; 
lean_dec(v_declName_1964_);
v_pRaw_1997_ = l_Lean_Expr_appArg_x21(v___x_1962_);
lean_dec_ref(v___x_1962_);
v_qRaw_1998_ = l_Lean_Expr_appArg_x21(v_body_1918_);
lean_dec_ref(v_body_1918_);
v___x_1999_ = 0;
lean_inc_ref_n(v_arg_1919_, 4);
lean_inc(v_binderName_1917_);
v_p_2000_ = l_Lean_mkLambda(v_binderName_1917_, v___x_1999_, v_arg_1919_, v_pRaw_1997_);
v_q_2001_ = l_Lean_mkLambda(v_binderName_1917_, v___x_1999_, v_arg_1919_, v_qRaw_1998_);
v_u_2002_ = l_Lean_Expr_constLevels_x21(v___x_1913_);
lean_inc_ref(v_p_2000_);
lean_inc_ref(v___x_1913_);
v___x_2003_ = l_Lean_mkAppB(v___x_1913_, v_arg_1919_, v_p_2000_);
lean_inc_ref(v_q_2001_);
v___x_2004_ = l_Lean_mkAppB(v___x_1913_, v_arg_1919_, v_q_2001_);
v_expr_2005_ = l_Lean_mkOr(v___x_2003_, v___x_2004_);
v___x_2006_ = ((lean_object*)(l_Lean_Meta_Grind_simpExists___redArg___closed__14));
v___x_2007_ = l_Lean_mkConst(v___x_2006_, v_u_2002_);
v___x_2008_ = l_Lean_mkApp3(v___x_2007_, v_arg_1919_, v_p_2000_, v_q_2001_);
v___x_2009_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2009_, 0, v___x_2008_);
v___x_2010_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_2010_, 0, v_expr_2005_);
lean_ctor_set(v___x_2010_, 1, v___x_2009_);
lean_ctor_set_uint8(v___x_2010_, sizeof(void*)*2, v___x_1915_);
v___x_2011_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2011_, 0, v___x_2010_);
v_tag_2012_ = 0;
struct lean_results_1 _res = {v___x_2011_, v_tag_2012_};
return _res;
}
}
else
{
lean_object* v___x_2013_; uint8_t v_tag_2014_; 
lean_dec_ref(v___x_1963_);
lean_dec_ref(v___x_1962_);
lean_dec_ref(v_arg_1919_);
lean_dec_ref(v_body_1918_);
lean_dec(v_binderName_1917_);
lean_dec_ref(v___x_1913_);
v___x_2013_ = ((lean_object*)(l_Lean_Meta_Grind_simpForall___closed__0));
v_tag_2014_ = 0;
struct lean_results_1 _res = {v___x_2013_, v_tag_2014_};
return _res;
}
}
}
v___jp_1920_:
{
uint8_t v___x_1925_; 
v___x_1925_ = l_Lean_Expr_hasLooseBVars(v_body_1918_);
if (v___x_1925_ == 0)
{
lean_object* v___y_1926_; uint8_t v___y_1927_; 
lean_inc_ref(v_arg_1919_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_arg_1919_, v___y_1921_, v___y_1922_, v___y_1923_, v___y_1924_);
v___y_1926_ = _res.v0;
v___y_1927_ = _res.v1;
}
if (v___y_1927_ == 0)
{
uint8_t v___x_1928_; 
v___x_1928_ = lean_unbox(v___y_1926_);
lean_dec(v___y_1926_);
if (v___x_1928_ == 0)
{
lean_object* v___x_1929_; lean_object* v___x_1930_; lean_object* v___x_1931_; lean_object* v___x_1932_; lean_object* v___y_1933_; uint8_t v___y_1934_; 
v___x_1929_ = l_Lean_Expr_constLevels_x21(v___x_1913_);
lean_dec_ref(v___x_1913_);
v___x_1930_ = ((lean_object*)(l_Lean_Meta_Grind_simpExists___redArg___closed__1));
lean_inc(v___x_1929_);
v___x_1931_ = l_Lean_mkConst(v___x_1930_, v___x_1929_);
lean_inc_ref(v_arg_1919_);
v___x_1932_ = l_Lean_Expr_app___override(v___x_1931_, v_arg_1919_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstanceMeta_x3f(v___x_1932_, v___y_1921_, v___y_1922_, v___y_1923_, v___y_1924_);
v___y_1933_ = _res.v0;
v___y_1934_ = _res.v1;
}
if (v___y_1934_ == 0)
{
if (lean_obj_tag(v___y_1933_) == 1)
{
lean_object* v_val_1935_; lean_object* v___x_1937_; uint8_t v_isShared_1938_; uint8_t v_isSharedCheck_1948_; 
v_val_1935_ = lean_ctor_get(v___y_1933_, 0);
v_isSharedCheck_1948_ = !lean_is_exclusive(v___y_1933_);
if (v_isSharedCheck_1948_ == 0)
{
v___x_1937_ = v___y_1933_;
v_isShared_1938_ = v_isSharedCheck_1948_;
goto v_resetjp_1936_;
}
else
{
lean_inc(v_val_1935_);
lean_dec(v___y_1933_);
v___x_1937_ = lean_box(0);
v_isShared_1938_ = v_isSharedCheck_1948_;
goto v_resetjp_1936_;
}
v_resetjp_1936_:
{
lean_object* v___x_1939_; lean_object* v___x_1940_; lean_object* v___x_1941_; lean_object* v___x_1943_; 
v___x_1939_ = ((lean_object*)(l_Lean_Meta_Grind_simpExists___redArg___closed__3));
v___x_1940_ = l_Lean_mkConst(v___x_1939_, v___x_1929_);
lean_inc_ref(v_body_1918_);
v___x_1941_ = l_Lean_mkApp3(v___x_1940_, v_arg_1919_, v_val_1935_, v_body_1918_);
if (v_isShared_1938_ == 0)
{
lean_ctor_set(v___x_1937_, 0, v___x_1941_);
v___x_1943_ = v___x_1937_;
goto v_reusejp_1942_;
}
else
{
lean_object* v_reuseFailAlloc_1947_; 
v_reuseFailAlloc_1947_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1947_, 0, v___x_1941_);
v___x_1943_ = v_reuseFailAlloc_1947_;
goto v_reusejp_1942_;
}
v_reusejp_1942_:
{
lean_object* v___x_1944_; lean_object* v___x_1945_; uint8_t v_tag_1946_; 
v___x_1944_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1944_, 0, v_body_1918_);
lean_ctor_set(v___x_1944_, 1, v___x_1943_);
lean_ctor_set_uint8(v___x_1944_, sizeof(void*)*2, v___x_1915_);
v___x_1945_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1945_, 0, v___x_1944_);
v_tag_1946_ = 0;
struct lean_results_1 _res = {v___x_1945_, v_tag_1946_};
return _res;
}
}
}
else
{
lean_dec(v___y_1933_);
lean_dec(v___x_1929_);
lean_dec_ref(v_arg_1919_);
lean_dec_ref(v_body_1918_);
goto v___jp_1903_;
}
}
else
{
uint8_t v_tag_1949_; 
lean_dec(v___x_1929_);
lean_dec_ref(v_arg_1919_);
lean_dec_ref(v_body_1918_);
v_tag_1949_ = 1;
struct lean_results_1 _res = {v___y_1933_, v_tag_1949_};
return _res;
}
}
else
{
lean_object* v___x_1950_; lean_object* v___x_1951_; lean_object* v___x_1952_; lean_object* v___x_1953_; lean_object* v___x_1954_; lean_object* v___x_1955_; uint8_t v_tag_1956_; 
lean_dec_ref(v___x_1913_);
lean_inc_ref(v_body_1918_);
lean_inc_ref(v_arg_1919_);
v___x_1950_ = l_Lean_mkAnd(v_arg_1919_, v_body_1918_);
v___x_1951_ = lean_obj_once(&l_Lean_Meta_Grind_simpExists___redArg___closed__6, &l_Lean_Meta_Grind_simpExists___redArg___closed__6_once, _init_l_Lean_Meta_Grind_simpExists___redArg___closed__6);
v___x_1952_ = l_Lean_mkAppB(v___x_1951_, v_arg_1919_, v_body_1918_);
v___x_1953_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1953_, 0, v___x_1952_);
v___x_1954_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1954_, 0, v___x_1950_);
lean_ctor_set(v___x_1954_, 1, v___x_1953_);
lean_ctor_set_uint8(v___x_1954_, sizeof(void*)*2, v___x_1915_);
v___x_1955_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1955_, 0, v___x_1954_);
v_tag_1956_ = 0;
struct lean_results_1 _res = {v___x_1955_, v_tag_1956_};
return _res;
}
}
else
{
uint8_t v_tag_1957_; 
lean_dec_ref(v_arg_1919_);
lean_dec_ref(v_body_1918_);
lean_dec_ref(v___x_1913_);
v_tag_1957_ = 1;
struct lean_results_1 _res = {v___y_1926_, v_tag_1957_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_1919_);
lean_dec_ref(v_body_1918_);
lean_dec_ref(v___x_1913_);
goto v___jp_1903_;
}
}
}
else
{
lean_object* v___x_2015_; uint8_t v_tag_2016_; 
lean_dec_ref(v_arg_1916_);
lean_dec_ref(v___x_1913_);
lean_dec_ref(v___x_1911_);
v___x_2015_ = ((lean_object*)(l_Lean_Meta_Grind_simpForall___closed__0));
v_tag_2016_ = 0;
struct lean_results_1 _res = {v___x_2015_, v_tag_2016_};
return _res;
}
}
}
}
v___jp_1903_:
{
lean_object* v___x_1904_; uint8_t v_tag_1905_; 
v___x_1904_ = ((lean_object*)(l_Lean_Meta_Grind_simpForall___closed__0));
v_tag_1905_ = 0;
struct lean_results_1 _res = {v___x_1904_, v_tag_1905_};
return _res;
}
v___jp_1906_:
{
lean_object* v___x_1907_; uint8_t v_tag_1908_; 
v___x_1907_ = ((lean_object*)(l_Lean_Meta_Grind_simpForall___closed__0));
v_tag_1908_ = 0;
struct lean_results_1 _res = {v___x_1907_, v_tag_1908_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_simpExists___redArg___boxed(lean_object* v_e_2017_, lean_object* v_a_2018_, lean_object* v_a_2019_, lean_object* v_a_2020_, lean_object* v_a_2021_, lean_object* v_a_2022_){
_start:
{
lean_object* v_res_2023_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_simpExists___redArg(v_e_2017_, v_a_2018_, v_a_2019_, v_a_2020_, v_a_2021_);
v_res_2023_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2023_, 0, _res.v0);
}
lean_dec(v_a_2021_);
lean_dec_ref(v_a_2020_);
lean_dec(v_a_2019_);
lean_dec_ref(v_a_2018_);
lean_dec_ref(v_e_2017_);
return v_res_2023_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_simpExists(lean_object* v_e_2024_, lean_object* v_a_2025_, lean_object* v_a_2026_, lean_object* v_a_2027_, lean_object* v_a_2028_, lean_object* v_a_2029_, lean_object* v_a_2030_, lean_object* v_a_2031_){
_start:
{
return l_Lean_Meta_Grind_simpExists___redArg(v_e_2024_, v_a_2028_, v_a_2029_, v_a_2030_, v_a_2031_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_simpExists___boxed(lean_object* v_e_2035_, lean_object* v_a_2036_, lean_object* v_a_2037_, lean_object* v_a_2038_, lean_object* v_a_2039_, lean_object* v_a_2040_, lean_object* v_a_2041_, lean_object* v_a_2042_, lean_object* v_a_2043_){
_start:
{
lean_object* v_res_2044_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_simpExists(v_e_2035_, v_a_2036_, v_a_2037_, v_a_2038_, v_a_2039_, v_a_2040_, v_a_2041_, v_a_2042_);
v_res_2044_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2044_, 0, _res.v0);
}
lean_dec(v_a_2042_);
lean_dec_ref(v_a_2041_);
lean_dec(v_a_2040_);
lean_dec_ref(v_a_2039_);
lean_dec(v_a_2038_);
lean_dec_ref(v_a_2037_);
lean_dec(v_a_2036_);
lean_dec_ref(v_e_2035_);
return v_res_2044_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpExists_declare__40_00___x40_Lean_Meta_Tactic_Grind_ForallProp_173604616____hygCtx___hyg_11_(){
_start:
{
lean_object* v___x_2062_; lean_object* v___x_2063_; lean_object* v___x_2064_; 
v___x_2062_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpExists_declare__40___closed__1_00___x40_Lean_Meta_Tactic_Grind_ForallProp_173604616____hygCtx___hyg_11_));
v___x_2063_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpExists_declare__40___closed__3_00___x40_Lean_Meta_Tactic_Grind_ForallProp_173604616____hygCtx___hyg_11_));
v___x_2064_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_simpExists___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinSimproc(v___x_2062_, v___x_2063_, v___x_2064_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpExists_declare__40_00___x40_Lean_Meta_Tactic_Grind_ForallProp_173604616____hygCtx___hyg_11____boxed(lean_object* v_a_2067_){
_start:
{
lean_object* v_res_2068_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpExists_declare__40_00___x40_Lean_Meta_Tactic_Grind_ForallProp_173604616____hygCtx___hyg_11_();
v_res_2068_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2068_, 0, _res.v0);
}
return v_res_2068_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_addForallSimproc(lean_object* v_s_2069_, lean_object* v_a_2070_, lean_object* v_a_2071_){
_start:
{
lean_object* v___x_2073_; uint8_t v___x_2074_; lean_object* v___y_2075_; uint8_t v___y_2076_; 
v___x_2073_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpForall_declare__35___closed__2_00___x40_Lean_Meta_Tactic_Grind_ForallProp_200448206____hygCtx___hyg_12_));
v___x_2074_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Simprocs_add(v_s_2069_, v___x_2073_, v___x_2074_, v_a_2070_, v_a_2071_);
v___y_2075_ = _res.v0;
v___y_2076_ = _res.v1;
}
if (v___y_2076_ == 0)
{
lean_object* v___x_2077_; 
v___x_2077_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpExists_declare__40___closed__1_00___x40_Lean_Meta_Tactic_Grind_ForallProp_173604616____hygCtx___hyg_11_));
return l_Lean_Meta_Simp_Simprocs_add(v___y_2075_, v___x_2077_, v___x_2074_, v_a_2070_, v_a_2071_);
}
else
{
struct lean_results_1 _res = {v___y_2075_, v___y_2076_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_addForallSimproc___boxed(lean_object* v_s_2080_, lean_object* v_a_2081_, lean_object* v_a_2082_, lean_object* v_a_2083_){
_start:
{
lean_object* v_res_2084_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_addForallSimproc(v_s_2080_, v_a_2081_, v_a_2082_);
v_res_2084_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2084_, 0, _res.v0);
}
lean_dec(v_a_2082_);
lean_dec_ref(v_a_2081_);
return v_res_2084_;
}
}
lean_object* runtime_initialize_Init_Grind_Propagator(uint8_t builtin);
lean_object* runtime_initialize_Init_Simproc(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Norm(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_ForallAnd(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Internalize(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Anchor(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_EqResolution(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_SynthInstance(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_PropagatorAttr(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Lemmas(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_ForallProp(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Grind_Propagator(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Simproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Norm(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_ForallAnd(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Internalize(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Anchor(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_EqResolution(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_SynthInstance(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_PropagatorAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_ForallProp_0__Lean_Meta_Grind_propagateExistsDown___regBuiltin_Lean_Meta_Grind_propagateExistsDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_ForallProp_1871237267____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpForall_declare__35_00___x40_Lean_Meta_Tactic_Grind_ForallProp_200448206____hygCtx___hyg_12____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_ForallProp_0____regBuiltin_Lean_Meta_Grind_simpExists_declare__40_00___x40_Lean_Meta_Tactic_Grind_ForallProp_173604616____hygCtx___hyg_11____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_ForallProp(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Grind_Propagator(uint8_t builtin);
lean_object* initialize_Init_Simproc(uint8_t builtin);
lean_object* initialize_Init_Grind_Norm(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_ForallAnd(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Internalize(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Anchor(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_EqResolution(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_SynthInstance(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_PropagatorAttr(uint8_t builtin);
lean_object* initialize_Init_Grind_Lemmas(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_ForallProp(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Grind_Propagator(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Simproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Norm(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_ForallAnd(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Internalize(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Anchor(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_EqResolution(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_SynthInstance(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_PropagatorAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_ForallProp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_ForallProp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_ForallProp(builtin);
}
#ifdef __cplusplus
}
#endif
