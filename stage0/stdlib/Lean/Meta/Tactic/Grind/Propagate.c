// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.Propagate
// Imports: import Init.Grind import Lean.Meta.Tactic.Grind.Simp import Lean.Meta.Tactic.Grind.Ext import Lean.Meta.Tactic.Grind.Diseq public import Lean.Meta.Tactic.Grind.PropagatorAttr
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
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Grind_isEqFalse___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_isEqTrue___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_mkEqTrueProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_pushEqTrue___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_mkEqFalseProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_pushEqCore___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Goal_getENode(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getFalseExpr___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_mkNoConfusion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_grind_mk_heq_proof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkHEqOfEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkHEqTrans(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqOfHEq(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_hasSameType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_grind_mk_eq_proof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqTrans(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isConstructorAppCore_x3f___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
extern lean_object* l_Lean_unknownIdentifierMessageTag;
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
struct lean_results_1 l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_pushEqFalse___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getRootENode___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_registerBuiltinDownwardPropagator(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_isEqBoolFalse___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_isEqBoolTrue___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_isEqv___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_closeGoal(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_mkEqBoolTrueProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_pushEqBoolFalse___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_mkEqBoolFalseProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_pushEqBoolTrue___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_constLevels_x21(lean_object*);
struct lean_results_1 l_Lean_Meta_synthInstance_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_head_x21___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Level_succ___override(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getGeneration___redArg(lean_object*, lean_object*);
lean_object* lean_grind_internalize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getBoolFalseExpr___redArg(lean_object*);
lean_object* l_Lean_mkApp6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getBoolTrueExpr___redArg(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_preprocessLight___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_registerParent___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkCongrFun(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getExtTheorems(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
struct lean_results_1 l_Lean_Meta_Grind_instantiateExtTheorem(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
struct lean_results_1 l_Lean_Meta_Grind_Solvers_propagateDiseqs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOf(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_mkDiseqProofUsing(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkOfEqTrueCore(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getRevArg_x21(lean_object*, lean_object*);
lean_object* l_Lean_mkAppRange(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_mkDiseqProof_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getTrueExpr___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Goal_getRoot(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkEqTrueCore(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_markCaseSplitAsResolved(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkOfEqFalseCore(lean_object*, lean_object*);
lean_object* lean_grind_preprocess(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_Result_getProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateAndUp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "And"};
static const lean_object* l_Lean_Meta_Grind_propagateAndUp___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateAndUp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(49, 220, 212, 156, 122, 214, 55, 135)}};
static const lean_object* l_Lean_Meta_Grind_propagateAndUp___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__1_value;
static const lean_string_object l_Lean_Meta_Grind_propagateAndUp___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Meta_Grind_propagateAndUp___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value;
static const lean_string_object l_Lean_Meta_Grind_propagateAndUp___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Grind"};
static const lean_object* l_Lean_Meta_Grind_propagateAndUp___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value;
static const lean_string_object l_Lean_Meta_Grind_propagateAndUp___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "and_eq_of_eq_false_right"};
static const lean_object* l_Lean_Meta_Grind_propagateAndUp___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateAndUp___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateAndUp___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__5_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateAndUp___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__5_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__4_value),LEAN_SCALAR_PTR_LITERAL(40, 108, 85, 20, 119, 45, 62, 65)}};
static const lean_object* l_Lean_Meta_Grind_propagateAndUp___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__5_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateAndUp___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateAndUp___closed__6;
static const lean_string_object l_Lean_Meta_Grind_propagateAndUp___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "and_eq_of_eq_false_left"};
static const lean_object* l_Lean_Meta_Grind_propagateAndUp___closed__7 = (const lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__7_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateAndUp___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateAndUp___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__8_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateAndUp___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__8_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__7_value),LEAN_SCALAR_PTR_LITERAL(42, 144, 170, 255, 103, 245, 81, 212)}};
static const lean_object* l_Lean_Meta_Grind_propagateAndUp___closed__8 = (const lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__8_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateAndUp___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateAndUp___closed__9;
static const lean_string_object l_Lean_Meta_Grind_propagateAndUp___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "and_eq_of_eq_true_right"};
static const lean_object* l_Lean_Meta_Grind_propagateAndUp___closed__10 = (const lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__10_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateAndUp___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateAndUp___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__11_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateAndUp___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__11_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__10_value),LEAN_SCALAR_PTR_LITERAL(251, 27, 120, 129, 126, 49, 187, 13)}};
static const lean_object* l_Lean_Meta_Grind_propagateAndUp___closed__11 = (const lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__11_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateAndUp___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateAndUp___closed__12;
static const lean_string_object l_Lean_Meta_Grind_propagateAndUp___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "and_eq_of_eq_true_left"};
static const lean_object* l_Lean_Meta_Grind_propagateAndUp___closed__13 = (const lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__13_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateAndUp___closed__14_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateAndUp___closed__14_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__14_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateAndUp___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__14_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__13_value),LEAN_SCALAR_PTR_LITERAL(230, 88, 90, 113, 195, 40, 138, 59)}};
static const lean_object* l_Lean_Meta_Grind_propagateAndUp___closed__14 = (const lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__14_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateAndUp___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateAndUp___closed__15;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateAndUp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateAndUp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateAndUp___regBuiltin_Lean_Meta_Grind_propagateAndUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_2341738659____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateAndUp___regBuiltin_Lean_Meta_Grind_propagateAndUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_2341738659____hygCtx___hyg_9____boxed(lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateAndDown___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "eq_true_of_and_eq_true_left"};
static const lean_object* l_Lean_Meta_Grind_propagateAndDown___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateAndDown___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateAndDown___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateAndDown___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateAndDown___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateAndDown___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateAndDown___closed__1_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateAndDown___closed__0_value),LEAN_SCALAR_PTR_LITERAL(12, 148, 180, 55, 174, 141, 160, 204)}};
static const lean_object* l_Lean_Meta_Grind_propagateAndDown___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateAndDown___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateAndDown___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateAndDown___closed__2;
static const lean_string_object l_Lean_Meta_Grind_propagateAndDown___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "eq_true_of_and_eq_true_right"};
static const lean_object* l_Lean_Meta_Grind_propagateAndDown___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_propagateAndDown___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateAndDown___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateAndDown___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateAndDown___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateAndDown___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateAndDown___closed__4_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateAndDown___closed__3_value),LEAN_SCALAR_PTR_LITERAL(210, 133, 90, 124, 15, 221, 47, 193)}};
static const lean_object* l_Lean_Meta_Grind_propagateAndDown___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_propagateAndDown___closed__4_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateAndDown___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateAndDown___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateAndDown(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateAndDown___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateAndDown___regBuiltin_Lean_Meta_Grind_propagateAndDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_976872719____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateAndDown___regBuiltin_Lean_Meta_Grind_propagateAndDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_976872719____hygCtx___hyg_9____boxed(lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateOrUp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Or"};
static const lean_object* l_Lean_Meta_Grind_propagateOrUp___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateOrUp___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateOrUp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateOrUp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(34, 237, 162, 225, 217, 98, 205, 196)}};
static const lean_object* l_Lean_Meta_Grind_propagateOrUp___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateOrUp___closed__1_value;
static const lean_string_object l_Lean_Meta_Grind_propagateOrUp___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "or_eq_of_eq_true_right"};
static const lean_object* l_Lean_Meta_Grind_propagateOrUp___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_propagateOrUp___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateOrUp___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateOrUp___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateOrUp___closed__3_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateOrUp___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateOrUp___closed__3_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateOrUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(220, 166, 32, 31, 112, 92, 57, 243)}};
static const lean_object* l_Lean_Meta_Grind_propagateOrUp___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_propagateOrUp___closed__3_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateOrUp___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateOrUp___closed__4;
static const lean_string_object l_Lean_Meta_Grind_propagateOrUp___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "or_eq_of_eq_true_left"};
static const lean_object* l_Lean_Meta_Grind_propagateOrUp___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_propagateOrUp___closed__5_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateOrUp___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateOrUp___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateOrUp___closed__6_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateOrUp___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateOrUp___closed__6_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateOrUp___closed__5_value),LEAN_SCALAR_PTR_LITERAL(32, 77, 158, 9, 2, 239, 232, 91)}};
static const lean_object* l_Lean_Meta_Grind_propagateOrUp___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_propagateOrUp___closed__6_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateOrUp___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateOrUp___closed__7;
static const lean_string_object l_Lean_Meta_Grind_propagateOrUp___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "or_eq_of_eq_false_right"};
static const lean_object* l_Lean_Meta_Grind_propagateOrUp___closed__8 = (const lean_object*)&l_Lean_Meta_Grind_propagateOrUp___closed__8_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateOrUp___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateOrUp___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateOrUp___closed__9_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateOrUp___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateOrUp___closed__9_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateOrUp___closed__8_value),LEAN_SCALAR_PTR_LITERAL(249, 16, 179, 228, 207, 170, 243, 86)}};
static const lean_object* l_Lean_Meta_Grind_propagateOrUp___closed__9 = (const lean_object*)&l_Lean_Meta_Grind_propagateOrUp___closed__9_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateOrUp___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateOrUp___closed__10;
static const lean_string_object l_Lean_Meta_Grind_propagateOrUp___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "or_eq_of_eq_false_left"};
static const lean_object* l_Lean_Meta_Grind_propagateOrUp___closed__11 = (const lean_object*)&l_Lean_Meta_Grind_propagateOrUp___closed__11_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateOrUp___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateOrUp___closed__12_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateOrUp___closed__12_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateOrUp___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateOrUp___closed__12_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateOrUp___closed__11_value),LEAN_SCALAR_PTR_LITERAL(36, 196, 166, 85, 112, 30, 44, 207)}};
static const lean_object* l_Lean_Meta_Grind_propagateOrUp___closed__12 = (const lean_object*)&l_Lean_Meta_Grind_propagateOrUp___closed__12_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateOrUp___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateOrUp___closed__13;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateOrUp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateOrUp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateOrUp___regBuiltin_Lean_Meta_Grind_propagateOrUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_3848872352____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateOrUp___regBuiltin_Lean_Meta_Grind_propagateOrUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_3848872352____hygCtx___hyg_9____boxed(lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateOrDown___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "eq_false_of_or_eq_false_left"};
static const lean_object* l_Lean_Meta_Grind_propagateOrDown___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateOrDown___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateOrDown___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateOrDown___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateOrDown___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateOrDown___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateOrDown___closed__1_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateOrDown___closed__0_value),LEAN_SCALAR_PTR_LITERAL(167, 204, 80, 248, 17, 222, 207, 37)}};
static const lean_object* l_Lean_Meta_Grind_propagateOrDown___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateOrDown___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateOrDown___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateOrDown___closed__2;
static const lean_string_object l_Lean_Meta_Grind_propagateOrDown___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "eq_false_of_or_eq_false_right"};
static const lean_object* l_Lean_Meta_Grind_propagateOrDown___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_propagateOrDown___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateOrDown___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateOrDown___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateOrDown___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateOrDown___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateOrDown___closed__4_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateOrDown___closed__3_value),LEAN_SCALAR_PTR_LITERAL(4, 189, 1, 60, 23, 208, 33, 127)}};
static const lean_object* l_Lean_Meta_Grind_propagateOrDown___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_propagateOrDown___closed__4_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateOrDown___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateOrDown___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateOrDown(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateOrDown___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateOrDown___regBuiltin_Lean_Meta_Grind_propagateOrDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_2934405114____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateOrDown___regBuiltin_Lean_Meta_Grind_propagateOrDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_2934405114____hygCtx___hyg_9____boxed(lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateNotUp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Not"};
static const lean_object* l_Lean_Meta_Grind_propagateNotUp___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateNotUp___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateNotUp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateNotUp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(185, 11, 203, 55, 27, 192, 137, 230)}};
static const lean_object* l_Lean_Meta_Grind_propagateNotUp___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateNotUp___closed__1_value;
static const lean_string_object l_Lean_Meta_Grind_propagateNotUp___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "false_of_not_eq_self"};
static const lean_object* l_Lean_Meta_Grind_propagateNotUp___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_propagateNotUp___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateNotUp___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateNotUp___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateNotUp___closed__3_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateNotUp___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateNotUp___closed__3_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateNotUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(251, 254, 86, 23, 186, 196, 13, 177)}};
static const lean_object* l_Lean_Meta_Grind_propagateNotUp___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_propagateNotUp___closed__3_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateNotUp___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateNotUp___closed__4;
static const lean_string_object l_Lean_Meta_Grind_propagateNotUp___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "not_eq_of_eq_true"};
static const lean_object* l_Lean_Meta_Grind_propagateNotUp___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_propagateNotUp___closed__5_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateNotUp___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateNotUp___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateNotUp___closed__6_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateNotUp___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateNotUp___closed__6_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateNotUp___closed__5_value),LEAN_SCALAR_PTR_LITERAL(209, 136, 252, 63, 150, 209, 33, 198)}};
static const lean_object* l_Lean_Meta_Grind_propagateNotUp___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_propagateNotUp___closed__6_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateNotUp___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateNotUp___closed__7;
static const lean_string_object l_Lean_Meta_Grind_propagateNotUp___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "not_eq_of_eq_false"};
static const lean_object* l_Lean_Meta_Grind_propagateNotUp___closed__8 = (const lean_object*)&l_Lean_Meta_Grind_propagateNotUp___closed__8_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateNotUp___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateNotUp___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateNotUp___closed__9_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateNotUp___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateNotUp___closed__9_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateNotUp___closed__8_value),LEAN_SCALAR_PTR_LITERAL(197, 159, 169, 125, 202, 111, 60, 105)}};
static const lean_object* l_Lean_Meta_Grind_propagateNotUp___closed__9 = (const lean_object*)&l_Lean_Meta_Grind_propagateNotUp___closed__9_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateNotUp___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateNotUp___closed__10;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateNotUp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateNotUp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateNotUp___regBuiltin_Lean_Meta_Grind_propagateNotUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_4175663102____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateNotUp___regBuiltin_Lean_Meta_Grind_propagateNotUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_4175663102____hygCtx___hyg_9____boxed(lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateNotDown___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "eq_false_of_not_eq_true"};
static const lean_object* l_Lean_Meta_Grind_propagateNotDown___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateNotDown___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateNotDown___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateNotDown___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateNotDown___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateNotDown___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateNotDown___closed__1_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateNotDown___closed__0_value),LEAN_SCALAR_PTR_LITERAL(23, 178, 136, 115, 199, 101, 23, 5)}};
static const lean_object* l_Lean_Meta_Grind_propagateNotDown___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateNotDown___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateNotDown___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateNotDown___closed__2;
static const lean_string_object l_Lean_Meta_Grind_propagateNotDown___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "eq_true_of_not_eq_false"};
static const lean_object* l_Lean_Meta_Grind_propagateNotDown___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_propagateNotDown___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateNotDown___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateNotDown___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateNotDown___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateNotDown___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateNotDown___closed__4_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateNotDown___closed__3_value),LEAN_SCALAR_PTR_LITERAL(164, 226, 232, 29, 193, 151, 102, 169)}};
static const lean_object* l_Lean_Meta_Grind_propagateNotDown___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_propagateNotDown___closed__4_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateNotDown___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateNotDown___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateNotDown(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateNotDown___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateNotDown___regBuiltin_Lean_Meta_Grind_propagateNotDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_3610191934____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateNotDown___regBuiltin_Lean_Meta_Grind_propagateNotDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_3610191934____hygCtx___hyg_9____boxed(lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateBoolDiseq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Bool"};
static const lean_object* l_Lean_Meta_Grind_propagateBoolDiseq___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateBoolDiseq___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_propagateBoolDiseq___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "eq_false_of_not_eq_true'"};
static const lean_object* l_Lean_Meta_Grind_propagateBoolDiseq___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateBoolDiseq___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolDiseq___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolDiseq___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolDiseq___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolDiseq___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolDiseq___closed__2_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateBoolDiseq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(33, 167, 111, 252, 241, 49, 201, 184)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolDiseq___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolDiseq___closed__2_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_propagateBoolDiseq___closed__1_value),LEAN_SCALAR_PTR_LITERAL(172, 183, 221, 210, 33, 132, 178, 207)}};
static const lean_object* l_Lean_Meta_Grind_propagateBoolDiseq___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_propagateBoolDiseq___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateBoolDiseq___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateBoolDiseq___closed__3;
static const lean_string_object l_Lean_Meta_Grind_propagateBoolDiseq___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "eq_true_of_not_eq_false'"};
static const lean_object* l_Lean_Meta_Grind_propagateBoolDiseq___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_propagateBoolDiseq___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolDiseq___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolDiseq___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolDiseq___closed__5_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolDiseq___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolDiseq___closed__5_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateBoolDiseq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(33, 167, 111, 252, 241, 49, 201, 184)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolDiseq___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolDiseq___closed__5_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_propagateBoolDiseq___closed__4_value),LEAN_SCALAR_PTR_LITERAL(169, 231, 120, 149, 98, 142, 70, 153)}};
static const lean_object* l_Lean_Meta_Grind_propagateBoolDiseq___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_propagateBoolDiseq___closed__5_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateBoolDiseq___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateBoolDiseq___closed__6;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBoolDiseq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBoolDiseq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5_spec__7_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5_spec__7_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__0;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__1;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__2;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__3;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__4;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__5;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__6 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__6_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__7;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__8 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__8_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__9;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__10 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__10_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__11;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__12 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__12_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__13;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__14 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__14_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__15;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__16 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__16_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__17;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__18 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__18_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__19;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__20 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__20_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__21;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__22 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__22_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__23;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__24 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__24_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__25;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__26 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__26_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__27;
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2___redArg___closed__1;
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2___redArg___closed__2 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateEqUp___lam__0(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateEqUp___lam__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_propagateEqUp_spec__0_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_propagateEqUp_spec__0_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_propagateEqUp_spec__0_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_propagateEqUp_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_propagateEqUp_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_propagateEqUp_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1___redArg___lam__0(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1___redArg___lam__0___boxed(lean_object**);
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "h"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1_spec__2___redArg___closed__0 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1_spec__2___redArg___closed__0_value;
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1_spec__2___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1_spec__2___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(176, 181, 207, 77, 197, 87, 68, 121)}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1_spec__2___redArg___closed__1 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1_spec__2___redArg___closed__1_value;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1_spec__2___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "eq_false"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1_spec__2___redArg___closed__2 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1_spec__2___redArg___closed__2_value;
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1_spec__2___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1_spec__2___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(242, 127, 91, 199, 130, 171, 29, 27)}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1_spec__2___redArg___closed__3 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1_spec__2___redArg___closed__3_value;
static lean_once_cell_t l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1_spec__2___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1_spec__2___redArg___closed__4;
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1_spec__2___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1_spec__2___redArg___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1___redArg___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__2___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__2___redArg___boxed(lean_object**);
static const lean_string_object l_Lean_Meta_Grind_propagateEqUp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l_Lean_Meta_Grind_propagateEqUp___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateEqUp___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateEqUp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateEqUp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l_Lean_Meta_Grind_propagateEqUp___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateEqUp___closed__1_value;
static const lean_string_object l_Lean_Meta_Grind_propagateEqUp___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "ne_of_eq_false_of_eq_true"};
static const lean_object* l_Lean_Meta_Grind_propagateEqUp___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_propagateEqUp___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateEqUp___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateBoolDiseq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_object* l_Lean_Meta_Grind_propagateEqUp___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_propagateEqUp___closed__3_value;
static const lean_string_object l_Lean_Meta_Grind_propagateEqUp___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "ne_of_eq_true_of_eq_false"};
static const lean_object* l_Lean_Meta_Grind_propagateEqUp___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_propagateEqUp___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateEqUp___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateEqUp___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateEqUp___closed__5_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateEqUp___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateEqUp___closed__5_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateBoolDiseq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(33, 167, 111, 252, 241, 49, 201, 184)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateEqUp___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateEqUp___closed__5_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_propagateEqUp___closed__4_value),LEAN_SCALAR_PTR_LITERAL(152, 226, 34, 210, 0, 5, 65, 76)}};
static const lean_object* l_Lean_Meta_Grind_propagateEqUp___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_propagateEqUp___closed__5_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateEqUp___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateEqUp___closed__6;
static const lean_string_object l_Lean_Meta_Grind_propagateEqUp___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "eq_eq_of_eq_true_right"};
static const lean_object* l_Lean_Meta_Grind_propagateEqUp___closed__7 = (const lean_object*)&l_Lean_Meta_Grind_propagateEqUp___closed__7_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateEqUp___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateEqUp___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateEqUp___closed__8_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateEqUp___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateEqUp___closed__8_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateEqUp___closed__7_value),LEAN_SCALAR_PTR_LITERAL(109, 195, 236, 103, 135, 232, 42, 67)}};
static const lean_object* l_Lean_Meta_Grind_propagateEqUp___closed__8 = (const lean_object*)&l_Lean_Meta_Grind_propagateEqUp___closed__8_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateEqUp___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateEqUp___closed__9;
static const lean_string_object l_Lean_Meta_Grind_propagateEqUp___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "eq_eq_of_eq_true_left"};
static const lean_object* l_Lean_Meta_Grind_propagateEqUp___closed__10 = (const lean_object*)&l_Lean_Meta_Grind_propagateEqUp___closed__10_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateEqUp___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateEqUp___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateEqUp___closed__11_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateEqUp___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateEqUp___closed__11_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateEqUp___closed__10_value),LEAN_SCALAR_PTR_LITERAL(107, 111, 216, 64, 67, 213, 235, 199)}};
static const lean_object* l_Lean_Meta_Grind_propagateEqUp___closed__11 = (const lean_object*)&l_Lean_Meta_Grind_propagateEqUp___closed__11_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateEqUp___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateEqUp___closed__12;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateEqUp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateEqUp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_propagateEqUp_spec__0_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_propagateEqUp_spec__0_spec__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_propagateEqUp_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_propagateEqUp_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__2(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__2___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1_spec__2(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1_spec__2___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateEqUp___regBuiltin_Lean_Meta_Grind_propagateEqUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_3679734062____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateEqUp___regBuiltin_Lean_Meta_Grind_propagateEqUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_3679734062____hygCtx___hyg_9____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateEqDown_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateEqDown_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateEqDown___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "List"};
static const lean_object* l_Lean_Meta_Grind_propagateEqDown___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateEqDown___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateEqDown___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateEqDown___closed__0_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_object* l_Lean_Meta_Grind_propagateEqDown___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateEqDown___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateEqDown(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateEqDown___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateEqDown___regBuiltin_Lean_Meta_Grind_propagateEqDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_2318196400____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateEqDown___regBuiltin_Lean_Meta_Grind_propagateEqDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_2318196400____hygCtx___hyg_9____boxed(lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_getLawfulBEqInst_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "LawfulBEq"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_getLawfulBEqInst_x3f___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_getLawfulBEqInst_x3f___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_getLawfulBEqInst_x3f___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_getLawfulBEqInst_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(198, 131, 20, 143, 70, 69, 65, 69)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_getLawfulBEqInst_x3f___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_getLawfulBEqInst_x3f___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_getLawfulBEqInst_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_getLawfulBEqInst_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_getLawfulBEqInst_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_getLawfulBEqInst_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateBEqUp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "BEq"};
static const lean_object* l_Lean_Meta_Grind_propagateBEqUp___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateBEqUp___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_propagateBEqUp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "beq"};
static const lean_object* l_Lean_Meta_Grind_propagateBEqUp___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateBEqUp___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBEqUp___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateBEqUp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(195, 188, 39, 55, 57, 152, 88, 223)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBEqUp___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBEqUp___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateBEqUp___closed__1_value),LEAN_SCALAR_PTR_LITERAL(82, 52, 243, 194, 7, 226, 90, 135)}};
static const lean_object* l_Lean_Meta_Grind_propagateBEqUp___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_propagateBEqUp___closed__2_value;
static const lean_string_object l_Lean_Meta_Grind_propagateBEqUp___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "beq_eq_false_of_diseq"};
static const lean_object* l_Lean_Meta_Grind_propagateBEqUp___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_propagateBEqUp___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBEqUp___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBEqUp___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBEqUp___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBEqUp___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBEqUp___closed__4_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateBEqUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(172, 208, 214, 246, 134, 239, 180, 149)}};
static const lean_object* l_Lean_Meta_Grind_propagateBEqUp___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_propagateBEqUp___closed__4_value;
static const lean_string_object l_Lean_Meta_Grind_propagateBEqUp___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "beq_eq_true_of_eq"};
static const lean_object* l_Lean_Meta_Grind_propagateBEqUp___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_propagateBEqUp___closed__5_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBEqUp___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBEqUp___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBEqUp___closed__6_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBEqUp___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBEqUp___closed__6_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateBEqUp___closed__5_value),LEAN_SCALAR_PTR_LITERAL(167, 171, 207, 135, 144, 97, 123, 222)}};
static const lean_object* l_Lean_Meta_Grind_propagateBEqUp___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_propagateBEqUp___closed__6_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBEqUp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBEqUp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBEqUp___regBuiltin_Lean_Meta_Grind_propagateBEqUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_4192136612____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBEqUp___regBuiltin_Lean_Meta_Grind_propagateBEqUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_4192136612____hygCtx___hyg_9____boxed(lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateBEqDown___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "ne_of_beq_eq_false"};
static const lean_object* l_Lean_Meta_Grind_propagateBEqDown___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateBEqDown___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBEqDown___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBEqDown___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBEqDown___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBEqDown___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBEqDown___closed__1_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateBEqDown___closed__0_value),LEAN_SCALAR_PTR_LITERAL(35, 188, 189, 31, 103, 102, 90, 237)}};
static const lean_object* l_Lean_Meta_Grind_propagateBEqDown___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateBEqDown___closed__1_value;
static const lean_string_object l_Lean_Meta_Grind_propagateBEqDown___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "eq_of_beq_eq_true"};
static const lean_object* l_Lean_Meta_Grind_propagateBEqDown___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_propagateBEqDown___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBEqDown___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBEqDown___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBEqDown___closed__3_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBEqDown___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBEqDown___closed__3_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateBEqDown___closed__2_value),LEAN_SCALAR_PTR_LITERAL(116, 117, 230, 167, 164, 196, 163, 155)}};
static const lean_object* l_Lean_Meta_Grind_propagateBEqDown___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_propagateBEqDown___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBEqDown(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBEqDown___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBEqDown___regBuiltin_Lean_Meta_Grind_propagateBEqDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_1906898770____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBEqDown___regBuiltin_Lean_Meta_Grind_propagateBEqDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_1906898770____hygCtx___hyg_9____boxed(lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateEqMatchDown___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "EqMatch"};
static const lean_object* l_Lean_Meta_Grind_propagateEqMatchDown___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateEqMatchDown___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateEqMatchDown___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateEqMatchDown___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateEqMatchDown___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateEqMatchDown___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateEqMatchDown___closed__1_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateEqMatchDown___closed__0_value),LEAN_SCALAR_PTR_LITERAL(128, 191, 100, 49, 216, 68, 143, 22)}};
static const lean_object* l_Lean_Meta_Grind_propagateEqMatchDown___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateEqMatchDown___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateEqMatchDown(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateEqMatchDown___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateEqMatchDown___regBuiltin_Lean_Meta_Grind_propagateEqMatchDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_4201098355____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateEqMatchDown___regBuiltin_Lean_Meta_Grind_propagateEqMatchDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_4201098355____hygCtx___hyg_9____boxed(lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateHEqDown___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "HEq"};
static const lean_object* l_Lean_Meta_Grind_propagateHEqDown___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateHEqDown___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateHEqDown___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateHEqDown___closed__0_value),LEAN_SCALAR_PTR_LITERAL(67, 180, 169, 191, 74, 196, 152, 188)}};
static const lean_object* l_Lean_Meta_Grind_propagateHEqDown___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateHEqDown___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateHEqDown(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateHEqDown___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateHEqDown___regBuiltin_Lean_Meta_Grind_propagateHEqDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_735922284____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateHEqDown___regBuiltin_Lean_Meta_Grind_propagateHEqDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_735922284____hygCtx___hyg_9____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateHEqUp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateHEqUp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateHEqUp___regBuiltin_Lean_Meta_Grind_propagateHEqUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_3328109199____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateHEqUp___regBuiltin_Lean_Meta_Grind_propagateHEqUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_3328109199____hygCtx___hyg_9____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_applyCongrFun_go(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_applyCongrFun_go___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_applyCongrFun(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_applyCongrFun___boxed(lean_object**);
static const lean_string_object l_Lean_Meta_Grind_propagateIte___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "ite_eq_right_of_eq_false"};
static const lean_object* l_Lean_Meta_Grind_propagateIte___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateIte___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateIte___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateIte___closed__0_value),LEAN_SCALAR_PTR_LITERAL(85, 26, 223, 35, 242, 130, 83, 13)}};
static const lean_object* l_Lean_Meta_Grind_propagateIte___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateIte___closed__1_value;
static const lean_array_object l_Lean_Meta_Grind_propagateIte___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Grind_propagateIte___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_propagateIte___closed__2_value;
static const lean_string_object l_Lean_Meta_Grind_propagateIte___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "ite_eq_left_of_eq_true"};
static const lean_object* l_Lean_Meta_Grind_propagateIte___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_propagateIte___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateIte___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateIte___closed__3_value),LEAN_SCALAR_PTR_LITERAL(73, 84, 15, 184, 226, 12, 142, 9)}};
static const lean_object* l_Lean_Meta_Grind_propagateIte___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_propagateIte___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateIte(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateIte___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateIte___regBuiltin_Lean_Meta_Grind_propagateIte_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Grind_Propagate_1491137477____hygCtx___hyg_9__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "ite"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateIte___regBuiltin_Lean_Meta_Grind_propagateIte_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Grind_Propagate_1491137477____hygCtx___hyg_9_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateIte___regBuiltin_Lean_Meta_Grind_propagateIte_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Grind_Propagate_1491137477____hygCtx___hyg_9__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateIte___regBuiltin_Lean_Meta_Grind_propagateIte_declare__1___closed__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_1491137477____hygCtx___hyg_9__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateIte___regBuiltin_Lean_Meta_Grind_propagateIte_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Grind_Propagate_1491137477____hygCtx___hyg_9__value),LEAN_SCALAR_PTR_LITERAL(15, 2, 151, 246, 61, 29, 192, 254)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateIte___regBuiltin_Lean_Meta_Grind_propagateIte_declare__1___closed__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_1491137477____hygCtx___hyg_9_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateIte___regBuiltin_Lean_Meta_Grind_propagateIte_declare__1___closed__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_1491137477____hygCtx___hyg_9__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateIte___regBuiltin_Lean_Meta_Grind_propagateIte_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_1491137477____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateIte___regBuiltin_Lean_Meta_Grind_propagateIte_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_1491137477____hygCtx___hyg_9____boxed(lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateDIte___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "dite_cond_eq_false'"};
static const lean_object* l_Lean_Meta_Grind_propagateDIte___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateDIte___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateDIte___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateDIte___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateDIte___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateDIte___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateDIte___closed__1_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateDIte___closed__0_value),LEAN_SCALAR_PTR_LITERAL(130, 208, 133, 179, 87, 251, 158, 198)}};
static const lean_object* l_Lean_Meta_Grind_propagateDIte___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateDIte___closed__1_value;
static const lean_string_object l_Lean_Meta_Grind_propagateDIte___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "dite_cond_eq_true'"};
static const lean_object* l_Lean_Meta_Grind_propagateDIte___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_propagateDIte___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateDIte___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateDIte___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateDIte___closed__3_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateDIte___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateDIte___closed__3_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateDIte___closed__2_value),LEAN_SCALAR_PTR_LITERAL(80, 52, 77, 107, 134, 38, 67, 128)}};
static const lean_object* l_Lean_Meta_Grind_propagateDIte___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_propagateDIte___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateDIte(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateDIte___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateDIte___regBuiltin_Lean_Meta_Grind_propagateDIte_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Grind_Propagate_3737351488____hygCtx___hyg_9__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "dite"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateDIte___regBuiltin_Lean_Meta_Grind_propagateDIte_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Grind_Propagate_3737351488____hygCtx___hyg_9_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateDIte___regBuiltin_Lean_Meta_Grind_propagateDIte_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Grind_Propagate_3737351488____hygCtx___hyg_9__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateDIte___regBuiltin_Lean_Meta_Grind_propagateDIte_declare__1___closed__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_3737351488____hygCtx___hyg_9__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateDIte___regBuiltin_Lean_Meta_Grind_propagateDIte_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Grind_Propagate_3737351488____hygCtx___hyg_9__value),LEAN_SCALAR_PTR_LITERAL(137, 166, 197, 161, 68, 218, 116, 116)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateDIte___regBuiltin_Lean_Meta_Grind_propagateDIte_declare__1___closed__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_3737351488____hygCtx___hyg_9_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateDIte___regBuiltin_Lean_Meta_Grind_propagateDIte_declare__1___closed__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_3737351488____hygCtx___hyg_9__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateDIte___regBuiltin_Lean_Meta_Grind_propagateDIte_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_3737351488____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateDIte___regBuiltin_Lean_Meta_Grind_propagateDIte_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_3737351488____hygCtx___hyg_9____boxed(lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateDecideDown___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Decidable"};
static const lean_object* l_Lean_Meta_Grind_propagateDecideDown___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateDecideDown___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_propagateDecideDown___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "decide"};
static const lean_object* l_Lean_Meta_Grind_propagateDecideDown___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateDecideDown___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateDecideDown___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateDecideDown___closed__0_value),LEAN_SCALAR_PTR_LITERAL(87, 187, 205, 215, 218, 218, 68, 60)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateDecideDown___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateDecideDown___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateDecideDown___closed__1_value),LEAN_SCALAR_PTR_LITERAL(16, 96, 65, 173, 152, 155, 4, 222)}};
static const lean_object* l_Lean_Meta_Grind_propagateDecideDown___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_propagateDecideDown___closed__2_value;
static const lean_string_object l_Lean_Meta_Grind_propagateDecideDown___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l_Lean_Meta_Grind_propagateDecideDown___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_propagateDecideDown___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateDecideDown___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateBoolDiseq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateDecideDown___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateDecideDown___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateDecideDown___closed__3_value),LEAN_SCALAR_PTR_LITERAL(22, 245, 194, 28, 184, 9, 113, 128)}};
static const lean_object* l_Lean_Meta_Grind_propagateDecideDown___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_propagateDecideDown___closed__4_value;
static const lean_string_object l_Lean_Meta_Grind_propagateDecideDown___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l_Lean_Meta_Grind_propagateDecideDown___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_propagateDecideDown___closed__5_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateDecideDown___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateBoolDiseq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateDecideDown___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateDecideDown___closed__6_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateDecideDown___closed__5_value),LEAN_SCALAR_PTR_LITERAL(117, 151, 161, 190, 111, 237, 188, 218)}};
static const lean_object* l_Lean_Meta_Grind_propagateDecideDown___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_propagateDecideDown___closed__6_value;
static const lean_string_object l_Lean_Meta_Grind_propagateDecideDown___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "of_decide_eq_false"};
static const lean_object* l_Lean_Meta_Grind_propagateDecideDown___closed__7 = (const lean_object*)&l_Lean_Meta_Grind_propagateDecideDown___closed__7_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateDecideDown___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateDecideDown___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateDecideDown___closed__8_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateDecideDown___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateDecideDown___closed__8_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateDecideDown___closed__7_value),LEAN_SCALAR_PTR_LITERAL(182, 147, 228, 248, 61, 236, 36, 195)}};
static const lean_object* l_Lean_Meta_Grind_propagateDecideDown___closed__8 = (const lean_object*)&l_Lean_Meta_Grind_propagateDecideDown___closed__8_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateDecideDown___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateDecideDown___closed__9;
static const lean_string_object l_Lean_Meta_Grind_propagateDecideDown___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "of_decide_eq_true"};
static const lean_object* l_Lean_Meta_Grind_propagateDecideDown___closed__10 = (const lean_object*)&l_Lean_Meta_Grind_propagateDecideDown___closed__10_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateDecideDown___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateDecideDown___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateDecideDown___closed__11_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateDecideDown___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateDecideDown___closed__11_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateDecideDown___closed__10_value),LEAN_SCALAR_PTR_LITERAL(244, 38, 211, 128, 18, 129, 201, 136)}};
static const lean_object* l_Lean_Meta_Grind_propagateDecideDown___closed__11 = (const lean_object*)&l_Lean_Meta_Grind_propagateDecideDown___closed__11_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateDecideDown___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateDecideDown___closed__12;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateDecideDown(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateDecideDown___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateDecideDown___regBuiltin_Lean_Meta_Grind_propagateDecideDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_1743262609____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateDecideDown___regBuiltin_Lean_Meta_Grind_propagateDecideDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_1743262609____hygCtx___hyg_9____boxed(lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateDecideUp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "decide_eq_false"};
static const lean_object* l_Lean_Meta_Grind_propagateDecideUp___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateDecideUp___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateDecideUp___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateDecideUp___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateDecideUp___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateDecideUp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateDecideUp___closed__1_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateDecideUp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(69, 47, 57, 153, 34, 139, 245, 136)}};
static const lean_object* l_Lean_Meta_Grind_propagateDecideUp___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateDecideUp___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateDecideUp___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateDecideUp___closed__2;
static const lean_string_object l_Lean_Meta_Grind_propagateDecideUp___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "decide_eq_true"};
static const lean_object* l_Lean_Meta_Grind_propagateDecideUp___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_propagateDecideUp___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateDecideUp___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateDecideUp___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateDecideUp___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateDecideUp___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateDecideUp___closed__4_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateDecideUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(101, 82, 55, 141, 31, 164, 57, 199)}};
static const lean_object* l_Lean_Meta_Grind_propagateDecideUp___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_propagateDecideUp___closed__4_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateDecideUp___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateDecideUp___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateDecideUp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateDecideUp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateDecideUp___regBuiltin_Lean_Meta_Grind_propagateDecideUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_1074369487____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateDecideUp___regBuiltin_Lean_Meta_Grind_propagateDecideUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_1074369487____hygCtx___hyg_9____boxed(lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateBoolAndUp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "and"};
static const lean_object* l_Lean_Meta_Grind_propagateBoolAndUp___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateBoolAndUp___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolAndUp___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateBoolDiseq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolAndUp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolAndUp___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateBoolAndUp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(160, 26, 8, 228, 104, 32, 82, 85)}};
static const lean_object* l_Lean_Meta_Grind_propagateBoolAndUp___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateBoolAndUp___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolAndUp___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolAndUp___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolAndUp___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolAndUp___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolAndUp___closed__2_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateBoolDiseq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(33, 167, 111, 252, 241, 49, 201, 184)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolAndUp___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolAndUp___closed__2_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__4_value),LEAN_SCALAR_PTR_LITERAL(161, 175, 130, 140, 152, 16, 186, 53)}};
static const lean_object* l_Lean_Meta_Grind_propagateBoolAndUp___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_propagateBoolAndUp___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateBoolAndUp___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateBoolAndUp___closed__3;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolAndUp___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolAndUp___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolAndUp___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolAndUp___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolAndUp___closed__4_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateBoolDiseq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(33, 167, 111, 252, 241, 49, 201, 184)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolAndUp___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolAndUp___closed__4_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__7_value),LEAN_SCALAR_PTR_LITERAL(163, 211, 47, 64, 193, 141, 13, 161)}};
static const lean_object* l_Lean_Meta_Grind_propagateBoolAndUp___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_propagateBoolAndUp___closed__4_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateBoolAndUp___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateBoolAndUp___closed__5;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolAndUp___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolAndUp___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolAndUp___closed__6_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolAndUp___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolAndUp___closed__6_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateBoolDiseq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(33, 167, 111, 252, 241, 49, 201, 184)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolAndUp___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolAndUp___closed__6_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__10_value),LEAN_SCALAR_PTR_LITERAL(34, 225, 220, 139, 38, 192, 9, 42)}};
static const lean_object* l_Lean_Meta_Grind_propagateBoolAndUp___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_propagateBoolAndUp___closed__6_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateBoolAndUp___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateBoolAndUp___closed__7;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolAndUp___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolAndUp___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolAndUp___closed__8_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolAndUp___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolAndUp___closed__8_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateBoolDiseq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(33, 167, 111, 252, 241, 49, 201, 184)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolAndUp___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolAndUp___closed__8_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__13_value),LEAN_SCALAR_PTR_LITERAL(55, 49, 202, 191, 5, 220, 111, 69)}};
static const lean_object* l_Lean_Meta_Grind_propagateBoolAndUp___closed__8 = (const lean_object*)&l_Lean_Meta_Grind_propagateBoolAndUp___closed__8_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateBoolAndUp___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateBoolAndUp___closed__9;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBoolAndUp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBoolAndUp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBoolAndUp___regBuiltin_Lean_Meta_Grind_propagateBoolAndUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_3683843215____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBoolAndUp___regBuiltin_Lean_Meta_Grind_propagateBoolAndUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_3683843215____hygCtx___hyg_9____boxed(lean_object*);
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolAndDown___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolAndDown___closed__0_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolAndDown___closed__0_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolAndDown___closed__0_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolAndDown___closed__0_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateBoolDiseq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(33, 167, 111, 252, 241, 49, 201, 184)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolAndDown___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolAndDown___closed__0_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_propagateAndDown___closed__0_value),LEAN_SCALAR_PTR_LITERAL(189, 119, 163, 136, 179, 150, 159, 132)}};
static const lean_object* l_Lean_Meta_Grind_propagateBoolAndDown___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateBoolAndDown___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateBoolAndDown___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateBoolAndDown___closed__1;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolAndDown___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolAndDown___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolAndDown___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolAndDown___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolAndDown___closed__2_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateBoolDiseq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(33, 167, 111, 252, 241, 49, 201, 184)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolAndDown___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolAndDown___closed__2_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_propagateAndDown___closed__3_value),LEAN_SCALAR_PTR_LITERAL(75, 159, 33, 77, 90, 187, 137, 39)}};
static const lean_object* l_Lean_Meta_Grind_propagateBoolAndDown___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_propagateBoolAndDown___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateBoolAndDown___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateBoolAndDown___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBoolAndDown(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBoolAndDown___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBoolAndDown___regBuiltin_Lean_Meta_Grind_propagateBoolAndDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_2508836509____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBoolAndDown___regBuiltin_Lean_Meta_Grind_propagateBoolAndDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_2508836509____hygCtx___hyg_9____boxed(lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateBoolOrUp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "or"};
static const lean_object* l_Lean_Meta_Grind_propagateBoolOrUp___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateBoolOrUp___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolOrUp___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateBoolDiseq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolOrUp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolOrUp___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateBoolOrUp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(90, 191, 239, 225, 113, 224, 109, 182)}};
static const lean_object* l_Lean_Meta_Grind_propagateBoolOrUp___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateBoolOrUp___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolOrUp___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolOrUp___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolOrUp___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolOrUp___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolOrUp___closed__2_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateBoolDiseq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(33, 167, 111, 252, 241, 49, 201, 184)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolOrUp___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolOrUp___closed__2_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_propagateOrUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(45, 189, 183, 67, 38, 153, 146, 222)}};
static const lean_object* l_Lean_Meta_Grind_propagateBoolOrUp___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_propagateBoolOrUp___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateBoolOrUp___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateBoolOrUp___closed__3;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolOrUp___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolOrUp___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolOrUp___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolOrUp___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolOrUp___closed__4_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateBoolDiseq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(33, 167, 111, 252, 241, 49, 201, 184)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolOrUp___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolOrUp___closed__4_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_propagateOrUp___closed__5_value),LEAN_SCALAR_PTR_LITERAL(153, 186, 97, 237, 168, 207, 131, 131)}};
static const lean_object* l_Lean_Meta_Grind_propagateBoolOrUp___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_propagateBoolOrUp___closed__4_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateBoolOrUp___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateBoolOrUp___closed__5;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolOrUp___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolOrUp___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolOrUp___closed__6_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolOrUp___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolOrUp___closed__6_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateBoolDiseq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(33, 167, 111, 252, 241, 49, 201, 184)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolOrUp___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolOrUp___closed__6_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_propagateOrUp___closed__8_value),LEAN_SCALAR_PTR_LITERAL(128, 97, 38, 173, 77, 149, 251, 177)}};
static const lean_object* l_Lean_Meta_Grind_propagateBoolOrUp___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_propagateBoolOrUp___closed__6_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateBoolOrUp___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateBoolOrUp___closed__7;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolOrUp___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolOrUp___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolOrUp___closed__8_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolOrUp___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolOrUp___closed__8_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateBoolDiseq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(33, 167, 111, 252, 241, 49, 201, 184)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolOrUp___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolOrUp___closed__8_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_propagateOrUp___closed__11_value),LEAN_SCALAR_PTR_LITERAL(85, 94, 73, 24, 179, 253, 130, 70)}};
static const lean_object* l_Lean_Meta_Grind_propagateBoolOrUp___closed__8 = (const lean_object*)&l_Lean_Meta_Grind_propagateBoolOrUp___closed__8_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateBoolOrUp___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateBoolOrUp___closed__9;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBoolOrUp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBoolOrUp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBoolOrUp___regBuiltin_Lean_Meta_Grind_propagateBoolOrUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_428936191____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBoolOrUp___regBuiltin_Lean_Meta_Grind_propagateBoolOrUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_428936191____hygCtx___hyg_9____boxed(lean_object*);
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolOrDown___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolOrDown___closed__0_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolOrDown___closed__0_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolOrDown___closed__0_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolOrDown___closed__0_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateBoolDiseq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(33, 167, 111, 252, 241, 49, 201, 184)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolOrDown___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolOrDown___closed__0_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_propagateOrDown___closed__0_value),LEAN_SCALAR_PTR_LITERAL(118, 8, 66, 25, 166, 142, 103, 182)}};
static const lean_object* l_Lean_Meta_Grind_propagateBoolOrDown___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateBoolOrDown___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateBoolOrDown___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateBoolOrDown___closed__1;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolOrDown___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolOrDown___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolOrDown___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolOrDown___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolOrDown___closed__2_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateBoolDiseq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(33, 167, 111, 252, 241, 49, 201, 184)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolOrDown___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolOrDown___closed__2_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_propagateOrDown___closed__3_value),LEAN_SCALAR_PTR_LITERAL(181, 34, 184, 188, 120, 43, 145, 199)}};
static const lean_object* l_Lean_Meta_Grind_propagateBoolOrDown___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_propagateBoolOrDown___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateBoolOrDown___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateBoolOrDown___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBoolOrDown(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBoolOrDown___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBoolOrDown___regBuiltin_Lean_Meta_Grind_propagateBoolOrDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_201731281____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBoolOrDown___regBuiltin_Lean_Meta_Grind_propagateBoolOrDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_201731281____hygCtx___hyg_9____boxed(lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateBoolNotUp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "not"};
static const lean_object* l_Lean_Meta_Grind_propagateBoolNotUp___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateBoolNotUp___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolNotUp___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateBoolDiseq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolNotUp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolNotUp___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateBoolNotUp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(208, 215, 171, 150, 192, 180, 249, 22)}};
static const lean_object* l_Lean_Meta_Grind_propagateBoolNotUp___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateBoolNotUp___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolNotUp___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolNotUp___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolNotUp___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolNotUp___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolNotUp___closed__2_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateBoolDiseq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(33, 167, 111, 252, 241, 49, 201, 184)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolNotUp___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolNotUp___closed__2_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_propagateNotUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(34, 46, 223, 118, 64, 152, 39, 57)}};
static const lean_object* l_Lean_Meta_Grind_propagateBoolNotUp___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_propagateBoolNotUp___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateBoolNotUp___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateBoolNotUp___closed__3;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolNotUp___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolNotUp___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolNotUp___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolNotUp___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolNotUp___closed__4_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateBoolDiseq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(33, 167, 111, 252, 241, 49, 201, 184)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolNotUp___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolNotUp___closed__4_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_propagateNotUp___closed__5_value),LEAN_SCALAR_PTR_LITERAL(248, 77, 139, 157, 220, 88, 43, 11)}};
static const lean_object* l_Lean_Meta_Grind_propagateBoolNotUp___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_propagateBoolNotUp___closed__4_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateBoolNotUp___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateBoolNotUp___closed__5;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolNotUp___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolNotUp___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolNotUp___closed__6_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolNotUp___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolNotUp___closed__6_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateBoolDiseq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(33, 167, 111, 252, 241, 49, 201, 184)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolNotUp___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolNotUp___closed__6_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_propagateNotUp___closed__8_value),LEAN_SCALAR_PTR_LITERAL(244, 210, 8, 221, 13, 95, 8, 117)}};
static const lean_object* l_Lean_Meta_Grind_propagateBoolNotUp___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_propagateBoolNotUp___closed__6_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateBoolNotUp___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateBoolNotUp___closed__7;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBoolNotUp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBoolNotUp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBoolNotUp___regBuiltin_Lean_Meta_Grind_propagateBoolNotUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_1440696379____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBoolNotUp___regBuiltin_Lean_Meta_Grind_propagateBoolNotUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_1440696379____hygCtx___hyg_9____boxed(lean_object*);
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolNotDown___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolNotDown___closed__0_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolNotDown___closed__0_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolNotDown___closed__0_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolNotDown___closed__0_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateBoolDiseq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(33, 167, 111, 252, 241, 49, 201, 184)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolNotDown___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolNotDown___closed__0_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_propagateNotDown___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 229, 82, 105, 115, 174, 156, 45)}};
static const lean_object* l_Lean_Meta_Grind_propagateBoolNotDown___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateBoolNotDown___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateBoolNotDown___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateBoolNotDown___closed__1;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolNotDown___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolNotDown___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolNotDown___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateAndUp___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolNotDown___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolNotDown___closed__2_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateBoolDiseq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(33, 167, 111, 252, 241, 49, 201, 184)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBoolNotDown___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBoolNotDown___closed__2_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_propagateNotDown___closed__3_value),LEAN_SCALAR_PTR_LITERAL(213, 82, 102, 124, 79, 254, 235, 150)}};
static const lean_object* l_Lean_Meta_Grind_propagateBoolNotDown___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_propagateBoolNotDown___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateBoolNotDown___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateBoolNotDown___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBoolNotDown(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBoolNotDown___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBoolNotDown___regBuiltin_Lean_Meta_Grind_propagateBoolNotDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_434325315____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBoolNotDown___regBuiltin_Lean_Meta_Grind_propagateBoolNotDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_434325315____hygCtx___hyg_9____boxed(lean_object*);
static lean_object* _init_l_Lean_Meta_Grind_propagateAndUp___closed__6(void){
_start:
{
lean_object* v___x_11_; lean_object* v___x_12_; lean_object* v___x_13_; 
v___x_11_ = lean_box(0);
v___x_12_ = ((lean_object*)(l_Lean_Meta_Grind_propagateAndUp___closed__5));
v___x_13_ = l_Lean_mkConst(v___x_12_, v___x_11_);
return v___x_13_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateAndUp___closed__9(void){
_start:
{
lean_object* v___x_19_; lean_object* v___x_20_; lean_object* v___x_21_; 
v___x_19_ = lean_box(0);
v___x_20_ = ((lean_object*)(l_Lean_Meta_Grind_propagateAndUp___closed__8));
v___x_21_ = l_Lean_mkConst(v___x_20_, v___x_19_);
return v___x_21_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateAndUp___closed__12(void){
_start:
{
lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v___x_29_; 
v___x_27_ = lean_box(0);
v___x_28_ = ((lean_object*)(l_Lean_Meta_Grind_propagateAndUp___closed__11));
v___x_29_ = l_Lean_mkConst(v___x_28_, v___x_27_);
return v___x_29_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateAndUp___closed__15(void){
_start:
{
lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v___x_37_; 
v___x_35_ = lean_box(0);
v___x_36_ = ((lean_object*)(l_Lean_Meta_Grind_propagateAndUp___closed__14));
v___x_37_ = l_Lean_mkConst(v___x_36_, v___x_35_);
return v___x_37_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateAndUp(lean_object* v_e_38_, lean_object* v_a_39_, lean_object* v_a_40_, lean_object* v_a_41_, lean_object* v_a_42_, lean_object* v_a_43_, lean_object* v_a_44_, lean_object* v_a_45_, lean_object* v_a_46_, lean_object* v_a_47_, lean_object* v_a_48_){
_start:
{
lean_object* v___x_53_; uint8_t v___x_54_; 
v___x_53_ = l_Lean_Expr_cleanupAnnotations(v_e_38_);
v___x_54_ = l_Lean_Expr_isApp(v___x_53_);
if (v___x_54_ == 0)
{
lean_dec_ref(v___x_53_);
lean_dec_ref(v_e_38_);
goto v___jp_50_;
}
else
{
lean_object* v___x_55_; uint8_t v___x_56_; 
v___x_55_ = l_Lean_Expr_appFnCleanup___redArg(v___x_53_);
v___x_56_ = l_Lean_Expr_isApp(v___x_55_);
if (v___x_56_ == 0)
{
lean_dec_ref(v___x_55_);
lean_dec_ref(v___x_53_);
lean_dec_ref(v_e_38_);
goto v___jp_50_;
}
else
{
lean_object* v___x_57_; lean_object* v___x_58_; uint8_t v___x_59_; 
v___x_57_ = l_Lean_Expr_appFnCleanup___redArg(v___x_55_);
v___x_58_ = ((lean_object*)(l_Lean_Meta_Grind_propagateAndUp___closed__1));
v___x_59_ = l_Lean_Expr_isConstOf(v___x_57_, v___x_58_);
lean_dec_ref(v___x_57_);
if (v___x_59_ == 0)
{
lean_dec_ref(v___x_55_);
lean_dec_ref(v___x_53_);
lean_dec_ref(v_e_38_);
goto v___jp_50_;
}
else
{
lean_object* v_arg_60_; lean_object* v_arg_61_; lean_object* v___y_62_; uint8_t v___y_63_; 
v_arg_60_ = lean_ctor_get(v___x_53_, 1);
lean_inc_ref(v_arg_60_);
lean_dec_ref(v___x_53_);
v_arg_61_ = lean_ctor_get(v___x_55_, 1);
lean_inc_ref_n(v_arg_61_, 2);
lean_dec_ref(v___x_55_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqTrue___redArg(v_arg_61_, v_a_39_, v_a_43_, v_a_45_, v_a_46_, v_a_47_, v_a_48_);
v___y_62_ = _res.v0;
v___y_63_ = _res.v1;
}
if (v___y_63_ == 0)
{
uint8_t v___x_64_; 
v___x_64_ = lean_unbox(v___y_62_);
if (v___x_64_ == 0)
{
lean_object* v___y_65_; uint8_t v___y_66_; 
lean_inc_ref(v_arg_60_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqTrue___redArg(v_arg_60_, v_a_39_, v_a_43_, v_a_45_, v_a_46_, v_a_47_, v_a_48_);
v___y_65_ = _res.v0;
v___y_66_ = _res.v1;
}
if (v___y_66_ == 0)
{
uint8_t v___x_67_; 
v___x_67_ = lean_unbox(v___y_65_);
lean_dec(v___y_65_);
if (v___x_67_ == 0)
{
lean_object* v___y_68_; uint8_t v___y_69_; 
lean_dec(v___y_62_);
lean_inc_ref(v_arg_61_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqFalse___redArg(v_arg_61_, v_a_39_, v_a_43_, v_a_45_, v_a_46_, v_a_47_, v_a_48_);
v___y_68_ = _res.v0;
v___y_69_ = _res.v1;
}
if (v___y_69_ == 0)
{
uint8_t v___x_70_; 
v___x_70_ = lean_unbox(v___y_68_);
lean_dec(v___y_68_);
if (v___x_70_ == 0)
{
lean_object* v___y_71_; uint8_t v___y_72_; 
lean_inc_ref(v_arg_60_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqFalse___redArg(v_arg_60_, v_a_39_, v_a_43_, v_a_45_, v_a_46_, v_a_47_, v_a_48_);
v___y_71_ = _res.v0;
v___y_72_ = _res.v1;
}
if (v___y_72_ == 0)
{
uint8_t v___x_73_; 
v___x_73_ = lean_unbox(v___y_71_);
lean_dec(v___y_71_);
if (v___x_73_ == 0)
{
lean_object* v___x_74_; uint8_t v_tag_75_; 
lean_dec_ref(v_arg_61_);
lean_dec_ref(v_arg_60_);
lean_dec_ref(v_e_38_);
v___x_74_ = lean_box(0);
v_tag_75_ = 0;
struct lean_results_1 _res = {v___x_74_, v_tag_75_};
return _res;
}
else
{
lean_object* v___y_76_; uint8_t v___y_77_; 
lean_inc_ref(v_arg_60_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqFalseProof(v_arg_60_, v_a_39_, v_a_40_, v_a_41_, v_a_42_, v_a_43_, v_a_44_, v_a_45_, v_a_46_, v_a_47_, v_a_48_);
v___y_76_ = _res.v0;
v___y_77_ = _res.v1;
}
if (v___y_77_ == 0)
{
lean_object* v___x_78_; lean_object* v___x_79_; 
v___x_78_ = lean_obj_once(&l_Lean_Meta_Grind_propagateAndUp___closed__6, &l_Lean_Meta_Grind_propagateAndUp___closed__6_once, _init_l_Lean_Meta_Grind_propagateAndUp___closed__6);
v___x_79_ = l_Lean_mkApp3(v___x_78_, v_arg_61_, v_arg_60_, v___y_76_);
return l_Lean_Meta_Grind_pushEqFalse___redArg(v_e_38_, v___x_79_, v_a_39_, v_a_41_, v_a_43_, v_a_45_, v_a_46_, v_a_47_, v_a_48_);
}
else
{
uint8_t v_tag_82_; 
lean_dec_ref(v_arg_61_);
lean_dec_ref(v_arg_60_);
lean_dec_ref(v_e_38_);
v_tag_82_ = 1;
struct lean_results_1 _res = {v___y_76_, v_tag_82_};
return _res;
}
}
}
else
{
uint8_t v_tag_83_; 
lean_dec_ref(v_arg_61_);
lean_dec_ref(v_arg_60_);
lean_dec_ref(v_e_38_);
v_tag_83_ = 1;
struct lean_results_1 _res = {v___y_71_, v_tag_83_};
return _res;
}
}
else
{
lean_object* v___y_84_; uint8_t v___y_85_; 
lean_inc_ref(v_arg_61_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqFalseProof(v_arg_61_, v_a_39_, v_a_40_, v_a_41_, v_a_42_, v_a_43_, v_a_44_, v_a_45_, v_a_46_, v_a_47_, v_a_48_);
v___y_84_ = _res.v0;
v___y_85_ = _res.v1;
}
if (v___y_85_ == 0)
{
lean_object* v___x_86_; lean_object* v___x_87_; 
v___x_86_ = lean_obj_once(&l_Lean_Meta_Grind_propagateAndUp___closed__9, &l_Lean_Meta_Grind_propagateAndUp___closed__9_once, _init_l_Lean_Meta_Grind_propagateAndUp___closed__9);
v___x_87_ = l_Lean_mkApp3(v___x_86_, v_arg_61_, v_arg_60_, v___y_84_);
return l_Lean_Meta_Grind_pushEqFalse___redArg(v_e_38_, v___x_87_, v_a_39_, v_a_41_, v_a_43_, v_a_45_, v_a_46_, v_a_47_, v_a_48_);
}
else
{
uint8_t v_tag_90_; 
lean_dec_ref(v_arg_61_);
lean_dec_ref(v_arg_60_);
lean_dec_ref(v_e_38_);
v_tag_90_ = 1;
struct lean_results_1 _res = {v___y_84_, v_tag_90_};
return _res;
}
}
}
else
{
uint8_t v_tag_91_; 
lean_dec_ref(v_arg_61_);
lean_dec_ref(v_arg_60_);
lean_dec_ref(v_e_38_);
v_tag_91_ = 1;
struct lean_results_1 _res = {v___y_68_, v_tag_91_};
return _res;
}
}
else
{
lean_object* v___y_92_; uint8_t v___y_93_; 
lean_inc_ref(v_arg_60_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqTrueProof(v_arg_60_, v_a_39_, v_a_40_, v_a_41_, v_a_42_, v_a_43_, v_a_44_, v_a_45_, v_a_46_, v_a_47_, v_a_48_);
v___y_92_ = _res.v0;
v___y_93_ = _res.v1;
}
if (v___y_93_ == 0)
{
lean_object* v___x_94_; lean_object* v___x_95_; uint8_t v___x_96_; 
v___x_94_ = lean_obj_once(&l_Lean_Meta_Grind_propagateAndUp___closed__12, &l_Lean_Meta_Grind_propagateAndUp___closed__12_once, _init_l_Lean_Meta_Grind_propagateAndUp___closed__12);
lean_inc_ref(v_arg_61_);
v___x_95_ = l_Lean_mkApp3(v___x_94_, v_arg_61_, v_arg_60_, v___y_92_);
v___x_96_ = lean_unbox(v___y_62_);
lean_dec(v___y_62_);
return l_Lean_Meta_Grind_pushEqCore___redArg(v_e_38_, v_arg_61_, v___x_95_, v___x_96_, v_a_39_, v_a_41_, v_a_45_, v_a_46_, v_a_47_, v_a_48_);
}
else
{
uint8_t v_tag_99_; 
lean_dec(v___y_62_);
lean_dec_ref(v_arg_61_);
lean_dec_ref(v_arg_60_);
lean_dec_ref(v_e_38_);
v_tag_99_ = 1;
struct lean_results_1 _res = {v___y_92_, v_tag_99_};
return _res;
}
}
}
else
{
uint8_t v_tag_100_; 
lean_dec(v___y_62_);
lean_dec_ref(v_arg_61_);
lean_dec_ref(v_arg_60_);
lean_dec_ref(v_e_38_);
v_tag_100_ = 1;
struct lean_results_1 _res = {v___y_65_, v_tag_100_};
return _res;
}
}
else
{
lean_object* v___y_101_; uint8_t v___y_102_; 
lean_dec(v___y_62_);
lean_inc_ref(v_arg_61_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqTrueProof(v_arg_61_, v_a_39_, v_a_40_, v_a_41_, v_a_42_, v_a_43_, v_a_44_, v_a_45_, v_a_46_, v_a_47_, v_a_48_);
v___y_101_ = _res.v0;
v___y_102_ = _res.v1;
}
if (v___y_102_ == 0)
{
lean_object* v___x_103_; lean_object* v___x_104_; uint8_t v___x_105_; 
v___x_103_ = lean_obj_once(&l_Lean_Meta_Grind_propagateAndUp___closed__15, &l_Lean_Meta_Grind_propagateAndUp___closed__15_once, _init_l_Lean_Meta_Grind_propagateAndUp___closed__15);
lean_inc_ref(v_arg_60_);
v___x_104_ = l_Lean_mkApp3(v___x_103_, v_arg_61_, v_arg_60_, v___y_101_);
v___x_105_ = 0;
return l_Lean_Meta_Grind_pushEqCore___redArg(v_e_38_, v_arg_60_, v___x_104_, v___x_105_, v_a_39_, v_a_41_, v_a_45_, v_a_46_, v_a_47_, v_a_48_);
}
else
{
uint8_t v_tag_108_; 
lean_dec_ref(v_arg_61_);
lean_dec_ref(v_arg_60_);
lean_dec_ref(v_e_38_);
v_tag_108_ = 1;
struct lean_results_1 _res = {v___y_101_, v_tag_108_};
return _res;
}
}
}
else
{
uint8_t v_tag_109_; 
lean_dec_ref(v_arg_61_);
lean_dec_ref(v_arg_60_);
lean_dec_ref(v_e_38_);
v_tag_109_ = 1;
struct lean_results_1 _res = {v___y_62_, v_tag_109_};
return _res;
}
}
}
}
v___jp_50_:
{
lean_object* v___x_51_; uint8_t v_tag_52_; 
v___x_51_ = lean_box(0);
v_tag_52_ = 0;
struct lean_results_1 _res = {v___x_51_, v_tag_52_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateAndUp___boxed(lean_object* v_e_110_, lean_object* v_a_111_, lean_object* v_a_112_, lean_object* v_a_113_, lean_object* v_a_114_, lean_object* v_a_115_, lean_object* v_a_116_, lean_object* v_a_117_, lean_object* v_a_118_, lean_object* v_a_119_, lean_object* v_a_120_, lean_object* v_a_121_){
_start:
{
lean_object* v_res_122_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateAndUp(v_e_110_, v_a_111_, v_a_112_, v_a_113_, v_a_114_, v_a_115_, v_a_116_, v_a_117_, v_a_118_, v_a_119_, v_a_120_);
v_res_122_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_122_, 0, _res.v0);
}
lean_dec(v_a_120_);
lean_dec_ref(v_a_119_);
lean_dec(v_a_118_);
lean_dec_ref(v_a_117_);
lean_dec(v_a_116_);
lean_dec_ref(v_a_115_);
lean_dec(v_a_114_);
lean_dec_ref(v_a_113_);
lean_dec(v_a_112_);
lean_dec(v_a_111_);
return v_res_122_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateAndUp___regBuiltin_Lean_Meta_Grind_propagateAndUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_2341738659____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_124_; lean_object* v___x_125_; 
v___x_124_ = ((lean_object*)(l_Lean_Meta_Grind_propagateAndUp___closed__1));
v___x_125_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateAndUp___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(v___x_124_, v___x_125_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateAndUp___regBuiltin_Lean_Meta_Grind_propagateAndUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_2341738659____hygCtx___hyg_9____boxed(lean_object* v_a_128_){
_start:
{
lean_object* v_res_129_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateAndUp___regBuiltin_Lean_Meta_Grind_propagateAndUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_2341738659____hygCtx___hyg_9_();
v_res_129_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_129_, 0, _res.v0);
}
return v_res_129_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateAndDown___closed__2(void){
_start:
{
lean_object* v___x_135_; lean_object* v___x_136_; lean_object* v___x_137_; 
v___x_135_ = lean_box(0);
v___x_136_ = ((lean_object*)(l_Lean_Meta_Grind_propagateAndDown___closed__1));
v___x_137_ = l_Lean_mkConst(v___x_136_, v___x_135_);
return v___x_137_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateAndDown___closed__5(void){
_start:
{
lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; 
v___x_143_ = lean_box(0);
v___x_144_ = ((lean_object*)(l_Lean_Meta_Grind_propagateAndDown___closed__4));
v___x_145_ = l_Lean_mkConst(v___x_144_, v___x_143_);
return v___x_145_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateAndDown(lean_object* v_e_146_, lean_object* v_a_147_, lean_object* v_a_148_, lean_object* v_a_149_, lean_object* v_a_150_, lean_object* v_a_151_, lean_object* v_a_152_, lean_object* v_a_153_, lean_object* v_a_154_, lean_object* v_a_155_, lean_object* v_a_156_){
_start:
{
lean_object* v___y_161_; uint8_t v___y_162_; 
lean_inc_ref(v_e_146_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqTrue___redArg(v_e_146_, v_a_147_, v_a_151_, v_a_153_, v_a_154_, v_a_155_, v_a_156_);
v___y_161_ = _res.v0;
v___y_162_ = _res.v1;
}
if (v___y_162_ == 0)
{
uint8_t v___x_163_; 
v___x_163_ = lean_unbox(v___y_161_);
lean_dec(v___y_161_);
if (v___x_163_ == 0)
{
lean_object* v___x_164_; uint8_t v_tag_165_; 
lean_dec_ref(v_e_146_);
v___x_164_ = lean_box(0);
v_tag_165_ = 0;
struct lean_results_1 _res = {v___x_164_, v_tag_165_};
return _res;
}
else
{
lean_object* v___x_166_; uint8_t v___x_167_; 
v___x_166_ = l_Lean_Expr_cleanupAnnotations(v_e_146_);
v___x_167_ = l_Lean_Expr_isApp(v___x_166_);
if (v___x_167_ == 0)
{
lean_dec_ref(v___x_166_);
lean_dec_ref(v_e_146_);
goto v___jp_158_;
}
else
{
lean_object* v___x_168_; uint8_t v___x_169_; 
v___x_168_ = l_Lean_Expr_appFnCleanup___redArg(v___x_166_);
v___x_169_ = l_Lean_Expr_isApp(v___x_168_);
if (v___x_169_ == 0)
{
lean_dec_ref(v___x_168_);
lean_dec_ref(v___x_166_);
lean_dec_ref(v_e_146_);
goto v___jp_158_;
}
else
{
lean_object* v___x_170_; lean_object* v___x_171_; uint8_t v___x_172_; 
v___x_170_ = l_Lean_Expr_appFnCleanup___redArg(v___x_168_);
v___x_171_ = ((lean_object*)(l_Lean_Meta_Grind_propagateAndUp___closed__1));
v___x_172_ = l_Lean_Expr_isConstOf(v___x_170_, v___x_171_);
lean_dec_ref(v___x_170_);
if (v___x_172_ == 0)
{
lean_dec_ref(v___x_168_);
lean_dec_ref(v___x_166_);
lean_dec_ref(v_e_146_);
goto v___jp_158_;
}
else
{
lean_object* v_arg_173_; lean_object* v_arg_174_; lean_object* v___y_175_; uint8_t v___y_176_; 
v_arg_173_ = lean_ctor_get(v___x_166_, 1);
lean_inc_ref(v_arg_173_);
lean_dec_ref(v___x_166_);
v_arg_174_ = lean_ctor_get(v___x_168_, 1);
lean_inc_ref(v_arg_174_);
lean_dec_ref(v___x_168_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqTrueProof(v_e_146_, v_a_147_, v_a_148_, v_a_149_, v_a_150_, v_a_151_, v_a_152_, v_a_153_, v_a_154_, v_a_155_, v_a_156_);
v___y_175_ = _res.v0;
v___y_176_ = _res.v1;
}
if (v___y_176_ == 0)
{
lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___y_179_; uint8_t v___y_180_; 
v___x_177_ = lean_obj_once(&l_Lean_Meta_Grind_propagateAndDown___closed__2, &l_Lean_Meta_Grind_propagateAndDown___closed__2_once, _init_l_Lean_Meta_Grind_propagateAndDown___closed__2);
lean_inc(v___y_175_);
lean_inc_ref(v_arg_173_);
lean_inc_ref_n(v_arg_174_, 2);
v___x_178_ = l_Lean_mkApp3(v___x_177_, v_arg_174_, v_arg_173_, v___y_175_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_pushEqTrue___redArg(v_arg_174_, v___x_178_, v_a_147_, v_a_149_, v_a_151_, v_a_153_, v_a_154_, v_a_155_, v_a_156_);
v___y_179_ = _res.v0;
v___y_180_ = _res.v1;
}
if (v___y_180_ == 0)
{
lean_object* v___x_181_; lean_object* v___x_182_; 
lean_dec(v___y_179_);
v___x_181_ = lean_obj_once(&l_Lean_Meta_Grind_propagateAndDown___closed__5, &l_Lean_Meta_Grind_propagateAndDown___closed__5_once, _init_l_Lean_Meta_Grind_propagateAndDown___closed__5);
lean_inc_ref(v_arg_173_);
v___x_182_ = l_Lean_mkApp3(v___x_181_, v_arg_174_, v_arg_173_, v___y_175_);
return l_Lean_Meta_Grind_pushEqTrue___redArg(v_arg_173_, v___x_182_, v_a_147_, v_a_149_, v_a_151_, v_a_153_, v_a_154_, v_a_155_, v_a_156_);
}
else
{
lean_dec(v___y_175_);
lean_dec_ref(v_arg_174_);
lean_dec_ref(v_arg_173_);
struct lean_results_1 _res = {v___y_179_, v___y_180_};
return _res;
}
}
else
{
uint8_t v_tag_185_; 
lean_dec_ref(v_arg_174_);
lean_dec_ref(v_arg_173_);
v_tag_185_ = 1;
struct lean_results_1 _res = {v___y_175_, v_tag_185_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_186_; 
lean_dec_ref(v_e_146_);
v_tag_186_ = 1;
struct lean_results_1 _res = {v___y_161_, v_tag_186_};
return _res;
}
v___jp_158_:
{
lean_object* v___x_159_; uint8_t v_tag_160_; 
v___x_159_ = lean_box(0);
v_tag_160_ = 0;
struct lean_results_1 _res = {v___x_159_, v_tag_160_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateAndDown___boxed(lean_object* v_e_187_, lean_object* v_a_188_, lean_object* v_a_189_, lean_object* v_a_190_, lean_object* v_a_191_, lean_object* v_a_192_, lean_object* v_a_193_, lean_object* v_a_194_, lean_object* v_a_195_, lean_object* v_a_196_, lean_object* v_a_197_, lean_object* v_a_198_){
_start:
{
lean_object* v_res_199_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateAndDown(v_e_187_, v_a_188_, v_a_189_, v_a_190_, v_a_191_, v_a_192_, v_a_193_, v_a_194_, v_a_195_, v_a_196_, v_a_197_);
v_res_199_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_199_, 0, _res.v0);
}
lean_dec(v_a_197_);
lean_dec_ref(v_a_196_);
lean_dec(v_a_195_);
lean_dec_ref(v_a_194_);
lean_dec(v_a_193_);
lean_dec_ref(v_a_192_);
lean_dec(v_a_191_);
lean_dec_ref(v_a_190_);
lean_dec(v_a_189_);
lean_dec(v_a_188_);
return v_res_199_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateAndDown___regBuiltin_Lean_Meta_Grind_propagateAndDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_976872719____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_201_; lean_object* v___x_202_; 
v___x_201_ = ((lean_object*)(l_Lean_Meta_Grind_propagateAndUp___closed__1));
v___x_202_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateAndDown___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinDownwardPropagator(v___x_201_, v___x_202_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateAndDown___regBuiltin_Lean_Meta_Grind_propagateAndDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_976872719____hygCtx___hyg_9____boxed(lean_object* v_a_205_){
_start:
{
lean_object* v_res_206_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateAndDown___regBuiltin_Lean_Meta_Grind_propagateAndDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_976872719____hygCtx___hyg_9_();
v_res_206_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_206_, 0, _res.v0);
}
return v_res_206_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateOrUp___closed__4(void){
_start:
{
lean_object* v___x_215_; lean_object* v___x_216_; lean_object* v___x_217_; 
v___x_215_ = lean_box(0);
v___x_216_ = ((lean_object*)(l_Lean_Meta_Grind_propagateOrUp___closed__3));
v___x_217_ = l_Lean_mkConst(v___x_216_, v___x_215_);
return v___x_217_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateOrUp___closed__7(void){
_start:
{
lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; 
v___x_223_ = lean_box(0);
v___x_224_ = ((lean_object*)(l_Lean_Meta_Grind_propagateOrUp___closed__6));
v___x_225_ = l_Lean_mkConst(v___x_224_, v___x_223_);
return v___x_225_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateOrUp___closed__10(void){
_start:
{
lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_233_; 
v___x_231_ = lean_box(0);
v___x_232_ = ((lean_object*)(l_Lean_Meta_Grind_propagateOrUp___closed__9));
v___x_233_ = l_Lean_mkConst(v___x_232_, v___x_231_);
return v___x_233_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateOrUp___closed__13(void){
_start:
{
lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___x_241_; 
v___x_239_ = lean_box(0);
v___x_240_ = ((lean_object*)(l_Lean_Meta_Grind_propagateOrUp___closed__12));
v___x_241_ = l_Lean_mkConst(v___x_240_, v___x_239_);
return v___x_241_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateOrUp(lean_object* v_e_242_, lean_object* v_a_243_, lean_object* v_a_244_, lean_object* v_a_245_, lean_object* v_a_246_, lean_object* v_a_247_, lean_object* v_a_248_, lean_object* v_a_249_, lean_object* v_a_250_, lean_object* v_a_251_, lean_object* v_a_252_){
_start:
{
lean_object* v___x_257_; uint8_t v___x_258_; 
v___x_257_ = l_Lean_Expr_cleanupAnnotations(v_e_242_);
v___x_258_ = l_Lean_Expr_isApp(v___x_257_);
if (v___x_258_ == 0)
{
lean_dec_ref(v___x_257_);
lean_dec_ref(v_e_242_);
goto v___jp_254_;
}
else
{
lean_object* v___x_259_; uint8_t v___x_260_; 
v___x_259_ = l_Lean_Expr_appFnCleanup___redArg(v___x_257_);
v___x_260_ = l_Lean_Expr_isApp(v___x_259_);
if (v___x_260_ == 0)
{
lean_dec_ref(v___x_259_);
lean_dec_ref(v___x_257_);
lean_dec_ref(v_e_242_);
goto v___jp_254_;
}
else
{
lean_object* v___x_261_; lean_object* v___x_262_; uint8_t v___x_263_; 
v___x_261_ = l_Lean_Expr_appFnCleanup___redArg(v___x_259_);
v___x_262_ = ((lean_object*)(l_Lean_Meta_Grind_propagateOrUp___closed__1));
v___x_263_ = l_Lean_Expr_isConstOf(v___x_261_, v___x_262_);
lean_dec_ref(v___x_261_);
if (v___x_263_ == 0)
{
lean_dec_ref(v___x_259_);
lean_dec_ref(v___x_257_);
lean_dec_ref(v_e_242_);
goto v___jp_254_;
}
else
{
lean_object* v_arg_264_; lean_object* v_arg_265_; lean_object* v___y_266_; uint8_t v___y_267_; 
v_arg_264_ = lean_ctor_get(v___x_257_, 1);
lean_inc_ref(v_arg_264_);
lean_dec_ref(v___x_257_);
v_arg_265_ = lean_ctor_get(v___x_259_, 1);
lean_inc_ref_n(v_arg_265_, 2);
lean_dec_ref(v___x_259_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqFalse___redArg(v_arg_265_, v_a_243_, v_a_247_, v_a_249_, v_a_250_, v_a_251_, v_a_252_);
v___y_266_ = _res.v0;
v___y_267_ = _res.v1;
}
if (v___y_267_ == 0)
{
uint8_t v___x_268_; 
v___x_268_ = lean_unbox(v___y_266_);
if (v___x_268_ == 0)
{
lean_object* v___y_269_; uint8_t v___y_270_; 
lean_inc_ref(v_arg_264_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqFalse___redArg(v_arg_264_, v_a_243_, v_a_247_, v_a_249_, v_a_250_, v_a_251_, v_a_252_);
v___y_269_ = _res.v0;
v___y_270_ = _res.v1;
}
if (v___y_270_ == 0)
{
uint8_t v___x_271_; 
v___x_271_ = lean_unbox(v___y_269_);
lean_dec(v___y_269_);
if (v___x_271_ == 0)
{
lean_object* v___y_272_; uint8_t v___y_273_; 
lean_dec(v___y_266_);
lean_inc_ref(v_arg_265_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqTrue___redArg(v_arg_265_, v_a_243_, v_a_247_, v_a_249_, v_a_250_, v_a_251_, v_a_252_);
v___y_272_ = _res.v0;
v___y_273_ = _res.v1;
}
if (v___y_273_ == 0)
{
uint8_t v___x_274_; 
v___x_274_ = lean_unbox(v___y_272_);
lean_dec(v___y_272_);
if (v___x_274_ == 0)
{
lean_object* v___y_275_; uint8_t v___y_276_; 
lean_inc_ref(v_arg_264_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqTrue___redArg(v_arg_264_, v_a_243_, v_a_247_, v_a_249_, v_a_250_, v_a_251_, v_a_252_);
v___y_275_ = _res.v0;
v___y_276_ = _res.v1;
}
if (v___y_276_ == 0)
{
uint8_t v___x_277_; 
v___x_277_ = lean_unbox(v___y_275_);
lean_dec(v___y_275_);
if (v___x_277_ == 0)
{
lean_object* v___x_278_; uint8_t v_tag_279_; 
lean_dec_ref(v_arg_265_);
lean_dec_ref(v_arg_264_);
lean_dec_ref(v_e_242_);
v___x_278_ = lean_box(0);
v_tag_279_ = 0;
struct lean_results_1 _res = {v___x_278_, v_tag_279_};
return _res;
}
else
{
lean_object* v___y_280_; uint8_t v___y_281_; 
lean_inc_ref(v_arg_264_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqTrueProof(v_arg_264_, v_a_243_, v_a_244_, v_a_245_, v_a_246_, v_a_247_, v_a_248_, v_a_249_, v_a_250_, v_a_251_, v_a_252_);
v___y_280_ = _res.v0;
v___y_281_ = _res.v1;
}
if (v___y_281_ == 0)
{
lean_object* v___x_282_; lean_object* v___x_283_; 
v___x_282_ = lean_obj_once(&l_Lean_Meta_Grind_propagateOrUp___closed__4, &l_Lean_Meta_Grind_propagateOrUp___closed__4_once, _init_l_Lean_Meta_Grind_propagateOrUp___closed__4);
v___x_283_ = l_Lean_mkApp3(v___x_282_, v_arg_265_, v_arg_264_, v___y_280_);
return l_Lean_Meta_Grind_pushEqTrue___redArg(v_e_242_, v___x_283_, v_a_243_, v_a_245_, v_a_247_, v_a_249_, v_a_250_, v_a_251_, v_a_252_);
}
else
{
uint8_t v_tag_286_; 
lean_dec_ref(v_arg_265_);
lean_dec_ref(v_arg_264_);
lean_dec_ref(v_e_242_);
v_tag_286_ = 1;
struct lean_results_1 _res = {v___y_280_, v_tag_286_};
return _res;
}
}
}
else
{
uint8_t v_tag_287_; 
lean_dec_ref(v_arg_265_);
lean_dec_ref(v_arg_264_);
lean_dec_ref(v_e_242_);
v_tag_287_ = 1;
struct lean_results_1 _res = {v___y_275_, v_tag_287_};
return _res;
}
}
else
{
lean_object* v___y_288_; uint8_t v___y_289_; 
lean_inc_ref(v_arg_265_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqTrueProof(v_arg_265_, v_a_243_, v_a_244_, v_a_245_, v_a_246_, v_a_247_, v_a_248_, v_a_249_, v_a_250_, v_a_251_, v_a_252_);
v___y_288_ = _res.v0;
v___y_289_ = _res.v1;
}
if (v___y_289_ == 0)
{
lean_object* v___x_290_; lean_object* v___x_291_; 
v___x_290_ = lean_obj_once(&l_Lean_Meta_Grind_propagateOrUp___closed__7, &l_Lean_Meta_Grind_propagateOrUp___closed__7_once, _init_l_Lean_Meta_Grind_propagateOrUp___closed__7);
v___x_291_ = l_Lean_mkApp3(v___x_290_, v_arg_265_, v_arg_264_, v___y_288_);
return l_Lean_Meta_Grind_pushEqTrue___redArg(v_e_242_, v___x_291_, v_a_243_, v_a_245_, v_a_247_, v_a_249_, v_a_250_, v_a_251_, v_a_252_);
}
else
{
uint8_t v_tag_294_; 
lean_dec_ref(v_arg_265_);
lean_dec_ref(v_arg_264_);
lean_dec_ref(v_e_242_);
v_tag_294_ = 1;
struct lean_results_1 _res = {v___y_288_, v_tag_294_};
return _res;
}
}
}
else
{
uint8_t v_tag_295_; 
lean_dec_ref(v_arg_265_);
lean_dec_ref(v_arg_264_);
lean_dec_ref(v_e_242_);
v_tag_295_ = 1;
struct lean_results_1 _res = {v___y_272_, v_tag_295_};
return _res;
}
}
else
{
lean_object* v___y_296_; uint8_t v___y_297_; 
lean_inc_ref(v_arg_264_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqFalseProof(v_arg_264_, v_a_243_, v_a_244_, v_a_245_, v_a_246_, v_a_247_, v_a_248_, v_a_249_, v_a_250_, v_a_251_, v_a_252_);
v___y_296_ = _res.v0;
v___y_297_ = _res.v1;
}
if (v___y_297_ == 0)
{
lean_object* v___x_298_; lean_object* v___x_299_; uint8_t v___x_300_; 
v___x_298_ = lean_obj_once(&l_Lean_Meta_Grind_propagateOrUp___closed__10, &l_Lean_Meta_Grind_propagateOrUp___closed__10_once, _init_l_Lean_Meta_Grind_propagateOrUp___closed__10);
lean_inc_ref(v_arg_265_);
v___x_299_ = l_Lean_mkApp3(v___x_298_, v_arg_265_, v_arg_264_, v___y_296_);
v___x_300_ = lean_unbox(v___y_266_);
lean_dec(v___y_266_);
return l_Lean_Meta_Grind_pushEqCore___redArg(v_e_242_, v_arg_265_, v___x_299_, v___x_300_, v_a_243_, v_a_245_, v_a_249_, v_a_250_, v_a_251_, v_a_252_);
}
else
{
uint8_t v_tag_303_; 
lean_dec(v___y_266_);
lean_dec_ref(v_arg_265_);
lean_dec_ref(v_arg_264_);
lean_dec_ref(v_e_242_);
v_tag_303_ = 1;
struct lean_results_1 _res = {v___y_296_, v_tag_303_};
return _res;
}
}
}
else
{
uint8_t v_tag_304_; 
lean_dec(v___y_266_);
lean_dec_ref(v_arg_265_);
lean_dec_ref(v_arg_264_);
lean_dec_ref(v_e_242_);
v_tag_304_ = 1;
struct lean_results_1 _res = {v___y_269_, v_tag_304_};
return _res;
}
}
else
{
lean_object* v___y_305_; uint8_t v___y_306_; 
lean_dec(v___y_266_);
lean_inc_ref(v_arg_265_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqFalseProof(v_arg_265_, v_a_243_, v_a_244_, v_a_245_, v_a_246_, v_a_247_, v_a_248_, v_a_249_, v_a_250_, v_a_251_, v_a_252_);
v___y_305_ = _res.v0;
v___y_306_ = _res.v1;
}
if (v___y_306_ == 0)
{
lean_object* v___x_307_; lean_object* v___x_308_; uint8_t v___x_309_; 
v___x_307_ = lean_obj_once(&l_Lean_Meta_Grind_propagateOrUp___closed__13, &l_Lean_Meta_Grind_propagateOrUp___closed__13_once, _init_l_Lean_Meta_Grind_propagateOrUp___closed__13);
lean_inc_ref(v_arg_264_);
v___x_308_ = l_Lean_mkApp3(v___x_307_, v_arg_265_, v_arg_264_, v___y_305_);
v___x_309_ = 0;
return l_Lean_Meta_Grind_pushEqCore___redArg(v_e_242_, v_arg_264_, v___x_308_, v___x_309_, v_a_243_, v_a_245_, v_a_249_, v_a_250_, v_a_251_, v_a_252_);
}
else
{
uint8_t v_tag_312_; 
lean_dec_ref(v_arg_265_);
lean_dec_ref(v_arg_264_);
lean_dec_ref(v_e_242_);
v_tag_312_ = 1;
struct lean_results_1 _res = {v___y_305_, v_tag_312_};
return _res;
}
}
}
else
{
uint8_t v_tag_313_; 
lean_dec_ref(v_arg_265_);
lean_dec_ref(v_arg_264_);
lean_dec_ref(v_e_242_);
v_tag_313_ = 1;
struct lean_results_1 _res = {v___y_266_, v_tag_313_};
return _res;
}
}
}
}
v___jp_254_:
{
lean_object* v___x_255_; uint8_t v_tag_256_; 
v___x_255_ = lean_box(0);
v_tag_256_ = 0;
struct lean_results_1 _res = {v___x_255_, v_tag_256_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateOrUp___boxed(lean_object* v_e_314_, lean_object* v_a_315_, lean_object* v_a_316_, lean_object* v_a_317_, lean_object* v_a_318_, lean_object* v_a_319_, lean_object* v_a_320_, lean_object* v_a_321_, lean_object* v_a_322_, lean_object* v_a_323_, lean_object* v_a_324_, lean_object* v_a_325_){
_start:
{
lean_object* v_res_326_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateOrUp(v_e_314_, v_a_315_, v_a_316_, v_a_317_, v_a_318_, v_a_319_, v_a_320_, v_a_321_, v_a_322_, v_a_323_, v_a_324_);
v_res_326_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_326_, 0, _res.v0);
}
lean_dec(v_a_324_);
lean_dec_ref(v_a_323_);
lean_dec(v_a_322_);
lean_dec_ref(v_a_321_);
lean_dec(v_a_320_);
lean_dec_ref(v_a_319_);
lean_dec(v_a_318_);
lean_dec_ref(v_a_317_);
lean_dec(v_a_316_);
lean_dec(v_a_315_);
return v_res_326_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateOrUp___regBuiltin_Lean_Meta_Grind_propagateOrUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_3848872352____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_328_; lean_object* v___x_329_; 
v___x_328_ = ((lean_object*)(l_Lean_Meta_Grind_propagateOrUp___closed__1));
v___x_329_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateOrUp___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(v___x_328_, v___x_329_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateOrUp___regBuiltin_Lean_Meta_Grind_propagateOrUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_3848872352____hygCtx___hyg_9____boxed(lean_object* v_a_332_){
_start:
{
lean_object* v_res_333_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateOrUp___regBuiltin_Lean_Meta_Grind_propagateOrUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_3848872352____hygCtx___hyg_9_();
v_res_333_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_333_, 0, _res.v0);
}
return v_res_333_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateOrDown___closed__2(void){
_start:
{
lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; 
v___x_339_ = lean_box(0);
v___x_340_ = ((lean_object*)(l_Lean_Meta_Grind_propagateOrDown___closed__1));
v___x_341_ = l_Lean_mkConst(v___x_340_, v___x_339_);
return v___x_341_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateOrDown___closed__5(void){
_start:
{
lean_object* v___x_347_; lean_object* v___x_348_; lean_object* v___x_349_; 
v___x_347_ = lean_box(0);
v___x_348_ = ((lean_object*)(l_Lean_Meta_Grind_propagateOrDown___closed__4));
v___x_349_ = l_Lean_mkConst(v___x_348_, v___x_347_);
return v___x_349_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateOrDown(lean_object* v_e_350_, lean_object* v_a_351_, lean_object* v_a_352_, lean_object* v_a_353_, lean_object* v_a_354_, lean_object* v_a_355_, lean_object* v_a_356_, lean_object* v_a_357_, lean_object* v_a_358_, lean_object* v_a_359_, lean_object* v_a_360_){
_start:
{
lean_object* v___y_365_; uint8_t v___y_366_; 
lean_inc_ref(v_e_350_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqFalse___redArg(v_e_350_, v_a_351_, v_a_355_, v_a_357_, v_a_358_, v_a_359_, v_a_360_);
v___y_365_ = _res.v0;
v___y_366_ = _res.v1;
}
if (v___y_366_ == 0)
{
uint8_t v___x_367_; 
v___x_367_ = lean_unbox(v___y_365_);
lean_dec(v___y_365_);
if (v___x_367_ == 0)
{
lean_object* v___x_368_; uint8_t v_tag_369_; 
lean_dec_ref(v_e_350_);
v___x_368_ = lean_box(0);
v_tag_369_ = 0;
struct lean_results_1 _res = {v___x_368_, v_tag_369_};
return _res;
}
else
{
lean_object* v___x_370_; uint8_t v___x_371_; 
v___x_370_ = l_Lean_Expr_cleanupAnnotations(v_e_350_);
v___x_371_ = l_Lean_Expr_isApp(v___x_370_);
if (v___x_371_ == 0)
{
lean_dec_ref(v___x_370_);
lean_dec_ref(v_e_350_);
goto v___jp_362_;
}
else
{
lean_object* v___x_372_; uint8_t v___x_373_; 
v___x_372_ = l_Lean_Expr_appFnCleanup___redArg(v___x_370_);
v___x_373_ = l_Lean_Expr_isApp(v___x_372_);
if (v___x_373_ == 0)
{
lean_dec_ref(v___x_372_);
lean_dec_ref(v___x_370_);
lean_dec_ref(v_e_350_);
goto v___jp_362_;
}
else
{
lean_object* v___x_374_; lean_object* v___x_375_; uint8_t v___x_376_; 
v___x_374_ = l_Lean_Expr_appFnCleanup___redArg(v___x_372_);
v___x_375_ = ((lean_object*)(l_Lean_Meta_Grind_propagateOrUp___closed__1));
v___x_376_ = l_Lean_Expr_isConstOf(v___x_374_, v___x_375_);
lean_dec_ref(v___x_374_);
if (v___x_376_ == 0)
{
lean_dec_ref(v___x_372_);
lean_dec_ref(v___x_370_);
lean_dec_ref(v_e_350_);
goto v___jp_362_;
}
else
{
lean_object* v_arg_377_; lean_object* v_arg_378_; lean_object* v___y_379_; uint8_t v___y_380_; 
v_arg_377_ = lean_ctor_get(v___x_370_, 1);
lean_inc_ref(v_arg_377_);
lean_dec_ref(v___x_370_);
v_arg_378_ = lean_ctor_get(v___x_372_, 1);
lean_inc_ref(v_arg_378_);
lean_dec_ref(v___x_372_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqFalseProof(v_e_350_, v_a_351_, v_a_352_, v_a_353_, v_a_354_, v_a_355_, v_a_356_, v_a_357_, v_a_358_, v_a_359_, v_a_360_);
v___y_379_ = _res.v0;
v___y_380_ = _res.v1;
}
if (v___y_380_ == 0)
{
lean_object* v___x_381_; lean_object* v___x_382_; lean_object* v___y_383_; uint8_t v___y_384_; 
v___x_381_ = lean_obj_once(&l_Lean_Meta_Grind_propagateOrDown___closed__2, &l_Lean_Meta_Grind_propagateOrDown___closed__2_once, _init_l_Lean_Meta_Grind_propagateOrDown___closed__2);
lean_inc(v___y_379_);
lean_inc_ref(v_arg_377_);
lean_inc_ref_n(v_arg_378_, 2);
v___x_382_ = l_Lean_mkApp3(v___x_381_, v_arg_378_, v_arg_377_, v___y_379_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_pushEqFalse___redArg(v_arg_378_, v___x_382_, v_a_351_, v_a_353_, v_a_355_, v_a_357_, v_a_358_, v_a_359_, v_a_360_);
v___y_383_ = _res.v0;
v___y_384_ = _res.v1;
}
if (v___y_384_ == 0)
{
lean_object* v___x_385_; lean_object* v___x_386_; 
lean_dec(v___y_383_);
v___x_385_ = lean_obj_once(&l_Lean_Meta_Grind_propagateOrDown___closed__5, &l_Lean_Meta_Grind_propagateOrDown___closed__5_once, _init_l_Lean_Meta_Grind_propagateOrDown___closed__5);
lean_inc_ref(v_arg_377_);
v___x_386_ = l_Lean_mkApp3(v___x_385_, v_arg_378_, v_arg_377_, v___y_379_);
return l_Lean_Meta_Grind_pushEqFalse___redArg(v_arg_377_, v___x_386_, v_a_351_, v_a_353_, v_a_355_, v_a_357_, v_a_358_, v_a_359_, v_a_360_);
}
else
{
lean_dec(v___y_379_);
lean_dec_ref(v_arg_378_);
lean_dec_ref(v_arg_377_);
struct lean_results_1 _res = {v___y_383_, v___y_384_};
return _res;
}
}
else
{
uint8_t v_tag_389_; 
lean_dec_ref(v_arg_378_);
lean_dec_ref(v_arg_377_);
v_tag_389_ = 1;
struct lean_results_1 _res = {v___y_379_, v_tag_389_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_390_; 
lean_dec_ref(v_e_350_);
v_tag_390_ = 1;
struct lean_results_1 _res = {v___y_365_, v_tag_390_};
return _res;
}
v___jp_362_:
{
lean_object* v___x_363_; uint8_t v_tag_364_; 
v___x_363_ = lean_box(0);
v_tag_364_ = 0;
struct lean_results_1 _res = {v___x_363_, v_tag_364_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateOrDown___boxed(lean_object* v_e_391_, lean_object* v_a_392_, lean_object* v_a_393_, lean_object* v_a_394_, lean_object* v_a_395_, lean_object* v_a_396_, lean_object* v_a_397_, lean_object* v_a_398_, lean_object* v_a_399_, lean_object* v_a_400_, lean_object* v_a_401_, lean_object* v_a_402_){
_start:
{
lean_object* v_res_403_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateOrDown(v_e_391_, v_a_392_, v_a_393_, v_a_394_, v_a_395_, v_a_396_, v_a_397_, v_a_398_, v_a_399_, v_a_400_, v_a_401_);
v_res_403_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_403_, 0, _res.v0);
}
lean_dec(v_a_401_);
lean_dec_ref(v_a_400_);
lean_dec(v_a_399_);
lean_dec_ref(v_a_398_);
lean_dec(v_a_397_);
lean_dec_ref(v_a_396_);
lean_dec(v_a_395_);
lean_dec_ref(v_a_394_);
lean_dec(v_a_393_);
lean_dec(v_a_392_);
return v_res_403_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateOrDown___regBuiltin_Lean_Meta_Grind_propagateOrDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_2934405114____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_405_; lean_object* v___x_406_; 
v___x_405_ = ((lean_object*)(l_Lean_Meta_Grind_propagateOrUp___closed__1));
v___x_406_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateOrDown___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinDownwardPropagator(v___x_405_, v___x_406_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateOrDown___regBuiltin_Lean_Meta_Grind_propagateOrDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_2934405114____hygCtx___hyg_9____boxed(lean_object* v_a_409_){
_start:
{
lean_object* v_res_410_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateOrDown___regBuiltin_Lean_Meta_Grind_propagateOrDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_2934405114____hygCtx___hyg_9_();
v_res_410_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_410_, 0, _res.v0);
}
return v_res_410_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateNotUp___closed__4(void){
_start:
{
lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v___x_421_; 
v___x_419_ = lean_box(0);
v___x_420_ = ((lean_object*)(l_Lean_Meta_Grind_propagateNotUp___closed__3));
v___x_421_ = l_Lean_mkConst(v___x_420_, v___x_419_);
return v___x_421_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateNotUp___closed__7(void){
_start:
{
lean_object* v___x_427_; lean_object* v___x_428_; lean_object* v___x_429_; 
v___x_427_ = lean_box(0);
v___x_428_ = ((lean_object*)(l_Lean_Meta_Grind_propagateNotUp___closed__6));
v___x_429_ = l_Lean_mkConst(v___x_428_, v___x_427_);
return v___x_429_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateNotUp___closed__10(void){
_start:
{
lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; 
v___x_435_ = lean_box(0);
v___x_436_ = ((lean_object*)(l_Lean_Meta_Grind_propagateNotUp___closed__9));
v___x_437_ = l_Lean_mkConst(v___x_436_, v___x_435_);
return v___x_437_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateNotUp(lean_object* v_e_438_, lean_object* v_a_439_, lean_object* v_a_440_, lean_object* v_a_441_, lean_object* v_a_442_, lean_object* v_a_443_, lean_object* v_a_444_, lean_object* v_a_445_, lean_object* v_a_446_, lean_object* v_a_447_, lean_object* v_a_448_){
_start:
{
lean_object* v___x_453_; uint8_t v___x_454_; 
v___x_453_ = l_Lean_Expr_cleanupAnnotations(v_e_438_);
v___x_454_ = l_Lean_Expr_isApp(v___x_453_);
if (v___x_454_ == 0)
{
lean_dec_ref(v___x_453_);
lean_dec_ref(v_e_438_);
goto v___jp_450_;
}
else
{
lean_object* v___x_455_; lean_object* v___x_456_; uint8_t v___x_457_; 
v___x_455_ = l_Lean_Expr_appFnCleanup___redArg(v___x_453_);
v___x_456_ = ((lean_object*)(l_Lean_Meta_Grind_propagateNotUp___closed__1));
v___x_457_ = l_Lean_Expr_isConstOf(v___x_455_, v___x_456_);
lean_dec_ref(v___x_455_);
if (v___x_457_ == 0)
{
lean_dec_ref(v___x_453_);
lean_dec_ref(v_e_438_);
goto v___jp_450_;
}
else
{
lean_object* v_arg_458_; lean_object* v___y_459_; uint8_t v___y_460_; 
v_arg_458_ = lean_ctor_get(v___x_453_, 1);
lean_inc_ref_n(v_arg_458_, 2);
lean_dec_ref(v___x_453_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqFalse___redArg(v_arg_458_, v_a_439_, v_a_443_, v_a_445_, v_a_446_, v_a_447_, v_a_448_);
v___y_459_ = _res.v0;
v___y_460_ = _res.v1;
}
if (v___y_460_ == 0)
{
uint8_t v___x_461_; 
v___x_461_ = lean_unbox(v___y_459_);
lean_dec(v___y_459_);
if (v___x_461_ == 0)
{
lean_object* v___y_462_; uint8_t v___y_463_; 
lean_inc_ref(v_arg_458_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqTrue___redArg(v_arg_458_, v_a_439_, v_a_443_, v_a_445_, v_a_446_, v_a_447_, v_a_448_);
v___y_462_ = _res.v0;
v___y_463_ = _res.v1;
}
if (v___y_463_ == 0)
{
uint8_t v___x_464_; 
v___x_464_ = lean_unbox(v___y_462_);
lean_dec(v___y_462_);
if (v___x_464_ == 0)
{
lean_object* v___y_465_; uint8_t v___y_466_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqv___redArg(v_e_438_, v_arg_458_, v_a_439_);
v___y_465_ = _res.v0;
v___y_466_ = _res.v1;
}
if (v___y_466_ == 0)
{
uint8_t v___x_467_; 
v___x_467_ = lean_unbox(v___y_465_);
lean_dec(v___y_465_);
if (v___x_467_ == 0)
{
lean_object* v___x_468_; uint8_t v_tag_469_; 
lean_dec_ref(v_arg_458_);
lean_dec_ref(v_e_438_);
v___x_468_ = lean_box(0);
v_tag_469_ = 0;
struct lean_results_1 _res = {v___x_468_, v_tag_469_};
return _res;
}
else
{
lean_object* v___x_470_; 
lean_inc_ref(v_arg_458_);
v___x_470_ = lean_grind_mk_eq_proof(v_e_438_, v_arg_458_, v_a_439_, v_a_440_, v_a_441_, v_a_442_, v_a_443_, v_a_444_, v_a_445_, v_a_446_, v_a_447_, v_a_448_);
if (lean_ptr_tag(v___x_470_) == 0)
{
lean_object* v_a_471_; lean_object* v___x_472_; lean_object* v___x_473_; 
v_a_471_ = lean_ctor_get(v___x_470_, 0);
lean_inc(v_a_471_);
lean_dec_ref_known(v___x_470_, 1);
v___x_472_ = lean_obj_once(&l_Lean_Meta_Grind_propagateNotUp___closed__4, &l_Lean_Meta_Grind_propagateNotUp___closed__4_once, _init_l_Lean_Meta_Grind_propagateNotUp___closed__4);
v___x_473_ = l_Lean_mkAppB(v___x_472_, v_arg_458_, v_a_471_);
return l_Lean_Meta_Grind_closeGoal(v___x_473_, v_a_439_, v_a_440_, v_a_441_, v_a_442_, v_a_443_, v_a_444_, v_a_445_, v_a_446_, v_a_447_, v_a_448_);
}
else
{
lean_object* v_a_476_; uint8_t v_tag_477_; 
lean_dec_ref(v_arg_458_);
v_a_476_ = lean_ctor_get(v___x_470_, 0);
lean_inc(v_a_476_);
lean_dec_ref_known(v___x_470_, 1);
v_tag_477_ = 1;
struct lean_results_1 _res = {v_a_476_, v_tag_477_};
return _res;
}
}
}
else
{
uint8_t v_tag_478_; 
lean_dec_ref(v_arg_458_);
lean_dec_ref(v_e_438_);
v_tag_478_ = 1;
struct lean_results_1 _res = {v___y_465_, v_tag_478_};
return _res;
}
}
else
{
lean_object* v___y_479_; uint8_t v___y_480_; 
lean_inc_ref(v_arg_458_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqTrueProof(v_arg_458_, v_a_439_, v_a_440_, v_a_441_, v_a_442_, v_a_443_, v_a_444_, v_a_445_, v_a_446_, v_a_447_, v_a_448_);
v___y_479_ = _res.v0;
v___y_480_ = _res.v1;
}
if (v___y_480_ == 0)
{
lean_object* v___x_481_; lean_object* v___x_482_; 
v___x_481_ = lean_obj_once(&l_Lean_Meta_Grind_propagateNotUp___closed__7, &l_Lean_Meta_Grind_propagateNotUp___closed__7_once, _init_l_Lean_Meta_Grind_propagateNotUp___closed__7);
v___x_482_ = l_Lean_mkAppB(v___x_481_, v_arg_458_, v___y_479_);
return l_Lean_Meta_Grind_pushEqFalse___redArg(v_e_438_, v___x_482_, v_a_439_, v_a_441_, v_a_443_, v_a_445_, v_a_446_, v_a_447_, v_a_448_);
}
else
{
uint8_t v_tag_485_; 
lean_dec_ref(v_arg_458_);
lean_dec_ref(v_e_438_);
v_tag_485_ = 1;
struct lean_results_1 _res = {v___y_479_, v_tag_485_};
return _res;
}
}
}
else
{
uint8_t v_tag_486_; 
lean_dec_ref(v_arg_458_);
lean_dec_ref(v_e_438_);
v_tag_486_ = 1;
struct lean_results_1 _res = {v___y_462_, v_tag_486_};
return _res;
}
}
else
{
lean_object* v___y_487_; uint8_t v___y_488_; 
lean_inc_ref(v_arg_458_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqFalseProof(v_arg_458_, v_a_439_, v_a_440_, v_a_441_, v_a_442_, v_a_443_, v_a_444_, v_a_445_, v_a_446_, v_a_447_, v_a_448_);
v___y_487_ = _res.v0;
v___y_488_ = _res.v1;
}
if (v___y_488_ == 0)
{
lean_object* v___x_489_; lean_object* v___x_490_; 
v___x_489_ = lean_obj_once(&l_Lean_Meta_Grind_propagateNotUp___closed__10, &l_Lean_Meta_Grind_propagateNotUp___closed__10_once, _init_l_Lean_Meta_Grind_propagateNotUp___closed__10);
v___x_490_ = l_Lean_mkAppB(v___x_489_, v_arg_458_, v___y_487_);
return l_Lean_Meta_Grind_pushEqTrue___redArg(v_e_438_, v___x_490_, v_a_439_, v_a_441_, v_a_443_, v_a_445_, v_a_446_, v_a_447_, v_a_448_);
}
else
{
uint8_t v_tag_493_; 
lean_dec_ref(v_arg_458_);
lean_dec_ref(v_e_438_);
v_tag_493_ = 1;
struct lean_results_1 _res = {v___y_487_, v_tag_493_};
return _res;
}
}
}
else
{
uint8_t v_tag_494_; 
lean_dec_ref(v_arg_458_);
lean_dec_ref(v_e_438_);
v_tag_494_ = 1;
struct lean_results_1 _res = {v___y_459_, v_tag_494_};
return _res;
}
}
}
v___jp_450_:
{
lean_object* v___x_451_; uint8_t v_tag_452_; 
v___x_451_ = lean_box(0);
v_tag_452_ = 0;
struct lean_results_1 _res = {v___x_451_, v_tag_452_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateNotUp___boxed(lean_object* v_e_495_, lean_object* v_a_496_, lean_object* v_a_497_, lean_object* v_a_498_, lean_object* v_a_499_, lean_object* v_a_500_, lean_object* v_a_501_, lean_object* v_a_502_, lean_object* v_a_503_, lean_object* v_a_504_, lean_object* v_a_505_, lean_object* v_a_506_){
_start:
{
lean_object* v_res_507_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateNotUp(v_e_495_, v_a_496_, v_a_497_, v_a_498_, v_a_499_, v_a_500_, v_a_501_, v_a_502_, v_a_503_, v_a_504_, v_a_505_);
v_res_507_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_507_, 0, _res.v0);
}
lean_dec(v_a_505_);
lean_dec_ref(v_a_504_);
lean_dec(v_a_503_);
lean_dec_ref(v_a_502_);
lean_dec(v_a_501_);
lean_dec_ref(v_a_500_);
lean_dec(v_a_499_);
lean_dec_ref(v_a_498_);
lean_dec(v_a_497_);
lean_dec(v_a_496_);
return v_res_507_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateNotUp___regBuiltin_Lean_Meta_Grind_propagateNotUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_4175663102____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_509_; lean_object* v___x_510_; 
v___x_509_ = ((lean_object*)(l_Lean_Meta_Grind_propagateNotUp___closed__1));
v___x_510_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateNotUp___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(v___x_509_, v___x_510_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateNotUp___regBuiltin_Lean_Meta_Grind_propagateNotUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_4175663102____hygCtx___hyg_9____boxed(lean_object* v_a_513_){
_start:
{
lean_object* v_res_514_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateNotUp___regBuiltin_Lean_Meta_Grind_propagateNotUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_4175663102____hygCtx___hyg_9_();
v_res_514_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_514_, 0, _res.v0);
}
return v_res_514_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateNotDown___closed__2(void){
_start:
{
lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; 
v___x_520_ = lean_box(0);
v___x_521_ = ((lean_object*)(l_Lean_Meta_Grind_propagateNotDown___closed__1));
v___x_522_ = l_Lean_mkConst(v___x_521_, v___x_520_);
return v___x_522_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateNotDown___closed__5(void){
_start:
{
lean_object* v___x_528_; lean_object* v___x_529_; lean_object* v___x_530_; 
v___x_528_ = lean_box(0);
v___x_529_ = ((lean_object*)(l_Lean_Meta_Grind_propagateNotDown___closed__4));
v___x_530_ = l_Lean_mkConst(v___x_529_, v___x_528_);
return v___x_530_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateNotDown(lean_object* v_e_531_, lean_object* v_a_532_, lean_object* v_a_533_, lean_object* v_a_534_, lean_object* v_a_535_, lean_object* v_a_536_, lean_object* v_a_537_, lean_object* v_a_538_, lean_object* v_a_539_, lean_object* v_a_540_, lean_object* v_a_541_){
_start:
{
lean_object* v___x_546_; uint8_t v___x_547_; 
v___x_546_ = l_Lean_Expr_cleanupAnnotations(v_e_531_);
v___x_547_ = l_Lean_Expr_isApp(v___x_546_);
if (v___x_547_ == 0)
{
lean_dec_ref(v___x_546_);
lean_dec_ref(v_e_531_);
goto v___jp_543_;
}
else
{
lean_object* v___x_548_; lean_object* v___x_549_; uint8_t v___x_550_; 
v___x_548_ = l_Lean_Expr_appFnCleanup___redArg(v___x_546_);
v___x_549_ = ((lean_object*)(l_Lean_Meta_Grind_propagateNotUp___closed__1));
v___x_550_ = l_Lean_Expr_isConstOf(v___x_548_, v___x_549_);
lean_dec_ref(v___x_548_);
if (v___x_550_ == 0)
{
lean_dec_ref(v___x_546_);
lean_dec_ref(v_e_531_);
goto v___jp_543_;
}
else
{
lean_object* v_arg_551_; lean_object* v___y_552_; uint8_t v___y_553_; 
v_arg_551_ = lean_ctor_get(v___x_546_, 1);
lean_inc_ref(v_arg_551_);
lean_dec_ref(v___x_546_);
lean_inc_ref(v_e_531_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqFalse___redArg(v_e_531_, v_a_532_, v_a_536_, v_a_538_, v_a_539_, v_a_540_, v_a_541_);
v___y_552_ = _res.v0;
v___y_553_ = _res.v1;
}
if (v___y_553_ == 0)
{
uint8_t v___x_554_; 
v___x_554_ = lean_unbox(v___y_552_);
lean_dec(v___y_552_);
if (v___x_554_ == 0)
{
lean_object* v___y_555_; uint8_t v___y_556_; 
lean_inc_ref(v_e_531_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqTrue___redArg(v_e_531_, v_a_532_, v_a_536_, v_a_538_, v_a_539_, v_a_540_, v_a_541_);
v___y_555_ = _res.v0;
v___y_556_ = _res.v1;
}
if (v___y_556_ == 0)
{
uint8_t v___x_557_; 
v___x_557_ = lean_unbox(v___y_555_);
lean_dec(v___y_555_);
if (v___x_557_ == 0)
{
lean_object* v___y_558_; uint8_t v___y_559_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqv___redArg(v_e_531_, v_arg_551_, v_a_532_);
v___y_558_ = _res.v0;
v___y_559_ = _res.v1;
}
if (v___y_559_ == 0)
{
uint8_t v___x_560_; 
v___x_560_ = lean_unbox(v___y_558_);
lean_dec(v___y_558_);
if (v___x_560_ == 0)
{
lean_object* v___x_561_; uint8_t v_tag_562_; 
lean_dec_ref(v_arg_551_);
lean_dec_ref(v_e_531_);
v___x_561_ = lean_box(0);
v_tag_562_ = 0;
struct lean_results_1 _res = {v___x_561_, v_tag_562_};
return _res;
}
else
{
lean_object* v___x_563_; 
lean_inc_ref(v_arg_551_);
v___x_563_ = lean_grind_mk_eq_proof(v_e_531_, v_arg_551_, v_a_532_, v_a_533_, v_a_534_, v_a_535_, v_a_536_, v_a_537_, v_a_538_, v_a_539_, v_a_540_, v_a_541_);
if (lean_ptr_tag(v___x_563_) == 0)
{
lean_object* v_a_564_; lean_object* v___x_565_; lean_object* v___x_566_; 
v_a_564_ = lean_ctor_get(v___x_563_, 0);
lean_inc(v_a_564_);
lean_dec_ref_known(v___x_563_, 1);
v___x_565_ = lean_obj_once(&l_Lean_Meta_Grind_propagateNotUp___closed__4, &l_Lean_Meta_Grind_propagateNotUp___closed__4_once, _init_l_Lean_Meta_Grind_propagateNotUp___closed__4);
v___x_566_ = l_Lean_mkAppB(v___x_565_, v_arg_551_, v_a_564_);
return l_Lean_Meta_Grind_closeGoal(v___x_566_, v_a_532_, v_a_533_, v_a_534_, v_a_535_, v_a_536_, v_a_537_, v_a_538_, v_a_539_, v_a_540_, v_a_541_);
}
else
{
lean_object* v_a_569_; uint8_t v_tag_570_; 
lean_dec_ref(v_arg_551_);
v_a_569_ = lean_ctor_get(v___x_563_, 0);
lean_inc(v_a_569_);
lean_dec_ref_known(v___x_563_, 1);
v_tag_570_ = 1;
struct lean_results_1 _res = {v_a_569_, v_tag_570_};
return _res;
}
}
}
else
{
uint8_t v_tag_571_; 
lean_dec_ref(v_arg_551_);
lean_dec_ref(v_e_531_);
v_tag_571_ = 1;
struct lean_results_1 _res = {v___y_558_, v_tag_571_};
return _res;
}
}
else
{
lean_object* v___y_572_; uint8_t v___y_573_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqTrueProof(v_e_531_, v_a_532_, v_a_533_, v_a_534_, v_a_535_, v_a_536_, v_a_537_, v_a_538_, v_a_539_, v_a_540_, v_a_541_);
v___y_572_ = _res.v0;
v___y_573_ = _res.v1;
}
if (v___y_573_ == 0)
{
lean_object* v___x_574_; lean_object* v___x_575_; 
v___x_574_ = lean_obj_once(&l_Lean_Meta_Grind_propagateNotDown___closed__2, &l_Lean_Meta_Grind_propagateNotDown___closed__2_once, _init_l_Lean_Meta_Grind_propagateNotDown___closed__2);
lean_inc_ref(v_arg_551_);
v___x_575_ = l_Lean_mkAppB(v___x_574_, v_arg_551_, v___y_572_);
return l_Lean_Meta_Grind_pushEqFalse___redArg(v_arg_551_, v___x_575_, v_a_532_, v_a_534_, v_a_536_, v_a_538_, v_a_539_, v_a_540_, v_a_541_);
}
else
{
uint8_t v_tag_578_; 
lean_dec_ref(v_arg_551_);
v_tag_578_ = 1;
struct lean_results_1 _res = {v___y_572_, v_tag_578_};
return _res;
}
}
}
else
{
uint8_t v_tag_579_; 
lean_dec_ref(v_arg_551_);
lean_dec_ref(v_e_531_);
v_tag_579_ = 1;
struct lean_results_1 _res = {v___y_555_, v_tag_579_};
return _res;
}
}
else
{
lean_object* v___y_580_; uint8_t v___y_581_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqFalseProof(v_e_531_, v_a_532_, v_a_533_, v_a_534_, v_a_535_, v_a_536_, v_a_537_, v_a_538_, v_a_539_, v_a_540_, v_a_541_);
v___y_580_ = _res.v0;
v___y_581_ = _res.v1;
}
if (v___y_581_ == 0)
{
lean_object* v___x_582_; lean_object* v___x_583_; 
v___x_582_ = lean_obj_once(&l_Lean_Meta_Grind_propagateNotDown___closed__5, &l_Lean_Meta_Grind_propagateNotDown___closed__5_once, _init_l_Lean_Meta_Grind_propagateNotDown___closed__5);
lean_inc_ref(v_arg_551_);
v___x_583_ = l_Lean_mkAppB(v___x_582_, v_arg_551_, v___y_580_);
return l_Lean_Meta_Grind_pushEqTrue___redArg(v_arg_551_, v___x_583_, v_a_532_, v_a_534_, v_a_536_, v_a_538_, v_a_539_, v_a_540_, v_a_541_);
}
else
{
uint8_t v_tag_586_; 
lean_dec_ref(v_arg_551_);
v_tag_586_ = 1;
struct lean_results_1 _res = {v___y_580_, v_tag_586_};
return _res;
}
}
}
else
{
uint8_t v_tag_587_; 
lean_dec_ref(v_arg_551_);
lean_dec_ref(v_e_531_);
v_tag_587_ = 1;
struct lean_results_1 _res = {v___y_552_, v_tag_587_};
return _res;
}
}
}
v___jp_543_:
{
lean_object* v___x_544_; uint8_t v_tag_545_; 
v___x_544_ = lean_box(0);
v_tag_545_ = 0;
struct lean_results_1 _res = {v___x_544_, v_tag_545_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateNotDown___boxed(lean_object* v_e_588_, lean_object* v_a_589_, lean_object* v_a_590_, lean_object* v_a_591_, lean_object* v_a_592_, lean_object* v_a_593_, lean_object* v_a_594_, lean_object* v_a_595_, lean_object* v_a_596_, lean_object* v_a_597_, lean_object* v_a_598_, lean_object* v_a_599_){
_start:
{
lean_object* v_res_600_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateNotDown(v_e_588_, v_a_589_, v_a_590_, v_a_591_, v_a_592_, v_a_593_, v_a_594_, v_a_595_, v_a_596_, v_a_597_, v_a_598_);
v_res_600_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_600_, 0, _res.v0);
}
lean_dec(v_a_598_);
lean_dec_ref(v_a_597_);
lean_dec(v_a_596_);
lean_dec_ref(v_a_595_);
lean_dec(v_a_594_);
lean_dec_ref(v_a_593_);
lean_dec(v_a_592_);
lean_dec_ref(v_a_591_);
lean_dec(v_a_590_);
lean_dec(v_a_589_);
return v_res_600_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateNotDown___regBuiltin_Lean_Meta_Grind_propagateNotDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_3610191934____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_602_; lean_object* v___x_603_; 
v___x_602_ = ((lean_object*)(l_Lean_Meta_Grind_propagateNotUp___closed__1));
v___x_603_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateNotDown___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinDownwardPropagator(v___x_602_, v___x_603_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateNotDown___regBuiltin_Lean_Meta_Grind_propagateNotDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_3610191934____hygCtx___hyg_9____boxed(lean_object* v_a_606_){
_start:
{
lean_object* v_res_607_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateNotDown___regBuiltin_Lean_Meta_Grind_propagateNotDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_3610191934____hygCtx___hyg_9_();
v_res_607_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_607_, 0, _res.v0);
}
return v_res_607_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateBoolDiseq___closed__3(void){
_start:
{
lean_object* v___x_615_; lean_object* v___x_616_; lean_object* v___x_617_; 
v___x_615_ = lean_box(0);
v___x_616_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBoolDiseq___closed__2));
v___x_617_ = l_Lean_mkConst(v___x_616_, v___x_615_);
return v___x_617_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateBoolDiseq___closed__6(void){
_start:
{
lean_object* v___x_624_; lean_object* v___x_625_; lean_object* v___x_626_; 
v___x_624_ = lean_box(0);
v___x_625_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBoolDiseq___closed__5));
v___x_626_ = l_Lean_mkConst(v___x_625_, v___x_624_);
return v___x_626_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBoolDiseq(lean_object* v_eq_627_, lean_object* v_a_628_, lean_object* v_b_629_, lean_object* v_a_630_, lean_object* v_a_631_, lean_object* v_a_632_, lean_object* v_a_633_, lean_object* v_a_634_, lean_object* v_a_635_, lean_object* v_a_636_, lean_object* v_a_637_, lean_object* v_a_638_, lean_object* v_a_639_){
_start:
{
lean_object* v___y_641_; uint8_t v___y_642_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getBoolTrueExpr___redArg(v_a_634_);
v___y_641_ = _res.v0;
v___y_642_ = _res.v1;
}
if (v___y_642_ == 0)
{
lean_object* v___y_643_; uint8_t v___y_644_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getBoolFalseExpr___redArg(v_a_634_);
v___y_643_ = _res.v0;
v___y_644_ = _res.v1;
}
if (v___y_644_ == 0)
{
lean_object* v___y_645_; uint8_t v___y_646_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqv___redArg(v_b_629_, v___y_643_, v_a_630_);
v___y_645_ = _res.v0;
v___y_646_ = _res.v1;
}
if (v___y_646_ == 0)
{
uint8_t v___x_647_; 
v___x_647_ = lean_unbox(v___y_645_);
lean_dec(v___y_645_);
if (v___x_647_ == 0)
{
lean_object* v___y_648_; uint8_t v___y_649_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqv___redArg(v_b_629_, v___y_641_, v_a_630_);
v___y_648_ = _res.v0;
v___y_649_ = _res.v1;
}
if (v___y_649_ == 0)
{
uint8_t v___x_650_; 
v___x_650_ = lean_unbox(v___y_648_);
lean_dec(v___y_648_);
if (v___x_650_ == 0)
{
lean_object* v___y_651_; uint8_t v___y_652_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqv___redArg(v_a_628_, v___y_643_, v_a_630_);
v___y_651_ = _res.v0;
v___y_652_ = _res.v1;
}
if (v___y_652_ == 0)
{
uint8_t v___x_653_; 
v___x_653_ = lean_unbox(v___y_651_);
lean_dec(v___y_651_);
if (v___x_653_ == 0)
{
lean_object* v___y_654_; uint8_t v___y_655_; 
lean_dec(v___y_643_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqv___redArg(v_a_628_, v___y_641_, v_a_630_);
v___y_654_ = _res.v0;
v___y_655_ = _res.v1;
}
lean_dec_ref(v_a_628_);
if (v___y_655_ == 0)
{
uint8_t v___x_656_; 
v___x_656_ = lean_unbox(v___y_654_);
lean_dec(v___y_654_);
if (v___x_656_ == 0)
{
lean_object* v___x_657_; uint8_t v_tag_658_; 
lean_dec(v___y_641_);
lean_dec_ref(v_b_629_);
lean_dec_ref(v_eq_627_);
v___x_657_ = lean_box(0);
v_tag_658_ = 0;
struct lean_results_1 _res = {v___x_657_, v_tag_658_};
return _res;
}
else
{
lean_object* v___y_659_; uint8_t v___y_660_; 
lean_inc_ref(v_b_629_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkDiseqProofUsing(v_b_629_, v___y_641_, v_eq_627_, v_a_630_, v_a_631_, v_a_632_, v_a_633_, v_a_634_, v_a_635_, v_a_636_, v_a_637_, v_a_638_, v_a_639_);
v___y_659_ = _res.v0;
v___y_660_ = _res.v1;
}
if (v___y_660_ == 0)
{
lean_object* v___x_661_; lean_object* v___x_662_; 
v___x_661_ = lean_obj_once(&l_Lean_Meta_Grind_propagateBoolDiseq___closed__3, &l_Lean_Meta_Grind_propagateBoolDiseq___closed__3_once, _init_l_Lean_Meta_Grind_propagateBoolDiseq___closed__3);
lean_inc_ref(v_b_629_);
v___x_662_ = l_Lean_mkAppB(v___x_661_, v_b_629_, v___y_659_);
return l_Lean_Meta_Grind_pushEqBoolFalse___redArg(v_b_629_, v___x_662_, v_a_630_, v_a_632_, v_a_634_, v_a_636_, v_a_637_, v_a_638_, v_a_639_);
}
else
{
uint8_t v_tag_665_; 
lean_dec_ref(v_b_629_);
v_tag_665_ = 1;
struct lean_results_1 _res = {v___y_659_, v_tag_665_};
return _res;
}
}
}
else
{
uint8_t v_tag_666_; 
lean_dec(v___y_641_);
lean_dec_ref(v_b_629_);
lean_dec_ref(v_eq_627_);
v_tag_666_ = 1;
struct lean_results_1 _res = {v___y_654_, v_tag_666_};
return _res;
}
}
else
{
lean_object* v___y_667_; uint8_t v___y_668_; 
lean_dec(v___y_641_);
lean_dec_ref(v_a_628_);
lean_inc_ref(v_b_629_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkDiseqProofUsing(v_b_629_, v___y_643_, v_eq_627_, v_a_630_, v_a_631_, v_a_632_, v_a_633_, v_a_634_, v_a_635_, v_a_636_, v_a_637_, v_a_638_, v_a_639_);
v___y_667_ = _res.v0;
v___y_668_ = _res.v1;
}
if (v___y_668_ == 0)
{
lean_object* v___x_669_; lean_object* v___x_670_; 
v___x_669_ = lean_obj_once(&l_Lean_Meta_Grind_propagateBoolDiseq___closed__6, &l_Lean_Meta_Grind_propagateBoolDiseq___closed__6_once, _init_l_Lean_Meta_Grind_propagateBoolDiseq___closed__6);
lean_inc_ref(v_b_629_);
v___x_670_ = l_Lean_mkAppB(v___x_669_, v_b_629_, v___y_667_);
return l_Lean_Meta_Grind_pushEqBoolTrue___redArg(v_b_629_, v___x_670_, v_a_630_, v_a_632_, v_a_634_, v_a_636_, v_a_637_, v_a_638_, v_a_639_);
}
else
{
uint8_t v_tag_673_; 
lean_dec_ref(v_b_629_);
v_tag_673_ = 1;
struct lean_results_1 _res = {v___y_667_, v_tag_673_};
return _res;
}
}
}
else
{
uint8_t v_tag_674_; 
lean_dec(v___y_643_);
lean_dec(v___y_641_);
lean_dec_ref(v_b_629_);
lean_dec_ref(v_a_628_);
lean_dec_ref(v_eq_627_);
v_tag_674_ = 1;
struct lean_results_1 _res = {v___y_651_, v_tag_674_};
return _res;
}
}
else
{
lean_object* v___y_675_; uint8_t v___y_676_; 
lean_dec(v___y_643_);
lean_dec_ref(v_b_629_);
lean_inc_ref(v_a_628_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkDiseqProofUsing(v_a_628_, v___y_641_, v_eq_627_, v_a_630_, v_a_631_, v_a_632_, v_a_633_, v_a_634_, v_a_635_, v_a_636_, v_a_637_, v_a_638_, v_a_639_);
v___y_675_ = _res.v0;
v___y_676_ = _res.v1;
}
if (v___y_676_ == 0)
{
lean_object* v___x_677_; lean_object* v___x_678_; 
v___x_677_ = lean_obj_once(&l_Lean_Meta_Grind_propagateBoolDiseq___closed__3, &l_Lean_Meta_Grind_propagateBoolDiseq___closed__3_once, _init_l_Lean_Meta_Grind_propagateBoolDiseq___closed__3);
lean_inc_ref(v_a_628_);
v___x_678_ = l_Lean_mkAppB(v___x_677_, v_a_628_, v___y_675_);
return l_Lean_Meta_Grind_pushEqBoolFalse___redArg(v_a_628_, v___x_678_, v_a_630_, v_a_632_, v_a_634_, v_a_636_, v_a_637_, v_a_638_, v_a_639_);
}
else
{
uint8_t v_tag_681_; 
lean_dec_ref(v_a_628_);
v_tag_681_ = 1;
struct lean_results_1 _res = {v___y_675_, v_tag_681_};
return _res;
}
}
}
else
{
uint8_t v_tag_682_; 
lean_dec(v___y_643_);
lean_dec(v___y_641_);
lean_dec_ref(v_b_629_);
lean_dec_ref(v_a_628_);
lean_dec_ref(v_eq_627_);
v_tag_682_ = 1;
struct lean_results_1 _res = {v___y_648_, v_tag_682_};
return _res;
}
}
else
{
lean_object* v___y_683_; uint8_t v___y_684_; 
lean_dec(v___y_641_);
lean_dec_ref(v_b_629_);
lean_inc_ref(v_a_628_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkDiseqProofUsing(v_a_628_, v___y_643_, v_eq_627_, v_a_630_, v_a_631_, v_a_632_, v_a_633_, v_a_634_, v_a_635_, v_a_636_, v_a_637_, v_a_638_, v_a_639_);
v___y_683_ = _res.v0;
v___y_684_ = _res.v1;
}
if (v___y_684_ == 0)
{
lean_object* v___x_685_; lean_object* v___x_686_; 
v___x_685_ = lean_obj_once(&l_Lean_Meta_Grind_propagateBoolDiseq___closed__6, &l_Lean_Meta_Grind_propagateBoolDiseq___closed__6_once, _init_l_Lean_Meta_Grind_propagateBoolDiseq___closed__6);
lean_inc_ref(v_a_628_);
v___x_686_ = l_Lean_mkAppB(v___x_685_, v_a_628_, v___y_683_);
return l_Lean_Meta_Grind_pushEqBoolTrue___redArg(v_a_628_, v___x_686_, v_a_630_, v_a_632_, v_a_634_, v_a_636_, v_a_637_, v_a_638_, v_a_639_);
}
else
{
uint8_t v_tag_689_; 
lean_dec_ref(v_a_628_);
v_tag_689_ = 1;
struct lean_results_1 _res = {v___y_683_, v_tag_689_};
return _res;
}
}
}
else
{
uint8_t v_tag_690_; 
lean_dec(v___y_643_);
lean_dec(v___y_641_);
lean_dec_ref(v_b_629_);
lean_dec_ref(v_a_628_);
lean_dec_ref(v_eq_627_);
v_tag_690_ = 1;
struct lean_results_1 _res = {v___y_645_, v_tag_690_};
return _res;
}
}
else
{
uint8_t v_tag_691_; 
lean_dec(v___y_641_);
lean_dec_ref(v_b_629_);
lean_dec_ref(v_a_628_);
lean_dec_ref(v_eq_627_);
v_tag_691_ = 1;
struct lean_results_1 _res = {v___y_643_, v_tag_691_};
return _res;
}
}
else
{
uint8_t v_tag_692_; 
lean_dec_ref(v_b_629_);
lean_dec_ref(v_a_628_);
lean_dec_ref(v_eq_627_);
v_tag_692_ = 1;
struct lean_results_1 _res = {v___y_641_, v_tag_692_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBoolDiseq___boxed(lean_object* v_eq_693_, lean_object* v_a_694_, lean_object* v_b_695_, lean_object* v_a_696_, lean_object* v_a_697_, lean_object* v_a_698_, lean_object* v_a_699_, lean_object* v_a_700_, lean_object* v_a_701_, lean_object* v_a_702_, lean_object* v_a_703_, lean_object* v_a_704_, lean_object* v_a_705_, lean_object* v_a_706_){
_start:
{
lean_object* v_res_707_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBoolDiseq(v_eq_693_, v_a_694_, v_b_695_, v_a_696_, v_a_697_, v_a_698_, v_a_699_, v_a_700_, v_a_701_, v_a_702_, v_a_703_, v_a_704_, v_a_705_);
v_res_707_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_707_, 0, _res.v0);
}
lean_dec(v_a_705_);
lean_dec_ref(v_a_704_);
lean_dec(v_a_703_);
lean_dec_ref(v_a_702_);
lean_dec(v_a_701_);
lean_dec_ref(v_a_700_);
lean_dec(v_a_699_);
lean_dec_ref(v_a_698_);
lean_dec(v_a_697_);
lean_dec(v_a_696_);
return v_res_707_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5_spec__7_spec__8(lean_object* v_msgData_708_, lean_object* v___y_709_, lean_object* v___y_710_, lean_object* v___y_711_, lean_object* v___y_712_){
_start:
{
lean_object* v___x_714_; lean_object* v_env_715_; uint8_t v___x_716_; lean_object* v_env_717_; lean_object* v___x_718_; lean_object* v_toCold_719_; lean_object* v_mctx_720_; lean_object* v_lctx_721_; lean_object* v_options_722_; lean_object* v___x_723_; lean_object* v___x_724_; uint8_t v_tag_725_; 
v___x_714_ = lean_st_ref_get(v___y_712_);
v_env_715_ = lean_ctor_get(v___x_714_, 0);
lean_inc_ref(v_env_715_);
lean_dec(v___x_714_);
v___x_716_ = 0;
v_env_717_ = l_Lean_Environment_setRecordingDeps(v_env_715_, v___x_716_);
v___x_718_ = lean_st_ref_get(v___y_710_);
v_toCold_719_ = lean_ctor_get(v___y_711_, 0);
v_mctx_720_ = lean_ctor_get(v___x_718_, 0);
lean_inc_ref(v_mctx_720_);
lean_dec(v___x_718_);
v_lctx_721_ = lean_ctor_get(v___y_709_, 2);
v_options_722_ = lean_ctor_get(v_toCold_719_, 2);
lean_inc_ref(v_options_722_);
lean_inc_ref(v_lctx_721_);
v___x_723_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_723_, 0, v_env_717_);
lean_ctor_set(v___x_723_, 1, v_mctx_720_);
lean_ctor_set(v___x_723_, 2, v_lctx_721_);
lean_ctor_set(v___x_723_, 3, v_options_722_);
v___x_724_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_724_, 0, v___x_723_);
lean_ctor_set(v___x_724_, 1, v_msgData_708_);
v_tag_725_ = 0;
struct lean_results_1 _res = {v___x_724_, v_tag_725_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5_spec__7_spec__8___boxed(lean_object* v_msgData_726_, lean_object* v___y_727_, lean_object* v___y_728_, lean_object* v___y_729_, lean_object* v___y_730_, lean_object* v___y_731_){
_start:
{
lean_object* v_res_732_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5_spec__7_spec__8(v_msgData_726_, v___y_727_, v___y_728_, v___y_729_, v___y_730_);
v_res_732_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_732_, 0, _res.v0);
}
lean_dec(v___y_730_);
lean_dec_ref(v___y_729_);
lean_dec(v___y_728_);
lean_dec_ref(v___y_727_);
return v_res_732_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5_spec__7___redArg(lean_object* v_msg_733_, lean_object* v___y_734_, lean_object* v___y_735_, lean_object* v___y_736_, lean_object* v___y_737_){
_start:
{
lean_object* v_ref_739_; lean_object* v___y_740_; uint8_t v___y_741_; lean_object* v___x_742_; uint8_t v_tag_743_; 
v_ref_739_ = lean_ctor_get(v___y_736_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5_spec__7_spec__8(v_msg_733_, v___y_734_, v___y_735_, v___y_736_, v___y_737_);
v___y_740_ = _res.v0;
v___y_741_ = _res.v1;
}
lean_inc(v_ref_739_);
v___x_742_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_742_, 0, v_ref_739_);
lean_ctor_set(v___x_742_, 1, v___y_740_);
v_tag_743_ = 1;
struct lean_results_1 _res = {v___x_742_, v_tag_743_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5_spec__7___redArg___boxed(lean_object* v_msg_744_, lean_object* v___y_745_, lean_object* v___y_746_, lean_object* v___y_747_, lean_object* v___y_748_, lean_object* v___y_749_){
_start:
{
lean_object* v_res_750_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5_spec__7___redArg(v_msg_744_, v___y_745_, v___y_746_, v___y_747_, v___y_748_);
v_res_750_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_750_, 0, _res.v0);
}
lean_dec(v___y_748_);
lean_dec_ref(v___y_747_);
lean_dec(v___y_746_);
lean_dec_ref(v___y_745_);
return v_res_750_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5___redArg(lean_object* v_ref_751_, lean_object* v_msg_752_, lean_object* v___y_753_, lean_object* v___y_754_, lean_object* v___y_755_, lean_object* v___y_756_){
_start:
{
lean_object* v_toCold_758_; lean_object* v_currRecDepth_759_; lean_object* v_ref_760_; uint16_t v_optionFlags_761_; uint8_t v_suppressElabErrors_762_; uint8_t v_checkDeprecated_763_; uint8_t v_isRecordingDeps_764_; lean_object* v_ref_765_; lean_object* v___x_766_; lean_object* v___y_767_; uint8_t v___y_768_; 
v_toCold_758_ = lean_ctor_get(v___y_755_, 0);
v_currRecDepth_759_ = lean_ctor_get(v___y_755_, 1);
v_ref_760_ = lean_ctor_get(v___y_755_, 2);
v_optionFlags_761_ = lean_ctor_get_uint16(v___y_755_, sizeof(void*)*3);
v_suppressElabErrors_762_ = lean_ctor_get_uint8(v___y_755_, sizeof(void*)*3 + 2);
v_checkDeprecated_763_ = lean_ctor_get_uint8(v___y_755_, sizeof(void*)*3 + 3);
v_isRecordingDeps_764_ = lean_ctor_get_uint8(v___y_755_, sizeof(void*)*3 + 4);
v_ref_765_ = l_Lean_replaceRef(v_ref_751_, v_ref_760_);
lean_inc(v_currRecDepth_759_);
lean_inc_ref(v_toCold_758_);
v___x_766_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_766_, 0, v_toCold_758_);
lean_ctor_set(v___x_766_, 1, v_currRecDepth_759_);
lean_ctor_set(v___x_766_, 2, v_ref_765_);
lean_ctor_set_uint16(v___x_766_, sizeof(void*)*3, v_optionFlags_761_);
lean_ctor_set_uint8(v___x_766_, sizeof(void*)*3 + 2, v_suppressElabErrors_762_);
lean_ctor_set_uint8(v___x_766_, sizeof(void*)*3 + 3, v_checkDeprecated_763_);
lean_ctor_set_uint8(v___x_766_, sizeof(void*)*3 + 4, v_isRecordingDeps_764_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5_spec__7___redArg(v_msg_752_, v___y_753_, v___y_754_, v___x_766_, v___y_756_);
v___y_767_ = _res.v0;
v___y_768_ = _res.v1;
}
lean_dec_ref_known(v___x_766_, 3);
struct lean_results_1 _res = {v___y_767_, v___y_768_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5___redArg___boxed(lean_object* v_ref_769_, lean_object* v_msg_770_, lean_object* v___y_771_, lean_object* v___y_772_, lean_object* v___y_773_, lean_object* v___y_774_, lean_object* v___y_775_){
_start:
{
lean_object* v_res_776_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5___redArg(v_ref_769_, v_msg_770_, v___y_771_, v___y_772_, v___y_773_, v___y_774_);
v_res_776_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_776_, 0, _res.v0);
}
lean_dec(v___y_774_);
lean_dec_ref(v___y_773_);
lean_dec(v___y_772_);
lean_dec_ref(v___y_771_);
lean_dec(v_ref_769_);
return v_res_776_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__0(void){
_start:
{
lean_object* v___x_777_; 
v___x_777_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_777_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__1(void){
_start:
{
lean_object* v___x_778_; lean_object* v___x_779_; 
v___x_778_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__0);
v___x_779_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_779_, 0, v___x_778_);
return v___x_779_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__2(void){
_start:
{
lean_object* v___x_780_; lean_object* v___x_781_; lean_object* v___x_782_; 
v___x_780_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__1);
v___x_781_ = lean_unsigned_to_nat(0u);
v___x_782_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_782_, 0, v___x_781_);
lean_ctor_set(v___x_782_, 1, v___x_781_);
lean_ctor_set(v___x_782_, 2, v___x_781_);
lean_ctor_set(v___x_782_, 3, v___x_781_);
lean_ctor_set(v___x_782_, 4, v___x_780_);
lean_ctor_set(v___x_782_, 5, v___x_780_);
lean_ctor_set(v___x_782_, 6, v___x_780_);
lean_ctor_set(v___x_782_, 7, v___x_780_);
lean_ctor_set(v___x_782_, 8, v___x_780_);
lean_ctor_set(v___x_782_, 9, v___x_780_);
lean_ctor_set(v___x_782_, 10, v___x_780_);
return v___x_782_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__3(void){
_start:
{
lean_object* v___x_783_; lean_object* v___x_784_; lean_object* v___x_785_; 
v___x_783_ = lean_unsigned_to_nat(32u);
v___x_784_ = lean_mk_empty_array_with_capacity(v___x_783_);
v___x_785_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_785_, 0, v___x_784_);
return v___x_785_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__4(void){
_start:
{
size_t v___x_786_; lean_object* v___x_787_; lean_object* v___x_788_; lean_object* v___x_789_; lean_object* v___x_790_; lean_object* v___x_791_; 
v___x_786_ = ((size_t)5ULL);
v___x_787_ = lean_unsigned_to_nat(0u);
v___x_788_ = lean_unsigned_to_nat(32u);
v___x_789_ = lean_mk_empty_array_with_capacity(v___x_788_);
v___x_790_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__3);
v___x_791_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_791_, 0, v___x_790_);
lean_ctor_set(v___x_791_, 1, v___x_789_);
lean_ctor_set(v___x_791_, 2, v___x_787_);
lean_ctor_set(v___x_791_, 3, v___x_787_);
lean_ctor_set_usize(v___x_791_, 4, v___x_786_);
return v___x_791_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__5(void){
_start:
{
lean_object* v___x_792_; lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; 
v___x_792_ = lean_box(1);
v___x_793_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__4);
v___x_794_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__1);
v___x_795_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_795_, 0, v___x_794_);
lean_ctor_set(v___x_795_, 1, v___x_793_);
lean_ctor_set(v___x_795_, 2, v___x_792_);
return v___x_795_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__7(void){
_start:
{
lean_object* v___x_797_; lean_object* v___x_798_; 
v___x_797_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__6));
v___x_798_ = l_Lean_stringToMessageData(v___x_797_);
return v___x_798_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__9(void){
_start:
{
lean_object* v___x_800_; lean_object* v___x_801_; 
v___x_800_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__8));
v___x_801_ = l_Lean_stringToMessageData(v___x_800_);
return v___x_801_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__11(void){
_start:
{
lean_object* v___x_803_; lean_object* v___x_804_; 
v___x_803_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__10));
v___x_804_ = l_Lean_stringToMessageData(v___x_803_);
return v___x_804_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__13(void){
_start:
{
lean_object* v___x_806_; lean_object* v___x_807_; 
v___x_806_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__12));
v___x_807_ = l_Lean_stringToMessageData(v___x_806_);
return v___x_807_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__15(void){
_start:
{
lean_object* v___x_809_; lean_object* v___x_810_; 
v___x_809_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__14));
v___x_810_ = l_Lean_stringToMessageData(v___x_809_);
return v___x_810_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__17(void){
_start:
{
lean_object* v___x_812_; lean_object* v___x_813_; 
v___x_812_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__16));
v___x_813_ = l_Lean_stringToMessageData(v___x_812_);
return v___x_813_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__19(void){
_start:
{
lean_object* v___x_815_; lean_object* v___x_816_; 
v___x_815_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__18));
v___x_816_ = l_Lean_stringToMessageData(v___x_815_);
return v___x_816_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__21(void){
_start:
{
lean_object* v___x_818_; lean_object* v___x_819_; 
v___x_818_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__20));
v___x_819_ = l_Lean_stringToMessageData(v___x_818_);
return v___x_819_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__23(void){
_start:
{
lean_object* v___x_821_; lean_object* v___x_822_; 
v___x_821_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__22));
v___x_822_ = l_Lean_stringToMessageData(v___x_821_);
return v___x_822_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__25(void){
_start:
{
lean_object* v___x_824_; lean_object* v___x_825_; 
v___x_824_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__24));
v___x_825_ = l_Lean_stringToMessageData(v___x_824_);
return v___x_825_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__27(void){
_start:
{
lean_object* v___x_827_; lean_object* v___x_828_; 
v___x_827_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__26));
v___x_828_ = l_Lean_stringToMessageData(v___x_827_);
return v___x_828_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg(lean_object* v_msg_829_, lean_object* v_declHint_830_, lean_object* v___y_831_){
_start:
{
lean_object* v___x_833_; lean_object* v___x_834_; lean_object* v_env_835_; uint8_t v___x_836_; 
v___x_833_ = lean_box(0);
v___x_834_ = lean_st_ref_get(v___y_831_);
v_env_835_ = lean_ctor_get(v___x_834_, 0);
lean_inc_ref(v_env_835_);
lean_dec(v___x_834_);
v___x_836_ = l_Lean_Name_isAnonymous(v_declHint_830_);
if (v___x_836_ == 0)
{
uint8_t v_isExporting_837_; 
v_isExporting_837_ = lean_ctor_get_uint8(v_env_835_, sizeof(void*)*13);
if (v_isExporting_837_ == 0)
{
uint8_t v_tag_838_; 
lean_dec_ref(v_env_835_);
lean_dec(v_declHint_830_);
v_tag_838_ = 0;
struct lean_results_1 _res = {v_msg_829_, v_tag_838_};
return _res;
}
else
{
lean_object* v___x_839_; uint8_t v___x_840_; 
lean_inc_ref(v_env_835_);
v___x_839_ = l_Lean_Environment_setExporting(v_env_835_, v___x_836_);
v___x_840_ = l_Lean_Environment_contains(v___x_839_, v_declHint_830_, v_isExporting_837_);
if (v___x_840_ == 0)
{
uint8_t v_tag_841_; 
lean_dec_ref(v___x_839_);
lean_dec_ref(v_env_835_);
lean_dec(v_declHint_830_);
v_tag_841_ = 0;
struct lean_results_1 _res = {v_msg_829_, v_tag_841_};
return _res;
}
else
{
lean_object* v___x_842_; lean_object* v___x_843_; lean_object* v___x_844_; lean_object* v___x_845_; lean_object* v___x_846_; lean_object* v_c_847_; lean_object* v___x_848_; 
v___x_842_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__2);
v___x_843_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__5, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__5_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__5);
v___x_844_ = l_Lean_Options_empty;
lean_inc_ref(v___x_839_);
v___x_845_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_845_, 0, v___x_839_);
lean_ctor_set(v___x_845_, 1, v___x_842_);
lean_ctor_set(v___x_845_, 2, v___x_843_);
lean_ctor_set(v___x_845_, 3, v___x_844_);
lean_inc(v_declHint_830_);
v___x_846_ = l_Lean_MessageData_ofConstName(v_declHint_830_, v___x_836_);
v_c_847_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_847_, 0, v___x_845_);
lean_ctor_set(v_c_847_, 1, v___x_846_);
v___x_848_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_839_, v_declHint_830_);
lean_dec_ref(v___x_839_);
if (!lean_is_scalar(v___x_848_))
{
lean_object* v_val_856_; lean_object* v___x_857_; lean_object* v_modules_858_; lean_object* v_moduleNames_859_; lean_object* v_mod_860_; uint8_t v___x_873_; 
v_val_856_ = lean_ctor_get(v___x_848_, 0);
lean_inc(v_val_856_);
lean_dec_ref_known(v___x_848_, 1);
v___x_857_ = l_Lean_Environment_header(v_env_835_);
lean_dec_ref(v_env_835_);
v_modules_858_ = lean_ctor_get(v___x_857_, 3);
lean_inc_ref(v_modules_858_);
v_moduleNames_859_ = lean_ctor_get(v___x_857_, 4);
lean_inc_ref(v_moduleNames_859_);
lean_dec_ref(v___x_857_);
v_mod_860_ = lean_array_get(v___x_833_, v_moduleNames_859_, v_val_856_);
lean_dec_ref(v_moduleNames_859_);
v___x_873_ = l_Lean_isPrivateName(v_declHint_830_);
lean_dec(v_declHint_830_);
if (v___x_873_ == 0)
{
lean_object* v___x_874_; uint8_t v___x_875_; 
v___x_874_ = lean_array_get_size(v_modules_858_);
v___x_875_ = lean_nat_dec_lt(v_val_856_, v___x_874_);
if (v___x_875_ == 0)
{
lean_dec_ref(v_modules_858_);
lean_dec(v_val_856_);
goto v___jp_861_;
}
else
{
lean_object* v___x_876_; lean_object* v_toImport_877_; uint8_t v_isExported_878_; 
v___x_876_ = lean_array_fget(v_modules_858_, v_val_856_);
lean_dec(v_val_856_);
lean_dec_ref(v_modules_858_);
v_toImport_877_ = lean_ctor_get(v___x_876_, 0);
lean_inc_ref(v_toImport_877_);
lean_dec(v___x_876_);
v_isExported_878_ = lean_ctor_get_uint8(v_toImport_877_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_877_);
if (v_isExported_878_ == 0)
{
goto v___jp_861_;
}
else
{
lean_object* v___x_879_; lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v___x_882_; lean_object* v___x_883_; lean_object* v___x_884_; lean_object* v___x_885_; lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; uint8_t v_tag_892_; 
v___x_879_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__17, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__17_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__17);
v___x_880_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_880_, 0, v___x_879_);
lean_ctor_set(v___x_880_, 1, v_c_847_);
v___x_881_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__19, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__19_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__19);
v___x_882_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_882_, 0, v___x_880_);
lean_ctor_set(v___x_882_, 1, v___x_881_);
v___x_883_ = l_Lean_MessageData_ofName(v_mod_860_);
lean_inc_ref(v___x_883_);
v___x_884_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_884_, 0, v___x_882_);
lean_ctor_set(v___x_884_, 1, v___x_883_);
v___x_885_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__21, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__21_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__21);
v___x_886_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_886_, 0, v___x_884_);
lean_ctor_set(v___x_886_, 1, v___x_885_);
v___x_887_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_887_, 0, v___x_886_);
lean_ctor_set(v___x_887_, 1, v___x_883_);
v___x_888_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__23, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__23_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__23);
v___x_889_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_889_, 0, v___x_887_);
lean_ctor_set(v___x_889_, 1, v___x_888_);
v___x_890_ = l_Lean_MessageData_note(v___x_889_);
v___x_891_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_891_, 0, v_msg_829_);
lean_ctor_set(v___x_891_, 1, v___x_890_);
v_tag_892_ = 0;
struct lean_results_1 _res = {v___x_891_, v_tag_892_};
return _res;
}
}
}
else
{
lean_object* v___x_893_; lean_object* v___x_894_; lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___x_898_; lean_object* v___x_899_; lean_object* v___x_900_; lean_object* v___x_901_; lean_object* v___x_902_; uint8_t v_tag_903_; 
lean_dec_ref(v_modules_858_);
lean_dec(v_val_856_);
v___x_893_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__7);
v___x_894_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_894_, 0, v___x_893_);
lean_ctor_set(v___x_894_, 1, v_c_847_);
v___x_895_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__25, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__25_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__25);
v___x_896_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_896_, 0, v___x_894_);
lean_ctor_set(v___x_896_, 1, v___x_895_);
v___x_897_ = l_Lean_MessageData_ofName(v_mod_860_);
v___x_898_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_898_, 0, v___x_896_);
lean_ctor_set(v___x_898_, 1, v___x_897_);
v___x_899_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__27, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__27_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__27);
v___x_900_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_900_, 0, v___x_898_);
lean_ctor_set(v___x_900_, 1, v___x_899_);
v___x_901_ = l_Lean_MessageData_note(v___x_900_);
v___x_902_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_902_, 0, v_msg_829_);
lean_ctor_set(v___x_902_, 1, v___x_901_);
v_tag_903_ = 0;
struct lean_results_1 _res = {v___x_902_, v_tag_903_};
return _res;
}
v___jp_861_:
{
lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; lean_object* v___x_865_; lean_object* v___x_866_; lean_object* v___x_867_; lean_object* v___x_868_; lean_object* v___x_869_; lean_object* v___x_870_; lean_object* v___x_871_; uint8_t v_tag_872_; 
v___x_862_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__11, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__11_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__11);
v___x_863_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_863_, 0, v___x_862_);
lean_ctor_set(v___x_863_, 1, v_c_847_);
v___x_864_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__13, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__13_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__13);
v___x_865_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_865_, 0, v___x_863_);
lean_ctor_set(v___x_865_, 1, v___x_864_);
v___x_866_ = l_Lean_MessageData_ofName(v_mod_860_);
v___x_867_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_867_, 0, v___x_865_);
lean_ctor_set(v___x_867_, 1, v___x_866_);
v___x_868_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__15);
v___x_869_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_869_, 0, v___x_867_);
lean_ctor_set(v___x_869_, 1, v___x_868_);
v___x_870_ = l_Lean_MessageData_note(v___x_869_);
v___x_871_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_871_, 0, v_msg_829_);
lean_ctor_set(v___x_871_, 1, v___x_870_);
v_tag_872_ = 0;
struct lean_results_1 _res = {v___x_871_, v_tag_872_};
return _res;
}
}
else
{
lean_object* v___x_849_; lean_object* v___x_850_; lean_object* v___x_851_; lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___x_854_; uint8_t v_tag_855_; 
lean_dec_ref(v_env_835_);
lean_dec(v_declHint_830_);
v___x_849_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__7);
v___x_850_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_850_, 0, v___x_849_);
lean_ctor_set(v___x_850_, 1, v_c_847_);
v___x_851_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__9, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__9_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__9);
v___x_852_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_852_, 0, v___x_850_);
lean_ctor_set(v___x_852_, 1, v___x_851_);
v___x_853_ = l_Lean_MessageData_note(v___x_852_);
v___x_854_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_854_, 0, v_msg_829_);
lean_ctor_set(v___x_854_, 1, v___x_853_);
v_tag_855_ = 0;
struct lean_results_1 _res = {v___x_854_, v_tag_855_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_904_; 
lean_dec_ref(v_env_835_);
lean_dec(v_declHint_830_);
v_tag_904_ = 0;
struct lean_results_1 _res = {v_msg_829_, v_tag_904_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___boxed(lean_object* v_msg_905_, lean_object* v_declHint_906_, lean_object* v___y_907_, lean_object* v___y_908_){
_start:
{
lean_object* v_res_909_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg(v_msg_905_, v_declHint_906_, v___y_907_);
v_res_909_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_909_, 0, _res.v0);
}
lean_dec(v___y_907_);
return v_res_909_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4(lean_object* v_msg_910_, lean_object* v_declHint_911_, lean_object* v___y_912_, lean_object* v___y_913_, lean_object* v___y_914_, lean_object* v___y_915_){
_start:
{
lean_object* v___y_917_; uint8_t v___y_918_; lean_object* v___x_919_; lean_object* v___x_920_; uint8_t v_tag_921_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg(v_msg_910_, v_declHint_911_, v___y_915_);
v___y_917_ = _res.v0;
v___y_918_ = _res.v1;
}
v___x_919_ = l_Lean_unknownIdentifierMessageTag;
v___x_920_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_920_, 0, v___x_919_);
lean_ctor_set(v___x_920_, 1, v___y_917_);
v_tag_921_ = 0;
struct lean_results_1 _res = {v___x_920_, v_tag_921_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___boxed(lean_object* v_msg_922_, lean_object* v_declHint_923_, lean_object* v___y_924_, lean_object* v___y_925_, lean_object* v___y_926_, lean_object* v___y_927_, lean_object* v___y_928_){
_start:
{
lean_object* v_res_929_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4(v_msg_922_, v_declHint_923_, v___y_924_, v___y_925_, v___y_926_, v___y_927_);
v_res_929_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_929_, 0, _res.v0);
}
lean_dec(v___y_927_);
lean_dec_ref(v___y_926_);
lean_dec(v___y_925_);
lean_dec_ref(v___y_924_);
return v_res_929_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3___redArg(lean_object* v_ref_930_, lean_object* v_msg_931_, lean_object* v_declHint_932_, lean_object* v___y_933_, lean_object* v___y_934_, lean_object* v___y_935_, lean_object* v___y_936_){
_start:
{
lean_object* v___y_938_; uint8_t v___y_939_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4(v_msg_931_, v_declHint_932_, v___y_933_, v___y_934_, v___y_935_, v___y_936_);
v___y_938_ = _res.v0;
v___y_939_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5___redArg(v_ref_930_, v___y_938_, v___y_933_, v___y_934_, v___y_935_, v___y_936_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3___redArg___boxed(lean_object* v_ref_942_, lean_object* v_msg_943_, lean_object* v_declHint_944_, lean_object* v___y_945_, lean_object* v___y_946_, lean_object* v___y_947_, lean_object* v___y_948_, lean_object* v___y_949_){
_start:
{
lean_object* v_res_950_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3___redArg(v_ref_942_, v_msg_943_, v_declHint_944_, v___y_945_, v___y_946_, v___y_947_, v___y_948_);
v_res_950_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_950_, 0, _res.v0);
}
lean_dec(v___y_948_);
lean_dec_ref(v___y_947_);
lean_dec(v___y_946_);
lean_dec_ref(v___y_945_);
lean_dec(v_ref_942_);
return v_res_950_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2___redArg___closed__1(void){
_start:
{
lean_object* v___x_952_; lean_object* v___x_953_; 
v___x_952_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2___redArg___closed__0));
v___x_953_ = l_Lean_stringToMessageData(v___x_952_);
return v___x_953_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2___redArg___closed__3(void){
_start:
{
lean_object* v___x_955_; lean_object* v___x_956_; 
v___x_955_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2___redArg___closed__2));
v___x_956_ = l_Lean_stringToMessageData(v___x_955_);
return v___x_956_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_ref_957_, lean_object* v_constName_958_, lean_object* v___y_959_, lean_object* v___y_960_, lean_object* v___y_961_, lean_object* v___y_962_){
_start:
{
lean_object* v___x_964_; uint8_t v___x_965_; lean_object* v___x_966_; lean_object* v___x_967_; lean_object* v___x_968_; lean_object* v___x_969_; 
v___x_964_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2___redArg___closed__1);
v___x_965_ = 0;
lean_inc(v_constName_958_);
v___x_966_ = l_Lean_MessageData_ofConstName(v_constName_958_, v___x_965_);
v___x_967_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_967_, 0, v___x_964_);
lean_ctor_set(v___x_967_, 1, v___x_966_);
v___x_968_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2___redArg___closed__3);
v___x_969_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_969_, 0, v___x_967_);
lean_ctor_set(v___x_969_, 1, v___x_968_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3___redArg(v_ref_957_, v___x_969_, v_constName_958_, v___y_959_, v___y_960_, v___y_961_, v___y_962_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_ref_972_, lean_object* v_constName_973_, lean_object* v___y_974_, lean_object* v___y_975_, lean_object* v___y_976_, lean_object* v___y_977_, lean_object* v___y_978_){
_start:
{
lean_object* v_res_979_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2___redArg(v_ref_972_, v_constName_973_, v___y_974_, v___y_975_, v___y_976_, v___y_977_);
v_res_979_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_979_, 0, _res.v0);
}
lean_dec(v___y_977_);
lean_dec_ref(v___y_976_);
lean_dec(v___y_975_);
lean_dec_ref(v___y_974_);
lean_dec(v_ref_972_);
return v_res_979_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1___redArg(lean_object* v_constName_980_, lean_object* v___y_981_, lean_object* v___y_982_, lean_object* v___y_983_, lean_object* v___y_984_){
_start:
{
lean_object* v_ref_986_; 
v_ref_986_ = lean_ctor_get(v___y_983_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2___redArg(v_ref_986_, v_constName_980_, v___y_981_, v___y_982_, v___y_983_, v___y_984_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_constName_989_, lean_object* v___y_990_, lean_object* v___y_991_, lean_object* v___y_992_, lean_object* v___y_993_, lean_object* v___y_994_){
_start:
{
lean_object* v_res_995_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1___redArg(v_constName_989_, v___y_990_, v___y_991_, v___y_992_, v___y_993_);
v_res_995_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_995_, 0, _res.v0);
}
lean_dec(v___y_993_);
lean_dec_ref(v___y_992_);
lean_dec(v___y_991_);
lean_dec_ref(v___y_990_);
return v_res_995_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0(lean_object* v_constName_996_, lean_object* v___y_997_, lean_object* v___y_998_, lean_object* v___y_999_, lean_object* v___y_1000_){
_start:
{
lean_object* v___x_1002_; lean_object* v_env_1003_; uint8_t v___x_1004_; lean_object* v___x_1005_; 
v___x_1002_ = lean_st_ref_get(v___y_1000_);
v_env_1003_ = lean_ctor_get(v___x_1002_, 0);
lean_inc_ref(v_env_1003_);
lean_dec(v___x_1002_);
v___x_1004_ = 0;
v___x_1005_ = l_Lean_Environment_find_x3f(v_env_1003_, v_constName_996_, v___x_1004_);
lean_dec_ref(v_env_1003_);
if (!lean_is_scalar(v___x_1005_))
{
lean_object* v_val_1008_; uint8_t v_tag_1009_; 
lean_dec(v_constName_996_);
v_val_1008_ = lean_ctor_get(v___x_1005_, 0);
lean_inc(v_val_1008_);
lean_dec_ref_known(v___x_1005_, 1);
v_tag_1009_ = 0;
struct lean_results_1 _res = {v_val_1008_, v_tag_1009_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1___redArg(v_constName_996_, v___y_997_, v___y_998_, v___y_999_, v___y_1000_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0___boxed(lean_object* v_constName_1010_, lean_object* v___y_1011_, lean_object* v___y_1012_, lean_object* v___y_1013_, lean_object* v___y_1014_, lean_object* v___y_1015_){
_start:
{
lean_object* v_res_1016_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0(v_constName_1010_, v___y_1011_, v___y_1012_, v___y_1013_, v___y_1014_);
v_res_1016_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1016_, 0, _res.v0);
}
lean_dec(v___y_1014_);
lean_dec_ref(v___y_1013_);
lean_dec(v___y_1012_);
lean_dec_ref(v___y_1011_);
return v_res_1016_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0(lean_object* v_declName_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_, lean_object* v___y_1020_, lean_object* v___y_1021_){
_start:
{
lean_object* v___y_1023_; uint8_t v___y_1024_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0(v_declName_1017_, v___y_1018_, v___y_1019_, v___y_1020_, v___y_1021_);
v___y_1023_ = _res.v0;
v___y_1024_ = _res.v1;
}
if (v___y_1024_ == 0)
{
if (lean_obj_tag(v___y_1023_) == 5)
{
lean_object* v_val_1025_; uint8_t v_hasLargeElim_1026_; uint8_t v_tag_1027_; lean_object* v___x_1028_; 
v_val_1025_ = lean_ctor_get(v___y_1023_, 0);
lean_inc_ref(v_val_1025_);
lean_dec_ref_known(v___y_1023_, 1);
v_hasLargeElim_1026_ = lean_ctor_get_uint8(v_val_1025_, sizeof(void*)*6 + 6);
lean_dec_ref(v_val_1025_);
v_tag_1027_ = 0;
v___x_1028_ = lean_box(v_hasLargeElim_1026_);
struct lean_results_1 _res = {v___x_1028_, v_tag_1027_};
return _res;
}
else
{
uint8_t v___x_1029_; uint8_t v_tag_1030_; lean_object* v___x_1031_; 
lean_dec(v___y_1023_);
v___x_1029_ = 0;
v_tag_1030_ = 0;
v___x_1031_ = lean_box(v___x_1029_);
struct lean_results_1 _res = {v___x_1031_, v_tag_1030_};
return _res;
}
}
else
{
uint8_t v_tag_1032_; 
v_tag_1032_ = 1;
struct lean_results_1 _res = {v___y_1023_, v_tag_1032_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0___boxed(lean_object* v_declName_1033_, lean_object* v___y_1034_, lean_object* v___y_1035_, lean_object* v___y_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_){
_start:
{
lean_object* v_res_1039_; 
{
struct lean_results_1 _res = l_Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0(v_declName_1033_, v___y_1034_, v___y_1035_, v___y_1036_, v___y_1037_);
v_res_1039_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1039_, 0, _res.v0);
}
lean_dec(v___y_1037_);
lean_dec_ref(v___y_1036_);
lean_dec(v___y_1035_);
lean_dec_ref(v___y_1034_);
return v_res_1039_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp(lean_object* v_e_1040_, lean_object* v_a_1041_, lean_object* v_a_1042_, lean_object* v_a_1043_, lean_object* v_a_1044_){
_start:
{
lean_object* v___y_1046_; uint8_t v___y_1047_; 
{
struct lean_results_1 _res = l_Lean_Meta_isConstructorAppCore_x3f___redArg(v_e_1040_, v_a_1044_);
v___y_1046_ = _res.v0;
v___y_1047_ = _res.v1;
}
if (v___y_1047_ == 0)
{
if (lean_obj_tag(v___y_1046_) == 1)
{
lean_object* v_val_1048_; lean_object* v_induct_1049_; 
v_val_1048_ = lean_ctor_get(v___y_1046_, 0);
lean_inc(v_val_1048_);
lean_dec_ref_known(v___y_1046_, 1);
v_induct_1049_ = lean_ctor_get(v_val_1048_, 1);
lean_inc(v_induct_1049_);
lean_dec(v_val_1048_);
return l_Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0(v_induct_1049_, v_a_1041_, v_a_1042_, v_a_1043_, v_a_1044_);
}
else
{
uint8_t v___x_1052_; uint8_t v_tag_1053_; lean_object* v___x_1054_; 
lean_dec(v___y_1046_);
v___x_1052_ = 0;
v_tag_1053_ = 0;
v___x_1054_ = lean_box(v___x_1052_);
struct lean_results_1 _res = {v___x_1054_, v_tag_1053_};
return _res;
}
}
else
{
uint8_t v_tag_1055_; 
v_tag_1055_ = 1;
struct lean_results_1 _res = {v___y_1046_, v_tag_1055_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp___boxed(lean_object* v_e_1056_, lean_object* v_a_1057_, lean_object* v_a_1058_, lean_object* v_a_1059_, lean_object* v_a_1060_, lean_object* v_a_1061_){
_start:
{
lean_object* v_res_1062_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp(v_e_1056_, v_a_1057_, v_a_1058_, v_a_1059_, v_a_1060_);
v_res_1062_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1062_, 0, _res.v0);
}
lean_dec(v_a_1060_);
lean_dec_ref(v_a_1059_);
lean_dec(v_a_1058_);
lean_dec_ref(v_a_1057_);
lean_dec_ref(v_e_1056_);
return v_res_1062_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_1063_, lean_object* v_constName_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1___redArg(v_constName_1064_, v___y_1065_, v___y_1066_, v___y_1067_, v___y_1068_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_1072_, lean_object* v_constName_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_){
_start:
{
lean_object* v_res_1079_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1(v_00_u03b1_1072_, v_constName_1073_, v___y_1074_, v___y_1075_, v___y_1076_, v___y_1077_);
v_res_1079_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1079_, 0, _res.v0);
}
lean_dec(v___y_1077_);
lean_dec_ref(v___y_1076_);
lean_dec(v___y_1075_);
lean_dec_ref(v___y_1074_);
return v_res_1079_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_1080_, lean_object* v_ref_1081_, lean_object* v_constName_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_, lean_object* v___y_1086_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2___redArg(v_ref_1081_, v_constName_1082_, v___y_1083_, v___y_1084_, v___y_1085_, v___y_1086_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_1090_, lean_object* v_ref_1091_, lean_object* v_constName_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_){
_start:
{
lean_object* v_res_1098_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_1090_, v_ref_1091_, v_constName_1092_, v___y_1093_, v___y_1094_, v___y_1095_, v___y_1096_);
v_res_1098_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1098_, 0, _res.v0);
}
lean_dec(v___y_1096_);
lean_dec_ref(v___y_1095_);
lean_dec(v___y_1094_);
lean_dec_ref(v___y_1093_);
lean_dec(v_ref_1091_);
return v_res_1098_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3(lean_object* v_00_u03b1_1099_, lean_object* v_ref_1100_, lean_object* v_msg_1101_, lean_object* v_declHint_1102_, lean_object* v___y_1103_, lean_object* v___y_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3___redArg(v_ref_1100_, v_msg_1101_, v_declHint_1102_, v___y_1103_, v___y_1104_, v___y_1105_, v___y_1106_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3___boxed(lean_object* v_00_u03b1_1110_, lean_object* v_ref_1111_, lean_object* v_msg_1112_, lean_object* v_declHint_1113_, lean_object* v___y_1114_, lean_object* v___y_1115_, lean_object* v___y_1116_, lean_object* v___y_1117_, lean_object* v___y_1118_){
_start:
{
lean_object* v_res_1119_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3(v_00_u03b1_1110_, v_ref_1111_, v_msg_1112_, v_declHint_1113_, v___y_1114_, v___y_1115_, v___y_1116_, v___y_1117_);
v_res_1119_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1119_, 0, _res.v0);
}
lean_dec(v___y_1117_);
lean_dec_ref(v___y_1116_);
lean_dec(v___y_1115_);
lean_dec_ref(v___y_1114_);
lean_dec(v_ref_1111_);
return v_res_1119_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5(lean_object* v_msg_1120_, lean_object* v_declHint_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg(v_msg_1120_, v_declHint_1121_, v___y_1125_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___boxed(lean_object* v_msg_1129_, lean_object* v_declHint_1130_, lean_object* v___y_1131_, lean_object* v___y_1132_, lean_object* v___y_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_){
_start:
{
lean_object* v_res_1136_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5(v_msg_1129_, v_declHint_1130_, v___y_1131_, v___y_1132_, v___y_1133_, v___y_1134_);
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
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5(lean_object* v_00_u03b1_1137_, lean_object* v_ref_1138_, lean_object* v_msg_1139_, lean_object* v___y_1140_, lean_object* v___y_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5___redArg(v_ref_1138_, v_msg_1139_, v___y_1140_, v___y_1141_, v___y_1142_, v___y_1143_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5___boxed(lean_object* v_00_u03b1_1147_, lean_object* v_ref_1148_, lean_object* v_msg_1149_, lean_object* v___y_1150_, lean_object* v___y_1151_, lean_object* v___y_1152_, lean_object* v___y_1153_, lean_object* v___y_1154_){
_start:
{
lean_object* v_res_1155_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5(v_00_u03b1_1147_, v_ref_1148_, v_msg_1149_, v___y_1150_, v___y_1151_, v___y_1152_, v___y_1153_);
v_res_1155_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1155_, 0, _res.v0);
}
lean_dec(v___y_1153_);
lean_dec_ref(v___y_1152_);
lean_dec(v___y_1151_);
lean_dec_ref(v___y_1150_);
lean_dec(v_ref_1148_);
return v_res_1155_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5_spec__7(lean_object* v_00_u03b1_1156_, lean_object* v_msg_1157_, lean_object* v___y_1158_, lean_object* v___y_1159_, lean_object* v___y_1160_, lean_object* v___y_1161_){
_start:
{
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5_spec__7___redArg(v_msg_1157_, v___y_1158_, v___y_1159_, v___y_1160_, v___y_1161_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5_spec__7___boxed(lean_object* v_00_u03b1_1165_, lean_object* v_msg_1166_, lean_object* v___y_1167_, lean_object* v___y_1168_, lean_object* v___y_1169_, lean_object* v___y_1170_, lean_object* v___y_1171_){
_start:
{
lean_object* v_res_1172_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5_spec__7(v_00_u03b1_1165_, v_msg_1166_, v___y_1167_, v___y_1168_, v___y_1169_, v___y_1170_);
v_res_1172_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1172_, 0, _res.v0);
}
lean_dec(v___y_1170_);
lean_dec_ref(v___y_1169_);
lean_dec(v___y_1168_);
lean_dec_ref(v___y_1167_);
return v_res_1172_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateEqUp___lam__0(uint8_t v_a_1173_, uint8_t v___x_1174_, lean_object* v_self_1175_, lean_object* v_arg_1176_, lean_object* v_arg_1177_, lean_object* v_self_1178_, lean_object* v_hab_1179_, lean_object* v___y_1180_, lean_object* v___y_1181_, lean_object* v___y_1182_, lean_object* v___y_1183_, lean_object* v___y_1184_, lean_object* v___y_1185_, lean_object* v___y_1186_, lean_object* v___y_1187_, lean_object* v___y_1188_, lean_object* v___y_1189_){
_start:
{
lean_object* v_hf_1192_; lean_object* v___y_1193_; lean_object* v___y_1194_; lean_object* v___y_1195_; lean_object* v___y_1196_; lean_object* v___y_1197_; lean_object* v___y_1221_; uint8_t v___y_1222_; 
lean_inc_ref(v_self_1175_);
lean_inc_ref(v_arg_1176_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_hasSameType(v_arg_1176_, v_self_1175_, v___y_1186_, v___y_1187_, v___y_1188_, v___y_1189_);
v___y_1221_ = _res.v0;
v___y_1222_ = _res.v1;
}
if (v___y_1222_ == 0)
{
lean_object* v___y_1223_; uint8_t v___y_1224_; 
lean_inc_ref(v_self_1178_);
lean_inc_ref(v_arg_1177_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_hasSameType(v_arg_1177_, v_self_1178_, v___y_1186_, v___y_1187_, v___y_1188_, v___y_1189_);
v___y_1223_ = _res.v0;
v___y_1224_ = _res.v1;
}
if (v___y_1224_ == 0)
{
uint8_t v___x_1225_; 
v___x_1225_ = lean_unbox(v___y_1221_);
lean_dec(v___y_1221_);
if (v___x_1225_ == 1)
{
uint8_t v___x_1226_; 
v___x_1226_ = lean_unbox(v___y_1223_);
lean_dec(v___y_1223_);
if (v___x_1226_ == 1)
{
lean_object* v___x_1227_; 
v___x_1227_ = lean_grind_mk_eq_proof(v_self_1175_, v_arg_1176_, v___y_1180_, v___y_1181_, v___y_1182_, v___y_1183_, v___y_1184_, v___y_1185_, v___y_1186_, v___y_1187_, v___y_1188_, v___y_1189_);
if (lean_ptr_tag(v___x_1227_) == 0)
{
lean_object* v_a_1228_; lean_object* v___y_1229_; uint8_t v___y_1230_; 
v_a_1228_ = lean_ctor_get(v___x_1227_, 0);
lean_inc(v_a_1228_);
lean_dec_ref_known(v___x_1227_, 1);
lean_inc_ref(v_hab_1179_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqTrans(v_a_1228_, v_hab_1179_, v___y_1186_, v___y_1187_, v___y_1188_, v___y_1189_);
v___y_1229_ = _res.v0;
v___y_1230_ = _res.v1;
}
if (v___y_1230_ == 0)
{
lean_object* v___x_1231_; 
v___x_1231_ = lean_grind_mk_eq_proof(v_arg_1177_, v_self_1178_, v___y_1180_, v___y_1181_, v___y_1182_, v___y_1183_, v___y_1184_, v___y_1185_, v___y_1186_, v___y_1187_, v___y_1188_, v___y_1189_);
if (lean_ptr_tag(v___x_1231_) == 0)
{
lean_object* v_a_1232_; lean_object* v___y_1233_; uint8_t v___y_1234_; 
v_a_1232_ = lean_ctor_get(v___x_1231_, 0);
lean_inc(v_a_1232_);
lean_dec_ref_known(v___x_1231_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqTrans(v___y_1229_, v_a_1232_, v___y_1186_, v___y_1187_, v___y_1188_, v___y_1189_);
v___y_1233_ = _res.v0;
v___y_1234_ = _res.v1;
}
if (v___y_1234_ == 0)
{
v_hf_1192_ = v___y_1233_;
v___y_1193_ = v___y_1184_;
v___y_1194_ = v___y_1186_;
v___y_1195_ = v___y_1187_;
v___y_1196_ = v___y_1188_;
v___y_1197_ = v___y_1189_;
goto v___jp_1191_;
}
else
{
lean_dec_ref(v_hab_1179_);
struct lean_results_1 _res = {v___y_1233_, v___y_1234_};
return _res;
}
}
else
{
lean_dec(v___y_1229_);
lean_dec_ref(v_hab_1179_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1231_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1231_);
lean_dec_ref(v___x_1231_);
return _res;
}
}
else
{
lean_dec_ref(v_hab_1179_);
lean_dec_ref(v_self_1178_);
lean_dec_ref(v_arg_1177_);
struct lean_results_1 _res = {v___y_1229_, v___y_1230_};
return _res;
}
}
else
{
lean_dec_ref(v_hab_1179_);
lean_dec_ref(v_self_1178_);
lean_dec_ref(v_arg_1177_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1227_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1227_);
lean_dec_ref(v___x_1227_);
return _res;
}
}
else
{
goto v___jp_1208_;
}
}
else
{
lean_dec(v___y_1223_);
goto v___jp_1208_;
}
}
else
{
uint8_t v_tag_1235_; 
lean_dec(v___y_1221_);
lean_dec_ref(v_hab_1179_);
lean_dec_ref(v_self_1178_);
lean_dec_ref(v_arg_1177_);
lean_dec_ref(v_arg_1176_);
lean_dec_ref(v_self_1175_);
v_tag_1235_ = 1;
struct lean_results_1 _res = {v___y_1223_, v_tag_1235_};
return _res;
}
}
else
{
uint8_t v_tag_1236_; 
lean_dec_ref(v_hab_1179_);
lean_dec_ref(v_self_1178_);
lean_dec_ref(v_arg_1177_);
lean_dec_ref(v_arg_1176_);
lean_dec_ref(v_self_1175_);
v_tag_1236_ = 1;
struct lean_results_1 _res = {v___y_1221_, v_tag_1236_};
return _res;
}
v___jp_1191_:
{
lean_object* v___y_1198_; uint8_t v___y_1199_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getFalseExpr___redArg(v___y_1193_);
v___y_1198_ = _res.v0;
v___y_1199_ = _res.v1;
}
if (v___y_1199_ == 0)
{
lean_object* v___y_1200_; uint8_t v___y_1201_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkNoConfusion(v___y_1198_, v_hf_1192_, v___y_1194_, v___y_1195_, v___y_1196_, v___y_1197_);
v___y_1200_ = _res.v0;
v___y_1201_ = _res.v1;
}
if (v___y_1201_ == 0)
{
lean_object* v___x_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; uint8_t v___x_1205_; lean_object* v___y_1206_; uint8_t v___y_1207_; 
v___x_1202_ = lean_unsigned_to_nat(1u);
v___x_1203_ = lean_mk_empty_array_with_capacity(v___x_1202_);
v___x_1204_ = lean_array_push(v___x_1203_, v_hab_1179_);
v___x_1205_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_1204_, v___y_1200_, v_a_1173_, v___x_1174_, v_a_1173_, v___x_1174_, v___x_1205_, v___y_1194_, v___y_1195_, v___y_1196_, v___y_1197_);
v___y_1206_ = _res.v0;
v___y_1207_ = _res.v1;
}
lean_dec_ref(v___x_1204_);
struct lean_results_1 _res = {v___y_1206_, v___y_1207_};
return _res;
}
else
{
lean_dec_ref(v_hab_1179_);
struct lean_results_1 _res = {v___y_1200_, v___y_1201_};
return _res;
}
}
else
{
lean_dec_ref(v_hf_1192_);
lean_dec_ref(v_hab_1179_);
struct lean_results_1 _res = {v___y_1198_, v___y_1199_};
return _res;
}
}
v___jp_1208_:
{
lean_object* v___x_1209_; 
v___x_1209_ = lean_grind_mk_heq_proof(v_self_1175_, v_arg_1176_, v___y_1180_, v___y_1181_, v___y_1182_, v___y_1183_, v___y_1184_, v___y_1185_, v___y_1186_, v___y_1187_, v___y_1188_, v___y_1189_);
if (lean_ptr_tag(v___x_1209_) == 0)
{
lean_object* v_a_1210_; lean_object* v___y_1211_; uint8_t v___y_1212_; 
v_a_1210_ = lean_ctor_get(v___x_1209_, 0);
lean_inc(v_a_1210_);
lean_dec_ref_known(v___x_1209_, 1);
lean_inc_ref(v_hab_1179_);
{
struct lean_results_1 _res = l_Lean_Meta_mkHEqOfEq(v_hab_1179_, v___y_1186_, v___y_1187_, v___y_1188_, v___y_1189_);
v___y_1211_ = _res.v0;
v___y_1212_ = _res.v1;
}
if (v___y_1212_ == 0)
{
lean_object* v___y_1213_; uint8_t v___y_1214_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkHEqTrans(v_a_1210_, v___y_1211_, v___y_1186_, v___y_1187_, v___y_1188_, v___y_1189_);
v___y_1213_ = _res.v0;
v___y_1214_ = _res.v1;
}
if (v___y_1214_ == 0)
{
lean_object* v___x_1215_; 
v___x_1215_ = lean_grind_mk_heq_proof(v_arg_1177_, v_self_1178_, v___y_1180_, v___y_1181_, v___y_1182_, v___y_1183_, v___y_1184_, v___y_1185_, v___y_1186_, v___y_1187_, v___y_1188_, v___y_1189_);
if (lean_ptr_tag(v___x_1215_) == 0)
{
lean_object* v_a_1216_; lean_object* v___y_1217_; uint8_t v___y_1218_; 
v_a_1216_ = lean_ctor_get(v___x_1215_, 0);
lean_inc(v_a_1216_);
lean_dec_ref_known(v___x_1215_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_mkHEqTrans(v___y_1213_, v_a_1216_, v___y_1186_, v___y_1187_, v___y_1188_, v___y_1189_);
v___y_1217_ = _res.v0;
v___y_1218_ = _res.v1;
}
if (v___y_1218_ == 0)
{
lean_object* v___y_1219_; uint8_t v___y_1220_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEqOfHEq(v___y_1217_, v___x_1174_, v___y_1186_, v___y_1187_, v___y_1188_, v___y_1189_);
v___y_1219_ = _res.v0;
v___y_1220_ = _res.v1;
}
if (v___y_1220_ == 0)
{
v_hf_1192_ = v___y_1219_;
v___y_1193_ = v___y_1184_;
v___y_1194_ = v___y_1186_;
v___y_1195_ = v___y_1187_;
v___y_1196_ = v___y_1188_;
v___y_1197_ = v___y_1189_;
goto v___jp_1191_;
}
else
{
lean_dec_ref(v_hab_1179_);
struct lean_results_1 _res = {v___y_1219_, v___y_1220_};
return _res;
}
}
else
{
lean_dec_ref(v_hab_1179_);
struct lean_results_1 _res = {v___y_1217_, v___y_1218_};
return _res;
}
}
else
{
lean_dec(v___y_1213_);
lean_dec_ref(v_hab_1179_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1215_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1215_);
lean_dec_ref(v___x_1215_);
return _res;
}
}
else
{
lean_dec_ref(v_hab_1179_);
lean_dec_ref(v_self_1178_);
lean_dec_ref(v_arg_1177_);
struct lean_results_1 _res = {v___y_1213_, v___y_1214_};
return _res;
}
}
else
{
lean_dec(v_a_1210_);
lean_dec_ref(v_hab_1179_);
lean_dec_ref(v_self_1178_);
lean_dec_ref(v_arg_1177_);
struct lean_results_1 _res = {v___y_1211_, v___y_1212_};
return _res;
}
}
else
{
lean_dec_ref(v_hab_1179_);
lean_dec_ref(v_self_1178_);
lean_dec_ref(v_arg_1177_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1209_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1209_);
lean_dec_ref(v___x_1209_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateEqUp___lam__0___boxed(lean_object** _args){
lean_object* v_a_1237_ = _args[0];
lean_object* v___x_1238_ = _args[1];
lean_object* v_self_1239_ = _args[2];
lean_object* v_arg_1240_ = _args[3];
lean_object* v_arg_1241_ = _args[4];
lean_object* v_self_1242_ = _args[5];
lean_object* v_hab_1243_ = _args[6];
lean_object* v___y_1244_ = _args[7];
lean_object* v___y_1245_ = _args[8];
lean_object* v___y_1246_ = _args[9];
lean_object* v___y_1247_ = _args[10];
lean_object* v___y_1248_ = _args[11];
lean_object* v___y_1249_ = _args[12];
lean_object* v___y_1250_ = _args[13];
lean_object* v___y_1251_ = _args[14];
lean_object* v___y_1252_ = _args[15];
lean_object* v___y_1253_ = _args[16];
lean_object* v___y_1254_ = _args[17];
_start:
{
uint8_t v_a_110679__boxed_1255_; uint8_t v___x_110680__boxed_1256_; lean_object* v_res_1257_; 
v_a_110679__boxed_1255_ = lean_unbox(v_a_1237_);
v___x_110680__boxed_1256_ = lean_unbox(v___x_1238_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateEqUp___lam__0(v_a_110679__boxed_1255_, v___x_110680__boxed_1256_, v_self_1239_, v_arg_1240_, v_arg_1241_, v_self_1242_, v_hab_1243_, v___y_1244_, v___y_1245_, v___y_1246_, v___y_1247_, v___y_1248_, v___y_1249_, v___y_1250_, v___y_1251_, v___y_1252_, v___y_1253_);
v_res_1257_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1257_, 0, _res.v0);
}
lean_dec(v___y_1253_);
lean_dec_ref(v___y_1252_);
lean_dec(v___y_1251_);
lean_dec_ref(v___y_1250_);
lean_dec(v___y_1249_);
lean_dec_ref(v___y_1248_);
lean_dec(v___y_1247_);
lean_dec_ref(v___y_1246_);
lean_dec(v___y_1245_);
lean_dec(v___y_1244_);
return v_res_1257_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_propagateEqUp_spec__0_spec__0___redArg___lam__0(lean_object* v_k_1258_, lean_object* v___y_1259_, lean_object* v___y_1260_, lean_object* v___y_1261_, lean_object* v___y_1262_, lean_object* v___y_1263_, lean_object* v___y_1264_, lean_object* v_b_1265_, lean_object* v___y_1266_, lean_object* v___y_1267_, lean_object* v___y_1268_, lean_object* v___y_1269_){
_start:
{
lean_object* v___x_1271_; 
lean_inc(v___y_1269_);
lean_inc_ref(v___y_1268_);
lean_inc(v___y_1267_);
lean_inc_ref(v___y_1266_);
lean_inc(v___y_1264_);
lean_inc_ref(v___y_1263_);
lean_inc(v___y_1262_);
lean_inc_ref(v___y_1261_);
lean_inc(v___y_1260_);
lean_inc(v___y_1259_);
v___x_1271_ = lean_apply_12(v_k_1258_, v_b_1265_, v___y_1259_, v___y_1260_, v___y_1261_, v___y_1262_, v___y_1263_, v___y_1264_, v___y_1266_, v___y_1267_, v___y_1268_, v___y_1269_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1271_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1271_);
lean_dec_ref(v___x_1271_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_propagateEqUp_spec__0_spec__0___redArg___lam__0___boxed(lean_object* v_k_1272_, lean_object* v___y_1273_, lean_object* v___y_1274_, lean_object* v___y_1275_, lean_object* v___y_1276_, lean_object* v___y_1277_, lean_object* v___y_1278_, lean_object* v_b_1279_, lean_object* v___y_1280_, lean_object* v___y_1281_, lean_object* v___y_1282_, lean_object* v___y_1283_, lean_object* v___y_1284_){
_start:
{
lean_object* v_res_1285_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_propagateEqUp_spec__0_spec__0___redArg___lam__0(v_k_1272_, v___y_1273_, v___y_1274_, v___y_1275_, v___y_1276_, v___y_1277_, v___y_1278_, v_b_1279_, v___y_1280_, v___y_1281_, v___y_1282_, v___y_1283_);
v_res_1285_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1285_, 0, _res.v0);
}
lean_dec(v___y_1283_);
lean_dec_ref(v___y_1282_);
lean_dec(v___y_1281_);
lean_dec_ref(v___y_1280_);
lean_dec(v___y_1278_);
lean_dec_ref(v___y_1277_);
lean_dec(v___y_1276_);
lean_dec_ref(v___y_1275_);
lean_dec(v___y_1274_);
lean_dec(v___y_1273_);
return v_res_1285_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_propagateEqUp_spec__0_spec__0___redArg(lean_object* v_name_1286_, uint8_t v_bi_1287_, lean_object* v_type_1288_, lean_object* v_k_1289_, uint8_t v_kind_1290_, lean_object* v___y_1291_, lean_object* v___y_1292_, lean_object* v___y_1293_, lean_object* v___y_1294_, lean_object* v___y_1295_, lean_object* v___y_1296_, lean_object* v___y_1297_, lean_object* v___y_1298_, lean_object* v___y_1299_, lean_object* v___y_1300_){
_start:
{
lean_object* v___f_1302_; lean_object* v___y_1303_; uint8_t v___y_1304_; 
lean_inc(v___y_1296_);
lean_inc_ref(v___y_1295_);
lean_inc(v___y_1294_);
lean_inc_ref(v___y_1293_);
lean_inc(v___y_1292_);
lean_inc(v___y_1291_);
v___f_1302_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_propagateEqUp_spec__0_spec__0___redArg___lam__0___boxed), 13, 7);
lean_closure_set(v___f_1302_, 0, v_k_1289_);
lean_closure_set(v___f_1302_, 1, v___y_1291_);
lean_closure_set(v___f_1302_, 2, v___y_1292_);
lean_closure_set(v___f_1302_, 3, v___y_1293_);
lean_closure_set(v___f_1302_, 4, v___y_1294_);
lean_closure_set(v___f_1302_, 5, v___y_1295_);
lean_closure_set(v___f_1302_, 6, v___y_1296_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_1286_, v_bi_1287_, v_type_1288_, v___f_1302_, v_kind_1290_, v___y_1297_, v___y_1298_, v___y_1299_, v___y_1300_);
v___y_1303_ = _res.v0;
v___y_1304_ = _res.v1;
}
if (v___y_1304_ == 0)
{
struct lean_results_1 _res = {v___y_1303_, v___y_1304_};
return _res;
}
else
{
uint8_t v_tag_1305_; 
v_tag_1305_ = 1;
struct lean_results_1 _res = {v___y_1303_, v_tag_1305_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_propagateEqUp_spec__0_spec__0___redArg___boxed(lean_object* v_name_1306_, lean_object* v_bi_1307_, lean_object* v_type_1308_, lean_object* v_k_1309_, lean_object* v_kind_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_, lean_object* v___y_1313_, lean_object* v___y_1314_, lean_object* v___y_1315_, lean_object* v___y_1316_, lean_object* v___y_1317_, lean_object* v___y_1318_, lean_object* v___y_1319_, lean_object* v___y_1320_, lean_object* v___y_1321_){
_start:
{
uint8_t v_bi_boxed_1322_; uint8_t v_kind_boxed_1323_; lean_object* v_res_1324_; 
v_bi_boxed_1322_ = lean_unbox(v_bi_1307_);
v_kind_boxed_1323_ = lean_unbox(v_kind_1310_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_propagateEqUp_spec__0_spec__0___redArg(v_name_1306_, v_bi_boxed_1322_, v_type_1308_, v_k_1309_, v_kind_boxed_1323_, v___y_1311_, v___y_1312_, v___y_1313_, v___y_1314_, v___y_1315_, v___y_1316_, v___y_1317_, v___y_1318_, v___y_1319_, v___y_1320_);
v_res_1324_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1324_, 0, _res.v0);
}
lean_dec(v___y_1320_);
lean_dec_ref(v___y_1319_);
lean_dec(v___y_1318_);
lean_dec_ref(v___y_1317_);
lean_dec(v___y_1316_);
lean_dec_ref(v___y_1315_);
lean_dec(v___y_1314_);
lean_dec_ref(v___y_1313_);
lean_dec(v___y_1312_);
lean_dec(v___y_1311_);
return v_res_1324_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_propagateEqUp_spec__0___redArg(lean_object* v_name_1325_, lean_object* v_type_1326_, lean_object* v_k_1327_, lean_object* v___y_1328_, lean_object* v___y_1329_, lean_object* v___y_1330_, lean_object* v___y_1331_, lean_object* v___y_1332_, lean_object* v___y_1333_, lean_object* v___y_1334_, lean_object* v___y_1335_, lean_object* v___y_1336_, lean_object* v___y_1337_){
_start:
{
uint8_t v___x_1339_; uint8_t v___x_1340_; 
v___x_1339_ = 0;
v___x_1340_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_propagateEqUp_spec__0_spec__0___redArg(v_name_1325_, v___x_1339_, v_type_1326_, v_k_1327_, v___x_1340_, v___y_1328_, v___y_1329_, v___y_1330_, v___y_1331_, v___y_1332_, v___y_1333_, v___y_1334_, v___y_1335_, v___y_1336_, v___y_1337_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_propagateEqUp_spec__0___redArg___boxed(lean_object* v_name_1343_, lean_object* v_type_1344_, lean_object* v_k_1345_, lean_object* v___y_1346_, lean_object* v___y_1347_, lean_object* v___y_1348_, lean_object* v___y_1349_, lean_object* v___y_1350_, lean_object* v___y_1351_, lean_object* v___y_1352_, lean_object* v___y_1353_, lean_object* v___y_1354_, lean_object* v___y_1355_, lean_object* v___y_1356_){
_start:
{
lean_object* v_res_1357_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_propagateEqUp_spec__0___redArg(v_name_1343_, v_type_1344_, v_k_1345_, v___y_1346_, v___y_1347_, v___y_1348_, v___y_1349_, v___y_1350_, v___y_1351_, v___y_1352_, v___y_1353_, v___y_1354_, v___y_1355_);
v_res_1357_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1357_, 0, _res.v0);
}
lean_dec(v___y_1355_);
lean_dec_ref(v___y_1354_);
lean_dec(v___y_1353_);
lean_dec_ref(v___y_1352_);
lean_dec(v___y_1351_);
lean_dec_ref(v___y_1350_);
lean_dec(v___y_1349_);
lean_dec_ref(v___y_1348_);
lean_dec(v___y_1347_);
lean_dec(v___y_1346_);
return v_res_1357_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1___redArg___lam__0(uint8_t v_a_1358_, uint8_t v___x_1359_, lean_object* v_self_1360_, lean_object* v_a_1361_, lean_object* v_a_1362_, lean_object* v_self_1363_, lean_object* v_hab_1364_, lean_object* v___y_1365_, lean_object* v___y_1366_, lean_object* v___y_1367_, lean_object* v___y_1368_, lean_object* v___y_1369_, lean_object* v___y_1370_, lean_object* v___y_1371_, lean_object* v___y_1372_, lean_object* v___y_1373_, lean_object* v___y_1374_){
_start:
{
lean_object* v_hf_1377_; lean_object* v___y_1378_; lean_object* v___y_1379_; lean_object* v___y_1380_; lean_object* v___y_1381_; lean_object* v___y_1382_; lean_object* v___y_1406_; uint8_t v___y_1407_; 
lean_inc_ref(v_self_1360_);
lean_inc_ref(v_a_1361_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_hasSameType(v_a_1361_, v_self_1360_, v___y_1371_, v___y_1372_, v___y_1373_, v___y_1374_);
v___y_1406_ = _res.v0;
v___y_1407_ = _res.v1;
}
if (v___y_1407_ == 0)
{
lean_object* v___y_1408_; uint8_t v___y_1409_; 
lean_inc_ref(v_self_1363_);
lean_inc_ref(v_a_1362_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_hasSameType(v_a_1362_, v_self_1363_, v___y_1371_, v___y_1372_, v___y_1373_, v___y_1374_);
v___y_1408_ = _res.v0;
v___y_1409_ = _res.v1;
}
if (v___y_1409_ == 0)
{
uint8_t v___x_1410_; 
v___x_1410_ = lean_unbox(v___y_1406_);
lean_dec(v___y_1406_);
if (v___x_1410_ == 1)
{
uint8_t v___x_1411_; 
v___x_1411_ = lean_unbox(v___y_1408_);
lean_dec(v___y_1408_);
if (v___x_1411_ == 1)
{
lean_object* v___x_1412_; 
v___x_1412_ = lean_grind_mk_eq_proof(v_self_1360_, v_a_1361_, v___y_1365_, v___y_1366_, v___y_1367_, v___y_1368_, v___y_1369_, v___y_1370_, v___y_1371_, v___y_1372_, v___y_1373_, v___y_1374_);
if (lean_ptr_tag(v___x_1412_) == 0)
{
lean_object* v_a_1413_; lean_object* v___y_1414_; uint8_t v___y_1415_; 
v_a_1413_ = lean_ctor_get(v___x_1412_, 0);
lean_inc(v_a_1413_);
lean_dec_ref_known(v___x_1412_, 1);
lean_inc_ref(v_hab_1364_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqTrans(v_a_1413_, v_hab_1364_, v___y_1371_, v___y_1372_, v___y_1373_, v___y_1374_);
v___y_1414_ = _res.v0;
v___y_1415_ = _res.v1;
}
if (v___y_1415_ == 0)
{
lean_object* v___x_1416_; 
v___x_1416_ = lean_grind_mk_eq_proof(v_a_1362_, v_self_1363_, v___y_1365_, v___y_1366_, v___y_1367_, v___y_1368_, v___y_1369_, v___y_1370_, v___y_1371_, v___y_1372_, v___y_1373_, v___y_1374_);
if (lean_ptr_tag(v___x_1416_) == 0)
{
lean_object* v_a_1417_; lean_object* v___y_1418_; uint8_t v___y_1419_; 
v_a_1417_ = lean_ctor_get(v___x_1416_, 0);
lean_inc(v_a_1417_);
lean_dec_ref_known(v___x_1416_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqTrans(v___y_1414_, v_a_1417_, v___y_1371_, v___y_1372_, v___y_1373_, v___y_1374_);
v___y_1418_ = _res.v0;
v___y_1419_ = _res.v1;
}
if (v___y_1419_ == 0)
{
v_hf_1377_ = v___y_1418_;
v___y_1378_ = v___y_1369_;
v___y_1379_ = v___y_1371_;
v___y_1380_ = v___y_1372_;
v___y_1381_ = v___y_1373_;
v___y_1382_ = v___y_1374_;
goto v___jp_1376_;
}
else
{
lean_dec_ref(v_hab_1364_);
struct lean_results_1 _res = {v___y_1418_, v___y_1419_};
return _res;
}
}
else
{
lean_dec(v___y_1414_);
lean_dec_ref(v_hab_1364_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1416_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1416_);
lean_dec_ref(v___x_1416_);
return _res;
}
}
else
{
lean_dec_ref(v_hab_1364_);
lean_dec_ref(v_self_1363_);
lean_dec_ref(v_a_1362_);
struct lean_results_1 _res = {v___y_1414_, v___y_1415_};
return _res;
}
}
else
{
lean_dec_ref(v_hab_1364_);
lean_dec_ref(v_self_1363_);
lean_dec_ref(v_a_1362_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1412_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1412_);
lean_dec_ref(v___x_1412_);
return _res;
}
}
else
{
goto v___jp_1393_;
}
}
else
{
lean_dec(v___y_1408_);
goto v___jp_1393_;
}
}
else
{
uint8_t v_tag_1420_; 
lean_dec(v___y_1406_);
lean_dec_ref(v_hab_1364_);
lean_dec_ref(v_self_1363_);
lean_dec_ref(v_a_1362_);
lean_dec_ref(v_a_1361_);
lean_dec_ref(v_self_1360_);
v_tag_1420_ = 1;
struct lean_results_1 _res = {v___y_1408_, v_tag_1420_};
return _res;
}
}
else
{
uint8_t v_tag_1421_; 
lean_dec_ref(v_hab_1364_);
lean_dec_ref(v_self_1363_);
lean_dec_ref(v_a_1362_);
lean_dec_ref(v_a_1361_);
lean_dec_ref(v_self_1360_);
v_tag_1421_ = 1;
struct lean_results_1 _res = {v___y_1406_, v_tag_1421_};
return _res;
}
v___jp_1376_:
{
lean_object* v___y_1383_; uint8_t v___y_1384_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getFalseExpr___redArg(v___y_1378_);
v___y_1383_ = _res.v0;
v___y_1384_ = _res.v1;
}
if (v___y_1384_ == 0)
{
lean_object* v___y_1385_; uint8_t v___y_1386_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkNoConfusion(v___y_1383_, v_hf_1377_, v___y_1379_, v___y_1380_, v___y_1381_, v___y_1382_);
v___y_1385_ = _res.v0;
v___y_1386_ = _res.v1;
}
if (v___y_1386_ == 0)
{
lean_object* v___x_1387_; lean_object* v___x_1388_; lean_object* v___x_1389_; uint8_t v___x_1390_; lean_object* v___y_1391_; uint8_t v___y_1392_; 
v___x_1387_ = lean_unsigned_to_nat(1u);
v___x_1388_ = lean_mk_empty_array_with_capacity(v___x_1387_);
v___x_1389_ = lean_array_push(v___x_1388_, v_hab_1364_);
v___x_1390_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_1389_, v___y_1385_, v_a_1358_, v___x_1359_, v_a_1358_, v___x_1359_, v___x_1390_, v___y_1379_, v___y_1380_, v___y_1381_, v___y_1382_);
v___y_1391_ = _res.v0;
v___y_1392_ = _res.v1;
}
lean_dec_ref(v___x_1389_);
struct lean_results_1 _res = {v___y_1391_, v___y_1392_};
return _res;
}
else
{
lean_dec_ref(v_hab_1364_);
struct lean_results_1 _res = {v___y_1385_, v___y_1386_};
return _res;
}
}
else
{
lean_dec_ref(v_hf_1377_);
lean_dec_ref(v_hab_1364_);
struct lean_results_1 _res = {v___y_1383_, v___y_1384_};
return _res;
}
}
v___jp_1393_:
{
lean_object* v___x_1394_; 
v___x_1394_ = lean_grind_mk_heq_proof(v_self_1360_, v_a_1361_, v___y_1365_, v___y_1366_, v___y_1367_, v___y_1368_, v___y_1369_, v___y_1370_, v___y_1371_, v___y_1372_, v___y_1373_, v___y_1374_);
if (lean_ptr_tag(v___x_1394_) == 0)
{
lean_object* v_a_1395_; lean_object* v___y_1396_; uint8_t v___y_1397_; 
v_a_1395_ = lean_ctor_get(v___x_1394_, 0);
lean_inc(v_a_1395_);
lean_dec_ref_known(v___x_1394_, 1);
lean_inc_ref(v_hab_1364_);
{
struct lean_results_1 _res = l_Lean_Meta_mkHEqOfEq(v_hab_1364_, v___y_1371_, v___y_1372_, v___y_1373_, v___y_1374_);
v___y_1396_ = _res.v0;
v___y_1397_ = _res.v1;
}
if (v___y_1397_ == 0)
{
lean_object* v___y_1398_; uint8_t v___y_1399_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkHEqTrans(v_a_1395_, v___y_1396_, v___y_1371_, v___y_1372_, v___y_1373_, v___y_1374_);
v___y_1398_ = _res.v0;
v___y_1399_ = _res.v1;
}
if (v___y_1399_ == 0)
{
lean_object* v___x_1400_; 
v___x_1400_ = lean_grind_mk_heq_proof(v_a_1362_, v_self_1363_, v___y_1365_, v___y_1366_, v___y_1367_, v___y_1368_, v___y_1369_, v___y_1370_, v___y_1371_, v___y_1372_, v___y_1373_, v___y_1374_);
if (lean_ptr_tag(v___x_1400_) == 0)
{
lean_object* v_a_1401_; lean_object* v___y_1402_; uint8_t v___y_1403_; 
v_a_1401_ = lean_ctor_get(v___x_1400_, 0);
lean_inc(v_a_1401_);
lean_dec_ref_known(v___x_1400_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_mkHEqTrans(v___y_1398_, v_a_1401_, v___y_1371_, v___y_1372_, v___y_1373_, v___y_1374_);
v___y_1402_ = _res.v0;
v___y_1403_ = _res.v1;
}
if (v___y_1403_ == 0)
{
lean_object* v___y_1404_; uint8_t v___y_1405_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEqOfHEq(v___y_1402_, v___x_1359_, v___y_1371_, v___y_1372_, v___y_1373_, v___y_1374_);
v___y_1404_ = _res.v0;
v___y_1405_ = _res.v1;
}
if (v___y_1405_ == 0)
{
v_hf_1377_ = v___y_1404_;
v___y_1378_ = v___y_1369_;
v___y_1379_ = v___y_1371_;
v___y_1380_ = v___y_1372_;
v___y_1381_ = v___y_1373_;
v___y_1382_ = v___y_1374_;
goto v___jp_1376_;
}
else
{
lean_dec_ref(v_hab_1364_);
struct lean_results_1 _res = {v___y_1404_, v___y_1405_};
return _res;
}
}
else
{
lean_dec_ref(v_hab_1364_);
struct lean_results_1 _res = {v___y_1402_, v___y_1403_};
return _res;
}
}
else
{
lean_dec(v___y_1398_);
lean_dec_ref(v_hab_1364_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1400_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1400_);
lean_dec_ref(v___x_1400_);
return _res;
}
}
else
{
lean_dec_ref(v_hab_1364_);
lean_dec_ref(v_self_1363_);
lean_dec_ref(v_a_1362_);
struct lean_results_1 _res = {v___y_1398_, v___y_1399_};
return _res;
}
}
else
{
lean_dec(v_a_1395_);
lean_dec_ref(v_hab_1364_);
lean_dec_ref(v_self_1363_);
lean_dec_ref(v_a_1362_);
struct lean_results_1 _res = {v___y_1396_, v___y_1397_};
return _res;
}
}
else
{
lean_dec_ref(v_hab_1364_);
lean_dec_ref(v_self_1363_);
lean_dec_ref(v_a_1362_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1394_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1394_);
lean_dec_ref(v___x_1394_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1___redArg___lam__0___boxed(lean_object** _args){
lean_object* v_a_1422_ = _args[0];
lean_object* v___x_1423_ = _args[1];
lean_object* v_self_1424_ = _args[2];
lean_object* v_a_1425_ = _args[3];
lean_object* v_a_1426_ = _args[4];
lean_object* v_self_1427_ = _args[5];
lean_object* v_hab_1428_ = _args[6];
lean_object* v___y_1429_ = _args[7];
lean_object* v___y_1430_ = _args[8];
lean_object* v___y_1431_ = _args[9];
lean_object* v___y_1432_ = _args[10];
lean_object* v___y_1433_ = _args[11];
lean_object* v___y_1434_ = _args[12];
lean_object* v___y_1435_ = _args[13];
lean_object* v___y_1436_ = _args[14];
lean_object* v___y_1437_ = _args[15];
lean_object* v___y_1438_ = _args[16];
lean_object* v___y_1439_ = _args[17];
_start:
{
uint8_t v_a_110964__boxed_1440_; uint8_t v___x_110965__boxed_1441_; lean_object* v_res_1442_; 
v_a_110964__boxed_1440_ = lean_unbox(v_a_1422_);
v___x_110965__boxed_1441_ = lean_unbox(v___x_1423_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1___redArg___lam__0(v_a_110964__boxed_1440_, v___x_110965__boxed_1441_, v_self_1424_, v_a_1425_, v_a_1426_, v_self_1427_, v_hab_1428_, v___y_1429_, v___y_1430_, v___y_1431_, v___y_1432_, v___y_1433_, v___y_1434_, v___y_1435_, v___y_1436_, v___y_1437_, v___y_1438_);
v_res_1442_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1442_, 0, _res.v0);
}
lean_dec(v___y_1438_);
lean_dec_ref(v___y_1437_);
lean_dec(v___y_1436_);
lean_dec_ref(v___y_1435_);
lean_dec(v___y_1434_);
lean_dec_ref(v___y_1433_);
lean_dec(v___y_1432_);
lean_dec_ref(v___y_1431_);
lean_dec(v___y_1430_);
lean_dec(v___y_1429_);
return v_res_1442_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1_spec__2___redArg___closed__4(void){
_start:
{
lean_object* v___x_1449_; lean_object* v___x_1450_; lean_object* v___x_1451_; 
v___x_1449_ = lean_box(0);
v___x_1450_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1_spec__2___redArg___closed__3));
v___x_1451_ = l_Lean_mkConst(v___x_1450_, v___x_1449_);
return v___x_1451_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1_spec__2___redArg(lean_object* v_a_1452_, lean_object* v_a_1453_, uint8_t v_a_1454_, uint8_t v___x_1455_, lean_object* v_a_1456_, lean_object* v_e_1457_, lean_object* v_a_1458_, lean_object* v___y_1459_, lean_object* v___y_1460_, lean_object* v___y_1461_, lean_object* v___y_1462_, lean_object* v___y_1463_, lean_object* v___y_1464_, lean_object* v___y_1465_, lean_object* v___y_1466_, lean_object* v___y_1467_, lean_object* v___y_1468_){
_start:
{
lean_object* v_snd_1470_; lean_object* v___x_1472_; uint8_t v_isShared_1473_; uint8_t v_isSharedCheck_1526_; 
v_snd_1470_ = lean_ctor_get(v_a_1458_, 1);
v_isSharedCheck_1526_ = !lean_is_exclusive(v_a_1458_);
if (v_isSharedCheck_1526_ == 0)
{
lean_object* v_unused_1527_; 
v_unused_1527_ = lean_ctor_get(v_a_1458_, 0);
lean_dec(v_unused_1527_);
v___x_1472_ = v_a_1458_;
v_isShared_1473_ = v_isSharedCheck_1526_;
goto v_resetjp_1471_;
}
else
{
lean_inc(v_snd_1470_);
lean_dec(v_a_1458_);
v___x_1472_ = lean_box(0);
v_isShared_1473_ = v_isSharedCheck_1526_;
goto v_resetjp_1471_;
}
v_resetjp_1471_:
{
lean_object* v___x_1474_; lean_object* v___x_1475_; lean_object* v___y_1476_; uint8_t v___y_1477_; 
v___x_1474_ = lean_box(0);
v___x_1475_ = lean_st_ref_get(v___y_1459_);
lean_inc(v_snd_1470_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v___x_1475_, v_snd_1470_, v___y_1465_, v___y_1466_, v___y_1467_, v___y_1468_);
v___y_1476_ = _res.v0;
v___y_1477_ = _res.v1;
}
lean_dec(v___x_1475_);
if (v___y_1477_ == 0)
{
lean_object* v_self_1478_; lean_object* v_next_1479_; uint8_t v_ctor_1480_; 
v_self_1478_ = lean_ctor_get(v___y_1476_, 0);
lean_inc_ref(v_self_1478_);
v_next_1479_ = lean_ctor_get(v___y_1476_, 1);
lean_inc_ref(v_next_1479_);
v_ctor_1480_ = lean_ctor_get_uint8(v___y_1476_, sizeof(void*)*12 + 2);
lean_dec(v___y_1476_);
if (v_ctor_1480_ == 0)
{
lean_dec_ref(v_self_1478_);
goto v___jp_1481_;
}
else
{
lean_object* v_self_1494_; lean_object* v___x_1495_; lean_object* v___x_1496_; uint8_t v___x_1497_; 
v_self_1494_ = lean_ctor_get(v_a_1453_, 0);
v___x_1495_ = l_Lean_Expr_getAppFn(v_self_1494_);
v___x_1496_ = l_Lean_Expr_getAppFn(v_self_1478_);
v___x_1497_ = lean_expr_eqv(v___x_1495_, v___x_1496_);
lean_dec_ref(v___x_1496_);
lean_dec_ref(v___x_1495_);
if (v___x_1497_ == 0)
{
lean_object* v___x_1498_; lean_object* v___x_1499_; lean_object* v___f_1500_; lean_object* v___y_1501_; uint8_t v___y_1502_; 
v___x_1498_ = lean_box(v_a_1454_);
v___x_1499_ = lean_box(v___x_1455_);
lean_inc_ref(v_self_1478_);
lean_inc_ref(v_a_1452_);
lean_inc_ref(v_a_1456_);
lean_inc_ref_n(v_self_1494_, 2);
v___f_1500_ = lean_alloc_closure((void*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1___redArg___lam__0___boxed), 18, 6);
lean_closure_set(v___f_1500_, 0, v___x_1498_);
lean_closure_set(v___f_1500_, 1, v___x_1499_);
lean_closure_set(v___f_1500_, 2, v_self_1494_);
lean_closure_set(v___f_1500_, 3, v_a_1456_);
lean_closure_set(v___f_1500_, 4, v_a_1452_);
lean_closure_set(v___f_1500_, 5, v_self_1478_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_hasSameType(v_self_1494_, v_self_1478_, v___y_1465_, v___y_1466_, v___y_1467_, v___y_1468_);
v___y_1501_ = _res.v0;
v___y_1502_ = _res.v1;
}
if (v___y_1502_ == 0)
{
uint8_t v___x_1503_; 
v___x_1503_ = lean_unbox(v___y_1501_);
lean_dec(v___y_1501_);
if (v___x_1503_ == 0)
{
lean_dec_ref(v___f_1500_);
goto v___jp_1481_;
}
else
{
lean_object* v___y_1504_; uint8_t v___y_1505_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp(v_self_1494_, v___y_1465_, v___y_1466_, v___y_1467_, v___y_1468_);
v___y_1504_ = _res.v0;
v___y_1505_ = _res.v1;
}
if (v___y_1505_ == 0)
{
uint8_t v___x_1506_; 
v___x_1506_ = lean_unbox(v___y_1504_);
lean_dec(v___y_1504_);
if (v___x_1506_ == 0)
{
lean_dec_ref(v___f_1500_);
goto v___jp_1481_;
}
else
{
lean_object* v___y_1507_; uint8_t v___y_1508_; 
lean_dec_ref(v_next_1479_);
lean_del_object(v___x_1472_);
lean_dec_ref(v_a_1453_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v_a_1456_, v_a_1452_, v___y_1465_, v___y_1466_, v___y_1467_, v___y_1468_);
v___y_1507_ = _res.v0;
v___y_1508_ = _res.v1;
}
if (v___y_1508_ == 0)
{
lean_object* v___x_1509_; lean_object* v___y_1510_; uint8_t v___y_1511_; 
v___x_1509_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1_spec__2___redArg___closed__1));
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_propagateEqUp_spec__0___redArg(v___x_1509_, v___y_1507_, v___f_1500_, v___y_1459_, v___y_1460_, v___y_1461_, v___y_1462_, v___y_1463_, v___y_1464_, v___y_1465_, v___y_1466_, v___y_1467_, v___y_1468_);
v___y_1510_ = _res.v0;
v___y_1511_ = _res.v1;
}
if (v___y_1511_ == 0)
{
lean_object* v___x_1512_; lean_object* v___x_1513_; lean_object* v___y_1514_; uint8_t v___y_1515_; 
v___x_1512_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1_spec__2___redArg___closed__4, &l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1_spec__2___redArg___closed__4_once, _init_l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1_spec__2___redArg___closed__4);
lean_inc_ref(v_e_1457_);
v___x_1513_ = l_Lean_mkAppB(v___x_1512_, v_e_1457_, v___y_1510_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_pushEqFalse___redArg(v_e_1457_, v___x_1513_, v___y_1459_, v___y_1461_, v___y_1463_, v___y_1465_, v___y_1466_, v___y_1467_, v___y_1468_);
v___y_1514_ = _res.v0;
v___y_1515_ = _res.v1;
}
if (v___y_1515_ == 0)
{
lean_object* v___x_1516_; lean_object* v___x_1517_; lean_object* v___x_1518_; uint8_t v_tag_1519_; 
lean_dec(v___y_1514_);
v___x_1516_ = lean_box(v___x_1455_);
v___x_1517_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1517_, 0, v___x_1516_);
v___x_1518_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1518_, 0, v___x_1517_);
lean_ctor_set(v___x_1518_, 1, v_snd_1470_);
v_tag_1519_ = 0;
struct lean_results_1 _res = {v___x_1518_, v_tag_1519_};
return _res;
}
else
{
uint8_t v_tag_1520_; 
lean_dec(v_snd_1470_);
v_tag_1520_ = 1;
struct lean_results_1 _res = {v___y_1514_, v_tag_1520_};
return _res;
}
}
else
{
uint8_t v_tag_1521_; 
lean_dec(v_snd_1470_);
lean_dec_ref(v_e_1457_);
v_tag_1521_ = 1;
struct lean_results_1 _res = {v___y_1510_, v_tag_1521_};
return _res;
}
}
else
{
uint8_t v_tag_1522_; 
lean_dec_ref(v___f_1500_);
lean_dec(v_snd_1470_);
lean_dec_ref(v_e_1457_);
v_tag_1522_ = 1;
struct lean_results_1 _res = {v___y_1507_, v_tag_1522_};
return _res;
}
}
}
else
{
uint8_t v_tag_1523_; 
lean_dec_ref(v___f_1500_);
lean_dec_ref(v_next_1479_);
lean_del_object(v___x_1472_);
lean_dec(v_snd_1470_);
lean_dec_ref(v_e_1457_);
lean_dec_ref(v_a_1456_);
lean_dec_ref(v_a_1453_);
lean_dec_ref(v_a_1452_);
v_tag_1523_ = 1;
struct lean_results_1 _res = {v___y_1504_, v_tag_1523_};
return _res;
}
}
}
else
{
uint8_t v_tag_1524_; 
lean_dec_ref(v___f_1500_);
lean_dec_ref(v_next_1479_);
lean_del_object(v___x_1472_);
lean_dec(v_snd_1470_);
lean_dec_ref(v_e_1457_);
lean_dec_ref(v_a_1456_);
lean_dec_ref(v_a_1453_);
lean_dec_ref(v_a_1452_);
v_tag_1524_ = 1;
struct lean_results_1 _res = {v___y_1501_, v_tag_1524_};
return _res;
}
}
else
{
lean_dec_ref(v_self_1478_);
goto v___jp_1481_;
}
}
v___jp_1481_:
{
size_t v___x_1482_; size_t v___x_1483_; uint8_t v___x_1484_; 
v___x_1482_ = lean_ptr_addr(v_next_1479_);
v___x_1483_ = lean_ptr_addr(v_a_1452_);
v___x_1484_ = lean_usize_dec_eq(v___x_1482_, v___x_1483_);
if (v___x_1484_ == 0)
{
lean_object* v___x_1486_; 
lean_dec(v_snd_1470_);
if (v_isShared_1473_ == 0)
{
lean_ctor_set(v___x_1472_, 1, v_next_1479_);
lean_ctor_set(v___x_1472_, 0, v___x_1474_);
v___x_1486_ = v___x_1472_;
goto v_reusejp_1485_;
}
else
{
lean_object* v_reuseFailAlloc_1489_; 
v_reuseFailAlloc_1489_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1489_, 0, v___x_1474_);
lean_ctor_set(v_reuseFailAlloc_1489_, 1, v_next_1479_);
v___x_1486_ = v_reuseFailAlloc_1489_;
goto v_reusejp_1485_;
}
v_reusejp_1485_:
{
v_a_1458_ = v___x_1486_;
goto _start;
}
}
else
{
lean_object* v___x_1491_; 
lean_dec_ref(v_next_1479_);
lean_dec_ref(v_e_1457_);
lean_dec_ref(v_a_1456_);
lean_dec_ref(v_a_1453_);
lean_dec_ref(v_a_1452_);
if (v_isShared_1473_ == 0)
{
lean_ctor_set(v___x_1472_, 0, v___x_1474_);
v___x_1491_ = v___x_1472_;
goto v_reusejp_1490_;
}
else
{
lean_object* v_reuseFailAlloc_1493_; 
v_reuseFailAlloc_1493_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1493_, 0, v___x_1474_);
lean_ctor_set(v_reuseFailAlloc_1493_, 1, v_snd_1470_);
v___x_1491_ = v_reuseFailAlloc_1493_;
goto v_reusejp_1490_;
}
v_reusejp_1490_:
{
uint8_t v_tag_1492_; 
v_tag_1492_ = 0;
struct lean_results_1 _res = {v___x_1491_, v_tag_1492_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1525_; 
lean_del_object(v___x_1472_);
lean_dec(v_snd_1470_);
lean_dec_ref(v_e_1457_);
lean_dec_ref(v_a_1456_);
lean_dec_ref(v_a_1453_);
lean_dec_ref(v_a_1452_);
v_tag_1525_ = 1;
struct lean_results_1 _res = {v___y_1476_, v_tag_1525_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1_spec__2___redArg___boxed(lean_object** _args){
lean_object* v_a_1528_ = _args[0];
lean_object* v_a_1529_ = _args[1];
lean_object* v_a_1530_ = _args[2];
lean_object* v___x_1531_ = _args[3];
lean_object* v_a_1532_ = _args[4];
lean_object* v_e_1533_ = _args[5];
lean_object* v_a_1534_ = _args[6];
lean_object* v___y_1535_ = _args[7];
lean_object* v___y_1536_ = _args[8];
lean_object* v___y_1537_ = _args[9];
lean_object* v___y_1538_ = _args[10];
lean_object* v___y_1539_ = _args[11];
lean_object* v___y_1540_ = _args[12];
lean_object* v___y_1541_ = _args[13];
lean_object* v___y_1542_ = _args[14];
lean_object* v___y_1543_ = _args[15];
lean_object* v___y_1544_ = _args[16];
lean_object* v___y_1545_ = _args[17];
_start:
{
uint8_t v_a_111145__boxed_1546_; uint8_t v___x_111146__boxed_1547_; lean_object* v_res_1548_; 
v_a_111145__boxed_1546_ = lean_unbox(v_a_1530_);
v___x_111146__boxed_1547_ = lean_unbox(v___x_1531_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1_spec__2___redArg(v_a_1528_, v_a_1529_, v_a_111145__boxed_1546_, v___x_111146__boxed_1547_, v_a_1532_, v_e_1533_, v_a_1534_, v___y_1535_, v___y_1536_, v___y_1537_, v___y_1538_, v___y_1539_, v___y_1540_, v___y_1541_, v___y_1542_, v___y_1543_, v___y_1544_);
v_res_1548_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1548_, 0, _res.v0);
}
lean_dec(v___y_1544_);
lean_dec_ref(v___y_1543_);
lean_dec(v___y_1542_);
lean_dec_ref(v___y_1541_);
lean_dec(v___y_1540_);
lean_dec_ref(v___y_1539_);
lean_dec(v___y_1538_);
lean_dec_ref(v___y_1537_);
lean_dec(v___y_1536_);
lean_dec(v___y_1535_);
return v_res_1548_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1___redArg(lean_object* v_a_1549_, lean_object* v_a_1550_, uint8_t v_a_1551_, uint8_t v___x_1552_, lean_object* v_a_1553_, lean_object* v_e_1554_, lean_object* v_a_1555_, lean_object* v___y_1556_, lean_object* v___y_1557_, lean_object* v___y_1558_, lean_object* v___y_1559_, lean_object* v___y_1560_, lean_object* v___y_1561_, lean_object* v___y_1562_, lean_object* v___y_1563_, lean_object* v___y_1564_, lean_object* v___y_1565_){
_start:
{
lean_object* v_snd_1567_; lean_object* v___x_1569_; uint8_t v_isShared_1570_; uint8_t v_isSharedCheck_1623_; 
v_snd_1567_ = lean_ctor_get(v_a_1555_, 1);
v_isSharedCheck_1623_ = !lean_is_exclusive(v_a_1555_);
if (v_isSharedCheck_1623_ == 0)
{
lean_object* v_unused_1624_; 
v_unused_1624_ = lean_ctor_get(v_a_1555_, 0);
lean_dec(v_unused_1624_);
v___x_1569_ = v_a_1555_;
v_isShared_1570_ = v_isSharedCheck_1623_;
goto v_resetjp_1568_;
}
else
{
lean_inc(v_snd_1567_);
lean_dec(v_a_1555_);
v___x_1569_ = lean_box(0);
v_isShared_1570_ = v_isSharedCheck_1623_;
goto v_resetjp_1568_;
}
v_resetjp_1568_:
{
lean_object* v___x_1571_; lean_object* v___x_1572_; lean_object* v___y_1573_; uint8_t v___y_1574_; 
v___x_1571_ = lean_box(0);
v___x_1572_ = lean_st_ref_get(v___y_1556_);
lean_inc(v_snd_1567_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v___x_1572_, v_snd_1567_, v___y_1562_, v___y_1563_, v___y_1564_, v___y_1565_);
v___y_1573_ = _res.v0;
v___y_1574_ = _res.v1;
}
lean_dec(v___x_1572_);
if (v___y_1574_ == 0)
{
lean_object* v_self_1575_; lean_object* v_next_1576_; uint8_t v_ctor_1577_; 
v_self_1575_ = lean_ctor_get(v___y_1573_, 0);
lean_inc_ref(v_self_1575_);
v_next_1576_ = lean_ctor_get(v___y_1573_, 1);
lean_inc_ref(v_next_1576_);
v_ctor_1577_ = lean_ctor_get_uint8(v___y_1573_, sizeof(void*)*12 + 2);
lean_dec(v___y_1573_);
if (v_ctor_1577_ == 0)
{
lean_dec_ref(v_self_1575_);
goto v___jp_1578_;
}
else
{
lean_object* v_self_1591_; lean_object* v___x_1592_; lean_object* v___x_1593_; uint8_t v___x_1594_; 
v_self_1591_ = lean_ctor_get(v_a_1550_, 0);
v___x_1592_ = l_Lean_Expr_getAppFn(v_self_1591_);
v___x_1593_ = l_Lean_Expr_getAppFn(v_self_1575_);
v___x_1594_ = lean_expr_eqv(v___x_1592_, v___x_1593_);
lean_dec_ref(v___x_1593_);
lean_dec_ref(v___x_1592_);
if (v___x_1594_ == 0)
{
lean_object* v___x_1595_; lean_object* v___x_1596_; lean_object* v___f_1597_; lean_object* v___y_1598_; uint8_t v___y_1599_; 
v___x_1595_ = lean_box(v_a_1551_);
v___x_1596_ = lean_box(v___x_1552_);
lean_inc_ref(v_self_1575_);
lean_inc_ref(v_a_1549_);
lean_inc_ref(v_a_1553_);
lean_inc_ref_n(v_self_1591_, 2);
v___f_1597_ = lean_alloc_closure((void*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1___redArg___lam__0___boxed), 18, 6);
lean_closure_set(v___f_1597_, 0, v___x_1595_);
lean_closure_set(v___f_1597_, 1, v___x_1596_);
lean_closure_set(v___f_1597_, 2, v_self_1591_);
lean_closure_set(v___f_1597_, 3, v_a_1553_);
lean_closure_set(v___f_1597_, 4, v_a_1549_);
lean_closure_set(v___f_1597_, 5, v_self_1575_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_hasSameType(v_self_1591_, v_self_1575_, v___y_1562_, v___y_1563_, v___y_1564_, v___y_1565_);
v___y_1598_ = _res.v0;
v___y_1599_ = _res.v1;
}
if (v___y_1599_ == 0)
{
uint8_t v___x_1600_; 
v___x_1600_ = lean_unbox(v___y_1598_);
lean_dec(v___y_1598_);
if (v___x_1600_ == 0)
{
lean_dec_ref(v___f_1597_);
goto v___jp_1578_;
}
else
{
lean_object* v___y_1601_; uint8_t v___y_1602_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp(v_self_1591_, v___y_1562_, v___y_1563_, v___y_1564_, v___y_1565_);
v___y_1601_ = _res.v0;
v___y_1602_ = _res.v1;
}
if (v___y_1602_ == 0)
{
uint8_t v___x_1603_; 
v___x_1603_ = lean_unbox(v___y_1601_);
lean_dec(v___y_1601_);
if (v___x_1603_ == 0)
{
lean_dec_ref(v___f_1597_);
goto v___jp_1578_;
}
else
{
lean_object* v___y_1604_; uint8_t v___y_1605_; 
lean_dec_ref(v_next_1576_);
lean_del_object(v___x_1569_);
lean_dec_ref(v_a_1550_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v_a_1553_, v_a_1549_, v___y_1562_, v___y_1563_, v___y_1564_, v___y_1565_);
v___y_1604_ = _res.v0;
v___y_1605_ = _res.v1;
}
if (v___y_1605_ == 0)
{
lean_object* v___x_1606_; lean_object* v___y_1607_; uint8_t v___y_1608_; 
v___x_1606_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1_spec__2___redArg___closed__1));
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_propagateEqUp_spec__0___redArg(v___x_1606_, v___y_1604_, v___f_1597_, v___y_1556_, v___y_1557_, v___y_1558_, v___y_1559_, v___y_1560_, v___y_1561_, v___y_1562_, v___y_1563_, v___y_1564_, v___y_1565_);
v___y_1607_ = _res.v0;
v___y_1608_ = _res.v1;
}
if (v___y_1608_ == 0)
{
lean_object* v___x_1609_; lean_object* v___x_1610_; lean_object* v___y_1611_; uint8_t v___y_1612_; 
v___x_1609_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1_spec__2___redArg___closed__4, &l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1_spec__2___redArg___closed__4_once, _init_l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1_spec__2___redArg___closed__4);
lean_inc_ref(v_e_1554_);
v___x_1610_ = l_Lean_mkAppB(v___x_1609_, v_e_1554_, v___y_1607_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_pushEqFalse___redArg(v_e_1554_, v___x_1610_, v___y_1556_, v___y_1558_, v___y_1560_, v___y_1562_, v___y_1563_, v___y_1564_, v___y_1565_);
v___y_1611_ = _res.v0;
v___y_1612_ = _res.v1;
}
if (v___y_1612_ == 0)
{
lean_object* v___x_1613_; lean_object* v___x_1614_; lean_object* v___x_1615_; uint8_t v_tag_1616_; 
lean_dec(v___y_1611_);
v___x_1613_ = lean_box(v___x_1552_);
v___x_1614_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1614_, 0, v___x_1613_);
v___x_1615_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1615_, 0, v___x_1614_);
lean_ctor_set(v___x_1615_, 1, v_snd_1567_);
v_tag_1616_ = 0;
struct lean_results_1 _res = {v___x_1615_, v_tag_1616_};
return _res;
}
else
{
uint8_t v_tag_1617_; 
lean_dec(v_snd_1567_);
v_tag_1617_ = 1;
struct lean_results_1 _res = {v___y_1611_, v_tag_1617_};
return _res;
}
}
else
{
uint8_t v_tag_1618_; 
lean_dec(v_snd_1567_);
lean_dec_ref(v_e_1554_);
v_tag_1618_ = 1;
struct lean_results_1 _res = {v___y_1607_, v_tag_1618_};
return _res;
}
}
else
{
uint8_t v_tag_1619_; 
lean_dec_ref(v___f_1597_);
lean_dec(v_snd_1567_);
lean_dec_ref(v_e_1554_);
v_tag_1619_ = 1;
struct lean_results_1 _res = {v___y_1604_, v_tag_1619_};
return _res;
}
}
}
else
{
uint8_t v_tag_1620_; 
lean_dec_ref(v___f_1597_);
lean_dec_ref(v_next_1576_);
lean_del_object(v___x_1569_);
lean_dec(v_snd_1567_);
lean_dec_ref(v_e_1554_);
lean_dec_ref(v_a_1553_);
lean_dec_ref(v_a_1550_);
lean_dec_ref(v_a_1549_);
v_tag_1620_ = 1;
struct lean_results_1 _res = {v___y_1601_, v_tag_1620_};
return _res;
}
}
}
else
{
uint8_t v_tag_1621_; 
lean_dec_ref(v___f_1597_);
lean_dec_ref(v_next_1576_);
lean_del_object(v___x_1569_);
lean_dec(v_snd_1567_);
lean_dec_ref(v_e_1554_);
lean_dec_ref(v_a_1553_);
lean_dec_ref(v_a_1550_);
lean_dec_ref(v_a_1549_);
v_tag_1621_ = 1;
struct lean_results_1 _res = {v___y_1598_, v_tag_1621_};
return _res;
}
}
else
{
lean_dec_ref(v_self_1575_);
goto v___jp_1578_;
}
}
v___jp_1578_:
{
size_t v___x_1579_; size_t v___x_1580_; uint8_t v___x_1581_; 
v___x_1579_ = lean_ptr_addr(v_next_1576_);
v___x_1580_ = lean_ptr_addr(v_a_1549_);
v___x_1581_ = lean_usize_dec_eq(v___x_1579_, v___x_1580_);
if (v___x_1581_ == 0)
{
lean_object* v___x_1583_; 
lean_dec(v_snd_1567_);
if (v_isShared_1570_ == 0)
{
lean_ctor_set(v___x_1569_, 1, v_next_1576_);
lean_ctor_set(v___x_1569_, 0, v___x_1571_);
v___x_1583_ = v___x_1569_;
goto v_reusejp_1582_;
}
else
{
lean_object* v_reuseFailAlloc_1586_; 
v_reuseFailAlloc_1586_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1586_, 0, v___x_1571_);
lean_ctor_set(v_reuseFailAlloc_1586_, 1, v_next_1576_);
v___x_1583_ = v_reuseFailAlloc_1586_;
goto v_reusejp_1582_;
}
v_reusejp_1582_:
{
return l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1_spec__2___redArg(v_a_1549_, v_a_1550_, v_a_1551_, v___x_1552_, v_a_1553_, v_e_1554_, v___x_1583_, v___y_1556_, v___y_1557_, v___y_1558_, v___y_1559_, v___y_1560_, v___y_1561_, v___y_1562_, v___y_1563_, v___y_1564_, v___y_1565_);
}
}
else
{
lean_object* v___x_1588_; 
lean_dec_ref(v_next_1576_);
lean_dec_ref(v_e_1554_);
lean_dec_ref(v_a_1553_);
lean_dec_ref(v_a_1550_);
lean_dec_ref(v_a_1549_);
if (v_isShared_1570_ == 0)
{
lean_ctor_set(v___x_1569_, 0, v___x_1571_);
v___x_1588_ = v___x_1569_;
goto v_reusejp_1587_;
}
else
{
lean_object* v_reuseFailAlloc_1590_; 
v_reuseFailAlloc_1590_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1590_, 0, v___x_1571_);
lean_ctor_set(v_reuseFailAlloc_1590_, 1, v_snd_1567_);
v___x_1588_ = v_reuseFailAlloc_1590_;
goto v_reusejp_1587_;
}
v_reusejp_1587_:
{
uint8_t v_tag_1589_; 
v_tag_1589_ = 0;
struct lean_results_1 _res = {v___x_1588_, v_tag_1589_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1622_; 
lean_del_object(v___x_1569_);
lean_dec(v_snd_1567_);
lean_dec_ref(v_e_1554_);
lean_dec_ref(v_a_1553_);
lean_dec_ref(v_a_1550_);
lean_dec_ref(v_a_1549_);
v_tag_1622_ = 1;
struct lean_results_1 _res = {v___y_1573_, v_tag_1622_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1___redArg___boxed(lean_object** _args){
lean_object* v_a_1625_ = _args[0];
lean_object* v_a_1626_ = _args[1];
lean_object* v_a_1627_ = _args[2];
lean_object* v___x_1628_ = _args[3];
lean_object* v_a_1629_ = _args[4];
lean_object* v_e_1630_ = _args[5];
lean_object* v_a_1631_ = _args[6];
lean_object* v___y_1632_ = _args[7];
lean_object* v___y_1633_ = _args[8];
lean_object* v___y_1634_ = _args[9];
lean_object* v___y_1635_ = _args[10];
lean_object* v___y_1636_ = _args[11];
lean_object* v___y_1637_ = _args[12];
lean_object* v___y_1638_ = _args[13];
lean_object* v___y_1639_ = _args[14];
lean_object* v___y_1640_ = _args[15];
lean_object* v___y_1641_ = _args[16];
lean_object* v___y_1642_ = _args[17];
_start:
{
uint8_t v_a_111339__boxed_1643_; uint8_t v___x_111340__boxed_1644_; lean_object* v_res_1645_; 
v_a_111339__boxed_1643_ = lean_unbox(v_a_1627_);
v___x_111340__boxed_1644_ = lean_unbox(v___x_1628_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1___redArg(v_a_1625_, v_a_1626_, v_a_111339__boxed_1643_, v___x_111340__boxed_1644_, v_a_1629_, v_e_1630_, v_a_1631_, v___y_1632_, v___y_1633_, v___y_1634_, v___y_1635_, v___y_1636_, v___y_1637_, v___y_1638_, v___y_1639_, v___y_1640_, v___y_1641_);
v_res_1645_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1645_, 0, _res.v0);
}
lean_dec(v___y_1641_);
lean_dec_ref(v___y_1640_);
lean_dec(v___y_1639_);
lean_dec_ref(v___y_1638_);
lean_dec(v___y_1637_);
lean_dec_ref(v___y_1636_);
lean_dec(v___y_1635_);
lean_dec_ref(v___y_1634_);
lean_dec(v___y_1633_);
lean_dec(v___y_1632_);
return v_res_1645_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__2___redArg(lean_object* v_a_1646_, lean_object* v_a_1647_, uint8_t v_a_1648_, uint8_t v___x_1649_, lean_object* v_e_1650_, lean_object* v_a_1651_, lean_object* v___y_1652_, lean_object* v___y_1653_, lean_object* v___y_1654_, lean_object* v___y_1655_, lean_object* v___y_1656_, lean_object* v___y_1657_, lean_object* v___y_1658_, lean_object* v___y_1659_, lean_object* v___y_1660_, lean_object* v___y_1661_){
_start:
{
lean_object* v_snd_1663_; lean_object* v___x_1665_; uint8_t v_isShared_1666_; uint8_t v_isSharedCheck_1702_; 
v_snd_1663_ = lean_ctor_get(v_a_1651_, 1);
v_isSharedCheck_1702_ = !lean_is_exclusive(v_a_1651_);
if (v_isSharedCheck_1702_ == 0)
{
lean_object* v_unused_1703_; 
v_unused_1703_ = lean_ctor_get(v_a_1651_, 0);
lean_dec(v_unused_1703_);
v___x_1665_ = v_a_1651_;
v_isShared_1666_ = v_isSharedCheck_1702_;
goto v_resetjp_1664_;
}
else
{
lean_inc(v_snd_1663_);
lean_dec(v_a_1651_);
v___x_1665_ = lean_box(0);
v_isShared_1666_ = v_isSharedCheck_1702_;
goto v_resetjp_1664_;
}
v_resetjp_1664_:
{
lean_object* v___x_1667_; lean_object* v___x_1668_; lean_object* v___y_1669_; uint8_t v___y_1670_; 
v___x_1667_ = lean_box(0);
v___x_1668_ = lean_st_ref_get(v___y_1652_);
lean_inc(v_snd_1663_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v___x_1668_, v_snd_1663_, v___y_1658_, v___y_1659_, v___y_1660_, v___y_1661_);
v___y_1669_ = _res.v0;
v___y_1670_ = _res.v1;
}
lean_dec(v___x_1668_);
if (v___y_1670_ == 0)
{
lean_object* v_next_1671_; uint8_t v_ctor_1672_; 
v_next_1671_ = lean_ctor_get(v___y_1669_, 1);
lean_inc_ref(v_next_1671_);
v_ctor_1672_ = lean_ctor_get_uint8(v___y_1669_, sizeof(void*)*12 + 2);
if (v_ctor_1672_ == 0)
{
lean_dec(v___y_1669_);
goto v___jp_1673_;
}
else
{
lean_object* v___x_1686_; lean_object* v___y_1687_; uint8_t v___y_1688_; 
lean_inc_ref_n(v_a_1647_, 2);
v___x_1686_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1686_, 0, v___x_1667_);
lean_ctor_set(v___x_1686_, 1, v_a_1647_);
lean_inc_ref(v_e_1650_);
lean_inc_ref(v_a_1646_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1___redArg(v_a_1647_, v___y_1669_, v_a_1648_, v___x_1649_, v_a_1646_, v_e_1650_, v___x_1686_, v___y_1652_, v___y_1653_, v___y_1654_, v___y_1655_, v___y_1656_, v___y_1657_, v___y_1658_, v___y_1659_, v___y_1660_, v___y_1661_);
v___y_1687_ = _res.v0;
v___y_1688_ = _res.v1;
}
if (v___y_1688_ == 0)
{
lean_object* v_fst_1689_; lean_object* v___x_1691_; uint8_t v_isShared_1692_; uint8_t v_isSharedCheck_1699_; 
v_fst_1689_ = lean_ctor_get(v___y_1687_, 0);
v_isSharedCheck_1699_ = !lean_is_exclusive(v___y_1687_);
if (v_isSharedCheck_1699_ == 0)
{
lean_object* v_unused_1700_; 
v_unused_1700_ = lean_ctor_get(v___y_1687_, 1);
lean_dec(v_unused_1700_);
v___x_1691_ = v___y_1687_;
v_isShared_1692_ = v_isSharedCheck_1699_;
goto v_resetjp_1690_;
}
else
{
lean_inc(v_fst_1689_);
lean_dec(v___y_1687_);
v___x_1691_ = lean_box(0);
v_isShared_1692_ = v_isSharedCheck_1699_;
goto v_resetjp_1690_;
}
v_resetjp_1690_:
{
if (!lean_is_scalar(v_fst_1689_))
{
lean_object* v_val_1693_; uint8_t v___x_1694_; 
v_val_1693_ = lean_ctor_get(v_fst_1689_, 0);
v___x_1694_ = lean_unbox(v_val_1693_);
if (v___x_1694_ == 0)
{
lean_dec_ref_known(v_fst_1689_, 1);
lean_del_object(v___x_1691_);
goto v___jp_1673_;
}
else
{
lean_object* v___x_1696_; 
lean_dec_ref(v_next_1671_);
lean_del_object(v___x_1665_);
lean_dec_ref(v_e_1650_);
lean_dec_ref(v_a_1647_);
lean_dec_ref(v_a_1646_);
if (v_isShared_1692_ == 0)
{
lean_ctor_set(v___x_1691_, 1, v_snd_1663_);
v___x_1696_ = v___x_1691_;
goto v_reusejp_1695_;
}
else
{
lean_object* v_reuseFailAlloc_1698_; 
v_reuseFailAlloc_1698_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1698_, 0, v_fst_1689_);
lean_ctor_set(v_reuseFailAlloc_1698_, 1, v_snd_1663_);
v___x_1696_ = v_reuseFailAlloc_1698_;
goto v_reusejp_1695_;
}
v_reusejp_1695_:
{
uint8_t v_tag_1697_; 
v_tag_1697_ = 0;
struct lean_results_1 _res = {v___x_1696_, v_tag_1697_};
return _res;
}
}
}
else
{
lean_del_object(v___x_1691_);
goto v___jp_1673_;
}
}
}
else
{
lean_dec_ref(v_next_1671_);
lean_del_object(v___x_1665_);
lean_dec(v_snd_1663_);
lean_dec_ref(v_e_1650_);
lean_dec_ref(v_a_1647_);
lean_dec_ref(v_a_1646_);
struct lean_results_1 _res = {v___y_1687_, v___y_1688_};
return _res;
}
}
v___jp_1673_:
{
size_t v___x_1674_; size_t v___x_1675_; uint8_t v___x_1676_; 
v___x_1674_ = lean_ptr_addr(v_next_1671_);
v___x_1675_ = lean_ptr_addr(v_a_1646_);
v___x_1676_ = lean_usize_dec_eq(v___x_1674_, v___x_1675_);
if (v___x_1676_ == 0)
{
lean_object* v___x_1678_; 
lean_dec(v_snd_1663_);
if (v_isShared_1666_ == 0)
{
lean_ctor_set(v___x_1665_, 1, v_next_1671_);
lean_ctor_set(v___x_1665_, 0, v___x_1667_);
v___x_1678_ = v___x_1665_;
goto v_reusejp_1677_;
}
else
{
lean_object* v_reuseFailAlloc_1681_; 
v_reuseFailAlloc_1681_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1681_, 0, v___x_1667_);
lean_ctor_set(v_reuseFailAlloc_1681_, 1, v_next_1671_);
v___x_1678_ = v_reuseFailAlloc_1681_;
goto v_reusejp_1677_;
}
v_reusejp_1677_:
{
v_a_1651_ = v___x_1678_;
goto _start;
}
}
else
{
lean_object* v___x_1683_; 
lean_dec_ref(v_next_1671_);
lean_dec_ref(v_e_1650_);
lean_dec_ref(v_a_1647_);
lean_dec_ref(v_a_1646_);
if (v_isShared_1666_ == 0)
{
lean_ctor_set(v___x_1665_, 0, v___x_1667_);
v___x_1683_ = v___x_1665_;
goto v_reusejp_1682_;
}
else
{
lean_object* v_reuseFailAlloc_1685_; 
v_reuseFailAlloc_1685_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1685_, 0, v___x_1667_);
lean_ctor_set(v_reuseFailAlloc_1685_, 1, v_snd_1663_);
v___x_1683_ = v_reuseFailAlloc_1685_;
goto v_reusejp_1682_;
}
v_reusejp_1682_:
{
uint8_t v_tag_1684_; 
v_tag_1684_ = 0;
struct lean_results_1 _res = {v___x_1683_, v_tag_1684_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1701_; 
lean_del_object(v___x_1665_);
lean_dec(v_snd_1663_);
lean_dec_ref(v_e_1650_);
lean_dec_ref(v_a_1647_);
lean_dec_ref(v_a_1646_);
v_tag_1701_ = 1;
struct lean_results_1 _res = {v___y_1669_, v_tag_1701_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__2___redArg___boxed(lean_object** _args){
lean_object* v_a_1704_ = _args[0];
lean_object* v_a_1705_ = _args[1];
lean_object* v_a_1706_ = _args[2];
lean_object* v___x_1707_ = _args[3];
lean_object* v_e_1708_ = _args[4];
lean_object* v_a_1709_ = _args[5];
lean_object* v___y_1710_ = _args[6];
lean_object* v___y_1711_ = _args[7];
lean_object* v___y_1712_ = _args[8];
lean_object* v___y_1713_ = _args[9];
lean_object* v___y_1714_ = _args[10];
lean_object* v___y_1715_ = _args[11];
lean_object* v___y_1716_ = _args[12];
lean_object* v___y_1717_ = _args[13];
lean_object* v___y_1718_ = _args[14];
lean_object* v___y_1719_ = _args[15];
lean_object* v___y_1720_ = _args[16];
_start:
{
uint8_t v_a_111506__boxed_1721_; uint8_t v___x_111507__boxed_1722_; lean_object* v_res_1723_; 
v_a_111506__boxed_1721_ = lean_unbox(v_a_1706_);
v___x_111507__boxed_1722_ = lean_unbox(v___x_1707_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__2___redArg(v_a_1704_, v_a_1705_, v_a_111506__boxed_1721_, v___x_111507__boxed_1722_, v_e_1708_, v_a_1709_, v___y_1710_, v___y_1711_, v___y_1712_, v___y_1713_, v___y_1714_, v___y_1715_, v___y_1716_, v___y_1717_, v___y_1718_, v___y_1719_);
v_res_1723_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1723_, 0, _res.v0);
}
lean_dec(v___y_1719_);
lean_dec_ref(v___y_1718_);
lean_dec(v___y_1717_);
lean_dec_ref(v___y_1716_);
lean_dec(v___y_1715_);
lean_dec_ref(v___y_1714_);
lean_dec(v___y_1713_);
lean_dec_ref(v___y_1712_);
lean_dec(v___y_1711_);
lean_dec(v___y_1710_);
return v_res_1723_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateEqUp___closed__6(void){
_start:
{
lean_object* v___x_1736_; lean_object* v___x_1737_; lean_object* v___x_1738_; 
v___x_1736_ = lean_box(0);
v___x_1737_ = ((lean_object*)(l_Lean_Meta_Grind_propagateEqUp___closed__5));
v___x_1738_ = l_Lean_mkConst(v___x_1737_, v___x_1736_);
return v___x_1738_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateEqUp___closed__9(void){
_start:
{
lean_object* v___x_1744_; lean_object* v___x_1745_; lean_object* v___x_1746_; 
v___x_1744_ = lean_box(0);
v___x_1745_ = ((lean_object*)(l_Lean_Meta_Grind_propagateEqUp___closed__8));
v___x_1746_ = l_Lean_mkConst(v___x_1745_, v___x_1744_);
return v___x_1746_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateEqUp___closed__12(void){
_start:
{
lean_object* v___x_1752_; lean_object* v___x_1753_; lean_object* v___x_1754_; 
v___x_1752_ = lean_box(0);
v___x_1753_ = ((lean_object*)(l_Lean_Meta_Grind_propagateEqUp___closed__11));
v___x_1754_ = l_Lean_mkConst(v___x_1753_, v___x_1752_);
return v___x_1754_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateEqUp(lean_object* v_e_1755_, lean_object* v_a_1756_, lean_object* v_a_1757_, lean_object* v_a_1758_, lean_object* v_a_1759_, lean_object* v_a_1760_, lean_object* v_a_1761_, lean_object* v_a_1762_, lean_object* v_a_1763_, lean_object* v_a_1764_, lean_object* v_a_1765_){
_start:
{
lean_object* v___x_1776_; uint8_t v___x_1777_; 
v___x_1776_ = l_Lean_Expr_cleanupAnnotations(v_e_1755_);
v___x_1777_ = l_Lean_Expr_isApp(v___x_1776_);
if (v___x_1777_ == 0)
{
lean_dec_ref(v___x_1776_);
lean_dec_ref(v_e_1755_);
goto v___jp_1773_;
}
else
{
lean_object* v___x_1778_; uint8_t v___x_1779_; 
v___x_1778_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1776_);
v___x_1779_ = l_Lean_Expr_isApp(v___x_1778_);
if (v___x_1779_ == 0)
{
lean_dec_ref(v___x_1778_);
lean_dec_ref(v___x_1776_);
lean_dec_ref(v_e_1755_);
goto v___jp_1773_;
}
else
{
lean_object* v___x_1780_; uint8_t v___x_1781_; 
v___x_1780_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1778_);
v___x_1781_ = l_Lean_Expr_isApp(v___x_1780_);
if (v___x_1781_ == 0)
{
lean_dec_ref(v___x_1780_);
lean_dec_ref(v___x_1778_);
lean_dec_ref(v___x_1776_);
lean_dec_ref(v_e_1755_);
goto v___jp_1773_;
}
else
{
lean_object* v___x_1782_; lean_object* v___x_1783_; uint8_t v___x_1784_; 
v___x_1782_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1780_);
v___x_1783_ = ((lean_object*)(l_Lean_Meta_Grind_propagateEqUp___closed__1));
v___x_1784_ = l_Lean_Expr_isConstOf(v___x_1782_, v___x_1783_);
lean_dec_ref(v___x_1782_);
if (v___x_1784_ == 0)
{
lean_dec_ref(v___x_1780_);
lean_dec_ref(v___x_1778_);
lean_dec_ref(v___x_1776_);
lean_dec_ref(v_e_1755_);
goto v___jp_1773_;
}
else
{
lean_object* v_arg_1785_; lean_object* v_arg_1786_; lean_object* v_arg_1787_; lean_object* v___y_1788_; uint8_t v___y_1789_; 
v_arg_1785_ = lean_ctor_get(v___x_1776_, 1);
lean_inc_ref(v_arg_1785_);
lean_dec_ref(v___x_1776_);
v_arg_1786_ = lean_ctor_get(v___x_1778_, 1);
lean_inc_ref_n(v_arg_1786_, 2);
lean_dec_ref(v___x_1778_);
v_arg_1787_ = lean_ctor_get(v___x_1780_, 1);
lean_inc_ref(v_arg_1787_);
lean_dec_ref(v___x_1780_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getRootENode___redArg(v_arg_1786_, v_a_1756_, v_a_1762_, v_a_1763_, v_a_1764_, v_a_1765_);
v___y_1788_ = _res.v0;
v___y_1789_ = _res.v1;
}
if (v___y_1789_ == 0)
{
lean_object* v___y_1790_; uint8_t v___y_1791_; 
lean_inc_ref(v_arg_1785_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getRootENode___redArg(v_arg_1785_, v_a_1756_, v_a_1762_, v_a_1763_, v_a_1764_, v_a_1765_);
v___y_1790_ = _res.v0;
v___y_1791_ = _res.v1;
}
if (v___y_1791_ == 0)
{
lean_object* v_self_1792_; uint8_t v_ctor_1793_; lean_object* v_self_1794_; uint8_t v_ctor_1795_; lean_object* v___y_1797_; lean_object* v___y_1798_; lean_object* v___y_1799_; lean_object* v___y_1800_; lean_object* v___y_1801_; lean_object* v___y_1802_; lean_object* v___y_1803_; lean_object* v___y_1804_; lean_object* v___y_1805_; lean_object* v___y_1806_; lean_object* v___y_1807_; lean_object* v___y_1808_; lean_object* v___y_1809_; lean_object* v___y_1832_; lean_object* v___y_1833_; lean_object* v___y_1834_; lean_object* v___y_1835_; lean_object* v___y_1836_; lean_object* v___y_1837_; lean_object* v___y_1838_; lean_object* v___y_1839_; lean_object* v___y_1840_; lean_object* v___y_1841_; lean_object* v___y_1913_; uint8_t v___y_1914_; 
v_self_1792_ = lean_ctor_get(v___y_1788_, 0);
lean_inc_ref(v_self_1792_);
v_ctor_1793_ = lean_ctor_get_uint8(v___y_1788_, sizeof(void*)*12 + 2);
lean_dec(v___y_1788_);
v_self_1794_ = lean_ctor_get(v___y_1790_, 0);
lean_inc_ref(v_self_1794_);
v_ctor_1795_ = lean_ctor_get_uint8(v___y_1790_, sizeof(void*)*12 + 2);
lean_dec(v___y_1790_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getTrueExpr___redArg(v_a_1760_);
v___y_1913_ = _res.v0;
v___y_1914_ = _res.v1;
}
if (v___y_1914_ == 0)
{
size_t v___x_1915_; size_t v___x_1916_; uint8_t v___x_1917_; 
v___x_1915_ = lean_ptr_addr(v_self_1792_);
v___x_1916_ = lean_ptr_addr(v___y_1913_);
v___x_1917_ = lean_usize_dec_eq(v___x_1915_, v___x_1916_);
if (v___x_1917_ == 0)
{
size_t v___x_1918_; size_t v___x_1919_; uint8_t v___x_1920_; 
v___x_1918_ = lean_ptr_addr(v_self_1794_);
v___x_1919_ = lean_ptr_addr(v___y_1913_);
v___x_1920_ = lean_usize_dec_eq(v___x_1918_, v___x_1919_);
if (v___x_1920_ == 0)
{
size_t v___x_1921_; size_t v___x_1922_; uint8_t v___x_1923_; 
v___x_1921_ = lean_ptr_addr(v_self_1792_);
v___x_1922_ = lean_ptr_addr(v_self_1794_);
v___x_1923_ = lean_usize_dec_eq(v___x_1921_, v___x_1922_);
if (v___x_1923_ == 0)
{
lean_dec(v___y_1913_);
v___y_1832_ = v_a_1756_;
v___y_1833_ = v_a_1757_;
v___y_1834_ = v_a_1758_;
v___y_1835_ = v_a_1759_;
v___y_1836_ = v_a_1760_;
v___y_1837_ = v_a_1761_;
v___y_1838_ = v_a_1762_;
v___y_1839_ = v_a_1763_;
v___y_1840_ = v_a_1764_;
v___y_1841_ = v_a_1765_;
goto v___jp_1831_;
}
else
{
lean_object* v___x_1924_; lean_object* v___y_1925_; uint8_t v___y_1926_; 
v___x_1924_ = lean_st_ref_get(v_a_1756_);
lean_inc_ref(v_e_1755_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getRoot(v___x_1924_, v_e_1755_, v_a_1762_, v_a_1763_, v_a_1764_, v_a_1765_);
v___y_1925_ = _res.v0;
v___y_1926_ = _res.v1;
}
lean_dec(v___x_1924_);
if (v___y_1926_ == 0)
{
size_t v___x_1927_; size_t v___x_1928_; uint8_t v___x_1929_; 
v___x_1927_ = lean_ptr_addr(v___y_1925_);
lean_dec(v___y_1925_);
v___x_1928_ = lean_ptr_addr(v___y_1913_);
v___x_1929_ = lean_usize_dec_eq(v___x_1927_, v___x_1928_);
if (v___x_1929_ == 0)
{
lean_object* v___x_1930_; 
lean_inc_ref(v_arg_1785_);
lean_inc_ref(v_arg_1786_);
v___x_1930_ = lean_grind_mk_eq_proof(v_arg_1786_, v_arg_1785_, v_a_1756_, v_a_1757_, v_a_1758_, v_a_1759_, v_a_1760_, v_a_1761_, v_a_1762_, v_a_1763_, v_a_1764_, v_a_1765_);
if (lean_ptr_tag(v___x_1930_) == 0)
{
lean_object* v_a_1931_; lean_object* v___x_1932_; lean_object* v___y_1933_; uint8_t v___y_1934_; 
v_a_1931_ = lean_ctor_get(v___x_1930_, 0);
lean_inc(v_a_1931_);
lean_dec_ref_known(v___x_1930_, 1);
lean_inc_ref_n(v_e_1755_, 2);
v___x_1932_ = l_Lean_Meta_mkEqTrueCore(v_e_1755_, v_a_1931_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_pushEqCore___redArg(v_e_1755_, v___y_1913_, v___x_1932_, v___x_1929_, v_a_1756_, v_a_1758_, v_a_1762_, v_a_1763_, v_a_1764_, v_a_1765_);
v___y_1933_ = _res.v0;
v___y_1934_ = _res.v1;
}
if (v___y_1934_ == 0)
{
lean_dec(v___y_1933_);
v___y_1832_ = v_a_1756_;
v___y_1833_ = v_a_1757_;
v___y_1834_ = v_a_1758_;
v___y_1835_ = v_a_1759_;
v___y_1836_ = v_a_1760_;
v___y_1837_ = v_a_1761_;
v___y_1838_ = v_a_1762_;
v___y_1839_ = v_a_1763_;
v___y_1840_ = v_a_1764_;
v___y_1841_ = v_a_1765_;
goto v___jp_1831_;
}
else
{
lean_dec_ref(v_self_1794_);
lean_dec_ref(v_self_1792_);
lean_dec_ref(v_arg_1787_);
lean_dec_ref(v_arg_1786_);
lean_dec_ref(v_arg_1785_);
lean_dec_ref(v_e_1755_);
struct lean_results_1 _res = {v___y_1933_, v___y_1934_};
return _res;
}
}
else
{
lean_object* v_a_1935_; uint8_t v_tag_1936_; 
lean_dec(v___y_1913_);
lean_dec_ref(v_self_1794_);
lean_dec_ref(v_self_1792_);
lean_dec_ref(v_arg_1787_);
lean_dec_ref(v_arg_1786_);
lean_dec_ref(v_arg_1785_);
lean_dec_ref(v_e_1755_);
v_a_1935_ = lean_ctor_get(v___x_1930_, 0);
lean_inc(v_a_1935_);
lean_dec_ref_known(v___x_1930_, 1);
v_tag_1936_ = 1;
struct lean_results_1 _res = {v_a_1935_, v_tag_1936_};
return _res;
}
}
else
{
lean_dec(v___y_1913_);
v___y_1832_ = v_a_1756_;
v___y_1833_ = v_a_1757_;
v___y_1834_ = v_a_1758_;
v___y_1835_ = v_a_1759_;
v___y_1836_ = v_a_1760_;
v___y_1837_ = v_a_1761_;
v___y_1838_ = v_a_1762_;
v___y_1839_ = v_a_1763_;
v___y_1840_ = v_a_1764_;
v___y_1841_ = v_a_1765_;
goto v___jp_1831_;
}
}
else
{
uint8_t v_tag_1937_; 
lean_dec(v___y_1913_);
lean_dec_ref(v_self_1794_);
lean_dec_ref(v_self_1792_);
lean_dec_ref(v_arg_1787_);
lean_dec_ref(v_arg_1786_);
lean_dec_ref(v_arg_1785_);
lean_dec_ref(v_e_1755_);
v_tag_1937_ = 1;
struct lean_results_1 _res = {v___y_1925_, v_tag_1937_};
return _res;
}
}
}
else
{
lean_object* v___x_1938_; lean_object* v___y_1939_; uint8_t v___y_1940_; 
v___x_1938_ = lean_st_ref_get(v_a_1756_);
lean_inc_ref(v_e_1755_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getRoot(v___x_1938_, v_e_1755_, v_a_1762_, v_a_1763_, v_a_1764_, v_a_1765_);
v___y_1939_ = _res.v0;
v___y_1940_ = _res.v1;
}
lean_dec(v___x_1938_);
if (v___y_1940_ == 0)
{
size_t v___x_1941_; size_t v___x_1942_; uint8_t v___x_1943_; 
v___x_1941_ = lean_ptr_addr(v___y_1939_);
lean_dec(v___y_1939_);
v___x_1942_ = lean_ptr_addr(v_self_1792_);
v___x_1943_ = lean_usize_dec_eq(v___x_1941_, v___x_1942_);
if (v___x_1943_ == 0)
{
lean_object* v___x_1944_; 
lean_inc_ref(v_arg_1785_);
v___x_1944_ = lean_grind_mk_eq_proof(v_arg_1785_, v___y_1913_, v_a_1756_, v_a_1757_, v_a_1758_, v_a_1759_, v_a_1760_, v_a_1761_, v_a_1762_, v_a_1763_, v_a_1764_, v_a_1765_);
if (lean_ptr_tag(v___x_1944_) == 0)
{
lean_object* v_a_1945_; lean_object* v___x_1946_; lean_object* v___x_1947_; lean_object* v___y_1948_; uint8_t v___y_1949_; 
v_a_1945_ = lean_ctor_get(v___x_1944_, 0);
lean_inc(v_a_1945_);
lean_dec_ref_known(v___x_1944_, 1);
v___x_1946_ = lean_obj_once(&l_Lean_Meta_Grind_propagateEqUp___closed__9, &l_Lean_Meta_Grind_propagateEqUp___closed__9_once, _init_l_Lean_Meta_Grind_propagateEqUp___closed__9);
lean_inc_ref(v_arg_1785_);
lean_inc_ref_n(v_arg_1786_, 2);
v___x_1947_ = l_Lean_mkApp3(v___x_1946_, v_arg_1786_, v_arg_1785_, v_a_1945_);
lean_inc_ref(v_e_1755_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_pushEqCore___redArg(v_e_1755_, v_arg_1786_, v___x_1947_, v___x_1943_, v_a_1756_, v_a_1758_, v_a_1762_, v_a_1763_, v_a_1764_, v_a_1765_);
v___y_1948_ = _res.v0;
v___y_1949_ = _res.v1;
}
if (v___y_1949_ == 0)
{
lean_dec(v___y_1948_);
v___y_1832_ = v_a_1756_;
v___y_1833_ = v_a_1757_;
v___y_1834_ = v_a_1758_;
v___y_1835_ = v_a_1759_;
v___y_1836_ = v_a_1760_;
v___y_1837_ = v_a_1761_;
v___y_1838_ = v_a_1762_;
v___y_1839_ = v_a_1763_;
v___y_1840_ = v_a_1764_;
v___y_1841_ = v_a_1765_;
goto v___jp_1831_;
}
else
{
lean_dec_ref(v_self_1794_);
lean_dec_ref(v_self_1792_);
lean_dec_ref(v_arg_1787_);
lean_dec_ref(v_arg_1786_);
lean_dec_ref(v_arg_1785_);
lean_dec_ref(v_e_1755_);
struct lean_results_1 _res = {v___y_1948_, v___y_1949_};
return _res;
}
}
else
{
lean_object* v_a_1950_; uint8_t v_tag_1951_; 
lean_dec_ref(v_self_1794_);
lean_dec_ref(v_self_1792_);
lean_dec_ref(v_arg_1787_);
lean_dec_ref(v_arg_1786_);
lean_dec_ref(v_arg_1785_);
lean_dec_ref(v_e_1755_);
v_a_1950_ = lean_ctor_get(v___x_1944_, 0);
lean_inc(v_a_1950_);
lean_dec_ref_known(v___x_1944_, 1);
v_tag_1951_ = 1;
struct lean_results_1 _res = {v_a_1950_, v_tag_1951_};
return _res;
}
}
else
{
lean_dec(v___y_1913_);
v___y_1832_ = v_a_1756_;
v___y_1833_ = v_a_1757_;
v___y_1834_ = v_a_1758_;
v___y_1835_ = v_a_1759_;
v___y_1836_ = v_a_1760_;
v___y_1837_ = v_a_1761_;
v___y_1838_ = v_a_1762_;
v___y_1839_ = v_a_1763_;
v___y_1840_ = v_a_1764_;
v___y_1841_ = v_a_1765_;
goto v___jp_1831_;
}
}
else
{
uint8_t v_tag_1952_; 
lean_dec(v___y_1913_);
lean_dec_ref(v_self_1794_);
lean_dec_ref(v_self_1792_);
lean_dec_ref(v_arg_1787_);
lean_dec_ref(v_arg_1786_);
lean_dec_ref(v_arg_1785_);
lean_dec_ref(v_e_1755_);
v_tag_1952_ = 1;
struct lean_results_1 _res = {v___y_1939_, v_tag_1952_};
return _res;
}
}
}
else
{
lean_object* v___x_1953_; lean_object* v___y_1954_; uint8_t v___y_1955_; 
v___x_1953_ = lean_st_ref_get(v_a_1756_);
lean_inc_ref(v_e_1755_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getRoot(v___x_1953_, v_e_1755_, v_a_1762_, v_a_1763_, v_a_1764_, v_a_1765_);
v___y_1954_ = _res.v0;
v___y_1955_ = _res.v1;
}
lean_dec(v___x_1953_);
if (v___y_1955_ == 0)
{
size_t v___x_1956_; size_t v___x_1957_; uint8_t v___x_1958_; 
v___x_1956_ = lean_ptr_addr(v___y_1954_);
lean_dec(v___y_1954_);
v___x_1957_ = lean_ptr_addr(v_self_1794_);
v___x_1958_ = lean_usize_dec_eq(v___x_1956_, v___x_1957_);
if (v___x_1958_ == 0)
{
lean_object* v___x_1959_; 
lean_inc_ref(v_arg_1786_);
v___x_1959_ = lean_grind_mk_eq_proof(v_arg_1786_, v___y_1913_, v_a_1756_, v_a_1757_, v_a_1758_, v_a_1759_, v_a_1760_, v_a_1761_, v_a_1762_, v_a_1763_, v_a_1764_, v_a_1765_);
if (lean_ptr_tag(v___x_1959_) == 0)
{
lean_object* v_a_1960_; lean_object* v___x_1961_; lean_object* v___x_1962_; lean_object* v___y_1963_; uint8_t v___y_1964_; 
v_a_1960_ = lean_ctor_get(v___x_1959_, 0);
lean_inc(v_a_1960_);
lean_dec_ref_known(v___x_1959_, 1);
v___x_1961_ = lean_obj_once(&l_Lean_Meta_Grind_propagateEqUp___closed__12, &l_Lean_Meta_Grind_propagateEqUp___closed__12_once, _init_l_Lean_Meta_Grind_propagateEqUp___closed__12);
lean_inc_ref_n(v_arg_1785_, 2);
lean_inc_ref(v_arg_1786_);
v___x_1962_ = l_Lean_mkApp3(v___x_1961_, v_arg_1786_, v_arg_1785_, v_a_1960_);
lean_inc_ref(v_e_1755_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_pushEqCore___redArg(v_e_1755_, v_arg_1785_, v___x_1962_, v___x_1958_, v_a_1756_, v_a_1758_, v_a_1762_, v_a_1763_, v_a_1764_, v_a_1765_);
v___y_1963_ = _res.v0;
v___y_1964_ = _res.v1;
}
if (v___y_1964_ == 0)
{
lean_dec(v___y_1963_);
v___y_1832_ = v_a_1756_;
v___y_1833_ = v_a_1757_;
v___y_1834_ = v_a_1758_;
v___y_1835_ = v_a_1759_;
v___y_1836_ = v_a_1760_;
v___y_1837_ = v_a_1761_;
v___y_1838_ = v_a_1762_;
v___y_1839_ = v_a_1763_;
v___y_1840_ = v_a_1764_;
v___y_1841_ = v_a_1765_;
goto v___jp_1831_;
}
else
{
lean_dec_ref(v_self_1794_);
lean_dec_ref(v_self_1792_);
lean_dec_ref(v_arg_1787_);
lean_dec_ref(v_arg_1786_);
lean_dec_ref(v_arg_1785_);
lean_dec_ref(v_e_1755_);
struct lean_results_1 _res = {v___y_1963_, v___y_1964_};
return _res;
}
}
else
{
lean_object* v_a_1965_; uint8_t v_tag_1966_; 
lean_dec_ref(v_self_1794_);
lean_dec_ref(v_self_1792_);
lean_dec_ref(v_arg_1787_);
lean_dec_ref(v_arg_1786_);
lean_dec_ref(v_arg_1785_);
lean_dec_ref(v_e_1755_);
v_a_1965_ = lean_ctor_get(v___x_1959_, 0);
lean_inc(v_a_1965_);
lean_dec_ref_known(v___x_1959_, 1);
v_tag_1966_ = 1;
struct lean_results_1 _res = {v_a_1965_, v_tag_1966_};
return _res;
}
}
else
{
lean_dec(v___y_1913_);
v___y_1832_ = v_a_1756_;
v___y_1833_ = v_a_1757_;
v___y_1834_ = v_a_1758_;
v___y_1835_ = v_a_1759_;
v___y_1836_ = v_a_1760_;
v___y_1837_ = v_a_1761_;
v___y_1838_ = v_a_1762_;
v___y_1839_ = v_a_1763_;
v___y_1840_ = v_a_1764_;
v___y_1841_ = v_a_1765_;
goto v___jp_1831_;
}
}
else
{
uint8_t v_tag_1967_; 
lean_dec(v___y_1913_);
lean_dec_ref(v_self_1794_);
lean_dec_ref(v_self_1792_);
lean_dec_ref(v_arg_1787_);
lean_dec_ref(v_arg_1786_);
lean_dec_ref(v_arg_1785_);
lean_dec_ref(v_e_1755_);
v_tag_1967_ = 1;
struct lean_results_1 _res = {v___y_1954_, v_tag_1967_};
return _res;
}
}
}
else
{
uint8_t v_tag_1968_; 
lean_dec_ref(v_self_1794_);
lean_dec_ref(v_self_1792_);
lean_dec_ref(v_arg_1787_);
lean_dec_ref(v_arg_1786_);
lean_dec_ref(v_arg_1785_);
lean_dec_ref(v_e_1755_);
v_tag_1968_ = 1;
struct lean_results_1 _res = {v___y_1913_, v_tag_1968_};
return _res;
}
v___jp_1796_:
{
size_t v___x_1810_; size_t v___x_1811_; uint8_t v___x_1812_; 
v___x_1810_ = lean_ptr_addr(v_self_1792_);
lean_dec_ref(v_self_1792_);
v___x_1811_ = lean_ptr_addr(v___y_1805_);
lean_dec_ref(v___y_1805_);
v___x_1812_ = lean_usize_dec_eq(v___x_1810_, v___x_1811_);
if (v___x_1812_ == 0)
{
lean_dec_ref(v___y_1802_);
lean_dec_ref(v_self_1794_);
lean_dec_ref(v_arg_1786_);
lean_dec_ref(v_arg_1785_);
lean_dec_ref(v_e_1755_);
goto v___jp_1770_;
}
else
{
size_t v___x_1813_; size_t v___x_1814_; uint8_t v___x_1815_; 
v___x_1813_ = lean_ptr_addr(v_self_1794_);
lean_dec_ref(v_self_1794_);
v___x_1814_ = lean_ptr_addr(v___y_1802_);
lean_dec_ref(v___y_1802_);
v___x_1815_ = lean_usize_dec_eq(v___x_1813_, v___x_1814_);
if (v___x_1815_ == 0)
{
lean_dec_ref(v_arg_1786_);
lean_dec_ref(v_arg_1785_);
lean_dec_ref(v_e_1755_);
goto v___jp_1770_;
}
else
{
lean_object* v___y_1816_; uint8_t v___y_1817_; 
lean_inc_ref(v_arg_1786_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqBoolFalseProof(v_arg_1786_, v___y_1798_, v___y_1807_, v___y_1808_, v___y_1806_, v___y_1809_, v___y_1799_, v___y_1804_, v___y_1803_, v___y_1800_, v___y_1801_);
v___y_1816_ = _res.v0;
v___y_1817_ = _res.v1;
}
if (v___y_1817_ == 0)
{
lean_object* v___y_1818_; uint8_t v___y_1819_; 
lean_inc_ref(v_arg_1785_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqBoolTrueProof(v_arg_1785_, v___y_1798_, v___y_1807_, v___y_1808_, v___y_1806_, v___y_1809_, v___y_1799_, v___y_1804_, v___y_1803_, v___y_1800_, v___y_1801_);
v___y_1818_ = _res.v0;
v___y_1819_ = _res.v1;
}
if (v___y_1819_ == 0)
{
lean_object* v___x_1820_; lean_object* v___x_1821_; lean_object* v___x_1822_; lean_object* v___x_1823_; lean_object* v___x_1824_; lean_object* v___x_1825_; lean_object* v___x_1826_; 
v___x_1820_ = ((lean_object*)(l_Lean_Meta_Grind_propagateAndUp___closed__2));
v___x_1821_ = ((lean_object*)(l_Lean_Meta_Grind_propagateAndUp___closed__3));
v___x_1822_ = ((lean_object*)(l_Lean_Meta_Grind_propagateEqUp___closed__2));
lean_inc_ref(v___y_1797_);
v___x_1823_ = l_Lean_Name_mkStr4(v___x_1820_, v___x_1821_, v___y_1797_, v___x_1822_);
v___x_1824_ = lean_box(0);
v___x_1825_ = l_Lean_mkConst(v___x_1823_, v___x_1824_);
v___x_1826_ = l_Lean_mkApp4(v___x_1825_, v_arg_1786_, v_arg_1785_, v___y_1816_, v___y_1818_);
return l_Lean_Meta_Grind_pushEqFalse___redArg(v_e_1755_, v___x_1826_, v___y_1798_, v___y_1808_, v___y_1809_, v___y_1804_, v___y_1803_, v___y_1800_, v___y_1801_);
}
else
{
uint8_t v_tag_1829_; 
lean_dec(v___y_1816_);
lean_dec_ref(v_arg_1786_);
lean_dec_ref(v_arg_1785_);
lean_dec_ref(v_e_1755_);
v_tag_1829_ = 1;
struct lean_results_1 _res = {v___y_1818_, v_tag_1829_};
return _res;
}
}
else
{
uint8_t v_tag_1830_; 
lean_dec_ref(v_arg_1786_);
lean_dec_ref(v_arg_1785_);
lean_dec_ref(v_e_1755_);
v_tag_1830_ = 1;
struct lean_results_1 _res = {v___y_1816_, v_tag_1830_};
return _res;
}
}
}
}
v___jp_1831_:
{
lean_object* v___x_1842_; lean_object* v___x_1843_; uint8_t v___x_1844_; 
v___x_1842_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBoolDiseq___closed__0));
v___x_1843_ = ((lean_object*)(l_Lean_Meta_Grind_propagateEqUp___closed__3));
v___x_1844_ = l_Lean_Expr_isConstOf(v_arg_1787_, v___x_1843_);
lean_dec_ref(v_arg_1787_);
if (v___x_1844_ == 0)
{
lean_object* v___y_1845_; uint8_t v___y_1846_; 
lean_inc_ref(v_e_1755_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqFalse___redArg(v_e_1755_, v___y_1832_, v___y_1836_, v___y_1838_, v___y_1839_, v___y_1840_, v___y_1841_);
v___y_1845_ = _res.v0;
v___y_1846_ = _res.v1;
}
if (v___y_1846_ == 0)
{
uint8_t v___x_1847_; 
v___x_1847_ = lean_unbox(v___y_1845_);
if (v___x_1847_ == 0)
{
if (v_ctor_1793_ == 0)
{
lean_dec(v___y_1845_);
lean_dec_ref(v_self_1794_);
lean_dec_ref(v_self_1792_);
lean_dec_ref(v_arg_1786_);
lean_dec_ref(v_arg_1785_);
lean_dec_ref(v_e_1755_);
goto v___jp_1767_;
}
else
{
if (v_ctor_1795_ == 0)
{
lean_dec(v___y_1845_);
lean_dec_ref(v_self_1794_);
lean_dec_ref(v_self_1792_);
lean_dec_ref(v_arg_1786_);
lean_dec_ref(v_arg_1785_);
lean_dec_ref(v_e_1755_);
goto v___jp_1767_;
}
else
{
lean_object* v___x_1848_; lean_object* v___x_1849_; uint8_t v___x_1850_; 
v___x_1848_ = l_Lean_Expr_getAppFn(v_self_1792_);
v___x_1849_ = l_Lean_Expr_getAppFn(v_self_1794_);
v___x_1850_ = lean_expr_eqv(v___x_1848_, v___x_1849_);
lean_dec_ref(v___x_1849_);
lean_dec_ref(v___x_1848_);
if (v___x_1850_ == 0)
{
lean_object* v___x_1851_; lean_object* v___f_1852_; lean_object* v___y_1853_; uint8_t v___y_1854_; 
v___x_1851_ = lean_box(v___x_1784_);
lean_inc_ref(v_self_1794_);
lean_inc_ref(v_arg_1785_);
lean_inc_ref(v_arg_1786_);
lean_inc_ref_n(v_self_1792_, 2);
lean_inc(v___y_1845_);
v___f_1852_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateEqUp___lam__0___boxed), 18, 6);
lean_closure_set(v___f_1852_, 0, v___y_1845_);
lean_closure_set(v___f_1852_, 1, v___x_1851_);
lean_closure_set(v___f_1852_, 2, v_self_1792_);
lean_closure_set(v___f_1852_, 3, v_arg_1786_);
lean_closure_set(v___f_1852_, 4, v_arg_1785_);
lean_closure_set(v___f_1852_, 5, v_self_1794_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_hasSameType(v_self_1792_, v_self_1794_, v___y_1838_, v___y_1839_, v___y_1840_, v___y_1841_);
v___y_1853_ = _res.v0;
v___y_1854_ = _res.v1;
}
if (v___y_1854_ == 0)
{
uint8_t v___x_1855_; 
v___x_1855_ = lean_unbox(v___y_1853_);
lean_dec(v___y_1853_);
if (v___x_1855_ == 0)
{
lean_object* v___x_1856_; lean_object* v___x_1857_; lean_object* v___x_1858_; uint8_t v___x_1859_; lean_object* v___y_1860_; uint8_t v___y_1861_; 
lean_dec_ref(v___f_1852_);
lean_dec_ref(v_self_1792_);
v___x_1856_ = lean_box(0);
v___x_1857_ = lean_box(0);
lean_inc_ref(v_arg_1786_);
v___x_1858_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1858_, 0, v___x_1857_);
lean_ctor_set(v___x_1858_, 1, v_arg_1786_);
v___x_1859_ = lean_unbox(v___y_1845_);
lean_dec(v___y_1845_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__2___redArg(v_arg_1786_, v_arg_1785_, v___x_1859_, v___x_1784_, v_e_1755_, v___x_1858_, v___y_1832_, v___y_1833_, v___y_1834_, v___y_1835_, v___y_1836_, v___y_1837_, v___y_1838_, v___y_1839_, v___y_1840_, v___y_1841_);
v___y_1860_ = _res.v0;
v___y_1861_ = _res.v1;
}
if (v___y_1861_ == 0)
{
uint8_t v_tag_1862_; 
lean_dec(v___y_1860_);
v_tag_1862_ = 0;
struct lean_results_1 _res = {v___x_1856_, v_tag_1862_};
return _res;
}
else
{
uint8_t v_tag_1863_; 
v_tag_1863_ = 1;
struct lean_results_1 _res = {v___y_1860_, v_tag_1863_};
return _res;
}
}
else
{
lean_object* v___y_1864_; uint8_t v___y_1865_; 
lean_dec(v___y_1845_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_isLargeElimCtorApp(v_self_1792_, v___y_1838_, v___y_1839_, v___y_1840_, v___y_1841_);
v___y_1864_ = _res.v0;
v___y_1865_ = _res.v1;
}
lean_dec_ref(v_self_1792_);
if (v___y_1865_ == 0)
{
uint8_t v___x_1866_; 
v___x_1866_ = lean_unbox(v___y_1864_);
lean_dec(v___y_1864_);
if (v___x_1866_ == 0)
{
lean_object* v___x_1867_; uint8_t v_tag_1868_; 
lean_dec_ref(v___f_1852_);
lean_dec_ref(v_arg_1786_);
lean_dec_ref(v_arg_1785_);
lean_dec_ref(v_e_1755_);
v___x_1867_ = lean_box(0);
v_tag_1868_ = 0;
struct lean_results_1 _res = {v___x_1867_, v_tag_1868_};
return _res;
}
else
{
lean_object* v___y_1869_; uint8_t v___y_1870_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v_arg_1786_, v_arg_1785_, v___y_1838_, v___y_1839_, v___y_1840_, v___y_1841_);
v___y_1869_ = _res.v0;
v___y_1870_ = _res.v1;
}
if (v___y_1870_ == 0)
{
lean_object* v___x_1871_; lean_object* v___y_1872_; uint8_t v___y_1873_; 
v___x_1871_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1_spec__2___redArg___closed__1));
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_propagateEqUp_spec__0___redArg(v___x_1871_, v___y_1869_, v___f_1852_, v___y_1832_, v___y_1833_, v___y_1834_, v___y_1835_, v___y_1836_, v___y_1837_, v___y_1838_, v___y_1839_, v___y_1840_, v___y_1841_);
v___y_1872_ = _res.v0;
v___y_1873_ = _res.v1;
}
if (v___y_1873_ == 0)
{
lean_object* v___x_1874_; lean_object* v___x_1875_; 
v___x_1874_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1_spec__2___redArg___closed__4, &l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1_spec__2___redArg___closed__4_once, _init_l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1_spec__2___redArg___closed__4);
lean_inc_ref(v_e_1755_);
v___x_1875_ = l_Lean_mkAppB(v___x_1874_, v_e_1755_, v___y_1872_);
return l_Lean_Meta_Grind_pushEqFalse___redArg(v_e_1755_, v___x_1875_, v___y_1832_, v___y_1834_, v___y_1836_, v___y_1838_, v___y_1839_, v___y_1840_, v___y_1841_);
}
else
{
uint8_t v_tag_1878_; 
lean_dec_ref(v_e_1755_);
v_tag_1878_ = 1;
struct lean_results_1 _res = {v___y_1872_, v_tag_1878_};
return _res;
}
}
else
{
uint8_t v_tag_1879_; 
lean_dec_ref(v___f_1852_);
lean_dec_ref(v_e_1755_);
v_tag_1879_ = 1;
struct lean_results_1 _res = {v___y_1869_, v_tag_1879_};
return _res;
}
}
}
else
{
uint8_t v_tag_1880_; 
lean_dec_ref(v___f_1852_);
lean_dec_ref(v_arg_1786_);
lean_dec_ref(v_arg_1785_);
lean_dec_ref(v_e_1755_);
v_tag_1880_ = 1;
struct lean_results_1 _res = {v___y_1864_, v_tag_1880_};
return _res;
}
}
}
else
{
uint8_t v_tag_1881_; 
lean_dec_ref(v___f_1852_);
lean_dec(v___y_1845_);
lean_dec_ref(v_self_1792_);
lean_dec_ref(v_arg_1786_);
lean_dec_ref(v_arg_1785_);
lean_dec_ref(v_e_1755_);
v_tag_1881_ = 1;
struct lean_results_1 _res = {v___y_1853_, v_tag_1881_};
return _res;
}
}
else
{
lean_dec(v___y_1845_);
lean_dec_ref(v_self_1794_);
lean_dec_ref(v_self_1792_);
lean_dec_ref(v_arg_1786_);
lean_dec_ref(v_arg_1785_);
lean_dec_ref(v_e_1755_);
goto v___jp_1767_;
}
}
}
}
else
{
lean_object* v___x_1882_; uint8_t v_tag_1883_; 
lean_dec(v___y_1845_);
lean_dec_ref(v_self_1794_);
lean_dec_ref(v_self_1792_);
lean_dec_ref(v_arg_1786_);
lean_dec_ref(v_arg_1785_);
lean_dec_ref(v_e_1755_);
v___x_1882_ = lean_box(0);
v_tag_1883_ = 0;
struct lean_results_1 _res = {v___x_1882_, v_tag_1883_};
return _res;
}
}
else
{
uint8_t v_tag_1884_; 
lean_dec_ref(v_self_1794_);
lean_dec_ref(v_self_1792_);
lean_dec_ref(v_arg_1786_);
lean_dec_ref(v_arg_1785_);
lean_dec_ref(v_e_1755_);
v_tag_1884_ = 1;
struct lean_results_1 _res = {v___y_1845_, v_tag_1884_};
return _res;
}
}
else
{
lean_object* v___y_1885_; uint8_t v___y_1886_; 
lean_inc_ref(v_e_1755_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqFalse___redArg(v_e_1755_, v___y_1832_, v___y_1836_, v___y_1838_, v___y_1839_, v___y_1840_, v___y_1841_);
v___y_1885_ = _res.v0;
v___y_1886_ = _res.v1;
}
if (v___y_1886_ == 0)
{
uint8_t v___x_1887_; 
v___x_1887_ = lean_unbox(v___y_1885_);
lean_dec(v___y_1885_);
if (v___x_1887_ == 0)
{
lean_object* v___y_1888_; uint8_t v___y_1889_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getBoolTrueExpr___redArg(v___y_1836_);
v___y_1888_ = _res.v0;
v___y_1889_ = _res.v1;
}
if (v___y_1889_ == 0)
{
lean_object* v___y_1890_; uint8_t v___y_1891_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getBoolFalseExpr___redArg(v___y_1836_);
v___y_1890_ = _res.v0;
v___y_1891_ = _res.v1;
}
if (v___y_1891_ == 0)
{
size_t v___x_1892_; size_t v___x_1893_; uint8_t v___x_1894_; 
v___x_1892_ = lean_ptr_addr(v_self_1792_);
v___x_1893_ = lean_ptr_addr(v___y_1888_);
v___x_1894_ = lean_usize_dec_eq(v___x_1892_, v___x_1893_);
if (v___x_1894_ == 0)
{
v___y_1797_ = v___x_1842_;
v___y_1798_ = v___y_1832_;
v___y_1799_ = v___y_1837_;
v___y_1800_ = v___y_1840_;
v___y_1801_ = v___y_1841_;
v___y_1802_ = v___y_1888_;
v___y_1803_ = v___y_1839_;
v___y_1804_ = v___y_1838_;
v___y_1805_ = v___y_1890_;
v___y_1806_ = v___y_1835_;
v___y_1807_ = v___y_1833_;
v___y_1808_ = v___y_1834_;
v___y_1809_ = v___y_1836_;
goto v___jp_1796_;
}
else
{
size_t v___x_1895_; size_t v___x_1896_; uint8_t v___x_1897_; 
v___x_1895_ = lean_ptr_addr(v_self_1794_);
v___x_1896_ = lean_ptr_addr(v___y_1890_);
v___x_1897_ = lean_usize_dec_eq(v___x_1895_, v___x_1896_);
if (v___x_1897_ == 0)
{
v___y_1797_ = v___x_1842_;
v___y_1798_ = v___y_1832_;
v___y_1799_ = v___y_1837_;
v___y_1800_ = v___y_1840_;
v___y_1801_ = v___y_1841_;
v___y_1802_ = v___y_1888_;
v___y_1803_ = v___y_1839_;
v___y_1804_ = v___y_1838_;
v___y_1805_ = v___y_1890_;
v___y_1806_ = v___y_1835_;
v___y_1807_ = v___y_1833_;
v___y_1808_ = v___y_1834_;
v___y_1809_ = v___y_1836_;
goto v___jp_1796_;
}
else
{
lean_object* v___y_1898_; uint8_t v___y_1899_; 
lean_dec(v___y_1890_);
lean_dec(v___y_1888_);
lean_dec_ref(v_self_1794_);
lean_dec_ref(v_self_1792_);
lean_inc_ref(v_arg_1786_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqBoolTrueProof(v_arg_1786_, v___y_1832_, v___y_1833_, v___y_1834_, v___y_1835_, v___y_1836_, v___y_1837_, v___y_1838_, v___y_1839_, v___y_1840_, v___y_1841_);
v___y_1898_ = _res.v0;
v___y_1899_ = _res.v1;
}
if (v___y_1899_ == 0)
{
lean_object* v___y_1900_; uint8_t v___y_1901_; 
lean_inc_ref(v_arg_1785_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqBoolFalseProof(v_arg_1785_, v___y_1832_, v___y_1833_, v___y_1834_, v___y_1835_, v___y_1836_, v___y_1837_, v___y_1838_, v___y_1839_, v___y_1840_, v___y_1841_);
v___y_1900_ = _res.v0;
v___y_1901_ = _res.v1;
}
if (v___y_1901_ == 0)
{
lean_object* v___x_1902_; lean_object* v___x_1903_; 
v___x_1902_ = lean_obj_once(&l_Lean_Meta_Grind_propagateEqUp___closed__6, &l_Lean_Meta_Grind_propagateEqUp___closed__6_once, _init_l_Lean_Meta_Grind_propagateEqUp___closed__6);
v___x_1903_ = l_Lean_mkApp4(v___x_1902_, v_arg_1786_, v_arg_1785_, v___y_1898_, v___y_1900_);
return l_Lean_Meta_Grind_pushEqFalse___redArg(v_e_1755_, v___x_1903_, v___y_1832_, v___y_1834_, v___y_1836_, v___y_1838_, v___y_1839_, v___y_1840_, v___y_1841_);
}
else
{
uint8_t v_tag_1906_; 
lean_dec(v___y_1898_);
lean_dec_ref(v_arg_1786_);
lean_dec_ref(v_arg_1785_);
lean_dec_ref(v_e_1755_);
v_tag_1906_ = 1;
struct lean_results_1 _res = {v___y_1900_, v_tag_1906_};
return _res;
}
}
else
{
uint8_t v_tag_1907_; 
lean_dec_ref(v_arg_1786_);
lean_dec_ref(v_arg_1785_);
lean_dec_ref(v_e_1755_);
v_tag_1907_ = 1;
struct lean_results_1 _res = {v___y_1898_, v_tag_1907_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1908_; 
lean_dec(v___y_1888_);
lean_dec_ref(v_self_1794_);
lean_dec_ref(v_self_1792_);
lean_dec_ref(v_arg_1786_);
lean_dec_ref(v_arg_1785_);
lean_dec_ref(v_e_1755_);
v_tag_1908_ = 1;
struct lean_results_1 _res = {v___y_1890_, v_tag_1908_};
return _res;
}
}
else
{
uint8_t v_tag_1909_; 
lean_dec_ref(v_self_1794_);
lean_dec_ref(v_self_1792_);
lean_dec_ref(v_arg_1786_);
lean_dec_ref(v_arg_1785_);
lean_dec_ref(v_e_1755_);
v_tag_1909_ = 1;
struct lean_results_1 _res = {v___y_1888_, v_tag_1909_};
return _res;
}
}
else
{
lean_dec_ref(v_self_1794_);
lean_dec_ref(v_self_1792_);
return l_Lean_Meta_Grind_propagateBoolDiseq(v_e_1755_, v_arg_1786_, v_arg_1785_, v___y_1832_, v___y_1833_, v___y_1834_, v___y_1835_, v___y_1836_, v___y_1837_, v___y_1838_, v___y_1839_, v___y_1840_, v___y_1841_);
}
}
else
{
uint8_t v_tag_1912_; 
lean_dec_ref(v_self_1794_);
lean_dec_ref(v_self_1792_);
lean_dec_ref(v_arg_1786_);
lean_dec_ref(v_arg_1785_);
lean_dec_ref(v_e_1755_);
v_tag_1912_ = 1;
struct lean_results_1 _res = {v___y_1885_, v_tag_1912_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1969_; 
lean_dec(v___y_1788_);
lean_dec_ref(v_arg_1787_);
lean_dec_ref(v_arg_1786_);
lean_dec_ref(v_arg_1785_);
lean_dec_ref(v_e_1755_);
v_tag_1969_ = 1;
struct lean_results_1 _res = {v___y_1790_, v_tag_1969_};
return _res;
}
}
else
{
uint8_t v_tag_1970_; 
lean_dec_ref(v_arg_1787_);
lean_dec_ref(v_arg_1786_);
lean_dec_ref(v_arg_1785_);
lean_dec_ref(v_e_1755_);
v_tag_1970_ = 1;
struct lean_results_1 _res = {v___y_1788_, v_tag_1970_};
return _res;
}
}
}
}
}
v___jp_1767_:
{
lean_object* v___x_1768_; uint8_t v_tag_1769_; 
v___x_1768_ = lean_box(0);
v_tag_1769_ = 0;
struct lean_results_1 _res = {v___x_1768_, v_tag_1769_};
return _res;
}
v___jp_1770_:
{
lean_object* v___x_1771_; uint8_t v_tag_1772_; 
v___x_1771_ = lean_box(0);
v_tag_1772_ = 0;
struct lean_results_1 _res = {v___x_1771_, v_tag_1772_};
return _res;
}
v___jp_1773_:
{
lean_object* v___x_1774_; uint8_t v_tag_1775_; 
v___x_1774_ = lean_box(0);
v_tag_1775_ = 0;
struct lean_results_1 _res = {v___x_1774_, v_tag_1775_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateEqUp___boxed(lean_object* v_e_1971_, lean_object* v_a_1972_, lean_object* v_a_1973_, lean_object* v_a_1974_, lean_object* v_a_1975_, lean_object* v_a_1976_, lean_object* v_a_1977_, lean_object* v_a_1978_, lean_object* v_a_1979_, lean_object* v_a_1980_, lean_object* v_a_1981_, lean_object* v_a_1982_){
_start:
{
lean_object* v_res_1983_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateEqUp(v_e_1971_, v_a_1972_, v_a_1973_, v_a_1974_, v_a_1975_, v_a_1976_, v_a_1977_, v_a_1978_, v_a_1979_, v_a_1980_, v_a_1981_);
v_res_1983_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1983_, 0, _res.v0);
}
lean_dec(v_a_1981_);
lean_dec_ref(v_a_1980_);
lean_dec(v_a_1979_);
lean_dec_ref(v_a_1978_);
lean_dec(v_a_1977_);
lean_dec_ref(v_a_1976_);
lean_dec(v_a_1975_);
lean_dec_ref(v_a_1974_);
lean_dec(v_a_1973_);
lean_dec(v_a_1972_);
return v_res_1983_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_propagateEqUp_spec__0_spec__0(lean_object* v_00_u03b1_1984_, lean_object* v_name_1985_, uint8_t v_bi_1986_, lean_object* v_type_1987_, lean_object* v_k_1988_, uint8_t v_kind_1989_, lean_object* v___y_1990_, lean_object* v___y_1991_, lean_object* v___y_1992_, lean_object* v___y_1993_, lean_object* v___y_1994_, lean_object* v___y_1995_, lean_object* v___y_1996_, lean_object* v___y_1997_, lean_object* v___y_1998_, lean_object* v___y_1999_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_propagateEqUp_spec__0_spec__0___redArg(v_name_1985_, v_bi_1986_, v_type_1987_, v_k_1988_, v_kind_1989_, v___y_1990_, v___y_1991_, v___y_1992_, v___y_1993_, v___y_1994_, v___y_1995_, v___y_1996_, v___y_1997_, v___y_1998_, v___y_1999_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_propagateEqUp_spec__0_spec__0___boxed(lean_object** _args){
lean_object* v_00_u03b1_2003_ = _args[0];
lean_object* v_name_2004_ = _args[1];
lean_object* v_bi_2005_ = _args[2];
lean_object* v_type_2006_ = _args[3];
lean_object* v_k_2007_ = _args[4];
lean_object* v_kind_2008_ = _args[5];
lean_object* v___y_2009_ = _args[6];
lean_object* v___y_2010_ = _args[7];
lean_object* v___y_2011_ = _args[8];
lean_object* v___y_2012_ = _args[9];
lean_object* v___y_2013_ = _args[10];
lean_object* v___y_2014_ = _args[11];
lean_object* v___y_2015_ = _args[12];
lean_object* v___y_2016_ = _args[13];
lean_object* v___y_2017_ = _args[14];
lean_object* v___y_2018_ = _args[15];
lean_object* v___y_2019_ = _args[16];
_start:
{
uint8_t v_bi_boxed_2020_; uint8_t v_kind_boxed_2021_; lean_object* v_res_2022_; 
v_bi_boxed_2020_ = lean_unbox(v_bi_2005_);
v_kind_boxed_2021_ = lean_unbox(v_kind_2008_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_propagateEqUp_spec__0_spec__0(v_00_u03b1_2003_, v_name_2004_, v_bi_boxed_2020_, v_type_2006_, v_k_2007_, v_kind_boxed_2021_, v___y_2009_, v___y_2010_, v___y_2011_, v___y_2012_, v___y_2013_, v___y_2014_, v___y_2015_, v___y_2016_, v___y_2017_, v___y_2018_);
v_res_2022_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2022_, 0, _res.v0);
}
lean_dec(v___y_2018_);
lean_dec_ref(v___y_2017_);
lean_dec(v___y_2016_);
lean_dec_ref(v___y_2015_);
lean_dec(v___y_2014_);
lean_dec_ref(v___y_2013_);
lean_dec(v___y_2012_);
lean_dec_ref(v___y_2011_);
lean_dec(v___y_2010_);
lean_dec(v___y_2009_);
return v_res_2022_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_propagateEqUp_spec__0(lean_object* v_00_u03b1_2023_, lean_object* v_name_2024_, lean_object* v_type_2025_, lean_object* v_k_2026_, lean_object* v___y_2027_, lean_object* v___y_2028_, lean_object* v___y_2029_, lean_object* v___y_2030_, lean_object* v___y_2031_, lean_object* v___y_2032_, lean_object* v___y_2033_, lean_object* v___y_2034_, lean_object* v___y_2035_, lean_object* v___y_2036_){
_start:
{
return l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_propagateEqUp_spec__0___redArg(v_name_2024_, v_type_2025_, v_k_2026_, v___y_2027_, v___y_2028_, v___y_2029_, v___y_2030_, v___y_2031_, v___y_2032_, v___y_2033_, v___y_2034_, v___y_2035_, v___y_2036_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_propagateEqUp_spec__0___boxed(lean_object* v_00_u03b1_2040_, lean_object* v_name_2041_, lean_object* v_type_2042_, lean_object* v_k_2043_, lean_object* v___y_2044_, lean_object* v___y_2045_, lean_object* v___y_2046_, lean_object* v___y_2047_, lean_object* v___y_2048_, lean_object* v___y_2049_, lean_object* v___y_2050_, lean_object* v___y_2051_, lean_object* v___y_2052_, lean_object* v___y_2053_, lean_object* v___y_2054_){
_start:
{
lean_object* v_res_2055_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_Grind_propagateEqUp_spec__0(v_00_u03b1_2040_, v_name_2041_, v_type_2042_, v_k_2043_, v___y_2044_, v___y_2045_, v___y_2046_, v___y_2047_, v___y_2048_, v___y_2049_, v___y_2050_, v___y_2051_, v___y_2052_, v___y_2053_);
v_res_2055_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2055_, 0, _res.v0);
}
lean_dec(v___y_2053_);
lean_dec_ref(v___y_2052_);
lean_dec(v___y_2051_);
lean_dec_ref(v___y_2050_);
lean_dec(v___y_2049_);
lean_dec_ref(v___y_2048_);
lean_dec(v___y_2047_);
lean_dec_ref(v___y_2046_);
lean_dec(v___y_2045_);
lean_dec(v___y_2044_);
return v_res_2055_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1(lean_object* v_a_2056_, lean_object* v_a_2057_, uint8_t v_a_2058_, uint8_t v___x_2059_, lean_object* v_a_2060_, lean_object* v_e_2061_, lean_object* v_inst_2062_, lean_object* v_a_2063_, lean_object* v___y_2064_, lean_object* v___y_2065_, lean_object* v___y_2066_, lean_object* v___y_2067_, lean_object* v___y_2068_, lean_object* v___y_2069_, lean_object* v___y_2070_, lean_object* v___y_2071_, lean_object* v___y_2072_, lean_object* v___y_2073_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1___redArg(v_a_2056_, v_a_2057_, v_a_2058_, v___x_2059_, v_a_2060_, v_e_2061_, v_a_2063_, v___y_2064_, v___y_2065_, v___y_2066_, v___y_2067_, v___y_2068_, v___y_2069_, v___y_2070_, v___y_2071_, v___y_2072_, v___y_2073_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1___boxed(lean_object** _args){
lean_object* v_a_2077_ = _args[0];
lean_object* v_a_2078_ = _args[1];
lean_object* v_a_2079_ = _args[2];
lean_object* v___x_2080_ = _args[3];
lean_object* v_a_2081_ = _args[4];
lean_object* v_e_2082_ = _args[5];
lean_object* v_inst_2083_ = _args[6];
lean_object* v_a_2084_ = _args[7];
lean_object* v___y_2085_ = _args[8];
lean_object* v___y_2086_ = _args[9];
lean_object* v___y_2087_ = _args[10];
lean_object* v___y_2088_ = _args[11];
lean_object* v___y_2089_ = _args[12];
lean_object* v___y_2090_ = _args[13];
lean_object* v___y_2091_ = _args[14];
lean_object* v___y_2092_ = _args[15];
lean_object* v___y_2093_ = _args[16];
lean_object* v___y_2094_ = _args[17];
lean_object* v___y_2095_ = _args[18];
_start:
{
uint8_t v_a_112300__boxed_2096_; uint8_t v___x_112301__boxed_2097_; lean_object* v_res_2098_; 
v_a_112300__boxed_2096_ = lean_unbox(v_a_2079_);
v___x_112301__boxed_2097_ = lean_unbox(v___x_2080_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1(v_a_2077_, v_a_2078_, v_a_112300__boxed_2096_, v___x_112301__boxed_2097_, v_a_2081_, v_e_2082_, v_inst_2083_, v_a_2084_, v___y_2085_, v___y_2086_, v___y_2087_, v___y_2088_, v___y_2089_, v___y_2090_, v___y_2091_, v___y_2092_, v___y_2093_, v___y_2094_);
v_res_2098_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2098_, 0, _res.v0);
}
lean_dec(v___y_2094_);
lean_dec_ref(v___y_2093_);
lean_dec(v___y_2092_);
lean_dec_ref(v___y_2091_);
lean_dec(v___y_2090_);
lean_dec_ref(v___y_2089_);
lean_dec(v___y_2088_);
lean_dec_ref(v___y_2087_);
lean_dec(v___y_2086_);
lean_dec(v___y_2085_);
return v_res_2098_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__2(lean_object* v_a_2099_, lean_object* v_a_2100_, uint8_t v_a_2101_, uint8_t v___x_2102_, lean_object* v_e_2103_, lean_object* v_inst_2104_, lean_object* v_a_2105_, lean_object* v___y_2106_, lean_object* v___y_2107_, lean_object* v___y_2108_, lean_object* v___y_2109_, lean_object* v___y_2110_, lean_object* v___y_2111_, lean_object* v___y_2112_, lean_object* v___y_2113_, lean_object* v___y_2114_, lean_object* v___y_2115_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__2___redArg(v_a_2099_, v_a_2100_, v_a_2101_, v___x_2102_, v_e_2103_, v_a_2105_, v___y_2106_, v___y_2107_, v___y_2108_, v___y_2109_, v___y_2110_, v___y_2111_, v___y_2112_, v___y_2113_, v___y_2114_, v___y_2115_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__2___boxed(lean_object** _args){
lean_object* v_a_2119_ = _args[0];
lean_object* v_a_2120_ = _args[1];
lean_object* v_a_2121_ = _args[2];
lean_object* v___x_2122_ = _args[3];
lean_object* v_e_2123_ = _args[4];
lean_object* v_inst_2124_ = _args[5];
lean_object* v_a_2125_ = _args[6];
lean_object* v___y_2126_ = _args[7];
lean_object* v___y_2127_ = _args[8];
lean_object* v___y_2128_ = _args[9];
lean_object* v___y_2129_ = _args[10];
lean_object* v___y_2130_ = _args[11];
lean_object* v___y_2131_ = _args[12];
lean_object* v___y_2132_ = _args[13];
lean_object* v___y_2133_ = _args[14];
lean_object* v___y_2134_ = _args[15];
lean_object* v___y_2135_ = _args[16];
lean_object* v___y_2136_ = _args[17];
_start:
{
uint8_t v_a_112357__boxed_2137_; uint8_t v___x_112358__boxed_2138_; lean_object* v_res_2139_; 
v_a_112357__boxed_2137_ = lean_unbox(v_a_2121_);
v___x_112358__boxed_2138_ = lean_unbox(v___x_2122_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__2(v_a_2119_, v_a_2120_, v_a_112357__boxed_2137_, v___x_112358__boxed_2138_, v_e_2123_, v_inst_2124_, v_a_2125_, v___y_2126_, v___y_2127_, v___y_2128_, v___y_2129_, v___y_2130_, v___y_2131_, v___y_2132_, v___y_2133_, v___y_2134_, v___y_2135_);
v_res_2139_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2139_, 0, _res.v0);
}
lean_dec(v___y_2135_);
lean_dec_ref(v___y_2134_);
lean_dec(v___y_2133_);
lean_dec_ref(v___y_2132_);
lean_dec(v___y_2131_);
lean_dec_ref(v___y_2130_);
lean_dec(v___y_2129_);
lean_dec_ref(v___y_2128_);
lean_dec(v___y_2127_);
lean_dec(v___y_2126_);
return v_res_2139_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1_spec__2(lean_object* v_a_2140_, lean_object* v_a_2141_, uint8_t v_a_2142_, uint8_t v___x_2143_, lean_object* v_a_2144_, lean_object* v_e_2145_, lean_object* v_inst_2146_, lean_object* v_a_2147_, lean_object* v___y_2148_, lean_object* v___y_2149_, lean_object* v___y_2150_, lean_object* v___y_2151_, lean_object* v___y_2152_, lean_object* v___y_2153_, lean_object* v___y_2154_, lean_object* v___y_2155_, lean_object* v___y_2156_, lean_object* v___y_2157_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1_spec__2___redArg(v_a_2140_, v_a_2141_, v_a_2142_, v___x_2143_, v_a_2144_, v_e_2145_, v_a_2147_, v___y_2148_, v___y_2149_, v___y_2150_, v___y_2151_, v___y_2152_, v___y_2153_, v___y_2154_, v___y_2155_, v___y_2156_, v___y_2157_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1_spec__2___boxed(lean_object** _args){
lean_object* v_a_2161_ = _args[0];
lean_object* v_a_2162_ = _args[1];
lean_object* v_a_2163_ = _args[2];
lean_object* v___x_2164_ = _args[3];
lean_object* v_a_2165_ = _args[4];
lean_object* v_e_2166_ = _args[5];
lean_object* v_inst_2167_ = _args[6];
lean_object* v_a_2168_ = _args[7];
lean_object* v___y_2169_ = _args[8];
lean_object* v___y_2170_ = _args[9];
lean_object* v___y_2171_ = _args[10];
lean_object* v___y_2172_ = _args[11];
lean_object* v___y_2173_ = _args[12];
lean_object* v___y_2174_ = _args[13];
lean_object* v___y_2175_ = _args[14];
lean_object* v___y_2176_ = _args[15];
lean_object* v___y_2177_ = _args[16];
lean_object* v___y_2178_ = _args[17];
lean_object* v___y_2179_ = _args[18];
_start:
{
uint8_t v_a_112411__boxed_2180_; uint8_t v___x_112412__boxed_2181_; lean_object* v_res_2182_; 
v_a_112411__boxed_2180_ = lean_unbox(v_a_2163_);
v___x_112412__boxed_2181_ = lean_unbox(v___x_2164_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateEqUp_spec__1_spec__2(v_a_2161_, v_a_2162_, v_a_112411__boxed_2180_, v___x_112412__boxed_2181_, v_a_2165_, v_e_2166_, v_inst_2167_, v_a_2168_, v___y_2169_, v___y_2170_, v___y_2171_, v___y_2172_, v___y_2173_, v___y_2174_, v___y_2175_, v___y_2176_, v___y_2177_, v___y_2178_);
v_res_2182_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2182_, 0, _res.v0);
}
lean_dec(v___y_2178_);
lean_dec_ref(v___y_2177_);
lean_dec(v___y_2176_);
lean_dec_ref(v___y_2175_);
lean_dec(v___y_2174_);
lean_dec_ref(v___y_2173_);
lean_dec(v___y_2172_);
lean_dec_ref(v___y_2171_);
lean_dec(v___y_2170_);
lean_dec(v___y_2169_);
return v_res_2182_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateEqUp___regBuiltin_Lean_Meta_Grind_propagateEqUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_3679734062____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_2184_; lean_object* v___x_2185_; 
v___x_2184_ = ((lean_object*)(l_Lean_Meta_Grind_propagateEqUp___closed__1));
v___x_2185_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateEqUp___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(v___x_2184_, v___x_2185_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateEqUp___regBuiltin_Lean_Meta_Grind_propagateEqUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_3679734062____hygCtx___hyg_9____boxed(lean_object* v_a_2188_){
_start:
{
lean_object* v_res_2189_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateEqUp___regBuiltin_Lean_Meta_Grind_propagateEqUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_3679734062____hygCtx___hyg_9_();
v_res_2189_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2189_, 0, _res.v0);
}
return v_res_2189_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateEqDown_spec__0(lean_object* v_e_2190_, lean_object* v_as_2191_, size_t v_sz_2192_, size_t v_i_2193_, lean_object* v_b_2194_, lean_object* v___y_2195_, lean_object* v___y_2196_, lean_object* v___y_2197_, lean_object* v___y_2198_, lean_object* v___y_2199_, lean_object* v___y_2200_, lean_object* v___y_2201_, lean_object* v___y_2202_, lean_object* v___y_2203_, lean_object* v___y_2204_){
_start:
{
uint8_t v___x_2206_; 
v___x_2206_ = lean_usize_dec_lt(v_i_2193_, v_sz_2192_);
if (v___x_2206_ == 0)
{
uint8_t v_tag_2207_; 
lean_dec_ref(v_e_2190_);
v_tag_2207_ = 0;
struct lean_results_1 _res = {v_b_2194_, v_tag_2207_};
return _res;
}
else
{
lean_object* v___x_2208_; lean_object* v_a_2209_; lean_object* v___y_2210_; uint8_t v___y_2211_; 
v___x_2208_ = lean_box(0);
v_a_2209_ = lean_array_uget_borrowed(v_as_2191_, v_i_2193_);
lean_inc_ref(v_e_2190_);
lean_inc(v_a_2209_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_instantiateExtTheorem(v_a_2209_, v_e_2190_, v___y_2195_, v___y_2196_, v___y_2197_, v___y_2198_, v___y_2199_, v___y_2200_, v___y_2201_, v___y_2202_, v___y_2203_, v___y_2204_);
v___y_2210_ = _res.v0;
v___y_2211_ = _res.v1;
}
if (v___y_2211_ == 0)
{
size_t v___x_2212_; size_t v___x_2213_; 
lean_dec(v___y_2210_);
v___x_2212_ = ((size_t)1ULL);
v___x_2213_ = lean_usize_add(v_i_2193_, v___x_2212_);
v_i_2193_ = v___x_2213_;
v_b_2194_ = v___x_2208_;
goto _start;
}
else
{
lean_dec_ref(v_e_2190_);
struct lean_results_1 _res = {v___y_2210_, v___y_2211_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateEqDown_spec__0___boxed(lean_object* v_e_2216_, lean_object* v_as_2217_, lean_object* v_sz_2218_, lean_object* v_i_2219_, lean_object* v_b_2220_, lean_object* v___y_2221_, lean_object* v___y_2222_, lean_object* v___y_2223_, lean_object* v___y_2224_, lean_object* v___y_2225_, lean_object* v___y_2226_, lean_object* v___y_2227_, lean_object* v___y_2228_, lean_object* v___y_2229_, lean_object* v___y_2230_, lean_object* v___y_2231_){
_start:
{
size_t v_sz_boxed_2232_; size_t v_i_boxed_2233_; lean_object* v_res_2234_; 
v_sz_boxed_2232_ = lean_unbox_usize(v_sz_2218_);
lean_dec(v_sz_2218_);
v_i_boxed_2233_ = lean_unbox_usize(v_i_2219_);
lean_dec(v_i_2219_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateEqDown_spec__0(v_e_2216_, v_as_2217_, v_sz_boxed_2232_, v_i_boxed_2233_, v_b_2220_, v___y_2221_, v___y_2222_, v___y_2223_, v___y_2224_, v___y_2225_, v___y_2226_, v___y_2227_, v___y_2228_, v___y_2229_, v___y_2230_);
v_res_2234_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2234_, 0, _res.v0);
}
lean_dec(v___y_2230_);
lean_dec_ref(v___y_2229_);
lean_dec(v___y_2228_);
lean_dec_ref(v___y_2227_);
lean_dec(v___y_2226_);
lean_dec_ref(v___y_2225_);
lean_dec(v___y_2224_);
lean_dec_ref(v___y_2223_);
lean_dec(v___y_2222_);
lean_dec(v___y_2221_);
lean_dec_ref(v_as_2217_);
return v_res_2234_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateEqDown(lean_object* v_e_2238_, lean_object* v_a_2239_, lean_object* v_a_2240_, lean_object* v_a_2241_, lean_object* v_a_2242_, lean_object* v_a_2243_, lean_object* v_a_2244_, lean_object* v_a_2245_, lean_object* v_a_2246_, lean_object* v_a_2247_, lean_object* v_a_2248_){
_start:
{
lean_object* v___y_2259_; uint8_t v___y_2260_; 
lean_inc_ref(v_e_2238_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqTrue___redArg(v_e_2238_, v_a_2239_, v_a_2243_, v_a_2245_, v_a_2246_, v_a_2247_, v_a_2248_);
v___y_2259_ = _res.v0;
v___y_2260_ = _res.v1;
}
if (v___y_2260_ == 0)
{
uint8_t v___x_2261_; 
v___x_2261_ = lean_unbox(v___y_2259_);
lean_dec(v___y_2259_);
if (v___x_2261_ == 0)
{
lean_object* v___y_2262_; uint8_t v___y_2263_; 
lean_inc_ref(v_e_2238_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqFalse___redArg(v_e_2238_, v_a_2239_, v_a_2243_, v_a_2245_, v_a_2246_, v_a_2247_, v_a_2248_);
v___y_2262_ = _res.v0;
v___y_2263_ = _res.v1;
}
if (v___y_2263_ == 0)
{
uint8_t v___x_2264_; 
v___x_2264_ = lean_unbox(v___y_2262_);
lean_dec(v___y_2262_);
if (v___x_2264_ == 0)
{
lean_object* v___x_2265_; uint8_t v_tag_2266_; 
lean_dec_ref(v_e_2238_);
v___x_2265_ = lean_box(0);
v_tag_2266_ = 0;
struct lean_results_1 _res = {v___x_2265_, v_tag_2266_};
return _res;
}
else
{
lean_object* v___x_2267_; uint8_t v___x_2268_; 
v___x_2267_ = l_Lean_Expr_cleanupAnnotations(v_e_2238_);
v___x_2268_ = l_Lean_Expr_isApp(v___x_2267_);
if (v___x_2268_ == 0)
{
lean_dec_ref(v___x_2267_);
lean_dec_ref(v_e_2238_);
goto v___jp_2250_;
}
else
{
lean_object* v___x_2269_; uint8_t v___x_2270_; 
v___x_2269_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2267_);
v___x_2270_ = l_Lean_Expr_isApp(v___x_2269_);
if (v___x_2270_ == 0)
{
lean_dec_ref(v___x_2269_);
lean_dec_ref(v___x_2267_);
lean_dec_ref(v_e_2238_);
goto v___jp_2250_;
}
else
{
lean_object* v___x_2271_; uint8_t v___x_2272_; 
v___x_2271_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2269_);
v___x_2272_ = l_Lean_Expr_isApp(v___x_2271_);
if (v___x_2272_ == 0)
{
lean_dec_ref(v___x_2271_);
lean_dec_ref(v___x_2269_);
lean_dec_ref(v___x_2267_);
lean_dec_ref(v_e_2238_);
goto v___jp_2250_;
}
else
{
lean_object* v___x_2273_; lean_object* v___x_2274_; uint8_t v___x_2275_; 
v___x_2273_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2271_);
v___x_2274_ = ((lean_object*)(l_Lean_Meta_Grind_propagateEqUp___closed__1));
v___x_2275_ = l_Lean_Expr_isConstOf(v___x_2273_, v___x_2274_);
lean_dec_ref(v___x_2273_);
if (v___x_2275_ == 0)
{
lean_dec_ref(v___x_2271_);
lean_dec_ref(v___x_2269_);
lean_dec_ref(v___x_2267_);
lean_dec_ref(v_e_2238_);
goto v___jp_2250_;
}
else
{
lean_object* v_arg_2276_; lean_object* v_arg_2277_; lean_object* v_arg_2278_; lean_object* v___y_2280_; lean_object* v___y_2281_; lean_object* v___y_2282_; lean_object* v___y_2283_; lean_object* v___y_2284_; lean_object* v___y_2285_; lean_object* v___y_2286_; lean_object* v___y_2287_; lean_object* v___y_2288_; lean_object* v___y_2289_; lean_object* v___y_2300_; lean_object* v___y_2301_; lean_object* v___y_2302_; lean_object* v___y_2303_; lean_object* v___y_2304_; lean_object* v___y_2305_; lean_object* v___y_2306_; lean_object* v___y_2307_; lean_object* v___y_2308_; lean_object* v___y_2309_; lean_object* v___x_2330_; uint8_t v___x_2331_; 
v_arg_2276_ = lean_ctor_get(v___x_2267_, 1);
lean_inc_ref(v_arg_2276_);
lean_dec_ref(v___x_2267_);
v_arg_2277_ = lean_ctor_get(v___x_2269_, 1);
lean_inc_ref(v_arg_2277_);
lean_dec_ref(v___x_2269_);
v_arg_2278_ = lean_ctor_get(v___x_2271_, 1);
lean_inc_ref(v_arg_2278_);
lean_dec_ref(v___x_2271_);
v___x_2330_ = ((lean_object*)(l_Lean_Meta_Grind_propagateEqUp___closed__3));
v___x_2331_ = l_Lean_Expr_isConstOf(v_arg_2278_, v___x_2330_);
if (v___x_2331_ == 0)
{
v___y_2300_ = v_a_2239_;
v___y_2301_ = v_a_2240_;
v___y_2302_ = v_a_2241_;
v___y_2303_ = v_a_2242_;
v___y_2304_ = v_a_2243_;
v___y_2305_ = v_a_2244_;
v___y_2306_ = v_a_2245_;
v___y_2307_ = v_a_2246_;
v___y_2308_ = v_a_2247_;
v___y_2309_ = v_a_2248_;
goto v___jp_2299_;
}
else
{
lean_object* v___y_2332_; uint8_t v___y_2333_; 
lean_inc_ref(v_arg_2276_);
lean_inc_ref(v_arg_2277_);
lean_inc_ref(v_e_2238_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBoolDiseq(v_e_2238_, v_arg_2277_, v_arg_2276_, v_a_2239_, v_a_2240_, v_a_2241_, v_a_2242_, v_a_2243_, v_a_2244_, v_a_2245_, v_a_2246_, v_a_2247_, v_a_2248_);
v___y_2332_ = _res.v0;
v___y_2333_ = _res.v1;
}
if (v___y_2333_ == 0)
{
lean_dec(v___y_2332_);
v___y_2300_ = v_a_2239_;
v___y_2301_ = v_a_2240_;
v___y_2302_ = v_a_2241_;
v___y_2303_ = v_a_2242_;
v___y_2304_ = v_a_2243_;
v___y_2305_ = v_a_2244_;
v___y_2306_ = v_a_2245_;
v___y_2307_ = v_a_2246_;
v___y_2308_ = v_a_2247_;
v___y_2309_ = v_a_2248_;
goto v___jp_2299_;
}
else
{
lean_dec_ref(v_arg_2278_);
lean_dec_ref(v_arg_2277_);
lean_dec_ref(v_arg_2276_);
lean_dec_ref(v_e_2238_);
struct lean_results_1 _res = {v___y_2332_, v___y_2333_};
return _res;
}
}
v___jp_2279_:
{
lean_object* v___y_2290_; uint8_t v___y_2291_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getExtTheorems(v_arg_2278_, v___y_2289_, v___y_2282_, v___y_2285_, v___y_2288_, v___y_2284_, v___y_2280_, v___y_2287_, v___y_2281_, v___y_2283_, v___y_2286_);
v___y_2290_ = _res.v0;
v___y_2291_ = _res.v1;
}
if (v___y_2291_ == 0)
{
lean_object* v___x_2292_; size_t v_sz_2293_; size_t v___x_2294_; lean_object* v___y_2295_; uint8_t v___y_2296_; 
v___x_2292_ = lean_box(0);
v_sz_2293_ = lean_array_size(v___y_2290_);
v___x_2294_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateEqDown_spec__0(v_e_2238_, v___y_2290_, v_sz_2293_, v___x_2294_, v___x_2292_, v___y_2289_, v___y_2282_, v___y_2285_, v___y_2288_, v___y_2284_, v___y_2280_, v___y_2287_, v___y_2281_, v___y_2283_, v___y_2286_);
v___y_2295_ = _res.v0;
v___y_2296_ = _res.v1;
}
lean_dec(v___y_2290_);
if (v___y_2296_ == 0)
{
uint8_t v_tag_2297_; 
lean_dec(v___y_2295_);
v_tag_2297_ = 0;
struct lean_results_1 _res = {v___x_2292_, v_tag_2297_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_2295_, v___y_2296_};
return _res;
}
}
else
{
uint8_t v_tag_2298_; 
lean_dec_ref(v_e_2238_);
v_tag_2298_ = 1;
struct lean_results_1 _res = {v___y_2290_, v_tag_2298_};
return _res;
}
}
v___jp_2299_:
{
lean_object* v___y_2310_; uint8_t v___y_2311_; 
lean_inc_ref(v_arg_2276_);
lean_inc_ref(v_arg_2277_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Solvers_propagateDiseqs(v_arg_2277_, v_arg_2276_, v___y_2300_, v___y_2301_, v___y_2302_, v___y_2303_, v___y_2304_, v___y_2305_, v___y_2306_, v___y_2307_, v___y_2308_, v___y_2309_);
v___y_2310_ = _res.v0;
v___y_2311_ = _res.v1;
}
if (v___y_2311_ == 0)
{
lean_object* v___y_2312_; uint8_t v___y_2313_; 
lean_dec(v___y_2310_);
lean_inc_ref(v_arg_2278_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getExtTheorems(v_arg_2278_, v___y_2300_, v___y_2301_, v___y_2302_, v___y_2303_, v___y_2304_, v___y_2305_, v___y_2306_, v___y_2307_, v___y_2308_, v___y_2309_);
v___y_2312_ = _res.v0;
v___y_2313_ = _res.v1;
}
if (v___y_2313_ == 0)
{
lean_object* v___x_2314_; lean_object* v___x_2315_; uint8_t v___x_2316_; 
v___x_2314_ = lean_array_get_size(v___y_2312_);
lean_dec(v___y_2312_);
v___x_2315_ = lean_unsigned_to_nat(0u);
v___x_2316_ = lean_nat_dec_eq(v___x_2314_, v___x_2315_);
if (v___x_2316_ == 0)
{
lean_object* v___y_2317_; uint8_t v___y_2318_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getRootENode___redArg(v_arg_2277_, v___y_2300_, v___y_2306_, v___y_2307_, v___y_2308_, v___y_2309_);
v___y_2317_ = _res.v0;
v___y_2318_ = _res.v1;
}
if (v___y_2318_ == 0)
{
lean_object* v___y_2319_; uint8_t v___y_2320_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getRootENode___redArg(v_arg_2276_, v___y_2300_, v___y_2306_, v___y_2307_, v___y_2308_, v___y_2309_);
v___y_2319_ = _res.v0;
v___y_2320_ = _res.v1;
}
if (v___y_2320_ == 0)
{
lean_object* v___x_2321_; uint8_t v___x_2322_; 
v___x_2321_ = ((lean_object*)(l_Lean_Meta_Grind_propagateEqDown___closed__1));
v___x_2322_ = l_Lean_Expr_isAppOf(v_arg_2278_, v___x_2321_);
if (v___x_2322_ == 0)
{
lean_dec(v___y_2319_);
lean_dec(v___y_2317_);
v___y_2280_ = v___y_2305_;
v___y_2281_ = v___y_2307_;
v___y_2282_ = v___y_2301_;
v___y_2283_ = v___y_2308_;
v___y_2284_ = v___y_2304_;
v___y_2285_ = v___y_2302_;
v___y_2286_ = v___y_2309_;
v___y_2287_ = v___y_2306_;
v___y_2288_ = v___y_2303_;
v___y_2289_ = v___y_2300_;
goto v___jp_2279_;
}
else
{
uint8_t v_ctor_2323_; 
v_ctor_2323_ = lean_ctor_get_uint8(v___y_2317_, sizeof(void*)*12 + 2);
lean_dec(v___y_2317_);
if (v_ctor_2323_ == 0)
{
uint8_t v_ctor_2324_; 
v_ctor_2324_ = lean_ctor_get_uint8(v___y_2319_, sizeof(void*)*12 + 2);
lean_dec(v___y_2319_);
if (v_ctor_2324_ == 0)
{
v___y_2280_ = v___y_2305_;
v___y_2281_ = v___y_2307_;
v___y_2282_ = v___y_2301_;
v___y_2283_ = v___y_2308_;
v___y_2284_ = v___y_2304_;
v___y_2285_ = v___y_2302_;
v___y_2286_ = v___y_2309_;
v___y_2287_ = v___y_2306_;
v___y_2288_ = v___y_2303_;
v___y_2289_ = v___y_2300_;
goto v___jp_2279_;
}
else
{
lean_dec_ref(v_arg_2278_);
lean_dec_ref(v_e_2238_);
goto v___jp_2256_;
}
}
else
{
lean_dec(v___y_2319_);
lean_dec_ref(v_arg_2278_);
lean_dec_ref(v_e_2238_);
goto v___jp_2256_;
}
}
}
else
{
uint8_t v_tag_2325_; 
lean_dec(v___y_2317_);
lean_dec_ref(v_arg_2278_);
lean_dec_ref(v_e_2238_);
v_tag_2325_ = 1;
struct lean_results_1 _res = {v___y_2319_, v_tag_2325_};
return _res;
}
}
else
{
uint8_t v_tag_2326_; 
lean_dec_ref(v_arg_2278_);
lean_dec_ref(v_arg_2276_);
lean_dec_ref(v_e_2238_);
v_tag_2326_ = 1;
struct lean_results_1 _res = {v___y_2317_, v_tag_2326_};
return _res;
}
}
else
{
lean_object* v___x_2327_; uint8_t v_tag_2328_; 
lean_dec_ref(v_arg_2278_);
lean_dec_ref(v_arg_2277_);
lean_dec_ref(v_arg_2276_);
lean_dec_ref(v_e_2238_);
v___x_2327_ = lean_box(0);
v_tag_2328_ = 0;
struct lean_results_1 _res = {v___x_2327_, v_tag_2328_};
return _res;
}
}
else
{
uint8_t v_tag_2329_; 
lean_dec_ref(v_arg_2278_);
lean_dec_ref(v_arg_2277_);
lean_dec_ref(v_arg_2276_);
lean_dec_ref(v_e_2238_);
v_tag_2329_ = 1;
struct lean_results_1 _res = {v___y_2312_, v_tag_2329_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_2278_);
lean_dec_ref(v_arg_2277_);
lean_dec_ref(v_arg_2276_);
lean_dec_ref(v_e_2238_);
struct lean_results_1 _res = {v___y_2310_, v___y_2311_};
return _res;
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
uint8_t v_tag_2334_; 
lean_dec_ref(v_e_2238_);
v_tag_2334_ = 1;
struct lean_results_1 _res = {v___y_2262_, v_tag_2334_};
return _res;
}
}
else
{
lean_object* v___x_2335_; uint8_t v___x_2336_; 
v___x_2335_ = l_Lean_Expr_cleanupAnnotations(v_e_2238_);
v___x_2336_ = l_Lean_Expr_isApp(v___x_2335_);
if (v___x_2336_ == 0)
{
lean_dec_ref(v___x_2335_);
lean_dec_ref(v_e_2238_);
goto v___jp_2253_;
}
else
{
lean_object* v___x_2337_; uint8_t v___x_2338_; 
v___x_2337_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2335_);
v___x_2338_ = l_Lean_Expr_isApp(v___x_2337_);
if (v___x_2338_ == 0)
{
lean_dec_ref(v___x_2337_);
lean_dec_ref(v___x_2335_);
lean_dec_ref(v_e_2238_);
goto v___jp_2253_;
}
else
{
lean_object* v___x_2339_; uint8_t v___x_2340_; 
v___x_2339_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2337_);
v___x_2340_ = l_Lean_Expr_isApp(v___x_2339_);
if (v___x_2340_ == 0)
{
lean_dec_ref(v___x_2339_);
lean_dec_ref(v___x_2337_);
lean_dec_ref(v___x_2335_);
lean_dec_ref(v_e_2238_);
goto v___jp_2253_;
}
else
{
lean_object* v___x_2341_; lean_object* v___x_2342_; uint8_t v___x_2343_; 
v___x_2341_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2339_);
lean_dec_ref(v___x_2339_);
v___x_2342_ = ((lean_object*)(l_Lean_Meta_Grind_propagateEqUp___closed__1));
v___x_2343_ = l_Lean_Expr_isConstOf(v___x_2341_, v___x_2342_);
lean_dec_ref(v___x_2341_);
if (v___x_2343_ == 0)
{
lean_dec_ref(v___x_2337_);
lean_dec_ref(v___x_2335_);
lean_dec_ref(v_e_2238_);
goto v___jp_2253_;
}
else
{
lean_object* v_arg_2344_; lean_object* v_arg_2345_; lean_object* v___y_2346_; uint8_t v___y_2347_; 
v_arg_2344_ = lean_ctor_get(v___x_2335_, 1);
lean_inc_ref(v_arg_2344_);
lean_dec_ref(v___x_2335_);
v_arg_2345_ = lean_ctor_get(v___x_2337_, 1);
lean_inc_ref(v_arg_2345_);
lean_dec_ref(v___x_2337_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqv___redArg(v_arg_2345_, v_arg_2344_, v_a_2239_);
v___y_2346_ = _res.v0;
v___y_2347_ = _res.v1;
}
if (v___y_2347_ == 0)
{
uint8_t v___x_2348_; 
v___x_2348_ = lean_unbox(v___y_2346_);
if (v___x_2348_ == 0)
{
lean_object* v___y_2349_; uint8_t v___y_2350_; 
lean_inc_ref(v_e_2238_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqTrueProof(v_e_2238_, v_a_2239_, v_a_2240_, v_a_2241_, v_a_2242_, v_a_2243_, v_a_2244_, v_a_2245_, v_a_2246_, v_a_2247_, v_a_2248_);
v___y_2349_ = _res.v0;
v___y_2350_ = _res.v1;
}
if (v___y_2350_ == 0)
{
lean_object* v___x_2351_; uint8_t v___x_2352_; 
v___x_2351_ = l_Lean_Meta_mkOfEqTrueCore(v_e_2238_, v___y_2349_);
v___x_2352_ = lean_unbox(v___y_2346_);
lean_dec(v___y_2346_);
return l_Lean_Meta_Grind_pushEqCore___redArg(v_arg_2345_, v_arg_2344_, v___x_2351_, v___x_2352_, v_a_2239_, v_a_2241_, v_a_2245_, v_a_2246_, v_a_2247_, v_a_2248_);
}
else
{
uint8_t v_tag_2355_; 
lean_dec(v___y_2346_);
lean_dec_ref(v_arg_2345_);
lean_dec_ref(v_arg_2344_);
lean_dec_ref(v_e_2238_);
v_tag_2355_ = 1;
struct lean_results_1 _res = {v___y_2349_, v_tag_2355_};
return _res;
}
}
else
{
lean_object* v___x_2356_; uint8_t v_tag_2357_; 
lean_dec(v___y_2346_);
lean_dec_ref(v_arg_2345_);
lean_dec_ref(v_arg_2344_);
lean_dec_ref(v_e_2238_);
v___x_2356_ = lean_box(0);
v_tag_2357_ = 0;
struct lean_results_1 _res = {v___x_2356_, v_tag_2357_};
return _res;
}
}
else
{
uint8_t v_tag_2358_; 
lean_dec_ref(v_arg_2345_);
lean_dec_ref(v_arg_2344_);
lean_dec_ref(v_e_2238_);
v_tag_2358_ = 1;
struct lean_results_1 _res = {v___y_2346_, v_tag_2358_};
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
uint8_t v_tag_2359_; 
lean_dec_ref(v_e_2238_);
v_tag_2359_ = 1;
struct lean_results_1 _res = {v___y_2259_, v_tag_2359_};
return _res;
}
v___jp_2250_:
{
lean_object* v___x_2251_; uint8_t v_tag_2252_; 
v___x_2251_ = lean_box(0);
v_tag_2252_ = 0;
struct lean_results_1 _res = {v___x_2251_, v_tag_2252_};
return _res;
}
v___jp_2253_:
{
lean_object* v___x_2254_; uint8_t v_tag_2255_; 
v___x_2254_ = lean_box(0);
v_tag_2255_ = 0;
struct lean_results_1 _res = {v___x_2254_, v_tag_2255_};
return _res;
}
v___jp_2256_:
{
lean_object* v___x_2257_; uint8_t v_tag_2258_; 
v___x_2257_ = lean_box(0);
v_tag_2258_ = 0;
struct lean_results_1 _res = {v___x_2257_, v_tag_2258_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateEqDown___boxed(lean_object* v_e_2360_, lean_object* v_a_2361_, lean_object* v_a_2362_, lean_object* v_a_2363_, lean_object* v_a_2364_, lean_object* v_a_2365_, lean_object* v_a_2366_, lean_object* v_a_2367_, lean_object* v_a_2368_, lean_object* v_a_2369_, lean_object* v_a_2370_, lean_object* v_a_2371_){
_start:
{
lean_object* v_res_2372_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateEqDown(v_e_2360_, v_a_2361_, v_a_2362_, v_a_2363_, v_a_2364_, v_a_2365_, v_a_2366_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_);
v_res_2372_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2372_, 0, _res.v0);
}
lean_dec(v_a_2370_);
lean_dec_ref(v_a_2369_);
lean_dec(v_a_2368_);
lean_dec_ref(v_a_2367_);
lean_dec(v_a_2366_);
lean_dec_ref(v_a_2365_);
lean_dec(v_a_2364_);
lean_dec_ref(v_a_2363_);
lean_dec(v_a_2362_);
lean_dec(v_a_2361_);
return v_res_2372_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateEqDown___regBuiltin_Lean_Meta_Grind_propagateEqDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_2318196400____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_2374_; lean_object* v___x_2375_; 
v___x_2374_ = ((lean_object*)(l_Lean_Meta_Grind_propagateEqUp___closed__1));
v___x_2375_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateEqDown___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinDownwardPropagator(v___x_2374_, v___x_2375_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateEqDown___regBuiltin_Lean_Meta_Grind_propagateEqDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_2318196400____hygCtx___hyg_9____boxed(lean_object* v_a_2378_){
_start:
{
lean_object* v_res_2379_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateEqDown___regBuiltin_Lean_Meta_Grind_propagateEqDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_2318196400____hygCtx___hyg_9_();
v_res_2379_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2379_, 0, _res.v0);
}
return v_res_2379_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_getLawfulBEqInst_x3f___redArg(lean_object* v_u_2383_, lean_object* v_00_u03b1_2384_, lean_object* v_binst_2385_, lean_object* v_a_2386_, lean_object* v_a_2387_, lean_object* v_a_2388_, lean_object* v_a_2389_){
_start:
{
lean_object* v___x_2391_; lean_object* v___x_2392_; lean_object* v___x_2393_; lean_object* v___x_2394_; 
v___x_2391_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_getLawfulBEqInst_x3f___redArg___closed__1));
v___x_2392_ = l_Lean_mkConst(v___x_2391_, v_u_2383_);
v___x_2393_ = l_Lean_mkAppB(v___x_2392_, v_00_u03b1_2384_, v_binst_2385_);
v___x_2394_ = lean_box(0);
return l_Lean_Meta_synthInstance_x3f(v___x_2393_, v___x_2394_, v_a_2386_, v_a_2387_, v_a_2388_, v_a_2389_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_getLawfulBEqInst_x3f___redArg___boxed(lean_object* v_u_2397_, lean_object* v_00_u03b1_2398_, lean_object* v_binst_2399_, lean_object* v_a_2400_, lean_object* v_a_2401_, lean_object* v_a_2402_, lean_object* v_a_2403_, lean_object* v_a_2404_){
_start:
{
lean_object* v_res_2405_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_getLawfulBEqInst_x3f___redArg(v_u_2397_, v_00_u03b1_2398_, v_binst_2399_, v_a_2400_, v_a_2401_, v_a_2402_, v_a_2403_);
v_res_2405_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2405_, 0, _res.v0);
}
lean_dec(v_a_2403_);
lean_dec_ref(v_a_2402_);
lean_dec(v_a_2401_);
lean_dec_ref(v_a_2400_);
return v_res_2405_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_getLawfulBEqInst_x3f(lean_object* v_u_2406_, lean_object* v_00_u03b1_2407_, lean_object* v_binst_2408_, lean_object* v_a_2409_, lean_object* v_a_2410_, lean_object* v_a_2411_, lean_object* v_a_2412_, lean_object* v_a_2413_, lean_object* v_a_2414_, lean_object* v_a_2415_, lean_object* v_a_2416_, lean_object* v_a_2417_, lean_object* v_a_2418_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_getLawfulBEqInst_x3f___redArg(v_u_2406_, v_00_u03b1_2407_, v_binst_2408_, v_a_2415_, v_a_2416_, v_a_2417_, v_a_2418_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_getLawfulBEqInst_x3f___boxed(lean_object* v_u_2422_, lean_object* v_00_u03b1_2423_, lean_object* v_binst_2424_, lean_object* v_a_2425_, lean_object* v_a_2426_, lean_object* v_a_2427_, lean_object* v_a_2428_, lean_object* v_a_2429_, lean_object* v_a_2430_, lean_object* v_a_2431_, lean_object* v_a_2432_, lean_object* v_a_2433_, lean_object* v_a_2434_, lean_object* v_a_2435_){
_start:
{
lean_object* v_res_2436_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_getLawfulBEqInst_x3f(v_u_2422_, v_00_u03b1_2423_, v_binst_2424_, v_a_2425_, v_a_2426_, v_a_2427_, v_a_2428_, v_a_2429_, v_a_2430_, v_a_2431_, v_a_2432_, v_a_2433_, v_a_2434_);
v_res_2436_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2436_, 0, _res.v0);
}
lean_dec(v_a_2434_);
lean_dec_ref(v_a_2433_);
lean_dec(v_a_2432_);
lean_dec_ref(v_a_2431_);
lean_dec(v_a_2430_);
lean_dec_ref(v_a_2429_);
lean_dec(v_a_2428_);
lean_dec_ref(v_a_2427_);
lean_dec(v_a_2426_);
lean_dec(v_a_2425_);
return v_res_2436_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBEqUp(lean_object* v_e_2452_, lean_object* v_a_2453_, lean_object* v_a_2454_, lean_object* v_a_2455_, lean_object* v_a_2456_, lean_object* v_a_2457_, lean_object* v_a_2458_, lean_object* v_a_2459_, lean_object* v_a_2460_, lean_object* v_a_2461_, lean_object* v_a_2462_){
_start:
{
lean_object* v___x_2467_; uint8_t v___x_2468_; 
v___x_2467_ = l_Lean_Expr_cleanupAnnotations(v_e_2452_);
v___x_2468_ = l_Lean_Expr_isApp(v___x_2467_);
if (v___x_2468_ == 0)
{
lean_dec_ref(v___x_2467_);
lean_dec_ref(v_e_2452_);
goto v___jp_2464_;
}
else
{
lean_object* v___x_2469_; uint8_t v___x_2470_; 
v___x_2469_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2467_);
v___x_2470_ = l_Lean_Expr_isApp(v___x_2469_);
if (v___x_2470_ == 0)
{
lean_dec_ref(v___x_2469_);
lean_dec_ref(v___x_2467_);
lean_dec_ref(v_e_2452_);
goto v___jp_2464_;
}
else
{
lean_object* v___x_2471_; uint8_t v___x_2472_; 
v___x_2471_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2469_);
v___x_2472_ = l_Lean_Expr_isApp(v___x_2471_);
if (v___x_2472_ == 0)
{
lean_dec_ref(v___x_2471_);
lean_dec_ref(v___x_2469_);
lean_dec_ref(v___x_2467_);
lean_dec_ref(v_e_2452_);
goto v___jp_2464_;
}
else
{
lean_object* v___x_2473_; uint8_t v___x_2474_; 
v___x_2473_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2471_);
v___x_2474_ = l_Lean_Expr_isApp(v___x_2473_);
if (v___x_2474_ == 0)
{
lean_dec_ref(v___x_2473_);
lean_dec_ref(v___x_2471_);
lean_dec_ref(v___x_2469_);
lean_dec_ref(v___x_2467_);
lean_dec_ref(v_e_2452_);
goto v___jp_2464_;
}
else
{
lean_object* v___x_2475_; lean_object* v___x_2476_; uint8_t v___x_2477_; 
v___x_2475_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2473_);
v___x_2476_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBEqUp___closed__2));
v___x_2477_ = l_Lean_Expr_isConstOf(v___x_2475_, v___x_2476_);
if (v___x_2477_ == 0)
{
lean_dec_ref(v___x_2475_);
lean_dec_ref(v___x_2473_);
lean_dec_ref(v___x_2471_);
lean_dec_ref(v___x_2469_);
lean_dec_ref(v___x_2467_);
lean_dec_ref(v_e_2452_);
goto v___jp_2464_;
}
else
{
lean_object* v_arg_2478_; lean_object* v_arg_2479_; lean_object* v_arg_2480_; lean_object* v_arg_2481_; lean_object* v_u_2482_; lean_object* v___y_2483_; uint8_t v___y_2484_; 
v_arg_2478_ = lean_ctor_get(v___x_2467_, 1);
lean_inc_ref(v_arg_2478_);
lean_dec_ref(v___x_2467_);
v_arg_2479_ = lean_ctor_get(v___x_2469_, 1);
lean_inc_ref(v_arg_2479_);
lean_dec_ref(v___x_2469_);
v_arg_2480_ = lean_ctor_get(v___x_2471_, 1);
lean_inc_ref(v_arg_2480_);
lean_dec_ref(v___x_2471_);
v_arg_2481_ = lean_ctor_get(v___x_2473_, 1);
lean_inc_ref(v_arg_2481_);
lean_dec_ref(v___x_2473_);
v_u_2482_ = l_Lean_Expr_constLevels_x21(v___x_2475_);
lean_dec_ref(v___x_2475_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqv___redArg(v_arg_2479_, v_arg_2478_, v_a_2453_);
v___y_2483_ = _res.v0;
v___y_2484_ = _res.v1;
}
if (v___y_2484_ == 0)
{
uint8_t v___x_2485_; 
v___x_2485_ = lean_unbox(v___y_2483_);
lean_dec(v___y_2483_);
if (v___x_2485_ == 0)
{
lean_object* v___y_2486_; uint8_t v___y_2487_; 
lean_inc_ref(v_arg_2478_);
lean_inc_ref(v_arg_2479_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkDiseqProof_x3f(v_arg_2479_, v_arg_2478_, v_a_2453_, v_a_2454_, v_a_2455_, v_a_2456_, v_a_2457_, v_a_2458_, v_a_2459_, v_a_2460_, v_a_2461_, v_a_2462_);
v___y_2486_ = _res.v0;
v___y_2487_ = _res.v1;
}
if (v___y_2487_ == 0)
{
if (lean_obj_tag(v___y_2486_) == 1)
{
lean_object* v_val_2488_; lean_object* v___y_2489_; uint8_t v___y_2490_; 
v_val_2488_ = lean_ctor_get(v___y_2486_, 0);
lean_inc(v_val_2488_);
lean_dec_ref_known(v___y_2486_, 1);
lean_inc_ref(v_arg_2480_);
lean_inc_ref(v_arg_2481_);
lean_inc(v_u_2482_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_getLawfulBEqInst_x3f___redArg(v_u_2482_, v_arg_2481_, v_arg_2480_, v_a_2459_, v_a_2460_, v_a_2461_, v_a_2462_);
v___y_2489_ = _res.v0;
v___y_2490_ = _res.v1;
}
if (v___y_2490_ == 0)
{
if (lean_obj_tag(v___y_2489_) == 1)
{
lean_object* v_val_2491_; lean_object* v___x_2492_; lean_object* v___x_2493_; lean_object* v___x_2494_; 
v_val_2491_ = lean_ctor_get(v___y_2489_, 0);
lean_inc(v_val_2491_);
lean_dec_ref_known(v___y_2489_, 1);
v___x_2492_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBEqUp___closed__4));
v___x_2493_ = l_Lean_mkConst(v___x_2492_, v_u_2482_);
v___x_2494_ = l_Lean_mkApp6(v___x_2493_, v_arg_2481_, v_arg_2480_, v_val_2491_, v_arg_2479_, v_arg_2478_, v_val_2488_);
return l_Lean_Meta_Grind_pushEqBoolFalse___redArg(v_e_2452_, v___x_2494_, v_a_2453_, v_a_2455_, v_a_2457_, v_a_2459_, v_a_2460_, v_a_2461_, v_a_2462_);
}
else
{
lean_object* v___x_2497_; uint8_t v_tag_2498_; 
lean_dec(v___y_2489_);
lean_dec(v_val_2488_);
lean_dec(v_u_2482_);
lean_dec_ref(v_arg_2481_);
lean_dec_ref(v_arg_2480_);
lean_dec_ref(v_arg_2479_);
lean_dec_ref(v_arg_2478_);
lean_dec_ref(v_e_2452_);
v___x_2497_ = lean_box(0);
v_tag_2498_ = 0;
struct lean_results_1 _res = {v___x_2497_, v_tag_2498_};
return _res;
}
}
else
{
uint8_t v_tag_2499_; 
lean_dec(v_val_2488_);
lean_dec(v_u_2482_);
lean_dec_ref(v_arg_2481_);
lean_dec_ref(v_arg_2480_);
lean_dec_ref(v_arg_2479_);
lean_dec_ref(v_arg_2478_);
lean_dec_ref(v_e_2452_);
v_tag_2499_ = 1;
struct lean_results_1 _res = {v___y_2489_, v_tag_2499_};
return _res;
}
}
else
{
lean_object* v___x_2500_; uint8_t v_tag_2501_; 
lean_dec(v___y_2486_);
lean_dec(v_u_2482_);
lean_dec_ref(v_arg_2481_);
lean_dec_ref(v_arg_2480_);
lean_dec_ref(v_arg_2479_);
lean_dec_ref(v_arg_2478_);
lean_dec_ref(v_e_2452_);
v___x_2500_ = lean_box(0);
v_tag_2501_ = 0;
struct lean_results_1 _res = {v___x_2500_, v_tag_2501_};
return _res;
}
}
else
{
uint8_t v_tag_2502_; 
lean_dec(v_u_2482_);
lean_dec_ref(v_arg_2481_);
lean_dec_ref(v_arg_2480_);
lean_dec_ref(v_arg_2479_);
lean_dec_ref(v_arg_2478_);
lean_dec_ref(v_e_2452_);
v_tag_2502_ = 1;
struct lean_results_1 _res = {v___y_2486_, v_tag_2502_};
return _res;
}
}
else
{
lean_object* v___y_2503_; uint8_t v___y_2504_; 
lean_inc_ref(v_arg_2480_);
lean_inc_ref(v_arg_2481_);
lean_inc(v_u_2482_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_getLawfulBEqInst_x3f___redArg(v_u_2482_, v_arg_2481_, v_arg_2480_, v_a_2459_, v_a_2460_, v_a_2461_, v_a_2462_);
v___y_2503_ = _res.v0;
v___y_2504_ = _res.v1;
}
if (v___y_2504_ == 0)
{
if (lean_obj_tag(v___y_2503_) == 1)
{
lean_object* v_val_2505_; lean_object* v___x_2506_; 
v_val_2505_ = lean_ctor_get(v___y_2503_, 0);
lean_inc(v_val_2505_);
lean_dec_ref_known(v___y_2503_, 1);
lean_inc_ref(v_arg_2478_);
lean_inc_ref(v_arg_2479_);
v___x_2506_ = lean_grind_mk_eq_proof(v_arg_2479_, v_arg_2478_, v_a_2453_, v_a_2454_, v_a_2455_, v_a_2456_, v_a_2457_, v_a_2458_, v_a_2459_, v_a_2460_, v_a_2461_, v_a_2462_);
if (lean_ptr_tag(v___x_2506_) == 0)
{
lean_object* v_a_2507_; lean_object* v___x_2508_; lean_object* v___x_2509_; lean_object* v___x_2510_; 
v_a_2507_ = lean_ctor_get(v___x_2506_, 0);
lean_inc(v_a_2507_);
lean_dec_ref_known(v___x_2506_, 1);
v___x_2508_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBEqUp___closed__6));
v___x_2509_ = l_Lean_mkConst(v___x_2508_, v_u_2482_);
v___x_2510_ = l_Lean_mkApp6(v___x_2509_, v_arg_2481_, v_arg_2480_, v_val_2505_, v_arg_2479_, v_arg_2478_, v_a_2507_);
return l_Lean_Meta_Grind_pushEqBoolTrue___redArg(v_e_2452_, v___x_2510_, v_a_2453_, v_a_2455_, v_a_2457_, v_a_2459_, v_a_2460_, v_a_2461_, v_a_2462_);
}
else
{
lean_object* v_a_2513_; uint8_t v_tag_2514_; 
lean_dec(v_val_2505_);
lean_dec(v_u_2482_);
lean_dec_ref(v_arg_2481_);
lean_dec_ref(v_arg_2480_);
lean_dec_ref(v_arg_2479_);
lean_dec_ref(v_arg_2478_);
lean_dec_ref(v_e_2452_);
v_a_2513_ = lean_ctor_get(v___x_2506_, 0);
lean_inc(v_a_2513_);
lean_dec_ref_known(v___x_2506_, 1);
v_tag_2514_ = 1;
struct lean_results_1 _res = {v_a_2513_, v_tag_2514_};
return _res;
}
}
else
{
lean_object* v___x_2515_; uint8_t v_tag_2516_; 
lean_dec(v___y_2503_);
lean_dec(v_u_2482_);
lean_dec_ref(v_arg_2481_);
lean_dec_ref(v_arg_2480_);
lean_dec_ref(v_arg_2479_);
lean_dec_ref(v_arg_2478_);
lean_dec_ref(v_e_2452_);
v___x_2515_ = lean_box(0);
v_tag_2516_ = 0;
struct lean_results_1 _res = {v___x_2515_, v_tag_2516_};
return _res;
}
}
else
{
uint8_t v_tag_2517_; 
lean_dec(v_u_2482_);
lean_dec_ref(v_arg_2481_);
lean_dec_ref(v_arg_2480_);
lean_dec_ref(v_arg_2479_);
lean_dec_ref(v_arg_2478_);
lean_dec_ref(v_e_2452_);
v_tag_2517_ = 1;
struct lean_results_1 _res = {v___y_2503_, v_tag_2517_};
return _res;
}
}
}
else
{
uint8_t v_tag_2518_; 
lean_dec(v_u_2482_);
lean_dec_ref(v_arg_2481_);
lean_dec_ref(v_arg_2480_);
lean_dec_ref(v_arg_2479_);
lean_dec_ref(v_arg_2478_);
lean_dec_ref(v_e_2452_);
v_tag_2518_ = 1;
struct lean_results_1 _res = {v___y_2483_, v_tag_2518_};
return _res;
}
}
}
}
}
}
v___jp_2464_:
{
lean_object* v___x_2465_; uint8_t v_tag_2466_; 
v___x_2465_ = lean_box(0);
v_tag_2466_ = 0;
struct lean_results_1 _res = {v___x_2465_, v_tag_2466_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBEqUp___boxed(lean_object* v_e_2519_, lean_object* v_a_2520_, lean_object* v_a_2521_, lean_object* v_a_2522_, lean_object* v_a_2523_, lean_object* v_a_2524_, lean_object* v_a_2525_, lean_object* v_a_2526_, lean_object* v_a_2527_, lean_object* v_a_2528_, lean_object* v_a_2529_, lean_object* v_a_2530_){
_start:
{
lean_object* v_res_2531_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBEqUp(v_e_2519_, v_a_2520_, v_a_2521_, v_a_2522_, v_a_2523_, v_a_2524_, v_a_2525_, v_a_2526_, v_a_2527_, v_a_2528_, v_a_2529_);
v_res_2531_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2531_, 0, _res.v0);
}
lean_dec(v_a_2529_);
lean_dec_ref(v_a_2528_);
lean_dec(v_a_2527_);
lean_dec_ref(v_a_2526_);
lean_dec(v_a_2525_);
lean_dec_ref(v_a_2524_);
lean_dec(v_a_2523_);
lean_dec_ref(v_a_2522_);
lean_dec(v_a_2521_);
lean_dec(v_a_2520_);
return v_res_2531_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBEqUp___regBuiltin_Lean_Meta_Grind_propagateBEqUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_4192136612____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_2533_; lean_object* v___x_2534_; 
v___x_2533_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBEqUp___closed__2));
v___x_2534_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateBEqUp___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(v___x_2533_, v___x_2534_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBEqUp___regBuiltin_Lean_Meta_Grind_propagateBEqUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_4192136612____hygCtx___hyg_9____boxed(lean_object* v_a_2537_){
_start:
{
lean_object* v_res_2538_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBEqUp___regBuiltin_Lean_Meta_Grind_propagateBEqUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_4192136612____hygCtx___hyg_9_();
v_res_2538_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2538_, 0, _res.v0);
}
return v_res_2538_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBEqDown(lean_object* v_e_2549_, lean_object* v_a_2550_, lean_object* v_a_2551_, lean_object* v_a_2552_, lean_object* v_a_2553_, lean_object* v_a_2554_, lean_object* v_a_2555_, lean_object* v_a_2556_, lean_object* v_a_2557_, lean_object* v_a_2558_, lean_object* v_a_2559_){
_start:
{
lean_object* v___x_2564_; uint8_t v___x_2565_; 
v___x_2564_ = l_Lean_Expr_cleanupAnnotations(v_e_2549_);
v___x_2565_ = l_Lean_Expr_isApp(v___x_2564_);
if (v___x_2565_ == 0)
{
lean_dec_ref(v___x_2564_);
lean_dec_ref(v_e_2549_);
goto v___jp_2561_;
}
else
{
lean_object* v___x_2566_; uint8_t v___x_2567_; 
v___x_2566_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2564_);
v___x_2567_ = l_Lean_Expr_isApp(v___x_2566_);
if (v___x_2567_ == 0)
{
lean_dec_ref(v___x_2566_);
lean_dec_ref(v___x_2564_);
lean_dec_ref(v_e_2549_);
goto v___jp_2561_;
}
else
{
lean_object* v___x_2568_; uint8_t v___x_2569_; 
v___x_2568_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2566_);
v___x_2569_ = l_Lean_Expr_isApp(v___x_2568_);
if (v___x_2569_ == 0)
{
lean_dec_ref(v___x_2568_);
lean_dec_ref(v___x_2566_);
lean_dec_ref(v___x_2564_);
lean_dec_ref(v_e_2549_);
goto v___jp_2561_;
}
else
{
lean_object* v___x_2570_; uint8_t v___x_2571_; 
v___x_2570_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2568_);
v___x_2571_ = l_Lean_Expr_isApp(v___x_2570_);
if (v___x_2571_ == 0)
{
lean_dec_ref(v___x_2570_);
lean_dec_ref(v___x_2568_);
lean_dec_ref(v___x_2566_);
lean_dec_ref(v___x_2564_);
lean_dec_ref(v_e_2549_);
goto v___jp_2561_;
}
else
{
lean_object* v___x_2572_; lean_object* v___x_2573_; uint8_t v___x_2574_; 
v___x_2572_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2570_);
v___x_2573_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBEqUp___closed__2));
v___x_2574_ = l_Lean_Expr_isConstOf(v___x_2572_, v___x_2573_);
if (v___x_2574_ == 0)
{
lean_dec_ref(v___x_2572_);
lean_dec_ref(v___x_2570_);
lean_dec_ref(v___x_2568_);
lean_dec_ref(v___x_2566_);
lean_dec_ref(v___x_2564_);
lean_dec_ref(v_e_2549_);
goto v___jp_2561_;
}
else
{
lean_object* v_arg_2575_; lean_object* v_arg_2576_; lean_object* v_arg_2577_; lean_object* v_arg_2578_; lean_object* v___x_2579_; lean_object* v_u_2580_; lean_object* v___y_2581_; uint8_t v___y_2582_; 
v_arg_2575_ = lean_ctor_get(v___x_2564_, 1);
lean_inc_ref(v_arg_2575_);
lean_dec_ref(v___x_2564_);
v_arg_2576_ = lean_ctor_get(v___x_2566_, 1);
lean_inc_ref(v_arg_2576_);
lean_dec_ref(v___x_2566_);
v_arg_2577_ = lean_ctor_get(v___x_2568_, 1);
lean_inc_ref(v_arg_2577_);
lean_dec_ref(v___x_2568_);
v_arg_2578_ = lean_ctor_get(v___x_2570_, 1);
lean_inc_ref(v_arg_2578_);
lean_dec_ref(v___x_2570_);
v___x_2579_ = lean_box(0);
v_u_2580_ = l_Lean_Expr_constLevels_x21(v___x_2572_);
lean_dec_ref(v___x_2572_);
lean_inc_ref(v_e_2549_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqBoolTrue___redArg(v_e_2549_, v_a_2550_, v_a_2554_, v_a_2556_, v_a_2557_, v_a_2558_, v_a_2559_);
v___y_2581_ = _res.v0;
v___y_2582_ = _res.v1;
}
if (v___y_2582_ == 0)
{
uint8_t v___x_2583_; 
v___x_2583_ = lean_unbox(v___y_2581_);
lean_dec(v___y_2581_);
if (v___x_2583_ == 0)
{
lean_object* v___y_2584_; uint8_t v___y_2585_; 
lean_inc_ref(v_e_2549_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqBoolFalse___redArg(v_e_2549_, v_a_2550_, v_a_2554_, v_a_2556_, v_a_2557_, v_a_2558_, v_a_2559_);
v___y_2584_ = _res.v0;
v___y_2585_ = _res.v1;
}
if (v___y_2585_ == 0)
{
uint8_t v___x_2586_; 
v___x_2586_ = lean_unbox(v___y_2584_);
lean_dec(v___y_2584_);
if (v___x_2586_ == 0)
{
lean_object* v___x_2587_; uint8_t v_tag_2588_; 
lean_dec(v_u_2580_);
lean_dec_ref(v_arg_2578_);
lean_dec_ref(v_arg_2577_);
lean_dec_ref(v_arg_2576_);
lean_dec_ref(v_arg_2575_);
lean_dec_ref(v_e_2549_);
v___x_2587_ = lean_box(0);
v_tag_2588_ = 0;
struct lean_results_1 _res = {v___x_2587_, v_tag_2588_};
return _res;
}
else
{
lean_object* v___y_2589_; uint8_t v___y_2590_; 
lean_inc_ref(v_arg_2577_);
lean_inc_ref(v_arg_2578_);
lean_inc(v_u_2580_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_getLawfulBEqInst_x3f___redArg(v_u_2580_, v_arg_2578_, v_arg_2577_, v_a_2556_, v_a_2557_, v_a_2558_, v_a_2559_);
v___y_2589_ = _res.v0;
v___y_2590_ = _res.v1;
}
if (v___y_2590_ == 0)
{
if (lean_obj_tag(v___y_2589_) == 1)
{
lean_object* v_val_2591_; lean_object* v___x_2592_; lean_object* v___x_2593_; lean_object* v___x_2594_; lean_object* v___x_2595_; lean_object* v___x_2596_; lean_object* v___x_2597_; lean_object* v___x_2598_; lean_object* v___y_2599_; uint8_t v___y_2600_; 
v_val_2591_ = lean_ctor_get(v___y_2589_, 0);
lean_inc(v_val_2591_);
lean_dec_ref_known(v___y_2589_, 1);
v___x_2592_ = ((lean_object*)(l_Lean_Meta_Grind_propagateEqUp___closed__1));
v___x_2593_ = l_List_head_x21___redArg(v___x_2579_, v_u_2580_);
v___x_2594_ = l_Lean_Level_succ___override(v___x_2593_);
v___x_2595_ = lean_box(0);
v___x_2596_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2596_, 0, v___x_2594_);
lean_ctor_set(v___x_2596_, 1, v___x_2595_);
v___x_2597_ = l_Lean_mkConst(v___x_2592_, v___x_2596_);
lean_inc_ref(v_arg_2575_);
lean_inc_ref(v_arg_2576_);
lean_inc_ref(v_arg_2578_);
v___x_2598_ = l_Lean_mkApp3(v___x_2597_, v_arg_2578_, v_arg_2576_, v_arg_2575_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v___x_2598_, v_a_2554_, v_a_2555_, v_a_2556_, v_a_2557_, v_a_2558_, v_a_2559_);
v___y_2599_ = _res.v0;
v___y_2600_ = _res.v1;
}
if (v___y_2600_ == 0)
{
lean_object* v___y_2601_; uint8_t v___y_2602_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v_arg_2576_, v_a_2550_);
v___y_2601_ = _res.v0;
v___y_2602_ = _res.v1;
}
if (v___y_2602_ == 0)
{
lean_object* v___x_2603_; lean_object* v___x_2604_; 
v___x_2603_ = lean_box(0);
lean_inc(v___y_2599_);
v___x_2604_ = lean_grind_internalize(v___y_2599_, v___y_2601_, v___x_2603_, v_a_2550_, v_a_2551_, v_a_2552_, v_a_2553_, v_a_2554_, v_a_2555_, v_a_2556_, v_a_2557_, v_a_2558_, v_a_2559_);
if (lean_ptr_tag(v___x_2604_) == 0)
{
lean_object* v___y_2605_; uint8_t v___y_2606_; 
lean_dec_ref_known(v___x_2604_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getBoolFalseExpr___redArg(v_a_2554_);
v___y_2605_ = _res.v0;
v___y_2606_ = _res.v1;
}
if (v___y_2606_ == 0)
{
lean_object* v___x_2607_; 
v___x_2607_ = lean_grind_mk_eq_proof(v_e_2549_, v___y_2605_, v_a_2550_, v_a_2551_, v_a_2552_, v_a_2553_, v_a_2554_, v_a_2555_, v_a_2556_, v_a_2557_, v_a_2558_, v_a_2559_);
if (lean_ptr_tag(v___x_2607_) == 0)
{
lean_object* v_a_2608_; lean_object* v___x_2609_; lean_object* v___x_2610_; lean_object* v___x_2611_; 
v_a_2608_ = lean_ctor_get(v___x_2607_, 0);
lean_inc(v_a_2608_);
lean_dec_ref_known(v___x_2607_, 1);
v___x_2609_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBEqDown___closed__1));
v___x_2610_ = l_Lean_mkConst(v___x_2609_, v_u_2580_);
v___x_2611_ = l_Lean_mkApp6(v___x_2610_, v_arg_2578_, v_arg_2577_, v_val_2591_, v_arg_2576_, v_arg_2575_, v_a_2608_);
return l_Lean_Meta_Grind_pushEqFalse___redArg(v___y_2599_, v___x_2611_, v_a_2550_, v_a_2552_, v_a_2554_, v_a_2556_, v_a_2557_, v_a_2558_, v_a_2559_);
}
else
{
lean_object* v_a_2614_; uint8_t v_tag_2615_; 
lean_dec(v___y_2599_);
lean_dec(v_val_2591_);
lean_dec(v_u_2580_);
lean_dec_ref(v_arg_2578_);
lean_dec_ref(v_arg_2577_);
lean_dec_ref(v_arg_2576_);
lean_dec_ref(v_arg_2575_);
v_a_2614_ = lean_ctor_get(v___x_2607_, 0);
lean_inc(v_a_2614_);
lean_dec_ref_known(v___x_2607_, 1);
v_tag_2615_ = 1;
struct lean_results_1 _res = {v_a_2614_, v_tag_2615_};
return _res;
}
}
else
{
uint8_t v_tag_2616_; 
lean_dec(v___y_2599_);
lean_dec(v_val_2591_);
lean_dec(v_u_2580_);
lean_dec_ref(v_arg_2578_);
lean_dec_ref(v_arg_2577_);
lean_dec_ref(v_arg_2576_);
lean_dec_ref(v_arg_2575_);
lean_dec_ref(v_e_2549_);
v_tag_2616_ = 1;
struct lean_results_1 _res = {v___y_2605_, v_tag_2616_};
return _res;
}
}
else
{
lean_dec(v___y_2599_);
lean_dec(v_val_2591_);
lean_dec(v_u_2580_);
lean_dec_ref(v_arg_2578_);
lean_dec_ref(v_arg_2577_);
lean_dec_ref(v_arg_2576_);
lean_dec_ref(v_arg_2575_);
lean_dec_ref(v_e_2549_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2604_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2604_);
lean_dec_ref(v___x_2604_);
return _res;
}
}
else
{
uint8_t v_tag_2617_; 
lean_dec(v___y_2599_);
lean_dec(v_val_2591_);
lean_dec(v_u_2580_);
lean_dec_ref(v_arg_2578_);
lean_dec_ref(v_arg_2577_);
lean_dec_ref(v_arg_2576_);
lean_dec_ref(v_arg_2575_);
lean_dec_ref(v_e_2549_);
v_tag_2617_ = 1;
struct lean_results_1 _res = {v___y_2601_, v_tag_2617_};
return _res;
}
}
else
{
uint8_t v_tag_2618_; 
lean_dec(v_val_2591_);
lean_dec(v_u_2580_);
lean_dec_ref(v_arg_2578_);
lean_dec_ref(v_arg_2577_);
lean_dec_ref(v_arg_2576_);
lean_dec_ref(v_arg_2575_);
lean_dec_ref(v_e_2549_);
v_tag_2618_ = 1;
struct lean_results_1 _res = {v___y_2599_, v_tag_2618_};
return _res;
}
}
else
{
lean_object* v___x_2619_; uint8_t v_tag_2620_; 
lean_dec(v___y_2589_);
lean_dec(v_u_2580_);
lean_dec_ref(v_arg_2578_);
lean_dec_ref(v_arg_2577_);
lean_dec_ref(v_arg_2576_);
lean_dec_ref(v_arg_2575_);
lean_dec_ref(v_e_2549_);
v___x_2619_ = lean_box(0);
v_tag_2620_ = 0;
struct lean_results_1 _res = {v___x_2619_, v_tag_2620_};
return _res;
}
}
else
{
uint8_t v_tag_2621_; 
lean_dec(v_u_2580_);
lean_dec_ref(v_arg_2578_);
lean_dec_ref(v_arg_2577_);
lean_dec_ref(v_arg_2576_);
lean_dec_ref(v_arg_2575_);
lean_dec_ref(v_e_2549_);
v_tag_2621_ = 1;
struct lean_results_1 _res = {v___y_2589_, v_tag_2621_};
return _res;
}
}
}
else
{
uint8_t v_tag_2622_; 
lean_dec(v_u_2580_);
lean_dec_ref(v_arg_2578_);
lean_dec_ref(v_arg_2577_);
lean_dec_ref(v_arg_2576_);
lean_dec_ref(v_arg_2575_);
lean_dec_ref(v_e_2549_);
v_tag_2622_ = 1;
struct lean_results_1 _res = {v___y_2584_, v_tag_2622_};
return _res;
}
}
else
{
lean_object* v___y_2623_; uint8_t v___y_2624_; 
lean_inc_ref(v_arg_2577_);
lean_inc_ref(v_arg_2578_);
lean_inc(v_u_2580_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_getLawfulBEqInst_x3f___redArg(v_u_2580_, v_arg_2578_, v_arg_2577_, v_a_2556_, v_a_2557_, v_a_2558_, v_a_2559_);
v___y_2623_ = _res.v0;
v___y_2624_ = _res.v1;
}
if (v___y_2624_ == 0)
{
if (lean_obj_tag(v___y_2623_) == 1)
{
lean_object* v_val_2625_; lean_object* v___y_2626_; uint8_t v___y_2627_; 
v_val_2625_ = lean_ctor_get(v___y_2623_, 0);
lean_inc(v_val_2625_);
lean_dec_ref_known(v___y_2623_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getBoolTrueExpr___redArg(v_a_2554_);
v___y_2626_ = _res.v0;
v___y_2627_ = _res.v1;
}
if (v___y_2627_ == 0)
{
lean_object* v___x_2628_; 
v___x_2628_ = lean_grind_mk_eq_proof(v_e_2549_, v___y_2626_, v_a_2550_, v_a_2551_, v_a_2552_, v_a_2553_, v_a_2554_, v_a_2555_, v_a_2556_, v_a_2557_, v_a_2558_, v_a_2559_);
if (lean_ptr_tag(v___x_2628_) == 0)
{
lean_object* v_a_2629_; lean_object* v___x_2630_; lean_object* v___x_2631_; lean_object* v___x_2632_; uint8_t v___x_2633_; 
v_a_2629_ = lean_ctor_get(v___x_2628_, 0);
lean_inc(v_a_2629_);
lean_dec_ref_known(v___x_2628_, 1);
v___x_2630_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBEqDown___closed__3));
v___x_2631_ = l_Lean_mkConst(v___x_2630_, v_u_2580_);
lean_inc_ref(v_arg_2575_);
lean_inc_ref(v_arg_2576_);
v___x_2632_ = l_Lean_mkApp6(v___x_2631_, v_arg_2578_, v_arg_2577_, v_val_2625_, v_arg_2576_, v_arg_2575_, v_a_2629_);
v___x_2633_ = 0;
return l_Lean_Meta_Grind_pushEqCore___redArg(v_arg_2576_, v_arg_2575_, v___x_2632_, v___x_2633_, v_a_2550_, v_a_2552_, v_a_2556_, v_a_2557_, v_a_2558_, v_a_2559_);
}
else
{
lean_object* v_a_2636_; uint8_t v_tag_2637_; 
lean_dec(v_val_2625_);
lean_dec(v_u_2580_);
lean_dec_ref(v_arg_2578_);
lean_dec_ref(v_arg_2577_);
lean_dec_ref(v_arg_2576_);
lean_dec_ref(v_arg_2575_);
v_a_2636_ = lean_ctor_get(v___x_2628_, 0);
lean_inc(v_a_2636_);
lean_dec_ref_known(v___x_2628_, 1);
v_tag_2637_ = 1;
struct lean_results_1 _res = {v_a_2636_, v_tag_2637_};
return _res;
}
}
else
{
uint8_t v_tag_2638_; 
lean_dec(v_val_2625_);
lean_dec(v_u_2580_);
lean_dec_ref(v_arg_2578_);
lean_dec_ref(v_arg_2577_);
lean_dec_ref(v_arg_2576_);
lean_dec_ref(v_arg_2575_);
lean_dec_ref(v_e_2549_);
v_tag_2638_ = 1;
struct lean_results_1 _res = {v___y_2626_, v_tag_2638_};
return _res;
}
}
else
{
lean_object* v___x_2639_; uint8_t v_tag_2640_; 
lean_dec(v___y_2623_);
lean_dec(v_u_2580_);
lean_dec_ref(v_arg_2578_);
lean_dec_ref(v_arg_2577_);
lean_dec_ref(v_arg_2576_);
lean_dec_ref(v_arg_2575_);
lean_dec_ref(v_e_2549_);
v___x_2639_ = lean_box(0);
v_tag_2640_ = 0;
struct lean_results_1 _res = {v___x_2639_, v_tag_2640_};
return _res;
}
}
else
{
uint8_t v_tag_2641_; 
lean_dec(v_u_2580_);
lean_dec_ref(v_arg_2578_);
lean_dec_ref(v_arg_2577_);
lean_dec_ref(v_arg_2576_);
lean_dec_ref(v_arg_2575_);
lean_dec_ref(v_e_2549_);
v_tag_2641_ = 1;
struct lean_results_1 _res = {v___y_2623_, v_tag_2641_};
return _res;
}
}
}
else
{
uint8_t v_tag_2642_; 
lean_dec(v_u_2580_);
lean_dec_ref(v_arg_2578_);
lean_dec_ref(v_arg_2577_);
lean_dec_ref(v_arg_2576_);
lean_dec_ref(v_arg_2575_);
lean_dec_ref(v_e_2549_);
v_tag_2642_ = 1;
struct lean_results_1 _res = {v___y_2581_, v_tag_2642_};
return _res;
}
}
}
}
}
}
v___jp_2561_:
{
lean_object* v___x_2562_; uint8_t v_tag_2563_; 
v___x_2562_ = lean_box(0);
v_tag_2563_ = 0;
struct lean_results_1 _res = {v___x_2562_, v_tag_2563_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBEqDown___boxed(lean_object* v_e_2643_, lean_object* v_a_2644_, lean_object* v_a_2645_, lean_object* v_a_2646_, lean_object* v_a_2647_, lean_object* v_a_2648_, lean_object* v_a_2649_, lean_object* v_a_2650_, lean_object* v_a_2651_, lean_object* v_a_2652_, lean_object* v_a_2653_, lean_object* v_a_2654_){
_start:
{
lean_object* v_res_2655_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBEqDown(v_e_2643_, v_a_2644_, v_a_2645_, v_a_2646_, v_a_2647_, v_a_2648_, v_a_2649_, v_a_2650_, v_a_2651_, v_a_2652_, v_a_2653_);
v_res_2655_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2655_, 0, _res.v0);
}
lean_dec(v_a_2653_);
lean_dec_ref(v_a_2652_);
lean_dec(v_a_2651_);
lean_dec_ref(v_a_2650_);
lean_dec(v_a_2649_);
lean_dec_ref(v_a_2648_);
lean_dec(v_a_2647_);
lean_dec_ref(v_a_2646_);
lean_dec(v_a_2645_);
lean_dec(v_a_2644_);
return v_res_2655_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBEqDown___regBuiltin_Lean_Meta_Grind_propagateBEqDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_1906898770____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_2657_; lean_object* v___x_2658_; 
v___x_2657_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBEqUp___closed__2));
v___x_2658_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateBEqDown___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinDownwardPropagator(v___x_2657_, v___x_2658_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBEqDown___regBuiltin_Lean_Meta_Grind_propagateBEqDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_1906898770____hygCtx___hyg_9____boxed(lean_object* v_a_2661_){
_start:
{
lean_object* v_res_2662_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBEqDown___regBuiltin_Lean_Meta_Grind_propagateBEqDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_1906898770____hygCtx___hyg_9_();
v_res_2662_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2662_, 0, _res.v0);
}
return v_res_2662_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateEqMatchDown(lean_object* v_e_2668_, lean_object* v_a_2669_, lean_object* v_a_2670_, lean_object* v_a_2671_, lean_object* v_a_2672_, lean_object* v_a_2673_, lean_object* v_a_2674_, lean_object* v_a_2675_, lean_object* v_a_2676_, lean_object* v_a_2677_, lean_object* v_a_2678_){
_start:
{
lean_object* v___y_2683_; uint8_t v___y_2684_; 
lean_inc_ref(v_e_2668_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqTrue___redArg(v_e_2668_, v_a_2669_, v_a_2673_, v_a_2675_, v_a_2676_, v_a_2677_, v_a_2678_);
v___y_2683_ = _res.v0;
v___y_2684_ = _res.v1;
}
if (v___y_2684_ == 0)
{
uint8_t v___x_2685_; 
v___x_2685_ = lean_unbox(v___y_2683_);
lean_dec(v___y_2683_);
if (v___x_2685_ == 0)
{
lean_object* v___x_2686_; uint8_t v_tag_2687_; 
lean_dec_ref(v_e_2668_);
v___x_2686_ = lean_box(0);
v_tag_2687_ = 0;
struct lean_results_1 _res = {v___x_2686_, v_tag_2687_};
return _res;
}
else
{
lean_object* v___x_2688_; uint8_t v___x_2689_; 
v___x_2688_ = l_Lean_Expr_cleanupAnnotations(v_e_2668_);
v___x_2689_ = l_Lean_Expr_isApp(v___x_2688_);
if (v___x_2689_ == 0)
{
lean_dec_ref(v___x_2688_);
lean_dec_ref(v_e_2668_);
goto v___jp_2680_;
}
else
{
lean_object* v___x_2690_; uint8_t v___x_2691_; 
v___x_2690_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2688_);
v___x_2691_ = l_Lean_Expr_isApp(v___x_2690_);
if (v___x_2691_ == 0)
{
lean_dec_ref(v___x_2690_);
lean_dec_ref(v___x_2688_);
lean_dec_ref(v_e_2668_);
goto v___jp_2680_;
}
else
{
lean_object* v___x_2692_; uint8_t v___x_2693_; 
v___x_2692_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2690_);
v___x_2693_ = l_Lean_Expr_isApp(v___x_2692_);
if (v___x_2693_ == 0)
{
lean_dec_ref(v___x_2692_);
lean_dec_ref(v___x_2690_);
lean_dec_ref(v___x_2688_);
lean_dec_ref(v_e_2668_);
goto v___jp_2680_;
}
else
{
lean_object* v___x_2694_; uint8_t v___x_2695_; 
v___x_2694_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2692_);
v___x_2695_ = l_Lean_Expr_isApp(v___x_2694_);
if (v___x_2695_ == 0)
{
lean_dec_ref(v___x_2694_);
lean_dec_ref(v___x_2692_);
lean_dec_ref(v___x_2690_);
lean_dec_ref(v___x_2688_);
lean_dec_ref(v_e_2668_);
goto v___jp_2680_;
}
else
{
lean_object* v___x_2696_; lean_object* v___x_2697_; uint8_t v___x_2698_; 
v___x_2696_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2694_);
lean_dec_ref(v___x_2694_);
v___x_2697_ = ((lean_object*)(l_Lean_Meta_Grind_propagateEqMatchDown___closed__1));
v___x_2698_ = l_Lean_Expr_isConstOf(v___x_2696_, v___x_2697_);
lean_dec_ref(v___x_2696_);
if (v___x_2698_ == 0)
{
lean_dec_ref(v___x_2692_);
lean_dec_ref(v___x_2690_);
lean_dec_ref(v___x_2688_);
lean_dec_ref(v_e_2668_);
goto v___jp_2680_;
}
else
{
lean_object* v_arg_2699_; lean_object* v_arg_2700_; lean_object* v_arg_2701_; lean_object* v___y_2702_; uint8_t v___y_2703_; 
v_arg_2699_ = lean_ctor_get(v___x_2688_, 1);
lean_inc_ref(v_arg_2699_);
lean_dec_ref(v___x_2688_);
v_arg_2700_ = lean_ctor_get(v___x_2690_, 1);
lean_inc_ref(v_arg_2700_);
lean_dec_ref(v___x_2690_);
v_arg_2701_ = lean_ctor_get(v___x_2692_, 1);
lean_inc_ref(v_arg_2701_);
lean_dec_ref(v___x_2692_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_markCaseSplitAsResolved(v_arg_2699_, v_a_2669_, v_a_2670_, v_a_2671_, v_a_2672_, v_a_2673_, v_a_2674_, v_a_2675_, v_a_2676_, v_a_2677_, v_a_2678_);
v___y_2702_ = _res.v0;
v___y_2703_ = _res.v1;
}
if (v___y_2703_ == 0)
{
lean_object* v___y_2704_; uint8_t v___y_2705_; 
lean_dec(v___y_2702_);
lean_inc_ref(v_e_2668_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqTrueProof(v_e_2668_, v_a_2669_, v_a_2670_, v_a_2671_, v_a_2672_, v_a_2673_, v_a_2674_, v_a_2675_, v_a_2676_, v_a_2677_, v_a_2678_);
v___y_2704_ = _res.v0;
v___y_2705_ = _res.v1;
}
if (v___y_2705_ == 0)
{
lean_object* v___x_2706_; uint8_t v___x_2707_; 
v___x_2706_ = l_Lean_Meta_mkOfEqTrueCore(v_e_2668_, v___y_2704_);
v___x_2707_ = 0;
return l_Lean_Meta_Grind_pushEqCore___redArg(v_arg_2701_, v_arg_2700_, v___x_2706_, v___x_2707_, v_a_2669_, v_a_2671_, v_a_2675_, v_a_2676_, v_a_2677_, v_a_2678_);
}
else
{
uint8_t v_tag_2710_; 
lean_dec_ref(v_arg_2701_);
lean_dec_ref(v_arg_2700_);
lean_dec_ref(v_e_2668_);
v_tag_2710_ = 1;
struct lean_results_1 _res = {v___y_2704_, v_tag_2710_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_2701_);
lean_dec_ref(v_arg_2700_);
lean_dec_ref(v_e_2668_);
struct lean_results_1 _res = {v___y_2702_, v___y_2703_};
return _res;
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
uint8_t v_tag_2711_; 
lean_dec_ref(v_e_2668_);
v_tag_2711_ = 1;
struct lean_results_1 _res = {v___y_2683_, v_tag_2711_};
return _res;
}
v___jp_2680_:
{
lean_object* v___x_2681_; uint8_t v_tag_2682_; 
v___x_2681_ = lean_box(0);
v_tag_2682_ = 0;
struct lean_results_1 _res = {v___x_2681_, v_tag_2682_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateEqMatchDown___boxed(lean_object* v_e_2712_, lean_object* v_a_2713_, lean_object* v_a_2714_, lean_object* v_a_2715_, lean_object* v_a_2716_, lean_object* v_a_2717_, lean_object* v_a_2718_, lean_object* v_a_2719_, lean_object* v_a_2720_, lean_object* v_a_2721_, lean_object* v_a_2722_, lean_object* v_a_2723_){
_start:
{
lean_object* v_res_2724_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateEqMatchDown(v_e_2712_, v_a_2713_, v_a_2714_, v_a_2715_, v_a_2716_, v_a_2717_, v_a_2718_, v_a_2719_, v_a_2720_, v_a_2721_, v_a_2722_);
v_res_2724_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2724_, 0, _res.v0);
}
lean_dec(v_a_2722_);
lean_dec_ref(v_a_2721_);
lean_dec(v_a_2720_);
lean_dec_ref(v_a_2719_);
lean_dec(v_a_2718_);
lean_dec_ref(v_a_2717_);
lean_dec(v_a_2716_);
lean_dec_ref(v_a_2715_);
lean_dec(v_a_2714_);
lean_dec(v_a_2713_);
return v_res_2724_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateEqMatchDown___regBuiltin_Lean_Meta_Grind_propagateEqMatchDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_4201098355____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_2726_; lean_object* v___x_2727_; 
v___x_2726_ = ((lean_object*)(l_Lean_Meta_Grind_propagateEqMatchDown___closed__1));
v___x_2727_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateEqMatchDown___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinDownwardPropagator(v___x_2726_, v___x_2727_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateEqMatchDown___regBuiltin_Lean_Meta_Grind_propagateEqMatchDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_4201098355____hygCtx___hyg_9____boxed(lean_object* v_a_2730_){
_start:
{
lean_object* v_res_2731_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateEqMatchDown___regBuiltin_Lean_Meta_Grind_propagateEqMatchDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_4201098355____hygCtx___hyg_9_();
v_res_2731_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2731_, 0, _res.v0);
}
return v_res_2731_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateHEqDown(lean_object* v_e_2735_, lean_object* v_a_2736_, lean_object* v_a_2737_, lean_object* v_a_2738_, lean_object* v_a_2739_, lean_object* v_a_2740_, lean_object* v_a_2741_, lean_object* v_a_2742_, lean_object* v_a_2743_, lean_object* v_a_2744_, lean_object* v_a_2745_){
_start:
{
lean_object* v___y_2750_; uint8_t v___y_2751_; 
lean_inc_ref(v_e_2735_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqTrue___redArg(v_e_2735_, v_a_2736_, v_a_2740_, v_a_2742_, v_a_2743_, v_a_2744_, v_a_2745_);
v___y_2750_ = _res.v0;
v___y_2751_ = _res.v1;
}
if (v___y_2751_ == 0)
{
uint8_t v___x_2752_; 
v___x_2752_ = lean_unbox(v___y_2750_);
if (v___x_2752_ == 0)
{
lean_object* v___x_2753_; uint8_t v_tag_2754_; 
lean_dec(v___y_2750_);
lean_dec_ref(v_e_2735_);
v___x_2753_ = lean_box(0);
v_tag_2754_ = 0;
struct lean_results_1 _res = {v___x_2753_, v_tag_2754_};
return _res;
}
else
{
lean_object* v___x_2755_; uint8_t v___x_2756_; 
v___x_2755_ = l_Lean_Expr_cleanupAnnotations(v_e_2735_);
v___x_2756_ = l_Lean_Expr_isApp(v___x_2755_);
if (v___x_2756_ == 0)
{
lean_dec_ref(v___x_2755_);
lean_dec(v___y_2750_);
lean_dec_ref(v_e_2735_);
goto v___jp_2747_;
}
else
{
lean_object* v___x_2757_; uint8_t v___x_2758_; 
v___x_2757_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2755_);
v___x_2758_ = l_Lean_Expr_isApp(v___x_2757_);
if (v___x_2758_ == 0)
{
lean_dec_ref(v___x_2757_);
lean_dec_ref(v___x_2755_);
lean_dec(v___y_2750_);
lean_dec_ref(v_e_2735_);
goto v___jp_2747_;
}
else
{
lean_object* v___x_2759_; uint8_t v___x_2760_; 
v___x_2759_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2757_);
lean_dec_ref(v___x_2757_);
v___x_2760_ = l_Lean_Expr_isApp(v___x_2759_);
if (v___x_2760_ == 0)
{
lean_dec_ref(v___x_2759_);
lean_dec_ref(v___x_2755_);
lean_dec(v___y_2750_);
lean_dec_ref(v_e_2735_);
goto v___jp_2747_;
}
else
{
lean_object* v___x_2761_; uint8_t v___x_2762_; 
v___x_2761_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2759_);
v___x_2762_ = l_Lean_Expr_isApp(v___x_2761_);
if (v___x_2762_ == 0)
{
lean_dec_ref(v___x_2761_);
lean_dec_ref(v___x_2759_);
lean_dec_ref(v___x_2755_);
lean_dec(v___y_2750_);
lean_dec_ref(v_e_2735_);
goto v___jp_2747_;
}
else
{
lean_object* v___x_2763_; lean_object* v___x_2764_; uint8_t v___x_2765_; 
v___x_2763_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2761_);
lean_dec_ref(v___x_2761_);
v___x_2764_ = ((lean_object*)(l_Lean_Meta_Grind_propagateHEqDown___closed__1));
v___x_2765_ = l_Lean_Expr_isConstOf(v___x_2763_, v___x_2764_);
lean_dec_ref(v___x_2763_);
if (v___x_2765_ == 0)
{
lean_dec_ref(v___x_2759_);
lean_dec_ref(v___x_2755_);
lean_dec(v___y_2750_);
lean_dec_ref(v_e_2735_);
goto v___jp_2747_;
}
else
{
lean_object* v_arg_2766_; lean_object* v_arg_2767_; lean_object* v___y_2768_; uint8_t v___y_2769_; 
v_arg_2766_ = lean_ctor_get(v___x_2755_, 1);
lean_inc_ref(v_arg_2766_);
lean_dec_ref(v___x_2755_);
v_arg_2767_ = lean_ctor_get(v___x_2759_, 1);
lean_inc_ref(v_arg_2767_);
lean_dec_ref(v___x_2759_);
lean_inc_ref(v_e_2735_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqTrueProof(v_e_2735_, v_a_2736_, v_a_2737_, v_a_2738_, v_a_2739_, v_a_2740_, v_a_2741_, v_a_2742_, v_a_2743_, v_a_2744_, v_a_2745_);
v___y_2768_ = _res.v0;
v___y_2769_ = _res.v1;
}
if (v___y_2769_ == 0)
{
lean_object* v___x_2770_; uint8_t v___x_2771_; 
v___x_2770_ = l_Lean_Meta_mkOfEqTrueCore(v_e_2735_, v___y_2768_);
v___x_2771_ = lean_unbox(v___y_2750_);
lean_dec(v___y_2750_);
return l_Lean_Meta_Grind_pushEqCore___redArg(v_arg_2767_, v_arg_2766_, v___x_2770_, v___x_2771_, v_a_2736_, v_a_2738_, v_a_2742_, v_a_2743_, v_a_2744_, v_a_2745_);
}
else
{
uint8_t v_tag_2774_; 
lean_dec_ref(v_arg_2767_);
lean_dec_ref(v_arg_2766_);
lean_dec(v___y_2750_);
lean_dec_ref(v_e_2735_);
v_tag_2774_ = 1;
struct lean_results_1 _res = {v___y_2768_, v_tag_2774_};
return _res;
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
uint8_t v_tag_2775_; 
lean_dec_ref(v_e_2735_);
v_tag_2775_ = 1;
struct lean_results_1 _res = {v___y_2750_, v_tag_2775_};
return _res;
}
v___jp_2747_:
{
lean_object* v___x_2748_; uint8_t v_tag_2749_; 
v___x_2748_ = lean_box(0);
v_tag_2749_ = 0;
struct lean_results_1 _res = {v___x_2748_, v_tag_2749_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateHEqDown___boxed(lean_object* v_e_2776_, lean_object* v_a_2777_, lean_object* v_a_2778_, lean_object* v_a_2779_, lean_object* v_a_2780_, lean_object* v_a_2781_, lean_object* v_a_2782_, lean_object* v_a_2783_, lean_object* v_a_2784_, lean_object* v_a_2785_, lean_object* v_a_2786_, lean_object* v_a_2787_){
_start:
{
lean_object* v_res_2788_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateHEqDown(v_e_2776_, v_a_2777_, v_a_2778_, v_a_2779_, v_a_2780_, v_a_2781_, v_a_2782_, v_a_2783_, v_a_2784_, v_a_2785_, v_a_2786_);
v_res_2788_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2788_, 0, _res.v0);
}
lean_dec(v_a_2786_);
lean_dec_ref(v_a_2785_);
lean_dec(v_a_2784_);
lean_dec_ref(v_a_2783_);
lean_dec(v_a_2782_);
lean_dec_ref(v_a_2781_);
lean_dec(v_a_2780_);
lean_dec_ref(v_a_2779_);
lean_dec(v_a_2778_);
lean_dec(v_a_2777_);
return v_res_2788_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateHEqDown___regBuiltin_Lean_Meta_Grind_propagateHEqDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_735922284____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_2790_; lean_object* v___x_2791_; 
v___x_2790_ = ((lean_object*)(l_Lean_Meta_Grind_propagateHEqDown___closed__1));
v___x_2791_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateHEqDown___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinDownwardPropagator(v___x_2790_, v___x_2791_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateHEqDown___regBuiltin_Lean_Meta_Grind_propagateHEqDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_735922284____hygCtx___hyg_9____boxed(lean_object* v_a_2794_){
_start:
{
lean_object* v_res_2795_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateHEqDown___regBuiltin_Lean_Meta_Grind_propagateHEqDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_735922284____hygCtx___hyg_9_();
v_res_2795_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2795_, 0, _res.v0);
}
return v_res_2795_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateHEqUp(lean_object* v_e_2796_, lean_object* v_a_2797_, lean_object* v_a_2798_, lean_object* v_a_2799_, lean_object* v_a_2800_, lean_object* v_a_2801_, lean_object* v_a_2802_, lean_object* v_a_2803_, lean_object* v_a_2804_, lean_object* v_a_2805_, lean_object* v_a_2806_){
_start:
{
lean_object* v___x_2811_; uint8_t v___x_2812_; 
v___x_2811_ = l_Lean_Expr_cleanupAnnotations(v_e_2796_);
v___x_2812_ = l_Lean_Expr_isApp(v___x_2811_);
if (v___x_2812_ == 0)
{
lean_dec_ref(v___x_2811_);
lean_dec_ref(v_e_2796_);
goto v___jp_2808_;
}
else
{
lean_object* v___x_2813_; uint8_t v___x_2814_; 
v___x_2813_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2811_);
v___x_2814_ = l_Lean_Expr_isApp(v___x_2813_);
if (v___x_2814_ == 0)
{
lean_dec_ref(v___x_2813_);
lean_dec_ref(v___x_2811_);
lean_dec_ref(v_e_2796_);
goto v___jp_2808_;
}
else
{
lean_object* v___x_2815_; uint8_t v___x_2816_; 
v___x_2815_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2813_);
lean_dec_ref(v___x_2813_);
v___x_2816_ = l_Lean_Expr_isApp(v___x_2815_);
if (v___x_2816_ == 0)
{
lean_dec_ref(v___x_2815_);
lean_dec_ref(v___x_2811_);
lean_dec_ref(v_e_2796_);
goto v___jp_2808_;
}
else
{
lean_object* v___x_2817_; uint8_t v___x_2818_; 
v___x_2817_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2815_);
v___x_2818_ = l_Lean_Expr_isApp(v___x_2817_);
if (v___x_2818_ == 0)
{
lean_dec_ref(v___x_2817_);
lean_dec_ref(v___x_2815_);
lean_dec_ref(v___x_2811_);
lean_dec_ref(v_e_2796_);
goto v___jp_2808_;
}
else
{
lean_object* v___x_2819_; lean_object* v___x_2820_; uint8_t v___x_2821_; 
v___x_2819_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2817_);
lean_dec_ref(v___x_2817_);
v___x_2820_ = ((lean_object*)(l_Lean_Meta_Grind_propagateHEqDown___closed__1));
v___x_2821_ = l_Lean_Expr_isConstOf(v___x_2819_, v___x_2820_);
lean_dec_ref(v___x_2819_);
if (v___x_2821_ == 0)
{
lean_dec_ref(v___x_2815_);
lean_dec_ref(v___x_2811_);
lean_dec_ref(v_e_2796_);
goto v___jp_2808_;
}
else
{
lean_object* v_arg_2822_; lean_object* v_arg_2823_; lean_object* v___y_2824_; uint8_t v___y_2825_; 
v_arg_2822_ = lean_ctor_get(v___x_2811_, 1);
lean_inc_ref(v_arg_2822_);
lean_dec_ref(v___x_2811_);
v_arg_2823_ = lean_ctor_get(v___x_2815_, 1);
lean_inc_ref(v_arg_2823_);
lean_dec_ref(v___x_2815_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqv___redArg(v_arg_2823_, v_arg_2822_, v_a_2797_);
v___y_2824_ = _res.v0;
v___y_2825_ = _res.v1;
}
if (v___y_2825_ == 0)
{
uint8_t v___x_2826_; 
v___x_2826_ = lean_unbox(v___y_2824_);
lean_dec(v___y_2824_);
if (v___x_2826_ == 0)
{
lean_object* v___x_2827_; uint8_t v_tag_2828_; 
lean_dec_ref(v_arg_2823_);
lean_dec_ref(v_arg_2822_);
lean_dec_ref(v_e_2796_);
v___x_2827_ = lean_box(0);
v_tag_2828_ = 0;
struct lean_results_1 _res = {v___x_2827_, v_tag_2828_};
return _res;
}
else
{
lean_object* v___x_2829_; 
v___x_2829_ = lean_grind_mk_heq_proof(v_arg_2823_, v_arg_2822_, v_a_2797_, v_a_2798_, v_a_2799_, v_a_2800_, v_a_2801_, v_a_2802_, v_a_2803_, v_a_2804_, v_a_2805_, v_a_2806_);
if (lean_ptr_tag(v___x_2829_) == 0)
{
lean_object* v_a_2830_; lean_object* v___x_2831_; 
v_a_2830_ = lean_ctor_get(v___x_2829_, 0);
lean_inc(v_a_2830_);
lean_dec_ref_known(v___x_2829_, 1);
lean_inc_ref(v_e_2796_);
v___x_2831_ = l_Lean_Meta_mkEqTrueCore(v_e_2796_, v_a_2830_);
return l_Lean_Meta_Grind_pushEqTrue___redArg(v_e_2796_, v___x_2831_, v_a_2797_, v_a_2799_, v_a_2801_, v_a_2803_, v_a_2804_, v_a_2805_, v_a_2806_);
}
else
{
lean_object* v_a_2834_; uint8_t v_tag_2835_; 
lean_dec_ref(v_e_2796_);
v_a_2834_ = lean_ctor_get(v___x_2829_, 0);
lean_inc(v_a_2834_);
lean_dec_ref_known(v___x_2829_, 1);
v_tag_2835_ = 1;
struct lean_results_1 _res = {v_a_2834_, v_tag_2835_};
return _res;
}
}
}
else
{
uint8_t v_tag_2836_; 
lean_dec_ref(v_arg_2823_);
lean_dec_ref(v_arg_2822_);
lean_dec_ref(v_e_2796_);
v_tag_2836_ = 1;
struct lean_results_1 _res = {v___y_2824_, v_tag_2836_};
return _res;
}
}
}
}
}
}
v___jp_2808_:
{
lean_object* v___x_2809_; uint8_t v_tag_2810_; 
v___x_2809_ = lean_box(0);
v_tag_2810_ = 0;
struct lean_results_1 _res = {v___x_2809_, v_tag_2810_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateHEqUp___boxed(lean_object* v_e_2837_, lean_object* v_a_2838_, lean_object* v_a_2839_, lean_object* v_a_2840_, lean_object* v_a_2841_, lean_object* v_a_2842_, lean_object* v_a_2843_, lean_object* v_a_2844_, lean_object* v_a_2845_, lean_object* v_a_2846_, lean_object* v_a_2847_, lean_object* v_a_2848_){
_start:
{
lean_object* v_res_2849_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateHEqUp(v_e_2837_, v_a_2838_, v_a_2839_, v_a_2840_, v_a_2841_, v_a_2842_, v_a_2843_, v_a_2844_, v_a_2845_, v_a_2846_, v_a_2847_);
v_res_2849_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2849_, 0, _res.v0);
}
lean_dec(v_a_2847_);
lean_dec_ref(v_a_2846_);
lean_dec(v_a_2845_);
lean_dec_ref(v_a_2844_);
lean_dec(v_a_2843_);
lean_dec_ref(v_a_2842_);
lean_dec(v_a_2841_);
lean_dec_ref(v_a_2840_);
lean_dec(v_a_2839_);
lean_dec(v_a_2838_);
return v_res_2849_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateHEqUp___regBuiltin_Lean_Meta_Grind_propagateHEqUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_3328109199____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_2851_; lean_object* v___x_2852_; 
v___x_2851_ = ((lean_object*)(l_Lean_Meta_Grind_propagateHEqDown___closed__1));
v___x_2852_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateHEqUp___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(v___x_2851_, v___x_2852_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateHEqUp___regBuiltin_Lean_Meta_Grind_propagateHEqUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_3328109199____hygCtx___hyg_9____boxed(lean_object* v_a_2855_){
_start:
{
lean_object* v_res_2856_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateHEqUp___regBuiltin_Lean_Meta_Grind_propagateHEqUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_3328109199____hygCtx___hyg_9_();
v_res_2856_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2856_, 0, _res.v0);
}
return v_res_2856_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_applyCongrFun_go(lean_object* v_e_2857_, lean_object* v_args_2858_, uint8_t v_ite_2859_, lean_object* v_rhs_2860_, lean_object* v_h_2861_, lean_object* v_i_2862_, lean_object* v_a_2863_, lean_object* v_a_2864_, lean_object* v_a_2865_, lean_object* v_a_2866_, lean_object* v_a_2867_, lean_object* v_a_2868_, lean_object* v_a_2869_, lean_object* v_a_2870_, lean_object* v_a_2871_, lean_object* v_a_2872_){
_start:
{
lean_object* v___x_2874_; uint8_t v___x_2875_; 
v___x_2874_ = lean_array_get_size(v_args_2858_);
v___x_2875_ = lean_nat_dec_lt(v_i_2862_, v___x_2874_);
if (v___x_2875_ == 0)
{
lean_object* v___y_2876_; uint8_t v___y_2877_; 
lean_dec(v_i_2862_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_preprocessLight___redArg(v_rhs_2860_, v_a_2864_, v_a_2865_, v_a_2866_, v_a_2867_, v_a_2868_, v_a_2869_, v_a_2870_, v_a_2871_, v_a_2872_);
v___y_2876_ = _res.v0;
v___y_2877_ = _res.v1;
}
if (v___y_2877_ == 0)
{
lean_object* v___y_2878_; uint8_t v___y_2879_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v_e_2857_, v_a_2863_);
v___y_2878_ = _res.v0;
v___y_2879_ = _res.v1;
}
if (v___y_2879_ == 0)
{
lean_object* v___x_2880_; lean_object* v___x_2881_; 
lean_inc_ref(v_e_2857_);
v___x_2880_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2880_, 0, v_e_2857_);
lean_inc(v___y_2876_);
v___x_2881_ = lean_grind_internalize(v___y_2876_, v___y_2878_, v___x_2880_, v_a_2863_, v_a_2864_, v_a_2865_, v_a_2866_, v_a_2867_, v_a_2868_, v_a_2869_, v_a_2870_, v_a_2871_, v_a_2872_);
if (lean_ptr_tag(v___x_2881_) == 0)
{
lean_dec_ref_known(v___x_2881_, 1);
if (v_ite_2859_ == 0)
{
return l_Lean_Meta_Grind_pushEqCore___redArg(v_e_2857_, v___y_2876_, v_h_2861_, v___x_2875_, v_a_2863_, v_a_2865_, v_a_2869_, v_a_2870_, v_a_2871_, v_a_2872_);
}
else
{
lean_object* v___y_2884_; uint8_t v___y_2885_; 
lean_inc(v___y_2876_);
lean_inc_ref(v_e_2857_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_registerParent___redArg(v_e_2857_, v___y_2876_, v_a_2863_);
v___y_2884_ = _res.v0;
v___y_2885_ = _res.v1;
}
if (v___y_2885_ == 0)
{
lean_dec(v___y_2884_);
return l_Lean_Meta_Grind_pushEqCore___redArg(v_e_2857_, v___y_2876_, v_h_2861_, v___x_2875_, v_a_2863_, v_a_2865_, v_a_2869_, v_a_2870_, v_a_2871_, v_a_2872_);
}
else
{
lean_dec(v___y_2876_);
lean_dec_ref(v_h_2861_);
lean_dec_ref(v_e_2857_);
struct lean_results_1 _res = {v___y_2884_, v___y_2885_};
return _res;
}
}
}
else
{
lean_dec(v___y_2876_);
lean_dec_ref(v_h_2861_);
lean_dec_ref(v_e_2857_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2881_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2881_);
lean_dec_ref(v___x_2881_);
return _res;
}
}
else
{
uint8_t v_tag_2888_; 
lean_dec(v___y_2876_);
lean_dec_ref(v_h_2861_);
lean_dec_ref(v_e_2857_);
v_tag_2888_ = 1;
struct lean_results_1 _res = {v___y_2878_, v_tag_2888_};
return _res;
}
}
else
{
uint8_t v_tag_2889_; 
lean_dec_ref(v_h_2861_);
lean_dec_ref(v_e_2857_);
v_tag_2889_ = 1;
struct lean_results_1 _res = {v___y_2876_, v_tag_2889_};
return _res;
}
}
else
{
lean_object* v_arg_2890_; lean_object* v_rhs_x27_2891_; lean_object* v___y_2892_; uint8_t v___y_2893_; 
v_arg_2890_ = lean_array_fget_borrowed(v_args_2858_, v_i_2862_);
lean_inc_n(v_arg_2890_, 2);
v_rhs_x27_2891_ = l_Lean_Expr_app___override(v_rhs_2860_, v_arg_2890_);
{
struct lean_results_1 _res = l_Lean_Meta_mkCongrFun(v_h_2861_, v_arg_2890_, v_a_2869_, v_a_2870_, v_a_2871_, v_a_2872_);
v___y_2892_ = _res.v0;
v___y_2893_ = _res.v1;
}
if (v___y_2893_ == 0)
{
lean_object* v___x_2894_; lean_object* v___x_2895_; 
v___x_2894_ = lean_unsigned_to_nat(1u);
v___x_2895_ = lean_nat_add(v_i_2862_, v___x_2894_);
lean_dec(v_i_2862_);
v_rhs_2860_ = v_rhs_x27_2891_;
v_h_2861_ = v___y_2892_;
v_i_2862_ = v___x_2895_;
goto _start;
}
else
{
uint8_t v_tag_2898_; 
lean_dec_ref(v_rhs_x27_2891_);
lean_dec(v_i_2862_);
lean_dec_ref(v_e_2857_);
v_tag_2898_ = 1;
struct lean_results_1 _res = {v___y_2892_, v_tag_2898_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_applyCongrFun_go___boxed(lean_object** _args){
lean_object* v_e_2899_ = _args[0];
lean_object* v_args_2900_ = _args[1];
lean_object* v_ite_2901_ = _args[2];
lean_object* v_rhs_2902_ = _args[3];
lean_object* v_h_2903_ = _args[4];
lean_object* v_i_2904_ = _args[5];
lean_object* v_a_2905_ = _args[6];
lean_object* v_a_2906_ = _args[7];
lean_object* v_a_2907_ = _args[8];
lean_object* v_a_2908_ = _args[9];
lean_object* v_a_2909_ = _args[10];
lean_object* v_a_2910_ = _args[11];
lean_object* v_a_2911_ = _args[12];
lean_object* v_a_2912_ = _args[13];
lean_object* v_a_2913_ = _args[14];
lean_object* v_a_2914_ = _args[15];
lean_object* v_a_2915_ = _args[16];
_start:
{
uint8_t v_ite_boxed_2916_; lean_object* v_res_2917_; 
v_ite_boxed_2916_ = lean_unbox(v_ite_2901_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_applyCongrFun_go(v_e_2899_, v_args_2900_, v_ite_boxed_2916_, v_rhs_2902_, v_h_2903_, v_i_2904_, v_a_2905_, v_a_2906_, v_a_2907_, v_a_2908_, v_a_2909_, v_a_2910_, v_a_2911_, v_a_2912_, v_a_2913_, v_a_2914_);
v_res_2917_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2917_, 0, _res.v0);
}
lean_dec(v_a_2914_);
lean_dec_ref(v_a_2913_);
lean_dec(v_a_2912_);
lean_dec_ref(v_a_2911_);
lean_dec(v_a_2910_);
lean_dec_ref(v_a_2909_);
lean_dec(v_a_2908_);
lean_dec_ref(v_a_2907_);
lean_dec(v_a_2906_);
lean_dec(v_a_2905_);
lean_dec_ref(v_args_2900_);
return v_res_2917_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_applyCongrFun(lean_object* v_e_2918_, lean_object* v_rhs_2919_, lean_object* v_h_2920_, lean_object* v_prefixSize_2921_, lean_object* v_args_2922_, uint8_t v_ite_2923_, lean_object* v_a_2924_, lean_object* v_a_2925_, lean_object* v_a_2926_, lean_object* v_a_2927_, lean_object* v_a_2928_, lean_object* v_a_2929_, lean_object* v_a_2930_, lean_object* v_a_2931_, lean_object* v_a_2932_, lean_object* v_a_2933_){
_start:
{
lean_object* v___y_2936_; lean_object* v___y_2937_; lean_object* v___y_2938_; lean_object* v___y_2939_; lean_object* v___y_2940_; lean_object* v___y_2941_; lean_object* v___x_2945_; uint8_t v___x_2946_; 
v___x_2945_ = lean_array_get_size(v_args_2922_);
v___x_2946_ = lean_nat_dec_eq(v_prefixSize_2921_, v___x_2945_);
if (v___x_2946_ == 0)
{
return l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_applyCongrFun_go(v_e_2918_, v_args_2922_, v_ite_2923_, v_rhs_2919_, v_h_2920_, v_prefixSize_2921_, v_a_2924_, v_a_2925_, v_a_2926_, v_a_2927_, v_a_2928_, v_a_2929_, v_a_2930_, v_a_2931_, v_a_2932_, v_a_2933_);
}
else
{
lean_object* v___y_2949_; uint8_t v___y_2950_; 
lean_dec(v_prefixSize_2921_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v_e_2918_, v_a_2924_);
v___y_2949_ = _res.v0;
v___y_2950_ = _res.v1;
}
if (v___y_2950_ == 0)
{
lean_object* v___x_2951_; lean_object* v___x_2952_; 
lean_inc_ref(v_e_2918_);
v___x_2951_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2951_, 0, v_e_2918_);
lean_inc_ref(v_rhs_2919_);
v___x_2952_ = lean_grind_internalize(v_rhs_2919_, v___y_2949_, v___x_2951_, v_a_2924_, v_a_2925_, v_a_2926_, v_a_2927_, v_a_2928_, v_a_2929_, v_a_2930_, v_a_2931_, v_a_2932_, v_a_2933_);
if (lean_ptr_tag(v___x_2952_) == 0)
{
lean_dec_ref_known(v___x_2952_, 1);
if (v_ite_2923_ == 0)
{
v___y_2936_ = v_a_2924_;
v___y_2937_ = v_a_2926_;
v___y_2938_ = v_a_2930_;
v___y_2939_ = v_a_2931_;
v___y_2940_ = v_a_2932_;
v___y_2941_ = v_a_2933_;
goto v___jp_2935_;
}
else
{
lean_object* v___y_2953_; uint8_t v___y_2954_; 
lean_inc_ref(v_rhs_2919_);
lean_inc_ref(v_e_2918_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_registerParent___redArg(v_e_2918_, v_rhs_2919_, v_a_2924_);
v___y_2953_ = _res.v0;
v___y_2954_ = _res.v1;
}
if (v___y_2954_ == 0)
{
lean_dec(v___y_2953_);
v___y_2936_ = v_a_2924_;
v___y_2937_ = v_a_2926_;
v___y_2938_ = v_a_2930_;
v___y_2939_ = v_a_2931_;
v___y_2940_ = v_a_2932_;
v___y_2941_ = v_a_2933_;
goto v___jp_2935_;
}
else
{
lean_dec_ref(v_h_2920_);
lean_dec_ref(v_rhs_2919_);
lean_dec_ref(v_e_2918_);
struct lean_results_1 _res = {v___y_2953_, v___y_2954_};
return _res;
}
}
}
else
{
lean_dec_ref(v_h_2920_);
lean_dec_ref(v_rhs_2919_);
lean_dec_ref(v_e_2918_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2952_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2952_);
lean_dec_ref(v___x_2952_);
return _res;
}
}
else
{
uint8_t v_tag_2955_; 
lean_dec_ref(v_h_2920_);
lean_dec_ref(v_rhs_2919_);
lean_dec_ref(v_e_2918_);
v_tag_2955_ = 1;
struct lean_results_1 _res = {v___y_2949_, v_tag_2955_};
return _res;
}
}
v___jp_2935_:
{
uint8_t v___x_2942_; 
v___x_2942_ = 0;
return l_Lean_Meta_Grind_pushEqCore___redArg(v_e_2918_, v_rhs_2919_, v_h_2920_, v___x_2942_, v___y_2936_, v___y_2937_, v___y_2938_, v___y_2939_, v___y_2940_, v___y_2941_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_applyCongrFun___boxed(lean_object** _args){
lean_object* v_e_2956_ = _args[0];
lean_object* v_rhs_2957_ = _args[1];
lean_object* v_h_2958_ = _args[2];
lean_object* v_prefixSize_2959_ = _args[3];
lean_object* v_args_2960_ = _args[4];
lean_object* v_ite_2961_ = _args[5];
lean_object* v_a_2962_ = _args[6];
lean_object* v_a_2963_ = _args[7];
lean_object* v_a_2964_ = _args[8];
lean_object* v_a_2965_ = _args[9];
lean_object* v_a_2966_ = _args[10];
lean_object* v_a_2967_ = _args[11];
lean_object* v_a_2968_ = _args[12];
lean_object* v_a_2969_ = _args[13];
lean_object* v_a_2970_ = _args[14];
lean_object* v_a_2971_ = _args[15];
lean_object* v_a_2972_ = _args[16];
_start:
{
uint8_t v_ite_boxed_2973_; lean_object* v_res_2974_; 
v_ite_boxed_2973_ = lean_unbox(v_ite_2961_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_applyCongrFun(v_e_2956_, v_rhs_2957_, v_h_2958_, v_prefixSize_2959_, v_args_2960_, v_ite_boxed_2973_, v_a_2962_, v_a_2963_, v_a_2964_, v_a_2965_, v_a_2966_, v_a_2967_, v_a_2968_, v_a_2969_, v_a_2970_, v_a_2971_);
v_res_2974_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2974_, 0, _res.v0);
}
lean_dec(v_a_2971_);
lean_dec_ref(v_a_2970_);
lean_dec(v_a_2969_);
lean_dec_ref(v_a_2968_);
lean_dec(v_a_2967_);
lean_dec_ref(v_a_2966_);
lean_dec(v_a_2965_);
lean_dec_ref(v_a_2964_);
lean_dec(v_a_2963_);
lean_dec(v_a_2962_);
lean_dec_ref(v_args_2960_);
return v_res_2974_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateIte(lean_object* v_e_2983_, lean_object* v_a_2984_, lean_object* v_a_2985_, lean_object* v_a_2986_, lean_object* v_a_2987_, lean_object* v_a_2988_, lean_object* v_a_2989_, lean_object* v_a_2990_, lean_object* v_a_2991_, lean_object* v_a_2992_, lean_object* v_a_2993_){
_start:
{
lean_object* v_numArgs_2995_; lean_object* v___x_2996_; uint8_t v___x_2997_; 
v_numArgs_2995_ = l_Lean_Expr_getAppNumArgs(v_e_2983_);
v___x_2996_ = lean_unsigned_to_nat(5u);
v___x_2997_ = lean_nat_dec_lt(v_numArgs_2995_, v___x_2996_);
if (v___x_2997_ == 0)
{
lean_object* v___x_2998_; lean_object* v___x_2999_; lean_object* v___x_3000_; lean_object* v___x_3001_; lean_object* v_c_3002_; lean_object* v___y_3003_; uint8_t v___y_3004_; 
v___x_2998_ = l_Lean_instInhabitedExpr;
v___x_2999_ = lean_unsigned_to_nat(1u);
v___x_3000_ = lean_nat_sub(v_numArgs_2995_, v___x_2999_);
v___x_3001_ = lean_nat_sub(v___x_3000_, v___x_2999_);
lean_dec(v___x_3000_);
v_c_3002_ = l_Lean_Expr_getRevArg_x21(v_e_2983_, v___x_3001_);
lean_inc_ref(v_c_3002_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqTrue___redArg(v_c_3002_, v_a_2984_, v_a_2988_, v_a_2990_, v_a_2991_, v_a_2992_, v_a_2993_);
v___y_3003_ = _res.v0;
v___y_3004_ = _res.v1;
}
if (v___y_3004_ == 0)
{
uint8_t v___x_3005_; uint8_t v___x_3006_; 
v___x_3005_ = 1;
v___x_3006_ = lean_unbox(v___y_3003_);
lean_dec(v___y_3003_);
if (v___x_3006_ == 0)
{
lean_object* v___y_3007_; uint8_t v___y_3008_; 
lean_inc_ref(v_c_3002_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqFalse___redArg(v_c_3002_, v_a_2984_, v_a_2988_, v_a_2990_, v_a_2991_, v_a_2992_, v_a_2993_);
v___y_3007_ = _res.v0;
v___y_3008_ = _res.v1;
}
if (v___y_3008_ == 0)
{
uint8_t v___x_3009_; 
v___x_3009_ = lean_unbox(v___y_3007_);
lean_dec(v___y_3007_);
if (v___x_3009_ == 0)
{
lean_object* v___x_3010_; uint8_t v_tag_3011_; 
lean_dec_ref(v_c_3002_);
lean_dec(v_numArgs_2995_);
lean_dec_ref(v_e_2983_);
v___x_3010_ = lean_box(0);
v_tag_3011_ = 0;
struct lean_results_1 _res = {v___x_3010_, v_tag_3011_};
return _res;
}
else
{
lean_object* v___x_3012_; lean_object* v___y_3014_; uint8_t v___x_3028_; 
v___x_3012_ = l_Lean_Expr_getAppFn(v_e_2983_);
v___x_3028_ = l_Lean_Expr_isApp(v_e_2983_);
if (v___x_3028_ == 0)
{
lean_object* v___x_3029_; 
lean_dec(v_numArgs_2995_);
v___x_3029_ = ((lean_object*)(l_Lean_Meta_Grind_propagateIte___closed__2));
v___y_3014_ = v___x_3029_;
goto v___jp_3013_;
}
else
{
lean_object* v___x_3030_; 
v___x_3030_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v_numArgs_2995_, v_e_2983_);
lean_dec(v_numArgs_2995_);
v___y_3014_ = v___x_3030_;
goto v___jp_3013_;
}
v___jp_3013_:
{
lean_object* v___x_3015_; lean_object* v___x_3016_; lean_object* v___y_3017_; uint8_t v___y_3018_; 
v___x_3015_ = lean_unsigned_to_nat(4u);
v___x_3016_ = lean_array_get(v___x_2998_, v___y_3014_, v___x_3015_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqFalseProof(v_c_3002_, v_a_2984_, v_a_2985_, v_a_2986_, v_a_2987_, v_a_2988_, v_a_2989_, v_a_2990_, v_a_2991_, v_a_2992_, v_a_2993_);
v___y_3017_ = _res.v0;
v___y_3018_ = _res.v1;
}
if (v___y_3018_ == 0)
{
lean_object* v___x_3019_; lean_object* v___x_3020_; lean_object* v___x_3021_; lean_object* v___x_3022_; lean_object* v___x_3023_; lean_object* v___x_3024_; lean_object* v___y_3025_; uint8_t v___y_3026_; 
v___x_3019_ = ((lean_object*)(l_Lean_Meta_Grind_propagateIte___closed__1));
v___x_3020_ = l_Lean_Expr_constLevels_x21(v___x_3012_);
lean_dec_ref(v___x_3012_);
v___x_3021_ = l_Lean_mkConst(v___x_3019_, v___x_3020_);
v___x_3022_ = lean_unsigned_to_nat(0u);
v___x_3023_ = l_Lean_mkAppRange(v___x_3021_, v___x_3022_, v___x_2996_, v___y_3014_);
v___x_3024_ = l_Lean_Expr_app___override(v___x_3023_, v___y_3017_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_applyCongrFun(v_e_2983_, v___x_3016_, v___x_3024_, v___x_2996_, v___y_3014_, v___x_3005_, v_a_2984_, v_a_2985_, v_a_2986_, v_a_2987_, v_a_2988_, v_a_2989_, v_a_2990_, v_a_2991_, v_a_2992_, v_a_2993_);
v___y_3025_ = _res.v0;
v___y_3026_ = _res.v1;
}
lean_dec_ref(v___y_3014_);
struct lean_results_1 _res = {v___y_3025_, v___y_3026_};
return _res;
}
else
{
uint8_t v_tag_3027_; 
lean_dec(v___x_3016_);
lean_dec_ref(v___y_3014_);
lean_dec_ref(v___x_3012_);
lean_dec_ref(v_e_2983_);
v_tag_3027_ = 1;
struct lean_results_1 _res = {v___y_3017_, v_tag_3027_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3031_; 
lean_dec_ref(v_c_3002_);
lean_dec(v_numArgs_2995_);
lean_dec_ref(v_e_2983_);
v_tag_3031_ = 1;
struct lean_results_1 _res = {v___y_3007_, v_tag_3031_};
return _res;
}
}
else
{
lean_object* v___x_3032_; lean_object* v___y_3034_; uint8_t v___x_3048_; 
v___x_3032_ = l_Lean_Expr_getAppFn(v_e_2983_);
v___x_3048_ = l_Lean_Expr_isApp(v_e_2983_);
if (v___x_3048_ == 0)
{
lean_object* v___x_3049_; 
lean_dec(v_numArgs_2995_);
v___x_3049_ = ((lean_object*)(l_Lean_Meta_Grind_propagateIte___closed__2));
v___y_3034_ = v___x_3049_;
goto v___jp_3033_;
}
else
{
lean_object* v___x_3050_; 
v___x_3050_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v_numArgs_2995_, v_e_2983_);
lean_dec(v_numArgs_2995_);
v___y_3034_ = v___x_3050_;
goto v___jp_3033_;
}
v___jp_3033_:
{
lean_object* v___x_3035_; lean_object* v___x_3036_; lean_object* v___y_3037_; uint8_t v___y_3038_; 
v___x_3035_ = lean_unsigned_to_nat(3u);
v___x_3036_ = lean_array_get(v___x_2998_, v___y_3034_, v___x_3035_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqTrueProof(v_c_3002_, v_a_2984_, v_a_2985_, v_a_2986_, v_a_2987_, v_a_2988_, v_a_2989_, v_a_2990_, v_a_2991_, v_a_2992_, v_a_2993_);
v___y_3037_ = _res.v0;
v___y_3038_ = _res.v1;
}
if (v___y_3038_ == 0)
{
lean_object* v___x_3039_; lean_object* v___x_3040_; lean_object* v___x_3041_; lean_object* v___x_3042_; lean_object* v___x_3043_; lean_object* v___x_3044_; lean_object* v___y_3045_; uint8_t v___y_3046_; 
v___x_3039_ = ((lean_object*)(l_Lean_Meta_Grind_propagateIte___closed__4));
v___x_3040_ = l_Lean_Expr_constLevels_x21(v___x_3032_);
lean_dec_ref(v___x_3032_);
v___x_3041_ = l_Lean_mkConst(v___x_3039_, v___x_3040_);
v___x_3042_ = lean_unsigned_to_nat(0u);
v___x_3043_ = l_Lean_mkAppRange(v___x_3041_, v___x_3042_, v___x_2996_, v___y_3034_);
v___x_3044_ = l_Lean_Expr_app___override(v___x_3043_, v___y_3037_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_applyCongrFun(v_e_2983_, v___x_3036_, v___x_3044_, v___x_2996_, v___y_3034_, v___x_3005_, v_a_2984_, v_a_2985_, v_a_2986_, v_a_2987_, v_a_2988_, v_a_2989_, v_a_2990_, v_a_2991_, v_a_2992_, v_a_2993_);
v___y_3045_ = _res.v0;
v___y_3046_ = _res.v1;
}
lean_dec_ref(v___y_3034_);
struct lean_results_1 _res = {v___y_3045_, v___y_3046_};
return _res;
}
else
{
uint8_t v_tag_3047_; 
lean_dec(v___x_3036_);
lean_dec_ref(v___y_3034_);
lean_dec_ref(v___x_3032_);
lean_dec_ref(v_e_2983_);
v_tag_3047_ = 1;
struct lean_results_1 _res = {v___y_3037_, v_tag_3047_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3051_; 
lean_dec_ref(v_c_3002_);
lean_dec(v_numArgs_2995_);
lean_dec_ref(v_e_2983_);
v_tag_3051_ = 1;
struct lean_results_1 _res = {v___y_3003_, v_tag_3051_};
return _res;
}
}
else
{
lean_object* v___x_3052_; uint8_t v_tag_3053_; 
lean_dec(v_numArgs_2995_);
lean_dec_ref(v_e_2983_);
v___x_3052_ = lean_box(0);
v_tag_3053_ = 0;
struct lean_results_1 _res = {v___x_3052_, v_tag_3053_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateIte___boxed(lean_object* v_e_3054_, lean_object* v_a_3055_, lean_object* v_a_3056_, lean_object* v_a_3057_, lean_object* v_a_3058_, lean_object* v_a_3059_, lean_object* v_a_3060_, lean_object* v_a_3061_, lean_object* v_a_3062_, lean_object* v_a_3063_, lean_object* v_a_3064_, lean_object* v_a_3065_){
_start:
{
lean_object* v_res_3066_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateIte(v_e_3054_, v_a_3055_, v_a_3056_, v_a_3057_, v_a_3058_, v_a_3059_, v_a_3060_, v_a_3061_, v_a_3062_, v_a_3063_, v_a_3064_);
v_res_3066_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3066_, 0, _res.v0);
}
lean_dec(v_a_3064_);
lean_dec_ref(v_a_3063_);
lean_dec(v_a_3062_);
lean_dec_ref(v_a_3061_);
lean_dec(v_a_3060_);
lean_dec_ref(v_a_3059_);
lean_dec(v_a_3058_);
lean_dec_ref(v_a_3057_);
lean_dec(v_a_3056_);
lean_dec(v_a_3055_);
return v_res_3066_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateIte___regBuiltin_Lean_Meta_Grind_propagateIte_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_1491137477____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_3071_; lean_object* v___x_3072_; 
v___x_3071_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateIte___regBuiltin_Lean_Meta_Grind_propagateIte_declare__1___closed__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_1491137477____hygCtx___hyg_9_));
v___x_3072_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateIte___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(v___x_3071_, v___x_3072_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateIte___regBuiltin_Lean_Meta_Grind_propagateIte_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_1491137477____hygCtx___hyg_9____boxed(lean_object* v_a_3075_){
_start:
{
lean_object* v_res_3076_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateIte___regBuiltin_Lean_Meta_Grind_propagateIte_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_1491137477____hygCtx___hyg_9_();
v_res_3076_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3076_, 0, _res.v0);
}
return v_res_3076_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateDIte(lean_object* v_e_3087_, lean_object* v_a_3088_, lean_object* v_a_3089_, lean_object* v_a_3090_, lean_object* v_a_3091_, lean_object* v_a_3092_, lean_object* v_a_3093_, lean_object* v_a_3094_, lean_object* v_a_3095_, lean_object* v_a_3096_, lean_object* v_a_3097_){
_start:
{
lean_object* v_numArgs_3099_; lean_object* v___x_3100_; uint8_t v___x_3101_; 
v_numArgs_3099_ = l_Lean_Expr_getAppNumArgs(v_e_3087_);
v___x_3100_ = lean_unsigned_to_nat(5u);
v___x_3101_ = lean_nat_dec_lt(v_numArgs_3099_, v___x_3100_);
if (v___x_3101_ == 0)
{
lean_object* v___x_3102_; lean_object* v___x_3103_; lean_object* v___x_3104_; lean_object* v___x_3105_; lean_object* v_c_3106_; lean_object* v___y_3107_; uint8_t v___y_3108_; 
v___x_3102_ = l_Lean_instInhabitedExpr;
v___x_3103_ = lean_unsigned_to_nat(1u);
v___x_3104_ = lean_nat_sub(v_numArgs_3099_, v___x_3103_);
v___x_3105_ = lean_nat_sub(v___x_3104_, v___x_3103_);
lean_dec(v___x_3104_);
v_c_3106_ = l_Lean_Expr_getRevArg_x21(v_e_3087_, v___x_3105_);
lean_inc_ref(v_c_3106_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqTrue___redArg(v_c_3106_, v_a_3088_, v_a_3092_, v_a_3094_, v_a_3095_, v_a_3096_, v_a_3097_);
v___y_3107_ = _res.v0;
v___y_3108_ = _res.v1;
}
if (v___y_3108_ == 0)
{
uint8_t v___x_3109_; 
v___x_3109_ = lean_unbox(v___y_3107_);
if (v___x_3109_ == 0)
{
lean_object* v___y_3110_; uint8_t v___y_3111_; 
lean_inc_ref(v_c_3106_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqFalse___redArg(v_c_3106_, v_a_3088_, v_a_3092_, v_a_3094_, v_a_3095_, v_a_3096_, v_a_3097_);
v___y_3110_ = _res.v0;
v___y_3111_ = _res.v1;
}
if (v___y_3111_ == 0)
{
uint8_t v___x_3112_; 
v___x_3112_ = lean_unbox(v___y_3110_);
lean_dec(v___y_3110_);
if (v___x_3112_ == 0)
{
lean_object* v___x_3113_; uint8_t v_tag_3114_; 
lean_dec(v___y_3107_);
lean_dec_ref(v_c_3106_);
lean_dec(v_numArgs_3099_);
lean_dec_ref(v_e_3087_);
v___x_3113_ = lean_box(0);
v_tag_3114_ = 0;
struct lean_results_1 _res = {v___x_3113_, v_tag_3114_};
return _res;
}
else
{
lean_object* v___x_3115_; lean_object* v___y_3117_; uint8_t v___x_3142_; 
v___x_3115_ = l_Lean_Expr_getAppFn(v_e_3087_);
v___x_3142_ = l_Lean_Expr_isApp(v_e_3087_);
if (v___x_3142_ == 0)
{
lean_object* v___x_3143_; 
lean_dec(v_numArgs_3099_);
v___x_3143_ = ((lean_object*)(l_Lean_Meta_Grind_propagateIte___closed__2));
v___y_3117_ = v___x_3143_;
goto v___jp_3116_;
}
else
{
lean_object* v___x_3144_; 
v___x_3144_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v_numArgs_3099_, v_e_3087_);
lean_dec(v_numArgs_3099_);
v___y_3117_ = v___x_3144_;
goto v___jp_3116_;
}
v___jp_3116_:
{
lean_object* v___y_3118_; uint8_t v___y_3119_; 
lean_inc_ref(v_c_3106_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqFalseProof(v_c_3106_, v_a_3088_, v_a_3089_, v_a_3090_, v_a_3091_, v_a_3092_, v_a_3093_, v_a_3094_, v_a_3095_, v_a_3096_, v_a_3097_);
v___y_3118_ = _res.v0;
v___y_3119_ = _res.v1;
}
if (v___y_3119_ == 0)
{
lean_object* v___x_3120_; lean_object* v___x_3121_; lean_object* v___x_3122_; lean_object* v___x_3123_; lean_object* v___x_3124_; 
v___x_3120_ = lean_unsigned_to_nat(4u);
v___x_3121_ = lean_array_get_borrowed(v___x_3102_, v___y_3117_, v___x_3120_);
lean_inc(v___y_3118_);
v___x_3122_ = l_Lean_Meta_mkOfEqFalseCore(v_c_3106_, v___y_3118_);
lean_inc(v___x_3121_);
v___x_3123_ = l_Lean_Expr_app___override(v___x_3121_, v___x_3122_);
v___x_3124_ = lean_grind_preprocess(v___x_3123_, v_a_3088_, v_a_3089_, v_a_3090_, v_a_3091_, v_a_3092_, v_a_3093_, v_a_3094_, v_a_3095_, v_a_3096_, v_a_3097_);
if (lean_ptr_tag(v___x_3124_) == 0)
{
lean_object* v_a_3125_; lean_object* v_expr_3126_; lean_object* v___y_3127_; uint8_t v___y_3128_; 
v_a_3125_ = lean_ctor_get(v___x_3124_, 0);
lean_inc(v_a_3125_);
lean_dec_ref_known(v___x_3124_, 1);
v_expr_3126_ = lean_ctor_get(v_a_3125_, 0);
lean_inc_ref(v_expr_3126_);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Result_getProof(v_a_3125_, v_a_3094_, v_a_3095_, v_a_3096_, v_a_3097_);
v___y_3127_ = _res.v0;
v___y_3128_ = _res.v1;
}
if (v___y_3128_ == 0)
{
lean_object* v___x_3129_; lean_object* v___x_3130_; lean_object* v___x_3131_; lean_object* v___x_3132_; lean_object* v___x_3133_; lean_object* v___x_3134_; uint8_t v___x_3135_; lean_object* v___y_3136_; uint8_t v___y_3137_; 
v___x_3129_ = ((lean_object*)(l_Lean_Meta_Grind_propagateDIte___closed__1));
v___x_3130_ = l_Lean_Expr_constLevels_x21(v___x_3115_);
lean_dec_ref(v___x_3115_);
v___x_3131_ = l_Lean_mkConst(v___x_3129_, v___x_3130_);
v___x_3132_ = lean_unsigned_to_nat(0u);
v___x_3133_ = l_Lean_mkAppRange(v___x_3131_, v___x_3132_, v___x_3100_, v___y_3117_);
lean_inc_ref(v_expr_3126_);
v___x_3134_ = l_Lean_mkApp3(v___x_3133_, v_expr_3126_, v___y_3118_, v___y_3127_);
v___x_3135_ = lean_unbox(v___y_3107_);
lean_dec(v___y_3107_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_applyCongrFun(v_e_3087_, v_expr_3126_, v___x_3134_, v___x_3100_, v___y_3117_, v___x_3135_, v_a_3088_, v_a_3089_, v_a_3090_, v_a_3091_, v_a_3092_, v_a_3093_, v_a_3094_, v_a_3095_, v_a_3096_, v_a_3097_);
v___y_3136_ = _res.v0;
v___y_3137_ = _res.v1;
}
lean_dec_ref(v___y_3117_);
struct lean_results_1 _res = {v___y_3136_, v___y_3137_};
return _res;
}
else
{
uint8_t v_tag_3138_; 
lean_dec_ref(v_expr_3126_);
lean_dec(v___y_3118_);
lean_dec_ref(v___y_3117_);
lean_dec_ref(v___x_3115_);
lean_dec(v___y_3107_);
lean_dec_ref(v_e_3087_);
v_tag_3138_ = 1;
struct lean_results_1 _res = {v___y_3127_, v_tag_3138_};
return _res;
}
}
else
{
lean_object* v_a_3139_; uint8_t v_tag_3140_; 
lean_dec(v___y_3118_);
lean_dec_ref(v___y_3117_);
lean_dec_ref(v___x_3115_);
lean_dec(v___y_3107_);
lean_dec_ref(v_e_3087_);
v_a_3139_ = lean_ctor_get(v___x_3124_, 0);
lean_inc(v_a_3139_);
lean_dec_ref_known(v___x_3124_, 1);
v_tag_3140_ = 1;
struct lean_results_1 _res = {v_a_3139_, v_tag_3140_};
return _res;
}
}
else
{
uint8_t v_tag_3141_; 
lean_dec_ref(v___y_3117_);
lean_dec_ref(v___x_3115_);
lean_dec(v___y_3107_);
lean_dec_ref(v_c_3106_);
lean_dec_ref(v_e_3087_);
v_tag_3141_ = 1;
struct lean_results_1 _res = {v___y_3118_, v_tag_3141_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3145_; 
lean_dec(v___y_3107_);
lean_dec_ref(v_c_3106_);
lean_dec(v_numArgs_3099_);
lean_dec_ref(v_e_3087_);
v_tag_3145_ = 1;
struct lean_results_1 _res = {v___y_3110_, v_tag_3145_};
return _res;
}
}
else
{
lean_object* v___x_3146_; lean_object* v___y_3148_; uint8_t v___x_3172_; 
lean_dec(v___y_3107_);
v___x_3146_ = l_Lean_Expr_getAppFn(v_e_3087_);
v___x_3172_ = l_Lean_Expr_isApp(v_e_3087_);
if (v___x_3172_ == 0)
{
lean_object* v___x_3173_; 
lean_dec(v_numArgs_3099_);
v___x_3173_ = ((lean_object*)(l_Lean_Meta_Grind_propagateIte___closed__2));
v___y_3148_ = v___x_3173_;
goto v___jp_3147_;
}
else
{
lean_object* v___x_3174_; 
v___x_3174_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v_numArgs_3099_, v_e_3087_);
lean_dec(v_numArgs_3099_);
v___y_3148_ = v___x_3174_;
goto v___jp_3147_;
}
v___jp_3147_:
{
lean_object* v___y_3149_; uint8_t v___y_3150_; 
lean_inc_ref(v_c_3106_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqTrueProof(v_c_3106_, v_a_3088_, v_a_3089_, v_a_3090_, v_a_3091_, v_a_3092_, v_a_3093_, v_a_3094_, v_a_3095_, v_a_3096_, v_a_3097_);
v___y_3149_ = _res.v0;
v___y_3150_ = _res.v1;
}
if (v___y_3150_ == 0)
{
lean_object* v___x_3151_; lean_object* v___x_3152_; lean_object* v___x_3153_; lean_object* v___x_3154_; lean_object* v___x_3155_; 
v___x_3151_ = lean_unsigned_to_nat(3u);
v___x_3152_ = lean_array_get_borrowed(v___x_3102_, v___y_3148_, v___x_3151_);
lean_inc(v___y_3149_);
v___x_3153_ = l_Lean_Meta_mkOfEqTrueCore(v_c_3106_, v___y_3149_);
lean_inc(v___x_3152_);
v___x_3154_ = l_Lean_Expr_app___override(v___x_3152_, v___x_3153_);
v___x_3155_ = lean_grind_preprocess(v___x_3154_, v_a_3088_, v_a_3089_, v_a_3090_, v_a_3091_, v_a_3092_, v_a_3093_, v_a_3094_, v_a_3095_, v_a_3096_, v_a_3097_);
if (lean_ptr_tag(v___x_3155_) == 0)
{
lean_object* v_a_3156_; lean_object* v_expr_3157_; lean_object* v___y_3158_; uint8_t v___y_3159_; 
v_a_3156_ = lean_ctor_get(v___x_3155_, 0);
lean_inc(v_a_3156_);
lean_dec_ref_known(v___x_3155_, 1);
v_expr_3157_ = lean_ctor_get(v_a_3156_, 0);
lean_inc_ref(v_expr_3157_);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Result_getProof(v_a_3156_, v_a_3094_, v_a_3095_, v_a_3096_, v_a_3097_);
v___y_3158_ = _res.v0;
v___y_3159_ = _res.v1;
}
if (v___y_3159_ == 0)
{
lean_object* v___x_3160_; lean_object* v___x_3161_; lean_object* v___x_3162_; lean_object* v___x_3163_; lean_object* v___x_3164_; lean_object* v___x_3165_; lean_object* v___y_3166_; uint8_t v___y_3167_; 
v___x_3160_ = ((lean_object*)(l_Lean_Meta_Grind_propagateDIte___closed__3));
v___x_3161_ = l_Lean_Expr_constLevels_x21(v___x_3146_);
lean_dec_ref(v___x_3146_);
v___x_3162_ = l_Lean_mkConst(v___x_3160_, v___x_3161_);
v___x_3163_ = lean_unsigned_to_nat(0u);
v___x_3164_ = l_Lean_mkAppRange(v___x_3162_, v___x_3163_, v___x_3100_, v___y_3148_);
lean_inc_ref(v_expr_3157_);
v___x_3165_ = l_Lean_mkApp3(v___x_3164_, v_expr_3157_, v___y_3149_, v___y_3158_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_applyCongrFun(v_e_3087_, v_expr_3157_, v___x_3165_, v___x_3100_, v___y_3148_, v___x_3101_, v_a_3088_, v_a_3089_, v_a_3090_, v_a_3091_, v_a_3092_, v_a_3093_, v_a_3094_, v_a_3095_, v_a_3096_, v_a_3097_);
v___y_3166_ = _res.v0;
v___y_3167_ = _res.v1;
}
lean_dec_ref(v___y_3148_);
struct lean_results_1 _res = {v___y_3166_, v___y_3167_};
return _res;
}
else
{
uint8_t v_tag_3168_; 
lean_dec_ref(v_expr_3157_);
lean_dec(v___y_3149_);
lean_dec_ref(v___y_3148_);
lean_dec_ref(v___x_3146_);
lean_dec_ref(v_e_3087_);
v_tag_3168_ = 1;
struct lean_results_1 _res = {v___y_3158_, v_tag_3168_};
return _res;
}
}
else
{
lean_object* v_a_3169_; uint8_t v_tag_3170_; 
lean_dec(v___y_3149_);
lean_dec_ref(v___y_3148_);
lean_dec_ref(v___x_3146_);
lean_dec_ref(v_e_3087_);
v_a_3169_ = lean_ctor_get(v___x_3155_, 0);
lean_inc(v_a_3169_);
lean_dec_ref_known(v___x_3155_, 1);
v_tag_3170_ = 1;
struct lean_results_1 _res = {v_a_3169_, v_tag_3170_};
return _res;
}
}
else
{
uint8_t v_tag_3171_; 
lean_dec_ref(v___y_3148_);
lean_dec_ref(v___x_3146_);
lean_dec_ref(v_c_3106_);
lean_dec_ref(v_e_3087_);
v_tag_3171_ = 1;
struct lean_results_1 _res = {v___y_3149_, v_tag_3171_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3175_; 
lean_dec_ref(v_c_3106_);
lean_dec(v_numArgs_3099_);
lean_dec_ref(v_e_3087_);
v_tag_3175_ = 1;
struct lean_results_1 _res = {v___y_3107_, v_tag_3175_};
return _res;
}
}
else
{
lean_object* v___x_3176_; uint8_t v_tag_3177_; 
lean_dec(v_numArgs_3099_);
lean_dec_ref(v_e_3087_);
v___x_3176_ = lean_box(0);
v_tag_3177_ = 0;
struct lean_results_1 _res = {v___x_3176_, v_tag_3177_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateDIte___boxed(lean_object* v_e_3178_, lean_object* v_a_3179_, lean_object* v_a_3180_, lean_object* v_a_3181_, lean_object* v_a_3182_, lean_object* v_a_3183_, lean_object* v_a_3184_, lean_object* v_a_3185_, lean_object* v_a_3186_, lean_object* v_a_3187_, lean_object* v_a_3188_, lean_object* v_a_3189_){
_start:
{
lean_object* v_res_3190_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateDIte(v_e_3178_, v_a_3179_, v_a_3180_, v_a_3181_, v_a_3182_, v_a_3183_, v_a_3184_, v_a_3185_, v_a_3186_, v_a_3187_, v_a_3188_);
v_res_3190_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3190_, 0, _res.v0);
}
lean_dec(v_a_3188_);
lean_dec_ref(v_a_3187_);
lean_dec(v_a_3186_);
lean_dec_ref(v_a_3185_);
lean_dec(v_a_3184_);
lean_dec_ref(v_a_3183_);
lean_dec(v_a_3182_);
lean_dec_ref(v_a_3181_);
lean_dec(v_a_3180_);
lean_dec(v_a_3179_);
return v_res_3190_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateDIte___regBuiltin_Lean_Meta_Grind_propagateDIte_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_3737351488____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_3195_; lean_object* v___x_3196_; 
v___x_3195_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateDIte___regBuiltin_Lean_Meta_Grind_propagateDIte_declare__1___closed__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_3737351488____hygCtx___hyg_9_));
v___x_3196_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateDIte___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(v___x_3195_, v___x_3196_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateDIte___regBuiltin_Lean_Meta_Grind_propagateDIte_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_3737351488____hygCtx___hyg_9____boxed(lean_object* v_a_3199_){
_start:
{
lean_object* v_res_3200_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateDIte___regBuiltin_Lean_Meta_Grind_propagateDIte_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_3737351488____hygCtx___hyg_9_();
v_res_3200_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3200_, 0, _res.v0);
}
return v_res_3200_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateDecideDown___closed__9(void){
_start:
{
lean_object* v___x_3219_; lean_object* v___x_3220_; lean_object* v___x_3221_; 
v___x_3219_ = lean_box(0);
v___x_3220_ = ((lean_object*)(l_Lean_Meta_Grind_propagateDecideDown___closed__8));
v___x_3221_ = l_Lean_mkConst(v___x_3220_, v___x_3219_);
return v___x_3221_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateDecideDown___closed__12(void){
_start:
{
lean_object* v___x_3227_; lean_object* v___x_3228_; lean_object* v___x_3229_; 
v___x_3227_ = lean_box(0);
v___x_3228_ = ((lean_object*)(l_Lean_Meta_Grind_propagateDecideDown___closed__11));
v___x_3229_ = l_Lean_mkConst(v___x_3228_, v___x_3227_);
return v___x_3229_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateDecideDown(lean_object* v_e_3230_, lean_object* v_a_3231_, lean_object* v_a_3232_, lean_object* v_a_3233_, lean_object* v_a_3234_, lean_object* v_a_3235_, lean_object* v_a_3236_, lean_object* v_a_3237_, lean_object* v_a_3238_, lean_object* v_a_3239_, lean_object* v_a_3240_){
_start:
{
lean_object* v___y_3245_; uint8_t v___y_3246_; 
lean_inc_ref(v_e_3230_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getRootENode___redArg(v_e_3230_, v_a_3231_, v_a_3237_, v_a_3238_, v_a_3239_, v_a_3240_);
v___y_3245_ = _res.v0;
v___y_3246_ = _res.v1;
}
if (v___y_3246_ == 0)
{
uint8_t v_ctor_3247_; 
v_ctor_3247_ = lean_ctor_get_uint8(v___y_3245_, sizeof(void*)*12 + 2);
if (v_ctor_3247_ == 0)
{
lean_object* v___x_3248_; uint8_t v_tag_3249_; 
lean_dec(v___y_3245_);
lean_dec_ref(v_e_3230_);
v___x_3248_ = lean_box(0);
v_tag_3249_ = 0;
struct lean_results_1 _res = {v___x_3248_, v_tag_3249_};
return _res;
}
else
{
lean_object* v_self_3250_; lean_object* v___x_3251_; uint8_t v___x_3252_; 
v_self_3250_ = lean_ctor_get(v___y_3245_, 0);
lean_inc_ref(v_self_3250_);
lean_dec(v___y_3245_);
v___x_3251_ = l_Lean_Expr_cleanupAnnotations(v_e_3230_);
v___x_3252_ = l_Lean_Expr_isApp(v___x_3251_);
if (v___x_3252_ == 0)
{
lean_dec_ref(v___x_3251_);
lean_dec_ref(v_self_3250_);
lean_dec_ref(v_e_3230_);
goto v___jp_3242_;
}
else
{
lean_object* v___x_3253_; uint8_t v___x_3254_; 
v___x_3253_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3251_);
v___x_3254_ = l_Lean_Expr_isApp(v___x_3253_);
if (v___x_3254_ == 0)
{
lean_dec_ref(v___x_3253_);
lean_dec_ref(v___x_3251_);
lean_dec_ref(v_self_3250_);
lean_dec_ref(v_e_3230_);
goto v___jp_3242_;
}
else
{
lean_object* v___x_3255_; lean_object* v___x_3256_; uint8_t v___x_3257_; 
v___x_3255_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3253_);
v___x_3256_ = ((lean_object*)(l_Lean_Meta_Grind_propagateDecideDown___closed__2));
v___x_3257_ = l_Lean_Expr_isConstOf(v___x_3255_, v___x_3256_);
lean_dec_ref(v___x_3255_);
if (v___x_3257_ == 0)
{
lean_dec_ref(v___x_3253_);
lean_dec_ref(v___x_3251_);
lean_dec_ref(v_self_3250_);
lean_dec_ref(v_e_3230_);
goto v___jp_3242_;
}
else
{
lean_object* v_arg_3258_; lean_object* v_arg_3259_; lean_object* v___x_3260_; uint8_t v___x_3261_; 
v_arg_3258_ = lean_ctor_get(v___x_3251_, 1);
lean_inc_ref(v_arg_3258_);
lean_dec_ref(v___x_3251_);
v_arg_3259_ = lean_ctor_get(v___x_3253_, 1);
lean_inc_ref(v_arg_3259_);
lean_dec_ref(v___x_3253_);
v___x_3260_ = ((lean_object*)(l_Lean_Meta_Grind_propagateDecideDown___closed__4));
v___x_3261_ = l_Lean_Expr_isConstOf(v_self_3250_, v___x_3260_);
if (v___x_3261_ == 0)
{
lean_object* v___x_3262_; uint8_t v___x_3263_; 
v___x_3262_ = ((lean_object*)(l_Lean_Meta_Grind_propagateDecideDown___closed__6));
v___x_3263_ = l_Lean_Expr_isConstOf(v_self_3250_, v___x_3262_);
if (v___x_3263_ == 0)
{
lean_object* v___x_3264_; uint8_t v_tag_3265_; 
lean_dec_ref(v_arg_3259_);
lean_dec_ref(v_arg_3258_);
lean_dec_ref(v_self_3250_);
lean_dec_ref(v_e_3230_);
v___x_3264_ = lean_box(0);
v_tag_3265_ = 0;
struct lean_results_1 _res = {v___x_3264_, v_tag_3265_};
return _res;
}
else
{
lean_object* v___x_3266_; 
v___x_3266_ = lean_grind_mk_eq_proof(v_e_3230_, v_self_3250_, v_a_3231_, v_a_3232_, v_a_3233_, v_a_3234_, v_a_3235_, v_a_3236_, v_a_3237_, v_a_3238_, v_a_3239_, v_a_3240_);
if (lean_ptr_tag(v___x_3266_) == 0)
{
lean_object* v_a_3267_; lean_object* v___x_3268_; lean_object* v___x_3269_; 
v_a_3267_ = lean_ctor_get(v___x_3266_, 0);
lean_inc(v_a_3267_);
lean_dec_ref_known(v___x_3266_, 1);
v___x_3268_ = lean_obj_once(&l_Lean_Meta_Grind_propagateDecideDown___closed__9, &l_Lean_Meta_Grind_propagateDecideDown___closed__9_once, _init_l_Lean_Meta_Grind_propagateDecideDown___closed__9);
lean_inc_ref(v_arg_3259_);
v___x_3269_ = l_Lean_mkApp3(v___x_3268_, v_arg_3259_, v_arg_3258_, v_a_3267_);
return l_Lean_Meta_Grind_pushEqFalse___redArg(v_arg_3259_, v___x_3269_, v_a_3231_, v_a_3233_, v_a_3235_, v_a_3237_, v_a_3238_, v_a_3239_, v_a_3240_);
}
else
{
lean_object* v_a_3272_; uint8_t v_tag_3273_; 
lean_dec_ref(v_arg_3259_);
lean_dec_ref(v_arg_3258_);
v_a_3272_ = lean_ctor_get(v___x_3266_, 0);
lean_inc(v_a_3272_);
lean_dec_ref_known(v___x_3266_, 1);
v_tag_3273_ = 1;
struct lean_results_1 _res = {v_a_3272_, v_tag_3273_};
return _res;
}
}
}
else
{
lean_object* v___x_3274_; 
v___x_3274_ = lean_grind_mk_eq_proof(v_e_3230_, v_self_3250_, v_a_3231_, v_a_3232_, v_a_3233_, v_a_3234_, v_a_3235_, v_a_3236_, v_a_3237_, v_a_3238_, v_a_3239_, v_a_3240_);
if (lean_ptr_tag(v___x_3274_) == 0)
{
lean_object* v_a_3275_; lean_object* v___x_3276_; lean_object* v___x_3277_; 
v_a_3275_ = lean_ctor_get(v___x_3274_, 0);
lean_inc(v_a_3275_);
lean_dec_ref_known(v___x_3274_, 1);
v___x_3276_ = lean_obj_once(&l_Lean_Meta_Grind_propagateDecideDown___closed__12, &l_Lean_Meta_Grind_propagateDecideDown___closed__12_once, _init_l_Lean_Meta_Grind_propagateDecideDown___closed__12);
lean_inc_ref(v_arg_3259_);
v___x_3277_ = l_Lean_mkApp3(v___x_3276_, v_arg_3259_, v_arg_3258_, v_a_3275_);
return l_Lean_Meta_Grind_pushEqTrue___redArg(v_arg_3259_, v___x_3277_, v_a_3231_, v_a_3233_, v_a_3235_, v_a_3237_, v_a_3238_, v_a_3239_, v_a_3240_);
}
else
{
lean_object* v_a_3280_; uint8_t v_tag_3281_; 
lean_dec_ref(v_arg_3259_);
lean_dec_ref(v_arg_3258_);
v_a_3280_ = lean_ctor_get(v___x_3274_, 0);
lean_inc(v_a_3280_);
lean_dec_ref_known(v___x_3274_, 1);
v_tag_3281_ = 1;
struct lean_results_1 _res = {v_a_3280_, v_tag_3281_};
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
uint8_t v_tag_3282_; 
lean_dec_ref(v_e_3230_);
v_tag_3282_ = 1;
struct lean_results_1 _res = {v___y_3245_, v_tag_3282_};
return _res;
}
v___jp_3242_:
{
lean_object* v___x_3243_; uint8_t v_tag_3244_; 
v___x_3243_ = lean_box(0);
v_tag_3244_ = 0;
struct lean_results_1 _res = {v___x_3243_, v_tag_3244_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateDecideDown___boxed(lean_object* v_e_3283_, lean_object* v_a_3284_, lean_object* v_a_3285_, lean_object* v_a_3286_, lean_object* v_a_3287_, lean_object* v_a_3288_, lean_object* v_a_3289_, lean_object* v_a_3290_, lean_object* v_a_3291_, lean_object* v_a_3292_, lean_object* v_a_3293_, lean_object* v_a_3294_){
_start:
{
lean_object* v_res_3295_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateDecideDown(v_e_3283_, v_a_3284_, v_a_3285_, v_a_3286_, v_a_3287_, v_a_3288_, v_a_3289_, v_a_3290_, v_a_3291_, v_a_3292_, v_a_3293_);
v_res_3295_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3295_, 0, _res.v0);
}
lean_dec(v_a_3293_);
lean_dec_ref(v_a_3292_);
lean_dec(v_a_3291_);
lean_dec_ref(v_a_3290_);
lean_dec(v_a_3289_);
lean_dec_ref(v_a_3288_);
lean_dec(v_a_3287_);
lean_dec_ref(v_a_3286_);
lean_dec(v_a_3285_);
lean_dec(v_a_3284_);
return v_res_3295_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateDecideDown___regBuiltin_Lean_Meta_Grind_propagateDecideDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_1743262609____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_3297_; lean_object* v___x_3298_; 
v___x_3297_ = ((lean_object*)(l_Lean_Meta_Grind_propagateDecideDown___closed__2));
v___x_3298_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateDecideDown___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinDownwardPropagator(v___x_3297_, v___x_3298_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateDecideDown___regBuiltin_Lean_Meta_Grind_propagateDecideDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_1743262609____hygCtx___hyg_9____boxed(lean_object* v_a_3301_){
_start:
{
lean_object* v_res_3302_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateDecideDown___regBuiltin_Lean_Meta_Grind_propagateDecideDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_1743262609____hygCtx___hyg_9_();
v_res_3302_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3302_, 0, _res.v0);
}
return v_res_3302_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateDecideUp___closed__2(void){
_start:
{
lean_object* v___x_3308_; lean_object* v___x_3309_; lean_object* v___x_3310_; 
v___x_3308_ = lean_box(0);
v___x_3309_ = ((lean_object*)(l_Lean_Meta_Grind_propagateDecideUp___closed__1));
v___x_3310_ = l_Lean_mkConst(v___x_3309_, v___x_3308_);
return v___x_3310_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateDecideUp___closed__5(void){
_start:
{
lean_object* v___x_3316_; lean_object* v___x_3317_; lean_object* v___x_3318_; 
v___x_3316_ = lean_box(0);
v___x_3317_ = ((lean_object*)(l_Lean_Meta_Grind_propagateDecideUp___closed__4));
v___x_3318_ = l_Lean_mkConst(v___x_3317_, v___x_3316_);
return v___x_3318_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateDecideUp(lean_object* v_e_3319_, lean_object* v_a_3320_, lean_object* v_a_3321_, lean_object* v_a_3322_, lean_object* v_a_3323_, lean_object* v_a_3324_, lean_object* v_a_3325_, lean_object* v_a_3326_, lean_object* v_a_3327_, lean_object* v_a_3328_, lean_object* v_a_3329_){
_start:
{
lean_object* v___x_3334_; uint8_t v___x_3335_; 
v___x_3334_ = l_Lean_Expr_cleanupAnnotations(v_e_3319_);
v___x_3335_ = l_Lean_Expr_isApp(v___x_3334_);
if (v___x_3335_ == 0)
{
lean_dec_ref(v___x_3334_);
lean_dec_ref(v_e_3319_);
goto v___jp_3331_;
}
else
{
lean_object* v___x_3336_; uint8_t v___x_3337_; 
v___x_3336_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3334_);
v___x_3337_ = l_Lean_Expr_isApp(v___x_3336_);
if (v___x_3337_ == 0)
{
lean_dec_ref(v___x_3336_);
lean_dec_ref(v___x_3334_);
lean_dec_ref(v_e_3319_);
goto v___jp_3331_;
}
else
{
lean_object* v___x_3338_; lean_object* v___x_3339_; uint8_t v___x_3340_; 
v___x_3338_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3336_);
v___x_3339_ = ((lean_object*)(l_Lean_Meta_Grind_propagateDecideDown___closed__2));
v___x_3340_ = l_Lean_Expr_isConstOf(v___x_3338_, v___x_3339_);
lean_dec_ref(v___x_3338_);
if (v___x_3340_ == 0)
{
lean_dec_ref(v___x_3336_);
lean_dec_ref(v___x_3334_);
lean_dec_ref(v_e_3319_);
goto v___jp_3331_;
}
else
{
lean_object* v_arg_3341_; lean_object* v_arg_3342_; lean_object* v___y_3343_; uint8_t v___y_3344_; 
v_arg_3341_ = lean_ctor_get(v___x_3334_, 1);
lean_inc_ref(v_arg_3341_);
lean_dec_ref(v___x_3334_);
v_arg_3342_ = lean_ctor_get(v___x_3336_, 1);
lean_inc_ref_n(v_arg_3342_, 2);
lean_dec_ref(v___x_3336_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqTrue___redArg(v_arg_3342_, v_a_3320_, v_a_3324_, v_a_3326_, v_a_3327_, v_a_3328_, v_a_3329_);
v___y_3343_ = _res.v0;
v___y_3344_ = _res.v1;
}
if (v___y_3344_ == 0)
{
uint8_t v___x_3345_; 
v___x_3345_ = lean_unbox(v___y_3343_);
if (v___x_3345_ == 0)
{
lean_object* v___y_3346_; uint8_t v___y_3347_; 
lean_inc_ref(v_arg_3342_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqFalse___redArg(v_arg_3342_, v_a_3320_, v_a_3324_, v_a_3326_, v_a_3327_, v_a_3328_, v_a_3329_);
v___y_3346_ = _res.v0;
v___y_3347_ = _res.v1;
}
if (v___y_3347_ == 0)
{
uint8_t v___x_3348_; 
v___x_3348_ = lean_unbox(v___y_3346_);
lean_dec(v___y_3346_);
if (v___x_3348_ == 0)
{
lean_object* v___x_3349_; uint8_t v_tag_3350_; 
lean_dec(v___y_3343_);
lean_dec_ref(v_arg_3342_);
lean_dec_ref(v_arg_3341_);
lean_dec_ref(v_e_3319_);
v___x_3349_ = lean_box(0);
v_tag_3350_ = 0;
struct lean_results_1 _res = {v___x_3349_, v_tag_3350_};
return _res;
}
else
{
lean_object* v___y_3351_; uint8_t v___y_3352_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getBoolFalseExpr___redArg(v_a_3324_);
v___y_3351_ = _res.v0;
v___y_3352_ = _res.v1;
}
if (v___y_3352_ == 0)
{
lean_object* v___y_3353_; uint8_t v___y_3354_; 
lean_inc_ref(v_arg_3342_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqFalseProof(v_arg_3342_, v_a_3320_, v_a_3321_, v_a_3322_, v_a_3323_, v_a_3324_, v_a_3325_, v_a_3326_, v_a_3327_, v_a_3328_, v_a_3329_);
v___y_3353_ = _res.v0;
v___y_3354_ = _res.v1;
}
if (v___y_3354_ == 0)
{
lean_object* v___x_3355_; lean_object* v___x_3356_; uint8_t v___x_3357_; 
v___x_3355_ = lean_obj_once(&l_Lean_Meta_Grind_propagateDecideUp___closed__2, &l_Lean_Meta_Grind_propagateDecideUp___closed__2_once, _init_l_Lean_Meta_Grind_propagateDecideUp___closed__2);
v___x_3356_ = l_Lean_mkApp3(v___x_3355_, v_arg_3342_, v_arg_3341_, v___y_3353_);
v___x_3357_ = lean_unbox(v___y_3343_);
lean_dec(v___y_3343_);
return l_Lean_Meta_Grind_pushEqCore___redArg(v_e_3319_, v___y_3351_, v___x_3356_, v___x_3357_, v_a_3320_, v_a_3322_, v_a_3326_, v_a_3327_, v_a_3328_, v_a_3329_);
}
else
{
uint8_t v_tag_3360_; 
lean_dec(v___y_3351_);
lean_dec(v___y_3343_);
lean_dec_ref(v_arg_3342_);
lean_dec_ref(v_arg_3341_);
lean_dec_ref(v_e_3319_);
v_tag_3360_ = 1;
struct lean_results_1 _res = {v___y_3353_, v_tag_3360_};
return _res;
}
}
else
{
uint8_t v_tag_3361_; 
lean_dec(v___y_3343_);
lean_dec_ref(v_arg_3342_);
lean_dec_ref(v_arg_3341_);
lean_dec_ref(v_e_3319_);
v_tag_3361_ = 1;
struct lean_results_1 _res = {v___y_3351_, v_tag_3361_};
return _res;
}
}
}
else
{
uint8_t v_tag_3362_; 
lean_dec(v___y_3343_);
lean_dec_ref(v_arg_3342_);
lean_dec_ref(v_arg_3341_);
lean_dec_ref(v_e_3319_);
v_tag_3362_ = 1;
struct lean_results_1 _res = {v___y_3346_, v_tag_3362_};
return _res;
}
}
else
{
lean_object* v___y_3363_; uint8_t v___y_3364_; 
lean_dec(v___y_3343_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getBoolTrueExpr___redArg(v_a_3324_);
v___y_3363_ = _res.v0;
v___y_3364_ = _res.v1;
}
if (v___y_3364_ == 0)
{
lean_object* v___y_3365_; uint8_t v___y_3366_; 
lean_inc_ref(v_arg_3342_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqTrueProof(v_arg_3342_, v_a_3320_, v_a_3321_, v_a_3322_, v_a_3323_, v_a_3324_, v_a_3325_, v_a_3326_, v_a_3327_, v_a_3328_, v_a_3329_);
v___y_3365_ = _res.v0;
v___y_3366_ = _res.v1;
}
if (v___y_3366_ == 0)
{
lean_object* v___x_3367_; lean_object* v___x_3368_; uint8_t v___x_3369_; 
v___x_3367_ = lean_obj_once(&l_Lean_Meta_Grind_propagateDecideUp___closed__5, &l_Lean_Meta_Grind_propagateDecideUp___closed__5_once, _init_l_Lean_Meta_Grind_propagateDecideUp___closed__5);
v___x_3368_ = l_Lean_mkApp3(v___x_3367_, v_arg_3342_, v_arg_3341_, v___y_3365_);
v___x_3369_ = 0;
return l_Lean_Meta_Grind_pushEqCore___redArg(v_e_3319_, v___y_3363_, v___x_3368_, v___x_3369_, v_a_3320_, v_a_3322_, v_a_3326_, v_a_3327_, v_a_3328_, v_a_3329_);
}
else
{
uint8_t v_tag_3372_; 
lean_dec(v___y_3363_);
lean_dec_ref(v_arg_3342_);
lean_dec_ref(v_arg_3341_);
lean_dec_ref(v_e_3319_);
v_tag_3372_ = 1;
struct lean_results_1 _res = {v___y_3365_, v_tag_3372_};
return _res;
}
}
else
{
uint8_t v_tag_3373_; 
lean_dec_ref(v_arg_3342_);
lean_dec_ref(v_arg_3341_);
lean_dec_ref(v_e_3319_);
v_tag_3373_ = 1;
struct lean_results_1 _res = {v___y_3363_, v_tag_3373_};
return _res;
}
}
}
else
{
uint8_t v_tag_3374_; 
lean_dec_ref(v_arg_3342_);
lean_dec_ref(v_arg_3341_);
lean_dec_ref(v_e_3319_);
v_tag_3374_ = 1;
struct lean_results_1 _res = {v___y_3343_, v_tag_3374_};
return _res;
}
}
}
}
v___jp_3331_:
{
lean_object* v___x_3332_; uint8_t v_tag_3333_; 
v___x_3332_ = lean_box(0);
v_tag_3333_ = 0;
struct lean_results_1 _res = {v___x_3332_, v_tag_3333_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateDecideUp___boxed(lean_object* v_e_3375_, lean_object* v_a_3376_, lean_object* v_a_3377_, lean_object* v_a_3378_, lean_object* v_a_3379_, lean_object* v_a_3380_, lean_object* v_a_3381_, lean_object* v_a_3382_, lean_object* v_a_3383_, lean_object* v_a_3384_, lean_object* v_a_3385_, lean_object* v_a_3386_){
_start:
{
lean_object* v_res_3387_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateDecideUp(v_e_3375_, v_a_3376_, v_a_3377_, v_a_3378_, v_a_3379_, v_a_3380_, v_a_3381_, v_a_3382_, v_a_3383_, v_a_3384_, v_a_3385_);
v_res_3387_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3387_, 0, _res.v0);
}
lean_dec(v_a_3385_);
lean_dec_ref(v_a_3384_);
lean_dec(v_a_3383_);
lean_dec_ref(v_a_3382_);
lean_dec(v_a_3381_);
lean_dec_ref(v_a_3380_);
lean_dec(v_a_3379_);
lean_dec_ref(v_a_3378_);
lean_dec(v_a_3377_);
lean_dec(v_a_3376_);
return v_res_3387_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateDecideUp___regBuiltin_Lean_Meta_Grind_propagateDecideUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_1074369487____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_3389_; lean_object* v___x_3390_; 
v___x_3389_ = ((lean_object*)(l_Lean_Meta_Grind_propagateDecideDown___closed__2));
v___x_3390_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateDecideUp___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(v___x_3389_, v___x_3390_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateDecideUp___regBuiltin_Lean_Meta_Grind_propagateDecideUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_1074369487____hygCtx___hyg_9____boxed(lean_object* v_a_3393_){
_start:
{
lean_object* v_res_3394_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateDecideUp___regBuiltin_Lean_Meta_Grind_propagateDecideUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_1074369487____hygCtx___hyg_9_();
v_res_3394_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3394_, 0, _res.v0);
}
return v_res_3394_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateBoolAndUp___closed__3(void){
_start:
{
lean_object* v___x_3404_; lean_object* v___x_3405_; lean_object* v___x_3406_; 
v___x_3404_ = lean_box(0);
v___x_3405_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBoolAndUp___closed__2));
v___x_3406_ = l_Lean_mkConst(v___x_3405_, v___x_3404_);
return v___x_3406_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateBoolAndUp___closed__5(void){
_start:
{
lean_object* v___x_3412_; lean_object* v___x_3413_; lean_object* v___x_3414_; 
v___x_3412_ = lean_box(0);
v___x_3413_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBoolAndUp___closed__4));
v___x_3414_ = l_Lean_mkConst(v___x_3413_, v___x_3412_);
return v___x_3414_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateBoolAndUp___closed__7(void){
_start:
{
lean_object* v___x_3420_; lean_object* v___x_3421_; lean_object* v___x_3422_; 
v___x_3420_ = lean_box(0);
v___x_3421_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBoolAndUp___closed__6));
v___x_3422_ = l_Lean_mkConst(v___x_3421_, v___x_3420_);
return v___x_3422_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateBoolAndUp___closed__9(void){
_start:
{
lean_object* v___x_3428_; lean_object* v___x_3429_; lean_object* v___x_3430_; 
v___x_3428_ = lean_box(0);
v___x_3429_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBoolAndUp___closed__8));
v___x_3430_ = l_Lean_mkConst(v___x_3429_, v___x_3428_);
return v___x_3430_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBoolAndUp(lean_object* v_e_3431_, lean_object* v_a_3432_, lean_object* v_a_3433_, lean_object* v_a_3434_, lean_object* v_a_3435_, lean_object* v_a_3436_, lean_object* v_a_3437_, lean_object* v_a_3438_, lean_object* v_a_3439_, lean_object* v_a_3440_, lean_object* v_a_3441_){
_start:
{
lean_object* v___x_3446_; uint8_t v___x_3447_; 
v___x_3446_ = l_Lean_Expr_cleanupAnnotations(v_e_3431_);
v___x_3447_ = l_Lean_Expr_isApp(v___x_3446_);
if (v___x_3447_ == 0)
{
lean_dec_ref(v___x_3446_);
lean_dec_ref(v_e_3431_);
goto v___jp_3443_;
}
else
{
lean_object* v___x_3448_; uint8_t v___x_3449_; 
v___x_3448_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3446_);
v___x_3449_ = l_Lean_Expr_isApp(v___x_3448_);
if (v___x_3449_ == 0)
{
lean_dec_ref(v___x_3448_);
lean_dec_ref(v___x_3446_);
lean_dec_ref(v_e_3431_);
goto v___jp_3443_;
}
else
{
lean_object* v___x_3450_; lean_object* v___x_3451_; uint8_t v___x_3452_; 
v___x_3450_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3448_);
v___x_3451_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBoolAndUp___closed__1));
v___x_3452_ = l_Lean_Expr_isConstOf(v___x_3450_, v___x_3451_);
lean_dec_ref(v___x_3450_);
if (v___x_3452_ == 0)
{
lean_dec_ref(v___x_3448_);
lean_dec_ref(v___x_3446_);
lean_dec_ref(v_e_3431_);
goto v___jp_3443_;
}
else
{
lean_object* v_arg_3453_; lean_object* v_arg_3454_; lean_object* v___y_3455_; uint8_t v___y_3456_; 
v_arg_3453_ = lean_ctor_get(v___x_3446_, 1);
lean_inc_ref(v_arg_3453_);
lean_dec_ref(v___x_3446_);
v_arg_3454_ = lean_ctor_get(v___x_3448_, 1);
lean_inc_ref_n(v_arg_3454_, 2);
lean_dec_ref(v___x_3448_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqBoolTrue___redArg(v_arg_3454_, v_a_3432_, v_a_3436_, v_a_3438_, v_a_3439_, v_a_3440_, v_a_3441_);
v___y_3455_ = _res.v0;
v___y_3456_ = _res.v1;
}
if (v___y_3456_ == 0)
{
uint8_t v___x_3457_; 
v___x_3457_ = lean_unbox(v___y_3455_);
if (v___x_3457_ == 0)
{
lean_object* v___y_3458_; uint8_t v___y_3459_; 
lean_inc_ref(v_arg_3453_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqBoolTrue___redArg(v_arg_3453_, v_a_3432_, v_a_3436_, v_a_3438_, v_a_3439_, v_a_3440_, v_a_3441_);
v___y_3458_ = _res.v0;
v___y_3459_ = _res.v1;
}
if (v___y_3459_ == 0)
{
uint8_t v___x_3460_; 
v___x_3460_ = lean_unbox(v___y_3458_);
lean_dec(v___y_3458_);
if (v___x_3460_ == 0)
{
lean_object* v___y_3461_; uint8_t v___y_3462_; 
lean_dec(v___y_3455_);
lean_inc_ref(v_arg_3454_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqBoolFalse___redArg(v_arg_3454_, v_a_3432_, v_a_3436_, v_a_3438_, v_a_3439_, v_a_3440_, v_a_3441_);
v___y_3461_ = _res.v0;
v___y_3462_ = _res.v1;
}
if (v___y_3462_ == 0)
{
uint8_t v___x_3463_; 
v___x_3463_ = lean_unbox(v___y_3461_);
lean_dec(v___y_3461_);
if (v___x_3463_ == 0)
{
lean_object* v___y_3464_; uint8_t v___y_3465_; 
lean_inc_ref(v_arg_3453_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqBoolFalse___redArg(v_arg_3453_, v_a_3432_, v_a_3436_, v_a_3438_, v_a_3439_, v_a_3440_, v_a_3441_);
v___y_3464_ = _res.v0;
v___y_3465_ = _res.v1;
}
if (v___y_3465_ == 0)
{
uint8_t v___x_3466_; 
v___x_3466_ = lean_unbox(v___y_3464_);
lean_dec(v___y_3464_);
if (v___x_3466_ == 0)
{
lean_object* v___x_3467_; uint8_t v_tag_3468_; 
lean_dec_ref(v_arg_3454_);
lean_dec_ref(v_arg_3453_);
lean_dec_ref(v_e_3431_);
v___x_3467_ = lean_box(0);
v_tag_3468_ = 0;
struct lean_results_1 _res = {v___x_3467_, v_tag_3468_};
return _res;
}
else
{
lean_object* v___y_3469_; uint8_t v___y_3470_; 
lean_inc_ref(v_arg_3453_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqBoolFalseProof(v_arg_3453_, v_a_3432_, v_a_3433_, v_a_3434_, v_a_3435_, v_a_3436_, v_a_3437_, v_a_3438_, v_a_3439_, v_a_3440_, v_a_3441_);
v___y_3469_ = _res.v0;
v___y_3470_ = _res.v1;
}
if (v___y_3470_ == 0)
{
lean_object* v___x_3471_; lean_object* v___x_3472_; 
v___x_3471_ = lean_obj_once(&l_Lean_Meta_Grind_propagateBoolAndUp___closed__3, &l_Lean_Meta_Grind_propagateBoolAndUp___closed__3_once, _init_l_Lean_Meta_Grind_propagateBoolAndUp___closed__3);
v___x_3472_ = l_Lean_mkApp3(v___x_3471_, v_arg_3454_, v_arg_3453_, v___y_3469_);
return l_Lean_Meta_Grind_pushEqBoolFalse___redArg(v_e_3431_, v___x_3472_, v_a_3432_, v_a_3434_, v_a_3436_, v_a_3438_, v_a_3439_, v_a_3440_, v_a_3441_);
}
else
{
uint8_t v_tag_3475_; 
lean_dec_ref(v_arg_3454_);
lean_dec_ref(v_arg_3453_);
lean_dec_ref(v_e_3431_);
v_tag_3475_ = 1;
struct lean_results_1 _res = {v___y_3469_, v_tag_3475_};
return _res;
}
}
}
else
{
uint8_t v_tag_3476_; 
lean_dec_ref(v_arg_3454_);
lean_dec_ref(v_arg_3453_);
lean_dec_ref(v_e_3431_);
v_tag_3476_ = 1;
struct lean_results_1 _res = {v___y_3464_, v_tag_3476_};
return _res;
}
}
else
{
lean_object* v___y_3477_; uint8_t v___y_3478_; 
lean_inc_ref(v_arg_3454_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqBoolFalseProof(v_arg_3454_, v_a_3432_, v_a_3433_, v_a_3434_, v_a_3435_, v_a_3436_, v_a_3437_, v_a_3438_, v_a_3439_, v_a_3440_, v_a_3441_);
v___y_3477_ = _res.v0;
v___y_3478_ = _res.v1;
}
if (v___y_3478_ == 0)
{
lean_object* v___x_3479_; lean_object* v___x_3480_; 
v___x_3479_ = lean_obj_once(&l_Lean_Meta_Grind_propagateBoolAndUp___closed__5, &l_Lean_Meta_Grind_propagateBoolAndUp___closed__5_once, _init_l_Lean_Meta_Grind_propagateBoolAndUp___closed__5);
v___x_3480_ = l_Lean_mkApp3(v___x_3479_, v_arg_3454_, v_arg_3453_, v___y_3477_);
return l_Lean_Meta_Grind_pushEqBoolFalse___redArg(v_e_3431_, v___x_3480_, v_a_3432_, v_a_3434_, v_a_3436_, v_a_3438_, v_a_3439_, v_a_3440_, v_a_3441_);
}
else
{
uint8_t v_tag_3483_; 
lean_dec_ref(v_arg_3454_);
lean_dec_ref(v_arg_3453_);
lean_dec_ref(v_e_3431_);
v_tag_3483_ = 1;
struct lean_results_1 _res = {v___y_3477_, v_tag_3483_};
return _res;
}
}
}
else
{
uint8_t v_tag_3484_; 
lean_dec_ref(v_arg_3454_);
lean_dec_ref(v_arg_3453_);
lean_dec_ref(v_e_3431_);
v_tag_3484_ = 1;
struct lean_results_1 _res = {v___y_3461_, v_tag_3484_};
return _res;
}
}
else
{
lean_object* v___y_3485_; uint8_t v___y_3486_; 
lean_inc_ref(v_arg_3453_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqBoolTrueProof(v_arg_3453_, v_a_3432_, v_a_3433_, v_a_3434_, v_a_3435_, v_a_3436_, v_a_3437_, v_a_3438_, v_a_3439_, v_a_3440_, v_a_3441_);
v___y_3485_ = _res.v0;
v___y_3486_ = _res.v1;
}
if (v___y_3486_ == 0)
{
lean_object* v___x_3487_; lean_object* v___x_3488_; uint8_t v___x_3489_; 
v___x_3487_ = lean_obj_once(&l_Lean_Meta_Grind_propagateBoolAndUp___closed__7, &l_Lean_Meta_Grind_propagateBoolAndUp___closed__7_once, _init_l_Lean_Meta_Grind_propagateBoolAndUp___closed__7);
lean_inc_ref(v_arg_3454_);
v___x_3488_ = l_Lean_mkApp3(v___x_3487_, v_arg_3454_, v_arg_3453_, v___y_3485_);
v___x_3489_ = lean_unbox(v___y_3455_);
lean_dec(v___y_3455_);
return l_Lean_Meta_Grind_pushEqCore___redArg(v_e_3431_, v_arg_3454_, v___x_3488_, v___x_3489_, v_a_3432_, v_a_3434_, v_a_3438_, v_a_3439_, v_a_3440_, v_a_3441_);
}
else
{
uint8_t v_tag_3492_; 
lean_dec(v___y_3455_);
lean_dec_ref(v_arg_3454_);
lean_dec_ref(v_arg_3453_);
lean_dec_ref(v_e_3431_);
v_tag_3492_ = 1;
struct lean_results_1 _res = {v___y_3485_, v_tag_3492_};
return _res;
}
}
}
else
{
uint8_t v_tag_3493_; 
lean_dec(v___y_3455_);
lean_dec_ref(v_arg_3454_);
lean_dec_ref(v_arg_3453_);
lean_dec_ref(v_e_3431_);
v_tag_3493_ = 1;
struct lean_results_1 _res = {v___y_3458_, v_tag_3493_};
return _res;
}
}
else
{
lean_object* v___y_3494_; uint8_t v___y_3495_; 
lean_dec(v___y_3455_);
lean_inc_ref(v_arg_3454_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqBoolTrueProof(v_arg_3454_, v_a_3432_, v_a_3433_, v_a_3434_, v_a_3435_, v_a_3436_, v_a_3437_, v_a_3438_, v_a_3439_, v_a_3440_, v_a_3441_);
v___y_3494_ = _res.v0;
v___y_3495_ = _res.v1;
}
if (v___y_3495_ == 0)
{
lean_object* v___x_3496_; lean_object* v___x_3497_; uint8_t v___x_3498_; 
v___x_3496_ = lean_obj_once(&l_Lean_Meta_Grind_propagateBoolAndUp___closed__9, &l_Lean_Meta_Grind_propagateBoolAndUp___closed__9_once, _init_l_Lean_Meta_Grind_propagateBoolAndUp___closed__9);
lean_inc_ref(v_arg_3453_);
v___x_3497_ = l_Lean_mkApp3(v___x_3496_, v_arg_3454_, v_arg_3453_, v___y_3494_);
v___x_3498_ = 0;
return l_Lean_Meta_Grind_pushEqCore___redArg(v_e_3431_, v_arg_3453_, v___x_3497_, v___x_3498_, v_a_3432_, v_a_3434_, v_a_3438_, v_a_3439_, v_a_3440_, v_a_3441_);
}
else
{
uint8_t v_tag_3501_; 
lean_dec_ref(v_arg_3454_);
lean_dec_ref(v_arg_3453_);
lean_dec_ref(v_e_3431_);
v_tag_3501_ = 1;
struct lean_results_1 _res = {v___y_3494_, v_tag_3501_};
return _res;
}
}
}
else
{
uint8_t v_tag_3502_; 
lean_dec_ref(v_arg_3454_);
lean_dec_ref(v_arg_3453_);
lean_dec_ref(v_e_3431_);
v_tag_3502_ = 1;
struct lean_results_1 _res = {v___y_3455_, v_tag_3502_};
return _res;
}
}
}
}
v___jp_3443_:
{
lean_object* v___x_3444_; uint8_t v_tag_3445_; 
v___x_3444_ = lean_box(0);
v_tag_3445_ = 0;
struct lean_results_1 _res = {v___x_3444_, v_tag_3445_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBoolAndUp___boxed(lean_object* v_e_3503_, lean_object* v_a_3504_, lean_object* v_a_3505_, lean_object* v_a_3506_, lean_object* v_a_3507_, lean_object* v_a_3508_, lean_object* v_a_3509_, lean_object* v_a_3510_, lean_object* v_a_3511_, lean_object* v_a_3512_, lean_object* v_a_3513_, lean_object* v_a_3514_){
_start:
{
lean_object* v_res_3515_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBoolAndUp(v_e_3503_, v_a_3504_, v_a_3505_, v_a_3506_, v_a_3507_, v_a_3508_, v_a_3509_, v_a_3510_, v_a_3511_, v_a_3512_, v_a_3513_);
v_res_3515_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3515_, 0, _res.v0);
}
lean_dec(v_a_3513_);
lean_dec_ref(v_a_3512_);
lean_dec(v_a_3511_);
lean_dec_ref(v_a_3510_);
lean_dec(v_a_3509_);
lean_dec_ref(v_a_3508_);
lean_dec(v_a_3507_);
lean_dec_ref(v_a_3506_);
lean_dec(v_a_3505_);
lean_dec(v_a_3504_);
return v_res_3515_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBoolAndUp___regBuiltin_Lean_Meta_Grind_propagateBoolAndUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_3683843215____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_3517_; lean_object* v___x_3518_; 
v___x_3517_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBoolAndUp___closed__1));
v___x_3518_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateBoolAndUp___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(v___x_3517_, v___x_3518_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBoolAndUp___regBuiltin_Lean_Meta_Grind_propagateBoolAndUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_3683843215____hygCtx___hyg_9____boxed(lean_object* v_a_3521_){
_start:
{
lean_object* v_res_3522_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBoolAndUp___regBuiltin_Lean_Meta_Grind_propagateBoolAndUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_3683843215____hygCtx___hyg_9_();
v_res_3522_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3522_, 0, _res.v0);
}
return v_res_3522_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateBoolAndDown___closed__1(void){
_start:
{
lean_object* v___x_3528_; lean_object* v___x_3529_; lean_object* v___x_3530_; 
v___x_3528_ = lean_box(0);
v___x_3529_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBoolAndDown___closed__0));
v___x_3530_ = l_Lean_mkConst(v___x_3529_, v___x_3528_);
return v___x_3530_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateBoolAndDown___closed__3(void){
_start:
{
lean_object* v___x_3536_; lean_object* v___x_3537_; lean_object* v___x_3538_; 
v___x_3536_ = lean_box(0);
v___x_3537_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBoolAndDown___closed__2));
v___x_3538_ = l_Lean_mkConst(v___x_3537_, v___x_3536_);
return v___x_3538_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBoolAndDown(lean_object* v_e_3539_, lean_object* v_a_3540_, lean_object* v_a_3541_, lean_object* v_a_3542_, lean_object* v_a_3543_, lean_object* v_a_3544_, lean_object* v_a_3545_, lean_object* v_a_3546_, lean_object* v_a_3547_, lean_object* v_a_3548_, lean_object* v_a_3549_){
_start:
{
lean_object* v___y_3554_; uint8_t v___y_3555_; 
lean_inc_ref(v_e_3539_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqBoolTrue___redArg(v_e_3539_, v_a_3540_, v_a_3544_, v_a_3546_, v_a_3547_, v_a_3548_, v_a_3549_);
v___y_3554_ = _res.v0;
v___y_3555_ = _res.v1;
}
if (v___y_3555_ == 0)
{
uint8_t v___x_3556_; 
v___x_3556_ = lean_unbox(v___y_3554_);
lean_dec(v___y_3554_);
if (v___x_3556_ == 0)
{
lean_object* v___x_3557_; uint8_t v_tag_3558_; 
lean_dec_ref(v_e_3539_);
v___x_3557_ = lean_box(0);
v_tag_3558_ = 0;
struct lean_results_1 _res = {v___x_3557_, v_tag_3558_};
return _res;
}
else
{
lean_object* v___x_3559_; uint8_t v___x_3560_; 
v___x_3559_ = l_Lean_Expr_cleanupAnnotations(v_e_3539_);
v___x_3560_ = l_Lean_Expr_isApp(v___x_3559_);
if (v___x_3560_ == 0)
{
lean_dec_ref(v___x_3559_);
lean_dec_ref(v_e_3539_);
goto v___jp_3551_;
}
else
{
lean_object* v___x_3561_; uint8_t v___x_3562_; 
v___x_3561_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3559_);
v___x_3562_ = l_Lean_Expr_isApp(v___x_3561_);
if (v___x_3562_ == 0)
{
lean_dec_ref(v___x_3561_);
lean_dec_ref(v___x_3559_);
lean_dec_ref(v_e_3539_);
goto v___jp_3551_;
}
else
{
lean_object* v___x_3563_; lean_object* v___x_3564_; uint8_t v___x_3565_; 
v___x_3563_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3561_);
v___x_3564_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBoolAndUp___closed__1));
v___x_3565_ = l_Lean_Expr_isConstOf(v___x_3563_, v___x_3564_);
lean_dec_ref(v___x_3563_);
if (v___x_3565_ == 0)
{
lean_dec_ref(v___x_3561_);
lean_dec_ref(v___x_3559_);
lean_dec_ref(v_e_3539_);
goto v___jp_3551_;
}
else
{
lean_object* v_arg_3566_; lean_object* v_arg_3567_; lean_object* v___y_3568_; uint8_t v___y_3569_; 
v_arg_3566_ = lean_ctor_get(v___x_3559_, 1);
lean_inc_ref(v_arg_3566_);
lean_dec_ref(v___x_3559_);
v_arg_3567_ = lean_ctor_get(v___x_3561_, 1);
lean_inc_ref(v_arg_3567_);
lean_dec_ref(v___x_3561_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqBoolTrueProof(v_e_3539_, v_a_3540_, v_a_3541_, v_a_3542_, v_a_3543_, v_a_3544_, v_a_3545_, v_a_3546_, v_a_3547_, v_a_3548_, v_a_3549_);
v___y_3568_ = _res.v0;
v___y_3569_ = _res.v1;
}
if (v___y_3569_ == 0)
{
lean_object* v___x_3570_; lean_object* v___x_3571_; lean_object* v___y_3572_; uint8_t v___y_3573_; 
v___x_3570_ = lean_obj_once(&l_Lean_Meta_Grind_propagateBoolAndDown___closed__1, &l_Lean_Meta_Grind_propagateBoolAndDown___closed__1_once, _init_l_Lean_Meta_Grind_propagateBoolAndDown___closed__1);
lean_inc(v___y_3568_);
lean_inc_ref(v_arg_3566_);
lean_inc_ref_n(v_arg_3567_, 2);
v___x_3571_ = l_Lean_mkApp3(v___x_3570_, v_arg_3567_, v_arg_3566_, v___y_3568_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_pushEqBoolTrue___redArg(v_arg_3567_, v___x_3571_, v_a_3540_, v_a_3542_, v_a_3544_, v_a_3546_, v_a_3547_, v_a_3548_, v_a_3549_);
v___y_3572_ = _res.v0;
v___y_3573_ = _res.v1;
}
if (v___y_3573_ == 0)
{
lean_object* v___x_3574_; lean_object* v___x_3575_; 
lean_dec(v___y_3572_);
v___x_3574_ = lean_obj_once(&l_Lean_Meta_Grind_propagateBoolAndDown___closed__3, &l_Lean_Meta_Grind_propagateBoolAndDown___closed__3_once, _init_l_Lean_Meta_Grind_propagateBoolAndDown___closed__3);
lean_inc_ref(v_arg_3566_);
v___x_3575_ = l_Lean_mkApp3(v___x_3574_, v_arg_3567_, v_arg_3566_, v___y_3568_);
return l_Lean_Meta_Grind_pushEqBoolTrue___redArg(v_arg_3566_, v___x_3575_, v_a_3540_, v_a_3542_, v_a_3544_, v_a_3546_, v_a_3547_, v_a_3548_, v_a_3549_);
}
else
{
lean_dec(v___y_3568_);
lean_dec_ref(v_arg_3567_);
lean_dec_ref(v_arg_3566_);
struct lean_results_1 _res = {v___y_3572_, v___y_3573_};
return _res;
}
}
else
{
uint8_t v_tag_3578_; 
lean_dec_ref(v_arg_3567_);
lean_dec_ref(v_arg_3566_);
v_tag_3578_ = 1;
struct lean_results_1 _res = {v___y_3568_, v_tag_3578_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_3579_; 
lean_dec_ref(v_e_3539_);
v_tag_3579_ = 1;
struct lean_results_1 _res = {v___y_3554_, v_tag_3579_};
return _res;
}
v___jp_3551_:
{
lean_object* v___x_3552_; uint8_t v_tag_3553_; 
v___x_3552_ = lean_box(0);
v_tag_3553_ = 0;
struct lean_results_1 _res = {v___x_3552_, v_tag_3553_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBoolAndDown___boxed(lean_object* v_e_3580_, lean_object* v_a_3581_, lean_object* v_a_3582_, lean_object* v_a_3583_, lean_object* v_a_3584_, lean_object* v_a_3585_, lean_object* v_a_3586_, lean_object* v_a_3587_, lean_object* v_a_3588_, lean_object* v_a_3589_, lean_object* v_a_3590_, lean_object* v_a_3591_){
_start:
{
lean_object* v_res_3592_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBoolAndDown(v_e_3580_, v_a_3581_, v_a_3582_, v_a_3583_, v_a_3584_, v_a_3585_, v_a_3586_, v_a_3587_, v_a_3588_, v_a_3589_, v_a_3590_);
v_res_3592_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3592_, 0, _res.v0);
}
lean_dec(v_a_3590_);
lean_dec_ref(v_a_3589_);
lean_dec(v_a_3588_);
lean_dec_ref(v_a_3587_);
lean_dec(v_a_3586_);
lean_dec_ref(v_a_3585_);
lean_dec(v_a_3584_);
lean_dec_ref(v_a_3583_);
lean_dec(v_a_3582_);
lean_dec(v_a_3581_);
return v_res_3592_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBoolAndDown___regBuiltin_Lean_Meta_Grind_propagateBoolAndDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_2508836509____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_3594_; lean_object* v___x_3595_; 
v___x_3594_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBoolAndUp___closed__1));
v___x_3595_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateBoolAndDown___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinDownwardPropagator(v___x_3594_, v___x_3595_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBoolAndDown___regBuiltin_Lean_Meta_Grind_propagateBoolAndDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_2508836509____hygCtx___hyg_9____boxed(lean_object* v_a_3598_){
_start:
{
lean_object* v_res_3599_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBoolAndDown___regBuiltin_Lean_Meta_Grind_propagateBoolAndDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_2508836509____hygCtx___hyg_9_();
v_res_3599_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3599_, 0, _res.v0);
}
return v_res_3599_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateBoolOrUp___closed__3(void){
_start:
{
lean_object* v___x_3609_; lean_object* v___x_3610_; lean_object* v___x_3611_; 
v___x_3609_ = lean_box(0);
v___x_3610_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBoolOrUp___closed__2));
v___x_3611_ = l_Lean_mkConst(v___x_3610_, v___x_3609_);
return v___x_3611_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateBoolOrUp___closed__5(void){
_start:
{
lean_object* v___x_3617_; lean_object* v___x_3618_; lean_object* v___x_3619_; 
v___x_3617_ = lean_box(0);
v___x_3618_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBoolOrUp___closed__4));
v___x_3619_ = l_Lean_mkConst(v___x_3618_, v___x_3617_);
return v___x_3619_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateBoolOrUp___closed__7(void){
_start:
{
lean_object* v___x_3625_; lean_object* v___x_3626_; lean_object* v___x_3627_; 
v___x_3625_ = lean_box(0);
v___x_3626_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBoolOrUp___closed__6));
v___x_3627_ = l_Lean_mkConst(v___x_3626_, v___x_3625_);
return v___x_3627_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateBoolOrUp___closed__9(void){
_start:
{
lean_object* v___x_3633_; lean_object* v___x_3634_; lean_object* v___x_3635_; 
v___x_3633_ = lean_box(0);
v___x_3634_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBoolOrUp___closed__8));
v___x_3635_ = l_Lean_mkConst(v___x_3634_, v___x_3633_);
return v___x_3635_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBoolOrUp(lean_object* v_e_3636_, lean_object* v_a_3637_, lean_object* v_a_3638_, lean_object* v_a_3639_, lean_object* v_a_3640_, lean_object* v_a_3641_, lean_object* v_a_3642_, lean_object* v_a_3643_, lean_object* v_a_3644_, lean_object* v_a_3645_, lean_object* v_a_3646_){
_start:
{
lean_object* v___x_3651_; uint8_t v___x_3652_; 
v___x_3651_ = l_Lean_Expr_cleanupAnnotations(v_e_3636_);
v___x_3652_ = l_Lean_Expr_isApp(v___x_3651_);
if (v___x_3652_ == 0)
{
lean_dec_ref(v___x_3651_);
lean_dec_ref(v_e_3636_);
goto v___jp_3648_;
}
else
{
lean_object* v___x_3653_; uint8_t v___x_3654_; 
v___x_3653_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3651_);
v___x_3654_ = l_Lean_Expr_isApp(v___x_3653_);
if (v___x_3654_ == 0)
{
lean_dec_ref(v___x_3653_);
lean_dec_ref(v___x_3651_);
lean_dec_ref(v_e_3636_);
goto v___jp_3648_;
}
else
{
lean_object* v___x_3655_; lean_object* v___x_3656_; uint8_t v___x_3657_; 
v___x_3655_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3653_);
v___x_3656_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBoolOrUp___closed__1));
v___x_3657_ = l_Lean_Expr_isConstOf(v___x_3655_, v___x_3656_);
lean_dec_ref(v___x_3655_);
if (v___x_3657_ == 0)
{
lean_dec_ref(v___x_3653_);
lean_dec_ref(v___x_3651_);
lean_dec_ref(v_e_3636_);
goto v___jp_3648_;
}
else
{
lean_object* v_arg_3658_; lean_object* v_arg_3659_; lean_object* v___y_3660_; uint8_t v___y_3661_; 
v_arg_3658_ = lean_ctor_get(v___x_3651_, 1);
lean_inc_ref(v_arg_3658_);
lean_dec_ref(v___x_3651_);
v_arg_3659_ = lean_ctor_get(v___x_3653_, 1);
lean_inc_ref_n(v_arg_3659_, 2);
lean_dec_ref(v___x_3653_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqBoolFalse___redArg(v_arg_3659_, v_a_3637_, v_a_3641_, v_a_3643_, v_a_3644_, v_a_3645_, v_a_3646_);
v___y_3660_ = _res.v0;
v___y_3661_ = _res.v1;
}
if (v___y_3661_ == 0)
{
uint8_t v___x_3662_; 
v___x_3662_ = lean_unbox(v___y_3660_);
if (v___x_3662_ == 0)
{
lean_object* v___y_3663_; uint8_t v___y_3664_; 
lean_inc_ref(v_arg_3658_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqBoolFalse___redArg(v_arg_3658_, v_a_3637_, v_a_3641_, v_a_3643_, v_a_3644_, v_a_3645_, v_a_3646_);
v___y_3663_ = _res.v0;
v___y_3664_ = _res.v1;
}
if (v___y_3664_ == 0)
{
uint8_t v___x_3665_; 
v___x_3665_ = lean_unbox(v___y_3663_);
lean_dec(v___y_3663_);
if (v___x_3665_ == 0)
{
lean_object* v___y_3666_; uint8_t v___y_3667_; 
lean_dec(v___y_3660_);
lean_inc_ref(v_arg_3659_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqBoolTrue___redArg(v_arg_3659_, v_a_3637_, v_a_3641_, v_a_3643_, v_a_3644_, v_a_3645_, v_a_3646_);
v___y_3666_ = _res.v0;
v___y_3667_ = _res.v1;
}
if (v___y_3667_ == 0)
{
uint8_t v___x_3668_; 
v___x_3668_ = lean_unbox(v___y_3666_);
lean_dec(v___y_3666_);
if (v___x_3668_ == 0)
{
lean_object* v___y_3669_; uint8_t v___y_3670_; 
lean_inc_ref(v_arg_3658_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqBoolTrue___redArg(v_arg_3658_, v_a_3637_, v_a_3641_, v_a_3643_, v_a_3644_, v_a_3645_, v_a_3646_);
v___y_3669_ = _res.v0;
v___y_3670_ = _res.v1;
}
if (v___y_3670_ == 0)
{
uint8_t v___x_3671_; 
v___x_3671_ = lean_unbox(v___y_3669_);
lean_dec(v___y_3669_);
if (v___x_3671_ == 0)
{
lean_object* v___x_3672_; uint8_t v_tag_3673_; 
lean_dec_ref(v_arg_3659_);
lean_dec_ref(v_arg_3658_);
lean_dec_ref(v_e_3636_);
v___x_3672_ = lean_box(0);
v_tag_3673_ = 0;
struct lean_results_1 _res = {v___x_3672_, v_tag_3673_};
return _res;
}
else
{
lean_object* v___y_3674_; uint8_t v___y_3675_; 
lean_inc_ref(v_arg_3658_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqBoolTrueProof(v_arg_3658_, v_a_3637_, v_a_3638_, v_a_3639_, v_a_3640_, v_a_3641_, v_a_3642_, v_a_3643_, v_a_3644_, v_a_3645_, v_a_3646_);
v___y_3674_ = _res.v0;
v___y_3675_ = _res.v1;
}
if (v___y_3675_ == 0)
{
lean_object* v___x_3676_; lean_object* v___x_3677_; 
v___x_3676_ = lean_obj_once(&l_Lean_Meta_Grind_propagateBoolOrUp___closed__3, &l_Lean_Meta_Grind_propagateBoolOrUp___closed__3_once, _init_l_Lean_Meta_Grind_propagateBoolOrUp___closed__3);
v___x_3677_ = l_Lean_mkApp3(v___x_3676_, v_arg_3659_, v_arg_3658_, v___y_3674_);
return l_Lean_Meta_Grind_pushEqBoolTrue___redArg(v_e_3636_, v___x_3677_, v_a_3637_, v_a_3639_, v_a_3641_, v_a_3643_, v_a_3644_, v_a_3645_, v_a_3646_);
}
else
{
uint8_t v_tag_3680_; 
lean_dec_ref(v_arg_3659_);
lean_dec_ref(v_arg_3658_);
lean_dec_ref(v_e_3636_);
v_tag_3680_ = 1;
struct lean_results_1 _res = {v___y_3674_, v_tag_3680_};
return _res;
}
}
}
else
{
uint8_t v_tag_3681_; 
lean_dec_ref(v_arg_3659_);
lean_dec_ref(v_arg_3658_);
lean_dec_ref(v_e_3636_);
v_tag_3681_ = 1;
struct lean_results_1 _res = {v___y_3669_, v_tag_3681_};
return _res;
}
}
else
{
lean_object* v___y_3682_; uint8_t v___y_3683_; 
lean_inc_ref(v_arg_3659_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqBoolTrueProof(v_arg_3659_, v_a_3637_, v_a_3638_, v_a_3639_, v_a_3640_, v_a_3641_, v_a_3642_, v_a_3643_, v_a_3644_, v_a_3645_, v_a_3646_);
v___y_3682_ = _res.v0;
v___y_3683_ = _res.v1;
}
if (v___y_3683_ == 0)
{
lean_object* v___x_3684_; lean_object* v___x_3685_; 
v___x_3684_ = lean_obj_once(&l_Lean_Meta_Grind_propagateBoolOrUp___closed__5, &l_Lean_Meta_Grind_propagateBoolOrUp___closed__5_once, _init_l_Lean_Meta_Grind_propagateBoolOrUp___closed__5);
v___x_3685_ = l_Lean_mkApp3(v___x_3684_, v_arg_3659_, v_arg_3658_, v___y_3682_);
return l_Lean_Meta_Grind_pushEqBoolTrue___redArg(v_e_3636_, v___x_3685_, v_a_3637_, v_a_3639_, v_a_3641_, v_a_3643_, v_a_3644_, v_a_3645_, v_a_3646_);
}
else
{
uint8_t v_tag_3688_; 
lean_dec_ref(v_arg_3659_);
lean_dec_ref(v_arg_3658_);
lean_dec_ref(v_e_3636_);
v_tag_3688_ = 1;
struct lean_results_1 _res = {v___y_3682_, v_tag_3688_};
return _res;
}
}
}
else
{
uint8_t v_tag_3689_; 
lean_dec_ref(v_arg_3659_);
lean_dec_ref(v_arg_3658_);
lean_dec_ref(v_e_3636_);
v_tag_3689_ = 1;
struct lean_results_1 _res = {v___y_3666_, v_tag_3689_};
return _res;
}
}
else
{
lean_object* v___y_3690_; uint8_t v___y_3691_; 
lean_inc_ref(v_arg_3658_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqBoolFalseProof(v_arg_3658_, v_a_3637_, v_a_3638_, v_a_3639_, v_a_3640_, v_a_3641_, v_a_3642_, v_a_3643_, v_a_3644_, v_a_3645_, v_a_3646_);
v___y_3690_ = _res.v0;
v___y_3691_ = _res.v1;
}
if (v___y_3691_ == 0)
{
lean_object* v___x_3692_; lean_object* v___x_3693_; uint8_t v___x_3694_; 
v___x_3692_ = lean_obj_once(&l_Lean_Meta_Grind_propagateBoolOrUp___closed__7, &l_Lean_Meta_Grind_propagateBoolOrUp___closed__7_once, _init_l_Lean_Meta_Grind_propagateBoolOrUp___closed__7);
lean_inc_ref(v_arg_3659_);
v___x_3693_ = l_Lean_mkApp3(v___x_3692_, v_arg_3659_, v_arg_3658_, v___y_3690_);
v___x_3694_ = lean_unbox(v___y_3660_);
lean_dec(v___y_3660_);
return l_Lean_Meta_Grind_pushEqCore___redArg(v_e_3636_, v_arg_3659_, v___x_3693_, v___x_3694_, v_a_3637_, v_a_3639_, v_a_3643_, v_a_3644_, v_a_3645_, v_a_3646_);
}
else
{
uint8_t v_tag_3697_; 
lean_dec(v___y_3660_);
lean_dec_ref(v_arg_3659_);
lean_dec_ref(v_arg_3658_);
lean_dec_ref(v_e_3636_);
v_tag_3697_ = 1;
struct lean_results_1 _res = {v___y_3690_, v_tag_3697_};
return _res;
}
}
}
else
{
uint8_t v_tag_3698_; 
lean_dec(v___y_3660_);
lean_dec_ref(v_arg_3659_);
lean_dec_ref(v_arg_3658_);
lean_dec_ref(v_e_3636_);
v_tag_3698_ = 1;
struct lean_results_1 _res = {v___y_3663_, v_tag_3698_};
return _res;
}
}
else
{
lean_object* v___y_3699_; uint8_t v___y_3700_; 
lean_dec(v___y_3660_);
lean_inc_ref(v_arg_3659_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqBoolFalseProof(v_arg_3659_, v_a_3637_, v_a_3638_, v_a_3639_, v_a_3640_, v_a_3641_, v_a_3642_, v_a_3643_, v_a_3644_, v_a_3645_, v_a_3646_);
v___y_3699_ = _res.v0;
v___y_3700_ = _res.v1;
}
if (v___y_3700_ == 0)
{
lean_object* v___x_3701_; lean_object* v___x_3702_; uint8_t v___x_3703_; 
v___x_3701_ = lean_obj_once(&l_Lean_Meta_Grind_propagateBoolOrUp___closed__9, &l_Lean_Meta_Grind_propagateBoolOrUp___closed__9_once, _init_l_Lean_Meta_Grind_propagateBoolOrUp___closed__9);
lean_inc_ref(v_arg_3658_);
v___x_3702_ = l_Lean_mkApp3(v___x_3701_, v_arg_3659_, v_arg_3658_, v___y_3699_);
v___x_3703_ = 0;
return l_Lean_Meta_Grind_pushEqCore___redArg(v_e_3636_, v_arg_3658_, v___x_3702_, v___x_3703_, v_a_3637_, v_a_3639_, v_a_3643_, v_a_3644_, v_a_3645_, v_a_3646_);
}
else
{
uint8_t v_tag_3706_; 
lean_dec_ref(v_arg_3659_);
lean_dec_ref(v_arg_3658_);
lean_dec_ref(v_e_3636_);
v_tag_3706_ = 1;
struct lean_results_1 _res = {v___y_3699_, v_tag_3706_};
return _res;
}
}
}
else
{
uint8_t v_tag_3707_; 
lean_dec_ref(v_arg_3659_);
lean_dec_ref(v_arg_3658_);
lean_dec_ref(v_e_3636_);
v_tag_3707_ = 1;
struct lean_results_1 _res = {v___y_3660_, v_tag_3707_};
return _res;
}
}
}
}
v___jp_3648_:
{
lean_object* v___x_3649_; uint8_t v_tag_3650_; 
v___x_3649_ = lean_box(0);
v_tag_3650_ = 0;
struct lean_results_1 _res = {v___x_3649_, v_tag_3650_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBoolOrUp___boxed(lean_object* v_e_3708_, lean_object* v_a_3709_, lean_object* v_a_3710_, lean_object* v_a_3711_, lean_object* v_a_3712_, lean_object* v_a_3713_, lean_object* v_a_3714_, lean_object* v_a_3715_, lean_object* v_a_3716_, lean_object* v_a_3717_, lean_object* v_a_3718_, lean_object* v_a_3719_){
_start:
{
lean_object* v_res_3720_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBoolOrUp(v_e_3708_, v_a_3709_, v_a_3710_, v_a_3711_, v_a_3712_, v_a_3713_, v_a_3714_, v_a_3715_, v_a_3716_, v_a_3717_, v_a_3718_);
v_res_3720_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3720_, 0, _res.v0);
}
lean_dec(v_a_3718_);
lean_dec_ref(v_a_3717_);
lean_dec(v_a_3716_);
lean_dec_ref(v_a_3715_);
lean_dec(v_a_3714_);
lean_dec_ref(v_a_3713_);
lean_dec(v_a_3712_);
lean_dec_ref(v_a_3711_);
lean_dec(v_a_3710_);
lean_dec(v_a_3709_);
return v_res_3720_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBoolOrUp___regBuiltin_Lean_Meta_Grind_propagateBoolOrUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_428936191____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_3722_; lean_object* v___x_3723_; 
v___x_3722_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBoolOrUp___closed__1));
v___x_3723_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateBoolOrUp___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(v___x_3722_, v___x_3723_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBoolOrUp___regBuiltin_Lean_Meta_Grind_propagateBoolOrUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_428936191____hygCtx___hyg_9____boxed(lean_object* v_a_3726_){
_start:
{
lean_object* v_res_3727_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBoolOrUp___regBuiltin_Lean_Meta_Grind_propagateBoolOrUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_428936191____hygCtx___hyg_9_();
v_res_3727_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3727_, 0, _res.v0);
}
return v_res_3727_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateBoolOrDown___closed__1(void){
_start:
{
lean_object* v___x_3733_; lean_object* v___x_3734_; lean_object* v___x_3735_; 
v___x_3733_ = lean_box(0);
v___x_3734_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBoolOrDown___closed__0));
v___x_3735_ = l_Lean_mkConst(v___x_3734_, v___x_3733_);
return v___x_3735_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateBoolOrDown___closed__3(void){
_start:
{
lean_object* v___x_3741_; lean_object* v___x_3742_; lean_object* v___x_3743_; 
v___x_3741_ = lean_box(0);
v___x_3742_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBoolOrDown___closed__2));
v___x_3743_ = l_Lean_mkConst(v___x_3742_, v___x_3741_);
return v___x_3743_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBoolOrDown(lean_object* v_e_3744_, lean_object* v_a_3745_, lean_object* v_a_3746_, lean_object* v_a_3747_, lean_object* v_a_3748_, lean_object* v_a_3749_, lean_object* v_a_3750_, lean_object* v_a_3751_, lean_object* v_a_3752_, lean_object* v_a_3753_, lean_object* v_a_3754_){
_start:
{
lean_object* v___y_3759_; uint8_t v___y_3760_; 
lean_inc_ref(v_e_3744_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqBoolFalse___redArg(v_e_3744_, v_a_3745_, v_a_3749_, v_a_3751_, v_a_3752_, v_a_3753_, v_a_3754_);
v___y_3759_ = _res.v0;
v___y_3760_ = _res.v1;
}
if (v___y_3760_ == 0)
{
uint8_t v___x_3761_; 
v___x_3761_ = lean_unbox(v___y_3759_);
lean_dec(v___y_3759_);
if (v___x_3761_ == 0)
{
lean_object* v___x_3762_; uint8_t v_tag_3763_; 
lean_dec_ref(v_e_3744_);
v___x_3762_ = lean_box(0);
v_tag_3763_ = 0;
struct lean_results_1 _res = {v___x_3762_, v_tag_3763_};
return _res;
}
else
{
lean_object* v___x_3764_; uint8_t v___x_3765_; 
v___x_3764_ = l_Lean_Expr_cleanupAnnotations(v_e_3744_);
v___x_3765_ = l_Lean_Expr_isApp(v___x_3764_);
if (v___x_3765_ == 0)
{
lean_dec_ref(v___x_3764_);
lean_dec_ref(v_e_3744_);
goto v___jp_3756_;
}
else
{
lean_object* v___x_3766_; uint8_t v___x_3767_; 
v___x_3766_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3764_);
v___x_3767_ = l_Lean_Expr_isApp(v___x_3766_);
if (v___x_3767_ == 0)
{
lean_dec_ref(v___x_3766_);
lean_dec_ref(v___x_3764_);
lean_dec_ref(v_e_3744_);
goto v___jp_3756_;
}
else
{
lean_object* v___x_3768_; lean_object* v___x_3769_; uint8_t v___x_3770_; 
v___x_3768_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3766_);
v___x_3769_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBoolOrUp___closed__1));
v___x_3770_ = l_Lean_Expr_isConstOf(v___x_3768_, v___x_3769_);
lean_dec_ref(v___x_3768_);
if (v___x_3770_ == 0)
{
lean_dec_ref(v___x_3766_);
lean_dec_ref(v___x_3764_);
lean_dec_ref(v_e_3744_);
goto v___jp_3756_;
}
else
{
lean_object* v_arg_3771_; lean_object* v_arg_3772_; lean_object* v___y_3773_; uint8_t v___y_3774_; 
v_arg_3771_ = lean_ctor_get(v___x_3764_, 1);
lean_inc_ref(v_arg_3771_);
lean_dec_ref(v___x_3764_);
v_arg_3772_ = lean_ctor_get(v___x_3766_, 1);
lean_inc_ref(v_arg_3772_);
lean_dec_ref(v___x_3766_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqBoolFalseProof(v_e_3744_, v_a_3745_, v_a_3746_, v_a_3747_, v_a_3748_, v_a_3749_, v_a_3750_, v_a_3751_, v_a_3752_, v_a_3753_, v_a_3754_);
v___y_3773_ = _res.v0;
v___y_3774_ = _res.v1;
}
if (v___y_3774_ == 0)
{
lean_object* v___x_3775_; lean_object* v___x_3776_; lean_object* v___y_3777_; uint8_t v___y_3778_; 
v___x_3775_ = lean_obj_once(&l_Lean_Meta_Grind_propagateBoolOrDown___closed__1, &l_Lean_Meta_Grind_propagateBoolOrDown___closed__1_once, _init_l_Lean_Meta_Grind_propagateBoolOrDown___closed__1);
lean_inc(v___y_3773_);
lean_inc_ref(v_arg_3771_);
lean_inc_ref_n(v_arg_3772_, 2);
v___x_3776_ = l_Lean_mkApp3(v___x_3775_, v_arg_3772_, v_arg_3771_, v___y_3773_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_pushEqBoolFalse___redArg(v_arg_3772_, v___x_3776_, v_a_3745_, v_a_3747_, v_a_3749_, v_a_3751_, v_a_3752_, v_a_3753_, v_a_3754_);
v___y_3777_ = _res.v0;
v___y_3778_ = _res.v1;
}
if (v___y_3778_ == 0)
{
lean_object* v___x_3779_; lean_object* v___x_3780_; 
lean_dec(v___y_3777_);
v___x_3779_ = lean_obj_once(&l_Lean_Meta_Grind_propagateBoolOrDown___closed__3, &l_Lean_Meta_Grind_propagateBoolOrDown___closed__3_once, _init_l_Lean_Meta_Grind_propagateBoolOrDown___closed__3);
lean_inc_ref(v_arg_3771_);
v___x_3780_ = l_Lean_mkApp3(v___x_3779_, v_arg_3772_, v_arg_3771_, v___y_3773_);
return l_Lean_Meta_Grind_pushEqBoolFalse___redArg(v_arg_3771_, v___x_3780_, v_a_3745_, v_a_3747_, v_a_3749_, v_a_3751_, v_a_3752_, v_a_3753_, v_a_3754_);
}
else
{
lean_dec(v___y_3773_);
lean_dec_ref(v_arg_3772_);
lean_dec_ref(v_arg_3771_);
struct lean_results_1 _res = {v___y_3777_, v___y_3778_};
return _res;
}
}
else
{
uint8_t v_tag_3783_; 
lean_dec_ref(v_arg_3772_);
lean_dec_ref(v_arg_3771_);
v_tag_3783_ = 1;
struct lean_results_1 _res = {v___y_3773_, v_tag_3783_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_3784_; 
lean_dec_ref(v_e_3744_);
v_tag_3784_ = 1;
struct lean_results_1 _res = {v___y_3759_, v_tag_3784_};
return _res;
}
v___jp_3756_:
{
lean_object* v___x_3757_; uint8_t v_tag_3758_; 
v___x_3757_ = lean_box(0);
v_tag_3758_ = 0;
struct lean_results_1 _res = {v___x_3757_, v_tag_3758_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBoolOrDown___boxed(lean_object* v_e_3785_, lean_object* v_a_3786_, lean_object* v_a_3787_, lean_object* v_a_3788_, lean_object* v_a_3789_, lean_object* v_a_3790_, lean_object* v_a_3791_, lean_object* v_a_3792_, lean_object* v_a_3793_, lean_object* v_a_3794_, lean_object* v_a_3795_, lean_object* v_a_3796_){
_start:
{
lean_object* v_res_3797_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBoolOrDown(v_e_3785_, v_a_3786_, v_a_3787_, v_a_3788_, v_a_3789_, v_a_3790_, v_a_3791_, v_a_3792_, v_a_3793_, v_a_3794_, v_a_3795_);
v_res_3797_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3797_, 0, _res.v0);
}
lean_dec(v_a_3795_);
lean_dec_ref(v_a_3794_);
lean_dec(v_a_3793_);
lean_dec_ref(v_a_3792_);
lean_dec(v_a_3791_);
lean_dec_ref(v_a_3790_);
lean_dec(v_a_3789_);
lean_dec_ref(v_a_3788_);
lean_dec(v_a_3787_);
lean_dec(v_a_3786_);
return v_res_3797_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBoolOrDown___regBuiltin_Lean_Meta_Grind_propagateBoolOrDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_201731281____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_3799_; lean_object* v___x_3800_; 
v___x_3799_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBoolOrUp___closed__1));
v___x_3800_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateBoolOrDown___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinDownwardPropagator(v___x_3799_, v___x_3800_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBoolOrDown___regBuiltin_Lean_Meta_Grind_propagateBoolOrDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_201731281____hygCtx___hyg_9____boxed(lean_object* v_a_3803_){
_start:
{
lean_object* v_res_3804_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBoolOrDown___regBuiltin_Lean_Meta_Grind_propagateBoolOrDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_201731281____hygCtx___hyg_9_();
v_res_3804_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3804_, 0, _res.v0);
}
return v_res_3804_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateBoolNotUp___closed__3(void){
_start:
{
lean_object* v___x_3814_; lean_object* v___x_3815_; lean_object* v___x_3816_; 
v___x_3814_ = lean_box(0);
v___x_3815_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBoolNotUp___closed__2));
v___x_3816_ = l_Lean_mkConst(v___x_3815_, v___x_3814_);
return v___x_3816_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateBoolNotUp___closed__5(void){
_start:
{
lean_object* v___x_3822_; lean_object* v___x_3823_; lean_object* v___x_3824_; 
v___x_3822_ = lean_box(0);
v___x_3823_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBoolNotUp___closed__4));
v___x_3824_ = l_Lean_mkConst(v___x_3823_, v___x_3822_);
return v___x_3824_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateBoolNotUp___closed__7(void){
_start:
{
lean_object* v___x_3830_; lean_object* v___x_3831_; lean_object* v___x_3832_; 
v___x_3830_ = lean_box(0);
v___x_3831_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBoolNotUp___closed__6));
v___x_3832_ = l_Lean_mkConst(v___x_3831_, v___x_3830_);
return v___x_3832_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBoolNotUp(lean_object* v_e_3833_, lean_object* v_a_3834_, lean_object* v_a_3835_, lean_object* v_a_3836_, lean_object* v_a_3837_, lean_object* v_a_3838_, lean_object* v_a_3839_, lean_object* v_a_3840_, lean_object* v_a_3841_, lean_object* v_a_3842_, lean_object* v_a_3843_){
_start:
{
lean_object* v___x_3848_; uint8_t v___x_3849_; 
v___x_3848_ = l_Lean_Expr_cleanupAnnotations(v_e_3833_);
v___x_3849_ = l_Lean_Expr_isApp(v___x_3848_);
if (v___x_3849_ == 0)
{
lean_dec_ref(v___x_3848_);
lean_dec_ref(v_e_3833_);
goto v___jp_3845_;
}
else
{
lean_object* v___x_3850_; lean_object* v___x_3851_; uint8_t v___x_3852_; 
v___x_3850_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3848_);
v___x_3851_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBoolNotUp___closed__1));
v___x_3852_ = l_Lean_Expr_isConstOf(v___x_3850_, v___x_3851_);
lean_dec_ref(v___x_3850_);
if (v___x_3852_ == 0)
{
lean_dec_ref(v___x_3848_);
lean_dec_ref(v_e_3833_);
goto v___jp_3845_;
}
else
{
lean_object* v_arg_3853_; lean_object* v___y_3854_; uint8_t v___y_3855_; 
v_arg_3853_ = lean_ctor_get(v___x_3848_, 1);
lean_inc_ref_n(v_arg_3853_, 2);
lean_dec_ref(v___x_3848_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqBoolFalse___redArg(v_arg_3853_, v_a_3834_, v_a_3838_, v_a_3840_, v_a_3841_, v_a_3842_, v_a_3843_);
v___y_3854_ = _res.v0;
v___y_3855_ = _res.v1;
}
if (v___y_3855_ == 0)
{
uint8_t v___x_3856_; 
v___x_3856_ = lean_unbox(v___y_3854_);
lean_dec(v___y_3854_);
if (v___x_3856_ == 0)
{
lean_object* v___y_3857_; uint8_t v___y_3858_; 
lean_inc_ref(v_arg_3853_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqBoolTrue___redArg(v_arg_3853_, v_a_3834_, v_a_3838_, v_a_3840_, v_a_3841_, v_a_3842_, v_a_3843_);
v___y_3857_ = _res.v0;
v___y_3858_ = _res.v1;
}
if (v___y_3858_ == 0)
{
uint8_t v___x_3859_; 
v___x_3859_ = lean_unbox(v___y_3857_);
lean_dec(v___y_3857_);
if (v___x_3859_ == 0)
{
lean_object* v___y_3860_; uint8_t v___y_3861_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqv___redArg(v_e_3833_, v_arg_3853_, v_a_3834_);
v___y_3860_ = _res.v0;
v___y_3861_ = _res.v1;
}
if (v___y_3861_ == 0)
{
uint8_t v___x_3862_; 
v___x_3862_ = lean_unbox(v___y_3860_);
lean_dec(v___y_3860_);
if (v___x_3862_ == 0)
{
lean_object* v___x_3863_; uint8_t v_tag_3864_; 
lean_dec_ref(v_arg_3853_);
lean_dec_ref(v_e_3833_);
v___x_3863_ = lean_box(0);
v_tag_3864_ = 0;
struct lean_results_1 _res = {v___x_3863_, v_tag_3864_};
return _res;
}
else
{
lean_object* v___x_3865_; 
lean_inc_ref(v_arg_3853_);
v___x_3865_ = lean_grind_mk_eq_proof(v_e_3833_, v_arg_3853_, v_a_3834_, v_a_3835_, v_a_3836_, v_a_3837_, v_a_3838_, v_a_3839_, v_a_3840_, v_a_3841_, v_a_3842_, v_a_3843_);
if (lean_ptr_tag(v___x_3865_) == 0)
{
lean_object* v_a_3866_; lean_object* v___x_3867_; lean_object* v___x_3868_; 
v_a_3866_ = lean_ctor_get(v___x_3865_, 0);
lean_inc(v_a_3866_);
lean_dec_ref_known(v___x_3865_, 1);
v___x_3867_ = lean_obj_once(&l_Lean_Meta_Grind_propagateBoolNotUp___closed__3, &l_Lean_Meta_Grind_propagateBoolNotUp___closed__3_once, _init_l_Lean_Meta_Grind_propagateBoolNotUp___closed__3);
v___x_3868_ = l_Lean_mkAppB(v___x_3867_, v_arg_3853_, v_a_3866_);
return l_Lean_Meta_Grind_closeGoal(v___x_3868_, v_a_3834_, v_a_3835_, v_a_3836_, v_a_3837_, v_a_3838_, v_a_3839_, v_a_3840_, v_a_3841_, v_a_3842_, v_a_3843_);
}
else
{
lean_object* v_a_3871_; uint8_t v_tag_3872_; 
lean_dec_ref(v_arg_3853_);
v_a_3871_ = lean_ctor_get(v___x_3865_, 0);
lean_inc(v_a_3871_);
lean_dec_ref_known(v___x_3865_, 1);
v_tag_3872_ = 1;
struct lean_results_1 _res = {v_a_3871_, v_tag_3872_};
return _res;
}
}
}
else
{
uint8_t v_tag_3873_; 
lean_dec_ref(v_arg_3853_);
lean_dec_ref(v_e_3833_);
v_tag_3873_ = 1;
struct lean_results_1 _res = {v___y_3860_, v_tag_3873_};
return _res;
}
}
else
{
lean_object* v___y_3874_; uint8_t v___y_3875_; 
lean_inc_ref(v_arg_3853_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqBoolTrueProof(v_arg_3853_, v_a_3834_, v_a_3835_, v_a_3836_, v_a_3837_, v_a_3838_, v_a_3839_, v_a_3840_, v_a_3841_, v_a_3842_, v_a_3843_);
v___y_3874_ = _res.v0;
v___y_3875_ = _res.v1;
}
if (v___y_3875_ == 0)
{
lean_object* v___x_3876_; lean_object* v___x_3877_; 
v___x_3876_ = lean_obj_once(&l_Lean_Meta_Grind_propagateBoolNotUp___closed__5, &l_Lean_Meta_Grind_propagateBoolNotUp___closed__5_once, _init_l_Lean_Meta_Grind_propagateBoolNotUp___closed__5);
v___x_3877_ = l_Lean_mkAppB(v___x_3876_, v_arg_3853_, v___y_3874_);
return l_Lean_Meta_Grind_pushEqBoolFalse___redArg(v_e_3833_, v___x_3877_, v_a_3834_, v_a_3836_, v_a_3838_, v_a_3840_, v_a_3841_, v_a_3842_, v_a_3843_);
}
else
{
uint8_t v_tag_3880_; 
lean_dec_ref(v_arg_3853_);
lean_dec_ref(v_e_3833_);
v_tag_3880_ = 1;
struct lean_results_1 _res = {v___y_3874_, v_tag_3880_};
return _res;
}
}
}
else
{
uint8_t v_tag_3881_; 
lean_dec_ref(v_arg_3853_);
lean_dec_ref(v_e_3833_);
v_tag_3881_ = 1;
struct lean_results_1 _res = {v___y_3857_, v_tag_3881_};
return _res;
}
}
else
{
lean_object* v___y_3882_; uint8_t v___y_3883_; 
lean_inc_ref(v_arg_3853_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqBoolFalseProof(v_arg_3853_, v_a_3834_, v_a_3835_, v_a_3836_, v_a_3837_, v_a_3838_, v_a_3839_, v_a_3840_, v_a_3841_, v_a_3842_, v_a_3843_);
v___y_3882_ = _res.v0;
v___y_3883_ = _res.v1;
}
if (v___y_3883_ == 0)
{
lean_object* v___x_3884_; lean_object* v___x_3885_; 
v___x_3884_ = lean_obj_once(&l_Lean_Meta_Grind_propagateBoolNotUp___closed__7, &l_Lean_Meta_Grind_propagateBoolNotUp___closed__7_once, _init_l_Lean_Meta_Grind_propagateBoolNotUp___closed__7);
v___x_3885_ = l_Lean_mkAppB(v___x_3884_, v_arg_3853_, v___y_3882_);
return l_Lean_Meta_Grind_pushEqBoolTrue___redArg(v_e_3833_, v___x_3885_, v_a_3834_, v_a_3836_, v_a_3838_, v_a_3840_, v_a_3841_, v_a_3842_, v_a_3843_);
}
else
{
uint8_t v_tag_3888_; 
lean_dec_ref(v_arg_3853_);
lean_dec_ref(v_e_3833_);
v_tag_3888_ = 1;
struct lean_results_1 _res = {v___y_3882_, v_tag_3888_};
return _res;
}
}
}
else
{
uint8_t v_tag_3889_; 
lean_dec_ref(v_arg_3853_);
lean_dec_ref(v_e_3833_);
v_tag_3889_ = 1;
struct lean_results_1 _res = {v___y_3854_, v_tag_3889_};
return _res;
}
}
}
v___jp_3845_:
{
lean_object* v___x_3846_; uint8_t v_tag_3847_; 
v___x_3846_ = lean_box(0);
v_tag_3847_ = 0;
struct lean_results_1 _res = {v___x_3846_, v_tag_3847_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBoolNotUp___boxed(lean_object* v_e_3890_, lean_object* v_a_3891_, lean_object* v_a_3892_, lean_object* v_a_3893_, lean_object* v_a_3894_, lean_object* v_a_3895_, lean_object* v_a_3896_, lean_object* v_a_3897_, lean_object* v_a_3898_, lean_object* v_a_3899_, lean_object* v_a_3900_, lean_object* v_a_3901_){
_start:
{
lean_object* v_res_3902_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBoolNotUp(v_e_3890_, v_a_3891_, v_a_3892_, v_a_3893_, v_a_3894_, v_a_3895_, v_a_3896_, v_a_3897_, v_a_3898_, v_a_3899_, v_a_3900_);
v_res_3902_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3902_, 0, _res.v0);
}
lean_dec(v_a_3900_);
lean_dec_ref(v_a_3899_);
lean_dec(v_a_3898_);
lean_dec_ref(v_a_3897_);
lean_dec(v_a_3896_);
lean_dec_ref(v_a_3895_);
lean_dec(v_a_3894_);
lean_dec_ref(v_a_3893_);
lean_dec(v_a_3892_);
lean_dec(v_a_3891_);
return v_res_3902_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBoolNotUp___regBuiltin_Lean_Meta_Grind_propagateBoolNotUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_1440696379____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_3904_; lean_object* v___x_3905_; 
v___x_3904_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBoolNotUp___closed__1));
v___x_3905_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateBoolNotUp___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(v___x_3904_, v___x_3905_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBoolNotUp___regBuiltin_Lean_Meta_Grind_propagateBoolNotUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_1440696379____hygCtx___hyg_9____boxed(lean_object* v_a_3908_){
_start:
{
lean_object* v_res_3909_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBoolNotUp___regBuiltin_Lean_Meta_Grind_propagateBoolNotUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_1440696379____hygCtx___hyg_9_();
v_res_3909_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3909_, 0, _res.v0);
}
return v_res_3909_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateBoolNotDown___closed__1(void){
_start:
{
lean_object* v___x_3915_; lean_object* v___x_3916_; lean_object* v___x_3917_; 
v___x_3915_ = lean_box(0);
v___x_3916_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBoolNotDown___closed__0));
v___x_3917_ = l_Lean_mkConst(v___x_3916_, v___x_3915_);
return v___x_3917_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateBoolNotDown___closed__3(void){
_start:
{
lean_object* v___x_3923_; lean_object* v___x_3924_; lean_object* v___x_3925_; 
v___x_3923_ = lean_box(0);
v___x_3924_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBoolNotDown___closed__2));
v___x_3925_ = l_Lean_mkConst(v___x_3924_, v___x_3923_);
return v___x_3925_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBoolNotDown(lean_object* v_e_3926_, lean_object* v_a_3927_, lean_object* v_a_3928_, lean_object* v_a_3929_, lean_object* v_a_3930_, lean_object* v_a_3931_, lean_object* v_a_3932_, lean_object* v_a_3933_, lean_object* v_a_3934_, lean_object* v_a_3935_, lean_object* v_a_3936_){
_start:
{
lean_object* v___x_3941_; uint8_t v___x_3942_; 
v___x_3941_ = l_Lean_Expr_cleanupAnnotations(v_e_3926_);
v___x_3942_ = l_Lean_Expr_isApp(v___x_3941_);
if (v___x_3942_ == 0)
{
lean_dec_ref(v___x_3941_);
lean_dec_ref(v_e_3926_);
goto v___jp_3938_;
}
else
{
lean_object* v___x_3943_; lean_object* v___x_3944_; uint8_t v___x_3945_; 
v___x_3943_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3941_);
v___x_3944_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBoolNotUp___closed__1));
v___x_3945_ = l_Lean_Expr_isConstOf(v___x_3943_, v___x_3944_);
lean_dec_ref(v___x_3943_);
if (v___x_3945_ == 0)
{
lean_dec_ref(v___x_3941_);
lean_dec_ref(v_e_3926_);
goto v___jp_3938_;
}
else
{
lean_object* v_arg_3946_; lean_object* v___y_3947_; uint8_t v___y_3948_; 
v_arg_3946_ = lean_ctor_get(v___x_3941_, 1);
lean_inc_ref(v_arg_3946_);
lean_dec_ref(v___x_3941_);
lean_inc_ref(v_e_3926_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqBoolFalse___redArg(v_e_3926_, v_a_3927_, v_a_3931_, v_a_3933_, v_a_3934_, v_a_3935_, v_a_3936_);
v___y_3947_ = _res.v0;
v___y_3948_ = _res.v1;
}
if (v___y_3948_ == 0)
{
uint8_t v___x_3949_; 
v___x_3949_ = lean_unbox(v___y_3947_);
lean_dec(v___y_3947_);
if (v___x_3949_ == 0)
{
lean_object* v___y_3950_; uint8_t v___y_3951_; 
lean_inc_ref(v_e_3926_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqBoolTrue___redArg(v_e_3926_, v_a_3927_, v_a_3931_, v_a_3933_, v_a_3934_, v_a_3935_, v_a_3936_);
v___y_3950_ = _res.v0;
v___y_3951_ = _res.v1;
}
if (v___y_3951_ == 0)
{
uint8_t v___x_3952_; 
v___x_3952_ = lean_unbox(v___y_3950_);
lean_dec(v___y_3950_);
if (v___x_3952_ == 0)
{
lean_object* v___y_3953_; uint8_t v___y_3954_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqv___redArg(v_e_3926_, v_arg_3946_, v_a_3927_);
v___y_3953_ = _res.v0;
v___y_3954_ = _res.v1;
}
if (v___y_3954_ == 0)
{
uint8_t v___x_3955_; 
v___x_3955_ = lean_unbox(v___y_3953_);
lean_dec(v___y_3953_);
if (v___x_3955_ == 0)
{
lean_object* v___x_3956_; uint8_t v_tag_3957_; 
lean_dec_ref(v_arg_3946_);
lean_dec_ref(v_e_3926_);
v___x_3956_ = lean_box(0);
v_tag_3957_ = 0;
struct lean_results_1 _res = {v___x_3956_, v_tag_3957_};
return _res;
}
else
{
lean_object* v___x_3958_; 
lean_inc_ref(v_arg_3946_);
v___x_3958_ = lean_grind_mk_eq_proof(v_e_3926_, v_arg_3946_, v_a_3927_, v_a_3928_, v_a_3929_, v_a_3930_, v_a_3931_, v_a_3932_, v_a_3933_, v_a_3934_, v_a_3935_, v_a_3936_);
if (lean_ptr_tag(v___x_3958_) == 0)
{
lean_object* v_a_3959_; lean_object* v___x_3960_; lean_object* v___x_3961_; 
v_a_3959_ = lean_ctor_get(v___x_3958_, 0);
lean_inc(v_a_3959_);
lean_dec_ref_known(v___x_3958_, 1);
v___x_3960_ = lean_obj_once(&l_Lean_Meta_Grind_propagateBoolNotUp___closed__3, &l_Lean_Meta_Grind_propagateBoolNotUp___closed__3_once, _init_l_Lean_Meta_Grind_propagateBoolNotUp___closed__3);
v___x_3961_ = l_Lean_mkAppB(v___x_3960_, v_arg_3946_, v_a_3959_);
return l_Lean_Meta_Grind_closeGoal(v___x_3961_, v_a_3927_, v_a_3928_, v_a_3929_, v_a_3930_, v_a_3931_, v_a_3932_, v_a_3933_, v_a_3934_, v_a_3935_, v_a_3936_);
}
else
{
lean_object* v_a_3964_; uint8_t v_tag_3965_; 
lean_dec_ref(v_arg_3946_);
v_a_3964_ = lean_ctor_get(v___x_3958_, 0);
lean_inc(v_a_3964_);
lean_dec_ref_known(v___x_3958_, 1);
v_tag_3965_ = 1;
struct lean_results_1 _res = {v_a_3964_, v_tag_3965_};
return _res;
}
}
}
else
{
uint8_t v_tag_3966_; 
lean_dec_ref(v_arg_3946_);
lean_dec_ref(v_e_3926_);
v_tag_3966_ = 1;
struct lean_results_1 _res = {v___y_3953_, v_tag_3966_};
return _res;
}
}
else
{
lean_object* v___y_3967_; uint8_t v___y_3968_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqBoolTrueProof(v_e_3926_, v_a_3927_, v_a_3928_, v_a_3929_, v_a_3930_, v_a_3931_, v_a_3932_, v_a_3933_, v_a_3934_, v_a_3935_, v_a_3936_);
v___y_3967_ = _res.v0;
v___y_3968_ = _res.v1;
}
if (v___y_3968_ == 0)
{
lean_object* v___x_3969_; lean_object* v___x_3970_; 
v___x_3969_ = lean_obj_once(&l_Lean_Meta_Grind_propagateBoolNotDown___closed__1, &l_Lean_Meta_Grind_propagateBoolNotDown___closed__1_once, _init_l_Lean_Meta_Grind_propagateBoolNotDown___closed__1);
lean_inc_ref(v_arg_3946_);
v___x_3970_ = l_Lean_mkAppB(v___x_3969_, v_arg_3946_, v___y_3967_);
return l_Lean_Meta_Grind_pushEqBoolFalse___redArg(v_arg_3946_, v___x_3970_, v_a_3927_, v_a_3929_, v_a_3931_, v_a_3933_, v_a_3934_, v_a_3935_, v_a_3936_);
}
else
{
uint8_t v_tag_3973_; 
lean_dec_ref(v_arg_3946_);
v_tag_3973_ = 1;
struct lean_results_1 _res = {v___y_3967_, v_tag_3973_};
return _res;
}
}
}
else
{
uint8_t v_tag_3974_; 
lean_dec_ref(v_arg_3946_);
lean_dec_ref(v_e_3926_);
v_tag_3974_ = 1;
struct lean_results_1 _res = {v___y_3950_, v_tag_3974_};
return _res;
}
}
else
{
lean_object* v___y_3975_; uint8_t v___y_3976_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqBoolFalseProof(v_e_3926_, v_a_3927_, v_a_3928_, v_a_3929_, v_a_3930_, v_a_3931_, v_a_3932_, v_a_3933_, v_a_3934_, v_a_3935_, v_a_3936_);
v___y_3975_ = _res.v0;
v___y_3976_ = _res.v1;
}
if (v___y_3976_ == 0)
{
lean_object* v___x_3977_; lean_object* v___x_3978_; 
v___x_3977_ = lean_obj_once(&l_Lean_Meta_Grind_propagateBoolNotDown___closed__3, &l_Lean_Meta_Grind_propagateBoolNotDown___closed__3_once, _init_l_Lean_Meta_Grind_propagateBoolNotDown___closed__3);
lean_inc_ref(v_arg_3946_);
v___x_3978_ = l_Lean_mkAppB(v___x_3977_, v_arg_3946_, v___y_3975_);
return l_Lean_Meta_Grind_pushEqBoolTrue___redArg(v_arg_3946_, v___x_3978_, v_a_3927_, v_a_3929_, v_a_3931_, v_a_3933_, v_a_3934_, v_a_3935_, v_a_3936_);
}
else
{
uint8_t v_tag_3981_; 
lean_dec_ref(v_arg_3946_);
v_tag_3981_ = 1;
struct lean_results_1 _res = {v___y_3975_, v_tag_3981_};
return _res;
}
}
}
else
{
uint8_t v_tag_3982_; 
lean_dec_ref(v_arg_3946_);
lean_dec_ref(v_e_3926_);
v_tag_3982_ = 1;
struct lean_results_1 _res = {v___y_3947_, v_tag_3982_};
return _res;
}
}
}
v___jp_3938_:
{
lean_object* v___x_3939_; uint8_t v_tag_3940_; 
v___x_3939_ = lean_box(0);
v_tag_3940_ = 0;
struct lean_results_1 _res = {v___x_3939_, v_tag_3940_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBoolNotDown___boxed(lean_object* v_e_3983_, lean_object* v_a_3984_, lean_object* v_a_3985_, lean_object* v_a_3986_, lean_object* v_a_3987_, lean_object* v_a_3988_, lean_object* v_a_3989_, lean_object* v_a_3990_, lean_object* v_a_3991_, lean_object* v_a_3992_, lean_object* v_a_3993_, lean_object* v_a_3994_){
_start:
{
lean_object* v_res_3995_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBoolNotDown(v_e_3983_, v_a_3984_, v_a_3985_, v_a_3986_, v_a_3987_, v_a_3988_, v_a_3989_, v_a_3990_, v_a_3991_, v_a_3992_, v_a_3993_);
v_res_3995_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3995_, 0, _res.v0);
}
lean_dec(v_a_3993_);
lean_dec_ref(v_a_3992_);
lean_dec(v_a_3991_);
lean_dec_ref(v_a_3990_);
lean_dec(v_a_3989_);
lean_dec_ref(v_a_3988_);
lean_dec(v_a_3987_);
lean_dec_ref(v_a_3986_);
lean_dec(v_a_3985_);
lean_dec(v_a_3984_);
return v_res_3995_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBoolNotDown___regBuiltin_Lean_Meta_Grind_propagateBoolNotDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_434325315____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_3997_; lean_object* v___x_3998_; 
v___x_3997_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBoolNotUp___closed__1));
v___x_3998_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateBoolNotDown___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinDownwardPropagator(v___x_3997_, v___x_3998_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBoolNotDown___regBuiltin_Lean_Meta_Grind_propagateBoolNotDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_434325315____hygCtx___hyg_9____boxed(lean_object* v_a_4001_){
_start:
{
lean_object* v_res_4002_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBoolNotDown___regBuiltin_Lean_Meta_Grind_propagateBoolNotDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_434325315____hygCtx___hyg_9_();
v_res_4002_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4002_, 0, _res.v0);
}
return v_res_4002_;
}
}
lean_object* runtime_initialize_Init_Grind(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Simp(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Ext(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Diseq(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_PropagatorAttr(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Propagate(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Grind(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Ext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Diseq(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_PropagatorAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateAndUp___regBuiltin_Lean_Meta_Grind_propagateAndUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_2341738659____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateAndDown___regBuiltin_Lean_Meta_Grind_propagateAndDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_976872719____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateOrUp___regBuiltin_Lean_Meta_Grind_propagateOrUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_3848872352____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateOrDown___regBuiltin_Lean_Meta_Grind_propagateOrDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_2934405114____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateNotUp___regBuiltin_Lean_Meta_Grind_propagateNotUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_4175663102____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateNotDown___regBuiltin_Lean_Meta_Grind_propagateNotDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_3610191934____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateEqUp___regBuiltin_Lean_Meta_Grind_propagateEqUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_3679734062____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateEqDown___regBuiltin_Lean_Meta_Grind_propagateEqDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_2318196400____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBEqUp___regBuiltin_Lean_Meta_Grind_propagateBEqUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_4192136612____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBEqDown___regBuiltin_Lean_Meta_Grind_propagateBEqDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_1906898770____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateEqMatchDown___regBuiltin_Lean_Meta_Grind_propagateEqMatchDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_4201098355____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateHEqDown___regBuiltin_Lean_Meta_Grind_propagateHEqDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_735922284____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateHEqUp___regBuiltin_Lean_Meta_Grind_propagateHEqUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_3328109199____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateIte___regBuiltin_Lean_Meta_Grind_propagateIte_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_1491137477____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateDIte___regBuiltin_Lean_Meta_Grind_propagateDIte_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_3737351488____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateDecideDown___regBuiltin_Lean_Meta_Grind_propagateDecideDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_1743262609____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateDecideUp___regBuiltin_Lean_Meta_Grind_propagateDecideUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_1074369487____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBoolAndUp___regBuiltin_Lean_Meta_Grind_propagateBoolAndUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_3683843215____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBoolAndDown___regBuiltin_Lean_Meta_Grind_propagateBoolAndDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_2508836509____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBoolOrUp___regBuiltin_Lean_Meta_Grind_propagateBoolOrUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_428936191____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBoolOrDown___regBuiltin_Lean_Meta_Grind_propagateBoolOrDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_201731281____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBoolNotUp___regBuiltin_Lean_Meta_Grind_propagateBoolNotUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_1440696379____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_Propagate_0__Lean_Meta_Grind_propagateBoolNotDown___regBuiltin_Lean_Meta_Grind_propagateBoolNotDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_Propagate_434325315____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_Propagate(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Grind(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Simp(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Ext(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Diseq(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_PropagatorAttr(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_Propagate(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Grind(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Ext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Diseq(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_PropagatorAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Propagate(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_Propagate(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_Propagate(builtin);
}
#ifdef __cplusplus
}
#endif
