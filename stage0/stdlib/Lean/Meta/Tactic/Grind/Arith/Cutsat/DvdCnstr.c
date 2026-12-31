// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.Arith.Cutsat.DvdCnstr
// Imports: public import Lean.Meta.Tactic.Grind.Arith.Cutsat.Types import Init.Data.Int.OfNat import Init.Grind.Propagator import Lean.Meta.Tactic.Grind.Simp import Lean.Meta.Tactic.Grind.Arith.Cutsat.Var import Lean.Meta.Tactic.Grind.Arith.Cutsat.Nat import Lean.Meta.Tactic.Grind.Arith.Cutsat.Proof import Lean.Meta.Tactic.Grind.Arith.Cutsat.Norm import Lean.Meta.Tactic.Grind.Arith.Cutsat.CommRing import Lean.Meta.NatInstTesters public import Lean.Meta.Tactic.Grind.PropagatorAttr import Init.Data.Nat.Dvd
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
struct lean_results_1 l_Lean_Meta_Grind_getConfig___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstDvdInt___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getIntValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_isEqTrue___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_isEqFalse___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_mkEqFalseProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
extern lean_object* l_Lean_eagerReflBoolTrue;
lean_object* l_Lean_Meta_mkOfEqFalseCore(lean_object*, lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_pushNewFact(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_toPoly(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Int_Internal_Linear_Poly_normCommRing_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Int_Internal_Linear_Poly_updateOccs___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Grind_Arith_Cutsat_cutsatExt;
struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_int_mul(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_gcdExt(lean_object*, lean_object*);
lean_object* l_Int_Internal_Linear_Poly_mul(lean_object*, lean_object*);
lean_object* l_Int_Internal_Linear_Poly_combine(lean_object*, lean_object*);
lean_object* lean_int_neg(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_markStored___redArg(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_set___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_pp___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_get_field(lean_object*, uint32_t);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_setInconsistent(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_outOfBounds___redArg(lean_object*);
lean_object* l_Lean_PersistentArray_get_x21___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Int_Internal_Linear_Poly_getConst(lean_object*);
lean_object* lean_int_emod(lean_object*, lean_object*);
uint8_t lean_int_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_abs(lean_object*);
lean_object* l_Int_Internal_Linear_Poly_bmodCoeffs(lean_object*, lean_object*);
uint8_t l_Int_Internal_Linear_instBEqPoly_beq(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_int_ediv(lean_object*, lean_object*);
lean_object* l_Int_Internal_Linear_Poly_div(lean_object*, lean_object*);
lean_object* l_Int_Internal_Linear_Poly_gcdCoeffs(lean_object*, lean_object*);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
uint8_t l_Int_Internal_Linear_Poly_isSorted(lean_object*);
lean_object* l_Int_Internal_Linear_Poly_norm(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
struct lean_results_1 l_Int_Internal_Linear_Poly_findVarToSubst___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Int_Internal_Linear_Poly_coeff(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_getVar___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_pp___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
extern lean_object* l_Lean_maxRecDepthErrorMessage;
uint8_t l_Int_Internal_Linear_Poly_isUnsatDvd(lean_object*, lean_object*);
uint8_t l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_isTrivial(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_satisfied___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqLBool_beq(uint8_t, uint8_t);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_resetAssignmentFrom___redArg(lean_object*, lean_object*);
lean_object* lean_grind_cutsat_assert_eq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_inconsistent___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getConfig___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_reportIssue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstDvdNat___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getNatValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_natToInt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getGeneration___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_toLinearExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Int_Internal_Linear_Expr_norm(lean_object*);
lean_object* l_Lean_mkApp6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_registerBuiltinDownwardPropagator(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_bmodCoeffs_spec__0(lean_object*);
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_bmodCoeffs___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_bmodCoeffs___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_bmodCoeffs(lean_object*);
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_norm___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_norm___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_norm(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq_spec__0___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq_spec__0___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq_spec__0___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "grind"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "debug"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__1_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "lia"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__2_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "subst"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__1_value),LEAN_SCALAR_PTR_LITERAL(92, 174, 15, 22, 76, 124, 59, 78)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__4_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__2_value),LEAN_SCALAR_PTR_LITERAL(87, 130, 109, 65, 232, 6, 169, 172)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__4_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__3_value),LEAN_SCALAR_PTR_LITERAL(77, 149, 0, 200, 120, 117, 225, 20)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__4_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__5_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__5_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__6_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__7;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__8 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__8_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__9;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "runtime"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts_spec__0___redArg___closed__0_value;
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "maxRecDepth"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts_spec__0___redArg___closed__1 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts_spec__0___redArg___closed__1_value;
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts_spec__0___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(2, 128, 123, 132, 117, 90, 116, 101)}};
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts_spec__0___redArg___closed__2_value_aux_0),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts_spec__0___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(88, 230, 219, 180, 63, 89, 202, 3)}};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts_spec__0___redArg___closed__2 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts_spec__0___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts_spec__0___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts_spec__0___redArg___closed__3;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts_spec__0___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts_spec__0___redArg___closed__4;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts_spec__0___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts_spec__0___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert___lam__1___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "store"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "trivial"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert___closed__1_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "unsat"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert___closed__2_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "assert"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__2_value),LEAN_SCALAR_PTR_LITERAL(24, 23, 180, 58, 194, 72, 175, 153)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert___closed__4_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert___closed__3_value),LEAN_SCALAR_PTR_LITERAL(198, 137, 50, 202, 239, 114, 140, 141)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert___closed__4_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_DvdCnstr_0__Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assertCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_DvdCnstr_0__Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assertCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Dvd"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "dvd"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__0_value),LEAN_SCALAR_PTR_LITERAL(255, 71, 229, 107, 63, 192, 93, 62)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__1_value),LEAN_SCALAR_PTR_LITERAL(233, 16, 181, 127, 123, 63, 3, 18)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__2_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Int"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__3_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Internal"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__4_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Linear"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__5_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "of_not_dvd"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__6_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__3_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__7_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__4_value),LEAN_SCALAR_PTR_LITERAL(80, 75, 231, 118, 66, 61, 134, 150)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__7_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__5_value),LEAN_SCALAR_PTR_LITERAL(57, 190, 3, 113, 15, 121, 86, 21)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__7_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__6_value),LEAN_SCALAR_PTR_LITERAL(4, 93, 162, 5, 159, 42, 23, 43)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__7 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__7_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__8;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "non-linear divisibility constraint found"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__9 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__9_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__10;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "emod_pos_of_not_dvd"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd___closed__1_value),LEAN_SCALAR_PTR_LITERAL(38, 146, 134, 59, 191, 125, 100, 172)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd___closed__3;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ToInt"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd___closed__4_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "of_dvd"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd___closed__5_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd___closed__6_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd___closed__4_value),LEAN_SCALAR_PTR_LITERAL(4, 173, 245, 176, 99, 227, 18, 222)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd___closed__6_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd___closed__5_value),LEAN_SCALAR_PTR_LITERAL(223, 103, 37, 221, 182, 135, 125, 134)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd___closed__6_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd___closed__7;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_propagateDvd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateDvd___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateDvd___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_propagateDvd(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateDvd___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_DvdCnstr_0__Lean_Meta_Grind_Arith_Cutsat_propagateDvd___regBuiltin_Lean_Meta_Grind_Arith_Cutsat_propagateDvd_declare__1_00___x40_Lean_Meta_Tactic_Grind_Arith_Cutsat_DvdCnstr_1909565549____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_DvdCnstr_0__Lean_Meta_Grind_Arith_Cutsat_propagateDvd___regBuiltin_Lean_Meta_Grind_Arith_Cutsat_propagateDvd_declare__1_00___x40_Lean_Meta_Tactic_Grind_Arith_Cutsat_DvdCnstr_1909565549____hygCtx___hyg_9____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_bmodCoeffs_spec__0(lean_object* v_a_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_nat_to_int(v_a_1_);
return v___x_2_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_bmodCoeffs___closed__0(void){
_start:
{
lean_object* v___x_3_; lean_object* v___x_4_; 
v___x_3_ = lean_unsigned_to_nat(1u);
v___x_4_ = lean_nat_to_int(v___x_3_);
return v___x_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_bmodCoeffs(lean_object* v_c_5_){
_start:
{
lean_object* v_d_6_; lean_object* v_p_7_; lean_object* v_d_8_; lean_object* v___y_10_; lean_object* v___y_11_; lean_object* v___x_17_; lean_object* v___y_19_; uint8_t v___x_23_; 
v_d_6_ = lean_ctor_get(v_c_5_, 0);
v_p_7_ = lean_ctor_get(v_c_5_, 1);
v_d_8_ = lean_nat_abs(v_d_6_);
v___x_17_ = lean_unsigned_to_nat(1u);
v___x_23_ = lean_nat_dec_le(v_d_8_, v___x_17_);
if (v___x_23_ == 0)
{
if (lean_ptr_tag(v_p_7_) == 0)
{
lean_object* v___x_24_; 
v___x_24_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_bmodCoeffs___closed__0, &l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_bmodCoeffs___closed__0_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_bmodCoeffs___closed__0);
v___y_19_ = v___x_24_;
goto v___jp_18_;
}
else
{
lean_object* v_k_25_; lean_object* v___x_26_; uint8_t v___x_27_; 
v_k_25_ = lean_ctor_get(v_p_7_, 0);
v___x_26_ = lean_nat_abs(v_k_25_);
v___x_27_ = lean_nat_dec_eq(v___x_26_, v___x_17_);
lean_dec(v___x_26_);
if (v___x_27_ == 0)
{
lean_object* v___x_28_; lean_object* v___x_29_; lean_object* v_snd_30_; lean_object* v_fst_31_; lean_object* v_fst_32_; lean_object* v___x_33_; uint8_t v___x_34_; 
lean_inc(v_d_8_);
v___x_28_ = lean_nat_to_int(v_d_8_);
v___x_29_ = l_Lean_Meta_Grind_Arith_gcdExt(v_k_25_, v___x_28_);
lean_dec(v___x_28_);
v_snd_30_ = lean_ctor_get(v___x_29_, 1);
lean_inc(v_snd_30_);
v_fst_31_ = lean_ctor_get(v___x_29_, 0);
lean_inc(v_fst_31_);
lean_dec_ref(v___x_29_);
v_fst_32_ = lean_ctor_get(v_snd_30_, 0);
lean_inc(v_fst_32_);
lean_dec(v_snd_30_);
v___x_33_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_bmodCoeffs___closed__0, &l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_bmodCoeffs___closed__0_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_bmodCoeffs___closed__0);
v___x_34_ = lean_int_dec_eq(v_fst_31_, v___x_33_);
lean_dec(v_fst_31_);
if (v___x_34_ == 0)
{
lean_dec(v_fst_32_);
v___y_19_ = v___x_33_;
goto v___jp_18_;
}
else
{
v___y_19_ = v_fst_32_;
goto v___jp_18_;
}
}
else
{
lean_object* v___x_35_; 
v___x_35_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_bmodCoeffs___closed__0, &l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_bmodCoeffs___closed__0_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_bmodCoeffs___closed__0);
v___y_19_ = v___x_35_;
goto v___jp_18_;
}
}
}
else
{
lean_dec(v_d_8_);
return v_c_5_;
}
v___jp_9_:
{
lean_object* v_p_12_; uint8_t v___x_13_; 
v_p_12_ = l_Int_Internal_Linear_Poly_bmodCoeffs(v_d_8_, v___y_11_);
v___x_13_ = l_Int_Internal_Linear_instBEqPoly_beq(v_p_12_, v_p_7_);
if (v___x_13_ == 0)
{
lean_object* v___x_14_; lean_object* v___x_15_; lean_object* v___x_16_; 
lean_inc(v_d_6_);
v___x_14_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_14_, 0, v_c_5_);
lean_ctor_set(v___x_14_, 1, v___y_10_);
v___x_15_ = lean_box(0);
v___x_16_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_16_, 0, v_d_6_);
lean_ctor_set(v___x_16_, 1, v_p_12_);
lean_ctor_set(v___x_16_, 2, v___x_14_);
lean_ctor_set(v___x_16_, 3, v___x_15_);
return v___x_16_;
}
else
{
lean_dec_ref(v_p_12_);
lean_dec(v___y_10_);
return v_c_5_;
}
}
v___jp_18_:
{
lean_object* v___x_20_; uint8_t v___x_21_; 
v___x_20_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_bmodCoeffs___closed__0, &l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_bmodCoeffs___closed__0_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_bmodCoeffs___closed__0);
v___x_21_ = lean_int_dec_eq(v___y_19_, v___x_20_);
if (v___x_21_ == 0)
{
lean_object* v___x_22_; 
lean_inc_ref(v_p_7_);
v___x_22_ = l_Int_Internal_Linear_Poly_mul(v_p_7_, v___y_19_);
v___y_10_ = v___y_19_;
v___y_11_ = v___x_22_;
goto v___jp_9_;
}
else
{
lean_inc_ref(v_p_7_);
v___y_10_ = v___y_19_;
v___y_11_ = v_p_7_;
goto v___jp_9_;
}
}
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_norm___closed__0(void){
_start:
{
lean_object* v___x_36_; lean_object* v___x_37_; 
v___x_36_ = lean_unsigned_to_nat(0u);
v___x_37_ = lean_nat_to_int(v___x_36_);
return v___x_37_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_norm(lean_object* v_c_38_){
_start:
{
lean_object* v___y_40_; lean_object* v___y_41_; lean_object* v___y_42_; lean_object* v___y_43_; lean_object* v___y_44_; lean_object* v___y_59_; lean_object* v_d_60_; lean_object* v_p_61_; lean_object* v_d_66_; lean_object* v_p_67_; uint8_t v___x_68_; 
v_d_66_ = lean_ctor_get(v_c_38_, 0);
lean_inc(v_d_66_);
v_p_67_ = lean_ctor_get(v_c_38_, 1);
v___x_68_ = l_Int_Internal_Linear_Poly_isSorted(v_p_67_);
if (v___x_68_ == 0)
{
lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; 
lean_inc_ref(v_p_67_);
v___x_69_ = l_Int_Internal_Linear_Poly_norm(v_p_67_);
v___x_70_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_70_, 0, v_c_38_);
v___x_71_ = lean_box(0);
lean_inc_ref(v___x_69_);
lean_inc(v_d_66_);
v___x_72_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_72_, 0, v_d_66_);
lean_ctor_set(v___x_72_, 1, v___x_69_);
lean_ctor_set(v___x_72_, 2, v___x_70_);
lean_ctor_set(v___x_72_, 3, v___x_71_);
v___y_59_ = v___x_72_;
v_d_60_ = v_d_66_;
v_p_61_ = v___x_69_;
goto v___jp_58_;
}
else
{
lean_inc_ref(v_p_67_);
v___y_59_ = v_c_38_;
v_d_60_ = v_d_66_;
v_p_61_ = v_p_67_;
goto v___jp_58_;
}
v___jp_39_:
{
lean_object* v___x_45_; lean_object* v___x_46_; uint8_t v___x_47_; 
v___x_45_ = l_Int_Internal_Linear_Poly_getConst(v___y_42_);
v___x_46_ = lean_int_emod(v___x_45_, v___y_44_);
lean_dec(v___x_45_);
v___x_47_ = lean_int_dec_eq(v___x_46_, v___y_43_);
lean_dec(v___x_46_);
if (v___x_47_ == 0)
{
lean_object* v___x_48_; 
lean_dec(v___y_44_);
lean_dec_ref(v___y_42_);
lean_dec(v___y_40_);
v___x_48_ = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_bmodCoeffs(v___y_41_);
return v___x_48_;
}
else
{
lean_object* v___x_49_; uint8_t v___x_50_; 
v___x_49_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_bmodCoeffs___closed__0, &l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_bmodCoeffs___closed__0_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_bmodCoeffs___closed__0);
v___x_50_ = lean_int_dec_eq(v___y_44_, v___x_49_);
if (v___x_50_ == 0)
{
lean_object* v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v___x_55_; lean_object* v___x_56_; 
v___x_51_ = lean_int_ediv(v___y_40_, v___y_44_);
lean_dec(v___y_40_);
v___x_52_ = l_Int_Internal_Linear_Poly_div(v___y_44_, v___y_42_);
lean_dec(v___y_44_);
v___x_53_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_53_, 0, v___y_41_);
v___x_54_ = lean_box(0);
v___x_55_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_55_, 0, v___x_51_);
lean_ctor_set(v___x_55_, 1, v___x_52_);
lean_ctor_set(v___x_55_, 2, v___x_53_);
lean_ctor_set(v___x_55_, 3, v___x_54_);
v___x_56_ = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_bmodCoeffs(v___x_55_);
return v___x_56_;
}
else
{
lean_object* v___x_57_; 
lean_dec(v___y_44_);
lean_dec_ref(v___y_42_);
lean_dec(v___y_40_);
v___x_57_ = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_bmodCoeffs(v___y_41_);
return v___x_57_;
}
}
}
v___jp_58_:
{
lean_object* v_g_62_; lean_object* v___x_63_; uint8_t v___x_64_; 
lean_inc(v_d_60_);
v_g_62_ = l_Int_Internal_Linear_Poly_gcdCoeffs(v_p_61_, v_d_60_);
v___x_63_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_norm___closed__0, &l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_norm___closed__0_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_norm___closed__0);
v___x_64_ = lean_int_dec_lt(v_d_60_, v___x_63_);
if (v___x_64_ == 0)
{
v___y_40_ = v_d_60_;
v___y_41_ = v___y_59_;
v___y_42_ = v_p_61_;
v___y_43_ = v___x_63_;
v___y_44_ = v_g_62_;
goto v___jp_39_;
}
else
{
lean_object* v___x_65_; 
v___x_65_ = lean_int_neg(v_g_62_);
lean_dec(v_g_62_);
v___y_40_ = v_d_60_;
v___y_41_ = v___y_59_;
v___y_42_ = v_p_61_;
v___y_43_ = v___x_63_;
v___y_44_ = v___x_65_;
goto v___jp_39_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq_spec__0_spec__0(lean_object* v_msgData_73_, lean_object* v___y_74_, lean_object* v___y_75_, lean_object* v___y_76_, lean_object* v___y_77_){
_start:
{
uint32_t v_idx_79_; lean_object* v_env_80_; uint8_t v___x_81_; lean_object* v_env_82_; lean_object* v___x_83_; lean_object* v_toCold_84_; lean_object* v_mctx_85_; lean_object* v_lctx_86_; lean_object* v_options_87_; lean_object* v___x_88_; lean_object* v___x_89_; uint8_t v_tag_90_; 
v_idx_79_ = 0;
v_env_80_ = lean_st_ref_get_field(v___y_77_, v_idx_79_);
v___x_81_ = 0;
v_env_82_ = l_Lean_Environment_setRecordingDeps(v_env_80_, v___x_81_);
v___x_83_ = lean_st_ref_get(v___y_75_);
v_toCold_84_ = lean_ctor_get(v___y_76_, 0);
v_mctx_85_ = lean_ctor_get(v___x_83_, 0);
lean_inc_ref(v_mctx_85_);
lean_dec(v___x_83_);
v_lctx_86_ = lean_ctor_get(v___y_74_, 2);
v_options_87_ = lean_ctor_get(v_toCold_84_, 2);
lean_inc_ref(v_options_87_);
lean_inc_ref(v_lctx_86_);
v___x_88_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_88_, 0, v_env_82_);
lean_ctor_set(v___x_88_, 1, v_mctx_85_);
lean_ctor_set(v___x_88_, 2, v_lctx_86_);
lean_ctor_set(v___x_88_, 3, v_options_87_);
v___x_89_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_89_, 0, v___x_88_);
lean_ctor_set(v___x_89_, 1, v_msgData_73_);
v_tag_90_ = 0;
struct lean_results_1 _res = {v___x_89_, v_tag_90_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq_spec__0_spec__0___boxed(lean_object* v_msgData_91_, lean_object* v___y_92_, lean_object* v___y_93_, lean_object* v___y_94_, lean_object* v___y_95_, lean_object* v___y_96_){
_start:
{
lean_object* v_res_97_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq_spec__0_spec__0(v_msgData_91_, v___y_92_, v___y_93_, v___y_94_, v___y_95_);
v_res_97_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_97_, 0, _res.v0);
}
lean_dec(v___y_95_);
lean_dec_ref(v___y_94_);
lean_dec(v___y_93_);
lean_dec_ref(v___y_92_);
return v_res_97_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq_spec__0___redArg(lean_object* v_cls_101_, lean_object* v_msg_102_, lean_object* v___y_103_, lean_object* v___y_104_, lean_object* v___y_105_, lean_object* v___y_106_){
_start:
{
lean_object* v_ref_108_; lean_object* v___y_109_; uint8_t v___y_110_; lean_object* v___x_111_; lean_object* v_traceState_112_; lean_object* v_env_113_; lean_object* v_nextMacroScope_114_; lean_object* v_ngen_115_; lean_object* v_auxDeclNGen_116_; lean_object* v_cache_117_; lean_object* v_recordedDeps_118_; lean_object* v_messages_119_; lean_object* v_infoState_120_; lean_object* v_snapshotTasks_121_; lean_object* v___x_123_; uint8_t v_isShared_124_; uint8_t v_isSharedCheck_149_; 
v_ref_108_ = lean_ctor_get(v___y_105_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq_spec__0_spec__0(v_msg_102_, v___y_103_, v___y_104_, v___y_105_, v___y_106_);
v___y_109_ = _res.v0;
v___y_110_ = _res.v1;
}
v___x_111_ = lean_st_ref_take(v___y_106_);
v_traceState_112_ = lean_ctor_get(v___x_111_, 4);
v_env_113_ = lean_ctor_get(v___x_111_, 0);
v_nextMacroScope_114_ = lean_ctor_get(v___x_111_, 1);
v_ngen_115_ = lean_ctor_get(v___x_111_, 2);
v_auxDeclNGen_116_ = lean_ctor_get(v___x_111_, 3);
v_cache_117_ = lean_ctor_get(v___x_111_, 5);
v_recordedDeps_118_ = lean_ctor_get(v___x_111_, 6);
v_messages_119_ = lean_ctor_get(v___x_111_, 7);
v_infoState_120_ = lean_ctor_get(v___x_111_, 8);
v_snapshotTasks_121_ = lean_ctor_get(v___x_111_, 9);
v_isSharedCheck_149_ = !lean_is_exclusive(v___x_111_);
if (v_isSharedCheck_149_ == 0)
{
v___x_123_ = v___x_111_;
v_isShared_124_ = v_isSharedCheck_149_;
goto v_resetjp_122_;
}
else
{
lean_inc(v_snapshotTasks_121_);
lean_inc(v_infoState_120_);
lean_inc(v_messages_119_);
lean_inc(v_recordedDeps_118_);
lean_inc(v_cache_117_);
lean_inc(v_traceState_112_);
lean_inc(v_auxDeclNGen_116_);
lean_inc(v_ngen_115_);
lean_inc(v_nextMacroScope_114_);
lean_inc(v_env_113_);
lean_dec(v___x_111_);
v___x_123_ = lean_box(0);
v_isShared_124_ = v_isSharedCheck_149_;
goto v_resetjp_122_;
}
v_resetjp_122_:
{
uint64_t v_tid_125_; lean_object* v_traces_126_; lean_object* v___x_128_; uint8_t v_isShared_129_; uint8_t v_isSharedCheck_148_; 
v_tid_125_ = lean_ctor_get_uint64(v_traceState_112_, sizeof(void*)*1);
v_traces_126_ = lean_ctor_get(v_traceState_112_, 0);
v_isSharedCheck_148_ = !lean_is_exclusive(v_traceState_112_);
if (v_isSharedCheck_148_ == 0)
{
v___x_128_ = v_traceState_112_;
v_isShared_129_ = v_isSharedCheck_148_;
goto v_resetjp_127_;
}
else
{
lean_inc(v_traces_126_);
lean_dec(v_traceState_112_);
v___x_128_ = lean_box(0);
v_isShared_129_ = v_isSharedCheck_148_;
goto v_resetjp_127_;
}
v_resetjp_127_:
{
lean_object* v___x_130_; lean_object* v___x_131_; double v___x_132_; uint8_t v___x_133_; lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v___x_136_; lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_141_; 
v___x_130_ = lean_box(0);
v___x_131_ = lean_box(0);
v___x_132_ = lean_float_of_bits(0ULL);
v___x_133_ = 0;
v___x_134_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq_spec__0___redArg___closed__0));
v___x_135_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_135_, 0, v_cls_101_);
lean_ctor_set(v___x_135_, 1, v___x_131_);
lean_ctor_set(v___x_135_, 2, v___x_134_);
lean_ctor_set_float(v___x_135_, sizeof(void*)*3, v___x_132_);
lean_ctor_set_float(v___x_135_, sizeof(void*)*3 + 8, v___x_132_);
lean_ctor_set_uint8(v___x_135_, sizeof(void*)*3 + 16, v___x_133_);
v___x_136_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq_spec__0___redArg___closed__1));
v___x_137_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_137_, 0, v___x_135_);
lean_ctor_set(v___x_137_, 1, v___y_109_);
lean_ctor_set(v___x_137_, 2, v___x_136_);
lean_inc(v_ref_108_);
v___x_138_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_138_, 0, v_ref_108_);
lean_ctor_set(v___x_138_, 1, v___x_137_);
v___x_139_ = l_Lean_PersistentArray_push___redArg(v_traces_126_, v___x_138_);
if (v_isShared_129_ == 0)
{
lean_ctor_set(v___x_128_, 0, v___x_139_);
v___x_141_ = v___x_128_;
goto v_reusejp_140_;
}
else
{
lean_object* v_reuseFailAlloc_147_; 
v_reuseFailAlloc_147_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_147_, 0, v___x_139_);
lean_ctor_set_uint64(v_reuseFailAlloc_147_, sizeof(void*)*1, v_tid_125_);
v___x_141_ = v_reuseFailAlloc_147_;
goto v_reusejp_140_;
}
v_reusejp_140_:
{
lean_object* v___x_143_; 
if (v_isShared_124_ == 0)
{
lean_ctor_set(v___x_123_, 4, v___x_141_);
v___x_143_ = v___x_123_;
goto v_reusejp_142_;
}
else
{
lean_object* v_reuseFailAlloc_146_; 
v_reuseFailAlloc_146_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_146_, 0, v_env_113_);
lean_ctor_set(v_reuseFailAlloc_146_, 1, v_nextMacroScope_114_);
lean_ctor_set(v_reuseFailAlloc_146_, 2, v_ngen_115_);
lean_ctor_set(v_reuseFailAlloc_146_, 3, v_auxDeclNGen_116_);
lean_ctor_set(v_reuseFailAlloc_146_, 4, v___x_141_);
lean_ctor_set(v_reuseFailAlloc_146_, 5, v_cache_117_);
lean_ctor_set(v_reuseFailAlloc_146_, 6, v_recordedDeps_118_);
lean_ctor_set(v_reuseFailAlloc_146_, 7, v_messages_119_);
lean_ctor_set(v_reuseFailAlloc_146_, 8, v_infoState_120_);
lean_ctor_set(v_reuseFailAlloc_146_, 9, v_snapshotTasks_121_);
v___x_143_ = v_reuseFailAlloc_146_;
goto v_reusejp_142_;
}
v_reusejp_142_:
{
lean_object* v___x_144_; uint8_t v_tag_145_; 
v___x_144_ = lean_st_ref_put(v___y_106_, v___x_143_);
v_tag_145_ = 0;
struct lean_results_1 _res = {v___x_130_, v_tag_145_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq_spec__0___redArg___boxed(lean_object* v_cls_150_, lean_object* v_msg_151_, lean_object* v___y_152_, lean_object* v___y_153_, lean_object* v___y_154_, lean_object* v___y_155_, lean_object* v___y_156_){
_start:
{
lean_object* v_res_157_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq_spec__0___redArg(v_cls_150_, v_msg_151_, v___y_152_, v___y_153_, v___y_154_, v___y_155_);
v_res_157_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_157_, 0, _res.v0);
}
lean_dec(v___y_155_);
lean_dec_ref(v___y_154_);
lean_dec(v___y_153_);
lean_dec_ref(v___y_152_);
return v_res_157_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__7(void){
_start:
{
lean_object* v_cls_170_; lean_object* v___x_171_; lean_object* v___x_172_; 
v_cls_170_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__4));
v___x_171_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__6));
v___x_172_ = l_Lean_Name_append(v___x_171_, v_cls_170_);
return v___x_172_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__9(void){
_start:
{
lean_object* v___x_174_; lean_object* v___x_175_; 
v___x_174_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__8));
v___x_175_ = l_Lean_stringToMessageData(v___x_174_);
return v___x_175_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq(lean_object* v_a_176_, lean_object* v_x_177_, lean_object* v_c_u2081_178_, lean_object* v_b_179_, lean_object* v_c_u2082_180_, lean_object* v_a_181_, lean_object* v_a_182_, lean_object* v_a_183_, lean_object* v_a_184_, lean_object* v_a_185_, lean_object* v_a_186_, lean_object* v_a_187_, lean_object* v_a_188_, lean_object* v_a_189_, lean_object* v_a_190_){
_start:
{
lean_object* v_toCold_192_; lean_object* v_options_193_; lean_object* v_p_194_; lean_object* v_d_195_; lean_object* v_p_196_; lean_object* v_inheritedTraceOptions_197_; uint8_t v_hasTrace_198_; lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v_d_201_; lean_object* v___x_202_; lean_object* v___x_203_; lean_object* v___x_204_; lean_object* v_p_205_; 
v_toCold_192_ = lean_ctor_get(v_a_189_, 0);
v_options_193_ = lean_ctor_get(v_toCold_192_, 2);
v_p_194_ = lean_ctor_get(v_c_u2081_178_, 0);
v_d_195_ = lean_ctor_get(v_c_u2082_180_, 0);
v_p_196_ = lean_ctor_get(v_c_u2082_180_, 1);
v_inheritedTraceOptions_197_ = lean_ctor_get(v_toCold_192_, 11);
v_hasTrace_198_ = lean_ctor_get_uint8(v_options_193_, sizeof(void*)*1);
v___x_199_ = lean_int_mul(v_a_176_, v_d_195_);
v___x_200_ = lean_nat_abs(v___x_199_);
lean_dec(v___x_199_);
v_d_201_ = lean_nat_to_int(v___x_200_);
lean_inc_ref(v_p_196_);
v___x_202_ = l_Int_Internal_Linear_Poly_mul(v_p_196_, v_a_176_);
v___x_203_ = lean_int_neg(v_b_179_);
lean_inc_ref(v_p_194_);
v___x_204_ = l_Int_Internal_Linear_Poly_mul(v_p_194_, v___x_203_);
lean_dec(v___x_203_);
v_p_205_ = l_Int_Internal_Linear_Poly_combine(v___x_202_, v___x_204_);
if (v_hasTrace_198_ == 0)
{
goto v___jp_206_;
}
else
{
lean_object* v_cls_211_; lean_object* v___x_212_; uint8_t v___x_213_; 
v_cls_211_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__4));
v___x_212_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__7, &l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__7_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__7);
v___x_213_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_197_, v_options_193_, v___x_212_);
if (v___x_213_ == 0)
{
goto v___jp_206_;
}
else
{
lean_object* v___y_214_; uint8_t v___y_215_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_getVar___redArg(v_x_177_, v_a_181_, v_a_189_);
v___y_214_ = _res.v0;
v___y_215_ = _res.v1;
}
if (v___y_215_ == 0)
{
lean_object* v___y_216_; uint8_t v___y_217_; 
lean_inc_ref(v_c_u2081_178_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_pp___redArg(v_c_u2081_178_, v_a_181_, v_a_189_);
v___y_216_ = _res.v0;
v___y_217_ = _res.v1;
}
if (v___y_217_ == 0)
{
lean_object* v___y_218_; uint8_t v___y_219_; 
lean_inc_ref(v_c_u2082_180_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_pp___redArg(v_c_u2082_180_, v_a_181_, v_a_189_);
v___y_218_ = _res.v0;
v___y_219_ = _res.v1;
}
if (v___y_219_ == 0)
{
lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; lean_object* v___y_226_; uint8_t v___y_227_; 
v___x_220_ = l_Lean_MessageData_ofExpr(v___y_214_);
v___x_221_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__9, &l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__9_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__9);
v___x_222_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_222_, 0, v___x_220_);
lean_ctor_set(v___x_222_, 1, v___x_221_);
v___x_223_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_223_, 0, v___x_222_);
lean_ctor_set(v___x_223_, 1, v___y_216_);
v___x_224_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_224_, 0, v___x_223_);
lean_ctor_set(v___x_224_, 1, v___x_221_);
v___x_225_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_225_, 0, v___x_224_);
lean_ctor_set(v___x_225_, 1, v___y_218_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq_spec__0___redArg(v_cls_211_, v___x_225_, v_a_187_, v_a_188_, v_a_189_, v_a_190_);
v___y_226_ = _res.v0;
v___y_227_ = _res.v1;
}
if (v___y_227_ == 0)
{
lean_dec(v___y_226_);
goto v___jp_206_;
}
else
{
uint8_t v_tag_228_; 
lean_dec_ref(v_p_205_);
lean_dec(v_d_201_);
lean_dec_ref(v_c_u2082_180_);
lean_dec_ref(v_c_u2081_178_);
lean_dec(v_x_177_);
v_tag_228_ = 1;
struct lean_results_1 _res = {v___y_226_, v_tag_228_};
return _res;
}
}
else
{
uint8_t v_tag_229_; 
lean_dec(v___y_216_);
lean_dec(v___y_214_);
lean_dec_ref(v_p_205_);
lean_dec(v_d_201_);
lean_dec_ref(v_c_u2082_180_);
lean_dec_ref(v_c_u2081_178_);
lean_dec(v_x_177_);
v_tag_229_ = 1;
struct lean_results_1 _res = {v___y_218_, v_tag_229_};
return _res;
}
}
else
{
uint8_t v_tag_230_; 
lean_dec(v___y_214_);
lean_dec_ref(v_p_205_);
lean_dec(v_d_201_);
lean_dec_ref(v_c_u2082_180_);
lean_dec_ref(v_c_u2081_178_);
lean_dec(v_x_177_);
v_tag_230_ = 1;
struct lean_results_1 _res = {v___y_216_, v_tag_230_};
return _res;
}
}
else
{
uint8_t v_tag_231_; 
lean_dec_ref(v_p_205_);
lean_dec(v_d_201_);
lean_dec_ref(v_c_u2082_180_);
lean_dec_ref(v_c_u2081_178_);
lean_dec(v_x_177_);
v_tag_231_ = 1;
struct lean_results_1 _res = {v___y_214_, v_tag_231_};
return _res;
}
}
}
v___jp_206_:
{
lean_object* v___x_207_; lean_object* v___x_208_; lean_object* v___x_209_; uint8_t v_tag_210_; 
v___x_207_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_207_, 0, v_x_177_);
lean_ctor_set(v___x_207_, 1, v_c_u2081_178_);
lean_ctor_set(v___x_207_, 2, v_c_u2082_180_);
v___x_208_ = lean_box(0);
v___x_209_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_209_, 0, v_d_201_);
lean_ctor_set(v___x_209_, 1, v_p_205_);
lean_ctor_set(v___x_209_, 2, v___x_207_);
lean_ctor_set(v___x_209_, 3, v___x_208_);
v_tag_210_ = 0;
struct lean_results_1 _res = {v___x_209_, v_tag_210_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___boxed(lean_object* v_a_232_, lean_object* v_x_233_, lean_object* v_c_u2081_234_, lean_object* v_b_235_, lean_object* v_c_u2082_236_, lean_object* v_a_237_, lean_object* v_a_238_, lean_object* v_a_239_, lean_object* v_a_240_, lean_object* v_a_241_, lean_object* v_a_242_, lean_object* v_a_243_, lean_object* v_a_244_, lean_object* v_a_245_, lean_object* v_a_246_, lean_object* v_a_247_){
_start:
{
lean_object* v_res_248_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq(v_a_232_, v_x_233_, v_c_u2081_234_, v_b_235_, v_c_u2082_236_, v_a_237_, v_a_238_, v_a_239_, v_a_240_, v_a_241_, v_a_242_, v_a_243_, v_a_244_, v_a_245_, v_a_246_);
v_res_248_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_248_, 0, _res.v0);
}
lean_dec(v_a_246_);
lean_dec_ref(v_a_245_);
lean_dec(v_a_244_);
lean_dec_ref(v_a_243_);
lean_dec(v_a_242_);
lean_dec_ref(v_a_241_);
lean_dec(v_a_240_);
lean_dec_ref(v_a_239_);
lean_dec(v_a_238_);
lean_dec(v_a_237_);
lean_dec(v_b_235_);
lean_dec(v_a_232_);
return v_res_248_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq_spec__0(lean_object* v_cls_249_, lean_object* v_msg_250_, lean_object* v___y_251_, lean_object* v___y_252_, lean_object* v___y_253_, lean_object* v___y_254_, lean_object* v___y_255_, lean_object* v___y_256_, lean_object* v___y_257_, lean_object* v___y_258_, lean_object* v___y_259_, lean_object* v___y_260_){
_start:
{
return l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq_spec__0___redArg(v_cls_249_, v_msg_250_, v___y_257_, v___y_258_, v___y_259_, v___y_260_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq_spec__0___boxed(lean_object* v_cls_264_, lean_object* v_msg_265_, lean_object* v___y_266_, lean_object* v___y_267_, lean_object* v___y_268_, lean_object* v___y_269_, lean_object* v___y_270_, lean_object* v___y_271_, lean_object* v___y_272_, lean_object* v___y_273_, lean_object* v___y_274_, lean_object* v___y_275_, lean_object* v___y_276_){
_start:
{
lean_object* v_res_277_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq_spec__0(v_cls_264_, v_msg_265_, v___y_266_, v___y_267_, v___y_268_, v___y_269_, v___y_270_, v___y_271_, v___y_272_, v___y_273_, v___y_274_, v___y_275_);
v_res_277_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_277_, 0, _res.v0);
}
lean_dec(v___y_275_);
lean_dec_ref(v___y_274_);
lean_dec(v___y_273_);
lean_dec_ref(v___y_272_);
lean_dec(v___y_271_);
lean_dec_ref(v___y_270_);
lean_dec(v___y_269_);
lean_dec_ref(v___y_268_);
lean_dec(v___y_267_);
lean_dec(v___y_266_);
return v_res_277_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_283_; lean_object* v___x_284_; 
v___x_283_ = l_Lean_maxRecDepthErrorMessage;
v___x_284_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_284_, 0, v___x_283_);
return v___x_284_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts_spec__0___redArg___closed__4(void){
_start:
{
lean_object* v___x_285_; lean_object* v___x_286_; 
v___x_285_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts_spec__0___redArg___closed__3, &l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts_spec__0___redArg___closed__3_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts_spec__0___redArg___closed__3);
v___x_286_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_286_, 0, v___x_285_);
return v___x_286_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts_spec__0___redArg___closed__5(void){
_start:
{
lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; 
v___x_287_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts_spec__0___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts_spec__0___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts_spec__0___redArg___closed__4);
v___x_288_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts_spec__0___redArg___closed__2));
v___x_289_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_289_, 0, v___x_288_);
lean_ctor_set(v___x_289_, 1, v___x_287_);
return v___x_289_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts_spec__0___redArg(lean_object* v_ref_290_){
_start:
{
lean_object* v___x_292_; lean_object* v___x_293_; uint8_t v_tag_294_; 
v___x_292_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts_spec__0___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts_spec__0___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts_spec__0___redArg___closed__5);
v___x_293_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_293_, 0, v_ref_290_);
lean_ctor_set(v___x_293_, 1, v___x_292_);
v_tag_294_ = 1;
struct lean_results_1 _res = {v___x_293_, v_tag_294_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts_spec__0___redArg___boxed(lean_object* v_ref_295_, lean_object* v___y_296_){
_start:
{
lean_object* v_res_297_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts_spec__0___redArg(v_ref_295_);
v_res_297_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_297_, 0, _res.v0);
}
return v_res_297_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts_spec__0(lean_object* v_00_u03b1_298_, lean_object* v_ref_299_, lean_object* v___y_300_, lean_object* v___y_301_, lean_object* v___y_302_, lean_object* v___y_303_, lean_object* v___y_304_, lean_object* v___y_305_, lean_object* v___y_306_, lean_object* v___y_307_, lean_object* v___y_308_, lean_object* v___y_309_){
_start:
{
return l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts_spec__0___redArg(v_ref_299_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts_spec__0___boxed(lean_object* v_00_u03b1_313_, lean_object* v_ref_314_, lean_object* v___y_315_, lean_object* v___y_316_, lean_object* v___y_317_, lean_object* v___y_318_, lean_object* v___y_319_, lean_object* v___y_320_, lean_object* v___y_321_, lean_object* v___y_322_, lean_object* v___y_323_, lean_object* v___y_324_, lean_object* v___y_325_){
_start:
{
lean_object* v_res_326_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts_spec__0(v_00_u03b1_313_, v_ref_314_, v___y_315_, v___y_316_, v___y_317_, v___y_318_, v___y_319_, v___y_320_, v___y_321_, v___y_322_, v___y_323_, v___y_324_);
v_res_326_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_326_, 0, _res.v0);
}
lean_dec(v___y_324_);
lean_dec_ref(v___y_323_);
lean_dec(v___y_322_);
lean_dec_ref(v___y_321_);
lean_dec(v___y_320_);
lean_dec_ref(v___y_319_);
lean_dec(v___y_318_);
lean_dec_ref(v___y_317_);
lean_dec(v___y_316_);
lean_dec(v___y_315_);
return v_res_326_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts(lean_object* v_c_327_, lean_object* v_a_328_, lean_object* v_a_329_, lean_object* v_a_330_, lean_object* v_a_331_, lean_object* v_a_332_, lean_object* v_a_333_, lean_object* v_a_334_, lean_object* v_a_335_, lean_object* v_a_336_, lean_object* v_a_337_){
_start:
{
lean_object* v_p_339_; lean_object* v_toCold_340_; lean_object* v_currRecDepth_341_; lean_object* v_ref_342_; uint16_t v_optionFlags_343_; uint8_t v_suppressElabErrors_344_; uint8_t v_checkDeprecated_345_; uint8_t v_isRecordingDeps_346_; lean_object* v_maxRecDepth_366_; lean_object* v___x_367_; uint8_t v___x_368_; 
v_p_339_ = lean_ctor_get(v_c_327_, 1);
v_toCold_340_ = lean_ctor_get(v_a_336_, 0);
lean_inc_ref(v_toCold_340_);
v_currRecDepth_341_ = lean_ctor_get(v_a_336_, 1);
lean_inc(v_currRecDepth_341_);
v_ref_342_ = lean_ctor_get(v_a_336_, 2);
lean_inc(v_ref_342_);
v_optionFlags_343_ = lean_ctor_get_uint16(v_a_336_, sizeof(void*)*3);
v_suppressElabErrors_344_ = lean_ctor_get_uint8(v_a_336_, sizeof(void*)*3 + 2);
v_checkDeprecated_345_ = lean_ctor_get_uint8(v_a_336_, sizeof(void*)*3 + 3);
v_isRecordingDeps_346_ = lean_ctor_get_uint8(v_a_336_, sizeof(void*)*3 + 4);
lean_dec_ref(v_a_336_);
v_maxRecDepth_366_ = lean_ctor_get(v_toCold_340_, 3);
v___x_367_ = lean_unsigned_to_nat(0u);
v___x_368_ = lean_nat_dec_eq(v_maxRecDepth_366_, v___x_367_);
if (v___x_368_ == 0)
{
uint8_t v___x_369_; 
v___x_369_ = lean_nat_dec_eq(v_currRecDepth_341_, v_maxRecDepth_366_);
if (v___x_369_ == 0)
{
goto v___jp_347_;
}
else
{
lean_dec(v_currRecDepth_341_);
lean_dec_ref(v_toCold_340_);
lean_dec_ref(v_c_327_);
return l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts_spec__0___redArg(v_ref_342_);
}
}
else
{
goto v___jp_347_;
}
v___jp_347_:
{
lean_object* v___x_348_; lean_object* v___x_349_; lean_object* v___x_350_; lean_object* v___y_351_; uint8_t v___y_352_; 
v___x_348_ = lean_unsigned_to_nat(1u);
v___x_349_ = lean_nat_add(v_currRecDepth_341_, v___x_348_);
lean_dec(v_currRecDepth_341_);
v___x_350_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_350_, 0, v_toCold_340_);
lean_ctor_set(v___x_350_, 1, v___x_349_);
lean_ctor_set(v___x_350_, 2, v_ref_342_);
lean_ctor_set_uint16(v___x_350_, sizeof(void*)*3, v_optionFlags_343_);
lean_ctor_set_uint8(v___x_350_, sizeof(void*)*3 + 2, v_suppressElabErrors_344_);
lean_ctor_set_uint8(v___x_350_, sizeof(void*)*3 + 3, v_checkDeprecated_345_);
lean_ctor_set_uint8(v___x_350_, sizeof(void*)*3 + 4, v_isRecordingDeps_346_);
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_findVarToSubst___redArg(v_p_339_, v_a_328_, v___x_350_);
v___y_351_ = _res.v0;
v___y_352_ = _res.v1;
}
if (v___y_352_ == 0)
{
if (lean_obj_tag(v___y_351_) == 1)
{
lean_object* v_val_353_; lean_object* v_snd_354_; lean_object* v_snd_355_; lean_object* v_fst_356_; lean_object* v_fst_357_; lean_object* v_p_358_; lean_object* v___x_359_; lean_object* v___y_360_; uint8_t v___y_361_; 
v_val_353_ = lean_ctor_get(v___y_351_, 0);
lean_inc(v_val_353_);
lean_dec_ref_known(v___y_351_, 1);
v_snd_354_ = lean_ctor_get(v_val_353_, 1);
lean_inc(v_snd_354_);
v_snd_355_ = lean_ctor_get(v_snd_354_, 1);
lean_inc(v_snd_355_);
v_fst_356_ = lean_ctor_get(v_val_353_, 0);
lean_inc(v_fst_356_);
lean_dec(v_val_353_);
v_fst_357_ = lean_ctor_get(v_snd_354_, 0);
lean_inc(v_fst_357_);
lean_dec(v_snd_354_);
v_p_358_ = lean_ctor_get(v_snd_355_, 0);
v___x_359_ = l_Int_Internal_Linear_Poly_coeff(v_p_358_, v_fst_357_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq(v___x_359_, v_fst_357_, v_snd_355_, v_fst_356_, v_c_327_, v_a_328_, v_a_329_, v_a_330_, v_a_331_, v_a_332_, v_a_333_, v_a_334_, v_a_335_, v___x_350_, v_a_337_);
v___y_360_ = _res.v0;
v___y_361_ = _res.v1;
}
lean_dec(v_fst_356_);
lean_dec(v___x_359_);
if (v___y_361_ == 0)
{
v_c_327_ = v___y_360_;
v_a_336_ = v___x_350_;
goto _start;
}
else
{
lean_dec_ref_known(v___x_350_, 3);
struct lean_results_1 _res = {v___y_360_, v___y_361_};
return _res;
}
}
else
{
uint8_t v_tag_364_; 
lean_dec(v___y_351_);
lean_dec_ref_known(v___x_350_, 3);
v_tag_364_ = 0;
struct lean_results_1 _res = {v_c_327_, v_tag_364_};
return _res;
}
}
else
{
uint8_t v_tag_365_; 
lean_dec_ref_known(v___x_350_, 3);
lean_dec_ref(v_c_327_);
v_tag_365_ = 1;
struct lean_results_1 _res = {v___y_351_, v_tag_365_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts___boxed(lean_object* v_c_372_, lean_object* v_a_373_, lean_object* v_a_374_, lean_object* v_a_375_, lean_object* v_a_376_, lean_object* v_a_377_, lean_object* v_a_378_, lean_object* v_a_379_, lean_object* v_a_380_, lean_object* v_a_381_, lean_object* v_a_382_, lean_object* v_a_383_){
_start:
{
lean_object* v_res_384_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts(v_c_372_, v_a_373_, v_a_374_, v_a_375_, v_a_376_, v_a_377_, v_a_378_, v_a_379_, v_a_380_, v_a_381_, v_a_382_);
v_res_384_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_384_, 0, _res.v0);
}
lean_dec(v_a_382_);
lean_dec(v_a_380_);
lean_dec_ref(v_a_379_);
lean_dec(v_a_378_);
lean_dec_ref(v_a_377_);
lean_dec(v_a_376_);
lean_dec_ref(v_a_375_);
lean_dec(v_a_374_);
lean_dec(v_a_373_);
return v_res_384_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert___lam__0(lean_object* v_a_385_, lean_object* v_v_386_, lean_object* v_s_387_){
_start:
{
lean_object* v_vars_388_; lean_object* v_varMap_389_; lean_object* v_varsHistory_390_; lean_object* v_natToIntMap_391_; lean_object* v_natDef_392_; lean_object* v_dvds_393_; lean_object* v_lowers_394_; lean_object* v_uppers_395_; lean_object* v_diseqs_396_; lean_object* v_elimEqs_397_; lean_object* v_active_398_; lean_object* v_elimStack_399_; lean_object* v_occurs_400_; lean_object* v_assignment_401_; lean_object* v_nextCnstrId_402_; uint8_t v_caseSplits_403_; lean_object* v_steps_404_; lean_object* v_penalties_405_; lean_object* v_numReorderRequests_406_; lean_object* v_conflict_x3f_407_; lean_object* v_diseqSplits_408_; lean_object* v_divMod_409_; uint8_t v_usedCommRing_410_; lean_object* v_nonlinearOccs_411_; lean_object* v___x_413_; uint8_t v_isShared_414_; uint8_t v_isSharedCheck_420_; 
v_vars_388_ = lean_ctor_get(v_s_387_, 0);
v_varMap_389_ = lean_ctor_get(v_s_387_, 1);
v_varsHistory_390_ = lean_ctor_get(v_s_387_, 2);
v_natToIntMap_391_ = lean_ctor_get(v_s_387_, 3);
v_natDef_392_ = lean_ctor_get(v_s_387_, 4);
v_dvds_393_ = lean_ctor_get(v_s_387_, 5);
v_lowers_394_ = lean_ctor_get(v_s_387_, 6);
v_uppers_395_ = lean_ctor_get(v_s_387_, 7);
v_diseqs_396_ = lean_ctor_get(v_s_387_, 8);
v_elimEqs_397_ = lean_ctor_get(v_s_387_, 9);
v_active_398_ = lean_ctor_get(v_s_387_, 10);
v_elimStack_399_ = lean_ctor_get(v_s_387_, 11);
v_occurs_400_ = lean_ctor_get(v_s_387_, 12);
v_assignment_401_ = lean_ctor_get(v_s_387_, 13);
v_nextCnstrId_402_ = lean_ctor_get(v_s_387_, 14);
v_caseSplits_403_ = lean_ctor_get_uint8(v_s_387_, sizeof(void*)*22);
v_steps_404_ = lean_ctor_get(v_s_387_, 15);
v_penalties_405_ = lean_ctor_get(v_s_387_, 16);
v_numReorderRequests_406_ = lean_ctor_get(v_s_387_, 17);
v_conflict_x3f_407_ = lean_ctor_get(v_s_387_, 18);
v_diseqSplits_408_ = lean_ctor_get(v_s_387_, 19);
v_divMod_409_ = lean_ctor_get(v_s_387_, 20);
v_usedCommRing_410_ = lean_ctor_get_uint8(v_s_387_, sizeof(void*)*22 + 1);
v_nonlinearOccs_411_ = lean_ctor_get(v_s_387_, 21);
v_isSharedCheck_420_ = !lean_is_exclusive(v_s_387_);
if (v_isSharedCheck_420_ == 0)
{
v___x_413_ = v_s_387_;
v_isShared_414_ = v_isSharedCheck_420_;
goto v_resetjp_412_;
}
else
{
lean_inc(v_nonlinearOccs_411_);
lean_inc(v_divMod_409_);
lean_inc(v_diseqSplits_408_);
lean_inc(v_conflict_x3f_407_);
lean_inc(v_numReorderRequests_406_);
lean_inc(v_penalties_405_);
lean_inc(v_steps_404_);
lean_inc(v_nextCnstrId_402_);
lean_inc(v_assignment_401_);
lean_inc(v_occurs_400_);
lean_inc(v_elimStack_399_);
lean_inc(v_active_398_);
lean_inc(v_elimEqs_397_);
lean_inc(v_diseqs_396_);
lean_inc(v_uppers_395_);
lean_inc(v_lowers_394_);
lean_inc(v_dvds_393_);
lean_inc(v_natDef_392_);
lean_inc(v_natToIntMap_391_);
lean_inc(v_varsHistory_390_);
lean_inc(v_varMap_389_);
lean_inc(v_vars_388_);
lean_dec(v_s_387_);
v___x_413_ = lean_box(0);
v_isShared_414_ = v_isSharedCheck_420_;
goto v_resetjp_412_;
}
v_resetjp_412_:
{
lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___x_418_; 
v___x_415_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_415_, 0, v_a_385_);
v___x_416_ = l_Lean_PersistentArray_set___redArg(v_dvds_393_, v_v_386_, v___x_415_);
if (v_isShared_414_ == 0)
{
lean_ctor_set(v___x_413_, 5, v___x_416_);
v___x_418_ = v___x_413_;
goto v_reusejp_417_;
}
else
{
lean_object* v_reuseFailAlloc_419_; 
v_reuseFailAlloc_419_ = lean_alloc_ctor(0, 22, 2);
lean_ctor_set(v_reuseFailAlloc_419_, 0, v_vars_388_);
lean_ctor_set(v_reuseFailAlloc_419_, 1, v_varMap_389_);
lean_ctor_set(v_reuseFailAlloc_419_, 2, v_varsHistory_390_);
lean_ctor_set(v_reuseFailAlloc_419_, 3, v_natToIntMap_391_);
lean_ctor_set(v_reuseFailAlloc_419_, 4, v_natDef_392_);
lean_ctor_set(v_reuseFailAlloc_419_, 5, v___x_416_);
lean_ctor_set(v_reuseFailAlloc_419_, 6, v_lowers_394_);
lean_ctor_set(v_reuseFailAlloc_419_, 7, v_uppers_395_);
lean_ctor_set(v_reuseFailAlloc_419_, 8, v_diseqs_396_);
lean_ctor_set(v_reuseFailAlloc_419_, 9, v_elimEqs_397_);
lean_ctor_set(v_reuseFailAlloc_419_, 10, v_active_398_);
lean_ctor_set(v_reuseFailAlloc_419_, 11, v_elimStack_399_);
lean_ctor_set(v_reuseFailAlloc_419_, 12, v_occurs_400_);
lean_ctor_set(v_reuseFailAlloc_419_, 13, v_assignment_401_);
lean_ctor_set(v_reuseFailAlloc_419_, 14, v_nextCnstrId_402_);
lean_ctor_set(v_reuseFailAlloc_419_, 15, v_steps_404_);
lean_ctor_set(v_reuseFailAlloc_419_, 16, v_penalties_405_);
lean_ctor_set(v_reuseFailAlloc_419_, 17, v_numReorderRequests_406_);
lean_ctor_set(v_reuseFailAlloc_419_, 18, v_conflict_x3f_407_);
lean_ctor_set(v_reuseFailAlloc_419_, 19, v_diseqSplits_408_);
lean_ctor_set(v_reuseFailAlloc_419_, 20, v_divMod_409_);
lean_ctor_set(v_reuseFailAlloc_419_, 21, v_nonlinearOccs_411_);
lean_ctor_set_uint8(v_reuseFailAlloc_419_, sizeof(void*)*22, v_caseSplits_403_);
lean_ctor_set_uint8(v_reuseFailAlloc_419_, sizeof(void*)*22 + 1, v_usedCommRing_410_);
v___x_418_ = v_reuseFailAlloc_419_;
goto v_reusejp_417_;
}
v_reusejp_417_:
{
return v___x_418_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert___lam__0___boxed(lean_object* v_a_421_, lean_object* v_v_422_, lean_object* v_s_423_){
_start:
{
lean_object* v_res_424_; 
v_res_424_ = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert___lam__0(v_a_421_, v_v_422_, v_s_423_);
lean_dec(v_v_422_);
return v_res_424_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert___lam__1(lean_object* v_v_425_, lean_object* v_s_426_){
_start:
{
lean_object* v_vars_427_; lean_object* v_varMap_428_; lean_object* v_varsHistory_429_; lean_object* v_natToIntMap_430_; lean_object* v_natDef_431_; lean_object* v_dvds_432_; lean_object* v_lowers_433_; lean_object* v_uppers_434_; lean_object* v_diseqs_435_; lean_object* v_elimEqs_436_; lean_object* v_active_437_; lean_object* v_elimStack_438_; lean_object* v_occurs_439_; lean_object* v_assignment_440_; lean_object* v_nextCnstrId_441_; uint8_t v_caseSplits_442_; lean_object* v_steps_443_; lean_object* v_penalties_444_; lean_object* v_numReorderRequests_445_; lean_object* v_conflict_x3f_446_; lean_object* v_diseqSplits_447_; lean_object* v_divMod_448_; uint8_t v_usedCommRing_449_; lean_object* v_nonlinearOccs_450_; lean_object* v___x_452_; uint8_t v_isShared_453_; uint8_t v_isSharedCheck_459_; 
v_vars_427_ = lean_ctor_get(v_s_426_, 0);
v_varMap_428_ = lean_ctor_get(v_s_426_, 1);
v_varsHistory_429_ = lean_ctor_get(v_s_426_, 2);
v_natToIntMap_430_ = lean_ctor_get(v_s_426_, 3);
v_natDef_431_ = lean_ctor_get(v_s_426_, 4);
v_dvds_432_ = lean_ctor_get(v_s_426_, 5);
v_lowers_433_ = lean_ctor_get(v_s_426_, 6);
v_uppers_434_ = lean_ctor_get(v_s_426_, 7);
v_diseqs_435_ = lean_ctor_get(v_s_426_, 8);
v_elimEqs_436_ = lean_ctor_get(v_s_426_, 9);
v_active_437_ = lean_ctor_get(v_s_426_, 10);
v_elimStack_438_ = lean_ctor_get(v_s_426_, 11);
v_occurs_439_ = lean_ctor_get(v_s_426_, 12);
v_assignment_440_ = lean_ctor_get(v_s_426_, 13);
v_nextCnstrId_441_ = lean_ctor_get(v_s_426_, 14);
v_caseSplits_442_ = lean_ctor_get_uint8(v_s_426_, sizeof(void*)*22);
v_steps_443_ = lean_ctor_get(v_s_426_, 15);
v_penalties_444_ = lean_ctor_get(v_s_426_, 16);
v_numReorderRequests_445_ = lean_ctor_get(v_s_426_, 17);
v_conflict_x3f_446_ = lean_ctor_get(v_s_426_, 18);
v_diseqSplits_447_ = lean_ctor_get(v_s_426_, 19);
v_divMod_448_ = lean_ctor_get(v_s_426_, 20);
v_usedCommRing_449_ = lean_ctor_get_uint8(v_s_426_, sizeof(void*)*22 + 1);
v_nonlinearOccs_450_ = lean_ctor_get(v_s_426_, 21);
v_isSharedCheck_459_ = !lean_is_exclusive(v_s_426_);
if (v_isSharedCheck_459_ == 0)
{
v___x_452_ = v_s_426_;
v_isShared_453_ = v_isSharedCheck_459_;
goto v_resetjp_451_;
}
else
{
lean_inc(v_nonlinearOccs_450_);
lean_inc(v_divMod_448_);
lean_inc(v_diseqSplits_447_);
lean_inc(v_conflict_x3f_446_);
lean_inc(v_numReorderRequests_445_);
lean_inc(v_penalties_444_);
lean_inc(v_steps_443_);
lean_inc(v_nextCnstrId_441_);
lean_inc(v_assignment_440_);
lean_inc(v_occurs_439_);
lean_inc(v_elimStack_438_);
lean_inc(v_active_437_);
lean_inc(v_elimEqs_436_);
lean_inc(v_diseqs_435_);
lean_inc(v_uppers_434_);
lean_inc(v_lowers_433_);
lean_inc(v_dvds_432_);
lean_inc(v_natDef_431_);
lean_inc(v_natToIntMap_430_);
lean_inc(v_varsHistory_429_);
lean_inc(v_varMap_428_);
lean_inc(v_vars_427_);
lean_dec(v_s_426_);
v___x_452_ = lean_box(0);
v_isShared_453_ = v_isSharedCheck_459_;
goto v_resetjp_451_;
}
v_resetjp_451_:
{
lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_457_; 
v___x_454_ = lean_box(0);
v___x_455_ = l_Lean_PersistentArray_set___redArg(v_dvds_432_, v_v_425_, v___x_454_);
if (v_isShared_453_ == 0)
{
lean_ctor_set(v___x_452_, 5, v___x_455_);
v___x_457_ = v___x_452_;
goto v_reusejp_456_;
}
else
{
lean_object* v_reuseFailAlloc_458_; 
v_reuseFailAlloc_458_ = lean_alloc_ctor(0, 22, 2);
lean_ctor_set(v_reuseFailAlloc_458_, 0, v_vars_427_);
lean_ctor_set(v_reuseFailAlloc_458_, 1, v_varMap_428_);
lean_ctor_set(v_reuseFailAlloc_458_, 2, v_varsHistory_429_);
lean_ctor_set(v_reuseFailAlloc_458_, 3, v_natToIntMap_430_);
lean_ctor_set(v_reuseFailAlloc_458_, 4, v_natDef_431_);
lean_ctor_set(v_reuseFailAlloc_458_, 5, v___x_455_);
lean_ctor_set(v_reuseFailAlloc_458_, 6, v_lowers_433_);
lean_ctor_set(v_reuseFailAlloc_458_, 7, v_uppers_434_);
lean_ctor_set(v_reuseFailAlloc_458_, 8, v_diseqs_435_);
lean_ctor_set(v_reuseFailAlloc_458_, 9, v_elimEqs_436_);
lean_ctor_set(v_reuseFailAlloc_458_, 10, v_active_437_);
lean_ctor_set(v_reuseFailAlloc_458_, 11, v_elimStack_438_);
lean_ctor_set(v_reuseFailAlloc_458_, 12, v_occurs_439_);
lean_ctor_set(v_reuseFailAlloc_458_, 13, v_assignment_440_);
lean_ctor_set(v_reuseFailAlloc_458_, 14, v_nextCnstrId_441_);
lean_ctor_set(v_reuseFailAlloc_458_, 15, v_steps_443_);
lean_ctor_set(v_reuseFailAlloc_458_, 16, v_penalties_444_);
lean_ctor_set(v_reuseFailAlloc_458_, 17, v_numReorderRequests_445_);
lean_ctor_set(v_reuseFailAlloc_458_, 18, v_conflict_x3f_446_);
lean_ctor_set(v_reuseFailAlloc_458_, 19, v_diseqSplits_447_);
lean_ctor_set(v_reuseFailAlloc_458_, 20, v_divMod_448_);
lean_ctor_set(v_reuseFailAlloc_458_, 21, v_nonlinearOccs_450_);
lean_ctor_set_uint8(v_reuseFailAlloc_458_, sizeof(void*)*22, v_caseSplits_442_);
lean_ctor_set_uint8(v_reuseFailAlloc_458_, sizeof(void*)*22 + 1, v_usedCommRing_449_);
v___x_457_ = v_reuseFailAlloc_458_;
goto v_reusejp_456_;
}
v_reusejp_456_:
{
return v___x_457_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert___lam__1___boxed(lean_object* v_v_460_, lean_object* v_s_461_){
_start:
{
lean_object* v_res_462_; 
v_res_462_ = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert___lam__1(v_v_460_, v_s_461_);
lean_dec(v_v_460_);
return v_res_462_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert___closed__5(void){
_start:
{
lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; 
v___x_471_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert___closed__4));
v___x_472_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__6));
v___x_473_ = l_Lean_Name_append(v___x_472_, v___x_471_);
return v___x_473_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert(lean_object* v_c_474_, lean_object* v_a_475_, lean_object* v_a_476_, lean_object* v_a_477_, lean_object* v_a_478_, lean_object* v_a_479_, lean_object* v_a_480_, lean_object* v_a_481_, lean_object* v_a_482_, lean_object* v_a_483_, lean_object* v_a_484_){
_start:
{
lean_object* v___y_487_; lean_object* v___y_488_; lean_object* v___y_489_; lean_object* v___y_490_; lean_object* v___y_491_; lean_object* v___y_492_; lean_object* v___y_493_; lean_object* v___y_501_; lean_object* v___y_502_; lean_object* v___y_503_; lean_object* v___y_504_; lean_object* v___y_505_; lean_object* v___y_506_; lean_object* v___y_507_; lean_object* v___y_508_; lean_object* v___y_509_; lean_object* v___y_510_; lean_object* v___y_511_; lean_object* v___y_512_; lean_object* v___y_513_; lean_object* v___y_514_; lean_object* v___y_515_; lean_object* v___y_516_; lean_object* v___y_517_; lean_object* v___y_518_; lean_object* v___y_519_; lean_object* v___y_520_; lean_object* v___y_521_; lean_object* v___y_597_; lean_object* v___y_598_; lean_object* v___y_599_; lean_object* v___y_600_; lean_object* v___y_601_; lean_object* v___y_602_; lean_object* v___y_603_; lean_object* v___y_604_; lean_object* v___y_605_; lean_object* v___y_606_; lean_object* v___y_607_; lean_object* v_toCold_616_; lean_object* v_currRecDepth_617_; lean_object* v_ref_618_; uint16_t v_optionFlags_619_; uint8_t v_suppressElabErrors_620_; uint8_t v_checkDeprecated_621_; uint8_t v_isRecordingDeps_622_; lean_object* v_options_623_; lean_object* v_maxRecDepth_624_; lean_object* v_inheritedTraceOptions_625_; lean_object* v___x_626_; lean_object* v___y_628_; lean_object* v___y_629_; lean_object* v___y_630_; lean_object* v___y_631_; lean_object* v___y_632_; lean_object* v___y_633_; lean_object* v___y_634_; lean_object* v___y_635_; lean_object* v___y_636_; lean_object* v___y_637_; lean_object* v___y_638_; lean_object* v___y_639_; lean_object* v___y_640_; lean_object* v___y_641_; lean_object* v___y_642_; lean_object* v___y_643_; lean_object* v___y_644_; lean_object* v___y_645_; lean_object* v___y_646_; lean_object* v___y_656_; lean_object* v___y_657_; lean_object* v___y_658_; lean_object* v___y_659_; lean_object* v___y_660_; lean_object* v___y_661_; lean_object* v___y_662_; lean_object* v___y_663_; lean_object* v___y_664_; lean_object* v___y_665_; lean_object* v___y_666_; lean_object* v___y_667_; lean_object* v___y_668_; lean_object* v___x_749_; uint8_t v___x_750_; 
v_toCold_616_ = lean_ctor_get(v_a_483_, 0);
lean_inc_ref(v_toCold_616_);
v_currRecDepth_617_ = lean_ctor_get(v_a_483_, 1);
lean_inc(v_currRecDepth_617_);
v_ref_618_ = lean_ctor_get(v_a_483_, 2);
lean_inc(v_ref_618_);
v_optionFlags_619_ = lean_ctor_get_uint16(v_a_483_, sizeof(void*)*3);
v_suppressElabErrors_620_ = lean_ctor_get_uint8(v_a_483_, sizeof(void*)*3 + 2);
v_checkDeprecated_621_ = lean_ctor_get_uint8(v_a_483_, sizeof(void*)*3 + 3);
v_isRecordingDeps_622_ = lean_ctor_get_uint8(v_a_483_, sizeof(void*)*3 + 4);
lean_dec_ref(v_a_483_);
v_options_623_ = lean_ctor_get(v_toCold_616_, 2);
lean_inc_ref(v_options_623_);
v_maxRecDepth_624_ = lean_ctor_get(v_toCold_616_, 3);
v_inheritedTraceOptions_625_ = lean_ctor_get(v_toCold_616_, 11);
lean_inc_ref(v_inheritedTraceOptions_625_);
v___x_626_ = lean_box(0);
v___x_749_ = lean_unsigned_to_nat(0u);
v___x_750_ = lean_nat_dec_eq(v_maxRecDepth_624_, v___x_749_);
if (v___x_750_ == 0)
{
uint8_t v___x_751_; 
v___x_751_ = lean_nat_dec_eq(v_currRecDepth_617_, v_maxRecDepth_624_);
if (v___x_751_ == 0)
{
goto v___jp_727_;
}
else
{
lean_dec_ref(v_inheritedTraceOptions_625_);
lean_dec_ref(v_options_623_);
lean_dec(v_currRecDepth_617_);
lean_dec_ref(v_toCold_616_);
lean_dec_ref(v_c_474_);
return l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts_spec__0___redArg(v_ref_618_);
}
}
else
{
goto v___jp_727_;
}
v___jp_486_:
{
lean_object* v_p_494_; lean_object* v___y_495_; uint8_t v___y_496_; 
v_p_494_ = lean_ctor_get(v___y_487_, 1);
lean_inc_ref(v_p_494_);
lean_dec_ref(v___y_487_);
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_updateOccs___redArg(v_p_494_, v___y_489_, v___y_490_, v___y_491_, v___y_492_, v___y_493_);
v___y_495_ = _res.v0;
v___y_496_ = _res.v1;
}
lean_dec_ref(v___y_492_);
if (v___y_496_ == 0)
{
lean_object* v___x_497_; 
lean_dec(v___y_495_);
v___x_497_ = l_Lean_Meta_Grind_Arith_Cutsat_cutsatExt;
return l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_497_, v___y_488_, v___y_489_);
}
else
{
lean_dec_ref(v___y_488_);
struct lean_results_1 _res = {v___y_495_, v___y_496_};
return _res;
}
}
v___jp_500_:
{
if (lean_obj_tag(v___y_521_) == 1)
{
lean_object* v_val_522_; lean_object* v_p_523_; 
lean_dec(v___y_501_);
v_val_522_ = lean_ctor_get(v___y_521_, 0);
lean_inc(v_val_522_);
lean_dec_ref_known(v___y_521_, 1);
v_p_523_ = lean_ctor_get(v_val_522_, 1);
lean_inc_ref(v_p_523_);
if (lean_ptr_tag(v_p_523_) == 1)
{
lean_object* v_d_524_; lean_object* v_k_525_; lean_object* v_p_526_; lean_object* v___x_528_; uint8_t v_isShared_529_; uint8_t v_isSharedCheck_574_; 
v_d_524_ = lean_ctor_get(v_val_522_, 0);
v_k_525_ = lean_ctor_get(v_p_523_, 0);
v_p_526_ = lean_ctor_get(v_p_523_, 2);
v_isSharedCheck_574_ = !lean_is_exclusive(v_p_523_);
if (v_isSharedCheck_574_ == 0)
{
lean_object* v_unused_575_; 
v_unused_575_ = lean_ctor_get(v_p_523_, 1);
lean_dec(v_unused_575_);
v___x_528_ = v_p_523_;
v_isShared_529_ = v_isSharedCheck_574_;
goto v_resetjp_527_;
}
else
{
lean_inc(v_p_526_);
lean_inc(v_k_525_);
lean_dec(v_p_523_);
v___x_528_ = lean_box(0);
v_isShared_529_ = v_isSharedCheck_574_;
goto v_resetjp_527_;
}
v_resetjp_527_:
{
lean_object* v___x_530_; lean_object* v___x_531_; lean_object* v___x_532_; lean_object* v_snd_533_; lean_object* v_fst_534_; lean_object* v___x_536_; uint8_t v_isShared_537_; uint8_t v_isSharedCheck_573_; 
v___x_530_ = lean_int_mul(v___y_515_, v_d_524_);
v___x_531_ = lean_int_mul(v_k_525_, v___y_517_);
v___x_532_ = l_Lean_Meta_Grind_Arith_gcdExt(v___x_530_, v___x_531_);
lean_dec(v___x_531_);
lean_dec(v___x_530_);
v_snd_533_ = lean_ctor_get(v___x_532_, 1);
v_fst_534_ = lean_ctor_get(v___x_532_, 0);
v_isSharedCheck_573_ = !lean_is_exclusive(v___x_532_);
if (v_isSharedCheck_573_ == 0)
{
v___x_536_ = v___x_532_;
v_isShared_537_ = v_isSharedCheck_573_;
goto v_resetjp_535_;
}
else
{
lean_inc(v_snd_533_);
lean_inc(v_fst_534_);
lean_dec(v___x_532_);
v___x_536_ = lean_box(0);
v_isShared_537_ = v_isSharedCheck_573_;
goto v_resetjp_535_;
}
v_resetjp_535_:
{
lean_object* v_fst_538_; lean_object* v_snd_539_; lean_object* v___x_541_; uint8_t v_isShared_542_; uint8_t v_isSharedCheck_572_; 
v_fst_538_ = lean_ctor_get(v_snd_533_, 0);
v_snd_539_ = lean_ctor_get(v_snd_533_, 1);
v_isSharedCheck_572_ = !lean_is_exclusive(v_snd_533_);
if (v_isSharedCheck_572_ == 0)
{
v___x_541_ = v_snd_533_;
v_isShared_542_ = v_isSharedCheck_572_;
goto v_resetjp_540_;
}
else
{
lean_inc(v_snd_539_);
lean_inc(v_fst_538_);
lean_dec(v_snd_533_);
v___x_541_ = lean_box(0);
v_isShared_542_ = v_isSharedCheck_572_;
goto v_resetjp_540_;
}
v_resetjp_540_:
{
lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___x_545_; lean_object* v___x_546_; lean_object* v___x_547_; lean_object* v___x_548_; lean_object* v___x_550_; 
v___x_543_ = lean_int_mul(v_fst_538_, v_d_524_);
lean_dec(v_fst_538_);
lean_inc_ref(v___y_510_);
v___x_544_ = l_Int_Internal_Linear_Poly_mul(v___y_510_, v___x_543_);
lean_dec(v___x_543_);
v___x_545_ = lean_int_mul(v_snd_539_, v___y_517_);
lean_dec(v_snd_539_);
lean_inc_ref(v_p_526_);
v___x_546_ = l_Int_Internal_Linear_Poly_mul(v_p_526_, v___x_545_);
lean_dec(v___x_545_);
v___x_547_ = lean_int_mul(v___y_517_, v_d_524_);
lean_dec(v___y_517_);
v___x_548_ = l_Int_Internal_Linear_Poly_combine(v___x_544_, v___x_546_);
lean_inc(v_fst_534_);
if (v_isShared_529_ == 0)
{
lean_ctor_set(v___x_528_, 2, v___x_548_);
lean_ctor_set(v___x_528_, 1, v___y_512_);
lean_ctor_set(v___x_528_, 0, v_fst_534_);
v___x_550_ = v___x_528_;
goto v_reusejp_549_;
}
else
{
lean_object* v_reuseFailAlloc_571_; 
v_reuseFailAlloc_571_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_571_, 0, v_fst_534_);
lean_ctor_set(v_reuseFailAlloc_571_, 1, v___y_512_);
lean_ctor_set(v_reuseFailAlloc_571_, 2, v___x_548_);
v___x_550_ = v_reuseFailAlloc_571_;
goto v_reusejp_549_;
}
v_reusejp_549_:
{
lean_object* v___x_552_; 
lean_inc(v_val_522_);
lean_inc_ref(v___y_513_);
if (v_isShared_542_ == 0)
{
lean_ctor_set_tag(v___x_541_, 5);
lean_ctor_set(v___x_541_, 1, v_val_522_);
lean_ctor_set(v___x_541_, 0, v___y_513_);
v___x_552_ = v___x_541_;
goto v_reusejp_551_;
}
else
{
lean_object* v_reuseFailAlloc_570_; 
v_reuseFailAlloc_570_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_570_, 0, v___y_513_);
lean_ctor_set(v_reuseFailAlloc_570_, 1, v_val_522_);
v___x_552_ = v_reuseFailAlloc_570_;
goto v_reusejp_551_;
}
v_reusejp_551_:
{
lean_object* v___x_553_; lean_object* v___x_554_; lean_object* v___x_555_; lean_object* v___y_556_; uint8_t v___y_557_; 
v___x_553_ = lean_box(0);
v___x_554_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_554_, 0, v___x_547_);
lean_ctor_set(v___x_554_, 1, v___x_550_);
lean_ctor_set(v___x_554_, 2, v___x_552_);
lean_ctor_set(v___x_554_, 3, v___x_553_);
v___x_555_ = l_Lean_Meta_Grind_Arith_Cutsat_cutsatExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_555_, v___y_511_, v___y_520_);
v___y_556_ = _res.v0;
v___y_557_ = _res.v1;
}
if (v___y_557_ == 0)
{
lean_object* v___y_558_; uint8_t v___y_559_; 
lean_dec(v___y_556_);
lean_inc_ref(v___y_518_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert(v___x_554_, v___y_520_, v___y_505_, v___y_519_, v___y_516_, v___y_504_, v___y_508_, v___y_503_, v___y_507_, v___y_518_, v___y_502_);
v___y_558_ = _res.v0;
v___y_559_ = _res.v1;
}
if (v___y_559_ == 0)
{
lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; lean_object* v___x_565_; 
lean_dec(v___y_558_);
v___x_560_ = l_Int_Internal_Linear_Poly_mul(v___y_510_, v_k_525_);
lean_dec(v_k_525_);
v___x_561_ = lean_int_neg(v___y_515_);
lean_dec(v___y_515_);
v___x_562_ = l_Int_Internal_Linear_Poly_mul(v_p_526_, v___x_561_);
lean_dec(v___x_561_);
v___x_563_ = l_Int_Internal_Linear_Poly_combine(v___x_560_, v___x_562_);
if (v_isShared_537_ == 0)
{
lean_ctor_set_tag(v___x_536_, 6);
lean_ctor_set(v___x_536_, 1, v_val_522_);
lean_ctor_set(v___x_536_, 0, v___y_513_);
v___x_565_ = v___x_536_;
goto v_reusejp_564_;
}
else
{
lean_object* v_reuseFailAlloc_569_; 
v_reuseFailAlloc_569_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v_reuseFailAlloc_569_, 0, v___y_513_);
lean_ctor_set(v_reuseFailAlloc_569_, 1, v_val_522_);
v___x_565_ = v_reuseFailAlloc_569_;
goto v_reusejp_564_;
}
v_reusejp_564_:
{
lean_object* v___x_566_; 
v___x_566_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_566_, 0, v_fst_534_);
lean_ctor_set(v___x_566_, 1, v___x_563_);
lean_ctor_set(v___x_566_, 2, v___x_565_);
lean_ctor_set(v___x_566_, 3, v___x_553_);
v_c_474_ = v___x_566_;
v_a_475_ = v___y_520_;
v_a_476_ = v___y_505_;
v_a_477_ = v___y_519_;
v_a_478_ = v___y_516_;
v_a_479_ = v___y_504_;
v_a_480_ = v___y_508_;
v_a_481_ = v___y_503_;
v_a_482_ = v___y_507_;
v_a_483_ = v___y_518_;
v_a_484_ = v___y_502_;
goto _start;
}
}
else
{
lean_del_object(v___x_536_);
lean_dec(v_fst_534_);
lean_dec_ref(v_p_526_);
lean_dec(v_k_525_);
lean_dec(v_val_522_);
lean_dec_ref(v___y_518_);
lean_dec(v___y_515_);
lean_dec_ref(v___y_513_);
lean_dec_ref(v___y_510_);
struct lean_results_1 _res = {v___y_558_, v___y_559_};
return _res;
}
}
else
{
lean_dec_ref_known(v___x_554_, 4);
lean_del_object(v___x_536_);
lean_dec(v_fst_534_);
lean_dec_ref(v_p_526_);
lean_dec(v_k_525_);
lean_dec(v_val_522_);
lean_dec_ref(v___y_518_);
lean_dec(v___y_515_);
lean_dec_ref(v___y_513_);
lean_dec_ref(v___y_510_);
struct lean_results_1 _res = {v___y_556_, v___y_557_};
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
lean_object* v___y_576_; uint8_t v___y_577_; 
lean_dec_ref(v_p_523_);
lean_dec(v___y_517_);
lean_dec(v___y_515_);
lean_dec_ref(v___y_513_);
lean_dec(v___y_512_);
lean_dec_ref(v___y_511_);
lean_dec_ref(v___y_510_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected___redArg(v_val_522_, v___y_520_, v___y_505_, v___y_519_, v___y_516_, v___y_504_, v___y_508_, v___y_503_, v___y_507_, v___y_518_, v___y_502_);
v___y_576_ = _res.v0;
v___y_577_ = _res.v1;
}
lean_dec_ref(v___y_518_);
struct lean_results_1 _res = {v___y_576_, v___y_577_};
return _res;
}
}
else
{
lean_object* v___y_578_; uint8_t v___y_579_; 
lean_dec(v___y_521_);
lean_dec(v___y_517_);
lean_dec(v___y_515_);
lean_dec(v___y_512_);
lean_dec_ref(v___y_511_);
lean_dec_ref(v___y_510_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_markStored___redArg(v___y_513_, v___y_520_);
v___y_578_ = _res.v0;
v___y_579_ = _res.v1;
}
if (v___y_579_ == 0)
{
lean_object* v_toCold_580_; lean_object* v_options_581_; lean_object* v_inheritedTraceOptions_582_; uint8_t v_hasTrace_583_; lean_object* v___f_584_; 
v_toCold_580_ = lean_ctor_get(v___y_518_, 0);
v_options_581_ = lean_ctor_get(v_toCold_580_, 2);
v_inheritedTraceOptions_582_ = lean_ctor_get(v_toCold_580_, 11);
v_hasTrace_583_ = lean_ctor_get_uint8(v_options_581_, sizeof(void*)*1);
lean_inc(v___y_578_);
v___f_584_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert___lam__0___boxed), 3, 2);
lean_closure_set(v___f_584_, 0, v___y_578_);
lean_closure_set(v___f_584_, 1, v___y_501_);
if (v_hasTrace_583_ == 0)
{
v___y_487_ = v___y_578_;
v___y_488_ = v___f_584_;
v___y_489_ = v___y_520_;
v___y_490_ = v___y_503_;
v___y_491_ = v___y_507_;
v___y_492_ = v___y_518_;
v___y_493_ = v___y_502_;
goto v___jp_486_;
}
else
{
lean_object* v___x_585_; lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___x_588_; uint8_t v___x_589_; 
v___x_585_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert___closed__0));
lean_inc_ref(v___y_509_);
lean_inc_ref(v___y_514_);
lean_inc_ref(v___y_506_);
v___x_586_ = l_Lean_Name_mkStr4(v___y_506_, v___y_514_, v___y_509_, v___x_585_);
v___x_587_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__6));
lean_inc(v___x_586_);
v___x_588_ = l_Lean_Name_append(v___x_587_, v___x_586_);
v___x_589_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_582_, v_options_581_, v___x_588_);
lean_dec(v___x_588_);
if (v___x_589_ == 0)
{
lean_dec(v___x_586_);
v___y_487_ = v___y_578_;
v___y_488_ = v___f_584_;
v___y_489_ = v___y_520_;
v___y_490_ = v___y_503_;
v___y_491_ = v___y_507_;
v___y_492_ = v___y_518_;
v___y_493_ = v___y_502_;
goto v___jp_486_;
}
else
{
lean_object* v___y_590_; uint8_t v___y_591_; 
lean_inc(v___y_578_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_pp___redArg(v___y_578_, v___y_520_, v___y_518_);
v___y_590_ = _res.v0;
v___y_591_ = _res.v1;
}
if (v___y_591_ == 0)
{
lean_object* v___y_592_; uint8_t v___y_593_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq_spec__0___redArg(v___x_586_, v___y_590_, v___y_503_, v___y_507_, v___y_518_, v___y_502_);
v___y_592_ = _res.v0;
v___y_593_ = _res.v1;
}
if (v___y_593_ == 0)
{
lean_dec(v___y_592_);
v___y_487_ = v___y_578_;
v___y_488_ = v___f_584_;
v___y_489_ = v___y_520_;
v___y_490_ = v___y_503_;
v___y_491_ = v___y_507_;
v___y_492_ = v___y_518_;
v___y_493_ = v___y_502_;
goto v___jp_486_;
}
else
{
lean_dec_ref(v___f_584_);
lean_dec(v___y_578_);
lean_dec_ref(v___y_518_);
struct lean_results_1 _res = {v___y_592_, v___y_593_};
return _res;
}
}
else
{
uint8_t v_tag_594_; 
lean_dec(v___x_586_);
lean_dec_ref(v___f_584_);
lean_dec(v___y_578_);
lean_dec_ref(v___y_518_);
v_tag_594_ = 1;
struct lean_results_1 _res = {v___y_590_, v_tag_594_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_595_; 
lean_dec_ref(v___y_518_);
lean_dec(v___y_501_);
v_tag_595_ = 1;
struct lean_results_1 _res = {v___y_578_, v_tag_595_};
return _res;
}
}
}
v___jp_596_:
{
lean_object* v___x_608_; lean_object* v___y_609_; uint8_t v___y_610_; 
v___x_608_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_608_, 0, v___y_597_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_setInconsistent(v___x_608_, v___y_598_, v___y_599_, v___y_600_, v___y_601_, v___y_602_, v___y_603_, v___y_604_, v___y_605_, v___y_606_, v___y_607_);
v___y_609_ = _res.v0;
v___y_610_ = _res.v1;
}
lean_dec_ref(v___y_606_);
if (v___y_610_ == 0)
{
lean_object* v___x_611_; uint8_t v_tag_612_; 
lean_dec(v___y_609_);
v___x_611_ = lean_box(0);
v_tag_612_ = 0;
struct lean_results_1 _res = {v___x_611_, v_tag_612_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_609_, v___y_610_};
return _res;
}
}
v___jp_613_:
{
lean_object* v___x_614_; uint8_t v_tag_615_; 
v___x_614_ = lean_box(0);
v_tag_615_ = 0;
struct lean_results_1 _res = {v___x_614_, v_tag_615_};
return _res;
}
v___jp_627_:
{
lean_object* v___y_647_; uint8_t v___y_648_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v___y_637_, v___y_645_);
v___y_647_ = _res.v0;
v___y_648_ = _res.v1;
}
if (v___y_648_ == 0)
{
lean_object* v_dvds_649_; lean_object* v_size_650_; uint8_t v___x_651_; 
v_dvds_649_ = lean_ctor_get(v___y_647_, 5);
lean_inc_ref(v_dvds_649_);
lean_dec(v___y_647_);
v_size_650_ = lean_ctor_get(v_dvds_649_, 2);
v___x_651_ = lean_nat_dec_lt(v___y_629_, v_size_650_);
if (v___x_651_ == 0)
{
lean_object* v___x_652_; 
lean_dec_ref(v_dvds_649_);
v___x_652_ = l_outOfBounds___redArg(v___x_626_);
lean_inc(v___y_629_);
v___y_501_ = v___y_629_;
v___y_502_ = v___y_646_;
v___y_503_ = v___y_643_;
v___y_504_ = v___y_641_;
v___y_505_ = v___y_638_;
v___y_506_ = v___y_635_;
v___y_507_ = v___y_644_;
v___y_508_ = v___y_642_;
v___y_509_ = v___y_631_;
v___y_510_ = v___y_628_;
v___y_511_ = v___y_632_;
v___y_512_ = v___y_629_;
v___y_513_ = v___y_633_;
v___y_514_ = v___y_634_;
v___y_515_ = v___y_630_;
v___y_516_ = v___y_640_;
v___y_517_ = v___y_636_;
v___y_518_ = v___y_645_;
v___y_519_ = v___y_639_;
v___y_520_ = v___y_637_;
v___y_521_ = v___x_652_;
goto v___jp_500_;
}
else
{
lean_object* v___x_653_; 
v___x_653_ = l_Lean_PersistentArray_get_x21___redArg(v___x_626_, v_dvds_649_, v___y_629_);
lean_dec_ref(v_dvds_649_);
lean_inc(v___y_629_);
v___y_501_ = v___y_629_;
v___y_502_ = v___y_646_;
v___y_503_ = v___y_643_;
v___y_504_ = v___y_641_;
v___y_505_ = v___y_638_;
v___y_506_ = v___y_635_;
v___y_507_ = v___y_644_;
v___y_508_ = v___y_642_;
v___y_509_ = v___y_631_;
v___y_510_ = v___y_628_;
v___y_511_ = v___y_632_;
v___y_512_ = v___y_629_;
v___y_513_ = v___y_633_;
v___y_514_ = v___y_634_;
v___y_515_ = v___y_630_;
v___y_516_ = v___y_640_;
v___y_517_ = v___y_636_;
v___y_518_ = v___y_645_;
v___y_519_ = v___y_639_;
v___y_520_ = v___y_637_;
v___y_521_ = v___x_653_;
goto v___jp_500_;
}
}
else
{
uint8_t v_tag_654_; 
lean_dec_ref(v___y_645_);
lean_dec(v___y_636_);
lean_dec_ref(v___y_633_);
lean_dec_ref(v___y_632_);
lean_dec(v___y_630_);
lean_dec(v___y_629_);
lean_dec_ref(v___y_628_);
v_tag_654_ = 1;
struct lean_results_1 _res = {v___y_647_, v_tag_654_};
return _res;
}
}
v___jp_655_:
{
lean_object* v___x_669_; lean_object* v___y_670_; uint8_t v___y_671_; 
v___x_669_ = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_norm(v_c_474_);
lean_inc_ref(v___y_667_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applySubsts(v___x_669_, v___y_659_, v___y_660_, v___y_661_, v___y_662_, v___y_663_, v___y_664_, v___y_665_, v___y_666_, v___y_667_, v___y_668_);
v___y_670_ = _res.v0;
v___y_671_ = _res.v1;
}
if (v___y_671_ == 0)
{
lean_object* v___x_672_; lean_object* v_d_673_; lean_object* v_p_674_; uint8_t v___x_675_; 
v___x_672_ = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_norm(v___y_670_);
v_d_673_ = lean_ctor_get(v___x_672_, 0);
v_p_674_ = lean_ctor_get(v___x_672_, 1);
lean_inc(v_d_673_);
v___x_675_ = l_Int_Internal_Linear_Poly_isUnsatDvd(v_d_673_, v_p_674_);
if (v___x_675_ == 0)
{
uint8_t v___x_676_; 
v___x_676_ = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_isTrivial(v___x_672_);
if (v___x_676_ == 0)
{
lean_object* v___x_677_; uint8_t v___x_678_; 
v___x_677_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_norm___closed__0, &l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_norm___closed__0_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_norm___closed__0);
v___x_678_ = lean_int_dec_eq(v_d_673_, v___x_677_);
if (v___x_678_ == 0)
{
if (lean_ptr_tag(v_p_674_) == 1)
{
lean_object* v_k_679_; lean_object* v_v_680_; lean_object* v_p_681_; lean_object* v___f_682_; lean_object* v___y_683_; uint8_t v___y_684_; 
lean_inc(v_d_673_);
v_k_679_ = lean_ctor_get(v_p_674_, 0);
lean_inc(v_k_679_);
v_v_680_ = lean_ctor_get(v_p_674_, 1);
lean_inc_n(v_v_680_, 2);
v_p_681_ = lean_ctor_get(v_p_674_, 2);
lean_inc_ref(v_p_681_);
v___f_682_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert___lam__1___boxed), 2, 1);
lean_closure_set(v___f_682_, 0, v_v_680_);
lean_inc_ref(v___x_672_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_satisfied___redArg(v___x_672_, v___y_659_, v___y_667_);
v___y_683_ = _res.v0;
v___y_684_ = _res.v1;
}
if (v___y_684_ == 0)
{
uint8_t v___x_685_; uint8_t v___x_686_; uint8_t v___x_687_; 
v___x_685_ = 0;
v___x_686_ = lean_unbox(v___y_683_);
lean_dec(v___y_683_);
v___x_687_ = l_Lean_instBEqLBool_beq(v___x_686_, v___x_685_);
if (v___x_687_ == 0)
{
v___y_628_ = v_p_681_;
v___y_629_ = v_v_680_;
v___y_630_ = v_k_679_;
v___y_631_ = v___y_656_;
v___y_632_ = v___f_682_;
v___y_633_ = v___x_672_;
v___y_634_ = v___y_657_;
v___y_635_ = v___y_658_;
v___y_636_ = v_d_673_;
v___y_637_ = v___y_659_;
v___y_638_ = v___y_660_;
v___y_639_ = v___y_661_;
v___y_640_ = v___y_662_;
v___y_641_ = v___y_663_;
v___y_642_ = v___y_664_;
v___y_643_ = v___y_665_;
v___y_644_ = v___y_666_;
v___y_645_ = v___y_667_;
v___y_646_ = v___y_668_;
goto v___jp_627_;
}
else
{
lean_object* v___y_688_; uint8_t v___y_689_; 
lean_inc(v_v_680_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_resetAssignmentFrom___redArg(v_v_680_, v___y_659_);
v___y_688_ = _res.v0;
v___y_689_ = _res.v1;
}
if (v___y_689_ == 0)
{
lean_dec(v___y_688_);
v___y_628_ = v_p_681_;
v___y_629_ = v_v_680_;
v___y_630_ = v_k_679_;
v___y_631_ = v___y_656_;
v___y_632_ = v___f_682_;
v___y_633_ = v___x_672_;
v___y_634_ = v___y_657_;
v___y_635_ = v___y_658_;
v___y_636_ = v_d_673_;
v___y_637_ = v___y_659_;
v___y_638_ = v___y_660_;
v___y_639_ = v___y_661_;
v___y_640_ = v___y_662_;
v___y_641_ = v___y_663_;
v___y_642_ = v___y_664_;
v___y_643_ = v___y_665_;
v___y_644_ = v___y_666_;
v___y_645_ = v___y_667_;
v___y_646_ = v___y_668_;
goto v___jp_627_;
}
else
{
lean_dec_ref(v___f_682_);
lean_dec_ref(v_p_681_);
lean_dec(v_v_680_);
lean_dec(v_k_679_);
lean_dec(v_d_673_);
lean_dec_ref(v___x_672_);
lean_dec_ref(v___y_667_);
struct lean_results_1 _res = {v___y_688_, v___y_689_};
return _res;
}
}
}
else
{
uint8_t v_tag_690_; 
lean_dec_ref(v___f_682_);
lean_dec_ref(v_p_681_);
lean_dec(v_v_680_);
lean_dec(v_k_679_);
lean_dec(v_d_673_);
lean_dec_ref(v___x_672_);
lean_dec_ref(v___y_667_);
v_tag_690_ = 1;
struct lean_results_1 _res = {v___y_683_, v_tag_690_};
return _res;
}
}
else
{
lean_object* v___y_691_; uint8_t v___y_692_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected___redArg(v___x_672_, v___y_659_, v___y_660_, v___y_661_, v___y_662_, v___y_663_, v___y_664_, v___y_665_, v___y_666_, v___y_667_, v___y_668_);
v___y_691_ = _res.v0;
v___y_692_ = _res.v1;
}
lean_dec_ref(v___y_667_);
struct lean_results_1 _res = {v___y_691_, v___y_692_};
return _res;
}
}
else
{
lean_object* v___x_693_; lean_object* v___x_694_; lean_object* v___x_695_; 
lean_inc_ref(v_p_674_);
v___x_693_ = lean_alloc_ctor(10, 1, 0);
lean_ctor_set(v___x_693_, 0, v___x_672_);
v___x_694_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_694_, 0, v_p_674_);
lean_ctor_set(v___x_694_, 1, v___x_693_);
lean_ctor_set(v___x_694_, 2, v___x_626_);
v___x_695_ = lean_grind_cutsat_assert_eq(v___x_694_, v___y_659_, v___y_660_, v___y_661_, v___y_662_, v___y_663_, v___y_664_, v___y_665_, v___y_666_, v___y_667_, v___y_668_);
lean_dec_ref(v___y_667_);
if (lean_ptr_tag(v___x_695_) == 0)
{
lean_object* v___x_696_; uint8_t v_tag_697_; 
lean_dec_ref_known(v___x_695_, 1);
v___x_696_ = lean_box(0);
v_tag_697_ = 0;
struct lean_results_1 _res = {v___x_696_, v_tag_697_};
return _res;
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_695_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_695_);
lean_dec_ref(v___x_695_);
return _res;
}
}
}
else
{
lean_object* v_toCold_698_; lean_object* v_options_699_; uint8_t v_hasTrace_700_; 
v_toCold_698_ = lean_ctor_get(v___y_667_, 0);
v_options_699_ = lean_ctor_get(v_toCold_698_, 2);
v_hasTrace_700_ = lean_ctor_get_uint8(v_options_699_, sizeof(void*)*1);
if (v_hasTrace_700_ == 0)
{
lean_dec_ref(v___x_672_);
lean_dec_ref(v___y_667_);
goto v___jp_613_;
}
else
{
lean_object* v_inheritedTraceOptions_701_; lean_object* v___x_702_; lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___x_705_; uint8_t v___x_706_; 
v_inheritedTraceOptions_701_ = lean_ctor_get(v_toCold_698_, 11);
v___x_702_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert___closed__1));
lean_inc_ref(v___y_656_);
lean_inc_ref(v___y_657_);
lean_inc_ref(v___y_658_);
v___x_703_ = l_Lean_Name_mkStr4(v___y_658_, v___y_657_, v___y_656_, v___x_702_);
v___x_704_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__6));
lean_inc(v___x_703_);
v___x_705_ = l_Lean_Name_append(v___x_704_, v___x_703_);
v___x_706_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_701_, v_options_699_, v___x_705_);
lean_dec(v___x_705_);
if (v___x_706_ == 0)
{
lean_dec(v___x_703_);
lean_dec_ref(v___x_672_);
lean_dec_ref(v___y_667_);
goto v___jp_613_;
}
else
{
lean_object* v___y_707_; uint8_t v___y_708_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_pp___redArg(v___x_672_, v___y_659_, v___y_667_);
v___y_707_ = _res.v0;
v___y_708_ = _res.v1;
}
if (v___y_708_ == 0)
{
lean_object* v___y_709_; uint8_t v___y_710_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq_spec__0___redArg(v___x_703_, v___y_707_, v___y_665_, v___y_666_, v___y_667_, v___y_668_);
v___y_709_ = _res.v0;
v___y_710_ = _res.v1;
}
lean_dec_ref(v___y_667_);
if (v___y_710_ == 0)
{
lean_dec(v___y_709_);
goto v___jp_613_;
}
else
{
struct lean_results_1 _res = {v___y_709_, v___y_710_};
return _res;
}
}
else
{
uint8_t v_tag_711_; 
lean_dec(v___x_703_);
lean_dec_ref(v___y_667_);
v_tag_711_ = 1;
struct lean_results_1 _res = {v___y_707_, v_tag_711_};
return _res;
}
}
}
}
}
else
{
lean_object* v_toCold_712_; lean_object* v_options_713_; uint8_t v_hasTrace_714_; 
v_toCold_712_ = lean_ctor_get(v___y_667_, 0);
v_options_713_ = lean_ctor_get(v_toCold_712_, 2);
v_hasTrace_714_ = lean_ctor_get_uint8(v_options_713_, sizeof(void*)*1);
if (v_hasTrace_714_ == 0)
{
v___y_597_ = v___x_672_;
v___y_598_ = v___y_659_;
v___y_599_ = v___y_660_;
v___y_600_ = v___y_661_;
v___y_601_ = v___y_662_;
v___y_602_ = v___y_663_;
v___y_603_ = v___y_664_;
v___y_604_ = v___y_665_;
v___y_605_ = v___y_666_;
v___y_606_ = v___y_667_;
v___y_607_ = v___y_668_;
goto v___jp_596_;
}
else
{
lean_object* v_inheritedTraceOptions_715_; lean_object* v___x_716_; lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v___x_719_; uint8_t v___x_720_; 
v_inheritedTraceOptions_715_ = lean_ctor_get(v_toCold_712_, 11);
v___x_716_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert___closed__2));
lean_inc_ref(v___y_656_);
lean_inc_ref(v___y_657_);
lean_inc_ref(v___y_658_);
v___x_717_ = l_Lean_Name_mkStr4(v___y_658_, v___y_657_, v___y_656_, v___x_716_);
v___x_718_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__6));
lean_inc(v___x_717_);
v___x_719_ = l_Lean_Name_append(v___x_718_, v___x_717_);
v___x_720_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_715_, v_options_713_, v___x_719_);
lean_dec(v___x_719_);
if (v___x_720_ == 0)
{
lean_dec(v___x_717_);
v___y_597_ = v___x_672_;
v___y_598_ = v___y_659_;
v___y_599_ = v___y_660_;
v___y_600_ = v___y_661_;
v___y_601_ = v___y_662_;
v___y_602_ = v___y_663_;
v___y_603_ = v___y_664_;
v___y_604_ = v___y_665_;
v___y_605_ = v___y_666_;
v___y_606_ = v___y_667_;
v___y_607_ = v___y_668_;
goto v___jp_596_;
}
else
{
lean_object* v___y_721_; uint8_t v___y_722_; 
lean_inc_ref(v___x_672_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_pp___redArg(v___x_672_, v___y_659_, v___y_667_);
v___y_721_ = _res.v0;
v___y_722_ = _res.v1;
}
if (v___y_722_ == 0)
{
lean_object* v___y_723_; uint8_t v___y_724_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq_spec__0___redArg(v___x_717_, v___y_721_, v___y_665_, v___y_666_, v___y_667_, v___y_668_);
v___y_723_ = _res.v0;
v___y_724_ = _res.v1;
}
if (v___y_724_ == 0)
{
lean_dec(v___y_723_);
v___y_597_ = v___x_672_;
v___y_598_ = v___y_659_;
v___y_599_ = v___y_660_;
v___y_600_ = v___y_661_;
v___y_601_ = v___y_662_;
v___y_602_ = v___y_663_;
v___y_603_ = v___y_664_;
v___y_604_ = v___y_665_;
v___y_605_ = v___y_666_;
v___y_606_ = v___y_667_;
v___y_607_ = v___y_668_;
goto v___jp_596_;
}
else
{
lean_dec_ref(v___x_672_);
lean_dec_ref(v___y_667_);
struct lean_results_1 _res = {v___y_723_, v___y_724_};
return _res;
}
}
else
{
uint8_t v_tag_725_; 
lean_dec(v___x_717_);
lean_dec_ref(v___x_672_);
lean_dec_ref(v___y_667_);
v_tag_725_ = 1;
struct lean_results_1 _res = {v___y_721_, v_tag_725_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_726_; 
lean_dec_ref(v___y_667_);
v_tag_726_ = 1;
struct lean_results_1 _res = {v___y_670_, v_tag_726_};
return _res;
}
}
v___jp_727_:
{
lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___y_731_; uint8_t v___y_732_; 
v___x_728_ = lean_unsigned_to_nat(1u);
v___x_729_ = lean_nat_add(v_currRecDepth_617_, v___x_728_);
lean_dec(v_currRecDepth_617_);
v___x_730_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_730_, 0, v_toCold_616_);
lean_ctor_set(v___x_730_, 1, v___x_729_);
lean_ctor_set(v___x_730_, 2, v_ref_618_);
lean_ctor_set_uint16(v___x_730_, sizeof(void*)*3, v_optionFlags_619_);
lean_ctor_set_uint8(v___x_730_, sizeof(void*)*3 + 2, v_suppressElabErrors_620_);
lean_ctor_set_uint8(v___x_730_, sizeof(void*)*3 + 3, v_checkDeprecated_621_);
lean_ctor_set_uint8(v___x_730_, sizeof(void*)*3 + 4, v_isRecordingDeps_622_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_inconsistent___redArg(v_a_475_, v___x_730_);
v___y_731_ = _res.v0;
v___y_732_ = _res.v1;
}
if (v___y_732_ == 0)
{
uint8_t v___x_733_; 
v___x_733_ = lean_unbox(v___y_731_);
lean_dec(v___y_731_);
if (v___x_733_ == 0)
{
uint8_t v_hasTrace_734_; lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v___x_737_; 
v_hasTrace_734_ = lean_ctor_get_uint8(v_options_623_, sizeof(void*)*1);
v___x_735_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__0));
v___x_736_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq___closed__2));
v___x_737_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert___closed__3));
if (v_hasTrace_734_ == 0)
{
lean_dec_ref(v_inheritedTraceOptions_625_);
lean_dec_ref(v_options_623_);
v___y_656_ = v___x_737_;
v___y_657_ = v___x_736_;
v___y_658_ = v___x_735_;
v___y_659_ = v_a_475_;
v___y_660_ = v_a_476_;
v___y_661_ = v_a_477_;
v___y_662_ = v_a_478_;
v___y_663_ = v_a_479_;
v___y_664_ = v_a_480_;
v___y_665_ = v_a_481_;
v___y_666_ = v_a_482_;
v___y_667_ = v___x_730_;
v___y_668_ = v_a_484_;
goto v___jp_655_;
}
else
{
lean_object* v___x_738_; lean_object* v___x_739_; uint8_t v___x_740_; 
v___x_738_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert___closed__4));
v___x_739_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert___closed__5, &l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert___closed__5_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert___closed__5);
v___x_740_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_625_, v_options_623_, v___x_739_);
lean_dec_ref(v_options_623_);
lean_dec_ref(v_inheritedTraceOptions_625_);
if (v___x_740_ == 0)
{
v___y_656_ = v___x_737_;
v___y_657_ = v___x_736_;
v___y_658_ = v___x_735_;
v___y_659_ = v_a_475_;
v___y_660_ = v_a_476_;
v___y_661_ = v_a_477_;
v___y_662_ = v_a_478_;
v___y_663_ = v_a_479_;
v___y_664_ = v_a_480_;
v___y_665_ = v_a_481_;
v___y_666_ = v_a_482_;
v___y_667_ = v___x_730_;
v___y_668_ = v_a_484_;
goto v___jp_655_;
}
else
{
lean_object* v___y_741_; uint8_t v___y_742_; 
lean_inc_ref(v_c_474_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_pp___redArg(v_c_474_, v_a_475_, v___x_730_);
v___y_741_ = _res.v0;
v___y_742_ = _res.v1;
}
if (v___y_742_ == 0)
{
lean_object* v___y_743_; uint8_t v___y_744_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_applyEq_spec__0___redArg(v___x_738_, v___y_741_, v_a_481_, v_a_482_, v___x_730_, v_a_484_);
v___y_743_ = _res.v0;
v___y_744_ = _res.v1;
}
if (v___y_744_ == 0)
{
lean_dec(v___y_743_);
v___y_656_ = v___x_737_;
v___y_657_ = v___x_736_;
v___y_658_ = v___x_735_;
v___y_659_ = v_a_475_;
v___y_660_ = v_a_476_;
v___y_661_ = v_a_477_;
v___y_662_ = v_a_478_;
v___y_663_ = v_a_479_;
v___y_664_ = v_a_480_;
v___y_665_ = v_a_481_;
v___y_666_ = v_a_482_;
v___y_667_ = v___x_730_;
v___y_668_ = v_a_484_;
goto v___jp_655_;
}
else
{
lean_dec_ref_known(v___x_730_, 3);
lean_dec_ref(v_c_474_);
struct lean_results_1 _res = {v___y_743_, v___y_744_};
return _res;
}
}
else
{
uint8_t v_tag_745_; 
lean_dec_ref_known(v___x_730_, 3);
lean_dec_ref(v_c_474_);
v_tag_745_ = 1;
struct lean_results_1 _res = {v___y_741_, v_tag_745_};
return _res;
}
}
}
}
else
{
lean_object* v___x_746_; uint8_t v_tag_747_; 
lean_dec_ref_known(v___x_730_, 3);
lean_dec_ref(v_inheritedTraceOptions_625_);
lean_dec_ref(v_options_623_);
lean_dec_ref(v_c_474_);
v___x_746_ = lean_box(0);
v_tag_747_ = 0;
struct lean_results_1 _res = {v___x_746_, v_tag_747_};
return _res;
}
}
else
{
uint8_t v_tag_748_; 
lean_dec_ref_known(v___x_730_, 3);
lean_dec_ref(v_inheritedTraceOptions_625_);
lean_dec_ref(v_options_623_);
lean_dec_ref(v_c_474_);
v_tag_748_ = 1;
struct lean_results_1 _res = {v___y_731_, v_tag_748_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert___boxed(lean_object* v_c_754_, lean_object* v_a_755_, lean_object* v_a_756_, lean_object* v_a_757_, lean_object* v_a_758_, lean_object* v_a_759_, lean_object* v_a_760_, lean_object* v_a_761_, lean_object* v_a_762_, lean_object* v_a_763_, lean_object* v_a_764_, lean_object* v_a_765_){
_start:
{
lean_object* v_res_766_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert(v_c_754_, v_a_755_, v_a_756_, v_a_757_, v_a_758_, v_a_759_, v_a_760_, v_a_761_, v_a_762_, v_a_763_, v_a_764_);
v_res_766_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_766_, 0, _res.v0);
}
lean_dec(v_a_764_);
lean_dec(v_a_762_);
lean_dec_ref(v_a_761_);
lean_dec(v_a_760_);
lean_dec_ref(v_a_759_);
lean_dec(v_a_758_);
lean_dec_ref(v_a_757_);
lean_dec(v_a_756_);
lean_dec(v_a_755_);
return v_res_766_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_DvdCnstr_0__Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assertCore(lean_object* v_c_767_, lean_object* v_a_768_, lean_object* v_a_769_, lean_object* v_a_770_, lean_object* v_a_771_, lean_object* v_a_772_, lean_object* v_a_773_, lean_object* v_a_774_, lean_object* v_a_775_, lean_object* v_a_776_, lean_object* v_a_777_){
_start:
{
lean_object* v_d_779_; lean_object* v_p_780_; lean_object* v___y_781_; uint8_t v___y_782_; 
v_d_779_ = lean_ctor_get(v_c_767_, 0);
v_p_780_ = lean_ctor_get(v_c_767_, 1);
lean_inc_ref(v_p_780_);
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_normCommRing_x3f(v_p_780_, v_a_768_, v_a_769_, v_a_770_, v_a_771_, v_a_772_, v_a_773_, v_a_774_, v_a_775_, v_a_776_, v_a_777_);
v___y_781_ = _res.v0;
v___y_782_ = _res.v1;
}
if (v___y_782_ == 0)
{
if (lean_obj_tag(v___y_781_) == 1)
{
lean_object* v_val_783_; lean_object* v_snd_784_; lean_object* v_fst_785_; lean_object* v_fst_786_; lean_object* v_snd_787_; lean_object* v___x_788_; lean_object* v___x_789_; lean_object* v___x_790_; 
lean_inc(v_d_779_);
v_val_783_ = lean_ctor_get(v___y_781_, 0);
lean_inc(v_val_783_);
lean_dec_ref_known(v___y_781_, 1);
v_snd_784_ = lean_ctor_get(v_val_783_, 1);
lean_inc(v_snd_784_);
v_fst_785_ = lean_ctor_get(v_val_783_, 0);
lean_inc(v_fst_785_);
lean_dec(v_val_783_);
v_fst_786_ = lean_ctor_get(v_snd_784_, 0);
lean_inc(v_fst_786_);
v_snd_787_ = lean_ctor_get(v_snd_784_, 1);
lean_inc(v_snd_787_);
lean_dec(v_snd_784_);
v___x_788_ = lean_alloc_ctor(13, 3, 0);
lean_ctor_set(v___x_788_, 0, v_c_767_);
lean_ctor_set(v___x_788_, 1, v_fst_785_);
lean_ctor_set(v___x_788_, 2, v_fst_786_);
v___x_789_ = lean_box(0);
v___x_790_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_790_, 0, v_d_779_);
lean_ctor_set(v___x_790_, 1, v_snd_787_);
lean_ctor_set(v___x_790_, 2, v___x_788_);
lean_ctor_set(v___x_790_, 3, v___x_789_);
lean_inc_ref(v_a_776_);
return l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert(v___x_790_, v_a_768_, v_a_769_, v_a_770_, v_a_771_, v_a_772_, v_a_773_, v_a_774_, v_a_775_, v_a_776_, v_a_777_);
}
else
{
lean_dec(v___y_781_);
lean_inc_ref(v_a_776_);
return l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert(v_c_767_, v_a_768_, v_a_769_, v_a_770_, v_a_771_, v_a_772_, v_a_773_, v_a_774_, v_a_775_, v_a_776_, v_a_777_);
}
}
else
{
uint8_t v_tag_795_; 
lean_dec_ref(v_c_767_);
v_tag_795_ = 1;
struct lean_results_1 _res = {v___y_781_, v_tag_795_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_DvdCnstr_0__Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assertCore___boxed(lean_object* v_c_796_, lean_object* v_a_797_, lean_object* v_a_798_, lean_object* v_a_799_, lean_object* v_a_800_, lean_object* v_a_801_, lean_object* v_a_802_, lean_object* v_a_803_, lean_object* v_a_804_, lean_object* v_a_805_, lean_object* v_a_806_, lean_object* v_a_807_){
_start:
{
lean_object* v_res_808_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_DvdCnstr_0__Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assertCore(v_c_796_, v_a_797_, v_a_798_, v_a_799_, v_a_800_, v_a_801_, v_a_802_, v_a_803_, v_a_804_, v_a_805_, v_a_806_);
v_res_808_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_808_, 0, _res.v0);
}
lean_dec(v_a_806_);
lean_dec_ref(v_a_805_);
lean_dec(v_a_804_);
lean_dec_ref(v_a_803_);
lean_dec(v_a_802_);
lean_dec_ref(v_a_801_);
lean_dec(v_a_800_);
lean_dec_ref(v_a_799_);
lean_dec(v_a_798_);
lean_dec(v_a_797_);
return v_res_808_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__8(void){
_start:
{
lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; 
v___x_823_ = lean_box(0);
v___x_824_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__7));
v___x_825_ = l_Lean_mkConst(v___x_824_, v___x_823_);
return v___x_825_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__10(void){
_start:
{
lean_object* v___x_827_; lean_object* v___x_828_; 
v___x_827_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__9));
v___x_828_ = l_Lean_stringToMessageData(v___x_827_);
return v___x_828_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd(lean_object* v_e_829_, lean_object* v_a_830_, lean_object* v_a_831_, lean_object* v_a_832_, lean_object* v_a_833_, lean_object* v_a_834_, lean_object* v_a_835_, lean_object* v_a_836_, lean_object* v_a_837_, lean_object* v_a_838_, lean_object* v_a_839_){
_start:
{
lean_object* v___y_847_; uint8_t v___y_848_; 
lean_inc_ref(v_e_829_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_829_, v_a_837_);
v___y_847_ = _res.v0;
v___y_848_ = _res.v1;
}
if (v___y_848_ == 0)
{
lean_object* v___x_849_; uint8_t v___x_850_; 
v___x_849_ = l_Lean_Expr_cleanupAnnotations(v___y_847_);
lean_dec(v___y_847_);
v___x_850_ = l_Lean_Expr_isApp(v___x_849_);
if (v___x_850_ == 0)
{
lean_dec_ref(v___x_849_);
lean_dec_ref(v_e_829_);
goto v___jp_841_;
}
else
{
lean_object* v___x_851_; uint8_t v___x_852_; 
v___x_851_ = l_Lean_Expr_appFnCleanup___redArg(v___x_849_);
v___x_852_ = l_Lean_Expr_isApp(v___x_851_);
if (v___x_852_ == 0)
{
lean_dec_ref(v___x_851_);
lean_dec_ref(v___x_849_);
lean_dec_ref(v_e_829_);
goto v___jp_841_;
}
else
{
lean_object* v___x_853_; uint8_t v___x_854_; 
v___x_853_ = l_Lean_Expr_appFnCleanup___redArg(v___x_851_);
v___x_854_ = l_Lean_Expr_isApp(v___x_853_);
if (v___x_854_ == 0)
{
lean_dec_ref(v___x_853_);
lean_dec_ref(v___x_851_);
lean_dec_ref(v___x_849_);
lean_dec_ref(v_e_829_);
goto v___jp_841_;
}
else
{
lean_object* v___x_855_; uint8_t v___x_856_; 
v___x_855_ = l_Lean_Expr_appFnCleanup___redArg(v___x_853_);
v___x_856_ = l_Lean_Expr_isApp(v___x_855_);
if (v___x_856_ == 0)
{
lean_dec_ref(v___x_855_);
lean_dec_ref(v___x_853_);
lean_dec_ref(v___x_851_);
lean_dec_ref(v___x_849_);
lean_dec_ref(v_e_829_);
goto v___jp_841_;
}
else
{
lean_object* v___x_857_; lean_object* v___x_858_; uint8_t v___x_859_; 
v___x_857_ = l_Lean_Expr_appFnCleanup___redArg(v___x_855_);
lean_dec_ref(v___x_855_);
v___x_858_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__2));
v___x_859_ = l_Lean_Expr_isConstOf(v___x_857_, v___x_858_);
lean_dec_ref(v___x_857_);
if (v___x_859_ == 0)
{
lean_dec_ref(v___x_853_);
lean_dec_ref(v___x_851_);
lean_dec_ref(v___x_849_);
lean_dec_ref(v_e_829_);
goto v___jp_841_;
}
else
{
lean_object* v_arg_860_; lean_object* v_arg_861_; lean_object* v_arg_862_; lean_object* v___y_863_; uint8_t v___y_864_; 
v_arg_860_ = lean_ctor_get(v___x_849_, 1);
lean_inc_ref(v_arg_860_);
lean_dec_ref(v___x_849_);
v_arg_861_ = lean_ctor_get(v___x_851_, 1);
lean_inc_ref(v_arg_861_);
lean_dec_ref(v___x_851_);
v_arg_862_ = lean_ctor_get(v___x_853_, 1);
lean_inc_ref(v_arg_862_);
lean_dec_ref(v___x_853_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstDvdInt___redArg(v_arg_862_, v_a_837_);
v___y_863_ = _res.v0;
v___y_864_ = _res.v1;
}
if (v___y_864_ == 0)
{
uint8_t v___x_865_; 
v___x_865_ = lean_unbox(v___y_863_);
lean_dec(v___y_863_);
if (v___x_865_ == 0)
{
lean_object* v___x_866_; uint8_t v_tag_867_; 
lean_dec_ref(v_arg_861_);
lean_dec_ref(v_arg_860_);
lean_dec_ref(v_e_829_);
v___x_866_ = lean_box(0);
v_tag_867_ = 0;
struct lean_results_1 _res = {v___x_866_, v_tag_867_};
return _res;
}
else
{
lean_object* v___y_868_; uint8_t v___y_869_; 
lean_inc_ref(v_arg_861_);
{
struct lean_results_1 _res = l_Lean_Meta_getIntValue_x3f(v_arg_861_, v_a_836_, v_a_837_, v_a_838_, v_a_839_);
v___y_868_ = _res.v0;
v___y_869_ = _res.v1;
}
if (v___y_869_ == 0)
{
if (lean_obj_tag(v___y_868_) == 1)
{
lean_object* v_val_870_; lean_object* v___x_872_; uint8_t v_isShared_873_; uint8_t v_isSharedCheck_904_; 
v_val_870_ = lean_ctor_get(v___y_868_, 0);
v_isSharedCheck_904_ = !lean_is_exclusive(v___y_868_);
if (v_isSharedCheck_904_ == 0)
{
v___x_872_ = v___y_868_;
v_isShared_873_ = v_isSharedCheck_904_;
goto v_resetjp_871_;
}
else
{
lean_inc(v_val_870_);
lean_dec(v___y_868_);
v___x_872_ = lean_box(0);
v_isShared_873_ = v_isSharedCheck_904_;
goto v_resetjp_871_;
}
v_resetjp_871_:
{
lean_object* v___y_874_; uint8_t v___y_875_; 
lean_inc_ref(v_e_829_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqTrue___redArg(v_e_829_, v_a_830_, v_a_834_, v_a_836_, v_a_837_, v_a_838_, v_a_839_);
v___y_874_ = _res.v0;
v___y_875_ = _res.v1;
}
if (v___y_875_ == 0)
{
uint8_t v___x_876_; 
v___x_876_ = lean_unbox(v___y_874_);
lean_dec(v___y_874_);
if (v___x_876_ == 0)
{
lean_object* v___y_877_; uint8_t v___y_878_; 
lean_del_object(v___x_872_);
lean_dec(v_val_870_);
lean_inc_ref(v_e_829_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqFalse___redArg(v_e_829_, v_a_830_, v_a_834_, v_a_836_, v_a_837_, v_a_838_, v_a_839_);
v___y_877_ = _res.v0;
v___y_878_ = _res.v1;
}
if (v___y_878_ == 0)
{
uint8_t v___x_879_; 
v___x_879_ = lean_unbox(v___y_877_);
lean_dec(v___y_877_);
if (v___x_879_ == 0)
{
lean_object* v___x_880_; uint8_t v_tag_881_; 
lean_dec_ref(v_arg_861_);
lean_dec_ref(v_arg_860_);
lean_dec_ref(v_e_829_);
v___x_880_ = lean_box(0);
v_tag_881_ = 0;
struct lean_results_1 _res = {v___x_880_, v_tag_881_};
return _res;
}
else
{
lean_object* v___y_882_; uint8_t v___y_883_; 
lean_inc_ref(v_e_829_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqFalseProof(v_e_829_, v_a_830_, v_a_831_, v_a_832_, v_a_833_, v_a_834_, v_a_835_, v_a_836_, v_a_837_, v_a_838_, v_a_839_);
v___y_882_ = _res.v0;
v___y_883_ = _res.v1;
}
if (v___y_883_ == 0)
{
lean_object* v___x_884_; lean_object* v___x_885_; lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v___x_888_; 
v___x_884_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__8, &l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__8_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__8);
v___x_885_ = l_Lean_eagerReflBoolTrue;
v___x_886_ = l_Lean_Meta_mkOfEqFalseCore(v_e_829_, v___y_882_);
v___x_887_ = l_Lean_mkApp4(v___x_884_, v_arg_861_, v_arg_860_, v___x_885_, v___x_886_);
v___x_888_ = lean_unsigned_to_nat(0u);
return l_Lean_Meta_Grind_pushNewFact(v___x_887_, v___x_888_, v_a_830_, v_a_831_, v_a_832_, v_a_833_, v_a_834_, v_a_835_, v_a_836_, v_a_837_, v_a_838_, v_a_839_);
}
else
{
uint8_t v_tag_891_; 
lean_dec_ref(v_arg_861_);
lean_dec_ref(v_arg_860_);
lean_dec_ref(v_e_829_);
v_tag_891_ = 1;
struct lean_results_1 _res = {v___y_882_, v_tag_891_};
return _res;
}
}
}
else
{
uint8_t v_tag_892_; 
lean_dec_ref(v_arg_861_);
lean_dec_ref(v_arg_860_);
lean_dec_ref(v_e_829_);
v_tag_892_ = 1;
struct lean_results_1 _res = {v___y_877_, v_tag_892_};
return _res;
}
}
else
{
lean_object* v___y_893_; uint8_t v___y_894_; 
lean_dec_ref(v_arg_861_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_toPoly(v_arg_860_, v_a_830_, v_a_831_, v_a_832_, v_a_833_, v_a_834_, v_a_835_, v_a_836_, v_a_837_, v_a_838_, v_a_839_);
v___y_893_ = _res.v0;
v___y_894_ = _res.v1;
}
if (v___y_894_ == 0)
{
lean_object* v___x_896_; 
if (v_isShared_873_ == 0)
{
lean_ctor_set_tag(v___x_872_, 0);
lean_ctor_set(v___x_872_, 0, v_e_829_);
v___x_896_ = v___x_872_;
goto v_reusejp_895_;
}
else
{
lean_object* v_reuseFailAlloc_901_; 
v_reuseFailAlloc_901_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_901_, 0, v_e_829_);
v___x_896_ = v_reuseFailAlloc_901_;
goto v_reusejp_895_;
}
v_reusejp_895_:
{
lean_object* v___x_897_; lean_object* v___x_898_; 
v___x_897_ = lean_box(0);
v___x_898_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_898_, 0, v_val_870_);
lean_ctor_set(v___x_898_, 1, v___y_893_);
lean_ctor_set(v___x_898_, 2, v___x_896_);
lean_ctor_set(v___x_898_, 3, v___x_897_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_DvdCnstr_0__Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assertCore(v___x_898_, v_a_830_, v_a_831_, v_a_832_, v_a_833_, v_a_834_, v_a_835_, v_a_836_, v_a_837_, v_a_838_, v_a_839_);
}
}
else
{
uint8_t v_tag_902_; 
lean_del_object(v___x_872_);
lean_dec(v_val_870_);
lean_dec_ref(v_e_829_);
v_tag_902_ = 1;
struct lean_results_1 _res = {v___y_893_, v_tag_902_};
return _res;
}
}
}
else
{
uint8_t v_tag_903_; 
lean_del_object(v___x_872_);
lean_dec(v_val_870_);
lean_dec_ref(v_arg_861_);
lean_dec_ref(v_arg_860_);
lean_dec_ref(v_e_829_);
v_tag_903_ = 1;
struct lean_results_1 _res = {v___y_874_, v_tag_903_};
return _res;
}
}
}
else
{
lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___y_908_; uint8_t v___y_909_; 
lean_dec(v___y_868_);
lean_dec_ref(v_arg_861_);
lean_dec_ref(v_arg_860_);
v___x_905_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__10, &l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__10_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__10);
v___x_906_ = l_Lean_indentExpr(v_e_829_);
v___x_907_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_907_, 0, v___x_905_);
lean_ctor_set(v___x_907_, 1, v___x_906_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getConfig___redArg(v_a_834_);
v___y_908_ = _res.v0;
v___y_909_ = _res.v1;
}
if (v___y_909_ == 0)
{
uint8_t v_verbose_910_; 
v_verbose_910_ = lean_ctor_get_uint8(v___y_908_, 0);
lean_dec(v___y_908_);
if (v_verbose_910_ == 0)
{
lean_dec_ref_known(v___x_907_, 2);
goto v___jp_844_;
}
else
{
lean_object* v___y_911_; uint8_t v___y_912_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reportIssue(v___x_907_, v_a_834_, v_a_835_, v_a_836_, v_a_837_, v_a_838_, v_a_839_);
v___y_911_ = _res.v0;
v___y_912_ = _res.v1;
}
if (v___y_912_ == 0)
{
lean_dec(v___y_911_);
goto v___jp_844_;
}
else
{
struct lean_results_1 _res = {v___y_911_, v___y_912_};
return _res;
}
}
}
else
{
uint8_t v_tag_913_; 
lean_dec_ref_known(v___x_907_, 2);
v_tag_913_ = 1;
struct lean_results_1 _res = {v___y_908_, v_tag_913_};
return _res;
}
}
}
else
{
uint8_t v_tag_914_; 
lean_dec_ref(v_arg_861_);
lean_dec_ref(v_arg_860_);
lean_dec_ref(v_e_829_);
v_tag_914_ = 1;
struct lean_results_1 _res = {v___y_868_, v_tag_914_};
return _res;
}
}
}
else
{
uint8_t v_tag_915_; 
lean_dec_ref(v_arg_861_);
lean_dec_ref(v_arg_860_);
lean_dec_ref(v_e_829_);
v_tag_915_ = 1;
struct lean_results_1 _res = {v___y_863_, v_tag_915_};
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
uint8_t v_tag_916_; 
lean_dec_ref(v_e_829_);
v_tag_916_ = 1;
struct lean_results_1 _res = {v___y_847_, v_tag_916_};
return _res;
}
v___jp_841_:
{
lean_object* v___x_842_; uint8_t v_tag_843_; 
v___x_842_ = lean_box(0);
v_tag_843_ = 0;
struct lean_results_1 _res = {v___x_842_, v_tag_843_};
return _res;
}
v___jp_844_:
{
lean_object* v___x_845_; uint8_t v_tag_846_; 
v___x_845_ = lean_box(0);
v_tag_846_ = 0;
struct lean_results_1 _res = {v___x_845_, v_tag_846_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___boxed(lean_object* v_e_917_, lean_object* v_a_918_, lean_object* v_a_919_, lean_object* v_a_920_, lean_object* v_a_921_, lean_object* v_a_922_, lean_object* v_a_923_, lean_object* v_a_924_, lean_object* v_a_925_, lean_object* v_a_926_, lean_object* v_a_927_, lean_object* v_a_928_){
_start:
{
lean_object* v_res_929_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd(v_e_917_, v_a_918_, v_a_919_, v_a_920_, v_a_921_, v_a_922_, v_a_923_, v_a_924_, v_a_925_, v_a_926_, v_a_927_);
v_res_929_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_929_, 0, _res.v0);
}
lean_dec(v_a_927_);
lean_dec_ref(v_a_926_);
lean_dec(v_a_925_);
lean_dec_ref(v_a_924_);
lean_dec(v_a_923_);
lean_dec_ref(v_a_922_);
lean_dec(v_a_921_);
lean_dec_ref(v_a_920_);
lean_dec(v_a_919_);
lean_dec(v_a_918_);
return v_res_929_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd___closed__3(void){
_start:
{
lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; 
v___x_935_ = lean_box(0);
v___x_936_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd___closed__2));
v___x_937_ = l_Lean_mkConst(v___x_936_, v___x_935_);
return v___x_937_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd___closed__7(void){
_start:
{
lean_object* v___x_944_; lean_object* v___x_945_; lean_object* v___x_946_; 
v___x_944_ = lean_box(0);
v___x_945_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd___closed__6));
v___x_946_ = l_Lean_mkConst(v___x_945_, v___x_944_);
return v___x_946_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd(lean_object* v_e_947_, lean_object* v_a_948_, lean_object* v_a_949_, lean_object* v_a_950_, lean_object* v_a_951_, lean_object* v_a_952_, lean_object* v_a_953_, lean_object* v_a_954_, lean_object* v_a_955_, lean_object* v_a_956_, lean_object* v_a_957_){
_start:
{
lean_object* v___x_965_; uint8_t v___x_966_; 
v___x_965_ = l_Lean_Expr_cleanupAnnotations(v_e_947_);
v___x_966_ = l_Lean_Expr_isApp(v___x_965_);
if (v___x_966_ == 0)
{
lean_dec_ref(v___x_965_);
lean_dec_ref(v_e_947_);
goto v___jp_959_;
}
else
{
lean_object* v___x_967_; uint8_t v___x_968_; 
v___x_967_ = l_Lean_Expr_appFnCleanup___redArg(v___x_965_);
v___x_968_ = l_Lean_Expr_isApp(v___x_967_);
if (v___x_968_ == 0)
{
lean_dec_ref(v___x_967_);
lean_dec_ref(v___x_965_);
lean_dec_ref(v_e_947_);
goto v___jp_959_;
}
else
{
lean_object* v___x_969_; uint8_t v___x_970_; 
v___x_969_ = l_Lean_Expr_appFnCleanup___redArg(v___x_967_);
v___x_970_ = l_Lean_Expr_isApp(v___x_969_);
if (v___x_970_ == 0)
{
lean_dec_ref(v___x_969_);
lean_dec_ref(v___x_967_);
lean_dec_ref(v___x_965_);
lean_dec_ref(v_e_947_);
goto v___jp_959_;
}
else
{
lean_object* v___x_971_; uint8_t v___x_972_; 
v___x_971_ = l_Lean_Expr_appFnCleanup___redArg(v___x_969_);
v___x_972_ = l_Lean_Expr_isApp(v___x_971_);
if (v___x_972_ == 0)
{
lean_dec_ref(v___x_971_);
lean_dec_ref(v___x_969_);
lean_dec_ref(v___x_967_);
lean_dec_ref(v___x_965_);
lean_dec_ref(v_e_947_);
goto v___jp_959_;
}
else
{
lean_object* v___x_973_; lean_object* v___x_974_; uint8_t v___x_975_; 
v___x_973_ = l_Lean_Expr_appFnCleanup___redArg(v___x_971_);
lean_dec_ref(v___x_971_);
v___x_974_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__2));
v___x_975_ = l_Lean_Expr_isConstOf(v___x_973_, v___x_974_);
lean_dec_ref(v___x_973_);
if (v___x_975_ == 0)
{
lean_dec_ref(v___x_969_);
lean_dec_ref(v___x_967_);
lean_dec_ref(v___x_965_);
lean_dec_ref(v_e_947_);
goto v___jp_959_;
}
else
{
lean_object* v_arg_976_; lean_object* v_arg_977_; lean_object* v_arg_978_; lean_object* v___y_979_; uint8_t v___y_980_; 
v_arg_976_ = lean_ctor_get(v___x_965_, 1);
lean_inc_ref(v_arg_976_);
lean_dec_ref(v___x_965_);
v_arg_977_ = lean_ctor_get(v___x_967_, 1);
lean_inc_ref(v_arg_977_);
lean_dec_ref(v___x_967_);
v_arg_978_ = lean_ctor_get(v___x_969_, 1);
lean_inc_ref(v_arg_978_);
lean_dec_ref(v___x_969_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstDvdNat___redArg(v_arg_978_, v_a_955_);
v___y_979_ = _res.v0;
v___y_980_ = _res.v1;
}
if (v___y_980_ == 0)
{
uint8_t v___x_981_; 
v___x_981_ = lean_unbox(v___y_979_);
lean_dec(v___y_979_);
if (v___x_981_ == 0)
{
lean_object* v___x_982_; uint8_t v_tag_983_; 
lean_dec_ref(v_arg_977_);
lean_dec_ref(v_arg_976_);
lean_dec_ref(v_e_947_);
v___x_982_ = lean_box(0);
v_tag_983_ = 0;
struct lean_results_1 _res = {v___x_982_, v_tag_983_};
return _res;
}
else
{
lean_object* v___y_984_; uint8_t v___y_985_; 
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v_arg_977_, v_a_954_, v_a_955_, v_a_956_, v_a_957_);
v___y_984_ = _res.v0;
v___y_985_ = _res.v1;
}
if (v___y_985_ == 0)
{
if (lean_obj_tag(v___y_984_) == 1)
{
lean_object* v_val_986_; lean_object* v___y_987_; uint8_t v___y_988_; 
v_val_986_ = lean_ctor_get(v___y_984_, 0);
lean_inc(v_val_986_);
lean_dec_ref_known(v___y_984_, 1);
lean_inc_ref(v_e_947_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqTrue___redArg(v_e_947_, v_a_948_, v_a_952_, v_a_954_, v_a_955_, v_a_956_, v_a_957_);
v___y_987_ = _res.v0;
v___y_988_ = _res.v1;
}
if (v___y_988_ == 0)
{
uint8_t v___x_989_; 
v___x_989_ = lean_unbox(v___y_987_);
lean_dec(v___y_987_);
if (v___x_989_ == 0)
{
lean_object* v___y_990_; uint8_t v___y_991_; 
lean_dec(v_val_986_);
lean_inc_ref(v_e_947_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqFalse___redArg(v_e_947_, v_a_948_, v_a_952_, v_a_954_, v_a_955_, v_a_956_, v_a_957_);
v___y_990_ = _res.v0;
v___y_991_ = _res.v1;
}
if (v___y_991_ == 0)
{
uint8_t v___x_992_; 
v___x_992_ = lean_unbox(v___y_990_);
lean_dec(v___y_990_);
if (v___x_992_ == 0)
{
lean_object* v___x_993_; uint8_t v_tag_994_; 
lean_dec_ref(v_arg_977_);
lean_dec_ref(v_arg_976_);
lean_dec_ref(v_e_947_);
v___x_993_ = lean_box(0);
v_tag_994_ = 0;
struct lean_results_1 _res = {v___x_993_, v_tag_994_};
return _res;
}
else
{
lean_object* v___y_995_; uint8_t v___y_996_; 
lean_inc_ref(v_e_947_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqFalseProof(v_e_947_, v_a_948_, v_a_949_, v_a_950_, v_a_951_, v_a_952_, v_a_953_, v_a_954_, v_a_955_, v_a_956_, v_a_957_);
v___y_995_ = _res.v0;
v___y_996_ = _res.v1;
}
if (v___y_996_ == 0)
{
lean_object* v___x_997_; lean_object* v___x_998_; lean_object* v___x_999_; lean_object* v___x_1000_; 
v___x_997_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd___closed__3, &l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd___closed__3_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd___closed__3);
v___x_998_ = l_Lean_Meta_mkOfEqFalseCore(v_e_947_, v___y_995_);
v___x_999_ = l_Lean_mkApp3(v___x_997_, v_arg_977_, v_arg_976_, v___x_998_);
v___x_1000_ = lean_unsigned_to_nat(0u);
return l_Lean_Meta_Grind_pushNewFact(v___x_999_, v___x_1000_, v_a_948_, v_a_949_, v_a_950_, v_a_951_, v_a_952_, v_a_953_, v_a_954_, v_a_955_, v_a_956_, v_a_957_);
}
else
{
uint8_t v_tag_1003_; 
lean_dec_ref(v_arg_977_);
lean_dec_ref(v_arg_976_);
lean_dec_ref(v_e_947_);
v_tag_1003_ = 1;
struct lean_results_1 _res = {v___y_995_, v_tag_1003_};
return _res;
}
}
}
else
{
uint8_t v_tag_1004_; 
lean_dec_ref(v_arg_977_);
lean_dec_ref(v_arg_976_);
lean_dec_ref(v_e_947_);
v_tag_1004_ = 1;
struct lean_results_1 _res = {v___y_990_, v_tag_1004_};
return _res;
}
}
else
{
lean_object* v___y_1005_; uint8_t v___y_1006_; 
lean_inc_ref(v_arg_977_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_natToInt(v_arg_977_, v_a_948_, v_a_949_, v_a_950_, v_a_951_, v_a_952_, v_a_953_, v_a_954_, v_a_955_, v_a_956_, v_a_957_);
v___y_1005_ = _res.v0;
v___y_1006_ = _res.v1;
}
if (v___y_1006_ == 0)
{
lean_object* v_fst_1007_; lean_object* v_snd_1008_; lean_object* v___y_1009_; uint8_t v___y_1010_; 
v_fst_1007_ = lean_ctor_get(v___y_1005_, 0);
lean_inc(v_fst_1007_);
v_snd_1008_ = lean_ctor_get(v___y_1005_, 1);
lean_inc(v_snd_1008_);
lean_dec(v___y_1005_);
lean_inc_ref(v_arg_976_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_natToInt(v_arg_976_, v_a_948_, v_a_949_, v_a_950_, v_a_951_, v_a_952_, v_a_953_, v_a_954_, v_a_955_, v_a_956_, v_a_957_);
v___y_1009_ = _res.v0;
v___y_1010_ = _res.v1;
}
if (v___y_1010_ == 0)
{
lean_object* v_fst_1011_; lean_object* v_snd_1012_; lean_object* v___y_1013_; uint8_t v___y_1014_; 
v_fst_1011_ = lean_ctor_get(v___y_1009_, 0);
lean_inc(v_fst_1011_);
v_snd_1012_ = lean_ctor_get(v___y_1009_, 1);
lean_inc(v_snd_1012_);
lean_dec(v___y_1009_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v_e_947_, v_a_948_);
v___y_1013_ = _res.v0;
v___y_1014_ = _res.v1;
}
if (v___y_1014_ == 0)
{
lean_object* v___y_1015_; uint8_t v___y_1016_; 
lean_inc(v_fst_1011_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_toLinearExpr(v_fst_1011_, v___y_1013_, v_a_948_, v_a_949_, v_a_950_, v_a_951_, v_a_952_, v_a_953_, v_a_954_, v_a_955_, v_a_956_, v_a_957_);
v___y_1015_ = _res.v0;
v___y_1016_ = _res.v1;
}
if (v___y_1016_ == 0)
{
lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; lean_object* v___x_1022_; lean_object* v___x_1023_; 
v___x_1017_ = l_Int_Internal_Linear_Expr_norm(v___y_1015_);
v___x_1018_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd___closed__7, &l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd___closed__7_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd___closed__7);
v___x_1019_ = l_Lean_mkApp6(v___x_1018_, v_arg_977_, v_arg_976_, v_fst_1007_, v_fst_1011_, v_snd_1008_, v_snd_1012_);
lean_inc(v_val_986_);
v___x_1020_ = lean_nat_to_int(v_val_986_);
v___x_1021_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_1021_, 0, v_e_947_);
lean_ctor_set(v___x_1021_, 1, v___x_1019_);
lean_ctor_set(v___x_1021_, 2, v_val_986_);
lean_ctor_set(v___x_1021_, 3, v___y_1015_);
v___x_1022_ = lean_box(0);
v___x_1023_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1023_, 0, v___x_1020_);
lean_ctor_set(v___x_1023_, 1, v___x_1017_);
lean_ctor_set(v___x_1023_, 2, v___x_1021_);
lean_ctor_set(v___x_1023_, 3, v___x_1022_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_DvdCnstr_0__Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assertCore(v___x_1023_, v_a_948_, v_a_949_, v_a_950_, v_a_951_, v_a_952_, v_a_953_, v_a_954_, v_a_955_, v_a_956_, v_a_957_);
}
else
{
uint8_t v_tag_1026_; 
lean_dec(v_snd_1012_);
lean_dec(v_fst_1011_);
lean_dec(v_snd_1008_);
lean_dec(v_fst_1007_);
lean_dec(v_val_986_);
lean_dec_ref(v_arg_977_);
lean_dec_ref(v_arg_976_);
lean_dec_ref(v_e_947_);
v_tag_1026_ = 1;
struct lean_results_1 _res = {v___y_1015_, v_tag_1026_};
return _res;
}
}
else
{
uint8_t v_tag_1027_; 
lean_dec(v_snd_1012_);
lean_dec(v_fst_1011_);
lean_dec(v_snd_1008_);
lean_dec(v_fst_1007_);
lean_dec(v_val_986_);
lean_dec_ref(v_arg_977_);
lean_dec_ref(v_arg_976_);
lean_dec_ref(v_e_947_);
v_tag_1027_ = 1;
struct lean_results_1 _res = {v___y_1013_, v_tag_1027_};
return _res;
}
}
else
{
uint8_t v_tag_1028_; 
lean_dec(v_snd_1008_);
lean_dec(v_fst_1007_);
lean_dec(v_val_986_);
lean_dec_ref(v_arg_977_);
lean_dec_ref(v_arg_976_);
lean_dec_ref(v_e_947_);
v_tag_1028_ = 1;
struct lean_results_1 _res = {v___y_1009_, v_tag_1028_};
return _res;
}
}
else
{
uint8_t v_tag_1029_; 
lean_dec(v_val_986_);
lean_dec_ref(v_arg_977_);
lean_dec_ref(v_arg_976_);
lean_dec_ref(v_e_947_);
v_tag_1029_ = 1;
struct lean_results_1 _res = {v___y_1005_, v_tag_1029_};
return _res;
}
}
}
else
{
uint8_t v_tag_1030_; 
lean_dec(v_val_986_);
lean_dec_ref(v_arg_977_);
lean_dec_ref(v_arg_976_);
lean_dec_ref(v_e_947_);
v_tag_1030_ = 1;
struct lean_results_1 _res = {v___y_987_, v_tag_1030_};
return _res;
}
}
else
{
lean_object* v___x_1031_; lean_object* v___x_1032_; lean_object* v___x_1033_; lean_object* v___y_1034_; uint8_t v___y_1035_; 
lean_dec(v___y_984_);
lean_dec_ref(v_arg_977_);
lean_dec_ref(v_arg_976_);
v___x_1031_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__10, &l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__10_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__10);
v___x_1032_ = l_Lean_indentExpr(v_e_947_);
v___x_1033_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1033_, 0, v___x_1031_);
lean_ctor_set(v___x_1033_, 1, v___x_1032_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getConfig___redArg(v_a_952_);
v___y_1034_ = _res.v0;
v___y_1035_ = _res.v1;
}
if (v___y_1035_ == 0)
{
uint8_t v_verbose_1036_; 
v_verbose_1036_ = lean_ctor_get_uint8(v___y_1034_, 0);
lean_dec(v___y_1034_);
if (v_verbose_1036_ == 0)
{
lean_dec_ref_known(v___x_1033_, 2);
goto v___jp_962_;
}
else
{
lean_object* v___y_1037_; uint8_t v___y_1038_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reportIssue(v___x_1033_, v_a_952_, v_a_953_, v_a_954_, v_a_955_, v_a_956_, v_a_957_);
v___y_1037_ = _res.v0;
v___y_1038_ = _res.v1;
}
if (v___y_1038_ == 0)
{
lean_dec(v___y_1037_);
goto v___jp_962_;
}
else
{
struct lean_results_1 _res = {v___y_1037_, v___y_1038_};
return _res;
}
}
}
else
{
uint8_t v_tag_1039_; 
lean_dec_ref_known(v___x_1033_, 2);
v_tag_1039_ = 1;
struct lean_results_1 _res = {v___y_1034_, v_tag_1039_};
return _res;
}
}
}
else
{
uint8_t v_tag_1040_; 
lean_dec_ref(v_arg_977_);
lean_dec_ref(v_arg_976_);
lean_dec_ref(v_e_947_);
v_tag_1040_ = 1;
struct lean_results_1 _res = {v___y_984_, v_tag_1040_};
return _res;
}
}
}
else
{
uint8_t v_tag_1041_; 
lean_dec_ref(v_arg_977_);
lean_dec_ref(v_arg_976_);
lean_dec_ref(v_e_947_);
v_tag_1041_ = 1;
struct lean_results_1 _res = {v___y_979_, v_tag_1041_};
return _res;
}
}
}
}
}
}
v___jp_959_:
{
lean_object* v___x_960_; uint8_t v_tag_961_; 
v___x_960_ = lean_box(0);
v_tag_961_ = 0;
struct lean_results_1 _res = {v___x_960_, v_tag_961_};
return _res;
}
v___jp_962_:
{
lean_object* v___x_963_; uint8_t v_tag_964_; 
v___x_963_ = lean_box(0);
v_tag_964_ = 0;
struct lean_results_1 _res = {v___x_963_, v_tag_964_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd___boxed(lean_object* v_e_1042_, lean_object* v_a_1043_, lean_object* v_a_1044_, lean_object* v_a_1045_, lean_object* v_a_1046_, lean_object* v_a_1047_, lean_object* v_a_1048_, lean_object* v_a_1049_, lean_object* v_a_1050_, lean_object* v_a_1051_, lean_object* v_a_1052_, lean_object* v_a_1053_){
_start:
{
lean_object* v_res_1054_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd(v_e_1042_, v_a_1043_, v_a_1044_, v_a_1045_, v_a_1046_, v_a_1047_, v_a_1048_, v_a_1049_, v_a_1050_, v_a_1051_, v_a_1052_);
v_res_1054_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1054_, 0, _res.v0);
}
lean_dec(v_a_1052_);
lean_dec_ref(v_a_1051_);
lean_dec(v_a_1050_);
lean_dec_ref(v_a_1049_);
lean_dec(v_a_1048_);
lean_dec_ref(v_a_1047_);
lean_dec(v_a_1046_);
lean_dec_ref(v_a_1045_);
lean_dec(v_a_1044_);
lean_dec(v_a_1043_);
return v_res_1054_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_propagateDvd(lean_object* v_e_1057_, lean_object* v_a_1058_, lean_object* v_a_1059_, lean_object* v_a_1060_, lean_object* v_a_1061_, lean_object* v_a_1062_, lean_object* v_a_1063_, lean_object* v_a_1064_, lean_object* v_a_1065_, lean_object* v_a_1066_, lean_object* v_a_1067_){
_start:
{
lean_object* v___y_1072_; uint8_t v___y_1073_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getConfig___redArg(v_a_1060_);
v___y_1072_ = _res.v0;
v___y_1073_ = _res.v1;
}
if (v___y_1073_ == 0)
{
uint8_t v_lia_1074_; 
v_lia_1074_ = lean_ctor_get_uint8(v___y_1072_, sizeof(void*)*19 + 25);
lean_dec(v___y_1072_);
if (v_lia_1074_ == 0)
{
lean_object* v___x_1075_; uint8_t v_tag_1076_; 
lean_dec_ref(v_e_1057_);
v___x_1075_ = lean_box(0);
v_tag_1076_ = 0;
struct lean_results_1 _res = {v___x_1075_, v_tag_1076_};
return _res;
}
else
{
lean_object* v___y_1077_; uint8_t v___y_1078_; 
lean_inc_ref(v_e_1057_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_1057_, v_a_1065_);
v___y_1077_ = _res.v0;
v___y_1078_ = _res.v1;
}
if (v___y_1078_ == 0)
{
lean_object* v___x_1079_; uint8_t v___x_1080_; 
v___x_1079_ = l_Lean_Expr_cleanupAnnotations(v___y_1077_);
lean_dec(v___y_1077_);
v___x_1080_ = l_Lean_Expr_isApp(v___x_1079_);
if (v___x_1080_ == 0)
{
lean_dec_ref(v___x_1079_);
lean_dec_ref(v_e_1057_);
goto v___jp_1069_;
}
else
{
lean_object* v___x_1081_; uint8_t v___x_1082_; 
v___x_1081_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1079_);
lean_dec_ref(v___x_1079_);
v___x_1082_ = l_Lean_Expr_isApp(v___x_1081_);
if (v___x_1082_ == 0)
{
lean_dec_ref(v___x_1081_);
lean_dec_ref(v_e_1057_);
goto v___jp_1069_;
}
else
{
lean_object* v___x_1083_; uint8_t v___x_1084_; 
v___x_1083_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1081_);
lean_dec_ref(v___x_1081_);
v___x_1084_ = l_Lean_Expr_isApp(v___x_1083_);
if (v___x_1084_ == 0)
{
lean_dec_ref(v___x_1083_);
lean_dec_ref(v_e_1057_);
goto v___jp_1069_;
}
else
{
lean_object* v___x_1085_; uint8_t v___x_1086_; 
v___x_1085_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1083_);
lean_dec_ref(v___x_1083_);
v___x_1086_ = l_Lean_Expr_isApp(v___x_1085_);
if (v___x_1086_ == 0)
{
lean_dec_ref(v___x_1085_);
lean_dec_ref(v_e_1057_);
goto v___jp_1069_;
}
else
{
lean_object* v___x_1087_; lean_object* v___x_1088_; uint8_t v___x_1089_; 
v___x_1087_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1085_);
v___x_1088_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__2));
v___x_1089_ = l_Lean_Expr_isConstOf(v___x_1087_, v___x_1088_);
lean_dec_ref(v___x_1087_);
if (v___x_1089_ == 0)
{
lean_dec_ref(v___x_1085_);
lean_dec_ref(v_e_1057_);
goto v___jp_1069_;
}
else
{
lean_object* v_arg_1090_; lean_object* v___x_1091_; uint8_t v___x_1092_; 
v_arg_1090_ = lean_ctor_get(v___x_1085_, 1);
lean_inc_ref(v_arg_1090_);
lean_dec_ref(v___x_1085_);
v___x_1091_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_propagateDvd___closed__0));
v___x_1092_ = l_Lean_Expr_isConstOf(v_arg_1090_, v___x_1091_);
lean_dec_ref(v_arg_1090_);
if (v___x_1092_ == 0)
{
return l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd(v_e_1057_, v_a_1058_, v_a_1059_, v_a_1060_, v_a_1061_, v_a_1062_, v_a_1063_, v_a_1064_, v_a_1065_, v_a_1066_, v_a_1067_);
}
else
{
return l_Lean_Meta_Grind_Arith_Cutsat_propagateNatDvd(v_e_1057_, v_a_1058_, v_a_1059_, v_a_1060_, v_a_1061_, v_a_1062_, v_a_1063_, v_a_1064_, v_a_1065_, v_a_1066_, v_a_1067_);
}
}
}
}
}
}
}
else
{
uint8_t v_tag_1097_; 
lean_dec_ref(v_e_1057_);
v_tag_1097_ = 1;
struct lean_results_1 _res = {v___y_1077_, v_tag_1097_};
return _res;
}
}
}
else
{
uint8_t v_tag_1098_; 
lean_dec_ref(v_e_1057_);
v_tag_1098_ = 1;
struct lean_results_1 _res = {v___y_1072_, v_tag_1098_};
return _res;
}
v___jp_1069_:
{
lean_object* v___x_1070_; uint8_t v_tag_1071_; 
v___x_1070_ = lean_box(0);
v_tag_1071_ = 0;
struct lean_results_1 _res = {v___x_1070_, v_tag_1071_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateDvd___boxed(lean_object* v_e_1099_, lean_object* v_a_1100_, lean_object* v_a_1101_, lean_object* v_a_1102_, lean_object* v_a_1103_, lean_object* v_a_1104_, lean_object* v_a_1105_, lean_object* v_a_1106_, lean_object* v_a_1107_, lean_object* v_a_1108_, lean_object* v_a_1109_, lean_object* v_a_1110_){
_start:
{
lean_object* v_res_1111_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_propagateDvd(v_e_1099_, v_a_1100_, v_a_1101_, v_a_1102_, v_a_1103_, v_a_1104_, v_a_1105_, v_a_1106_, v_a_1107_, v_a_1108_, v_a_1109_);
v_res_1111_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1111_, 0, _res.v0);
}
lean_dec(v_a_1109_);
lean_dec_ref(v_a_1108_);
lean_dec(v_a_1107_);
lean_dec_ref(v_a_1106_);
lean_dec(v_a_1105_);
lean_dec_ref(v_a_1104_);
lean_dec(v_a_1103_);
lean_dec_ref(v_a_1102_);
lean_dec(v_a_1101_);
lean_dec(v_a_1100_);
return v_res_1111_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_DvdCnstr_0__Lean_Meta_Grind_Arith_Cutsat_propagateDvd___regBuiltin_Lean_Meta_Grind_Arith_Cutsat_propagateDvd_declare__1_00___x40_Lean_Meta_Tactic_Grind_Arith_Cutsat_DvdCnstr_1909565549____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_1113_; lean_object* v___x_1114_; 
v___x_1113_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_propagateIntDvd___closed__2));
v___x_1114_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Cutsat_propagateDvd___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinDownwardPropagator(v___x_1113_, v___x_1114_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_DvdCnstr_0__Lean_Meta_Grind_Arith_Cutsat_propagateDvd___regBuiltin_Lean_Meta_Grind_Arith_Cutsat_propagateDvd_declare__1_00___x40_Lean_Meta_Tactic_Grind_Arith_Cutsat_DvdCnstr_1909565549____hygCtx___hyg_9____boxed(lean_object* v_a_1117_){
_start:
{
lean_object* v_res_1118_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_DvdCnstr_0__Lean_Meta_Grind_Arith_Cutsat_propagateDvd___regBuiltin_Lean_Meta_Grind_Arith_Cutsat_propagateDvd_declare__1_00___x40_Lean_Meta_Tactic_Grind_Arith_Cutsat_DvdCnstr_1909565549____hygCtx___hyg_9_();
v_res_1118_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1118_, 0, _res.v0);
}
return v_res_1118_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Types(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Int_OfNat(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Propagator(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Simp(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Proof(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_CommRing(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_NatInstTesters(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_PropagatorAttr(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Dvd(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_DvdCnstr(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Int_OfNat(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Propagator(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Proof(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_CommRing(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_NatInstTesters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_PropagatorAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Dvd(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_DvdCnstr_0__Lean_Meta_Grind_Arith_Cutsat_propagateDvd___regBuiltin_Lean_Meta_Grind_Arith_Cutsat_propagateDvd_declare__1_00___x40_Lean_Meta_Tactic_Grind_Arith_Cutsat_DvdCnstr_1909565549____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_DvdCnstr(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Types(uint8_t builtin);
lean_object* initialize_Init_Data_Int_OfNat(uint8_t builtin);
lean_object* initialize_Init_Grind_Propagator(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Simp(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Proof(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_CommRing(uint8_t builtin);
lean_object* initialize_Lean_Meta_NatInstTesters(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_PropagatorAttr(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Dvd(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_DvdCnstr(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Int_OfNat(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Propagator(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Proof(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_CommRing(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_NatInstTesters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_PropagatorAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Dvd(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_DvdCnstr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_DvdCnstr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_DvdCnstr(builtin);
}
#ifdef __cplusplus
}
#endif
