// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.Arith.Cutsat.LeCnstr
// Imports: public import Lean.Meta.Tactic.Grind.Arith.Cutsat.Util import Init.Data.Int.OfNat import Lean.Meta.Tactic.Simp.Arith.Int import Lean.Meta.Tactic.Grind.Arith.Cutsat.Var import Lean.Meta.Tactic.Grind.Arith.Cutsat.Proof import Lean.Meta.Tactic.Grind.Arith.Cutsat.Nat import Lean.Meta.Tactic.Grind.Arith.Cutsat.Norm import Lean.Meta.Tactic.Grind.Arith.Cutsat.CommRing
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
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_shift_left(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_instInhabitedPersistentArrayNode_default___redArg();
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
uint8_t l_Int_Internal_Linear_instBEqPoly_beq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_get_field(lean_object*, uint32_t);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_int_neg(lean_object*);
uint8_t lean_int_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Grind_Arith_Cutsat_cutsatExt;
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_throwUnexpected___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_grind_cutsat_assert_eq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_pp___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instInhabitedPersistentArray_default___redArg();
struct lean_results_1 l_Lean_Meta_Grind_getConfig___redArg(lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
struct lean_results_1 l_Int_Internal_Linear_Poly_normCommRing_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_grind_cutsat_assert_le(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getGeneration___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_toLinearExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Int_Internal_Linear_Expr_norm(lean_object*);
lean_object* l_Int_Internal_Linear_Poly_mul(lean_object*, lean_object*);
lean_object* l_Int_Internal_Linear_Poly_addConst(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstLEInt___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getIntValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_toPoly_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_natToInt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkIntLit(lean_object*);
lean_object* l_Lean_mkIntAdd(lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l_outOfBounds___redArg(lean_object*);
lean_object* l_Lean_PersistentArray_get_x21___redArg(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_maxRecDepthErrorMessage;
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_satisfied___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqLBool_beq(uint8_t, uint8_t);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_resetAssignmentFrom___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Int_Internal_Linear_Poly_updateOccs___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_setInconsistent(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_inconsistent___redArg(lean_object*, lean_object*);
lean_object* l_Int_Internal_Linear_Poly_gcdCoeffs_x27(lean_object*);
lean_object* l_Int_Internal_Linear_Poly_div(lean_object*, lean_object*);
uint8_t l_Int_Internal_Linear_Poly_isSorted(lean_object*);
lean_object* l_Int_Internal_Linear_Poly_norm(lean_object*);
struct lean_results_1 l_Int_Internal_Linear_Poly_findVarToSubst___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Int_Internal_Linear_Poly_coeff(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_getVar___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_pp___redArg(lean_object*, lean_object*, lean_object*);
uint8_t lean_int_dec_le(lean_object*, lean_object*);
lean_object* l_Int_Internal_Linear_Poly_combine(lean_object*, lean_object*);
uint8_t l_Int_Internal_Linear_Poly_isUnsatLe(lean_object*);
uint8_t l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_isTrivial(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_markStored___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_norm_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_norm(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq_spec__0___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq_spec__0___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq_spec__0___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "grind"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "lia"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__1_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "subst"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__3_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__1_value),LEAN_SCALAR_PTR_LITERAL(24, 23, 180, 58, 194, 72, 175, 153)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__3_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__2_value),LEAN_SCALAR_PTR_LITERAL(78, 228, 18, 139, 25, 122, 57, 58)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__3_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__4_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__5_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__6;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__7 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__7_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__8;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__9;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "runtime"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts_spec__0___redArg___closed__0_value;
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "maxRecDepth"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts_spec__0___redArg___closed__1 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts_spec__0___redArg___closed__1_value;
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts_spec__0___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(2, 128, 123, 132, 117, 90, 116, 101)}};
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts_spec__0___redArg___closed__2_value_aux_0),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts_spec__0___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(88, 230, 219, 180, 63, 89, 202, 3)}};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts_spec__0___redArg___closed__2 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts_spec__0___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts_spec__0___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts_spec__0___redArg___closed__3;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts_spec__0___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts_spec__0___redArg___closed__4;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts_spec__0___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts_spec__0___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Int_Internal_Linear_Poly_isNegEq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_isNegEq___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__0_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__0_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__0_spec__0_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__0_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__0_spec__0___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__1_spec__4___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__1_spec__4___closed__0;
static lean_once_cell_t l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__1_spec__4___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__1_spec__4___closed__1;
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__1_spec__4(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__0_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "debug"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__2_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "eq"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__3_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__4_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__2_value),LEAN_SCALAR_PTR_LITERAL(92, 174, 15, 22, 76, 124, 59, 78)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__4_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__1_value),LEAN_SCALAR_PTR_LITERAL(87, 130, 109, 65, 232, 6, 169, 172)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__4_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__3_value),LEAN_SCALAR_PTR_LITERAL(150, 223, 246, 201, 117, 37, 26, 227)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__4_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__5;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "new eq: "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__6 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__6_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__7;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2___closed__0_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__1___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__1_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__1_spec__4___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__1_spec__4___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__1_spec__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__1_spec__4___closed__0_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__1_spec__4___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__1_spec__4___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__1_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2___closed__0_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq___closed__0;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__0_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__0_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__0_spec__0_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__1_spec__4___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__1_spec__4___closed__0;
static lean_once_cell_t l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__1_spec__4___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__1_spec__4___closed__1;
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__1_spec__4(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7_spec__11___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7_spec__11___redArg___closed__0;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7_spec__11___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7_spec__11___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7_spec__11___redArg___closed__1_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7_spec__11___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7_spec__11___redArg___closed__1_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7_spec__11___redArg___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7_spec__11___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7_spec__11___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7___closed__0_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7___boxed(lean_object**);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__6_spec__9_spec__10___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__6_spec__9_spec__10___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__6_spec__9_spec__10___redArg___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__6_spec__9_spec__10___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__6_spec__9_spec__10___redArg___closed__0_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__6_spec__9_spec__10___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__6_spec__9_spec__10___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__6_spec__9_spec__10___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__6_spec__9_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__6_spec__9___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7___closed__0_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__6_spec__9___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__6_spec__9___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__6_spec__9(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__6_spec__9___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__6_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__6_spec__8___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7_spec__11(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7_spec__11___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__6_spec__9_spec__10(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__6_spec__9_spec__10___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___lam__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "assert"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "store"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__1_value),LEAN_SCALAR_PTR_LITERAL(24, 23, 180, 58, 194, 72, 175, 153)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__2_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(198, 137, 50, 202, 239, 114, 140, 141)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__2_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__1_value),LEAN_SCALAR_PTR_LITERAL(236, 213, 16, 64, 1, 14, 244, 141)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__3;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "trivial"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__5_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__1_value),LEAN_SCALAR_PTR_LITERAL(24, 23, 180, 58, 194, 72, 175, 153)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__5_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(198, 137, 50, 202, 239, 114, 140, 141)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__5_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__4_value),LEAN_SCALAR_PTR_LITERAL(177, 38, 232, 206, 222, 75, 121, 224)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__5_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__6;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "unsat"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__7 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__7_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__8_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__1_value),LEAN_SCALAR_PTR_LITERAL(24, 23, 180, 58, 194, 72, 175, 153)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__8_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(198, 137, 50, 202, 239, 114, 140, 141)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__8_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__7_value),LEAN_SCALAR_PTR_LITERAL(216, 204, 174, 99, 3, 215, 140, 75)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__8 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__8_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__9;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__10_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__10_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__1_value),LEAN_SCALAR_PTR_LITERAL(24, 23, 180, 58, 194, 72, 175, 153)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__10_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(198, 137, 50, 202, 239, 114, 140, 141)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__10 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__10_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__11;
LEAN_EXPORT lean_object* lean_grind_cutsat_assert_le(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "LE"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "le"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__0_value),LEAN_SCALAR_PTR_LITERAL(216, 149, 183, 186, 191, 145, 216, 115)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__1_value),LEAN_SCALAR_PTR_LITERAL(109, 14, 90, 172, 72, 170, 136, 101)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__3;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "norm"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__5_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__2_value),LEAN_SCALAR_PTR_LITERAL(92, 174, 15, 22, 76, 124, 59, 78)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__5_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__1_value),LEAN_SCALAR_PTR_LITERAL(87, 130, 109, 65, 232, 6, 169, 172)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__5_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(15, 182, 41, 28, 2, 115, 0, 31)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__5_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__6;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "not normalized: "};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__7 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__7_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__8;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "normalized: "};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__9 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__9_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__10;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__0;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__1_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ToInt"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__2_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "of_not_le"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__1_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__2_value),LEAN_SCALAR_PTR_LITERAL(4, 173, 245, 176, 99, 227, 18, 222)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__4_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__3_value),LEAN_SCALAR_PTR_LITERAL(79, 115, 36, 201, 96, 73, 90, 93)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__4_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__5;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "of_le"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__6_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__1_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__7_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__2_value),LEAN_SCALAR_PTR_LITERAL(4, 173, 245, 176, 99, 227, 18, 222)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__7_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(105, 164, 65, 191, 194, 192, 188, 236)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__7 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__7_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__8;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_propagateLe___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__1_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateLe___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateLe___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_propagateLe___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Int"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateLe___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateLe___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_propagateLe___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateLe___closed__1_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateLe___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_propagateLe___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_propagateLe(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateLe___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_norm_spec__0(lean_object* v_a_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_nat_to_int(v_a_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_norm(lean_object* v_c_3_){
_start:
{
lean_object* v___y_5_; lean_object* v_p_6_; lean_object* v_p_15_; uint8_t v___x_16_; 
v_p_15_ = lean_ctor_get(v_c_3_, 0);
v___x_16_ = l_Int_Internal_Linear_Poly_isSorted(v_p_15_);
if (v___x_16_ == 0)
{
lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v___x_19_; lean_object* v___x_20_; 
lean_inc_ref(v_p_15_);
v___x_17_ = l_Int_Internal_Linear_Poly_norm(v_p_15_);
v___x_18_ = lean_alloc_ctor(8, 1, 0);
lean_ctor_set(v___x_18_, 0, v_c_3_);
v___x_19_ = lean_box(0);
lean_inc_ref(v___x_17_);
v___x_20_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_20_, 0, v___x_17_);
lean_ctor_set(v___x_20_, 1, v___x_18_);
lean_ctor_set(v___x_20_, 2, v___x_19_);
v___y_5_ = v___x_20_;
v_p_6_ = v___x_17_;
goto v___jp_4_;
}
else
{
lean_inc_ref(v_p_15_);
v___y_5_ = v_c_3_;
v_p_6_ = v_p_15_;
goto v___jp_4_;
}
v___jp_4_:
{
lean_object* v_k_7_; lean_object* v___x_8_; uint8_t v___x_9_; 
v_k_7_ = l_Int_Internal_Linear_Poly_gcdCoeffs_x27(v_p_6_);
v___x_8_ = lean_unsigned_to_nat(1u);
v___x_9_ = lean_nat_dec_eq(v_k_7_, v___x_8_);
if (v___x_9_ == 0)
{
lean_object* v___x_10_; lean_object* v___x_11_; lean_object* v___x_12_; lean_object* v___x_13_; lean_object* v___x_14_; 
v___x_10_ = lean_nat_to_int(v_k_7_);
v___x_11_ = l_Int_Internal_Linear_Poly_div(v___x_10_, v_p_6_);
lean_dec(v___x_10_);
v___x_12_ = lean_alloc_ctor(9, 1, 0);
lean_ctor_set(v___x_12_, 0, v___y_5_);
v___x_13_ = lean_box(0);
v___x_14_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_14_, 0, v___x_11_);
lean_ctor_set(v___x_14_, 1, v___x_12_);
lean_ctor_set(v___x_14_, 2, v___x_13_);
return v___x_14_;
}
else
{
lean_dec(v_k_7_);
lean_dec_ref(v_p_6_);
return v___y_5_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq_spec__0_spec__0(lean_object* v_msgData_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v___y_25_){
_start:
{
uint32_t v_idx_27_; lean_object* v_env_28_; uint8_t v___x_29_; lean_object* v_env_30_; lean_object* v___x_31_; lean_object* v_toCold_32_; lean_object* v_mctx_33_; lean_object* v_lctx_34_; lean_object* v_options_35_; lean_object* v___x_36_; lean_object* v___x_37_; uint8_t v_tag_38_; 
v_idx_27_ = 0;
v_env_28_ = lean_st_ref_get_field(v___y_25_, v_idx_27_);
v___x_29_ = 0;
v_env_30_ = l_Lean_Environment_setRecordingDeps(v_env_28_, v___x_29_);
v___x_31_ = lean_st_ref_get(v___y_23_);
v_toCold_32_ = lean_ctor_get(v___y_24_, 0);
v_mctx_33_ = lean_ctor_get(v___x_31_, 0);
lean_inc_ref(v_mctx_33_);
lean_dec(v___x_31_);
v_lctx_34_ = lean_ctor_get(v___y_22_, 2);
v_options_35_ = lean_ctor_get(v_toCold_32_, 2);
lean_inc_ref(v_options_35_);
lean_inc_ref(v_lctx_34_);
v___x_36_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_36_, 0, v_env_30_);
lean_ctor_set(v___x_36_, 1, v_mctx_33_);
lean_ctor_set(v___x_36_, 2, v_lctx_34_);
lean_ctor_set(v___x_36_, 3, v_options_35_);
v___x_37_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_37_, 0, v___x_36_);
lean_ctor_set(v___x_37_, 1, v_msgData_21_);
v_tag_38_ = 0;
struct lean_results_1 _res = {v___x_37_, v_tag_38_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq_spec__0_spec__0___boxed(lean_object* v_msgData_39_, lean_object* v___y_40_, lean_object* v___y_41_, lean_object* v___y_42_, lean_object* v___y_43_, lean_object* v___y_44_){
_start:
{
lean_object* v_res_45_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq_spec__0_spec__0(v_msgData_39_, v___y_40_, v___y_41_, v___y_42_, v___y_43_);
v_res_45_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_45_, 0, _res.v0);
}
lean_dec(v___y_43_);
lean_dec_ref(v___y_42_);
lean_dec(v___y_41_);
lean_dec_ref(v___y_40_);
return v_res_45_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq_spec__0___redArg(lean_object* v_cls_49_, lean_object* v_msg_50_, lean_object* v___y_51_, lean_object* v___y_52_, lean_object* v___y_53_, lean_object* v___y_54_){
_start:
{
lean_object* v_ref_56_; lean_object* v___y_57_; uint8_t v___y_58_; lean_object* v___x_59_; lean_object* v_traceState_60_; lean_object* v_env_61_; lean_object* v_nextMacroScope_62_; lean_object* v_ngen_63_; lean_object* v_auxDeclNGen_64_; lean_object* v_cache_65_; lean_object* v_recordedDeps_66_; lean_object* v_messages_67_; lean_object* v_infoState_68_; lean_object* v_snapshotTasks_69_; lean_object* v___x_71_; uint8_t v_isShared_72_; uint8_t v_isSharedCheck_97_; 
v_ref_56_ = lean_ctor_get(v___y_53_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq_spec__0_spec__0(v_msg_50_, v___y_51_, v___y_52_, v___y_53_, v___y_54_);
v___y_57_ = _res.v0;
v___y_58_ = _res.v1;
}
v___x_59_ = lean_st_ref_take(v___y_54_);
v_traceState_60_ = lean_ctor_get(v___x_59_, 4);
v_env_61_ = lean_ctor_get(v___x_59_, 0);
v_nextMacroScope_62_ = lean_ctor_get(v___x_59_, 1);
v_ngen_63_ = lean_ctor_get(v___x_59_, 2);
v_auxDeclNGen_64_ = lean_ctor_get(v___x_59_, 3);
v_cache_65_ = lean_ctor_get(v___x_59_, 5);
v_recordedDeps_66_ = lean_ctor_get(v___x_59_, 6);
v_messages_67_ = lean_ctor_get(v___x_59_, 7);
v_infoState_68_ = lean_ctor_get(v___x_59_, 8);
v_snapshotTasks_69_ = lean_ctor_get(v___x_59_, 9);
v_isSharedCheck_97_ = !lean_is_exclusive(v___x_59_);
if (v_isSharedCheck_97_ == 0)
{
v___x_71_ = v___x_59_;
v_isShared_72_ = v_isSharedCheck_97_;
goto v_resetjp_70_;
}
else
{
lean_inc(v_snapshotTasks_69_);
lean_inc(v_infoState_68_);
lean_inc(v_messages_67_);
lean_inc(v_recordedDeps_66_);
lean_inc(v_cache_65_);
lean_inc(v_traceState_60_);
lean_inc(v_auxDeclNGen_64_);
lean_inc(v_ngen_63_);
lean_inc(v_nextMacroScope_62_);
lean_inc(v_env_61_);
lean_dec(v___x_59_);
v___x_71_ = lean_box(0);
v_isShared_72_ = v_isSharedCheck_97_;
goto v_resetjp_70_;
}
v_resetjp_70_:
{
uint64_t v_tid_73_; lean_object* v_traces_74_; lean_object* v___x_76_; uint8_t v_isShared_77_; uint8_t v_isSharedCheck_96_; 
v_tid_73_ = lean_ctor_get_uint64(v_traceState_60_, sizeof(void*)*1);
v_traces_74_ = lean_ctor_get(v_traceState_60_, 0);
v_isSharedCheck_96_ = !lean_is_exclusive(v_traceState_60_);
if (v_isSharedCheck_96_ == 0)
{
v___x_76_ = v_traceState_60_;
v_isShared_77_ = v_isSharedCheck_96_;
goto v_resetjp_75_;
}
else
{
lean_inc(v_traces_74_);
lean_dec(v_traceState_60_);
v___x_76_ = lean_box(0);
v_isShared_77_ = v_isSharedCheck_96_;
goto v_resetjp_75_;
}
v_resetjp_75_:
{
lean_object* v___x_78_; lean_object* v___x_79_; double v___x_80_; uint8_t v___x_81_; lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___x_87_; lean_object* v___x_89_; 
v___x_78_ = lean_box(0);
v___x_79_ = lean_box(0);
v___x_80_ = lean_float_of_bits(0ULL);
v___x_81_ = 0;
v___x_82_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq_spec__0___redArg___closed__0));
v___x_83_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_83_, 0, v_cls_49_);
lean_ctor_set(v___x_83_, 1, v___x_79_);
lean_ctor_set(v___x_83_, 2, v___x_82_);
lean_ctor_set_float(v___x_83_, sizeof(void*)*3, v___x_80_);
lean_ctor_set_float(v___x_83_, sizeof(void*)*3 + 8, v___x_80_);
lean_ctor_set_uint8(v___x_83_, sizeof(void*)*3 + 16, v___x_81_);
v___x_84_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq_spec__0___redArg___closed__1));
v___x_85_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_85_, 0, v___x_83_);
lean_ctor_set(v___x_85_, 1, v___y_57_);
lean_ctor_set(v___x_85_, 2, v___x_84_);
lean_inc(v_ref_56_);
v___x_86_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_86_, 0, v_ref_56_);
lean_ctor_set(v___x_86_, 1, v___x_85_);
v___x_87_ = l_Lean_PersistentArray_push___redArg(v_traces_74_, v___x_86_);
if (v_isShared_77_ == 0)
{
lean_ctor_set(v___x_76_, 0, v___x_87_);
v___x_89_ = v___x_76_;
goto v_reusejp_88_;
}
else
{
lean_object* v_reuseFailAlloc_95_; 
v_reuseFailAlloc_95_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_95_, 0, v___x_87_);
lean_ctor_set_uint64(v_reuseFailAlloc_95_, sizeof(void*)*1, v_tid_73_);
v___x_89_ = v_reuseFailAlloc_95_;
goto v_reusejp_88_;
}
v_reusejp_88_:
{
lean_object* v___x_91_; 
if (v_isShared_72_ == 0)
{
lean_ctor_set(v___x_71_, 4, v___x_89_);
v___x_91_ = v___x_71_;
goto v_reusejp_90_;
}
else
{
lean_object* v_reuseFailAlloc_94_; 
v_reuseFailAlloc_94_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_94_, 0, v_env_61_);
lean_ctor_set(v_reuseFailAlloc_94_, 1, v_nextMacroScope_62_);
lean_ctor_set(v_reuseFailAlloc_94_, 2, v_ngen_63_);
lean_ctor_set(v_reuseFailAlloc_94_, 3, v_auxDeclNGen_64_);
lean_ctor_set(v_reuseFailAlloc_94_, 4, v___x_89_);
lean_ctor_set(v_reuseFailAlloc_94_, 5, v_cache_65_);
lean_ctor_set(v_reuseFailAlloc_94_, 6, v_recordedDeps_66_);
lean_ctor_set(v_reuseFailAlloc_94_, 7, v_messages_67_);
lean_ctor_set(v_reuseFailAlloc_94_, 8, v_infoState_68_);
lean_ctor_set(v_reuseFailAlloc_94_, 9, v_snapshotTasks_69_);
v___x_91_ = v_reuseFailAlloc_94_;
goto v_reusejp_90_;
}
v_reusejp_90_:
{
lean_object* v___x_92_; uint8_t v_tag_93_; 
v___x_92_ = lean_st_ref_put(v___y_54_, v___x_91_);
v_tag_93_ = 0;
struct lean_results_1 _res = {v___x_78_, v_tag_93_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq_spec__0___redArg___boxed(lean_object* v_cls_98_, lean_object* v_msg_99_, lean_object* v___y_100_, lean_object* v___y_101_, lean_object* v___y_102_, lean_object* v___y_103_, lean_object* v___y_104_){
_start:
{
lean_object* v_res_105_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq_spec__0___redArg(v_cls_98_, v_msg_99_, v___y_100_, v___y_101_, v___y_102_, v___y_103_);
v_res_105_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_105_, 0, _res.v0);
}
lean_dec(v___y_103_);
lean_dec_ref(v___y_102_);
lean_dec(v___y_101_);
lean_dec_ref(v___y_100_);
return v_res_105_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__6(void){
_start:
{
lean_object* v_cls_116_; lean_object* v___x_117_; lean_object* v___x_118_; 
v_cls_116_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__3));
v___x_117_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__5));
v___x_118_ = l_Lean_Name_append(v___x_117_, v_cls_116_);
return v___x_118_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__8(void){
_start:
{
lean_object* v___x_120_; lean_object* v___x_121_; 
v___x_120_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__7));
v___x_121_ = l_Lean_stringToMessageData(v___x_120_);
return v___x_121_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__9(void){
_start:
{
lean_object* v___x_122_; lean_object* v___x_123_; 
v___x_122_ = lean_unsigned_to_nat(0u);
v___x_123_ = lean_nat_to_int(v___x_122_);
return v___x_123_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq(lean_object* v_a_124_, lean_object* v_x_125_, lean_object* v_c_u2081_126_, lean_object* v_b_127_, lean_object* v_c_u2082_128_, lean_object* v_a_129_, lean_object* v_a_130_, lean_object* v_a_131_, lean_object* v_a_132_, lean_object* v_a_133_, lean_object* v_a_134_, lean_object* v_a_135_, lean_object* v_a_136_, lean_object* v_a_137_, lean_object* v_a_138_){
_start:
{
lean_object* v___y_141_; lean_object* v___y_147_; lean_object* v_p_173_; lean_object* v_p_174_; lean_object* v___x_175_; uint8_t v___x_176_; 
v_p_173_ = lean_ctor_get(v_c_u2081_126_, 0);
v_p_174_ = lean_ctor_get(v_c_u2082_128_, 0);
v___x_175_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__9, &l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__9_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__9);
v___x_176_ = lean_int_dec_le(v___x_175_, v_a_124_);
if (v___x_176_ == 0)
{
lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; lean_object* v___x_180_; 
lean_inc_ref(v_p_173_);
v___x_177_ = l_Int_Internal_Linear_Poly_mul(v_p_173_, v_b_127_);
v___x_178_ = lean_int_neg(v_a_124_);
lean_inc_ref(v_p_174_);
v___x_179_ = l_Int_Internal_Linear_Poly_mul(v_p_174_, v___x_178_);
lean_dec(v___x_178_);
v___x_180_ = l_Int_Internal_Linear_Poly_combine(v___x_177_, v___x_179_);
v___y_147_ = v___x_180_;
goto v___jp_146_;
}
else
{
lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___x_184_; 
lean_inc_ref(v_p_174_);
v___x_181_ = l_Int_Internal_Linear_Poly_mul(v_p_174_, v_a_124_);
v___x_182_ = lean_int_neg(v_b_127_);
lean_inc_ref(v_p_173_);
v___x_183_ = l_Int_Internal_Linear_Poly_mul(v_p_173_, v___x_182_);
lean_dec(v___x_182_);
v___x_184_ = l_Int_Internal_Linear_Poly_combine(v___x_181_, v___x_183_);
v___y_147_ = v___x_184_;
goto v___jp_146_;
}
v___jp_140_:
{
lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; uint8_t v_tag_145_; 
v___x_142_ = lean_alloc_ctor(12, 3, 0);
lean_ctor_set(v___x_142_, 0, v_x_125_);
lean_ctor_set(v___x_142_, 1, v_c_u2081_126_);
lean_ctor_set(v___x_142_, 2, v_c_u2082_128_);
v___x_143_ = lean_box(0);
v___x_144_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_144_, 0, v___y_141_);
lean_ctor_set(v___x_144_, 1, v___x_142_);
lean_ctor_set(v___x_144_, 2, v___x_143_);
v_tag_145_ = 0;
struct lean_results_1 _res = {v___x_144_, v_tag_145_};
return _res;
}
v___jp_146_:
{
lean_object* v_toCold_148_; lean_object* v_options_149_; uint8_t v_hasTrace_150_; 
v_toCold_148_ = lean_ctor_get(v_a_137_, 0);
v_options_149_ = lean_ctor_get(v_toCold_148_, 2);
v_hasTrace_150_ = lean_ctor_get_uint8(v_options_149_, sizeof(void*)*1);
if (v_hasTrace_150_ == 0)
{
v___y_141_ = v___y_147_;
goto v___jp_140_;
}
else
{
lean_object* v_inheritedTraceOptions_151_; lean_object* v_cls_152_; lean_object* v___x_153_; uint8_t v___x_154_; 
v_inheritedTraceOptions_151_ = lean_ctor_get(v_toCold_148_, 11);
v_cls_152_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__3));
v___x_153_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__6, &l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__6_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__6);
v___x_154_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_151_, v_options_149_, v___x_153_);
if (v___x_154_ == 0)
{
v___y_141_ = v___y_147_;
goto v___jp_140_;
}
else
{
lean_object* v___y_155_; uint8_t v___y_156_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_getVar___redArg(v_x_125_, v_a_129_, v_a_137_);
v___y_155_ = _res.v0;
v___y_156_ = _res.v1;
}
if (v___y_156_ == 0)
{
lean_object* v___y_157_; uint8_t v___y_158_; 
lean_inc_ref(v_c_u2081_126_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_pp___redArg(v_c_u2081_126_, v_a_129_, v_a_137_);
v___y_157_ = _res.v0;
v___y_158_ = _res.v1;
}
if (v___y_158_ == 0)
{
lean_object* v___y_159_; uint8_t v___y_160_; 
lean_inc_ref(v_c_u2082_128_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_pp___redArg(v_c_u2082_128_, v_a_129_, v_a_137_);
v___y_159_ = _res.v0;
v___y_160_ = _res.v1;
}
if (v___y_160_ == 0)
{
lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_165_; lean_object* v___x_166_; lean_object* v___y_167_; uint8_t v___y_168_; 
v___x_161_ = l_Lean_MessageData_ofExpr(v___y_155_);
v___x_162_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__8, &l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__8_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__8);
v___x_163_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_163_, 0, v___x_161_);
lean_ctor_set(v___x_163_, 1, v___x_162_);
v___x_164_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_164_, 0, v___x_163_);
lean_ctor_set(v___x_164_, 1, v___y_157_);
v___x_165_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_165_, 0, v___x_164_);
lean_ctor_set(v___x_165_, 1, v___x_162_);
v___x_166_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_166_, 0, v___x_165_);
lean_ctor_set(v___x_166_, 1, v___y_159_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq_spec__0___redArg(v_cls_152_, v___x_166_, v_a_135_, v_a_136_, v_a_137_, v_a_138_);
v___y_167_ = _res.v0;
v___y_168_ = _res.v1;
}
if (v___y_168_ == 0)
{
lean_dec(v___y_167_);
v___y_141_ = v___y_147_;
goto v___jp_140_;
}
else
{
uint8_t v_tag_169_; 
lean_dec_ref(v___y_147_);
lean_dec_ref(v_c_u2082_128_);
lean_dec_ref(v_c_u2081_126_);
lean_dec(v_x_125_);
v_tag_169_ = 1;
struct lean_results_1 _res = {v___y_167_, v_tag_169_};
return _res;
}
}
else
{
uint8_t v_tag_170_; 
lean_dec(v___y_157_);
lean_dec(v___y_155_);
lean_dec_ref(v___y_147_);
lean_dec_ref(v_c_u2082_128_);
lean_dec_ref(v_c_u2081_126_);
lean_dec(v_x_125_);
v_tag_170_ = 1;
struct lean_results_1 _res = {v___y_159_, v_tag_170_};
return _res;
}
}
else
{
uint8_t v_tag_171_; 
lean_dec(v___y_155_);
lean_dec_ref(v___y_147_);
lean_dec_ref(v_c_u2082_128_);
lean_dec_ref(v_c_u2081_126_);
lean_dec(v_x_125_);
v_tag_171_ = 1;
struct lean_results_1 _res = {v___y_157_, v_tag_171_};
return _res;
}
}
else
{
uint8_t v_tag_172_; 
lean_dec_ref(v___y_147_);
lean_dec_ref(v_c_u2082_128_);
lean_dec_ref(v_c_u2081_126_);
lean_dec(v_x_125_);
v_tag_172_ = 1;
struct lean_results_1 _res = {v___y_155_, v_tag_172_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___boxed(lean_object* v_a_185_, lean_object* v_x_186_, lean_object* v_c_u2081_187_, lean_object* v_b_188_, lean_object* v_c_u2082_189_, lean_object* v_a_190_, lean_object* v_a_191_, lean_object* v_a_192_, lean_object* v_a_193_, lean_object* v_a_194_, lean_object* v_a_195_, lean_object* v_a_196_, lean_object* v_a_197_, lean_object* v_a_198_, lean_object* v_a_199_, lean_object* v_a_200_){
_start:
{
lean_object* v_res_201_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq(v_a_185_, v_x_186_, v_c_u2081_187_, v_b_188_, v_c_u2082_189_, v_a_190_, v_a_191_, v_a_192_, v_a_193_, v_a_194_, v_a_195_, v_a_196_, v_a_197_, v_a_198_, v_a_199_);
v_res_201_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_201_, 0, _res.v0);
}
lean_dec(v_a_199_);
lean_dec_ref(v_a_198_);
lean_dec(v_a_197_);
lean_dec_ref(v_a_196_);
lean_dec(v_a_195_);
lean_dec_ref(v_a_194_);
lean_dec(v_a_193_);
lean_dec_ref(v_a_192_);
lean_dec(v_a_191_);
lean_dec(v_a_190_);
lean_dec(v_b_188_);
lean_dec(v_a_185_);
return v_res_201_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq_spec__0(lean_object* v_cls_202_, lean_object* v_msg_203_, lean_object* v___y_204_, lean_object* v___y_205_, lean_object* v___y_206_, lean_object* v___y_207_, lean_object* v___y_208_, lean_object* v___y_209_, lean_object* v___y_210_, lean_object* v___y_211_, lean_object* v___y_212_, lean_object* v___y_213_){
_start:
{
return l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq_spec__0___redArg(v_cls_202_, v_msg_203_, v___y_210_, v___y_211_, v___y_212_, v___y_213_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq_spec__0___boxed(lean_object* v_cls_217_, lean_object* v_msg_218_, lean_object* v___y_219_, lean_object* v___y_220_, lean_object* v___y_221_, lean_object* v___y_222_, lean_object* v___y_223_, lean_object* v___y_224_, lean_object* v___y_225_, lean_object* v___y_226_, lean_object* v___y_227_, lean_object* v___y_228_, lean_object* v___y_229_){
_start:
{
lean_object* v_res_230_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq_spec__0(v_cls_217_, v_msg_218_, v___y_219_, v___y_220_, v___y_221_, v___y_222_, v___y_223_, v___y_224_, v___y_225_, v___y_226_, v___y_227_, v___y_228_);
v_res_230_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_230_, 0, _res.v0);
}
lean_dec(v___y_228_);
lean_dec_ref(v___y_227_);
lean_dec(v___y_226_);
lean_dec_ref(v___y_225_);
lean_dec(v___y_224_);
lean_dec_ref(v___y_223_);
lean_dec(v___y_222_);
lean_dec_ref(v___y_221_);
lean_dec(v___y_220_);
lean_dec(v___y_219_);
return v_res_230_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_236_; lean_object* v___x_237_; 
v___x_236_ = l_Lean_maxRecDepthErrorMessage;
v___x_237_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_237_, 0, v___x_236_);
return v___x_237_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts_spec__0___redArg___closed__4(void){
_start:
{
lean_object* v___x_238_; lean_object* v___x_239_; 
v___x_238_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts_spec__0___redArg___closed__3, &l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts_spec__0___redArg___closed__3_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts_spec__0___redArg___closed__3);
v___x_239_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_239_, 0, v___x_238_);
return v___x_239_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts_spec__0___redArg___closed__5(void){
_start:
{
lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; 
v___x_240_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts_spec__0___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts_spec__0___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts_spec__0___redArg___closed__4);
v___x_241_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts_spec__0___redArg___closed__2));
v___x_242_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_242_, 0, v___x_241_);
lean_ctor_set(v___x_242_, 1, v___x_240_);
return v___x_242_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts_spec__0___redArg(lean_object* v_ref_243_){
_start:
{
lean_object* v___x_245_; lean_object* v___x_246_; uint8_t v_tag_247_; 
v___x_245_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts_spec__0___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts_spec__0___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts_spec__0___redArg___closed__5);
v___x_246_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_246_, 0, v_ref_243_);
lean_ctor_set(v___x_246_, 1, v___x_245_);
v_tag_247_ = 1;
struct lean_results_1 _res = {v___x_246_, v_tag_247_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts_spec__0___redArg___boxed(lean_object* v_ref_248_, lean_object* v___y_249_){
_start:
{
lean_object* v_res_250_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts_spec__0___redArg(v_ref_248_);
v_res_250_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_250_, 0, _res.v0);
}
return v_res_250_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts_spec__0(lean_object* v_00_u03b1_251_, lean_object* v_ref_252_, lean_object* v___y_253_, lean_object* v___y_254_, lean_object* v___y_255_, lean_object* v___y_256_, lean_object* v___y_257_, lean_object* v___y_258_, lean_object* v___y_259_, lean_object* v___y_260_, lean_object* v___y_261_, lean_object* v___y_262_){
_start:
{
return l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts_spec__0___redArg(v_ref_252_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts_spec__0___boxed(lean_object* v_00_u03b1_266_, lean_object* v_ref_267_, lean_object* v___y_268_, lean_object* v___y_269_, lean_object* v___y_270_, lean_object* v___y_271_, lean_object* v___y_272_, lean_object* v___y_273_, lean_object* v___y_274_, lean_object* v___y_275_, lean_object* v___y_276_, lean_object* v___y_277_, lean_object* v___y_278_){
_start:
{
lean_object* v_res_279_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts_spec__0(v_00_u03b1_266_, v_ref_267_, v___y_268_, v___y_269_, v___y_270_, v___y_271_, v___y_272_, v___y_273_, v___y_274_, v___y_275_, v___y_276_, v___y_277_);
v_res_279_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_279_, 0, _res.v0);
}
lean_dec(v___y_277_);
lean_dec_ref(v___y_276_);
lean_dec(v___y_275_);
lean_dec_ref(v___y_274_);
lean_dec(v___y_273_);
lean_dec_ref(v___y_272_);
lean_dec(v___y_271_);
lean_dec_ref(v___y_270_);
lean_dec(v___y_269_);
lean_dec(v___y_268_);
return v_res_279_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts(lean_object* v_c_280_, lean_object* v_a_281_, lean_object* v_a_282_, lean_object* v_a_283_, lean_object* v_a_284_, lean_object* v_a_285_, lean_object* v_a_286_, lean_object* v_a_287_, lean_object* v_a_288_, lean_object* v_a_289_, lean_object* v_a_290_){
_start:
{
lean_object* v_p_292_; lean_object* v_toCold_293_; lean_object* v_currRecDepth_294_; lean_object* v_ref_295_; uint16_t v_optionFlags_296_; uint8_t v_suppressElabErrors_297_; uint8_t v_checkDeprecated_298_; uint8_t v_isRecordingDeps_299_; lean_object* v_maxRecDepth_319_; lean_object* v___x_320_; uint8_t v___x_321_; 
v_p_292_ = lean_ctor_get(v_c_280_, 0);
v_toCold_293_ = lean_ctor_get(v_a_289_, 0);
lean_inc_ref(v_toCold_293_);
v_currRecDepth_294_ = lean_ctor_get(v_a_289_, 1);
lean_inc(v_currRecDepth_294_);
v_ref_295_ = lean_ctor_get(v_a_289_, 2);
lean_inc(v_ref_295_);
v_optionFlags_296_ = lean_ctor_get_uint16(v_a_289_, sizeof(void*)*3);
v_suppressElabErrors_297_ = lean_ctor_get_uint8(v_a_289_, sizeof(void*)*3 + 2);
v_checkDeprecated_298_ = lean_ctor_get_uint8(v_a_289_, sizeof(void*)*3 + 3);
v_isRecordingDeps_299_ = lean_ctor_get_uint8(v_a_289_, sizeof(void*)*3 + 4);
lean_dec_ref(v_a_289_);
v_maxRecDepth_319_ = lean_ctor_get(v_toCold_293_, 3);
v___x_320_ = lean_unsigned_to_nat(0u);
v___x_321_ = lean_nat_dec_eq(v_maxRecDepth_319_, v___x_320_);
if (v___x_321_ == 0)
{
uint8_t v___x_322_; 
v___x_322_ = lean_nat_dec_eq(v_currRecDepth_294_, v_maxRecDepth_319_);
if (v___x_322_ == 0)
{
goto v___jp_300_;
}
else
{
lean_dec(v_currRecDepth_294_);
lean_dec_ref(v_toCold_293_);
lean_dec_ref(v_c_280_);
return l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts_spec__0___redArg(v_ref_295_);
}
}
else
{
goto v___jp_300_;
}
v___jp_300_:
{
lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___y_304_; uint8_t v___y_305_; 
v___x_301_ = lean_unsigned_to_nat(1u);
v___x_302_ = lean_nat_add(v_currRecDepth_294_, v___x_301_);
lean_dec(v_currRecDepth_294_);
v___x_303_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_303_, 0, v_toCold_293_);
lean_ctor_set(v___x_303_, 1, v___x_302_);
lean_ctor_set(v___x_303_, 2, v_ref_295_);
lean_ctor_set_uint16(v___x_303_, sizeof(void*)*3, v_optionFlags_296_);
lean_ctor_set_uint8(v___x_303_, sizeof(void*)*3 + 2, v_suppressElabErrors_297_);
lean_ctor_set_uint8(v___x_303_, sizeof(void*)*3 + 3, v_checkDeprecated_298_);
lean_ctor_set_uint8(v___x_303_, sizeof(void*)*3 + 4, v_isRecordingDeps_299_);
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_findVarToSubst___redArg(v_p_292_, v_a_281_, v___x_303_);
v___y_304_ = _res.v0;
v___y_305_ = _res.v1;
}
if (v___y_305_ == 0)
{
if (lean_obj_tag(v___y_304_) == 1)
{
lean_object* v_val_306_; lean_object* v_snd_307_; lean_object* v_snd_308_; lean_object* v_fst_309_; lean_object* v_fst_310_; lean_object* v_p_311_; lean_object* v___x_312_; lean_object* v___y_313_; uint8_t v___y_314_; 
v_val_306_ = lean_ctor_get(v___y_304_, 0);
lean_inc(v_val_306_);
lean_dec_ref_known(v___y_304_, 1);
v_snd_307_ = lean_ctor_get(v_val_306_, 1);
lean_inc(v_snd_307_);
v_snd_308_ = lean_ctor_get(v_snd_307_, 1);
lean_inc(v_snd_308_);
v_fst_309_ = lean_ctor_get(v_val_306_, 0);
lean_inc(v_fst_309_);
lean_dec(v_val_306_);
v_fst_310_ = lean_ctor_get(v_snd_307_, 0);
lean_inc(v_fst_310_);
lean_dec(v_snd_307_);
v_p_311_ = lean_ctor_get(v_snd_308_, 0);
v___x_312_ = l_Int_Internal_Linear_Poly_coeff(v_p_311_, v_fst_310_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq(v___x_312_, v_fst_310_, v_snd_308_, v_fst_309_, v_c_280_, v_a_281_, v_a_282_, v_a_283_, v_a_284_, v_a_285_, v_a_286_, v_a_287_, v_a_288_, v___x_303_, v_a_290_);
v___y_313_ = _res.v0;
v___y_314_ = _res.v1;
}
lean_dec(v_fst_309_);
lean_dec(v___x_312_);
if (v___y_314_ == 0)
{
v_c_280_ = v___y_313_;
v_a_289_ = v___x_303_;
goto _start;
}
else
{
lean_dec_ref_known(v___x_303_, 3);
struct lean_results_1 _res = {v___y_313_, v___y_314_};
return _res;
}
}
else
{
uint8_t v_tag_317_; 
lean_dec(v___y_304_);
lean_dec_ref_known(v___x_303_, 3);
v_tag_317_ = 0;
struct lean_results_1 _res = {v_c_280_, v_tag_317_};
return _res;
}
}
else
{
uint8_t v_tag_318_; 
lean_dec_ref_known(v___x_303_, 3);
lean_dec_ref(v_c_280_);
v_tag_318_ = 1;
struct lean_results_1 _res = {v___y_304_, v_tag_318_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts___boxed(lean_object* v_c_325_, lean_object* v_a_326_, lean_object* v_a_327_, lean_object* v_a_328_, lean_object* v_a_329_, lean_object* v_a_330_, lean_object* v_a_331_, lean_object* v_a_332_, lean_object* v_a_333_, lean_object* v_a_334_, lean_object* v_a_335_, lean_object* v_a_336_){
_start:
{
lean_object* v_res_337_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts(v_c_325_, v_a_326_, v_a_327_, v_a_328_, v_a_329_, v_a_330_, v_a_331_, v_a_332_, v_a_333_, v_a_334_, v_a_335_);
v_res_337_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_337_, 0, _res.v0);
}
lean_dec(v_a_335_);
lean_dec(v_a_333_);
lean_dec_ref(v_a_332_);
lean_dec(v_a_331_);
lean_dec_ref(v_a_330_);
lean_dec(v_a_329_);
lean_dec_ref(v_a_328_);
lean_dec(v_a_327_);
lean_dec(v_a_326_);
return v_res_337_;
}
}
LEAN_EXPORT uint8_t l_Int_Internal_Linear_Poly_isNegEq(lean_object* v_p_u2081_338_, lean_object* v_p_u2082_339_){
_start:
{
if (lean_ptr_tag(v_p_u2081_338_) == 0)
{
if (lean_ptr_tag(v_p_u2082_339_) == 0)
{
lean_object* v_k_340_; lean_object* v_k_341_; lean_object* v___x_342_; uint8_t v___x_343_; 
v_k_340_ = lean_ctor_get(v_p_u2081_338_, 0);
v_k_341_ = lean_ctor_get(v_p_u2082_339_, 0);
v___x_342_ = lean_int_neg(v_k_341_);
v___x_343_ = lean_int_dec_eq(v_k_340_, v___x_342_);
lean_dec(v___x_342_);
return v___x_343_;
}
else
{
uint8_t v___x_344_; 
v___x_344_ = 0;
return v___x_344_;
}
}
else
{
if (lean_ptr_tag(v_p_u2082_339_) == 1)
{
lean_object* v_k_345_; lean_object* v_v_346_; lean_object* v_p_347_; lean_object* v_k_348_; lean_object* v_v_349_; lean_object* v_p_350_; lean_object* v___x_351_; uint8_t v___x_352_; 
v_k_345_ = lean_ctor_get(v_p_u2081_338_, 0);
v_v_346_ = lean_ctor_get(v_p_u2081_338_, 1);
v_p_347_ = lean_ctor_get(v_p_u2081_338_, 2);
v_k_348_ = lean_ctor_get(v_p_u2082_339_, 0);
v_v_349_ = lean_ctor_get(v_p_u2082_339_, 1);
v_p_350_ = lean_ctor_get(v_p_u2082_339_, 2);
v___x_351_ = lean_int_neg(v_k_348_);
v___x_352_ = lean_int_dec_eq(v_k_345_, v___x_351_);
lean_dec(v___x_351_);
if (v___x_352_ == 0)
{
return v___x_352_;
}
else
{
uint8_t v___x_353_; 
v___x_353_ = lean_nat_dec_eq(v_v_346_, v_v_349_);
if (v___x_353_ == 0)
{
return v___x_353_;
}
else
{
v_p_u2081_338_ = v_p_347_;
v_p_u2082_339_ = v_p_350_;
goto _start;
}
}
}
else
{
uint8_t v___x_355_; 
v___x_355_ = 0;
return v___x_355_;
}
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_isNegEq___boxed(lean_object* v_p_u2081_356_, lean_object* v_p_u2082_357_){
_start:
{
uint8_t v_res_358_; lean_object* v_r_359_; 
v_res_358_ = l_Int_Internal_Linear_Poly_isNegEq(v_p_u2081_356_, v_p_u2082_357_);
lean_dec_ref(v_p_u2082_357_);
lean_dec_ref(v_p_u2081_356_);
v_r_359_ = lean_box(v_res_358_);
return v_r_359_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__0_spec__1(lean_object* v_c_360_, lean_object* v_as_361_, size_t v_i_362_, size_t v_stop_363_, lean_object* v_b_364_){
_start:
{
lean_object* v___y_366_; uint8_t v___x_370_; 
v___x_370_ = lean_usize_dec_eq(v_i_362_, v_stop_363_);
if (v___x_370_ == 0)
{
lean_object* v___x_371_; lean_object* v_p_372_; lean_object* v_p_373_; uint8_t v___x_374_; 
v___x_371_ = lean_array_uget_borrowed(v_as_361_, v_i_362_);
v_p_372_ = lean_ctor_get(v___x_371_, 0);
v_p_373_ = lean_ctor_get(v_c_360_, 0);
v___x_374_ = l_Int_Internal_Linear_instBEqPoly_beq(v_p_372_, v_p_373_);
if (v___x_374_ == 0)
{
lean_object* v___x_375_; 
lean_inc(v___x_371_);
v___x_375_ = l_Lean_PersistentArray_push___redArg(v_b_364_, v___x_371_);
v___y_366_ = v___x_375_;
goto v___jp_365_;
}
else
{
v___y_366_ = v_b_364_;
goto v___jp_365_;
}
}
else
{
return v_b_364_;
}
v___jp_365_:
{
size_t v___x_367_; size_t v___x_368_; 
v___x_367_ = ((size_t)1ULL);
v___x_368_ = lean_usize_add(v_i_362_, v___x_367_);
v_i_362_ = v___x_368_;
v_b_364_ = v___y_366_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__0_spec__1___boxed(lean_object* v_c_376_, lean_object* v_as_377_, lean_object* v_i_378_, lean_object* v_stop_379_, lean_object* v_b_380_){
_start:
{
size_t v_i_boxed_381_; size_t v_stop_boxed_382_; lean_object* v_res_383_; 
v_i_boxed_381_ = lean_unbox_usize(v_i_378_);
lean_dec(v_i_378_);
v_stop_boxed_382_ = lean_unbox_usize(v_stop_379_);
lean_dec(v_stop_379_);
v_res_383_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__0_spec__1(v_c_376_, v_as_377_, v_i_boxed_381_, v_stop_boxed_382_, v_b_380_);
lean_dec_ref(v_as_377_);
lean_dec_ref(v_c_376_);
return v_res_383_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__0_spec__2(lean_object* v_c_384_, lean_object* v_x_385_, lean_object* v_x_386_){
_start:
{
if (lean_ptr_tag(v_x_385_) == 0)
{
lean_object* v_cs_387_; lean_object* v___x_388_; lean_object* v___x_389_; uint8_t v___x_390_; 
v_cs_387_ = lean_ctor_get(v_x_385_, 0);
v___x_388_ = lean_unsigned_to_nat(0u);
v___x_389_ = lean_array_get_size(v_cs_387_);
v___x_390_ = lean_nat_dec_lt(v___x_388_, v___x_389_);
if (v___x_390_ == 0)
{
return v_x_386_;
}
else
{
size_t v___x_391_; size_t v___x_392_; lean_object* v___x_393_; 
v___x_391_ = ((size_t)0ULL);
v___x_392_ = lean_usize_of_nat(v___x_389_);
v___x_393_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__0_spec__0_spec__1(v_c_384_, v_cs_387_, v___x_391_, v___x_392_, v_x_386_);
return v___x_393_;
}
}
else
{
lean_object* v_vs_394_; lean_object* v___x_395_; lean_object* v___x_396_; uint8_t v___x_397_; 
v_vs_394_ = lean_ctor_get(v_x_385_, 0);
v___x_395_ = lean_unsigned_to_nat(0u);
v___x_396_ = lean_array_get_size(v_vs_394_);
v___x_397_ = lean_nat_dec_lt(v___x_395_, v___x_396_);
if (v___x_397_ == 0)
{
return v_x_386_;
}
else
{
size_t v___x_398_; size_t v___x_399_; lean_object* v___x_400_; 
v___x_398_ = ((size_t)0ULL);
v___x_399_ = lean_usize_of_nat(v___x_396_);
v___x_400_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__0_spec__1(v_c_384_, v_vs_394_, v___x_398_, v___x_399_, v_x_386_);
return v___x_400_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__0_spec__0_spec__1(lean_object* v_c_401_, lean_object* v_as_402_, size_t v_i_403_, size_t v_stop_404_, lean_object* v_b_405_){
_start:
{
uint8_t v___x_406_; 
v___x_406_ = lean_usize_dec_eq(v_i_403_, v_stop_404_);
if (v___x_406_ == 0)
{
lean_object* v___x_407_; lean_object* v___x_408_; size_t v___x_409_; size_t v___x_410_; 
v___x_407_ = lean_array_uget_borrowed(v_as_402_, v_i_403_);
v___x_408_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__0_spec__2(v_c_401_, v___x_407_, v_b_405_);
v___x_409_ = ((size_t)1ULL);
v___x_410_ = lean_usize_add(v_i_403_, v___x_409_);
v_i_403_ = v___x_410_;
v_b_405_ = v___x_408_;
goto _start;
}
else
{
return v_b_405_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__0_spec__0_spec__1___boxed(lean_object* v_c_412_, lean_object* v_as_413_, lean_object* v_i_414_, lean_object* v_stop_415_, lean_object* v_b_416_){
_start:
{
size_t v_i_boxed_417_; size_t v_stop_boxed_418_; lean_object* v_res_419_; 
v_i_boxed_417_ = lean_unbox_usize(v_i_414_);
lean_dec(v_i_414_);
v_stop_boxed_418_ = lean_unbox_usize(v_stop_415_);
lean_dec(v_stop_415_);
v_res_419_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__0_spec__0_spec__1(v_c_412_, v_as_413_, v_i_boxed_417_, v_stop_boxed_418_, v_b_416_);
lean_dec_ref(v_as_413_);
lean_dec_ref(v_c_412_);
return v_res_419_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__0_spec__2___boxed(lean_object* v_c_420_, lean_object* v_x_421_, lean_object* v_x_422_){
_start:
{
lean_object* v_res_423_; 
v_res_423_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__0_spec__2(v_c_420_, v_x_421_, v_x_422_);
lean_dec_ref(v_x_421_);
lean_dec_ref(v_c_420_);
return v_res_423_;
}
}
static lean_object* _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__0_spec__0___closed__0(void){
_start:
{
lean_object* v___x_424_; 
v___x_424_ = l_Lean_instInhabitedPersistentArrayNode_default___redArg();
return v___x_424_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__0_spec__0(lean_object* v_c_425_, lean_object* v_x_426_, size_t v_x_427_, size_t v_x_428_, lean_object* v_x_429_){
_start:
{
if (lean_ptr_tag(v_x_426_) == 0)
{
lean_object* v_cs_430_; lean_object* v___x_431_; size_t v___x_432_; lean_object* v_j_433_; lean_object* v___x_434_; size_t v___x_435_; size_t v___x_436_; size_t v___x_437_; size_t v___x_438_; size_t v___x_439_; size_t v___x_440_; lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___x_444_; uint8_t v___x_445_; 
v_cs_430_ = lean_ctor_get(v_x_426_, 0);
v___x_431_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__0_spec__0___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__0_spec__0___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__0_spec__0___closed__0);
v___x_432_ = lean_usize_shift_right(v_x_427_, v_x_428_);
v_j_433_ = lean_usize_to_nat(v___x_432_);
v___x_434_ = lean_array_get_borrowed(v___x_431_, v_cs_430_, v_j_433_);
v___x_435_ = ((size_t)1ULL);
v___x_436_ = lean_usize_shift_left(v___x_435_, v_x_428_);
v___x_437_ = lean_usize_sub(v___x_436_, v___x_435_);
v___x_438_ = lean_usize_land(v_x_427_, v___x_437_);
v___x_439_ = ((size_t)5ULL);
v___x_440_ = lean_usize_sub(v_x_428_, v___x_439_);
v___x_441_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__0_spec__0(v_c_425_, v___x_434_, v___x_438_, v___x_440_, v_x_429_);
v___x_442_ = lean_unsigned_to_nat(1u);
v___x_443_ = lean_nat_add(v_j_433_, v___x_442_);
lean_dec(v_j_433_);
v___x_444_ = lean_array_get_size(v_cs_430_);
v___x_445_ = lean_nat_dec_lt(v___x_443_, v___x_444_);
if (v___x_445_ == 0)
{
lean_dec(v___x_443_);
return v___x_441_;
}
else
{
size_t v___x_446_; size_t v___x_447_; lean_object* v___x_448_; 
v___x_446_ = lean_usize_of_nat(v___x_443_);
lean_dec(v___x_443_);
v___x_447_ = lean_usize_of_nat(v___x_444_);
v___x_448_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__0_spec__0_spec__1(v_c_425_, v_cs_430_, v___x_446_, v___x_447_, v___x_441_);
return v___x_448_;
}
}
else
{
lean_object* v_vs_449_; lean_object* v___x_450_; lean_object* v___x_451_; uint8_t v___x_452_; 
v_vs_449_ = lean_ctor_get(v_x_426_, 0);
v___x_450_ = lean_usize_to_nat(v_x_427_);
v___x_451_ = lean_array_get_size(v_vs_449_);
v___x_452_ = lean_nat_dec_lt(v___x_450_, v___x_451_);
if (v___x_452_ == 0)
{
lean_dec(v___x_450_);
return v_x_429_;
}
else
{
size_t v___x_453_; size_t v___x_454_; lean_object* v___x_455_; 
v___x_453_ = lean_usize_of_nat(v___x_450_);
lean_dec(v___x_450_);
v___x_454_ = lean_usize_of_nat(v___x_451_);
v___x_455_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__0_spec__1(v_c_425_, v_vs_449_, v___x_453_, v___x_454_, v_x_429_);
return v___x_455_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__0_spec__0___boxed(lean_object* v_c_456_, lean_object* v_x_457_, lean_object* v_x_458_, lean_object* v_x_459_, lean_object* v_x_460_){
_start:
{
size_t v_x_1134__boxed_461_; size_t v_x_1135__boxed_462_; lean_object* v_res_463_; 
v_x_1134__boxed_461_ = lean_unbox_usize(v_x_458_);
lean_dec(v_x_458_);
v_x_1135__boxed_462_ = lean_unbox_usize(v_x_459_);
lean_dec(v_x_459_);
v_res_463_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__0_spec__0(v_c_456_, v_x_457_, v_x_1134__boxed_461_, v_x_1135__boxed_462_, v_x_460_);
lean_dec_ref(v_x_457_);
lean_dec_ref(v_c_456_);
return v_res_463_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__0(lean_object* v_c_464_, lean_object* v_t_465_, lean_object* v_init_466_, lean_object* v_start_467_){
_start:
{
lean_object* v___x_468_; uint8_t v___x_469_; 
v___x_468_ = lean_unsigned_to_nat(0u);
v___x_469_ = lean_nat_dec_eq(v_start_467_, v___x_468_);
if (v___x_469_ == 0)
{
lean_object* v_root_470_; lean_object* v_tail_471_; size_t v_shift_472_; lean_object* v_tailOff_473_; uint8_t v___x_474_; 
v_root_470_ = lean_ctor_get(v_t_465_, 0);
v_tail_471_ = lean_ctor_get(v_t_465_, 1);
v_shift_472_ = lean_ctor_get_usize(v_t_465_, 4);
v_tailOff_473_ = lean_ctor_get(v_t_465_, 3);
v___x_474_ = lean_nat_dec_le(v_tailOff_473_, v_start_467_);
if (v___x_474_ == 0)
{
size_t v___x_475_; lean_object* v___x_476_; lean_object* v___x_477_; uint8_t v___x_478_; 
v___x_475_ = lean_usize_of_nat(v_start_467_);
v___x_476_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__0_spec__0(v_c_464_, v_root_470_, v___x_475_, v_shift_472_, v_init_466_);
v___x_477_ = lean_array_get_size(v_tail_471_);
v___x_478_ = lean_nat_dec_lt(v___x_468_, v___x_477_);
if (v___x_478_ == 0)
{
return v___x_476_;
}
else
{
size_t v___x_479_; size_t v___x_480_; lean_object* v___x_481_; 
v___x_479_ = ((size_t)0ULL);
v___x_480_ = lean_usize_of_nat(v___x_477_);
v___x_481_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__0_spec__1(v_c_464_, v_tail_471_, v___x_479_, v___x_480_, v___x_476_);
return v___x_481_;
}
}
else
{
lean_object* v___x_482_; lean_object* v___x_483_; uint8_t v___x_484_; 
v___x_482_ = lean_nat_sub(v_start_467_, v_tailOff_473_);
v___x_483_ = lean_array_get_size(v_tail_471_);
v___x_484_ = lean_nat_dec_lt(v___x_482_, v___x_483_);
if (v___x_484_ == 0)
{
lean_dec(v___x_482_);
return v_init_466_;
}
else
{
size_t v___x_485_; size_t v___x_486_; lean_object* v___x_487_; 
v___x_485_ = lean_usize_of_nat(v___x_482_);
lean_dec(v___x_482_);
v___x_486_ = lean_usize_of_nat(v___x_483_);
v___x_487_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__0_spec__1(v_c_464_, v_tail_471_, v___x_485_, v___x_486_, v_init_466_);
return v___x_487_;
}
}
}
else
{
lean_object* v_root_488_; lean_object* v_tail_489_; lean_object* v___x_490_; lean_object* v___x_491_; uint8_t v___x_492_; 
v_root_488_ = lean_ctor_get(v_t_465_, 0);
v_tail_489_ = lean_ctor_get(v_t_465_, 1);
v___x_490_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__0_spec__2(v_c_464_, v_root_488_, v_init_466_);
v___x_491_ = lean_array_get_size(v_tail_489_);
v___x_492_ = lean_nat_dec_lt(v___x_468_, v___x_491_);
if (v___x_492_ == 0)
{
return v___x_490_;
}
else
{
size_t v___x_493_; size_t v___x_494_; lean_object* v___x_495_; 
v___x_493_ = ((size_t)0ULL);
v___x_494_ = lean_usize_of_nat(v___x_491_);
v___x_495_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__0_spec__1(v_c_464_, v_tail_489_, v___x_493_, v___x_494_, v___x_490_);
return v___x_495_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__0___boxed(lean_object* v_c_496_, lean_object* v_t_497_, lean_object* v_init_498_, lean_object* v_start_499_){
_start:
{
lean_object* v_res_500_; 
v_res_500_ = l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__0(v_c_496_, v_t_497_, v_init_498_, v_start_499_);
lean_dec(v_start_499_);
lean_dec_ref(v_t_497_);
lean_dec_ref(v_c_496_);
return v_res_500_;
}
}
static lean_object* _init_l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__1_spec__4___closed__0(void){
_start:
{
lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v___x_503_; 
v___x_501_ = lean_unsigned_to_nat(32u);
v___x_502_ = lean_mk_empty_array_with_capacity(v___x_501_);
v___x_503_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_503_, 0, v___x_502_);
return v___x_503_;
}
}
static lean_object* _init_l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__1_spec__4___closed__1(void){
_start:
{
size_t v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; 
v___x_504_ = ((size_t)5ULL);
v___x_505_ = lean_unsigned_to_nat(0u);
v___x_506_ = lean_unsigned_to_nat(32u);
v___x_507_ = lean_mk_empty_array_with_capacity(v___x_506_);
v___x_508_ = lean_obj_once(&l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__1_spec__4___closed__0, &l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__1_spec__4___closed__0_once, _init_l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__1_spec__4___closed__0);
v___x_509_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_509_, 0, v___x_508_);
lean_ctor_set(v___x_509_, 1, v___x_507_);
lean_ctor_set(v___x_509_, 2, v___x_505_);
lean_ctor_set(v___x_509_, 3, v___x_505_);
lean_ctor_set_usize(v___x_509_, 4, v___x_504_);
return v___x_509_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__1_spec__4(lean_object* v_c_510_, lean_object* v_x_511_, size_t v_x_512_, size_t v_x_513_){
_start:
{
if (lean_ptr_tag(v_x_511_) == 0)
{
lean_object* v_cs_514_; size_t v_j_515_; lean_object* v___x_516_; lean_object* v___x_517_; uint8_t v___x_518_; 
v_cs_514_ = lean_ctor_get(v_x_511_, 0);
v_j_515_ = lean_usize_shift_right(v_x_512_, v_x_513_);
v___x_516_ = lean_usize_to_nat(v_j_515_);
v___x_517_ = lean_array_get_size(v_cs_514_);
v___x_518_ = lean_nat_dec_lt(v___x_516_, v___x_517_);
if (v___x_518_ == 0)
{
lean_dec(v___x_516_);
return v_x_511_;
}
else
{
lean_object* v___x_520_; uint8_t v_isShared_521_; uint8_t v_isSharedCheck_537_; 
lean_inc_ref(v_cs_514_);
v_isSharedCheck_537_ = !lean_is_exclusive(v_x_511_);
if (v_isSharedCheck_537_ == 0)
{
lean_object* v_unused_538_; 
v_unused_538_ = lean_ctor_get(v_x_511_, 0);
lean_dec(v_unused_538_);
v___x_520_ = v_x_511_;
v_isShared_521_ = v_isSharedCheck_537_;
goto v_resetjp_519_;
}
else
{
lean_dec(v_x_511_);
v___x_520_ = lean_box(0);
v_isShared_521_ = v_isSharedCheck_537_;
goto v_resetjp_519_;
}
v_resetjp_519_:
{
size_t v___x_522_; size_t v___x_523_; size_t v___x_524_; size_t v_i_525_; size_t v___x_526_; size_t v_shift_527_; lean_object* v_xs_528_; lean_object* v_v_529_; lean_object* v___x_530_; lean_object* v_xs_x27_531_; lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v___x_535_; 
v___x_522_ = ((size_t)1ULL);
v___x_523_ = lean_usize_shift_left(v___x_522_, v_x_513_);
v___x_524_ = lean_usize_sub(v___x_523_, v___x_522_);
v_i_525_ = lean_usize_land(v_x_512_, v___x_524_);
v___x_526_ = ((size_t)5ULL);
v_shift_527_ = lean_usize_sub(v_x_513_, v___x_526_);
v_xs_528_ = lean_ensure_exclusive_array(v_cs_514_);
v_v_529_ = lean_array_fget_borrowed(v_xs_528_, v___x_516_);
v___x_530_ = lean_box(0);
v_xs_x27_531_ = lean_array_fset_exclusive_no_dec(v_xs_528_, v___x_516_, v___x_530_);
v___x_532_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__1_spec__4(v_c_510_, v_v_529_, v_i_525_, v_shift_527_);
v___x_533_ = lean_array_fset(v_xs_x27_531_, v___x_516_, v___x_532_);
lean_dec(v___x_516_);
if (v_isShared_521_ == 0)
{
lean_ctor_set(v___x_520_, 0, v___x_533_);
v___x_535_ = v___x_520_;
goto v_reusejp_534_;
}
else
{
lean_object* v_reuseFailAlloc_536_; 
v_reuseFailAlloc_536_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_536_, 0, v___x_533_);
v___x_535_ = v_reuseFailAlloc_536_;
goto v_reusejp_534_;
}
v_reusejp_534_:
{
return v___x_535_;
}
}
}
}
else
{
lean_object* v_vs_539_; lean_object* v___x_540_; lean_object* v___x_541_; uint8_t v___x_542_; 
v_vs_539_ = lean_ctor_get(v_x_511_, 0);
v___x_540_ = lean_usize_to_nat(v_x_512_);
v___x_541_ = lean_array_get_size(v_vs_539_);
v___x_542_ = lean_nat_dec_lt(v___x_540_, v___x_541_);
if (v___x_542_ == 0)
{
lean_dec(v___x_540_);
return v_x_511_;
}
else
{
lean_object* v___x_544_; uint8_t v_isShared_545_; uint8_t v_isSharedCheck_557_; 
lean_inc_ref(v_vs_539_);
v_isSharedCheck_557_ = !lean_is_exclusive(v_x_511_);
if (v_isSharedCheck_557_ == 0)
{
lean_object* v_unused_558_; 
v_unused_558_ = lean_ctor_get(v_x_511_, 0);
lean_dec(v_unused_558_);
v___x_544_ = v_x_511_;
v_isShared_545_ = v_isSharedCheck_557_;
goto v_resetjp_543_;
}
else
{
lean_dec(v_x_511_);
v___x_544_ = lean_box(0);
v_isShared_545_ = v_isSharedCheck_557_;
goto v_resetjp_543_;
}
v_resetjp_543_:
{
lean_object* v_xs_546_; lean_object* v_v_547_; lean_object* v___x_548_; lean_object* v_xs_x27_549_; lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___x_555_; 
v_xs_546_ = lean_ensure_exclusive_array(v_vs_539_);
v_v_547_ = lean_array_fget_borrowed(v_xs_546_, v___x_540_);
v___x_548_ = lean_box(0);
v_xs_x27_549_ = lean_array_fset_exclusive_no_dec(v_xs_546_, v___x_540_, v___x_548_);
v___x_550_ = lean_unsigned_to_nat(0u);
v___x_551_ = lean_obj_once(&l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__1_spec__4___closed__1, &l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__1_spec__4___closed__1_once, _init_l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__1_spec__4___closed__1);
v___x_552_ = l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__0(v_c_510_, v_v_547_, v___x_551_, v___x_550_);
lean_dec(v_v_547_);
v___x_553_ = lean_array_fset(v_xs_x27_549_, v___x_540_, v___x_552_);
lean_dec(v___x_540_);
if (v_isShared_545_ == 0)
{
lean_ctor_set(v___x_544_, 0, v___x_553_);
v___x_555_ = v___x_544_;
goto v_reusejp_554_;
}
else
{
lean_object* v_reuseFailAlloc_556_; 
v_reuseFailAlloc_556_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_556_, 0, v___x_553_);
v___x_555_ = v_reuseFailAlloc_556_;
goto v_reusejp_554_;
}
v_reusejp_554_:
{
return v___x_555_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__1_spec__4___boxed(lean_object* v_c_559_, lean_object* v_x_560_, lean_object* v_x_561_, lean_object* v_x_562_){
_start:
{
size_t v_x_1261__boxed_563_; size_t v_x_1262__boxed_564_; lean_object* v_res_565_; 
v_x_1261__boxed_563_ = lean_unbox_usize(v_x_561_);
lean_dec(v_x_561_);
v_x_1262__boxed_564_ = lean_unbox_usize(v_x_562_);
lean_dec(v_x_562_);
v_res_565_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__1_spec__4(v_c_559_, v_x_560_, v_x_1261__boxed_563_, v_x_1262__boxed_564_);
lean_dec_ref(v_c_559_);
return v_res_565_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__1(lean_object* v_c_566_, lean_object* v_t_567_, lean_object* v_i_568_){
_start:
{
lean_object* v_root_569_; lean_object* v_tail_570_; lean_object* v_size_571_; size_t v_shift_572_; lean_object* v_tailOff_573_; lean_object* v___x_575_; uint8_t v_isShared_576_; uint8_t v_isSharedCheck_602_; 
v_root_569_ = lean_ctor_get(v_t_567_, 0);
v_tail_570_ = lean_ctor_get(v_t_567_, 1);
v_size_571_ = lean_ctor_get(v_t_567_, 2);
v_shift_572_ = lean_ctor_get_usize(v_t_567_, 4);
v_tailOff_573_ = lean_ctor_get(v_t_567_, 3);
v_isSharedCheck_602_ = !lean_is_exclusive(v_t_567_);
if (v_isSharedCheck_602_ == 0)
{
v___x_575_ = v_t_567_;
v_isShared_576_ = v_isSharedCheck_602_;
goto v_resetjp_574_;
}
else
{
lean_inc(v_tailOff_573_);
lean_inc(v_size_571_);
lean_inc(v_tail_570_);
lean_inc(v_root_569_);
lean_dec(v_t_567_);
v___x_575_ = lean_box(0);
v_isShared_576_ = v_isSharedCheck_602_;
goto v_resetjp_574_;
}
v_resetjp_574_:
{
uint8_t v___x_577_; 
v___x_577_ = lean_nat_dec_le(v_tailOff_573_, v_i_568_);
if (v___x_577_ == 0)
{
size_t v___x_578_; lean_object* v___x_579_; lean_object* v___x_581_; 
v___x_578_ = lean_usize_of_nat(v_i_568_);
v___x_579_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__1_spec__4(v_c_566_, v_root_569_, v___x_578_, v_shift_572_);
if (v_isShared_576_ == 0)
{
lean_ctor_set(v___x_575_, 0, v___x_579_);
v___x_581_ = v___x_575_;
goto v_reusejp_580_;
}
else
{
lean_object* v_reuseFailAlloc_582_; 
v_reuseFailAlloc_582_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_582_, 0, v___x_579_);
lean_ctor_set(v_reuseFailAlloc_582_, 1, v_tail_570_);
lean_ctor_set(v_reuseFailAlloc_582_, 2, v_size_571_);
lean_ctor_set(v_reuseFailAlloc_582_, 3, v_tailOff_573_);
lean_ctor_set_usize(v_reuseFailAlloc_582_, 4, v_shift_572_);
v___x_581_ = v_reuseFailAlloc_582_;
goto v_reusejp_580_;
}
v_reusejp_580_:
{
return v___x_581_;
}
}
else
{
lean_object* v___x_583_; lean_object* v___x_584_; uint8_t v___x_585_; 
v___x_583_ = lean_nat_sub(v_i_568_, v_tailOff_573_);
v___x_584_ = lean_array_get_size(v_tail_570_);
v___x_585_ = lean_nat_dec_lt(v___x_583_, v___x_584_);
if (v___x_585_ == 0)
{
lean_object* v___x_587_; 
lean_dec(v___x_583_);
if (v_isShared_576_ == 0)
{
v___x_587_ = v___x_575_;
goto v_reusejp_586_;
}
else
{
lean_object* v_reuseFailAlloc_588_; 
v_reuseFailAlloc_588_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_588_, 0, v_root_569_);
lean_ctor_set(v_reuseFailAlloc_588_, 1, v_tail_570_);
lean_ctor_set(v_reuseFailAlloc_588_, 2, v_size_571_);
lean_ctor_set(v_reuseFailAlloc_588_, 3, v_tailOff_573_);
lean_ctor_set_usize(v_reuseFailAlloc_588_, 4, v_shift_572_);
v___x_587_ = v_reuseFailAlloc_588_;
goto v_reusejp_586_;
}
v_reusejp_586_:
{
return v___x_587_;
}
}
else
{
lean_object* v_xs_589_; lean_object* v_v_590_; lean_object* v___x_591_; lean_object* v_xs_x27_592_; lean_object* v___x_593_; lean_object* v___x_594_; lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v___x_597_; lean_object* v___x_598_; lean_object* v___x_600_; 
v_xs_589_ = lean_ensure_exclusive_array(v_tail_570_);
v_v_590_ = lean_array_fget_borrowed(v_xs_589_, v___x_583_);
v___x_591_ = lean_box(0);
v_xs_x27_592_ = lean_array_fset_exclusive_no_dec(v_xs_589_, v___x_583_, v___x_591_);
v___x_593_ = lean_unsigned_to_nat(32u);
v___x_594_ = lean_mk_empty_array_with_capacity(v___x_593_);
lean_dec_ref(v___x_594_);
v___x_595_ = lean_unsigned_to_nat(0u);
v___x_596_ = lean_obj_once(&l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__1_spec__4___closed__1, &l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__1_spec__4___closed__1_once, _init_l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__1_spec__4___closed__1);
v___x_597_ = l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__0(v_c_566_, v_v_590_, v___x_596_, v___x_595_);
lean_dec(v_v_590_);
v___x_598_ = lean_array_fset(v_xs_x27_592_, v___x_583_, v___x_597_);
lean_dec(v___x_583_);
if (v_isShared_576_ == 0)
{
lean_ctor_set(v___x_575_, 1, v___x_598_);
v___x_600_ = v___x_575_;
goto v_reusejp_599_;
}
else
{
lean_object* v_reuseFailAlloc_601_; 
v_reuseFailAlloc_601_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_601_, 0, v_root_569_);
lean_ctor_set(v_reuseFailAlloc_601_, 1, v___x_598_);
lean_ctor_set(v_reuseFailAlloc_601_, 2, v_size_571_);
lean_ctor_set(v_reuseFailAlloc_601_, 3, v_tailOff_573_);
lean_ctor_set_usize(v_reuseFailAlloc_601_, 4, v_shift_572_);
v___x_600_ = v_reuseFailAlloc_601_;
goto v_reusejp_599_;
}
v_reusejp_599_:
{
return v___x_600_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__1___boxed(lean_object* v_c_603_, lean_object* v_t_604_, lean_object* v_i_605_){
_start:
{
lean_object* v_res_606_; 
v_res_606_ = l_Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__1(v_c_603_, v_t_604_, v_i_605_);
lean_dec(v_i_605_);
lean_dec_ref(v_c_603_);
return v_res_606_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase___redArg___lam__0(lean_object* v_c_607_, lean_object* v_v_608_, lean_object* v_s_609_){
_start:
{
lean_object* v_vars_610_; lean_object* v_varMap_611_; lean_object* v_varsHistory_612_; lean_object* v_natToIntMap_613_; lean_object* v_natDef_614_; lean_object* v_dvds_615_; lean_object* v_lowers_616_; lean_object* v_uppers_617_; lean_object* v_diseqs_618_; lean_object* v_elimEqs_619_; lean_object* v_active_620_; lean_object* v_elimStack_621_; lean_object* v_occurs_622_; lean_object* v_assignment_623_; lean_object* v_nextCnstrId_624_; uint8_t v_caseSplits_625_; lean_object* v_steps_626_; lean_object* v_penalties_627_; lean_object* v_numReorderRequests_628_; lean_object* v_conflict_x3f_629_; lean_object* v_diseqSplits_630_; lean_object* v_divMod_631_; uint8_t v_usedCommRing_632_; lean_object* v_nonlinearOccs_633_; lean_object* v___x_635_; uint8_t v_isShared_636_; uint8_t v_isSharedCheck_641_; 
v_vars_610_ = lean_ctor_get(v_s_609_, 0);
v_varMap_611_ = lean_ctor_get(v_s_609_, 1);
v_varsHistory_612_ = lean_ctor_get(v_s_609_, 2);
v_natToIntMap_613_ = lean_ctor_get(v_s_609_, 3);
v_natDef_614_ = lean_ctor_get(v_s_609_, 4);
v_dvds_615_ = lean_ctor_get(v_s_609_, 5);
v_lowers_616_ = lean_ctor_get(v_s_609_, 6);
v_uppers_617_ = lean_ctor_get(v_s_609_, 7);
v_diseqs_618_ = lean_ctor_get(v_s_609_, 8);
v_elimEqs_619_ = lean_ctor_get(v_s_609_, 9);
v_active_620_ = lean_ctor_get(v_s_609_, 10);
v_elimStack_621_ = lean_ctor_get(v_s_609_, 11);
v_occurs_622_ = lean_ctor_get(v_s_609_, 12);
v_assignment_623_ = lean_ctor_get(v_s_609_, 13);
v_nextCnstrId_624_ = lean_ctor_get(v_s_609_, 14);
v_caseSplits_625_ = lean_ctor_get_uint8(v_s_609_, sizeof(void*)*22);
v_steps_626_ = lean_ctor_get(v_s_609_, 15);
v_penalties_627_ = lean_ctor_get(v_s_609_, 16);
v_numReorderRequests_628_ = lean_ctor_get(v_s_609_, 17);
v_conflict_x3f_629_ = lean_ctor_get(v_s_609_, 18);
v_diseqSplits_630_ = lean_ctor_get(v_s_609_, 19);
v_divMod_631_ = lean_ctor_get(v_s_609_, 20);
v_usedCommRing_632_ = lean_ctor_get_uint8(v_s_609_, sizeof(void*)*22 + 1);
v_nonlinearOccs_633_ = lean_ctor_get(v_s_609_, 21);
v_isSharedCheck_641_ = !lean_is_exclusive(v_s_609_);
if (v_isSharedCheck_641_ == 0)
{
v___x_635_ = v_s_609_;
v_isShared_636_ = v_isSharedCheck_641_;
goto v_resetjp_634_;
}
else
{
lean_inc(v_nonlinearOccs_633_);
lean_inc(v_divMod_631_);
lean_inc(v_diseqSplits_630_);
lean_inc(v_conflict_x3f_629_);
lean_inc(v_numReorderRequests_628_);
lean_inc(v_penalties_627_);
lean_inc(v_steps_626_);
lean_inc(v_nextCnstrId_624_);
lean_inc(v_assignment_623_);
lean_inc(v_occurs_622_);
lean_inc(v_elimStack_621_);
lean_inc(v_active_620_);
lean_inc(v_elimEqs_619_);
lean_inc(v_diseqs_618_);
lean_inc(v_uppers_617_);
lean_inc(v_lowers_616_);
lean_inc(v_dvds_615_);
lean_inc(v_natDef_614_);
lean_inc(v_natToIntMap_613_);
lean_inc(v_varsHistory_612_);
lean_inc(v_varMap_611_);
lean_inc(v_vars_610_);
lean_dec(v_s_609_);
v___x_635_ = lean_box(0);
v_isShared_636_ = v_isSharedCheck_641_;
goto v_resetjp_634_;
}
v_resetjp_634_:
{
lean_object* v___x_637_; lean_object* v___x_639_; 
v___x_637_ = l_Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__1(v_c_607_, v_uppers_617_, v_v_608_);
if (v_isShared_636_ == 0)
{
lean_ctor_set(v___x_635_, 7, v___x_637_);
v___x_639_ = v___x_635_;
goto v_reusejp_638_;
}
else
{
lean_object* v_reuseFailAlloc_640_; 
v_reuseFailAlloc_640_ = lean_alloc_ctor(0, 22, 2);
lean_ctor_set(v_reuseFailAlloc_640_, 0, v_vars_610_);
lean_ctor_set(v_reuseFailAlloc_640_, 1, v_varMap_611_);
lean_ctor_set(v_reuseFailAlloc_640_, 2, v_varsHistory_612_);
lean_ctor_set(v_reuseFailAlloc_640_, 3, v_natToIntMap_613_);
lean_ctor_set(v_reuseFailAlloc_640_, 4, v_natDef_614_);
lean_ctor_set(v_reuseFailAlloc_640_, 5, v_dvds_615_);
lean_ctor_set(v_reuseFailAlloc_640_, 6, v_lowers_616_);
lean_ctor_set(v_reuseFailAlloc_640_, 7, v___x_637_);
lean_ctor_set(v_reuseFailAlloc_640_, 8, v_diseqs_618_);
lean_ctor_set(v_reuseFailAlloc_640_, 9, v_elimEqs_619_);
lean_ctor_set(v_reuseFailAlloc_640_, 10, v_active_620_);
lean_ctor_set(v_reuseFailAlloc_640_, 11, v_elimStack_621_);
lean_ctor_set(v_reuseFailAlloc_640_, 12, v_occurs_622_);
lean_ctor_set(v_reuseFailAlloc_640_, 13, v_assignment_623_);
lean_ctor_set(v_reuseFailAlloc_640_, 14, v_nextCnstrId_624_);
lean_ctor_set(v_reuseFailAlloc_640_, 15, v_steps_626_);
lean_ctor_set(v_reuseFailAlloc_640_, 16, v_penalties_627_);
lean_ctor_set(v_reuseFailAlloc_640_, 17, v_numReorderRequests_628_);
lean_ctor_set(v_reuseFailAlloc_640_, 18, v_conflict_x3f_629_);
lean_ctor_set(v_reuseFailAlloc_640_, 19, v_diseqSplits_630_);
lean_ctor_set(v_reuseFailAlloc_640_, 20, v_divMod_631_);
lean_ctor_set(v_reuseFailAlloc_640_, 21, v_nonlinearOccs_633_);
lean_ctor_set_uint8(v_reuseFailAlloc_640_, sizeof(void*)*22, v_caseSplits_625_);
lean_ctor_set_uint8(v_reuseFailAlloc_640_, sizeof(void*)*22 + 1, v_usedCommRing_632_);
v___x_639_ = v_reuseFailAlloc_640_;
goto v_reusejp_638_;
}
v_reusejp_638_:
{
return v___x_639_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase___redArg___lam__0___boxed(lean_object* v_c_642_, lean_object* v_v_643_, lean_object* v_s_644_){
_start:
{
lean_object* v_res_645_; 
v_res_645_ = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase___redArg___lam__0(v_c_642_, v_v_643_, v_s_644_);
lean_dec(v_v_643_);
lean_dec_ref(v_c_642_);
return v_res_645_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase___redArg___lam__1(lean_object* v_c_646_, lean_object* v_v_647_, lean_object* v_s_648_){
_start:
{
lean_object* v_vars_649_; lean_object* v_varMap_650_; lean_object* v_varsHistory_651_; lean_object* v_natToIntMap_652_; lean_object* v_natDef_653_; lean_object* v_dvds_654_; lean_object* v_lowers_655_; lean_object* v_uppers_656_; lean_object* v_diseqs_657_; lean_object* v_elimEqs_658_; lean_object* v_active_659_; lean_object* v_elimStack_660_; lean_object* v_occurs_661_; lean_object* v_assignment_662_; lean_object* v_nextCnstrId_663_; uint8_t v_caseSplits_664_; lean_object* v_steps_665_; lean_object* v_penalties_666_; lean_object* v_numReorderRequests_667_; lean_object* v_conflict_x3f_668_; lean_object* v_diseqSplits_669_; lean_object* v_divMod_670_; uint8_t v_usedCommRing_671_; lean_object* v_nonlinearOccs_672_; lean_object* v___x_674_; uint8_t v_isShared_675_; uint8_t v_isSharedCheck_680_; 
v_vars_649_ = lean_ctor_get(v_s_648_, 0);
v_varMap_650_ = lean_ctor_get(v_s_648_, 1);
v_varsHistory_651_ = lean_ctor_get(v_s_648_, 2);
v_natToIntMap_652_ = lean_ctor_get(v_s_648_, 3);
v_natDef_653_ = lean_ctor_get(v_s_648_, 4);
v_dvds_654_ = lean_ctor_get(v_s_648_, 5);
v_lowers_655_ = lean_ctor_get(v_s_648_, 6);
v_uppers_656_ = lean_ctor_get(v_s_648_, 7);
v_diseqs_657_ = lean_ctor_get(v_s_648_, 8);
v_elimEqs_658_ = lean_ctor_get(v_s_648_, 9);
v_active_659_ = lean_ctor_get(v_s_648_, 10);
v_elimStack_660_ = lean_ctor_get(v_s_648_, 11);
v_occurs_661_ = lean_ctor_get(v_s_648_, 12);
v_assignment_662_ = lean_ctor_get(v_s_648_, 13);
v_nextCnstrId_663_ = lean_ctor_get(v_s_648_, 14);
v_caseSplits_664_ = lean_ctor_get_uint8(v_s_648_, sizeof(void*)*22);
v_steps_665_ = lean_ctor_get(v_s_648_, 15);
v_penalties_666_ = lean_ctor_get(v_s_648_, 16);
v_numReorderRequests_667_ = lean_ctor_get(v_s_648_, 17);
v_conflict_x3f_668_ = lean_ctor_get(v_s_648_, 18);
v_diseqSplits_669_ = lean_ctor_get(v_s_648_, 19);
v_divMod_670_ = lean_ctor_get(v_s_648_, 20);
v_usedCommRing_671_ = lean_ctor_get_uint8(v_s_648_, sizeof(void*)*22 + 1);
v_nonlinearOccs_672_ = lean_ctor_get(v_s_648_, 21);
v_isSharedCheck_680_ = !lean_is_exclusive(v_s_648_);
if (v_isSharedCheck_680_ == 0)
{
v___x_674_ = v_s_648_;
v_isShared_675_ = v_isSharedCheck_680_;
goto v_resetjp_673_;
}
else
{
lean_inc(v_nonlinearOccs_672_);
lean_inc(v_divMod_670_);
lean_inc(v_diseqSplits_669_);
lean_inc(v_conflict_x3f_668_);
lean_inc(v_numReorderRequests_667_);
lean_inc(v_penalties_666_);
lean_inc(v_steps_665_);
lean_inc(v_nextCnstrId_663_);
lean_inc(v_assignment_662_);
lean_inc(v_occurs_661_);
lean_inc(v_elimStack_660_);
lean_inc(v_active_659_);
lean_inc(v_elimEqs_658_);
lean_inc(v_diseqs_657_);
lean_inc(v_uppers_656_);
lean_inc(v_lowers_655_);
lean_inc(v_dvds_654_);
lean_inc(v_natDef_653_);
lean_inc(v_natToIntMap_652_);
lean_inc(v_varsHistory_651_);
lean_inc(v_varMap_650_);
lean_inc(v_vars_649_);
lean_dec(v_s_648_);
v___x_674_ = lean_box(0);
v_isShared_675_ = v_isSharedCheck_680_;
goto v_resetjp_673_;
}
v_resetjp_673_:
{
lean_object* v___x_676_; lean_object* v___x_678_; 
v___x_676_ = l_Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__1(v_c_646_, v_lowers_655_, v_v_647_);
if (v_isShared_675_ == 0)
{
lean_ctor_set(v___x_674_, 6, v___x_676_);
v___x_678_ = v___x_674_;
goto v_reusejp_677_;
}
else
{
lean_object* v_reuseFailAlloc_679_; 
v_reuseFailAlloc_679_ = lean_alloc_ctor(0, 22, 2);
lean_ctor_set(v_reuseFailAlloc_679_, 0, v_vars_649_);
lean_ctor_set(v_reuseFailAlloc_679_, 1, v_varMap_650_);
lean_ctor_set(v_reuseFailAlloc_679_, 2, v_varsHistory_651_);
lean_ctor_set(v_reuseFailAlloc_679_, 3, v_natToIntMap_652_);
lean_ctor_set(v_reuseFailAlloc_679_, 4, v_natDef_653_);
lean_ctor_set(v_reuseFailAlloc_679_, 5, v_dvds_654_);
lean_ctor_set(v_reuseFailAlloc_679_, 6, v___x_676_);
lean_ctor_set(v_reuseFailAlloc_679_, 7, v_uppers_656_);
lean_ctor_set(v_reuseFailAlloc_679_, 8, v_diseqs_657_);
lean_ctor_set(v_reuseFailAlloc_679_, 9, v_elimEqs_658_);
lean_ctor_set(v_reuseFailAlloc_679_, 10, v_active_659_);
lean_ctor_set(v_reuseFailAlloc_679_, 11, v_elimStack_660_);
lean_ctor_set(v_reuseFailAlloc_679_, 12, v_occurs_661_);
lean_ctor_set(v_reuseFailAlloc_679_, 13, v_assignment_662_);
lean_ctor_set(v_reuseFailAlloc_679_, 14, v_nextCnstrId_663_);
lean_ctor_set(v_reuseFailAlloc_679_, 15, v_steps_665_);
lean_ctor_set(v_reuseFailAlloc_679_, 16, v_penalties_666_);
lean_ctor_set(v_reuseFailAlloc_679_, 17, v_numReorderRequests_667_);
lean_ctor_set(v_reuseFailAlloc_679_, 18, v_conflict_x3f_668_);
lean_ctor_set(v_reuseFailAlloc_679_, 19, v_diseqSplits_669_);
lean_ctor_set(v_reuseFailAlloc_679_, 20, v_divMod_670_);
lean_ctor_set(v_reuseFailAlloc_679_, 21, v_nonlinearOccs_672_);
lean_ctor_set_uint8(v_reuseFailAlloc_679_, sizeof(void*)*22, v_caseSplits_664_);
lean_ctor_set_uint8(v_reuseFailAlloc_679_, sizeof(void*)*22 + 1, v_usedCommRing_671_);
v___x_678_ = v_reuseFailAlloc_679_;
goto v_reusejp_677_;
}
v_reusejp_677_:
{
return v___x_678_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase___redArg___lam__1___boxed(lean_object* v_c_681_, lean_object* v_v_682_, lean_object* v_s_683_){
_start:
{
lean_object* v_res_684_; 
v_res_684_ = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase___redArg___lam__1(v_c_681_, v_v_682_, v_s_683_);
lean_dec(v_v_682_);
lean_dec_ref(v_c_681_);
return v_res_684_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase___redArg(lean_object* v_c_685_, lean_object* v_a_686_, lean_object* v_a_687_, lean_object* v_a_688_, lean_object* v_a_689_, lean_object* v_a_690_){
_start:
{
lean_object* v_p_692_; 
v_p_692_ = lean_ctor_get(v_c_685_, 0);
if (lean_ptr_tag(v_p_692_) == 1)
{
lean_object* v_k_693_; lean_object* v_v_694_; lean_object* v___x_695_; uint8_t v___x_696_; 
v_k_693_ = lean_ctor_get(v_p_692_, 0);
v_v_694_ = lean_ctor_get(v_p_692_, 1);
lean_inc(v_v_694_);
v___x_695_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__9, &l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__9_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__9);
v___x_696_ = lean_int_dec_lt(v_k_693_, v___x_695_);
if (v___x_696_ == 0)
{
lean_object* v___f_697_; lean_object* v___x_698_; 
v___f_697_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_697_, 0, v_c_685_);
lean_closure_set(v___f_697_, 1, v_v_694_);
v___x_698_ = l_Lean_Meta_Grind_Arith_Cutsat_cutsatExt;
return l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_698_, v___f_697_, v_a_686_);
}
else
{
lean_object* v___f_701_; lean_object* v___x_702_; 
v___f_701_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v___f_701_, 0, v_c_685_);
lean_closure_set(v___f_701_, 1, v_v_694_);
v___x_702_ = l_Lean_Meta_Grind_Arith_Cutsat_cutsatExt;
return l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_702_, v___f_701_, v_a_686_);
}
}
else
{
return l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_throwUnexpected___redArg(v_c_685_, v_a_686_, v_a_687_, v_a_688_, v_a_689_, v_a_690_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase___redArg___boxed(lean_object* v_c_707_, lean_object* v_a_708_, lean_object* v_a_709_, lean_object* v_a_710_, lean_object* v_a_711_, lean_object* v_a_712_, lean_object* v_a_713_){
_start:
{
lean_object* v_res_714_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase___redArg(v_c_707_, v_a_708_, v_a_709_, v_a_710_, v_a_711_, v_a_712_);
v_res_714_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_714_, 0, _res.v0);
}
lean_dec(v_a_712_);
lean_dec_ref(v_a_711_);
lean_dec(v_a_710_);
lean_dec_ref(v_a_709_);
lean_dec(v_a_708_);
return v_res_714_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase(lean_object* v_c_715_, lean_object* v_a_716_, lean_object* v_a_717_, lean_object* v_a_718_, lean_object* v_a_719_, lean_object* v_a_720_, lean_object* v_a_721_, lean_object* v_a_722_, lean_object* v_a_723_, lean_object* v_a_724_, lean_object* v_a_725_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase___redArg(v_c_715_, v_a_716_, v_a_722_, v_a_723_, v_a_724_, v_a_725_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase___boxed(lean_object* v_c_729_, lean_object* v_a_730_, lean_object* v_a_731_, lean_object* v_a_732_, lean_object* v_a_733_, lean_object* v_a_734_, lean_object* v_a_735_, lean_object* v_a_736_, lean_object* v_a_737_, lean_object* v_a_738_, lean_object* v_a_739_, lean_object* v_a_740_){
_start:
{
lean_object* v_res_741_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase(v_c_729_, v_a_730_, v_a_731_, v_a_732_, v_a_733_, v_a_734_, v_a_735_, v_a_736_, v_a_737_, v_a_738_, v_a_739_);
v_res_741_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_741_, 0, _res.v0);
}
lean_dec(v_a_739_);
lean_dec_ref(v_a_738_);
lean_dec(v_a_737_);
lean_dec_ref(v_a_736_);
lean_dec(v_a_735_);
lean_dec_ref(v_a_734_);
lean_dec(v_a_733_);
lean_dec_ref(v_a_732_);
lean_dec(v_a_731_);
lean_dec(v_a_730_);
return v_res_741_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__5(void){
_start:
{
lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v___x_757_; 
v___x_755_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__4));
v___x_756_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__5));
v___x_757_ = l_Lean_Name_append(v___x_756_, v___x_755_);
return v___x_757_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__7(void){
_start:
{
lean_object* v___x_759_; lean_object* v___x_760_; 
v___x_759_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__6));
v___x_760_ = l_Lean_stringToMessageData(v___x_759_);
return v___x_760_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3(lean_object* v_c_761_, lean_object* v_as_762_, size_t v_sz_763_, size_t v_i_764_, lean_object* v_b_765_, lean_object* v___y_766_, lean_object* v___y_767_, lean_object* v___y_768_, lean_object* v___y_769_, lean_object* v___y_770_, lean_object* v___y_771_, lean_object* v___y_772_, lean_object* v___y_773_, lean_object* v___y_774_, lean_object* v___y_775_){
_start:
{
uint8_t v___x_777_; 
v___x_777_ = lean_usize_dec_lt(v_i_764_, v_sz_763_);
if (v___x_777_ == 0)
{
uint8_t v_tag_778_; 
lean_dec_ref(v_c_761_);
v_tag_778_ = 0;
struct lean_results_1 _res = {v_b_765_, v_tag_778_};
return _res;
}
else
{
lean_object* v_snd_779_; lean_object* v___x_781_; uint8_t v_isShared_782_; uint8_t v_isSharedCheck_844_; 
v_snd_779_ = lean_ctor_get(v_b_765_, 1);
v_isSharedCheck_844_ = !lean_is_exclusive(v_b_765_);
if (v_isSharedCheck_844_ == 0)
{
lean_object* v_unused_845_; 
v_unused_845_ = lean_ctor_get(v_b_765_, 0);
lean_dec(v_unused_845_);
v___x_781_ = v_b_765_;
v_isShared_782_ = v_isSharedCheck_844_;
goto v_resetjp_780_;
}
else
{
lean_inc(v_snd_779_);
lean_dec(v_b_765_);
v___x_781_ = lean_box(0);
v_isShared_782_ = v_isSharedCheck_844_;
goto v_resetjp_780_;
}
v_resetjp_780_:
{
lean_object* v_p_783_; lean_object* v_a_784_; lean_object* v_p_785_; lean_object* v___x_786_; uint8_t v___x_787_; 
v_p_783_ = lean_ctor_get(v_c_761_, 0);
v_a_784_ = lean_array_uget_borrowed(v_as_762_, v_i_764_);
v_p_785_ = lean_ctor_get(v_a_784_, 0);
v___x_786_ = lean_box(0);
v___x_787_ = l_Int_Internal_Linear_Poly_isNegEq(v_p_783_, v_p_785_);
if (v___x_787_ == 0)
{
lean_object* v___x_788_; size_t v___x_789_; size_t v___x_790_; 
lean_del_object(v___x_781_);
lean_dec(v_snd_779_);
v___x_788_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__1));
v___x_789_ = ((size_t)1ULL);
v___x_790_ = lean_usize_add(v_i_764_, v___x_789_);
v_i_764_ = v___x_790_;
v_b_765_ = v___x_788_;
goto _start;
}
else
{
lean_object* v___y_793_; uint8_t v___y_794_; 
lean_inc_ref(v_p_783_);
lean_inc(v_a_784_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase___redArg(v_a_784_, v___y_766_, v___y_772_, v___y_773_, v___y_774_, v___y_775_);
v___y_793_ = _res.v0;
v___y_794_ = _res.v1;
}
if (v___y_794_ == 0)
{
lean_object* v_toCold_795_; lean_object* v_options_796_; lean_object* v_inheritedTraceOptions_797_; uint8_t v_hasTrace_798_; lean_object* v___x_799_; lean_object* v___x_800_; lean_object* v___x_801_; lean_object* v___y_803_; lean_object* v___y_804_; lean_object* v___y_805_; lean_object* v___y_806_; lean_object* v___y_807_; lean_object* v___y_808_; lean_object* v___y_809_; lean_object* v___y_810_; lean_object* v___y_811_; lean_object* v___y_812_; 
lean_dec(v___y_793_);
v_toCold_795_ = lean_ctor_get(v___y_774_, 0);
v_options_796_ = lean_ctor_get(v_toCold_795_, 2);
v_inheritedTraceOptions_797_ = lean_ctor_get(v_toCold_795_, 11);
v_hasTrace_798_ = lean_ctor_get_uint8(v_options_796_, sizeof(void*)*1);
lean_inc(v_a_784_);
v___x_799_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_799_, 0, v_c_761_);
lean_ctor_set(v___x_799_, 1, v_a_784_);
v___x_800_ = lean_box(0);
v___x_801_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_801_, 0, v_p_783_);
lean_ctor_set(v___x_801_, 1, v___x_799_);
lean_ctor_set(v___x_801_, 2, v___x_800_);
if (v_hasTrace_798_ == 0)
{
v___y_803_ = v___y_766_;
v___y_804_ = v___y_767_;
v___y_805_ = v___y_768_;
v___y_806_ = v___y_769_;
v___y_807_ = v___y_770_;
v___y_808_ = v___y_771_;
v___y_809_ = v___y_772_;
v___y_810_ = v___y_773_;
v___y_811_ = v___y_774_;
v___y_812_ = v___y_775_;
goto v___jp_802_;
}
else
{
lean_object* v___x_832_; lean_object* v___x_833_; uint8_t v___x_834_; 
v___x_832_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__4));
v___x_833_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__5, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__5);
v___x_834_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_797_, v_options_796_, v___x_833_);
if (v___x_834_ == 0)
{
v___y_803_ = v___y_766_;
v___y_804_ = v___y_767_;
v___y_805_ = v___y_768_;
v___y_806_ = v___y_769_;
v___y_807_ = v___y_770_;
v___y_808_ = v___y_771_;
v___y_809_ = v___y_772_;
v___y_810_ = v___y_773_;
v___y_811_ = v___y_774_;
v___y_812_ = v___y_775_;
goto v___jp_802_;
}
else
{
lean_object* v___y_835_; uint8_t v___y_836_; 
lean_inc_ref(v___x_801_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_pp___redArg(v___x_801_, v___y_766_, v___y_774_);
v___y_835_ = _res.v0;
v___y_836_ = _res.v1;
}
if (v___y_836_ == 0)
{
lean_object* v___x_837_; lean_object* v___x_838_; lean_object* v___y_839_; uint8_t v___y_840_; 
v___x_837_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__7, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__7_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__7);
v___x_838_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_838_, 0, v___x_837_);
lean_ctor_set(v___x_838_, 1, v___y_835_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq_spec__0___redArg(v___x_832_, v___x_838_, v___y_772_, v___y_773_, v___y_774_, v___y_775_);
v___y_839_ = _res.v0;
v___y_840_ = _res.v1;
}
if (v___y_840_ == 0)
{
lean_dec(v___y_839_);
v___y_803_ = v___y_766_;
v___y_804_ = v___y_767_;
v___y_805_ = v___y_768_;
v___y_806_ = v___y_769_;
v___y_807_ = v___y_770_;
v___y_808_ = v___y_771_;
v___y_809_ = v___y_772_;
v___y_810_ = v___y_773_;
v___y_811_ = v___y_774_;
v___y_812_ = v___y_775_;
goto v___jp_802_;
}
else
{
uint8_t v_tag_841_; 
lean_dec_ref_known(v___x_801_, 3);
lean_del_object(v___x_781_);
lean_dec(v_snd_779_);
v_tag_841_ = 1;
struct lean_results_1 _res = {v___y_839_, v_tag_841_};
return _res;
}
}
else
{
uint8_t v_tag_842_; 
lean_dec_ref_known(v___x_801_, 3);
lean_del_object(v___x_781_);
lean_dec(v_snd_779_);
v_tag_842_ = 1;
struct lean_results_1 _res = {v___y_835_, v_tag_842_};
return _res;
}
}
}
v___jp_802_:
{
lean_object* v___x_813_; 
v___x_813_ = lean_grind_cutsat_assert_eq(v___x_801_, v___y_803_, v___y_804_, v___y_805_, v___y_806_, v___y_807_, v___y_808_, v___y_809_, v___y_810_, v___y_811_, v___y_812_);
if (lean_ptr_tag(v___x_813_) == 0)
{
lean_object* v___x_815_; uint8_t v_isShared_816_; uint8_t v_isSharedCheck_828_; 
v_isSharedCheck_828_ = !lean_is_exclusive(v___x_813_);
if (v_isSharedCheck_828_ == 0)
{
lean_object* v_unused_829_; 
v_unused_829_ = lean_ctor_get(v___x_813_, 0);
lean_dec(v_unused_829_);
v___x_815_ = v___x_813_;
v_isShared_816_ = v_isSharedCheck_828_;
goto v_resetjp_814_;
}
else
{
lean_dec(v___x_813_);
v___x_815_ = lean_box(0);
v_isShared_816_ = v_isSharedCheck_828_;
goto v_resetjp_814_;
}
v_resetjp_814_:
{
lean_object* v___x_817_; lean_object* v___x_819_; 
v___x_817_ = lean_box(v___x_787_);
if (v_isShared_816_ == 0)
{
lean_ctor_set_tag(v___x_815_, 1);
lean_ctor_set(v___x_815_, 0, v___x_817_);
v___x_819_ = v___x_815_;
goto v_reusejp_818_;
}
else
{
lean_object* v_reuseFailAlloc_827_; 
v_reuseFailAlloc_827_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_827_, 0, v___x_817_);
v___x_819_ = v_reuseFailAlloc_827_;
goto v_reusejp_818_;
}
v_reusejp_818_:
{
lean_object* v___x_821_; 
if (v_isShared_782_ == 0)
{
lean_ctor_set(v___x_781_, 1, v___x_786_);
lean_ctor_set(v___x_781_, 0, v___x_819_);
v___x_821_ = v___x_781_;
goto v_reusejp_820_;
}
else
{
lean_object* v_reuseFailAlloc_826_; 
v_reuseFailAlloc_826_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_826_, 0, v___x_819_);
lean_ctor_set(v_reuseFailAlloc_826_, 1, v___x_786_);
v___x_821_ = v_reuseFailAlloc_826_;
goto v_reusejp_820_;
}
v_reusejp_820_:
{
lean_object* v___x_822_; lean_object* v___x_823_; lean_object* v___x_824_; uint8_t v_tag_825_; 
v___x_822_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_822_, 0, v___x_821_);
v___x_823_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_823_, 0, v___x_822_);
v___x_824_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_824_, 0, v___x_823_);
lean_ctor_set(v___x_824_, 1, v_snd_779_);
v_tag_825_ = 0;
struct lean_results_1 _res = {v___x_824_, v_tag_825_};
return _res;
}
}
}
}
else
{
lean_object* v_a_830_; uint8_t v_tag_831_; 
lean_del_object(v___x_781_);
lean_dec(v_snd_779_);
v_a_830_ = lean_ctor_get(v___x_813_, 0);
lean_inc(v_a_830_);
lean_dec_ref_known(v___x_813_, 1);
v_tag_831_ = 1;
struct lean_results_1 _res = {v_a_830_, v_tag_831_};
return _res;
}
}
}
else
{
uint8_t v_tag_843_; 
lean_dec_ref(v_p_783_);
lean_del_object(v___x_781_);
lean_dec(v_snd_779_);
lean_dec_ref(v_c_761_);
v_tag_843_ = 1;
struct lean_results_1 _res = {v___y_793_, v_tag_843_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___boxed(lean_object* v_c_846_, lean_object* v_as_847_, lean_object* v_sz_848_, lean_object* v_i_849_, lean_object* v_b_850_, lean_object* v___y_851_, lean_object* v___y_852_, lean_object* v___y_853_, lean_object* v___y_854_, lean_object* v___y_855_, lean_object* v___y_856_, lean_object* v___y_857_, lean_object* v___y_858_, lean_object* v___y_859_, lean_object* v___y_860_, lean_object* v___y_861_){
_start:
{
size_t v_sz_boxed_862_; size_t v_i_boxed_863_; lean_object* v_res_864_; 
v_sz_boxed_862_ = lean_unbox_usize(v_sz_848_);
lean_dec(v_sz_848_);
v_i_boxed_863_ = lean_unbox_usize(v_i_849_);
lean_dec(v_i_849_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3(v_c_846_, v_as_847_, v_sz_boxed_862_, v_i_boxed_863_, v_b_850_, v___y_851_, v___y_852_, v___y_853_, v___y_854_, v___y_855_, v___y_856_, v___y_857_, v___y_858_, v___y_859_, v___y_860_);
v_res_864_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_864_, 0, _res.v0);
}
lean_dec(v___y_860_);
lean_dec_ref(v___y_859_);
lean_dec(v___y_858_);
lean_dec_ref(v___y_857_);
lean_dec(v___y_856_);
lean_dec_ref(v___y_855_);
lean_dec(v___y_854_);
lean_dec_ref(v___y_853_);
lean_dec(v___y_852_);
lean_dec(v___y_851_);
lean_dec_ref(v_as_847_);
return v_res_864_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2(lean_object* v_c_871_, lean_object* v_as_872_, size_t v_sz_873_, size_t v_i_874_, lean_object* v_b_875_, lean_object* v___y_876_, lean_object* v___y_877_, lean_object* v___y_878_, lean_object* v___y_879_, lean_object* v___y_880_, lean_object* v___y_881_, lean_object* v___y_882_, lean_object* v___y_883_, lean_object* v___y_884_, lean_object* v___y_885_){
_start:
{
uint8_t v___x_887_; 
v___x_887_ = lean_usize_dec_lt(v_i_874_, v_sz_873_);
if (v___x_887_ == 0)
{
uint8_t v_tag_888_; 
lean_dec_ref(v_c_871_);
v_tag_888_ = 0;
struct lean_results_1 _res = {v_b_875_, v_tag_888_};
return _res;
}
else
{
lean_object* v_snd_889_; lean_object* v___x_891_; uint8_t v_isShared_892_; uint8_t v_isSharedCheck_954_; 
v_snd_889_ = lean_ctor_get(v_b_875_, 1);
v_isSharedCheck_954_ = !lean_is_exclusive(v_b_875_);
if (v_isSharedCheck_954_ == 0)
{
lean_object* v_unused_955_; 
v_unused_955_ = lean_ctor_get(v_b_875_, 0);
lean_dec(v_unused_955_);
v___x_891_ = v_b_875_;
v_isShared_892_ = v_isSharedCheck_954_;
goto v_resetjp_890_;
}
else
{
lean_inc(v_snd_889_);
lean_dec(v_b_875_);
v___x_891_ = lean_box(0);
v_isShared_892_ = v_isSharedCheck_954_;
goto v_resetjp_890_;
}
v_resetjp_890_:
{
lean_object* v_p_893_; lean_object* v_a_894_; lean_object* v_p_895_; lean_object* v___x_896_; uint8_t v___x_897_; 
v_p_893_ = lean_ctor_get(v_c_871_, 0);
v_a_894_ = lean_array_uget_borrowed(v_as_872_, v_i_874_);
v_p_895_ = lean_ctor_get(v_a_894_, 0);
v___x_896_ = lean_box(0);
v___x_897_ = l_Int_Internal_Linear_Poly_isNegEq(v_p_893_, v_p_895_);
if (v___x_897_ == 0)
{
lean_object* v___x_898_; size_t v___x_899_; size_t v___x_900_; 
lean_del_object(v___x_891_);
lean_dec(v_snd_889_);
v___x_898_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2___closed__1));
v___x_899_ = ((size_t)1ULL);
v___x_900_ = lean_usize_add(v_i_874_, v___x_899_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3(v_c_871_, v_as_872_, v_sz_873_, v___x_900_, v___x_898_, v___y_876_, v___y_877_, v___y_878_, v___y_879_, v___y_880_, v___y_881_, v___y_882_, v___y_883_, v___y_884_, v___y_885_);
}
else
{
lean_object* v___y_903_; uint8_t v___y_904_; 
lean_inc_ref(v_p_893_);
lean_inc(v_a_894_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase___redArg(v_a_894_, v___y_876_, v___y_882_, v___y_883_, v___y_884_, v___y_885_);
v___y_903_ = _res.v0;
v___y_904_ = _res.v1;
}
if (v___y_904_ == 0)
{
lean_object* v_toCold_905_; lean_object* v_options_906_; lean_object* v_inheritedTraceOptions_907_; uint8_t v_hasTrace_908_; lean_object* v___x_909_; lean_object* v___x_910_; lean_object* v___x_911_; lean_object* v___y_913_; lean_object* v___y_914_; lean_object* v___y_915_; lean_object* v___y_916_; lean_object* v___y_917_; lean_object* v___y_918_; lean_object* v___y_919_; lean_object* v___y_920_; lean_object* v___y_921_; lean_object* v___y_922_; 
lean_dec(v___y_903_);
v_toCold_905_ = lean_ctor_get(v___y_884_, 0);
v_options_906_ = lean_ctor_get(v_toCold_905_, 2);
v_inheritedTraceOptions_907_ = lean_ctor_get(v_toCold_905_, 11);
v_hasTrace_908_ = lean_ctor_get_uint8(v_options_906_, sizeof(void*)*1);
lean_inc(v_a_894_);
v___x_909_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_909_, 0, v_c_871_);
lean_ctor_set(v___x_909_, 1, v_a_894_);
v___x_910_ = lean_box(0);
v___x_911_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_911_, 0, v_p_893_);
lean_ctor_set(v___x_911_, 1, v___x_909_);
lean_ctor_set(v___x_911_, 2, v___x_910_);
if (v_hasTrace_908_ == 0)
{
v___y_913_ = v___y_876_;
v___y_914_ = v___y_877_;
v___y_915_ = v___y_878_;
v___y_916_ = v___y_879_;
v___y_917_ = v___y_880_;
v___y_918_ = v___y_881_;
v___y_919_ = v___y_882_;
v___y_920_ = v___y_883_;
v___y_921_ = v___y_884_;
v___y_922_ = v___y_885_;
goto v___jp_912_;
}
else
{
lean_object* v___x_942_; lean_object* v___x_943_; uint8_t v___x_944_; 
v___x_942_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__4));
v___x_943_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__5, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__5);
v___x_944_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_907_, v_options_906_, v___x_943_);
if (v___x_944_ == 0)
{
v___y_913_ = v___y_876_;
v___y_914_ = v___y_877_;
v___y_915_ = v___y_878_;
v___y_916_ = v___y_879_;
v___y_917_ = v___y_880_;
v___y_918_ = v___y_881_;
v___y_919_ = v___y_882_;
v___y_920_ = v___y_883_;
v___y_921_ = v___y_884_;
v___y_922_ = v___y_885_;
goto v___jp_912_;
}
else
{
lean_object* v___y_945_; uint8_t v___y_946_; 
lean_inc_ref(v___x_911_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_pp___redArg(v___x_911_, v___y_876_, v___y_884_);
v___y_945_ = _res.v0;
v___y_946_ = _res.v1;
}
if (v___y_946_ == 0)
{
lean_object* v___x_947_; lean_object* v___x_948_; lean_object* v___y_949_; uint8_t v___y_950_; 
v___x_947_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__7, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__7_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__7);
v___x_948_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_948_, 0, v___x_947_);
lean_ctor_set(v___x_948_, 1, v___y_945_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq_spec__0___redArg(v___x_942_, v___x_948_, v___y_882_, v___y_883_, v___y_884_, v___y_885_);
v___y_949_ = _res.v0;
v___y_950_ = _res.v1;
}
if (v___y_950_ == 0)
{
lean_dec(v___y_949_);
v___y_913_ = v___y_876_;
v___y_914_ = v___y_877_;
v___y_915_ = v___y_878_;
v___y_916_ = v___y_879_;
v___y_917_ = v___y_880_;
v___y_918_ = v___y_881_;
v___y_919_ = v___y_882_;
v___y_920_ = v___y_883_;
v___y_921_ = v___y_884_;
v___y_922_ = v___y_885_;
goto v___jp_912_;
}
else
{
uint8_t v_tag_951_; 
lean_dec_ref_known(v___x_911_, 3);
lean_del_object(v___x_891_);
lean_dec(v_snd_889_);
v_tag_951_ = 1;
struct lean_results_1 _res = {v___y_949_, v_tag_951_};
return _res;
}
}
else
{
uint8_t v_tag_952_; 
lean_dec_ref_known(v___x_911_, 3);
lean_del_object(v___x_891_);
lean_dec(v_snd_889_);
v_tag_952_ = 1;
struct lean_results_1 _res = {v___y_945_, v_tag_952_};
return _res;
}
}
}
v___jp_912_:
{
lean_object* v___x_923_; 
v___x_923_ = lean_grind_cutsat_assert_eq(v___x_911_, v___y_913_, v___y_914_, v___y_915_, v___y_916_, v___y_917_, v___y_918_, v___y_919_, v___y_920_, v___y_921_, v___y_922_);
if (lean_ptr_tag(v___x_923_) == 0)
{
lean_object* v___x_925_; uint8_t v_isShared_926_; uint8_t v_isSharedCheck_938_; 
v_isSharedCheck_938_ = !lean_is_exclusive(v___x_923_);
if (v_isSharedCheck_938_ == 0)
{
lean_object* v_unused_939_; 
v_unused_939_ = lean_ctor_get(v___x_923_, 0);
lean_dec(v_unused_939_);
v___x_925_ = v___x_923_;
v_isShared_926_ = v_isSharedCheck_938_;
goto v_resetjp_924_;
}
else
{
lean_dec(v___x_923_);
v___x_925_ = lean_box(0);
v_isShared_926_ = v_isSharedCheck_938_;
goto v_resetjp_924_;
}
v_resetjp_924_:
{
lean_object* v___x_927_; lean_object* v___x_929_; 
v___x_927_ = lean_box(v___x_897_);
if (v_isShared_926_ == 0)
{
lean_ctor_set_tag(v___x_925_, 1);
lean_ctor_set(v___x_925_, 0, v___x_927_);
v___x_929_ = v___x_925_;
goto v_reusejp_928_;
}
else
{
lean_object* v_reuseFailAlloc_937_; 
v_reuseFailAlloc_937_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_937_, 0, v___x_927_);
v___x_929_ = v_reuseFailAlloc_937_;
goto v_reusejp_928_;
}
v_reusejp_928_:
{
lean_object* v___x_931_; 
if (v_isShared_892_ == 0)
{
lean_ctor_set(v___x_891_, 1, v___x_896_);
lean_ctor_set(v___x_891_, 0, v___x_929_);
v___x_931_ = v___x_891_;
goto v_reusejp_930_;
}
else
{
lean_object* v_reuseFailAlloc_936_; 
v_reuseFailAlloc_936_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_936_, 0, v___x_929_);
lean_ctor_set(v_reuseFailAlloc_936_, 1, v___x_896_);
v___x_931_ = v_reuseFailAlloc_936_;
goto v_reusejp_930_;
}
v_reusejp_930_:
{
lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___x_934_; uint8_t v_tag_935_; 
v___x_932_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_932_, 0, v___x_931_);
v___x_933_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_933_, 0, v___x_932_);
v___x_934_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_934_, 0, v___x_933_);
lean_ctor_set(v___x_934_, 1, v_snd_889_);
v_tag_935_ = 0;
struct lean_results_1 _res = {v___x_934_, v_tag_935_};
return _res;
}
}
}
}
else
{
lean_object* v_a_940_; uint8_t v_tag_941_; 
lean_del_object(v___x_891_);
lean_dec(v_snd_889_);
v_a_940_ = lean_ctor_get(v___x_923_, 0);
lean_inc(v_a_940_);
lean_dec_ref_known(v___x_923_, 1);
v_tag_941_ = 1;
struct lean_results_1 _res = {v_a_940_, v_tag_941_};
return _res;
}
}
}
else
{
uint8_t v_tag_953_; 
lean_dec_ref(v_p_893_);
lean_del_object(v___x_891_);
lean_dec(v_snd_889_);
lean_dec_ref(v_c_871_);
v_tag_953_ = 1;
struct lean_results_1 _res = {v___y_903_, v_tag_953_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2___boxed(lean_object* v_c_956_, lean_object* v_as_957_, lean_object* v_sz_958_, lean_object* v_i_959_, lean_object* v_b_960_, lean_object* v___y_961_, lean_object* v___y_962_, lean_object* v___y_963_, lean_object* v___y_964_, lean_object* v___y_965_, lean_object* v___y_966_, lean_object* v___y_967_, lean_object* v___y_968_, lean_object* v___y_969_, lean_object* v___y_970_, lean_object* v___y_971_){
_start:
{
size_t v_sz_boxed_972_; size_t v_i_boxed_973_; lean_object* v_res_974_; 
v_sz_boxed_972_ = lean_unbox_usize(v_sz_958_);
lean_dec(v_sz_958_);
v_i_boxed_973_ = lean_unbox_usize(v_i_959_);
lean_dec(v_i_959_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2(v_c_956_, v_as_957_, v_sz_boxed_972_, v_i_boxed_973_, v_b_960_, v___y_961_, v___y_962_, v___y_963_, v___y_964_, v___y_965_, v___y_966_, v___y_967_, v___y_968_, v___y_969_, v___y_970_);
v_res_974_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_974_, 0, _res.v0);
}
lean_dec(v___y_970_);
lean_dec_ref(v___y_969_);
lean_dec(v___y_968_);
lean_dec_ref(v___y_967_);
lean_dec(v___y_966_);
lean_dec_ref(v___y_965_);
lean_dec(v___y_964_);
lean_dec_ref(v___y_963_);
lean_dec(v___y_962_);
lean_dec(v___y_961_);
lean_dec_ref(v_as_957_);
return v_res_974_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0(lean_object* v_init_975_, lean_object* v_c_976_, lean_object* v_n_977_, lean_object* v_b_978_, lean_object* v___y_979_, lean_object* v___y_980_, lean_object* v___y_981_, lean_object* v___y_982_, lean_object* v___y_983_, lean_object* v___y_984_, lean_object* v___y_985_, lean_object* v___y_986_, lean_object* v___y_987_, lean_object* v___y_988_){
_start:
{
if (lean_ptr_tag(v_n_977_) == 0)
{
lean_object* v_cs_990_; lean_object* v___x_991_; lean_object* v___x_992_; size_t v_sz_993_; size_t v___x_994_; lean_object* v___y_995_; uint8_t v___y_996_; 
v_cs_990_ = lean_ctor_get(v_n_977_, 0);
v___x_991_ = lean_box(0);
v___x_992_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_992_, 0, v___x_991_);
lean_ctor_set(v___x_992_, 1, v_b_978_);
v_sz_993_ = lean_array_size(v_cs_990_);
v___x_994_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__1(v_init_975_, v_c_976_, v_cs_990_, v_sz_993_, v___x_994_, v___x_992_, v___y_979_, v___y_980_, v___y_981_, v___y_982_, v___y_983_, v___y_984_, v___y_985_, v___y_986_, v___y_987_, v___y_988_);
v___y_995_ = _res.v0;
v___y_996_ = _res.v1;
}
if (v___y_996_ == 0)
{
lean_object* v_fst_997_; 
v_fst_997_ = lean_ctor_get(v___y_995_, 0);
if (!lean_is_scalar(v_fst_997_))
{
lean_object* v_val_1001_; uint8_t v_tag_1002_; 
lean_inc_ref(v_fst_997_);
lean_dec(v___y_995_);
v_val_1001_ = lean_ctor_get(v_fst_997_, 0);
lean_inc(v_val_1001_);
lean_dec_ref_known(v_fst_997_, 1);
v_tag_1002_ = 0;
struct lean_results_1 _res = {v_val_1001_, v_tag_1002_};
return _res;
}
else
{
lean_object* v_snd_998_; lean_object* v___x_999_; uint8_t v_tag_1000_; 
v_snd_998_ = lean_ctor_get(v___y_995_, 1);
lean_inc(v_snd_998_);
lean_dec(v___y_995_);
v___x_999_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_999_, 0, v_snd_998_);
v_tag_1000_ = 0;
struct lean_results_1 _res = {v___x_999_, v_tag_1000_};
return _res;
}
}
else
{
uint8_t v_tag_1003_; 
v_tag_1003_ = 1;
struct lean_results_1 _res = {v___y_995_, v_tag_1003_};
return _res;
}
}
else
{
lean_object* v_vs_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; size_t v_sz_1007_; size_t v___x_1008_; lean_object* v___y_1009_; uint8_t v___y_1010_; 
v_vs_1004_ = lean_ctor_get(v_n_977_, 0);
v___x_1005_ = lean_box(0);
v___x_1006_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1006_, 0, v___x_1005_);
lean_ctor_set(v___x_1006_, 1, v_b_978_);
v_sz_1007_ = lean_array_size(v_vs_1004_);
v___x_1008_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2(v_c_976_, v_vs_1004_, v_sz_1007_, v___x_1008_, v___x_1006_, v___y_979_, v___y_980_, v___y_981_, v___y_982_, v___y_983_, v___y_984_, v___y_985_, v___y_986_, v___y_987_, v___y_988_);
v___y_1009_ = _res.v0;
v___y_1010_ = _res.v1;
}
if (v___y_1010_ == 0)
{
lean_object* v_fst_1011_; 
v_fst_1011_ = lean_ctor_get(v___y_1009_, 0);
if (!lean_is_scalar(v_fst_1011_))
{
lean_object* v_val_1015_; uint8_t v_tag_1016_; 
lean_inc_ref(v_fst_1011_);
lean_dec(v___y_1009_);
v_val_1015_ = lean_ctor_get(v_fst_1011_, 0);
lean_inc(v_val_1015_);
lean_dec_ref_known(v_fst_1011_, 1);
v_tag_1016_ = 0;
struct lean_results_1 _res = {v_val_1015_, v_tag_1016_};
return _res;
}
else
{
lean_object* v_snd_1012_; lean_object* v___x_1013_; uint8_t v_tag_1014_; 
v_snd_1012_ = lean_ctor_get(v___y_1009_, 1);
lean_inc(v_snd_1012_);
lean_dec(v___y_1009_);
v___x_1013_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1013_, 0, v_snd_1012_);
v_tag_1014_ = 0;
struct lean_results_1 _res = {v___x_1013_, v_tag_1014_};
return _res;
}
}
else
{
uint8_t v_tag_1017_; 
v_tag_1017_ = 1;
struct lean_results_1 _res = {v___y_1009_, v_tag_1017_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__1(lean_object* v_init_1018_, lean_object* v_c_1019_, lean_object* v_as_1020_, size_t v_sz_1021_, size_t v_i_1022_, lean_object* v_b_1023_, lean_object* v___y_1024_, lean_object* v___y_1025_, lean_object* v___y_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_, lean_object* v___y_1029_, lean_object* v___y_1030_, lean_object* v___y_1031_, lean_object* v___y_1032_, lean_object* v___y_1033_){
_start:
{
uint8_t v___x_1035_; 
v___x_1035_ = lean_usize_dec_lt(v_i_1022_, v_sz_1021_);
if (v___x_1035_ == 0)
{
uint8_t v_tag_1036_; 
lean_dec_ref(v_c_1019_);
v_tag_1036_ = 0;
struct lean_results_1 _res = {v_b_1023_, v_tag_1036_};
return _res;
}
else
{
lean_object* v_snd_1037_; lean_object* v___x_1039_; uint8_t v_isShared_1040_; uint8_t v_isSharedCheck_1059_; 
v_snd_1037_ = lean_ctor_get(v_b_1023_, 1);
v_isSharedCheck_1059_ = !lean_is_exclusive(v_b_1023_);
if (v_isSharedCheck_1059_ == 0)
{
lean_object* v_unused_1060_; 
v_unused_1060_ = lean_ctor_get(v_b_1023_, 0);
lean_dec(v_unused_1060_);
v___x_1039_ = v_b_1023_;
v_isShared_1040_ = v_isSharedCheck_1059_;
goto v_resetjp_1038_;
}
else
{
lean_inc(v_snd_1037_);
lean_dec(v_b_1023_);
v___x_1039_ = lean_box(0);
v_isShared_1040_ = v_isSharedCheck_1059_;
goto v_resetjp_1038_;
}
v_resetjp_1038_:
{
lean_object* v___x_1041_; lean_object* v_a_1042_; lean_object* v___y_1043_; uint8_t v___y_1044_; 
v___x_1041_ = lean_box(0);
v_a_1042_ = lean_array_uget_borrowed(v_as_1020_, v_i_1022_);
lean_inc(v_snd_1037_);
lean_inc_ref(v_c_1019_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0(v_init_1018_, v_c_1019_, v_a_1042_, v_snd_1037_, v___y_1024_, v___y_1025_, v___y_1026_, v___y_1027_, v___y_1028_, v___y_1029_, v___y_1030_, v___y_1031_, v___y_1032_, v___y_1033_);
v___y_1043_ = _res.v0;
v___y_1044_ = _res.v1;
}
if (v___y_1044_ == 0)
{
if (lean_obj_tag(v___y_1043_) == 0)
{
lean_object* v___x_1045_; lean_object* v___x_1047_; 
lean_dec_ref(v_c_1019_);
v___x_1045_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1045_, 0, v___y_1043_);
if (v_isShared_1040_ == 0)
{
lean_ctor_set(v___x_1039_, 0, v___x_1045_);
v___x_1047_ = v___x_1039_;
goto v_reusejp_1046_;
}
else
{
lean_object* v_reuseFailAlloc_1049_; 
v_reuseFailAlloc_1049_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1049_, 0, v___x_1045_);
lean_ctor_set(v_reuseFailAlloc_1049_, 1, v_snd_1037_);
v___x_1047_ = v_reuseFailAlloc_1049_;
goto v_reusejp_1046_;
}
v_reusejp_1046_:
{
uint8_t v_tag_1048_; 
v_tag_1048_ = 0;
struct lean_results_1 _res = {v___x_1047_, v_tag_1048_};
return _res;
}
}
else
{
lean_object* v_a_1050_; lean_object* v___x_1052_; 
lean_dec(v_snd_1037_);
v_a_1050_ = lean_ctor_get(v___y_1043_, 0);
lean_inc(v_a_1050_);
lean_dec_ref_known(v___y_1043_, 1);
if (v_isShared_1040_ == 0)
{
lean_ctor_set(v___x_1039_, 1, v_a_1050_);
lean_ctor_set(v___x_1039_, 0, v___x_1041_);
v___x_1052_ = v___x_1039_;
goto v_reusejp_1051_;
}
else
{
lean_object* v_reuseFailAlloc_1057_; 
v_reuseFailAlloc_1057_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1057_, 0, v___x_1041_);
lean_ctor_set(v_reuseFailAlloc_1057_, 1, v_a_1050_);
v___x_1052_ = v_reuseFailAlloc_1057_;
goto v_reusejp_1051_;
}
v_reusejp_1051_:
{
size_t v___x_1053_; size_t v___x_1054_; 
v___x_1053_ = ((size_t)1ULL);
v___x_1054_ = lean_usize_add(v_i_1022_, v___x_1053_);
v_i_1022_ = v___x_1054_;
v_b_1023_ = v___x_1052_;
goto _start;
}
}
}
else
{
uint8_t v_tag_1058_; 
lean_del_object(v___x_1039_);
lean_dec(v_snd_1037_);
lean_dec_ref(v_c_1019_);
v_tag_1058_ = 1;
struct lean_results_1 _res = {v___y_1043_, v_tag_1058_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__1___boxed(lean_object** _args){
lean_object* v_init_1061_ = _args[0];
lean_object* v_c_1062_ = _args[1];
lean_object* v_as_1063_ = _args[2];
lean_object* v_sz_1064_ = _args[3];
lean_object* v_i_1065_ = _args[4];
lean_object* v_b_1066_ = _args[5];
lean_object* v___y_1067_ = _args[6];
lean_object* v___y_1068_ = _args[7];
lean_object* v___y_1069_ = _args[8];
lean_object* v___y_1070_ = _args[9];
lean_object* v___y_1071_ = _args[10];
lean_object* v___y_1072_ = _args[11];
lean_object* v___y_1073_ = _args[12];
lean_object* v___y_1074_ = _args[13];
lean_object* v___y_1075_ = _args[14];
lean_object* v___y_1076_ = _args[15];
lean_object* v___y_1077_ = _args[16];
_start:
{
size_t v_sz_boxed_1078_; size_t v_i_boxed_1079_; lean_object* v_res_1080_; 
v_sz_boxed_1078_ = lean_unbox_usize(v_sz_1064_);
lean_dec(v_sz_1064_);
v_i_boxed_1079_ = lean_unbox_usize(v_i_1065_);
lean_dec(v_i_1065_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__1(v_init_1061_, v_c_1062_, v_as_1063_, v_sz_boxed_1078_, v_i_boxed_1079_, v_b_1066_, v___y_1067_, v___y_1068_, v___y_1069_, v___y_1070_, v___y_1071_, v___y_1072_, v___y_1073_, v___y_1074_, v___y_1075_, v___y_1076_);
v_res_1080_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1080_, 0, _res.v0);
}
lean_dec(v___y_1076_);
lean_dec_ref(v___y_1075_);
lean_dec(v___y_1074_);
lean_dec_ref(v___y_1073_);
lean_dec(v___y_1072_);
lean_dec_ref(v___y_1071_);
lean_dec(v___y_1070_);
lean_dec_ref(v___y_1069_);
lean_dec(v___y_1068_);
lean_dec(v___y_1067_);
lean_dec_ref(v_as_1063_);
lean_dec_ref(v_init_1061_);
return v_res_1080_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0___boxed(lean_object* v_init_1081_, lean_object* v_c_1082_, lean_object* v_n_1083_, lean_object* v_b_1084_, lean_object* v___y_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_, lean_object* v___y_1090_, lean_object* v___y_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_){
_start:
{
lean_object* v_res_1096_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0(v_init_1081_, v_c_1082_, v_n_1083_, v_b_1084_, v___y_1085_, v___y_1086_, v___y_1087_, v___y_1088_, v___y_1089_, v___y_1090_, v___y_1091_, v___y_1092_, v___y_1093_, v___y_1094_);
v_res_1096_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1096_, 0, _res.v0);
}
lean_dec(v___y_1094_);
lean_dec_ref(v___y_1093_);
lean_dec(v___y_1092_);
lean_dec_ref(v___y_1091_);
lean_dec(v___y_1090_);
lean_dec_ref(v___y_1089_);
lean_dec(v___y_1088_);
lean_dec_ref(v___y_1087_);
lean_dec(v___y_1086_);
lean_dec(v___y_1085_);
lean_dec_ref(v_n_1083_);
lean_dec_ref(v_init_1081_);
return v_res_1096_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__1_spec__4(lean_object* v_c_1103_, lean_object* v_as_1104_, size_t v_sz_1105_, size_t v_i_1106_, lean_object* v_b_1107_, lean_object* v___y_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_, lean_object* v___y_1114_, lean_object* v___y_1115_, lean_object* v___y_1116_, lean_object* v___y_1117_){
_start:
{
uint8_t v___x_1119_; 
v___x_1119_ = lean_usize_dec_lt(v_i_1106_, v_sz_1105_);
if (v___x_1119_ == 0)
{
uint8_t v_tag_1120_; 
lean_dec_ref(v_c_1103_);
v_tag_1120_ = 0;
struct lean_results_1 _res = {v_b_1107_, v_tag_1120_};
return _res;
}
else
{
lean_object* v_snd_1121_; lean_object* v___x_1123_; uint8_t v_isShared_1124_; uint8_t v_isSharedCheck_1185_; 
v_snd_1121_ = lean_ctor_get(v_b_1107_, 1);
v_isSharedCheck_1185_ = !lean_is_exclusive(v_b_1107_);
if (v_isSharedCheck_1185_ == 0)
{
lean_object* v_unused_1186_; 
v_unused_1186_ = lean_ctor_get(v_b_1107_, 0);
lean_dec(v_unused_1186_);
v___x_1123_ = v_b_1107_;
v_isShared_1124_ = v_isSharedCheck_1185_;
goto v_resetjp_1122_;
}
else
{
lean_inc(v_snd_1121_);
lean_dec(v_b_1107_);
v___x_1123_ = lean_box(0);
v_isShared_1124_ = v_isSharedCheck_1185_;
goto v_resetjp_1122_;
}
v_resetjp_1122_:
{
lean_object* v_p_1125_; lean_object* v_a_1126_; lean_object* v_p_1127_; lean_object* v___x_1128_; uint8_t v___x_1129_; 
v_p_1125_ = lean_ctor_get(v_c_1103_, 0);
v_a_1126_ = lean_array_uget_borrowed(v_as_1104_, v_i_1106_);
v_p_1127_ = lean_ctor_get(v_a_1126_, 0);
v___x_1128_ = lean_box(0);
v___x_1129_ = l_Int_Internal_Linear_Poly_isNegEq(v_p_1125_, v_p_1127_);
if (v___x_1129_ == 0)
{
lean_object* v___x_1130_; size_t v___x_1131_; size_t v___x_1132_; 
lean_del_object(v___x_1123_);
lean_dec(v_snd_1121_);
v___x_1130_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__1_spec__4___closed__1));
v___x_1131_ = ((size_t)1ULL);
v___x_1132_ = lean_usize_add(v_i_1106_, v___x_1131_);
v_i_1106_ = v___x_1132_;
v_b_1107_ = v___x_1130_;
goto _start;
}
else
{
lean_object* v___y_1135_; uint8_t v___y_1136_; 
lean_inc_ref(v_p_1125_);
lean_inc(v_a_1126_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase___redArg(v_a_1126_, v___y_1108_, v___y_1114_, v___y_1115_, v___y_1116_, v___y_1117_);
v___y_1135_ = _res.v0;
v___y_1136_ = _res.v1;
}
if (v___y_1136_ == 0)
{
lean_object* v_toCold_1137_; lean_object* v_options_1138_; lean_object* v_inheritedTraceOptions_1139_; uint8_t v_hasTrace_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; lean_object* v___x_1143_; lean_object* v___y_1145_; lean_object* v___y_1146_; lean_object* v___y_1147_; lean_object* v___y_1148_; lean_object* v___y_1149_; lean_object* v___y_1150_; lean_object* v___y_1151_; lean_object* v___y_1152_; lean_object* v___y_1153_; lean_object* v___y_1154_; 
lean_dec(v___y_1135_);
v_toCold_1137_ = lean_ctor_get(v___y_1116_, 0);
v_options_1138_ = lean_ctor_get(v_toCold_1137_, 2);
v_inheritedTraceOptions_1139_ = lean_ctor_get(v_toCold_1137_, 11);
v_hasTrace_1140_ = lean_ctor_get_uint8(v_options_1138_, sizeof(void*)*1);
lean_inc(v_a_1126_);
v___x_1141_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1141_, 0, v_c_1103_);
lean_ctor_set(v___x_1141_, 1, v_a_1126_);
v___x_1142_ = lean_box(0);
v___x_1143_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1143_, 0, v_p_1125_);
lean_ctor_set(v___x_1143_, 1, v___x_1141_);
lean_ctor_set(v___x_1143_, 2, v___x_1142_);
if (v_hasTrace_1140_ == 0)
{
v___y_1145_ = v___y_1108_;
v___y_1146_ = v___y_1109_;
v___y_1147_ = v___y_1110_;
v___y_1148_ = v___y_1111_;
v___y_1149_ = v___y_1112_;
v___y_1150_ = v___y_1113_;
v___y_1151_ = v___y_1114_;
v___y_1152_ = v___y_1115_;
v___y_1153_ = v___y_1116_;
v___y_1154_ = v___y_1117_;
goto v___jp_1144_;
}
else
{
lean_object* v___x_1173_; lean_object* v___x_1174_; uint8_t v___x_1175_; 
v___x_1173_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__4));
v___x_1174_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__5, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__5);
v___x_1175_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1139_, v_options_1138_, v___x_1174_);
if (v___x_1175_ == 0)
{
v___y_1145_ = v___y_1108_;
v___y_1146_ = v___y_1109_;
v___y_1147_ = v___y_1110_;
v___y_1148_ = v___y_1111_;
v___y_1149_ = v___y_1112_;
v___y_1150_ = v___y_1113_;
v___y_1151_ = v___y_1114_;
v___y_1152_ = v___y_1115_;
v___y_1153_ = v___y_1116_;
v___y_1154_ = v___y_1117_;
goto v___jp_1144_;
}
else
{
lean_object* v___y_1176_; uint8_t v___y_1177_; 
lean_inc_ref(v___x_1143_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_pp___redArg(v___x_1143_, v___y_1108_, v___y_1116_);
v___y_1176_ = _res.v0;
v___y_1177_ = _res.v1;
}
if (v___y_1177_ == 0)
{
lean_object* v___x_1178_; lean_object* v___x_1179_; lean_object* v___y_1180_; uint8_t v___y_1181_; 
v___x_1178_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__7, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__7_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__7);
v___x_1179_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1179_, 0, v___x_1178_);
lean_ctor_set(v___x_1179_, 1, v___y_1176_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq_spec__0___redArg(v___x_1173_, v___x_1179_, v___y_1114_, v___y_1115_, v___y_1116_, v___y_1117_);
v___y_1180_ = _res.v0;
v___y_1181_ = _res.v1;
}
if (v___y_1181_ == 0)
{
lean_dec(v___y_1180_);
v___y_1145_ = v___y_1108_;
v___y_1146_ = v___y_1109_;
v___y_1147_ = v___y_1110_;
v___y_1148_ = v___y_1111_;
v___y_1149_ = v___y_1112_;
v___y_1150_ = v___y_1113_;
v___y_1151_ = v___y_1114_;
v___y_1152_ = v___y_1115_;
v___y_1153_ = v___y_1116_;
v___y_1154_ = v___y_1117_;
goto v___jp_1144_;
}
else
{
uint8_t v_tag_1182_; 
lean_dec_ref_known(v___x_1143_, 3);
lean_del_object(v___x_1123_);
lean_dec(v_snd_1121_);
v_tag_1182_ = 1;
struct lean_results_1 _res = {v___y_1180_, v_tag_1182_};
return _res;
}
}
else
{
uint8_t v_tag_1183_; 
lean_dec_ref_known(v___x_1143_, 3);
lean_del_object(v___x_1123_);
lean_dec(v_snd_1121_);
v_tag_1183_ = 1;
struct lean_results_1 _res = {v___y_1176_, v_tag_1183_};
return _res;
}
}
}
v___jp_1144_:
{
lean_object* v___x_1155_; 
v___x_1155_ = lean_grind_cutsat_assert_eq(v___x_1143_, v___y_1145_, v___y_1146_, v___y_1147_, v___y_1148_, v___y_1149_, v___y_1150_, v___y_1151_, v___y_1152_, v___y_1153_, v___y_1154_);
if (lean_ptr_tag(v___x_1155_) == 0)
{
lean_object* v___x_1157_; uint8_t v_isShared_1158_; uint8_t v_isSharedCheck_1169_; 
v_isSharedCheck_1169_ = !lean_is_exclusive(v___x_1155_);
if (v_isSharedCheck_1169_ == 0)
{
lean_object* v_unused_1170_; 
v_unused_1170_ = lean_ctor_get(v___x_1155_, 0);
lean_dec(v_unused_1170_);
v___x_1157_ = v___x_1155_;
v_isShared_1158_ = v_isSharedCheck_1169_;
goto v_resetjp_1156_;
}
else
{
lean_dec(v___x_1155_);
v___x_1157_ = lean_box(0);
v_isShared_1158_ = v_isSharedCheck_1169_;
goto v_resetjp_1156_;
}
v_resetjp_1156_:
{
lean_object* v___x_1159_; lean_object* v___x_1161_; 
v___x_1159_ = lean_box(v___x_1129_);
if (v_isShared_1158_ == 0)
{
lean_ctor_set_tag(v___x_1157_, 1);
lean_ctor_set(v___x_1157_, 0, v___x_1159_);
v___x_1161_ = v___x_1157_;
goto v_reusejp_1160_;
}
else
{
lean_object* v_reuseFailAlloc_1168_; 
v_reuseFailAlloc_1168_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1168_, 0, v___x_1159_);
v___x_1161_ = v_reuseFailAlloc_1168_;
goto v_reusejp_1160_;
}
v_reusejp_1160_:
{
lean_object* v___x_1163_; 
if (v_isShared_1124_ == 0)
{
lean_ctor_set(v___x_1123_, 1, v___x_1128_);
lean_ctor_set(v___x_1123_, 0, v___x_1161_);
v___x_1163_ = v___x_1123_;
goto v_reusejp_1162_;
}
else
{
lean_object* v_reuseFailAlloc_1167_; 
v_reuseFailAlloc_1167_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1167_, 0, v___x_1161_);
lean_ctor_set(v_reuseFailAlloc_1167_, 1, v___x_1128_);
v___x_1163_ = v_reuseFailAlloc_1167_;
goto v_reusejp_1162_;
}
v_reusejp_1162_:
{
lean_object* v___x_1164_; lean_object* v___x_1165_; uint8_t v_tag_1166_; 
v___x_1164_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1164_, 0, v___x_1163_);
v___x_1165_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1165_, 0, v___x_1164_);
lean_ctor_set(v___x_1165_, 1, v_snd_1121_);
v_tag_1166_ = 0;
struct lean_results_1 _res = {v___x_1165_, v_tag_1166_};
return _res;
}
}
}
}
else
{
lean_object* v_a_1171_; uint8_t v_tag_1172_; 
lean_del_object(v___x_1123_);
lean_dec(v_snd_1121_);
v_a_1171_ = lean_ctor_get(v___x_1155_, 0);
lean_inc(v_a_1171_);
lean_dec_ref_known(v___x_1155_, 1);
v_tag_1172_ = 1;
struct lean_results_1 _res = {v_a_1171_, v_tag_1172_};
return _res;
}
}
}
else
{
uint8_t v_tag_1184_; 
lean_dec_ref(v_p_1125_);
lean_del_object(v___x_1123_);
lean_dec(v_snd_1121_);
lean_dec_ref(v_c_1103_);
v_tag_1184_ = 1;
struct lean_results_1 _res = {v___y_1135_, v_tag_1184_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__1_spec__4___boxed(lean_object* v_c_1187_, lean_object* v_as_1188_, lean_object* v_sz_1189_, lean_object* v_i_1190_, lean_object* v_b_1191_, lean_object* v___y_1192_, lean_object* v___y_1193_, lean_object* v___y_1194_, lean_object* v___y_1195_, lean_object* v___y_1196_, lean_object* v___y_1197_, lean_object* v___y_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_, lean_object* v___y_1201_, lean_object* v___y_1202_){
_start:
{
size_t v_sz_boxed_1203_; size_t v_i_boxed_1204_; lean_object* v_res_1205_; 
v_sz_boxed_1203_ = lean_unbox_usize(v_sz_1189_);
lean_dec(v_sz_1189_);
v_i_boxed_1204_ = lean_unbox_usize(v_i_1190_);
lean_dec(v_i_1190_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__1_spec__4(v_c_1187_, v_as_1188_, v_sz_boxed_1203_, v_i_boxed_1204_, v_b_1191_, v___y_1192_, v___y_1193_, v___y_1194_, v___y_1195_, v___y_1196_, v___y_1197_, v___y_1198_, v___y_1199_, v___y_1200_, v___y_1201_);
v_res_1205_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1205_, 0, _res.v0);
}
lean_dec(v___y_1201_);
lean_dec_ref(v___y_1200_);
lean_dec(v___y_1199_);
lean_dec_ref(v___y_1198_);
lean_dec(v___y_1197_);
lean_dec_ref(v___y_1196_);
lean_dec(v___y_1195_);
lean_dec_ref(v___y_1194_);
lean_dec(v___y_1193_);
lean_dec(v___y_1192_);
lean_dec_ref(v_as_1188_);
return v_res_1205_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__1(lean_object* v_c_1209_, lean_object* v_as_1210_, size_t v_sz_1211_, size_t v_i_1212_, lean_object* v_b_1213_, lean_object* v___y_1214_, lean_object* v___y_1215_, lean_object* v___y_1216_, lean_object* v___y_1217_, lean_object* v___y_1218_, lean_object* v___y_1219_, lean_object* v___y_1220_, lean_object* v___y_1221_, lean_object* v___y_1222_, lean_object* v___y_1223_){
_start:
{
uint8_t v___x_1225_; 
v___x_1225_ = lean_usize_dec_lt(v_i_1212_, v_sz_1211_);
if (v___x_1225_ == 0)
{
uint8_t v_tag_1226_; 
lean_dec_ref(v_c_1209_);
v_tag_1226_ = 0;
struct lean_results_1 _res = {v_b_1213_, v_tag_1226_};
return _res;
}
else
{
lean_object* v_snd_1227_; lean_object* v___x_1229_; uint8_t v_isShared_1230_; uint8_t v_isSharedCheck_1291_; 
v_snd_1227_ = lean_ctor_get(v_b_1213_, 1);
v_isSharedCheck_1291_ = !lean_is_exclusive(v_b_1213_);
if (v_isSharedCheck_1291_ == 0)
{
lean_object* v_unused_1292_; 
v_unused_1292_ = lean_ctor_get(v_b_1213_, 0);
lean_dec(v_unused_1292_);
v___x_1229_ = v_b_1213_;
v_isShared_1230_ = v_isSharedCheck_1291_;
goto v_resetjp_1228_;
}
else
{
lean_inc(v_snd_1227_);
lean_dec(v_b_1213_);
v___x_1229_ = lean_box(0);
v_isShared_1230_ = v_isSharedCheck_1291_;
goto v_resetjp_1228_;
}
v_resetjp_1228_:
{
lean_object* v_p_1231_; lean_object* v_a_1232_; lean_object* v_p_1233_; lean_object* v___x_1234_; uint8_t v___x_1235_; 
v_p_1231_ = lean_ctor_get(v_c_1209_, 0);
v_a_1232_ = lean_array_uget_borrowed(v_as_1210_, v_i_1212_);
v_p_1233_ = lean_ctor_get(v_a_1232_, 0);
v___x_1234_ = lean_box(0);
v___x_1235_ = l_Int_Internal_Linear_Poly_isNegEq(v_p_1231_, v_p_1233_);
if (v___x_1235_ == 0)
{
lean_object* v___x_1236_; size_t v___x_1237_; size_t v___x_1238_; 
lean_del_object(v___x_1229_);
lean_dec(v_snd_1227_);
v___x_1236_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__1___closed__0));
v___x_1237_ = ((size_t)1ULL);
v___x_1238_ = lean_usize_add(v_i_1212_, v___x_1237_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__1_spec__4(v_c_1209_, v_as_1210_, v_sz_1211_, v___x_1238_, v___x_1236_, v___y_1214_, v___y_1215_, v___y_1216_, v___y_1217_, v___y_1218_, v___y_1219_, v___y_1220_, v___y_1221_, v___y_1222_, v___y_1223_);
}
else
{
lean_object* v___y_1241_; uint8_t v___y_1242_; 
lean_inc_ref(v_p_1231_);
lean_inc(v_a_1232_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase___redArg(v_a_1232_, v___y_1214_, v___y_1220_, v___y_1221_, v___y_1222_, v___y_1223_);
v___y_1241_ = _res.v0;
v___y_1242_ = _res.v1;
}
if (v___y_1242_ == 0)
{
lean_object* v_toCold_1243_; lean_object* v_options_1244_; lean_object* v_inheritedTraceOptions_1245_; uint8_t v_hasTrace_1246_; lean_object* v___x_1247_; lean_object* v___x_1248_; lean_object* v___x_1249_; lean_object* v___y_1251_; lean_object* v___y_1252_; lean_object* v___y_1253_; lean_object* v___y_1254_; lean_object* v___y_1255_; lean_object* v___y_1256_; lean_object* v___y_1257_; lean_object* v___y_1258_; lean_object* v___y_1259_; lean_object* v___y_1260_; 
lean_dec(v___y_1241_);
v_toCold_1243_ = lean_ctor_get(v___y_1222_, 0);
v_options_1244_ = lean_ctor_get(v_toCold_1243_, 2);
v_inheritedTraceOptions_1245_ = lean_ctor_get(v_toCold_1243_, 11);
v_hasTrace_1246_ = lean_ctor_get_uint8(v_options_1244_, sizeof(void*)*1);
lean_inc(v_a_1232_);
v___x_1247_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1247_, 0, v_c_1209_);
lean_ctor_set(v___x_1247_, 1, v_a_1232_);
v___x_1248_ = lean_box(0);
v___x_1249_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1249_, 0, v_p_1231_);
lean_ctor_set(v___x_1249_, 1, v___x_1247_);
lean_ctor_set(v___x_1249_, 2, v___x_1248_);
if (v_hasTrace_1246_ == 0)
{
v___y_1251_ = v___y_1214_;
v___y_1252_ = v___y_1215_;
v___y_1253_ = v___y_1216_;
v___y_1254_ = v___y_1217_;
v___y_1255_ = v___y_1218_;
v___y_1256_ = v___y_1219_;
v___y_1257_ = v___y_1220_;
v___y_1258_ = v___y_1221_;
v___y_1259_ = v___y_1222_;
v___y_1260_ = v___y_1223_;
goto v___jp_1250_;
}
else
{
lean_object* v___x_1279_; lean_object* v___x_1280_; uint8_t v___x_1281_; 
v___x_1279_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__4));
v___x_1280_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__5, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__5);
v___x_1281_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1245_, v_options_1244_, v___x_1280_);
if (v___x_1281_ == 0)
{
v___y_1251_ = v___y_1214_;
v___y_1252_ = v___y_1215_;
v___y_1253_ = v___y_1216_;
v___y_1254_ = v___y_1217_;
v___y_1255_ = v___y_1218_;
v___y_1256_ = v___y_1219_;
v___y_1257_ = v___y_1220_;
v___y_1258_ = v___y_1221_;
v___y_1259_ = v___y_1222_;
v___y_1260_ = v___y_1223_;
goto v___jp_1250_;
}
else
{
lean_object* v___y_1282_; uint8_t v___y_1283_; 
lean_inc_ref(v___x_1249_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_pp___redArg(v___x_1249_, v___y_1214_, v___y_1222_);
v___y_1282_ = _res.v0;
v___y_1283_ = _res.v1;
}
if (v___y_1283_ == 0)
{
lean_object* v___x_1284_; lean_object* v___x_1285_; lean_object* v___y_1286_; uint8_t v___y_1287_; 
v___x_1284_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__7, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__7_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2_spec__3___closed__7);
v___x_1285_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1285_, 0, v___x_1284_);
lean_ctor_set(v___x_1285_, 1, v___y_1282_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq_spec__0___redArg(v___x_1279_, v___x_1285_, v___y_1220_, v___y_1221_, v___y_1222_, v___y_1223_);
v___y_1286_ = _res.v0;
v___y_1287_ = _res.v1;
}
if (v___y_1287_ == 0)
{
lean_dec(v___y_1286_);
v___y_1251_ = v___y_1214_;
v___y_1252_ = v___y_1215_;
v___y_1253_ = v___y_1216_;
v___y_1254_ = v___y_1217_;
v___y_1255_ = v___y_1218_;
v___y_1256_ = v___y_1219_;
v___y_1257_ = v___y_1220_;
v___y_1258_ = v___y_1221_;
v___y_1259_ = v___y_1222_;
v___y_1260_ = v___y_1223_;
goto v___jp_1250_;
}
else
{
uint8_t v_tag_1288_; 
lean_dec_ref_known(v___x_1249_, 3);
lean_del_object(v___x_1229_);
lean_dec(v_snd_1227_);
v_tag_1288_ = 1;
struct lean_results_1 _res = {v___y_1286_, v_tag_1288_};
return _res;
}
}
else
{
uint8_t v_tag_1289_; 
lean_dec_ref_known(v___x_1249_, 3);
lean_del_object(v___x_1229_);
lean_dec(v_snd_1227_);
v_tag_1289_ = 1;
struct lean_results_1 _res = {v___y_1282_, v_tag_1289_};
return _res;
}
}
}
v___jp_1250_:
{
lean_object* v___x_1261_; 
v___x_1261_ = lean_grind_cutsat_assert_eq(v___x_1249_, v___y_1251_, v___y_1252_, v___y_1253_, v___y_1254_, v___y_1255_, v___y_1256_, v___y_1257_, v___y_1258_, v___y_1259_, v___y_1260_);
if (lean_ptr_tag(v___x_1261_) == 0)
{
lean_object* v___x_1263_; uint8_t v_isShared_1264_; uint8_t v_isSharedCheck_1275_; 
v_isSharedCheck_1275_ = !lean_is_exclusive(v___x_1261_);
if (v_isSharedCheck_1275_ == 0)
{
lean_object* v_unused_1276_; 
v_unused_1276_ = lean_ctor_get(v___x_1261_, 0);
lean_dec(v_unused_1276_);
v___x_1263_ = v___x_1261_;
v_isShared_1264_ = v_isSharedCheck_1275_;
goto v_resetjp_1262_;
}
else
{
lean_dec(v___x_1261_);
v___x_1263_ = lean_box(0);
v_isShared_1264_ = v_isSharedCheck_1275_;
goto v_resetjp_1262_;
}
v_resetjp_1262_:
{
lean_object* v___x_1265_; lean_object* v___x_1267_; 
v___x_1265_ = lean_box(v___x_1235_);
if (v_isShared_1264_ == 0)
{
lean_ctor_set_tag(v___x_1263_, 1);
lean_ctor_set(v___x_1263_, 0, v___x_1265_);
v___x_1267_ = v___x_1263_;
goto v_reusejp_1266_;
}
else
{
lean_object* v_reuseFailAlloc_1274_; 
v_reuseFailAlloc_1274_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1274_, 0, v___x_1265_);
v___x_1267_ = v_reuseFailAlloc_1274_;
goto v_reusejp_1266_;
}
v_reusejp_1266_:
{
lean_object* v___x_1269_; 
if (v_isShared_1230_ == 0)
{
lean_ctor_set(v___x_1229_, 1, v___x_1234_);
lean_ctor_set(v___x_1229_, 0, v___x_1267_);
v___x_1269_ = v___x_1229_;
goto v_reusejp_1268_;
}
else
{
lean_object* v_reuseFailAlloc_1273_; 
v_reuseFailAlloc_1273_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1273_, 0, v___x_1267_);
lean_ctor_set(v_reuseFailAlloc_1273_, 1, v___x_1234_);
v___x_1269_ = v_reuseFailAlloc_1273_;
goto v_reusejp_1268_;
}
v_reusejp_1268_:
{
lean_object* v___x_1270_; lean_object* v___x_1271_; uint8_t v_tag_1272_; 
v___x_1270_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1270_, 0, v___x_1269_);
v___x_1271_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1271_, 0, v___x_1270_);
lean_ctor_set(v___x_1271_, 1, v_snd_1227_);
v_tag_1272_ = 0;
struct lean_results_1 _res = {v___x_1271_, v_tag_1272_};
return _res;
}
}
}
}
else
{
lean_object* v_a_1277_; uint8_t v_tag_1278_; 
lean_del_object(v___x_1229_);
lean_dec(v_snd_1227_);
v_a_1277_ = lean_ctor_get(v___x_1261_, 0);
lean_inc(v_a_1277_);
lean_dec_ref_known(v___x_1261_, 1);
v_tag_1278_ = 1;
struct lean_results_1 _res = {v_a_1277_, v_tag_1278_};
return _res;
}
}
}
else
{
uint8_t v_tag_1290_; 
lean_dec_ref(v_p_1231_);
lean_del_object(v___x_1229_);
lean_dec(v_snd_1227_);
lean_dec_ref(v_c_1209_);
v_tag_1290_ = 1;
struct lean_results_1 _res = {v___y_1241_, v_tag_1290_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__1___boxed(lean_object* v_c_1293_, lean_object* v_as_1294_, lean_object* v_sz_1295_, lean_object* v_i_1296_, lean_object* v_b_1297_, lean_object* v___y_1298_, lean_object* v___y_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_, lean_object* v___y_1305_, lean_object* v___y_1306_, lean_object* v___y_1307_, lean_object* v___y_1308_){
_start:
{
size_t v_sz_boxed_1309_; size_t v_i_boxed_1310_; lean_object* v_res_1311_; 
v_sz_boxed_1309_ = lean_unbox_usize(v_sz_1295_);
lean_dec(v_sz_1295_);
v_i_boxed_1310_ = lean_unbox_usize(v_i_1296_);
lean_dec(v_i_1296_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__1(v_c_1293_, v_as_1294_, v_sz_boxed_1309_, v_i_boxed_1310_, v_b_1297_, v___y_1298_, v___y_1299_, v___y_1300_, v___y_1301_, v___y_1302_, v___y_1303_, v___y_1304_, v___y_1305_, v___y_1306_, v___y_1307_);
v_res_1311_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1311_, 0, _res.v0);
}
lean_dec(v___y_1307_);
lean_dec_ref(v___y_1306_);
lean_dec(v___y_1305_);
lean_dec_ref(v___y_1304_);
lean_dec(v___y_1303_);
lean_dec_ref(v___y_1302_);
lean_dec(v___y_1301_);
lean_dec_ref(v___y_1300_);
lean_dec(v___y_1299_);
lean_dec(v___y_1298_);
lean_dec_ref(v_as_1294_);
return v_res_1311_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0(lean_object* v_c_1312_, lean_object* v_t_1313_, lean_object* v_init_1314_, lean_object* v___y_1315_, lean_object* v___y_1316_, lean_object* v___y_1317_, lean_object* v___y_1318_, lean_object* v___y_1319_, lean_object* v___y_1320_, lean_object* v___y_1321_, lean_object* v___y_1322_, lean_object* v___y_1323_, lean_object* v___y_1324_){
_start:
{
lean_object* v_root_1326_; lean_object* v_tail_1327_; lean_object* v___y_1328_; uint8_t v___y_1329_; 
v_root_1326_ = lean_ctor_get(v_t_1313_, 0);
v_tail_1327_ = lean_ctor_get(v_t_1313_, 1);
lean_inc_ref(v_c_1312_);
lean_inc_ref(v_init_1314_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0(v_init_1314_, v_c_1312_, v_root_1326_, v_init_1314_, v___y_1315_, v___y_1316_, v___y_1317_, v___y_1318_, v___y_1319_, v___y_1320_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_);
v___y_1328_ = _res.v0;
v___y_1329_ = _res.v1;
}
lean_dec_ref(v_init_1314_);
if (v___y_1329_ == 0)
{
if (lean_obj_tag(v___y_1328_) == 0)
{
lean_object* v_a_1330_; uint8_t v_tag_1331_; 
lean_dec_ref(v_c_1312_);
v_a_1330_ = lean_ctor_get(v___y_1328_, 0);
lean_inc(v_a_1330_);
lean_dec_ref_known(v___y_1328_, 1);
v_tag_1331_ = 0;
struct lean_results_1 _res = {v_a_1330_, v_tag_1331_};
return _res;
}
else
{
lean_object* v_a_1332_; lean_object* v___x_1333_; lean_object* v___x_1334_; size_t v_sz_1335_; size_t v___x_1336_; lean_object* v___y_1337_; uint8_t v___y_1338_; 
v_a_1332_ = lean_ctor_get(v___y_1328_, 0);
lean_inc(v_a_1332_);
lean_dec_ref_known(v___y_1328_, 1);
v___x_1333_ = lean_box(0);
v___x_1334_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1334_, 0, v___x_1333_);
lean_ctor_set(v___x_1334_, 1, v_a_1332_);
v_sz_1335_ = lean_array_size(v_tail_1327_);
v___x_1336_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__1(v_c_1312_, v_tail_1327_, v_sz_1335_, v___x_1336_, v___x_1334_, v___y_1315_, v___y_1316_, v___y_1317_, v___y_1318_, v___y_1319_, v___y_1320_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_);
v___y_1337_ = _res.v0;
v___y_1338_ = _res.v1;
}
if (v___y_1338_ == 0)
{
lean_object* v_fst_1339_; 
v_fst_1339_ = lean_ctor_get(v___y_1337_, 0);
if (!lean_is_scalar(v_fst_1339_))
{
lean_object* v_val_1342_; uint8_t v_tag_1343_; 
lean_inc_ref(v_fst_1339_);
lean_dec(v___y_1337_);
v_val_1342_ = lean_ctor_get(v_fst_1339_, 0);
lean_inc(v_val_1342_);
lean_dec_ref_known(v_fst_1339_, 1);
v_tag_1343_ = 0;
struct lean_results_1 _res = {v_val_1342_, v_tag_1343_};
return _res;
}
else
{
lean_object* v_snd_1340_; uint8_t v_tag_1341_; 
v_snd_1340_ = lean_ctor_get(v___y_1337_, 1);
lean_inc(v_snd_1340_);
lean_dec(v___y_1337_);
v_tag_1341_ = 0;
struct lean_results_1 _res = {v_snd_1340_, v_tag_1341_};
return _res;
}
}
else
{
uint8_t v_tag_1344_; 
v_tag_1344_ = 1;
struct lean_results_1 _res = {v___y_1337_, v_tag_1344_};
return _res;
}
}
}
else
{
uint8_t v_tag_1345_; 
lean_dec_ref(v_c_1312_);
v_tag_1345_ = 1;
struct lean_results_1 _res = {v___y_1328_, v_tag_1345_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0___boxed(lean_object* v_c_1346_, lean_object* v_t_1347_, lean_object* v_init_1348_, lean_object* v___y_1349_, lean_object* v___y_1350_, lean_object* v___y_1351_, lean_object* v___y_1352_, lean_object* v___y_1353_, lean_object* v___y_1354_, lean_object* v___y_1355_, lean_object* v___y_1356_, lean_object* v___y_1357_, lean_object* v___y_1358_, lean_object* v___y_1359_){
_start:
{
lean_object* v_res_1360_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0(v_c_1346_, v_t_1347_, v_init_1348_, v___y_1349_, v___y_1350_, v___y_1351_, v___y_1352_, v___y_1353_, v___y_1354_, v___y_1355_, v___y_1356_, v___y_1357_, v___y_1358_);
v_res_1360_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1360_, 0, _res.v0);
}
lean_dec(v___y_1358_);
lean_dec_ref(v___y_1357_);
lean_dec(v___y_1356_);
lean_dec_ref(v___y_1355_);
lean_dec(v___y_1354_);
lean_dec_ref(v___y_1353_);
lean_dec(v___y_1352_);
lean_dec_ref(v___y_1351_);
lean_dec(v___y_1350_);
lean_dec(v___y_1349_);
lean_dec_ref(v_t_1347_);
return v_res_1360_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq___closed__0(void){
_start:
{
lean_object* v___x_1361_; 
v___x_1361_ = l_Lean_instInhabitedPersistentArray_default___redArg();
return v___x_1361_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq(lean_object* v_c_1362_, lean_object* v_a_1363_, lean_object* v_a_1364_, lean_object* v_a_1365_, lean_object* v_a_1366_, lean_object* v_a_1367_, lean_object* v_a_1368_, lean_object* v_a_1369_, lean_object* v_a_1370_, lean_object* v_a_1371_, lean_object* v_a_1372_){
_start:
{
lean_object* v_p_1374_; 
v_p_1374_ = lean_ctor_get(v_c_1362_, 0);
if (lean_ptr_tag(v_p_1374_) == 1)
{
lean_object* v_k_1375_; lean_object* v_v_1376_; lean_object* v___x_1377_; lean_object* v___y_1378_; uint8_t v___y_1379_; 
v_k_1375_ = lean_ctor_get(v_p_1374_, 0);
v_v_1376_ = lean_ctor_get(v_p_1374_, 1);
v___x_1377_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq___closed__0);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v_a_1363_, v_a_1371_);
v___y_1378_ = _res.v0;
v___y_1379_ = _res.v1;
}
if (v___y_1379_ == 0)
{
lean_object* v___y_1381_; lean_object* v___x_1392_; uint8_t v___x_1393_; 
v___x_1392_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__9, &l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__9_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__9);
v___x_1393_ = lean_int_dec_lt(v_k_1375_, v___x_1392_);
if (v___x_1393_ == 0)
{
lean_object* v_lowers_1394_; lean_object* v_size_1395_; uint8_t v___x_1396_; 
v_lowers_1394_ = lean_ctor_get(v___y_1378_, 6);
lean_inc_ref(v_lowers_1394_);
lean_dec(v___y_1378_);
v_size_1395_ = lean_ctor_get(v_lowers_1394_, 2);
v___x_1396_ = lean_nat_dec_lt(v_v_1376_, v_size_1395_);
if (v___x_1396_ == 0)
{
lean_object* v___x_1397_; 
lean_dec_ref(v_lowers_1394_);
v___x_1397_ = l_outOfBounds___redArg(v___x_1377_);
v___y_1381_ = v___x_1397_;
goto v___jp_1380_;
}
else
{
lean_object* v___x_1398_; 
v___x_1398_ = l_Lean_PersistentArray_get_x21___redArg(v___x_1377_, v_lowers_1394_, v_v_1376_);
lean_dec_ref(v_lowers_1394_);
v___y_1381_ = v___x_1398_;
goto v___jp_1380_;
}
}
else
{
lean_object* v_uppers_1399_; lean_object* v_size_1400_; uint8_t v___x_1401_; 
v_uppers_1399_ = lean_ctor_get(v___y_1378_, 7);
lean_inc_ref(v_uppers_1399_);
lean_dec(v___y_1378_);
v_size_1400_ = lean_ctor_get(v_uppers_1399_, 2);
v___x_1401_ = lean_nat_dec_lt(v_v_1376_, v_size_1400_);
if (v___x_1401_ == 0)
{
lean_object* v___x_1402_; 
lean_dec_ref(v_uppers_1399_);
v___x_1402_ = l_outOfBounds___redArg(v___x_1377_);
v___y_1381_ = v___x_1402_;
goto v___jp_1380_;
}
else
{
lean_object* v___x_1403_; 
v___x_1403_ = l_Lean_PersistentArray_get_x21___redArg(v___x_1377_, v_uppers_1399_, v_v_1376_);
lean_dec_ref(v_uppers_1399_);
v___y_1381_ = v___x_1403_;
goto v___jp_1380_;
}
}
v___jp_1380_:
{
lean_object* v___x_1382_; lean_object* v___y_1383_; uint8_t v___y_1384_; 
v___x_1382_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0_spec__0_spec__2___closed__0));
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq_spec__0(v_c_1362_, v___y_1381_, v___x_1382_, v_a_1363_, v_a_1364_, v_a_1365_, v_a_1366_, v_a_1367_, v_a_1368_, v_a_1369_, v_a_1370_, v_a_1371_, v_a_1372_);
v___y_1383_ = _res.v0;
v___y_1384_ = _res.v1;
}
lean_dec_ref(v___y_1381_);
if (v___y_1384_ == 0)
{
lean_object* v_fst_1385_; 
v_fst_1385_ = lean_ctor_get(v___y_1383_, 0);
lean_inc(v_fst_1385_);
lean_dec(v___y_1383_);
if (!lean_is_scalar(v_fst_1385_))
{
lean_object* v_val_1389_; uint8_t v_tag_1390_; 
v_val_1389_ = lean_ctor_get(v_fst_1385_, 0);
lean_inc(v_val_1389_);
lean_dec_ref_known(v_fst_1385_, 1);
v_tag_1390_ = 0;
struct lean_results_1 _res = {v_val_1389_, v_tag_1390_};
return _res;
}
else
{
uint8_t v___x_1386_; uint8_t v_tag_1387_; lean_object* v___x_1388_; 
v___x_1386_ = 0;
v_tag_1387_ = 0;
v___x_1388_ = lean_box(v___x_1386_);
struct lean_results_1 _res = {v___x_1388_, v_tag_1387_};
return _res;
}
}
else
{
uint8_t v_tag_1391_; 
v_tag_1391_ = 1;
struct lean_results_1 _res = {v___y_1383_, v_tag_1391_};
return _res;
}
}
}
else
{
uint8_t v_tag_1404_; 
lean_dec_ref(v_c_1362_);
v_tag_1404_ = 1;
struct lean_results_1 _res = {v___y_1378_, v_tag_1404_};
return _res;
}
}
else
{
return l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_throwUnexpected___redArg(v_c_1362_, v_a_1363_, v_a_1369_, v_a_1370_, v_a_1371_, v_a_1372_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq___boxed(lean_object* v_c_1407_, lean_object* v_a_1408_, lean_object* v_a_1409_, lean_object* v_a_1410_, lean_object* v_a_1411_, lean_object* v_a_1412_, lean_object* v_a_1413_, lean_object* v_a_1414_, lean_object* v_a_1415_, lean_object* v_a_1416_, lean_object* v_a_1417_, lean_object* v_a_1418_){
_start:
{
lean_object* v_res_1419_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq(v_c_1407_, v_a_1408_, v_a_1409_, v_a_1410_, v_a_1411_, v_a_1412_, v_a_1413_, v_a_1414_, v_a_1415_, v_a_1416_, v_a_1417_);
v_res_1419_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1419_, 0, _res.v0);
}
lean_dec(v_a_1417_);
lean_dec_ref(v_a_1416_);
lean_dec(v_a_1415_);
lean_dec_ref(v_a_1414_);
lean_dec(v_a_1413_);
lean_dec_ref(v_a_1412_);
lean_dec(v_a_1411_);
lean_dec_ref(v_a_1410_);
lean_dec(v_a_1409_);
lean_dec(v_a_1408_);
return v_res_1419_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__0_spec__1(lean_object* v___x_1420_, lean_object* v_as_1421_, size_t v_i_1422_, size_t v_stop_1423_, lean_object* v_b_1424_){
_start:
{
lean_object* v___y_1426_; uint8_t v___x_1430_; 
v___x_1430_ = lean_usize_dec_eq(v_i_1422_, v_stop_1423_);
if (v___x_1430_ == 0)
{
lean_object* v___x_1431_; lean_object* v_p_1432_; uint8_t v___x_1433_; 
v___x_1431_ = lean_array_uget_borrowed(v_as_1421_, v_i_1422_);
v_p_1432_ = lean_ctor_get(v___x_1431_, 0);
v___x_1433_ = l_Int_Internal_Linear_instBEqPoly_beq(v_p_1432_, v___x_1420_);
if (v___x_1433_ == 0)
{
lean_object* v___x_1434_; 
lean_inc(v___x_1431_);
v___x_1434_ = l_Lean_PersistentArray_push___redArg(v_b_1424_, v___x_1431_);
v___y_1426_ = v___x_1434_;
goto v___jp_1425_;
}
else
{
v___y_1426_ = v_b_1424_;
goto v___jp_1425_;
}
}
else
{
return v_b_1424_;
}
v___jp_1425_:
{
size_t v___x_1427_; size_t v___x_1428_; 
v___x_1427_ = ((size_t)1ULL);
v___x_1428_ = lean_usize_add(v_i_1422_, v___x_1427_);
v_i_1422_ = v___x_1428_;
v_b_1424_ = v___y_1426_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__0_spec__1___boxed(lean_object* v___x_1435_, lean_object* v_as_1436_, lean_object* v_i_1437_, lean_object* v_stop_1438_, lean_object* v_b_1439_){
_start:
{
size_t v_i_boxed_1440_; size_t v_stop_boxed_1441_; lean_object* v_res_1442_; 
v_i_boxed_1440_ = lean_unbox_usize(v_i_1437_);
lean_dec(v_i_1437_);
v_stop_boxed_1441_ = lean_unbox_usize(v_stop_1438_);
lean_dec(v_stop_1438_);
v_res_1442_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__0_spec__1(v___x_1435_, v_as_1436_, v_i_boxed_1440_, v_stop_boxed_1441_, v_b_1439_);
lean_dec_ref(v_as_1436_);
lean_dec_ref(v___x_1435_);
return v_res_1442_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__0_spec__2(lean_object* v___x_1443_, lean_object* v_x_1444_, lean_object* v_x_1445_){
_start:
{
if (lean_ptr_tag(v_x_1444_) == 0)
{
lean_object* v_cs_1446_; lean_object* v___x_1447_; lean_object* v___x_1448_; uint8_t v___x_1449_; 
v_cs_1446_ = lean_ctor_get(v_x_1444_, 0);
v___x_1447_ = lean_unsigned_to_nat(0u);
v___x_1448_ = lean_array_get_size(v_cs_1446_);
v___x_1449_ = lean_nat_dec_lt(v___x_1447_, v___x_1448_);
if (v___x_1449_ == 0)
{
return v_x_1445_;
}
else
{
size_t v___x_1450_; size_t v___x_1451_; lean_object* v___x_1452_; 
v___x_1450_ = ((size_t)0ULL);
v___x_1451_ = lean_usize_of_nat(v___x_1448_);
v___x_1452_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__0_spec__0_spec__1(v___x_1443_, v_cs_1446_, v___x_1450_, v___x_1451_, v_x_1445_);
return v___x_1452_;
}
}
else
{
lean_object* v_vs_1453_; lean_object* v___x_1454_; lean_object* v___x_1455_; uint8_t v___x_1456_; 
v_vs_1453_ = lean_ctor_get(v_x_1444_, 0);
v___x_1454_ = lean_unsigned_to_nat(0u);
v___x_1455_ = lean_array_get_size(v_vs_1453_);
v___x_1456_ = lean_nat_dec_lt(v___x_1454_, v___x_1455_);
if (v___x_1456_ == 0)
{
return v_x_1445_;
}
else
{
size_t v___x_1457_; size_t v___x_1458_; lean_object* v___x_1459_; 
v___x_1457_ = ((size_t)0ULL);
v___x_1458_ = lean_usize_of_nat(v___x_1455_);
v___x_1459_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__0_spec__1(v___x_1443_, v_vs_1453_, v___x_1457_, v___x_1458_, v_x_1445_);
return v___x_1459_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__0_spec__0_spec__1(lean_object* v___x_1460_, lean_object* v_as_1461_, size_t v_i_1462_, size_t v_stop_1463_, lean_object* v_b_1464_){
_start:
{
uint8_t v___x_1465_; 
v___x_1465_ = lean_usize_dec_eq(v_i_1462_, v_stop_1463_);
if (v___x_1465_ == 0)
{
lean_object* v___x_1466_; lean_object* v___x_1467_; size_t v___x_1468_; size_t v___x_1469_; 
v___x_1466_ = lean_array_uget_borrowed(v_as_1461_, v_i_1462_);
v___x_1467_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__0_spec__2(v___x_1460_, v___x_1466_, v_b_1464_);
v___x_1468_ = ((size_t)1ULL);
v___x_1469_ = lean_usize_add(v_i_1462_, v___x_1468_);
v_i_1462_ = v___x_1469_;
v_b_1464_ = v___x_1467_;
goto _start;
}
else
{
return v_b_1464_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v___x_1471_, lean_object* v_as_1472_, lean_object* v_i_1473_, lean_object* v_stop_1474_, lean_object* v_b_1475_){
_start:
{
size_t v_i_boxed_1476_; size_t v_stop_boxed_1477_; lean_object* v_res_1478_; 
v_i_boxed_1476_ = lean_unbox_usize(v_i_1473_);
lean_dec(v_i_1473_);
v_stop_boxed_1477_ = lean_unbox_usize(v_stop_1474_);
lean_dec(v_stop_1474_);
v_res_1478_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__0_spec__0_spec__1(v___x_1471_, v_as_1472_, v_i_boxed_1476_, v_stop_boxed_1477_, v_b_1475_);
lean_dec_ref(v_as_1472_);
lean_dec_ref(v___x_1471_);
return v_res_1478_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__0_spec__2___boxed(lean_object* v___x_1479_, lean_object* v_x_1480_, lean_object* v_x_1481_){
_start:
{
lean_object* v_res_1482_; 
v_res_1482_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__0_spec__2(v___x_1479_, v_x_1480_, v_x_1481_);
lean_dec_ref(v_x_1480_);
lean_dec_ref(v___x_1479_);
return v_res_1482_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__0_spec__0(lean_object* v___x_1483_, lean_object* v_x_1484_, size_t v_x_1485_, size_t v_x_1486_, lean_object* v_x_1487_){
_start:
{
if (lean_ptr_tag(v_x_1484_) == 0)
{
lean_object* v_cs_1488_; lean_object* v___x_1489_; size_t v___x_1490_; lean_object* v_j_1491_; lean_object* v___x_1492_; size_t v___x_1493_; size_t v___x_1494_; size_t v___x_1495_; size_t v___x_1496_; size_t v___x_1497_; size_t v___x_1498_; lean_object* v___x_1499_; lean_object* v___x_1500_; lean_object* v___x_1501_; lean_object* v___x_1502_; uint8_t v___x_1503_; 
v_cs_1488_ = lean_ctor_get(v_x_1484_, 0);
v___x_1489_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__0_spec__0___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__0_spec__0___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_erase_spec__0_spec__0___closed__0);
v___x_1490_ = lean_usize_shift_right(v_x_1485_, v_x_1486_);
v_j_1491_ = lean_usize_to_nat(v___x_1490_);
v___x_1492_ = lean_array_get_borrowed(v___x_1489_, v_cs_1488_, v_j_1491_);
v___x_1493_ = ((size_t)1ULL);
v___x_1494_ = lean_usize_shift_left(v___x_1493_, v_x_1486_);
v___x_1495_ = lean_usize_sub(v___x_1494_, v___x_1493_);
v___x_1496_ = lean_usize_land(v_x_1485_, v___x_1495_);
v___x_1497_ = ((size_t)5ULL);
v___x_1498_ = lean_usize_sub(v_x_1486_, v___x_1497_);
v___x_1499_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__0_spec__0(v___x_1483_, v___x_1492_, v___x_1496_, v___x_1498_, v_x_1487_);
v___x_1500_ = lean_unsigned_to_nat(1u);
v___x_1501_ = lean_nat_add(v_j_1491_, v___x_1500_);
lean_dec(v_j_1491_);
v___x_1502_ = lean_array_get_size(v_cs_1488_);
v___x_1503_ = lean_nat_dec_lt(v___x_1501_, v___x_1502_);
if (v___x_1503_ == 0)
{
lean_dec(v___x_1501_);
return v___x_1499_;
}
else
{
size_t v___x_1504_; size_t v___x_1505_; lean_object* v___x_1506_; 
v___x_1504_ = lean_usize_of_nat(v___x_1501_);
lean_dec(v___x_1501_);
v___x_1505_ = lean_usize_of_nat(v___x_1502_);
v___x_1506_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__0_spec__0_spec__1(v___x_1483_, v_cs_1488_, v___x_1504_, v___x_1505_, v___x_1499_);
return v___x_1506_;
}
}
else
{
lean_object* v_vs_1507_; lean_object* v___x_1508_; lean_object* v___x_1509_; uint8_t v___x_1510_; 
v_vs_1507_ = lean_ctor_get(v_x_1484_, 0);
v___x_1508_ = lean_usize_to_nat(v_x_1485_);
v___x_1509_ = lean_array_get_size(v_vs_1507_);
v___x_1510_ = lean_nat_dec_lt(v___x_1508_, v___x_1509_);
if (v___x_1510_ == 0)
{
lean_dec(v___x_1508_);
return v_x_1487_;
}
else
{
size_t v___x_1511_; size_t v___x_1512_; lean_object* v___x_1513_; 
v___x_1511_ = lean_usize_of_nat(v___x_1508_);
lean_dec(v___x_1508_);
v___x_1512_ = lean_usize_of_nat(v___x_1509_);
v___x_1513_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__0_spec__1(v___x_1483_, v_vs_1507_, v___x_1511_, v___x_1512_, v_x_1487_);
return v___x_1513_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__0_spec__0___boxed(lean_object* v___x_1514_, lean_object* v_x_1515_, lean_object* v_x_1516_, lean_object* v_x_1517_, lean_object* v_x_1518_){
_start:
{
size_t v_x_15176__boxed_1519_; size_t v_x_15177__boxed_1520_; lean_object* v_res_1521_; 
v_x_15176__boxed_1519_ = lean_unbox_usize(v_x_1516_);
lean_dec(v_x_1516_);
v_x_15177__boxed_1520_ = lean_unbox_usize(v_x_1517_);
lean_dec(v_x_1517_);
v_res_1521_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__0_spec__0(v___x_1514_, v_x_1515_, v_x_15176__boxed_1519_, v_x_15177__boxed_1520_, v_x_1518_);
lean_dec_ref(v_x_1515_);
lean_dec_ref(v___x_1514_);
return v_res_1521_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__0(lean_object* v___x_1522_, lean_object* v_t_1523_, lean_object* v_init_1524_, lean_object* v_start_1525_){
_start:
{
lean_object* v___x_1526_; uint8_t v___x_1527_; 
v___x_1526_ = lean_unsigned_to_nat(0u);
v___x_1527_ = lean_nat_dec_eq(v_start_1525_, v___x_1526_);
if (v___x_1527_ == 0)
{
lean_object* v_root_1528_; lean_object* v_tail_1529_; size_t v_shift_1530_; lean_object* v_tailOff_1531_; uint8_t v___x_1532_; 
v_root_1528_ = lean_ctor_get(v_t_1523_, 0);
v_tail_1529_ = lean_ctor_get(v_t_1523_, 1);
v_shift_1530_ = lean_ctor_get_usize(v_t_1523_, 4);
v_tailOff_1531_ = lean_ctor_get(v_t_1523_, 3);
v___x_1532_ = lean_nat_dec_le(v_tailOff_1531_, v_start_1525_);
if (v___x_1532_ == 0)
{
size_t v___x_1533_; lean_object* v___x_1534_; lean_object* v___x_1535_; uint8_t v___x_1536_; 
v___x_1533_ = lean_usize_of_nat(v_start_1525_);
v___x_1534_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__0_spec__0(v___x_1522_, v_root_1528_, v___x_1533_, v_shift_1530_, v_init_1524_);
v___x_1535_ = lean_array_get_size(v_tail_1529_);
v___x_1536_ = lean_nat_dec_lt(v___x_1526_, v___x_1535_);
if (v___x_1536_ == 0)
{
return v___x_1534_;
}
else
{
size_t v___x_1537_; size_t v___x_1538_; lean_object* v___x_1539_; 
v___x_1537_ = ((size_t)0ULL);
v___x_1538_ = lean_usize_of_nat(v___x_1535_);
v___x_1539_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__0_spec__1(v___x_1522_, v_tail_1529_, v___x_1537_, v___x_1538_, v___x_1534_);
return v___x_1539_;
}
}
else
{
lean_object* v___x_1540_; lean_object* v___x_1541_; uint8_t v___x_1542_; 
v___x_1540_ = lean_nat_sub(v_start_1525_, v_tailOff_1531_);
v___x_1541_ = lean_array_get_size(v_tail_1529_);
v___x_1542_ = lean_nat_dec_lt(v___x_1540_, v___x_1541_);
if (v___x_1542_ == 0)
{
lean_dec(v___x_1540_);
return v_init_1524_;
}
else
{
size_t v___x_1543_; size_t v___x_1544_; lean_object* v___x_1545_; 
v___x_1543_ = lean_usize_of_nat(v___x_1540_);
lean_dec(v___x_1540_);
v___x_1544_ = lean_usize_of_nat(v___x_1541_);
v___x_1545_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__0_spec__1(v___x_1522_, v_tail_1529_, v___x_1543_, v___x_1544_, v_init_1524_);
return v___x_1545_;
}
}
}
else
{
lean_object* v_root_1546_; lean_object* v_tail_1547_; lean_object* v___x_1548_; lean_object* v___x_1549_; uint8_t v___x_1550_; 
v_root_1546_ = lean_ctor_get(v_t_1523_, 0);
v_tail_1547_ = lean_ctor_get(v_t_1523_, 1);
v___x_1548_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__0_spec__2(v___x_1522_, v_root_1546_, v_init_1524_);
v___x_1549_ = lean_array_get_size(v_tail_1547_);
v___x_1550_ = lean_nat_dec_lt(v___x_1526_, v___x_1549_);
if (v___x_1550_ == 0)
{
return v___x_1548_;
}
else
{
size_t v___x_1551_; size_t v___x_1552_; lean_object* v___x_1553_; 
v___x_1551_ = ((size_t)0ULL);
v___x_1552_ = lean_usize_of_nat(v___x_1549_);
v___x_1553_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__0_spec__1(v___x_1522_, v_tail_1547_, v___x_1551_, v___x_1552_, v___x_1548_);
return v___x_1553_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__0___boxed(lean_object* v___x_1554_, lean_object* v_t_1555_, lean_object* v_init_1556_, lean_object* v_start_1557_){
_start:
{
lean_object* v_res_1558_; 
v_res_1558_ = l_Lean_PersistentArray_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__0(v___x_1554_, v_t_1555_, v_init_1556_, v_start_1557_);
lean_dec(v_start_1557_);
lean_dec_ref(v_t_1555_);
lean_dec_ref(v___x_1554_);
return v_res_1558_;
}
}
static lean_object* _init_l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__1_spec__4___closed__0(void){
_start:
{
lean_object* v___x_1559_; lean_object* v___x_1560_; lean_object* v___x_1561_; 
v___x_1559_ = lean_unsigned_to_nat(32u);
v___x_1560_ = lean_mk_empty_array_with_capacity(v___x_1559_);
v___x_1561_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1561_, 0, v___x_1560_);
return v___x_1561_;
}
}
static lean_object* _init_l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__1_spec__4___closed__1(void){
_start:
{
size_t v___x_1562_; lean_object* v___x_1563_; lean_object* v___x_1564_; lean_object* v___x_1565_; lean_object* v___x_1566_; lean_object* v___x_1567_; 
v___x_1562_ = ((size_t)5ULL);
v___x_1563_ = lean_unsigned_to_nat(0u);
v___x_1564_ = lean_unsigned_to_nat(32u);
v___x_1565_ = lean_mk_empty_array_with_capacity(v___x_1564_);
v___x_1566_ = lean_obj_once(&l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__1_spec__4___closed__0, &l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__1_spec__4___closed__0_once, _init_l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__1_spec__4___closed__0);
v___x_1567_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1567_, 0, v___x_1566_);
lean_ctor_set(v___x_1567_, 1, v___x_1565_);
lean_ctor_set(v___x_1567_, 2, v___x_1563_);
lean_ctor_set(v___x_1567_, 3, v___x_1563_);
lean_ctor_set_usize(v___x_1567_, 4, v___x_1562_);
return v___x_1567_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__1_spec__4(lean_object* v___x_1568_, lean_object* v_x_1569_, size_t v_x_1570_, size_t v_x_1571_){
_start:
{
if (lean_ptr_tag(v_x_1569_) == 0)
{
lean_object* v_cs_1572_; size_t v_j_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; uint8_t v___x_1576_; 
v_cs_1572_ = lean_ctor_get(v_x_1569_, 0);
v_j_1573_ = lean_usize_shift_right(v_x_1570_, v_x_1571_);
v___x_1574_ = lean_usize_to_nat(v_j_1573_);
v___x_1575_ = lean_array_get_size(v_cs_1572_);
v___x_1576_ = lean_nat_dec_lt(v___x_1574_, v___x_1575_);
if (v___x_1576_ == 0)
{
lean_dec(v___x_1574_);
return v_x_1569_;
}
else
{
lean_object* v___x_1578_; uint8_t v_isShared_1579_; uint8_t v_isSharedCheck_1595_; 
lean_inc_ref(v_cs_1572_);
v_isSharedCheck_1595_ = !lean_is_exclusive(v_x_1569_);
if (v_isSharedCheck_1595_ == 0)
{
lean_object* v_unused_1596_; 
v_unused_1596_ = lean_ctor_get(v_x_1569_, 0);
lean_dec(v_unused_1596_);
v___x_1578_ = v_x_1569_;
v_isShared_1579_ = v_isSharedCheck_1595_;
goto v_resetjp_1577_;
}
else
{
lean_dec(v_x_1569_);
v___x_1578_ = lean_box(0);
v_isShared_1579_ = v_isSharedCheck_1595_;
goto v_resetjp_1577_;
}
v_resetjp_1577_:
{
size_t v___x_1580_; size_t v___x_1581_; size_t v___x_1582_; size_t v_i_1583_; size_t v___x_1584_; size_t v_shift_1585_; lean_object* v_xs_1586_; lean_object* v_v_1587_; lean_object* v___x_1588_; lean_object* v_xs_x27_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; lean_object* v___x_1593_; 
v___x_1580_ = ((size_t)1ULL);
v___x_1581_ = lean_usize_shift_left(v___x_1580_, v_x_1571_);
v___x_1582_ = lean_usize_sub(v___x_1581_, v___x_1580_);
v_i_1583_ = lean_usize_land(v_x_1570_, v___x_1582_);
v___x_1584_ = ((size_t)5ULL);
v_shift_1585_ = lean_usize_sub(v_x_1571_, v___x_1584_);
v_xs_1586_ = lean_ensure_exclusive_array(v_cs_1572_);
v_v_1587_ = lean_array_fget_borrowed(v_xs_1586_, v___x_1574_);
v___x_1588_ = lean_box(0);
v_xs_x27_1589_ = lean_array_fset_exclusive_no_dec(v_xs_1586_, v___x_1574_, v___x_1588_);
v___x_1590_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__1_spec__4(v___x_1568_, v_v_1587_, v_i_1583_, v_shift_1585_);
v___x_1591_ = lean_array_fset(v_xs_x27_1589_, v___x_1574_, v___x_1590_);
lean_dec(v___x_1574_);
if (v_isShared_1579_ == 0)
{
lean_ctor_set(v___x_1578_, 0, v___x_1591_);
v___x_1593_ = v___x_1578_;
goto v_reusejp_1592_;
}
else
{
lean_object* v_reuseFailAlloc_1594_; 
v_reuseFailAlloc_1594_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1594_, 0, v___x_1591_);
v___x_1593_ = v_reuseFailAlloc_1594_;
goto v_reusejp_1592_;
}
v_reusejp_1592_:
{
return v___x_1593_;
}
}
}
}
else
{
lean_object* v_vs_1597_; lean_object* v___x_1598_; lean_object* v___x_1599_; uint8_t v___x_1600_; 
v_vs_1597_ = lean_ctor_get(v_x_1569_, 0);
v___x_1598_ = lean_usize_to_nat(v_x_1570_);
v___x_1599_ = lean_array_get_size(v_vs_1597_);
v___x_1600_ = lean_nat_dec_lt(v___x_1598_, v___x_1599_);
if (v___x_1600_ == 0)
{
lean_dec(v___x_1598_);
return v_x_1569_;
}
else
{
lean_object* v___x_1602_; uint8_t v_isShared_1603_; uint8_t v_isSharedCheck_1615_; 
lean_inc_ref(v_vs_1597_);
v_isSharedCheck_1615_ = !lean_is_exclusive(v_x_1569_);
if (v_isSharedCheck_1615_ == 0)
{
lean_object* v_unused_1616_; 
v_unused_1616_ = lean_ctor_get(v_x_1569_, 0);
lean_dec(v_unused_1616_);
v___x_1602_ = v_x_1569_;
v_isShared_1603_ = v_isSharedCheck_1615_;
goto v_resetjp_1601_;
}
else
{
lean_dec(v_x_1569_);
v___x_1602_ = lean_box(0);
v_isShared_1603_ = v_isSharedCheck_1615_;
goto v_resetjp_1601_;
}
v_resetjp_1601_:
{
lean_object* v_xs_1604_; lean_object* v_v_1605_; lean_object* v___x_1606_; lean_object* v_xs_x27_1607_; lean_object* v___x_1608_; lean_object* v___x_1609_; lean_object* v___x_1610_; lean_object* v___x_1611_; lean_object* v___x_1613_; 
v_xs_1604_ = lean_ensure_exclusive_array(v_vs_1597_);
v_v_1605_ = lean_array_fget_borrowed(v_xs_1604_, v___x_1598_);
v___x_1606_ = lean_box(0);
v_xs_x27_1607_ = lean_array_fset_exclusive_no_dec(v_xs_1604_, v___x_1598_, v___x_1606_);
v___x_1608_ = lean_unsigned_to_nat(0u);
v___x_1609_ = lean_obj_once(&l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__1_spec__4___closed__1, &l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__1_spec__4___closed__1_once, _init_l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__1_spec__4___closed__1);
v___x_1610_ = l_Lean_PersistentArray_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__0(v___x_1568_, v_v_1605_, v___x_1609_, v___x_1608_);
lean_dec(v_v_1605_);
v___x_1611_ = lean_array_fset(v_xs_x27_1607_, v___x_1598_, v___x_1610_);
lean_dec(v___x_1598_);
if (v_isShared_1603_ == 0)
{
lean_ctor_set(v___x_1602_, 0, v___x_1611_);
v___x_1613_ = v___x_1602_;
goto v_reusejp_1612_;
}
else
{
lean_object* v_reuseFailAlloc_1614_; 
v_reuseFailAlloc_1614_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1614_, 0, v___x_1611_);
v___x_1613_ = v_reuseFailAlloc_1614_;
goto v_reusejp_1612_;
}
v_reusejp_1612_:
{
return v___x_1613_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__1_spec__4___boxed(lean_object* v___x_1617_, lean_object* v_x_1618_, lean_object* v_x_1619_, lean_object* v_x_1620_){
_start:
{
size_t v_x_15308__boxed_1621_; size_t v_x_15309__boxed_1622_; lean_object* v_res_1623_; 
v_x_15308__boxed_1621_ = lean_unbox_usize(v_x_1619_);
lean_dec(v_x_1619_);
v_x_15309__boxed_1622_ = lean_unbox_usize(v_x_1620_);
lean_dec(v_x_1620_);
v_res_1623_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__1_spec__4(v___x_1617_, v_x_1618_, v_x_15308__boxed_1621_, v_x_15309__boxed_1622_);
lean_dec_ref(v___x_1617_);
return v_res_1623_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__1(lean_object* v___x_1624_, lean_object* v_t_1625_, lean_object* v_i_1626_){
_start:
{
lean_object* v_root_1627_; lean_object* v_tail_1628_; lean_object* v_size_1629_; size_t v_shift_1630_; lean_object* v_tailOff_1631_; lean_object* v___x_1633_; uint8_t v_isShared_1634_; uint8_t v_isSharedCheck_1660_; 
v_root_1627_ = lean_ctor_get(v_t_1625_, 0);
v_tail_1628_ = lean_ctor_get(v_t_1625_, 1);
v_size_1629_ = lean_ctor_get(v_t_1625_, 2);
v_shift_1630_ = lean_ctor_get_usize(v_t_1625_, 4);
v_tailOff_1631_ = lean_ctor_get(v_t_1625_, 3);
v_isSharedCheck_1660_ = !lean_is_exclusive(v_t_1625_);
if (v_isSharedCheck_1660_ == 0)
{
v___x_1633_ = v_t_1625_;
v_isShared_1634_ = v_isSharedCheck_1660_;
goto v_resetjp_1632_;
}
else
{
lean_inc(v_tailOff_1631_);
lean_inc(v_size_1629_);
lean_inc(v_tail_1628_);
lean_inc(v_root_1627_);
lean_dec(v_t_1625_);
v___x_1633_ = lean_box(0);
v_isShared_1634_ = v_isSharedCheck_1660_;
goto v_resetjp_1632_;
}
v_resetjp_1632_:
{
uint8_t v___x_1635_; 
v___x_1635_ = lean_nat_dec_le(v_tailOff_1631_, v_i_1626_);
if (v___x_1635_ == 0)
{
size_t v___x_1636_; lean_object* v___x_1637_; lean_object* v___x_1639_; 
v___x_1636_ = lean_usize_of_nat(v_i_1626_);
v___x_1637_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__1_spec__4(v___x_1624_, v_root_1627_, v___x_1636_, v_shift_1630_);
if (v_isShared_1634_ == 0)
{
lean_ctor_set(v___x_1633_, 0, v___x_1637_);
v___x_1639_ = v___x_1633_;
goto v_reusejp_1638_;
}
else
{
lean_object* v_reuseFailAlloc_1640_; 
v_reuseFailAlloc_1640_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_1640_, 0, v___x_1637_);
lean_ctor_set(v_reuseFailAlloc_1640_, 1, v_tail_1628_);
lean_ctor_set(v_reuseFailAlloc_1640_, 2, v_size_1629_);
lean_ctor_set(v_reuseFailAlloc_1640_, 3, v_tailOff_1631_);
lean_ctor_set_usize(v_reuseFailAlloc_1640_, 4, v_shift_1630_);
v___x_1639_ = v_reuseFailAlloc_1640_;
goto v_reusejp_1638_;
}
v_reusejp_1638_:
{
return v___x_1639_;
}
}
else
{
lean_object* v___x_1641_; lean_object* v___x_1642_; uint8_t v___x_1643_; 
v___x_1641_ = lean_nat_sub(v_i_1626_, v_tailOff_1631_);
v___x_1642_ = lean_array_get_size(v_tail_1628_);
v___x_1643_ = lean_nat_dec_lt(v___x_1641_, v___x_1642_);
if (v___x_1643_ == 0)
{
lean_object* v___x_1645_; 
lean_dec(v___x_1641_);
if (v_isShared_1634_ == 0)
{
v___x_1645_ = v___x_1633_;
goto v_reusejp_1644_;
}
else
{
lean_object* v_reuseFailAlloc_1646_; 
v_reuseFailAlloc_1646_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_1646_, 0, v_root_1627_);
lean_ctor_set(v_reuseFailAlloc_1646_, 1, v_tail_1628_);
lean_ctor_set(v_reuseFailAlloc_1646_, 2, v_size_1629_);
lean_ctor_set(v_reuseFailAlloc_1646_, 3, v_tailOff_1631_);
lean_ctor_set_usize(v_reuseFailAlloc_1646_, 4, v_shift_1630_);
v___x_1645_ = v_reuseFailAlloc_1646_;
goto v_reusejp_1644_;
}
v_reusejp_1644_:
{
return v___x_1645_;
}
}
else
{
lean_object* v_xs_1647_; lean_object* v_v_1648_; lean_object* v___x_1649_; lean_object* v_xs_x27_1650_; lean_object* v___x_1651_; lean_object* v___x_1652_; lean_object* v___x_1653_; lean_object* v___x_1654_; lean_object* v___x_1655_; lean_object* v___x_1656_; lean_object* v___x_1658_; 
v_xs_1647_ = lean_ensure_exclusive_array(v_tail_1628_);
v_v_1648_ = lean_array_fget_borrowed(v_xs_1647_, v___x_1641_);
v___x_1649_ = lean_box(0);
v_xs_x27_1650_ = lean_array_fset_exclusive_no_dec(v_xs_1647_, v___x_1641_, v___x_1649_);
v___x_1651_ = lean_unsigned_to_nat(32u);
v___x_1652_ = lean_mk_empty_array_with_capacity(v___x_1651_);
lean_dec_ref(v___x_1652_);
v___x_1653_ = lean_unsigned_to_nat(0u);
v___x_1654_ = lean_obj_once(&l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__1_spec__4___closed__1, &l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__1_spec__4___closed__1_once, _init_l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__1_spec__4___closed__1);
v___x_1655_ = l_Lean_PersistentArray_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__0(v___x_1624_, v_v_1648_, v___x_1654_, v___x_1653_);
lean_dec(v_v_1648_);
v___x_1656_ = lean_array_fset(v_xs_x27_1650_, v___x_1641_, v___x_1655_);
lean_dec(v___x_1641_);
if (v_isShared_1634_ == 0)
{
lean_ctor_set(v___x_1633_, 1, v___x_1656_);
v___x_1658_ = v___x_1633_;
goto v_reusejp_1657_;
}
else
{
lean_object* v_reuseFailAlloc_1659_; 
v_reuseFailAlloc_1659_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_1659_, 0, v_root_1627_);
lean_ctor_set(v_reuseFailAlloc_1659_, 1, v___x_1656_);
lean_ctor_set(v_reuseFailAlloc_1659_, 2, v_size_1629_);
lean_ctor_set(v_reuseFailAlloc_1659_, 3, v_tailOff_1631_);
lean_ctor_set_usize(v_reuseFailAlloc_1659_, 4, v_shift_1630_);
v___x_1658_ = v_reuseFailAlloc_1659_;
goto v_reusejp_1657_;
}
v_reusejp_1657_:
{
return v___x_1658_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__1___boxed(lean_object* v___x_1661_, lean_object* v_t_1662_, lean_object* v_i_1663_){
_start:
{
lean_object* v_res_1664_; 
v_res_1664_ = l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__1(v___x_1661_, v_t_1662_, v_i_1663_);
lean_dec(v_i_1663_);
lean_dec_ref(v___x_1661_);
return v_res_1664_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7___lam__0(lean_object* v_p_1665_, lean_object* v_x_1666_, lean_object* v_s_1667_){
_start:
{
lean_object* v_vars_1668_; lean_object* v_varMap_1669_; lean_object* v_varsHistory_1670_; lean_object* v_natToIntMap_1671_; lean_object* v_natDef_1672_; lean_object* v_dvds_1673_; lean_object* v_lowers_1674_; lean_object* v_uppers_1675_; lean_object* v_diseqs_1676_; lean_object* v_elimEqs_1677_; lean_object* v_active_1678_; lean_object* v_elimStack_1679_; lean_object* v_occurs_1680_; lean_object* v_assignment_1681_; lean_object* v_nextCnstrId_1682_; uint8_t v_caseSplits_1683_; lean_object* v_steps_1684_; lean_object* v_penalties_1685_; lean_object* v_numReorderRequests_1686_; lean_object* v_conflict_x3f_1687_; lean_object* v_diseqSplits_1688_; lean_object* v_divMod_1689_; uint8_t v_usedCommRing_1690_; lean_object* v_nonlinearOccs_1691_; lean_object* v___x_1693_; uint8_t v_isShared_1694_; uint8_t v_isSharedCheck_1699_; 
v_vars_1668_ = lean_ctor_get(v_s_1667_, 0);
v_varMap_1669_ = lean_ctor_get(v_s_1667_, 1);
v_varsHistory_1670_ = lean_ctor_get(v_s_1667_, 2);
v_natToIntMap_1671_ = lean_ctor_get(v_s_1667_, 3);
v_natDef_1672_ = lean_ctor_get(v_s_1667_, 4);
v_dvds_1673_ = lean_ctor_get(v_s_1667_, 5);
v_lowers_1674_ = lean_ctor_get(v_s_1667_, 6);
v_uppers_1675_ = lean_ctor_get(v_s_1667_, 7);
v_diseqs_1676_ = lean_ctor_get(v_s_1667_, 8);
v_elimEqs_1677_ = lean_ctor_get(v_s_1667_, 9);
v_active_1678_ = lean_ctor_get(v_s_1667_, 10);
v_elimStack_1679_ = lean_ctor_get(v_s_1667_, 11);
v_occurs_1680_ = lean_ctor_get(v_s_1667_, 12);
v_assignment_1681_ = lean_ctor_get(v_s_1667_, 13);
v_nextCnstrId_1682_ = lean_ctor_get(v_s_1667_, 14);
v_caseSplits_1683_ = lean_ctor_get_uint8(v_s_1667_, sizeof(void*)*22);
v_steps_1684_ = lean_ctor_get(v_s_1667_, 15);
v_penalties_1685_ = lean_ctor_get(v_s_1667_, 16);
v_numReorderRequests_1686_ = lean_ctor_get(v_s_1667_, 17);
v_conflict_x3f_1687_ = lean_ctor_get(v_s_1667_, 18);
v_diseqSplits_1688_ = lean_ctor_get(v_s_1667_, 19);
v_divMod_1689_ = lean_ctor_get(v_s_1667_, 20);
v_usedCommRing_1690_ = lean_ctor_get_uint8(v_s_1667_, sizeof(void*)*22 + 1);
v_nonlinearOccs_1691_ = lean_ctor_get(v_s_1667_, 21);
v_isSharedCheck_1699_ = !lean_is_exclusive(v_s_1667_);
if (v_isSharedCheck_1699_ == 0)
{
v___x_1693_ = v_s_1667_;
v_isShared_1694_ = v_isSharedCheck_1699_;
goto v_resetjp_1692_;
}
else
{
lean_inc(v_nonlinearOccs_1691_);
lean_inc(v_divMod_1689_);
lean_inc(v_diseqSplits_1688_);
lean_inc(v_conflict_x3f_1687_);
lean_inc(v_numReorderRequests_1686_);
lean_inc(v_penalties_1685_);
lean_inc(v_steps_1684_);
lean_inc(v_nextCnstrId_1682_);
lean_inc(v_assignment_1681_);
lean_inc(v_occurs_1680_);
lean_inc(v_elimStack_1679_);
lean_inc(v_active_1678_);
lean_inc(v_elimEqs_1677_);
lean_inc(v_diseqs_1676_);
lean_inc(v_uppers_1675_);
lean_inc(v_lowers_1674_);
lean_inc(v_dvds_1673_);
lean_inc(v_natDef_1672_);
lean_inc(v_natToIntMap_1671_);
lean_inc(v_varsHistory_1670_);
lean_inc(v_varMap_1669_);
lean_inc(v_vars_1668_);
lean_dec(v_s_1667_);
v___x_1693_ = lean_box(0);
v_isShared_1694_ = v_isSharedCheck_1699_;
goto v_resetjp_1692_;
}
v_resetjp_1692_:
{
lean_object* v___x_1695_; lean_object* v___x_1697_; 
v___x_1695_ = l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__1(v_p_1665_, v_diseqs_1676_, v_x_1666_);
if (v_isShared_1694_ == 0)
{
lean_ctor_set(v___x_1693_, 8, v___x_1695_);
v___x_1697_ = v___x_1693_;
goto v_reusejp_1696_;
}
else
{
lean_object* v_reuseFailAlloc_1698_; 
v_reuseFailAlloc_1698_ = lean_alloc_ctor(0, 22, 2);
lean_ctor_set(v_reuseFailAlloc_1698_, 0, v_vars_1668_);
lean_ctor_set(v_reuseFailAlloc_1698_, 1, v_varMap_1669_);
lean_ctor_set(v_reuseFailAlloc_1698_, 2, v_varsHistory_1670_);
lean_ctor_set(v_reuseFailAlloc_1698_, 3, v_natToIntMap_1671_);
lean_ctor_set(v_reuseFailAlloc_1698_, 4, v_natDef_1672_);
lean_ctor_set(v_reuseFailAlloc_1698_, 5, v_dvds_1673_);
lean_ctor_set(v_reuseFailAlloc_1698_, 6, v_lowers_1674_);
lean_ctor_set(v_reuseFailAlloc_1698_, 7, v_uppers_1675_);
lean_ctor_set(v_reuseFailAlloc_1698_, 8, v___x_1695_);
lean_ctor_set(v_reuseFailAlloc_1698_, 9, v_elimEqs_1677_);
lean_ctor_set(v_reuseFailAlloc_1698_, 10, v_active_1678_);
lean_ctor_set(v_reuseFailAlloc_1698_, 11, v_elimStack_1679_);
lean_ctor_set(v_reuseFailAlloc_1698_, 12, v_occurs_1680_);
lean_ctor_set(v_reuseFailAlloc_1698_, 13, v_assignment_1681_);
lean_ctor_set(v_reuseFailAlloc_1698_, 14, v_nextCnstrId_1682_);
lean_ctor_set(v_reuseFailAlloc_1698_, 15, v_steps_1684_);
lean_ctor_set(v_reuseFailAlloc_1698_, 16, v_penalties_1685_);
lean_ctor_set(v_reuseFailAlloc_1698_, 17, v_numReorderRequests_1686_);
lean_ctor_set(v_reuseFailAlloc_1698_, 18, v_conflict_x3f_1687_);
lean_ctor_set(v_reuseFailAlloc_1698_, 19, v_diseqSplits_1688_);
lean_ctor_set(v_reuseFailAlloc_1698_, 20, v_divMod_1689_);
lean_ctor_set(v_reuseFailAlloc_1698_, 21, v_nonlinearOccs_1691_);
lean_ctor_set_uint8(v_reuseFailAlloc_1698_, sizeof(void*)*22, v_caseSplits_1683_);
lean_ctor_set_uint8(v_reuseFailAlloc_1698_, sizeof(void*)*22 + 1, v_usedCommRing_1690_);
v___x_1697_ = v_reuseFailAlloc_1698_;
goto v_reusejp_1696_;
}
v_reusejp_1696_:
{
return v___x_1697_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7___lam__0___boxed(lean_object* v_p_1700_, lean_object* v_x_1701_, lean_object* v_s_1702_){
_start:
{
lean_object* v_res_1703_; 
v_res_1703_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7___lam__0(v_p_1700_, v_x_1701_, v_s_1702_);
lean_dec(v_x_1701_);
lean_dec_ref(v_p_1700_);
return v_res_1703_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7_spec__11___redArg___closed__0(void){
_start:
{
lean_object* v___x_1704_; lean_object* v___x_1705_; 
v___x_1704_ = lean_unsigned_to_nat(1u);
v___x_1705_ = lean_nat_to_int(v___x_1704_);
return v___x_1705_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7_spec__11___redArg(lean_object* v_c_1712_, lean_object* v_x_1713_, lean_object* v_as_1714_, size_t v_sz_1715_, size_t v_i_1716_, lean_object* v_b_1717_, lean_object* v___y_1718_){
_start:
{
uint8_t v___x_1720_; 
v___x_1720_ = lean_usize_dec_lt(v_i_1716_, v_sz_1715_);
if (v___x_1720_ == 0)
{
uint8_t v_tag_1721_; 
lean_dec(v_x_1713_);
lean_dec_ref(v_c_1712_);
v_tag_1721_ = 0;
struct lean_results_1 _res = {v_b_1717_, v_tag_1721_};
return _res;
}
else
{
lean_object* v_snd_1722_; lean_object* v___x_1724_; uint8_t v_isShared_1725_; uint8_t v_isSharedCheck_1756_; 
v_snd_1722_ = lean_ctor_get(v_b_1717_, 1);
v_isSharedCheck_1756_ = !lean_is_exclusive(v_b_1717_);
if (v_isSharedCheck_1756_ == 0)
{
lean_object* v_unused_1757_; 
v_unused_1757_ = lean_ctor_get(v_b_1717_, 0);
lean_dec(v_unused_1757_);
v___x_1724_ = v_b_1717_;
v_isShared_1725_ = v_isSharedCheck_1756_;
goto v_resetjp_1723_;
}
else
{
lean_inc(v_snd_1722_);
lean_dec(v_b_1717_);
v___x_1724_ = lean_box(0);
v_isShared_1725_ = v_isSharedCheck_1756_;
goto v_resetjp_1723_;
}
v_resetjp_1723_:
{
lean_object* v_p_1726_; lean_object* v_a_1727_; lean_object* v_p_1728_; lean_object* v___x_1729_; lean_object* v___f_1730_; uint8_t v___x_1749_; 
v_p_1726_ = lean_ctor_get(v_c_1712_, 0);
v_a_1727_ = lean_array_uget_borrowed(v_as_1714_, v_i_1716_);
v_p_1728_ = lean_ctor_get(v_a_1727_, 0);
v___x_1729_ = lean_box(0);
lean_inc(v_x_1713_);
lean_inc_ref(v_p_1728_);
v___f_1730_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1730_, 0, v_p_1728_);
lean_closure_set(v___f_1730_, 1, v_x_1713_);
v___x_1749_ = l_Int_Internal_Linear_instBEqPoly_beq(v_p_1726_, v_p_1728_);
if (v___x_1749_ == 0)
{
uint8_t v___x_1750_; 
v___x_1750_ = l_Int_Internal_Linear_Poly_isNegEq(v_p_1726_, v_p_1728_);
if (v___x_1750_ == 0)
{
lean_object* v___x_1751_; size_t v___x_1752_; size_t v___x_1753_; 
lean_dec_ref(v___f_1730_);
lean_del_object(v___x_1724_);
lean_dec(v_snd_1722_);
v___x_1751_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7_spec__11___redArg___closed__2));
v___x_1752_ = ((size_t)1ULL);
v___x_1753_ = lean_usize_add(v_i_1716_, v___x_1752_);
v_i_1716_ = v___x_1753_;
v_b_1717_ = v___x_1751_;
goto _start;
}
else
{
lean_dec(v_x_1713_);
goto v___jp_1731_;
}
}
else
{
lean_dec(v_x_1713_);
goto v___jp_1731_;
}
v___jp_1731_:
{
lean_object* v___x_1732_; lean_object* v___y_1733_; uint8_t v___y_1734_; 
v___x_1732_ = l_Lean_Meta_Grind_Arith_Cutsat_cutsatExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_1732_, v___f_1730_, v___y_1718_);
v___y_1733_ = _res.v0;
v___y_1734_ = _res.v1;
}
if (v___y_1734_ == 0)
{
lean_object* v___x_1735_; lean_object* v___x_1736_; lean_object* v___x_1737_; lean_object* v___x_1738_; lean_object* v___x_1739_; lean_object* v___x_1740_; lean_object* v___x_1741_; lean_object* v___x_1743_; 
lean_dec(v___y_1733_);
v___x_1735_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7_spec__11___redArg___closed__0, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7_spec__11___redArg___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7_spec__11___redArg___closed__0);
lean_inc_ref(v_p_1726_);
v___x_1736_ = l_Int_Internal_Linear_Poly_addConst(v_p_1726_, v___x_1735_);
lean_inc(v_a_1727_);
v___x_1737_ = lean_alloc_ctor(13, 2, 0);
lean_ctor_set(v___x_1737_, 0, v_c_1712_);
lean_ctor_set(v___x_1737_, 1, v_a_1727_);
v___x_1738_ = lean_box(0);
v___x_1739_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1739_, 0, v___x_1736_);
lean_ctor_set(v___x_1739_, 1, v___x_1737_);
lean_ctor_set(v___x_1739_, 2, v___x_1738_);
v___x_1740_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1740_, 0, v___x_1739_);
v___x_1741_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1741_, 0, v___x_1740_);
if (v_isShared_1725_ == 0)
{
lean_ctor_set(v___x_1724_, 1, v___x_1729_);
lean_ctor_set(v___x_1724_, 0, v___x_1741_);
v___x_1743_ = v___x_1724_;
goto v_reusejp_1742_;
}
else
{
lean_object* v_reuseFailAlloc_1747_; 
v_reuseFailAlloc_1747_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1747_, 0, v___x_1741_);
lean_ctor_set(v_reuseFailAlloc_1747_, 1, v___x_1729_);
v___x_1743_ = v_reuseFailAlloc_1747_;
goto v_reusejp_1742_;
}
v_reusejp_1742_:
{
lean_object* v___x_1744_; lean_object* v___x_1745_; uint8_t v_tag_1746_; 
v___x_1744_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1744_, 0, v___x_1743_);
v___x_1745_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1745_, 0, v___x_1744_);
lean_ctor_set(v___x_1745_, 1, v_snd_1722_);
v_tag_1746_ = 0;
struct lean_results_1 _res = {v___x_1745_, v_tag_1746_};
return _res;
}
}
else
{
uint8_t v_tag_1748_; 
lean_del_object(v___x_1724_);
lean_dec(v_snd_1722_);
lean_dec_ref(v_c_1712_);
v_tag_1748_ = 1;
struct lean_results_1 _res = {v___y_1733_, v_tag_1748_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7_spec__11___redArg___boxed(lean_object* v_c_1758_, lean_object* v_x_1759_, lean_object* v_as_1760_, lean_object* v_sz_1761_, lean_object* v_i_1762_, lean_object* v_b_1763_, lean_object* v___y_1764_, lean_object* v___y_1765_){
_start:
{
size_t v_sz_boxed_1766_; size_t v_i_boxed_1767_; lean_object* v_res_1768_; 
v_sz_boxed_1766_ = lean_unbox_usize(v_sz_1761_);
lean_dec(v_sz_1761_);
v_i_boxed_1767_ = lean_unbox_usize(v_i_1762_);
lean_dec(v_i_1762_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7_spec__11___redArg(v_c_1758_, v_x_1759_, v_as_1760_, v_sz_boxed_1766_, v_i_boxed_1767_, v_b_1763_, v___y_1764_);
v_res_1768_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1768_, 0, _res.v0);
}
lean_dec(v___y_1764_);
lean_dec_ref(v_as_1760_);
return v_res_1768_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7(lean_object* v_c_1775_, lean_object* v_x_1776_, lean_object* v_as_1777_, size_t v_sz_1778_, size_t v_i_1779_, lean_object* v_b_1780_, lean_object* v___y_1781_, lean_object* v___y_1782_, lean_object* v___y_1783_, lean_object* v___y_1784_, lean_object* v___y_1785_, lean_object* v___y_1786_, lean_object* v___y_1787_, lean_object* v___y_1788_, lean_object* v___y_1789_, lean_object* v___y_1790_){
_start:
{
uint8_t v___x_1792_; 
v___x_1792_ = lean_usize_dec_lt(v_i_1779_, v_sz_1778_);
if (v___x_1792_ == 0)
{
uint8_t v_tag_1793_; 
lean_dec(v_x_1776_);
lean_dec_ref(v_c_1775_);
v_tag_1793_ = 0;
struct lean_results_1 _res = {v_b_1780_, v_tag_1793_};
return _res;
}
else
{
lean_object* v_snd_1794_; lean_object* v___x_1796_; uint8_t v_isShared_1797_; uint8_t v_isSharedCheck_1828_; 
v_snd_1794_ = lean_ctor_get(v_b_1780_, 1);
v_isSharedCheck_1828_ = !lean_is_exclusive(v_b_1780_);
if (v_isSharedCheck_1828_ == 0)
{
lean_object* v_unused_1829_; 
v_unused_1829_ = lean_ctor_get(v_b_1780_, 0);
lean_dec(v_unused_1829_);
v___x_1796_ = v_b_1780_;
v_isShared_1797_ = v_isSharedCheck_1828_;
goto v_resetjp_1795_;
}
else
{
lean_inc(v_snd_1794_);
lean_dec(v_b_1780_);
v___x_1796_ = lean_box(0);
v_isShared_1797_ = v_isSharedCheck_1828_;
goto v_resetjp_1795_;
}
v_resetjp_1795_:
{
lean_object* v_p_1798_; lean_object* v_a_1799_; lean_object* v_p_1800_; lean_object* v___x_1801_; lean_object* v___f_1802_; uint8_t v___x_1821_; 
v_p_1798_ = lean_ctor_get(v_c_1775_, 0);
v_a_1799_ = lean_array_uget_borrowed(v_as_1777_, v_i_1779_);
v_p_1800_ = lean_ctor_get(v_a_1799_, 0);
v___x_1801_ = lean_box(0);
lean_inc(v_x_1776_);
lean_inc_ref(v_p_1800_);
v___f_1802_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1802_, 0, v_p_1800_);
lean_closure_set(v___f_1802_, 1, v_x_1776_);
v___x_1821_ = l_Int_Internal_Linear_instBEqPoly_beq(v_p_1798_, v_p_1800_);
if (v___x_1821_ == 0)
{
uint8_t v___x_1822_; 
v___x_1822_ = l_Int_Internal_Linear_Poly_isNegEq(v_p_1798_, v_p_1800_);
if (v___x_1822_ == 0)
{
lean_object* v___x_1823_; size_t v___x_1824_; size_t v___x_1825_; 
lean_dec_ref(v___f_1802_);
lean_del_object(v___x_1796_);
lean_dec(v_snd_1794_);
v___x_1823_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7___closed__1));
v___x_1824_ = ((size_t)1ULL);
v___x_1825_ = lean_usize_add(v_i_1779_, v___x_1824_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7_spec__11___redArg(v_c_1775_, v_x_1776_, v_as_1777_, v_sz_1778_, v___x_1825_, v___x_1823_, v___y_1781_);
}
else
{
lean_dec(v_x_1776_);
goto v___jp_1803_;
}
}
else
{
lean_dec(v_x_1776_);
goto v___jp_1803_;
}
v___jp_1803_:
{
lean_object* v___x_1804_; lean_object* v___y_1805_; uint8_t v___y_1806_; 
v___x_1804_ = l_Lean_Meta_Grind_Arith_Cutsat_cutsatExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_1804_, v___f_1802_, v___y_1781_);
v___y_1805_ = _res.v0;
v___y_1806_ = _res.v1;
}
if (v___y_1806_ == 0)
{
lean_object* v___x_1807_; lean_object* v___x_1808_; lean_object* v___x_1809_; lean_object* v___x_1810_; lean_object* v___x_1811_; lean_object* v___x_1812_; lean_object* v___x_1813_; lean_object* v___x_1815_; 
lean_dec(v___y_1805_);
v___x_1807_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7_spec__11___redArg___closed__0, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7_spec__11___redArg___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7_spec__11___redArg___closed__0);
lean_inc_ref(v_p_1798_);
v___x_1808_ = l_Int_Internal_Linear_Poly_addConst(v_p_1798_, v___x_1807_);
lean_inc(v_a_1799_);
v___x_1809_ = lean_alloc_ctor(13, 2, 0);
lean_ctor_set(v___x_1809_, 0, v_c_1775_);
lean_ctor_set(v___x_1809_, 1, v_a_1799_);
v___x_1810_ = lean_box(0);
v___x_1811_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1811_, 0, v___x_1808_);
lean_ctor_set(v___x_1811_, 1, v___x_1809_);
lean_ctor_set(v___x_1811_, 2, v___x_1810_);
v___x_1812_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1812_, 0, v___x_1811_);
v___x_1813_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1813_, 0, v___x_1812_);
if (v_isShared_1797_ == 0)
{
lean_ctor_set(v___x_1796_, 1, v___x_1801_);
lean_ctor_set(v___x_1796_, 0, v___x_1813_);
v___x_1815_ = v___x_1796_;
goto v_reusejp_1814_;
}
else
{
lean_object* v_reuseFailAlloc_1819_; 
v_reuseFailAlloc_1819_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1819_, 0, v___x_1813_);
lean_ctor_set(v_reuseFailAlloc_1819_, 1, v___x_1801_);
v___x_1815_ = v_reuseFailAlloc_1819_;
goto v_reusejp_1814_;
}
v_reusejp_1814_:
{
lean_object* v___x_1816_; lean_object* v___x_1817_; uint8_t v_tag_1818_; 
v___x_1816_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1816_, 0, v___x_1815_);
v___x_1817_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1817_, 0, v___x_1816_);
lean_ctor_set(v___x_1817_, 1, v_snd_1794_);
v_tag_1818_ = 0;
struct lean_results_1 _res = {v___x_1817_, v_tag_1818_};
return _res;
}
}
else
{
uint8_t v_tag_1820_; 
lean_del_object(v___x_1796_);
lean_dec(v_snd_1794_);
lean_dec_ref(v_c_1775_);
v_tag_1820_ = 1;
struct lean_results_1 _res = {v___y_1805_, v_tag_1820_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7___boxed(lean_object** _args){
lean_object* v_c_1830_ = _args[0];
lean_object* v_x_1831_ = _args[1];
lean_object* v_as_1832_ = _args[2];
lean_object* v_sz_1833_ = _args[3];
lean_object* v_i_1834_ = _args[4];
lean_object* v_b_1835_ = _args[5];
lean_object* v___y_1836_ = _args[6];
lean_object* v___y_1837_ = _args[7];
lean_object* v___y_1838_ = _args[8];
lean_object* v___y_1839_ = _args[9];
lean_object* v___y_1840_ = _args[10];
lean_object* v___y_1841_ = _args[11];
lean_object* v___y_1842_ = _args[12];
lean_object* v___y_1843_ = _args[13];
lean_object* v___y_1844_ = _args[14];
lean_object* v___y_1845_ = _args[15];
lean_object* v___y_1846_ = _args[16];
_start:
{
size_t v_sz_boxed_1847_; size_t v_i_boxed_1848_; lean_object* v_res_1849_; 
v_sz_boxed_1847_ = lean_unbox_usize(v_sz_1833_);
lean_dec(v_sz_1833_);
v_i_boxed_1848_ = lean_unbox_usize(v_i_1834_);
lean_dec(v_i_1834_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7(v_c_1830_, v_x_1831_, v_as_1832_, v_sz_boxed_1847_, v_i_boxed_1848_, v_b_1835_, v___y_1836_, v___y_1837_, v___y_1838_, v___y_1839_, v___y_1840_, v___y_1841_, v___y_1842_, v___y_1843_, v___y_1844_, v___y_1845_);
v_res_1849_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1849_, 0, _res.v0);
}
lean_dec(v___y_1845_);
lean_dec_ref(v___y_1844_);
lean_dec(v___y_1843_);
lean_dec_ref(v___y_1842_);
lean_dec(v___y_1841_);
lean_dec_ref(v___y_1840_);
lean_dec(v___y_1839_);
lean_dec_ref(v___y_1838_);
lean_dec(v___y_1837_);
lean_dec(v___y_1836_);
lean_dec_ref(v_as_1832_);
return v_res_1849_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__6_spec__9_spec__10___redArg(lean_object* v_c_1856_, lean_object* v_x_1857_, lean_object* v_as_1858_, size_t v_sz_1859_, size_t v_i_1860_, lean_object* v_b_1861_, lean_object* v___y_1862_){
_start:
{
uint8_t v___x_1864_; 
v___x_1864_ = lean_usize_dec_lt(v_i_1860_, v_sz_1859_);
if (v___x_1864_ == 0)
{
uint8_t v_tag_1865_; 
lean_dec(v_x_1857_);
lean_dec_ref(v_c_1856_);
v_tag_1865_ = 0;
struct lean_results_1 _res = {v_b_1861_, v_tag_1865_};
return _res;
}
else
{
lean_object* v_snd_1866_; lean_object* v___x_1868_; uint8_t v_isShared_1869_; uint8_t v_isSharedCheck_1901_; 
v_snd_1866_ = lean_ctor_get(v_b_1861_, 1);
v_isSharedCheck_1901_ = !lean_is_exclusive(v_b_1861_);
if (v_isSharedCheck_1901_ == 0)
{
lean_object* v_unused_1902_; 
v_unused_1902_ = lean_ctor_get(v_b_1861_, 0);
lean_dec(v_unused_1902_);
v___x_1868_ = v_b_1861_;
v_isShared_1869_ = v_isSharedCheck_1901_;
goto v_resetjp_1867_;
}
else
{
lean_inc(v_snd_1866_);
lean_dec(v_b_1861_);
v___x_1868_ = lean_box(0);
v_isShared_1869_ = v_isSharedCheck_1901_;
goto v_resetjp_1867_;
}
v_resetjp_1867_:
{
lean_object* v_p_1870_; lean_object* v_a_1871_; lean_object* v_p_1872_; lean_object* v___x_1873_; lean_object* v___f_1874_; uint8_t v___x_1894_; 
v_p_1870_ = lean_ctor_get(v_c_1856_, 0);
v_a_1871_ = lean_array_uget_borrowed(v_as_1858_, v_i_1860_);
v_p_1872_ = lean_ctor_get(v_a_1871_, 0);
v___x_1873_ = lean_box(0);
lean_inc(v_x_1857_);
lean_inc_ref(v_p_1872_);
v___f_1874_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1874_, 0, v_p_1872_);
lean_closure_set(v___f_1874_, 1, v_x_1857_);
v___x_1894_ = l_Int_Internal_Linear_instBEqPoly_beq(v_p_1870_, v_p_1872_);
if (v___x_1894_ == 0)
{
uint8_t v___x_1895_; 
v___x_1895_ = l_Int_Internal_Linear_Poly_isNegEq(v_p_1870_, v_p_1872_);
if (v___x_1895_ == 0)
{
lean_object* v___x_1896_; size_t v___x_1897_; size_t v___x_1898_; 
lean_dec_ref(v___f_1874_);
lean_del_object(v___x_1868_);
lean_dec(v_snd_1866_);
v___x_1896_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__6_spec__9_spec__10___redArg___closed__1));
v___x_1897_ = ((size_t)1ULL);
v___x_1898_ = lean_usize_add(v_i_1860_, v___x_1897_);
v_i_1860_ = v___x_1898_;
v_b_1861_ = v___x_1896_;
goto _start;
}
else
{
lean_dec(v_x_1857_);
goto v___jp_1875_;
}
}
else
{
lean_dec(v_x_1857_);
goto v___jp_1875_;
}
v___jp_1875_:
{
lean_object* v___x_1876_; lean_object* v___y_1877_; uint8_t v___y_1878_; 
v___x_1876_ = l_Lean_Meta_Grind_Arith_Cutsat_cutsatExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_1876_, v___f_1874_, v___y_1862_);
v___y_1877_ = _res.v0;
v___y_1878_ = _res.v1;
}
if (v___y_1878_ == 0)
{
lean_object* v___x_1879_; lean_object* v___x_1880_; lean_object* v___x_1881_; lean_object* v___x_1882_; lean_object* v___x_1883_; lean_object* v___x_1884_; lean_object* v___x_1885_; lean_object* v___x_1887_; 
lean_dec(v___y_1877_);
v___x_1879_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7_spec__11___redArg___closed__0, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7_spec__11___redArg___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7_spec__11___redArg___closed__0);
lean_inc_ref(v_p_1870_);
v___x_1880_ = l_Int_Internal_Linear_Poly_addConst(v_p_1870_, v___x_1879_);
lean_inc(v_a_1871_);
v___x_1881_ = lean_alloc_ctor(13, 2, 0);
lean_ctor_set(v___x_1881_, 0, v_c_1856_);
lean_ctor_set(v___x_1881_, 1, v_a_1871_);
v___x_1882_ = lean_box(0);
v___x_1883_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1883_, 0, v___x_1880_);
lean_ctor_set(v___x_1883_, 1, v___x_1881_);
lean_ctor_set(v___x_1883_, 2, v___x_1882_);
v___x_1884_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1884_, 0, v___x_1883_);
v___x_1885_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1885_, 0, v___x_1884_);
if (v_isShared_1869_ == 0)
{
lean_ctor_set(v___x_1868_, 1, v___x_1873_);
lean_ctor_set(v___x_1868_, 0, v___x_1885_);
v___x_1887_ = v___x_1868_;
goto v_reusejp_1886_;
}
else
{
lean_object* v_reuseFailAlloc_1892_; 
v_reuseFailAlloc_1892_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1892_, 0, v___x_1885_);
lean_ctor_set(v_reuseFailAlloc_1892_, 1, v___x_1873_);
v___x_1887_ = v_reuseFailAlloc_1892_;
goto v_reusejp_1886_;
}
v_reusejp_1886_:
{
lean_object* v___x_1888_; lean_object* v___x_1889_; lean_object* v___x_1890_; uint8_t v_tag_1891_; 
v___x_1888_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1888_, 0, v___x_1887_);
v___x_1889_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1889_, 0, v___x_1888_);
v___x_1890_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1890_, 0, v___x_1889_);
lean_ctor_set(v___x_1890_, 1, v_snd_1866_);
v_tag_1891_ = 0;
struct lean_results_1 _res = {v___x_1890_, v_tag_1891_};
return _res;
}
}
else
{
uint8_t v_tag_1893_; 
lean_del_object(v___x_1868_);
lean_dec(v_snd_1866_);
lean_dec_ref(v_c_1856_);
v_tag_1893_ = 1;
struct lean_results_1 _res = {v___y_1877_, v_tag_1893_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__6_spec__9_spec__10___redArg___boxed(lean_object* v_c_1903_, lean_object* v_x_1904_, lean_object* v_as_1905_, lean_object* v_sz_1906_, lean_object* v_i_1907_, lean_object* v_b_1908_, lean_object* v___y_1909_, lean_object* v___y_1910_){
_start:
{
size_t v_sz_boxed_1911_; size_t v_i_boxed_1912_; lean_object* v_res_1913_; 
v_sz_boxed_1911_ = lean_unbox_usize(v_sz_1906_);
lean_dec(v_sz_1906_);
v_i_boxed_1912_ = lean_unbox_usize(v_i_1907_);
lean_dec(v_i_1907_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__6_spec__9_spec__10___redArg(v_c_1903_, v_x_1904_, v_as_1905_, v_sz_boxed_1911_, v_i_boxed_1912_, v_b_1908_, v___y_1909_);
v_res_1913_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1913_, 0, _res.v0);
}
lean_dec(v___y_1909_);
lean_dec_ref(v_as_1905_);
return v_res_1913_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__6_spec__9(lean_object* v_c_1917_, lean_object* v_x_1918_, lean_object* v_as_1919_, size_t v_sz_1920_, size_t v_i_1921_, lean_object* v_b_1922_, lean_object* v___y_1923_, lean_object* v___y_1924_, lean_object* v___y_1925_, lean_object* v___y_1926_, lean_object* v___y_1927_, lean_object* v___y_1928_, lean_object* v___y_1929_, lean_object* v___y_1930_, lean_object* v___y_1931_, lean_object* v___y_1932_){
_start:
{
uint8_t v___x_1934_; 
v___x_1934_ = lean_usize_dec_lt(v_i_1921_, v_sz_1920_);
if (v___x_1934_ == 0)
{
uint8_t v_tag_1935_; 
lean_dec(v_x_1918_);
lean_dec_ref(v_c_1917_);
v_tag_1935_ = 0;
struct lean_results_1 _res = {v_b_1922_, v_tag_1935_};
return _res;
}
else
{
lean_object* v_snd_1936_; lean_object* v___x_1938_; uint8_t v_isShared_1939_; uint8_t v_isSharedCheck_1971_; 
v_snd_1936_ = lean_ctor_get(v_b_1922_, 1);
v_isSharedCheck_1971_ = !lean_is_exclusive(v_b_1922_);
if (v_isSharedCheck_1971_ == 0)
{
lean_object* v_unused_1972_; 
v_unused_1972_ = lean_ctor_get(v_b_1922_, 0);
lean_dec(v_unused_1972_);
v___x_1938_ = v_b_1922_;
v_isShared_1939_ = v_isSharedCheck_1971_;
goto v_resetjp_1937_;
}
else
{
lean_inc(v_snd_1936_);
lean_dec(v_b_1922_);
v___x_1938_ = lean_box(0);
v_isShared_1939_ = v_isSharedCheck_1971_;
goto v_resetjp_1937_;
}
v_resetjp_1937_:
{
lean_object* v_p_1940_; lean_object* v_a_1941_; lean_object* v_p_1942_; lean_object* v___x_1943_; lean_object* v___f_1944_; uint8_t v___x_1964_; 
v_p_1940_ = lean_ctor_get(v_c_1917_, 0);
v_a_1941_ = lean_array_uget_borrowed(v_as_1919_, v_i_1921_);
v_p_1942_ = lean_ctor_get(v_a_1941_, 0);
v___x_1943_ = lean_box(0);
lean_inc(v_x_1918_);
lean_inc_ref(v_p_1942_);
v___f_1944_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1944_, 0, v_p_1942_);
lean_closure_set(v___f_1944_, 1, v_x_1918_);
v___x_1964_ = l_Int_Internal_Linear_instBEqPoly_beq(v_p_1940_, v_p_1942_);
if (v___x_1964_ == 0)
{
uint8_t v___x_1965_; 
v___x_1965_ = l_Int_Internal_Linear_Poly_isNegEq(v_p_1940_, v_p_1942_);
if (v___x_1965_ == 0)
{
lean_object* v___x_1966_; size_t v___x_1967_; size_t v___x_1968_; 
lean_dec_ref(v___f_1944_);
lean_del_object(v___x_1938_);
lean_dec(v_snd_1936_);
v___x_1966_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__6_spec__9___closed__0));
v___x_1967_ = ((size_t)1ULL);
v___x_1968_ = lean_usize_add(v_i_1921_, v___x_1967_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__6_spec__9_spec__10___redArg(v_c_1917_, v_x_1918_, v_as_1919_, v_sz_1920_, v___x_1968_, v___x_1966_, v___y_1923_);
}
else
{
lean_dec(v_x_1918_);
goto v___jp_1945_;
}
}
else
{
lean_dec(v_x_1918_);
goto v___jp_1945_;
}
v___jp_1945_:
{
lean_object* v___x_1946_; lean_object* v___y_1947_; uint8_t v___y_1948_; 
v___x_1946_ = l_Lean_Meta_Grind_Arith_Cutsat_cutsatExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_1946_, v___f_1944_, v___y_1923_);
v___y_1947_ = _res.v0;
v___y_1948_ = _res.v1;
}
if (v___y_1948_ == 0)
{
lean_object* v___x_1949_; lean_object* v___x_1950_; lean_object* v___x_1951_; lean_object* v___x_1952_; lean_object* v___x_1953_; lean_object* v___x_1954_; lean_object* v___x_1955_; lean_object* v___x_1957_; 
lean_dec(v___y_1947_);
v___x_1949_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7_spec__11___redArg___closed__0, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7_spec__11___redArg___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7_spec__11___redArg___closed__0);
lean_inc_ref(v_p_1940_);
v___x_1950_ = l_Int_Internal_Linear_Poly_addConst(v_p_1940_, v___x_1949_);
lean_inc(v_a_1941_);
v___x_1951_ = lean_alloc_ctor(13, 2, 0);
lean_ctor_set(v___x_1951_, 0, v_c_1917_);
lean_ctor_set(v___x_1951_, 1, v_a_1941_);
v___x_1952_ = lean_box(0);
v___x_1953_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1953_, 0, v___x_1950_);
lean_ctor_set(v___x_1953_, 1, v___x_1951_);
lean_ctor_set(v___x_1953_, 2, v___x_1952_);
v___x_1954_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1954_, 0, v___x_1953_);
v___x_1955_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1955_, 0, v___x_1954_);
if (v_isShared_1939_ == 0)
{
lean_ctor_set(v___x_1938_, 1, v___x_1943_);
lean_ctor_set(v___x_1938_, 0, v___x_1955_);
v___x_1957_ = v___x_1938_;
goto v_reusejp_1956_;
}
else
{
lean_object* v_reuseFailAlloc_1962_; 
v_reuseFailAlloc_1962_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1962_, 0, v___x_1955_);
lean_ctor_set(v_reuseFailAlloc_1962_, 1, v___x_1943_);
v___x_1957_ = v_reuseFailAlloc_1962_;
goto v_reusejp_1956_;
}
v_reusejp_1956_:
{
lean_object* v___x_1958_; lean_object* v___x_1959_; lean_object* v___x_1960_; uint8_t v_tag_1961_; 
v___x_1958_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1958_, 0, v___x_1957_);
v___x_1959_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1959_, 0, v___x_1958_);
v___x_1960_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1960_, 0, v___x_1959_);
lean_ctor_set(v___x_1960_, 1, v_snd_1936_);
v_tag_1961_ = 0;
struct lean_results_1 _res = {v___x_1960_, v_tag_1961_};
return _res;
}
}
else
{
uint8_t v_tag_1963_; 
lean_del_object(v___x_1938_);
lean_dec(v_snd_1936_);
lean_dec_ref(v_c_1917_);
v_tag_1963_ = 1;
struct lean_results_1 _res = {v___y_1947_, v_tag_1963_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__6_spec__9___boxed(lean_object** _args){
lean_object* v_c_1973_ = _args[0];
lean_object* v_x_1974_ = _args[1];
lean_object* v_as_1975_ = _args[2];
lean_object* v_sz_1976_ = _args[3];
lean_object* v_i_1977_ = _args[4];
lean_object* v_b_1978_ = _args[5];
lean_object* v___y_1979_ = _args[6];
lean_object* v___y_1980_ = _args[7];
lean_object* v___y_1981_ = _args[8];
lean_object* v___y_1982_ = _args[9];
lean_object* v___y_1983_ = _args[10];
lean_object* v___y_1984_ = _args[11];
lean_object* v___y_1985_ = _args[12];
lean_object* v___y_1986_ = _args[13];
lean_object* v___y_1987_ = _args[14];
lean_object* v___y_1988_ = _args[15];
lean_object* v___y_1989_ = _args[16];
_start:
{
size_t v_sz_boxed_1990_; size_t v_i_boxed_1991_; lean_object* v_res_1992_; 
v_sz_boxed_1990_ = lean_unbox_usize(v_sz_1976_);
lean_dec(v_sz_1976_);
v_i_boxed_1991_ = lean_unbox_usize(v_i_1977_);
lean_dec(v_i_1977_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__6_spec__9(v_c_1973_, v_x_1974_, v_as_1975_, v_sz_boxed_1990_, v_i_boxed_1991_, v_b_1978_, v___y_1979_, v___y_1980_, v___y_1981_, v___y_1982_, v___y_1983_, v___y_1984_, v___y_1985_, v___y_1986_, v___y_1987_, v___y_1988_);
v_res_1992_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1992_, 0, _res.v0);
}
lean_dec(v___y_1988_);
lean_dec_ref(v___y_1987_);
lean_dec(v___y_1986_);
lean_dec_ref(v___y_1985_);
lean_dec(v___y_1984_);
lean_dec_ref(v___y_1983_);
lean_dec(v___y_1982_);
lean_dec_ref(v___y_1981_);
lean_dec(v___y_1980_);
lean_dec(v___y_1979_);
lean_dec_ref(v_as_1975_);
return v_res_1992_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__6(lean_object* v_init_1993_, lean_object* v_c_1994_, lean_object* v_x_1995_, lean_object* v_n_1996_, lean_object* v_b_1997_, lean_object* v___y_1998_, lean_object* v___y_1999_, lean_object* v___y_2000_, lean_object* v___y_2001_, lean_object* v___y_2002_, lean_object* v___y_2003_, lean_object* v___y_2004_, lean_object* v___y_2005_, lean_object* v___y_2006_, lean_object* v___y_2007_){
_start:
{
if (lean_ptr_tag(v_n_1996_) == 0)
{
lean_object* v_cs_2009_; lean_object* v___x_2010_; lean_object* v___x_2011_; size_t v_sz_2012_; size_t v___x_2013_; lean_object* v___y_2014_; uint8_t v___y_2015_; 
v_cs_2009_ = lean_ctor_get(v_n_1996_, 0);
v___x_2010_ = lean_box(0);
v___x_2011_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2011_, 0, v___x_2010_);
lean_ctor_set(v___x_2011_, 1, v_b_1997_);
v_sz_2012_ = lean_array_size(v_cs_2009_);
v___x_2013_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__6_spec__8(v_init_1993_, v_c_1994_, v_x_1995_, v_cs_2009_, v_sz_2012_, v___x_2013_, v___x_2011_, v___y_1998_, v___y_1999_, v___y_2000_, v___y_2001_, v___y_2002_, v___y_2003_, v___y_2004_, v___y_2005_, v___y_2006_, v___y_2007_);
v___y_2014_ = _res.v0;
v___y_2015_ = _res.v1;
}
if (v___y_2015_ == 0)
{
lean_object* v_fst_2016_; 
v_fst_2016_ = lean_ctor_get(v___y_2014_, 0);
if (!lean_is_scalar(v_fst_2016_))
{
lean_object* v_val_2020_; uint8_t v_tag_2021_; 
lean_inc_ref(v_fst_2016_);
lean_dec(v___y_2014_);
v_val_2020_ = lean_ctor_get(v_fst_2016_, 0);
lean_inc(v_val_2020_);
lean_dec_ref_known(v_fst_2016_, 1);
v_tag_2021_ = 0;
struct lean_results_1 _res = {v_val_2020_, v_tag_2021_};
return _res;
}
else
{
lean_object* v_snd_2017_; lean_object* v___x_2018_; uint8_t v_tag_2019_; 
v_snd_2017_ = lean_ctor_get(v___y_2014_, 1);
lean_inc(v_snd_2017_);
lean_dec(v___y_2014_);
v___x_2018_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2018_, 0, v_snd_2017_);
v_tag_2019_ = 0;
struct lean_results_1 _res = {v___x_2018_, v_tag_2019_};
return _res;
}
}
else
{
uint8_t v_tag_2022_; 
v_tag_2022_ = 1;
struct lean_results_1 _res = {v___y_2014_, v_tag_2022_};
return _res;
}
}
else
{
lean_object* v_vs_2023_; lean_object* v___x_2024_; lean_object* v___x_2025_; size_t v_sz_2026_; size_t v___x_2027_; lean_object* v___y_2028_; uint8_t v___y_2029_; 
v_vs_2023_ = lean_ctor_get(v_n_1996_, 0);
v___x_2024_ = lean_box(0);
v___x_2025_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2025_, 0, v___x_2024_);
lean_ctor_set(v___x_2025_, 1, v_b_1997_);
v_sz_2026_ = lean_array_size(v_vs_2023_);
v___x_2027_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__6_spec__9(v_c_1994_, v_x_1995_, v_vs_2023_, v_sz_2026_, v___x_2027_, v___x_2025_, v___y_1998_, v___y_1999_, v___y_2000_, v___y_2001_, v___y_2002_, v___y_2003_, v___y_2004_, v___y_2005_, v___y_2006_, v___y_2007_);
v___y_2028_ = _res.v0;
v___y_2029_ = _res.v1;
}
if (v___y_2029_ == 0)
{
lean_object* v_fst_2030_; 
v_fst_2030_ = lean_ctor_get(v___y_2028_, 0);
if (!lean_is_scalar(v_fst_2030_))
{
lean_object* v_val_2034_; uint8_t v_tag_2035_; 
lean_inc_ref(v_fst_2030_);
lean_dec(v___y_2028_);
v_val_2034_ = lean_ctor_get(v_fst_2030_, 0);
lean_inc(v_val_2034_);
lean_dec_ref_known(v_fst_2030_, 1);
v_tag_2035_ = 0;
struct lean_results_1 _res = {v_val_2034_, v_tag_2035_};
return _res;
}
else
{
lean_object* v_snd_2031_; lean_object* v___x_2032_; uint8_t v_tag_2033_; 
v_snd_2031_ = lean_ctor_get(v___y_2028_, 1);
lean_inc(v_snd_2031_);
lean_dec(v___y_2028_);
v___x_2032_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2032_, 0, v_snd_2031_);
v_tag_2033_ = 0;
struct lean_results_1 _res = {v___x_2032_, v_tag_2033_};
return _res;
}
}
else
{
uint8_t v_tag_2036_; 
v_tag_2036_ = 1;
struct lean_results_1 _res = {v___y_2028_, v_tag_2036_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__6_spec__8(lean_object* v_init_2037_, lean_object* v_c_2038_, lean_object* v_x_2039_, lean_object* v_as_2040_, size_t v_sz_2041_, size_t v_i_2042_, lean_object* v_b_2043_, lean_object* v___y_2044_, lean_object* v___y_2045_, lean_object* v___y_2046_, lean_object* v___y_2047_, lean_object* v___y_2048_, lean_object* v___y_2049_, lean_object* v___y_2050_, lean_object* v___y_2051_, lean_object* v___y_2052_, lean_object* v___y_2053_){
_start:
{
uint8_t v___x_2055_; 
v___x_2055_ = lean_usize_dec_lt(v_i_2042_, v_sz_2041_);
if (v___x_2055_ == 0)
{
uint8_t v_tag_2056_; 
lean_dec(v_x_2039_);
lean_dec_ref(v_c_2038_);
v_tag_2056_ = 0;
struct lean_results_1 _res = {v_b_2043_, v_tag_2056_};
return _res;
}
else
{
lean_object* v_snd_2057_; lean_object* v___x_2059_; uint8_t v_isShared_2060_; uint8_t v_isSharedCheck_2079_; 
v_snd_2057_ = lean_ctor_get(v_b_2043_, 1);
v_isSharedCheck_2079_ = !lean_is_exclusive(v_b_2043_);
if (v_isSharedCheck_2079_ == 0)
{
lean_object* v_unused_2080_; 
v_unused_2080_ = lean_ctor_get(v_b_2043_, 0);
lean_dec(v_unused_2080_);
v___x_2059_ = v_b_2043_;
v_isShared_2060_ = v_isSharedCheck_2079_;
goto v_resetjp_2058_;
}
else
{
lean_inc(v_snd_2057_);
lean_dec(v_b_2043_);
v___x_2059_ = lean_box(0);
v_isShared_2060_ = v_isSharedCheck_2079_;
goto v_resetjp_2058_;
}
v_resetjp_2058_:
{
lean_object* v___x_2061_; lean_object* v_a_2062_; lean_object* v___y_2063_; uint8_t v___y_2064_; 
v___x_2061_ = lean_box(0);
v_a_2062_ = lean_array_uget_borrowed(v_as_2040_, v_i_2042_);
lean_inc(v_snd_2057_);
lean_inc(v_x_2039_);
lean_inc_ref(v_c_2038_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__6(v_init_2037_, v_c_2038_, v_x_2039_, v_a_2062_, v_snd_2057_, v___y_2044_, v___y_2045_, v___y_2046_, v___y_2047_, v___y_2048_, v___y_2049_, v___y_2050_, v___y_2051_, v___y_2052_, v___y_2053_);
v___y_2063_ = _res.v0;
v___y_2064_ = _res.v1;
}
if (v___y_2064_ == 0)
{
if (lean_obj_tag(v___y_2063_) == 0)
{
lean_object* v___x_2065_; lean_object* v___x_2067_; 
lean_dec(v_x_2039_);
lean_dec_ref(v_c_2038_);
v___x_2065_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2065_, 0, v___y_2063_);
if (v_isShared_2060_ == 0)
{
lean_ctor_set(v___x_2059_, 0, v___x_2065_);
v___x_2067_ = v___x_2059_;
goto v_reusejp_2066_;
}
else
{
lean_object* v_reuseFailAlloc_2069_; 
v_reuseFailAlloc_2069_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2069_, 0, v___x_2065_);
lean_ctor_set(v_reuseFailAlloc_2069_, 1, v_snd_2057_);
v___x_2067_ = v_reuseFailAlloc_2069_;
goto v_reusejp_2066_;
}
v_reusejp_2066_:
{
uint8_t v_tag_2068_; 
v_tag_2068_ = 0;
struct lean_results_1 _res = {v___x_2067_, v_tag_2068_};
return _res;
}
}
else
{
lean_object* v_a_2070_; lean_object* v___x_2072_; 
lean_dec(v_snd_2057_);
v_a_2070_ = lean_ctor_get(v___y_2063_, 0);
lean_inc(v_a_2070_);
lean_dec_ref_known(v___y_2063_, 1);
if (v_isShared_2060_ == 0)
{
lean_ctor_set(v___x_2059_, 1, v_a_2070_);
lean_ctor_set(v___x_2059_, 0, v___x_2061_);
v___x_2072_ = v___x_2059_;
goto v_reusejp_2071_;
}
else
{
lean_object* v_reuseFailAlloc_2077_; 
v_reuseFailAlloc_2077_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2077_, 0, v___x_2061_);
lean_ctor_set(v_reuseFailAlloc_2077_, 1, v_a_2070_);
v___x_2072_ = v_reuseFailAlloc_2077_;
goto v_reusejp_2071_;
}
v_reusejp_2071_:
{
size_t v___x_2073_; size_t v___x_2074_; 
v___x_2073_ = ((size_t)1ULL);
v___x_2074_ = lean_usize_add(v_i_2042_, v___x_2073_);
v_i_2042_ = v___x_2074_;
v_b_2043_ = v___x_2072_;
goto _start;
}
}
}
else
{
uint8_t v_tag_2078_; 
lean_del_object(v___x_2059_);
lean_dec(v_snd_2057_);
lean_dec(v_x_2039_);
lean_dec_ref(v_c_2038_);
v_tag_2078_ = 1;
struct lean_results_1 _res = {v___y_2063_, v_tag_2078_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__6_spec__8___boxed(lean_object** _args){
lean_object* v_init_2081_ = _args[0];
lean_object* v_c_2082_ = _args[1];
lean_object* v_x_2083_ = _args[2];
lean_object* v_as_2084_ = _args[3];
lean_object* v_sz_2085_ = _args[4];
lean_object* v_i_2086_ = _args[5];
lean_object* v_b_2087_ = _args[6];
lean_object* v___y_2088_ = _args[7];
lean_object* v___y_2089_ = _args[8];
lean_object* v___y_2090_ = _args[9];
lean_object* v___y_2091_ = _args[10];
lean_object* v___y_2092_ = _args[11];
lean_object* v___y_2093_ = _args[12];
lean_object* v___y_2094_ = _args[13];
lean_object* v___y_2095_ = _args[14];
lean_object* v___y_2096_ = _args[15];
lean_object* v___y_2097_ = _args[16];
lean_object* v___y_2098_ = _args[17];
_start:
{
size_t v_sz_boxed_2099_; size_t v_i_boxed_2100_; lean_object* v_res_2101_; 
v_sz_boxed_2099_ = lean_unbox_usize(v_sz_2085_);
lean_dec(v_sz_2085_);
v_i_boxed_2100_ = lean_unbox_usize(v_i_2086_);
lean_dec(v_i_2086_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__6_spec__8(v_init_2081_, v_c_2082_, v_x_2083_, v_as_2084_, v_sz_boxed_2099_, v_i_boxed_2100_, v_b_2087_, v___y_2088_, v___y_2089_, v___y_2090_, v___y_2091_, v___y_2092_, v___y_2093_, v___y_2094_, v___y_2095_, v___y_2096_, v___y_2097_);
v_res_2101_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2101_, 0, _res.v0);
}
lean_dec(v___y_2097_);
lean_dec_ref(v___y_2096_);
lean_dec(v___y_2095_);
lean_dec_ref(v___y_2094_);
lean_dec(v___y_2093_);
lean_dec_ref(v___y_2092_);
lean_dec(v___y_2091_);
lean_dec_ref(v___y_2090_);
lean_dec(v___y_2089_);
lean_dec(v___y_2088_);
lean_dec_ref(v_as_2084_);
lean_dec_ref(v_init_2081_);
return v_res_2101_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__6___boxed(lean_object* v_init_2102_, lean_object* v_c_2103_, lean_object* v_x_2104_, lean_object* v_n_2105_, lean_object* v_b_2106_, lean_object* v___y_2107_, lean_object* v___y_2108_, lean_object* v___y_2109_, lean_object* v___y_2110_, lean_object* v___y_2111_, lean_object* v___y_2112_, lean_object* v___y_2113_, lean_object* v___y_2114_, lean_object* v___y_2115_, lean_object* v___y_2116_, lean_object* v___y_2117_){
_start:
{
lean_object* v_res_2118_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__6(v_init_2102_, v_c_2103_, v_x_2104_, v_n_2105_, v_b_2106_, v___y_2107_, v___y_2108_, v___y_2109_, v___y_2110_, v___y_2111_, v___y_2112_, v___y_2113_, v___y_2114_, v___y_2115_, v___y_2116_);
v_res_2118_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2118_, 0, _res.v0);
}
lean_dec(v___y_2116_);
lean_dec_ref(v___y_2115_);
lean_dec(v___y_2114_);
lean_dec_ref(v___y_2113_);
lean_dec(v___y_2112_);
lean_dec_ref(v___y_2111_);
lean_dec(v___y_2110_);
lean_dec_ref(v___y_2109_);
lean_dec(v___y_2108_);
lean_dec(v___y_2107_);
lean_dec_ref(v_n_2105_);
lean_dec_ref(v_init_2102_);
return v_res_2118_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2(lean_object* v_c_2119_, lean_object* v_x_2120_, lean_object* v_t_2121_, lean_object* v_init_2122_, lean_object* v___y_2123_, lean_object* v___y_2124_, lean_object* v___y_2125_, lean_object* v___y_2126_, lean_object* v___y_2127_, lean_object* v___y_2128_, lean_object* v___y_2129_, lean_object* v___y_2130_, lean_object* v___y_2131_, lean_object* v___y_2132_){
_start:
{
lean_object* v_root_2134_; lean_object* v_tail_2135_; lean_object* v___y_2136_; uint8_t v___y_2137_; 
v_root_2134_ = lean_ctor_get(v_t_2121_, 0);
v_tail_2135_ = lean_ctor_get(v_t_2121_, 1);
lean_inc(v_x_2120_);
lean_inc_ref(v_c_2119_);
lean_inc_ref(v_init_2122_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__6(v_init_2122_, v_c_2119_, v_x_2120_, v_root_2134_, v_init_2122_, v___y_2123_, v___y_2124_, v___y_2125_, v___y_2126_, v___y_2127_, v___y_2128_, v___y_2129_, v___y_2130_, v___y_2131_, v___y_2132_);
v___y_2136_ = _res.v0;
v___y_2137_ = _res.v1;
}
lean_dec_ref(v_init_2122_);
if (v___y_2137_ == 0)
{
if (lean_obj_tag(v___y_2136_) == 0)
{
lean_object* v_a_2138_; uint8_t v_tag_2139_; 
lean_dec(v_x_2120_);
lean_dec_ref(v_c_2119_);
v_a_2138_ = lean_ctor_get(v___y_2136_, 0);
lean_inc(v_a_2138_);
lean_dec_ref_known(v___y_2136_, 1);
v_tag_2139_ = 0;
struct lean_results_1 _res = {v_a_2138_, v_tag_2139_};
return _res;
}
else
{
lean_object* v_a_2140_; lean_object* v___x_2141_; lean_object* v___x_2142_; size_t v_sz_2143_; size_t v___x_2144_; lean_object* v___y_2145_; uint8_t v___y_2146_; 
v_a_2140_ = lean_ctor_get(v___y_2136_, 0);
lean_inc(v_a_2140_);
lean_dec_ref_known(v___y_2136_, 1);
v___x_2141_ = lean_box(0);
v___x_2142_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2142_, 0, v___x_2141_);
lean_ctor_set(v___x_2142_, 1, v_a_2140_);
v_sz_2143_ = lean_array_size(v_tail_2135_);
v___x_2144_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7(v_c_2119_, v_x_2120_, v_tail_2135_, v_sz_2143_, v___x_2144_, v___x_2142_, v___y_2123_, v___y_2124_, v___y_2125_, v___y_2126_, v___y_2127_, v___y_2128_, v___y_2129_, v___y_2130_, v___y_2131_, v___y_2132_);
v___y_2145_ = _res.v0;
v___y_2146_ = _res.v1;
}
if (v___y_2146_ == 0)
{
lean_object* v_fst_2147_; 
v_fst_2147_ = lean_ctor_get(v___y_2145_, 0);
if (!lean_is_scalar(v_fst_2147_))
{
lean_object* v_val_2150_; uint8_t v_tag_2151_; 
lean_inc_ref(v_fst_2147_);
lean_dec(v___y_2145_);
v_val_2150_ = lean_ctor_get(v_fst_2147_, 0);
lean_inc(v_val_2150_);
lean_dec_ref_known(v_fst_2147_, 1);
v_tag_2151_ = 0;
struct lean_results_1 _res = {v_val_2150_, v_tag_2151_};
return _res;
}
else
{
lean_object* v_snd_2148_; uint8_t v_tag_2149_; 
v_snd_2148_ = lean_ctor_get(v___y_2145_, 1);
lean_inc(v_snd_2148_);
lean_dec(v___y_2145_);
v_tag_2149_ = 0;
struct lean_results_1 _res = {v_snd_2148_, v_tag_2149_};
return _res;
}
}
else
{
uint8_t v_tag_2152_; 
v_tag_2152_ = 1;
struct lean_results_1 _res = {v___y_2145_, v_tag_2152_};
return _res;
}
}
}
else
{
uint8_t v_tag_2153_; 
lean_dec(v_x_2120_);
lean_dec_ref(v_c_2119_);
v_tag_2153_ = 1;
struct lean_results_1 _res = {v___y_2136_, v_tag_2153_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2___boxed(lean_object* v_c_2154_, lean_object* v_x_2155_, lean_object* v_t_2156_, lean_object* v_init_2157_, lean_object* v___y_2158_, lean_object* v___y_2159_, lean_object* v___y_2160_, lean_object* v___y_2161_, lean_object* v___y_2162_, lean_object* v___y_2163_, lean_object* v___y_2164_, lean_object* v___y_2165_, lean_object* v___y_2166_, lean_object* v___y_2167_, lean_object* v___y_2168_){
_start:
{
lean_object* v_res_2169_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2(v_c_2154_, v_x_2155_, v_t_2156_, v_init_2157_, v___y_2158_, v___y_2159_, v___y_2160_, v___y_2161_, v___y_2162_, v___y_2163_, v___y_2164_, v___y_2165_, v___y_2166_, v___y_2167_);
v_res_2169_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2169_, 0, _res.v0);
}
lean_dec(v___y_2167_);
lean_dec_ref(v___y_2166_);
lean_dec(v___y_2165_);
lean_dec_ref(v___y_2164_);
lean_dec(v___y_2163_);
lean_dec_ref(v___y_2162_);
lean_dec(v___y_2161_);
lean_dec_ref(v___y_2160_);
lean_dec(v___y_2159_);
lean_dec(v___y_2158_);
lean_dec_ref(v_t_2156_);
return v_res_2169_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f(lean_object* v_x_2170_, lean_object* v_c_2171_, lean_object* v_a_2172_, lean_object* v_a_2173_, lean_object* v_a_2174_, lean_object* v_a_2175_, lean_object* v_a_2176_, lean_object* v_a_2177_, lean_object* v_a_2178_, lean_object* v_a_2179_, lean_object* v_a_2180_, lean_object* v_a_2181_){
_start:
{
lean_object* v___x_2183_; lean_object* v___y_2184_; uint8_t v___y_2185_; 
v___x_2183_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq___closed__0);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v_a_2172_, v_a_2180_);
v___y_2184_ = _res.v0;
v___y_2185_ = _res.v1;
}
if (v___y_2185_ == 0)
{
lean_object* v___y_2187_; lean_object* v_diseqs_2197_; lean_object* v_size_2198_; uint8_t v___x_2199_; 
v_diseqs_2197_ = lean_ctor_get(v___y_2184_, 8);
lean_inc_ref(v_diseqs_2197_);
lean_dec(v___y_2184_);
v_size_2198_ = lean_ctor_get(v_diseqs_2197_, 2);
v___x_2199_ = lean_nat_dec_lt(v_x_2170_, v_size_2198_);
if (v___x_2199_ == 0)
{
lean_object* v___x_2200_; 
lean_dec_ref(v_diseqs_2197_);
v___x_2200_ = l_outOfBounds___redArg(v___x_2183_);
v___y_2187_ = v___x_2200_;
goto v___jp_2186_;
}
else
{
lean_object* v___x_2201_; 
v___x_2201_ = l_Lean_PersistentArray_get_x21___redArg(v___x_2183_, v_diseqs_2197_, v_x_2170_);
lean_dec_ref(v_diseqs_2197_);
v___y_2187_ = v___x_2201_;
goto v___jp_2186_;
}
v___jp_2186_:
{
lean_object* v___x_2188_; lean_object* v___x_2189_; lean_object* v___y_2190_; uint8_t v___y_2191_; 
v___x_2188_ = lean_box(0);
v___x_2189_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7___closed__0));
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2(v_c_2171_, v_x_2170_, v___y_2187_, v___x_2189_, v_a_2172_, v_a_2173_, v_a_2174_, v_a_2175_, v_a_2176_, v_a_2177_, v_a_2178_, v_a_2179_, v_a_2180_, v_a_2181_);
v___y_2190_ = _res.v0;
v___y_2191_ = _res.v1;
}
lean_dec_ref(v___y_2187_);
if (v___y_2191_ == 0)
{
lean_object* v_fst_2192_; 
v_fst_2192_ = lean_ctor_get(v___y_2190_, 0);
lean_inc(v_fst_2192_);
lean_dec(v___y_2190_);
if (!lean_is_scalar(v_fst_2192_))
{
lean_object* v_val_2194_; uint8_t v_tag_2195_; 
v_val_2194_ = lean_ctor_get(v_fst_2192_, 0);
lean_inc(v_val_2194_);
lean_dec_ref_known(v_fst_2192_, 1);
v_tag_2195_ = 0;
struct lean_results_1 _res = {v_val_2194_, v_tag_2195_};
return _res;
}
else
{
uint8_t v_tag_2193_; 
v_tag_2193_ = 0;
struct lean_results_1 _res = {v___x_2188_, v_tag_2193_};
return _res;
}
}
else
{
uint8_t v_tag_2196_; 
v_tag_2196_ = 1;
struct lean_results_1 _res = {v___y_2190_, v_tag_2196_};
return _res;
}
}
}
else
{
uint8_t v_tag_2202_; 
lean_dec_ref(v_c_2171_);
lean_dec(v_x_2170_);
v_tag_2202_ = 1;
struct lean_results_1 _res = {v___y_2184_, v_tag_2202_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f___boxed(lean_object* v_x_2203_, lean_object* v_c_2204_, lean_object* v_a_2205_, lean_object* v_a_2206_, lean_object* v_a_2207_, lean_object* v_a_2208_, lean_object* v_a_2209_, lean_object* v_a_2210_, lean_object* v_a_2211_, lean_object* v_a_2212_, lean_object* v_a_2213_, lean_object* v_a_2214_, lean_object* v_a_2215_){
_start:
{
lean_object* v_res_2216_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f(v_x_2203_, v_c_2204_, v_a_2205_, v_a_2206_, v_a_2207_, v_a_2208_, v_a_2209_, v_a_2210_, v_a_2211_, v_a_2212_, v_a_2213_, v_a_2214_);
v_res_2216_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2216_, 0, _res.v0);
}
lean_dec(v_a_2214_);
lean_dec_ref(v_a_2213_);
lean_dec(v_a_2212_);
lean_dec_ref(v_a_2211_);
lean_dec(v_a_2210_);
lean_dec_ref(v_a_2209_);
lean_dec(v_a_2208_);
lean_dec_ref(v_a_2207_);
lean_dec(v_a_2206_);
lean_dec(v_a_2205_);
return v_res_2216_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7_spec__11(lean_object* v_c_2217_, lean_object* v_x_2218_, lean_object* v_as_2219_, size_t v_sz_2220_, size_t v_i_2221_, lean_object* v_b_2222_, lean_object* v___y_2223_, lean_object* v___y_2224_, lean_object* v___y_2225_, lean_object* v___y_2226_, lean_object* v___y_2227_, lean_object* v___y_2228_, lean_object* v___y_2229_, lean_object* v___y_2230_, lean_object* v___y_2231_, lean_object* v___y_2232_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7_spec__11___redArg(v_c_2217_, v_x_2218_, v_as_2219_, v_sz_2220_, v_i_2221_, v_b_2222_, v___y_2223_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7_spec__11___boxed(lean_object** _args){
lean_object* v_c_2236_ = _args[0];
lean_object* v_x_2237_ = _args[1];
lean_object* v_as_2238_ = _args[2];
lean_object* v_sz_2239_ = _args[3];
lean_object* v_i_2240_ = _args[4];
lean_object* v_b_2241_ = _args[5];
lean_object* v___y_2242_ = _args[6];
lean_object* v___y_2243_ = _args[7];
lean_object* v___y_2244_ = _args[8];
lean_object* v___y_2245_ = _args[9];
lean_object* v___y_2246_ = _args[10];
lean_object* v___y_2247_ = _args[11];
lean_object* v___y_2248_ = _args[12];
lean_object* v___y_2249_ = _args[13];
lean_object* v___y_2250_ = _args[14];
lean_object* v___y_2251_ = _args[15];
lean_object* v___y_2252_ = _args[16];
_start:
{
size_t v_sz_boxed_2253_; size_t v_i_boxed_2254_; lean_object* v_res_2255_; 
v_sz_boxed_2253_ = lean_unbox_usize(v_sz_2239_);
lean_dec(v_sz_2239_);
v_i_boxed_2254_ = lean_unbox_usize(v_i_2240_);
lean_dec(v_i_2240_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7_spec__11(v_c_2236_, v_x_2237_, v_as_2238_, v_sz_boxed_2253_, v_i_boxed_2254_, v_b_2241_, v___y_2242_, v___y_2243_, v___y_2244_, v___y_2245_, v___y_2246_, v___y_2247_, v___y_2248_, v___y_2249_, v___y_2250_, v___y_2251_);
v_res_2255_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2255_, 0, _res.v0);
}
lean_dec(v___y_2251_);
lean_dec_ref(v___y_2250_);
lean_dec(v___y_2249_);
lean_dec_ref(v___y_2248_);
lean_dec(v___y_2247_);
lean_dec_ref(v___y_2246_);
lean_dec(v___y_2245_);
lean_dec_ref(v___y_2244_);
lean_dec(v___y_2243_);
lean_dec(v___y_2242_);
lean_dec_ref(v_as_2238_);
return v_res_2255_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__6_spec__9_spec__10(lean_object* v_c_2256_, lean_object* v_x_2257_, lean_object* v_as_2258_, size_t v_sz_2259_, size_t v_i_2260_, lean_object* v_b_2261_, lean_object* v___y_2262_, lean_object* v___y_2263_, lean_object* v___y_2264_, lean_object* v___y_2265_, lean_object* v___y_2266_, lean_object* v___y_2267_, lean_object* v___y_2268_, lean_object* v___y_2269_, lean_object* v___y_2270_, lean_object* v___y_2271_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__6_spec__9_spec__10___redArg(v_c_2256_, v_x_2257_, v_as_2258_, v_sz_2259_, v_i_2260_, v_b_2261_, v___y_2262_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__6_spec__9_spec__10___boxed(lean_object** _args){
lean_object* v_c_2275_ = _args[0];
lean_object* v_x_2276_ = _args[1];
lean_object* v_as_2277_ = _args[2];
lean_object* v_sz_2278_ = _args[3];
lean_object* v_i_2279_ = _args[4];
lean_object* v_b_2280_ = _args[5];
lean_object* v___y_2281_ = _args[6];
lean_object* v___y_2282_ = _args[7];
lean_object* v___y_2283_ = _args[8];
lean_object* v___y_2284_ = _args[9];
lean_object* v___y_2285_ = _args[10];
lean_object* v___y_2286_ = _args[11];
lean_object* v___y_2287_ = _args[12];
lean_object* v___y_2288_ = _args[13];
lean_object* v___y_2289_ = _args[14];
lean_object* v___y_2290_ = _args[15];
lean_object* v___y_2291_ = _args[16];
_start:
{
size_t v_sz_boxed_2292_; size_t v_i_boxed_2293_; lean_object* v_res_2294_; 
v_sz_boxed_2292_ = lean_unbox_usize(v_sz_2278_);
lean_dec(v_sz_2278_);
v_i_boxed_2293_ = lean_unbox_usize(v_i_2279_);
lean_dec(v_i_2279_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__6_spec__9_spec__10(v_c_2275_, v_x_2276_, v_as_2277_, v_sz_boxed_2292_, v_i_boxed_2293_, v_b_2280_, v___y_2281_, v___y_2282_, v___y_2283_, v___y_2284_, v___y_2285_, v___y_2286_, v___y_2287_, v___y_2288_, v___y_2289_, v___y_2290_);
v_res_2294_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2294_, 0, _res.v0);
}
lean_dec(v___y_2290_);
lean_dec_ref(v___y_2289_);
lean_dec(v___y_2288_);
lean_dec_ref(v___y_2287_);
lean_dec(v___y_2286_);
lean_dec_ref(v___y_2285_);
lean_dec(v___y_2284_);
lean_dec_ref(v___y_2283_);
lean_dec(v___y_2282_);
lean_dec(v___y_2281_);
lean_dec_ref(v_as_2277_);
return v_res_2294_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_spec__0___redArg(lean_object* v_v_2295_, lean_object* v_a_2296_, lean_object* v___y_2297_, lean_object* v___y_2298_, lean_object* v___y_2299_, lean_object* v___y_2300_, lean_object* v___y_2301_, lean_object* v___y_2302_, lean_object* v___y_2303_, lean_object* v___y_2304_, lean_object* v___y_2305_, lean_object* v___y_2306_){
_start:
{
lean_object* v_snd_2308_; lean_object* v___x_2310_; uint8_t v_isShared_2311_; uint8_t v_isSharedCheck_2327_; 
v_snd_2308_ = lean_ctor_get(v_a_2296_, 1);
v_isSharedCheck_2327_ = !lean_is_exclusive(v_a_2296_);
if (v_isSharedCheck_2327_ == 0)
{
lean_object* v_unused_2328_; 
v_unused_2328_ = lean_ctor_get(v_a_2296_, 0);
lean_dec(v_unused_2328_);
v___x_2310_ = v_a_2296_;
v_isShared_2311_ = v_isSharedCheck_2327_;
goto v_resetjp_2309_;
}
else
{
lean_inc(v_snd_2308_);
lean_dec(v_a_2296_);
v___x_2310_ = lean_box(0);
v_isShared_2311_ = v_isSharedCheck_2327_;
goto v_resetjp_2309_;
}
v_resetjp_2309_:
{
lean_object* v___x_2312_; lean_object* v___y_2313_; uint8_t v___y_2314_; 
v___x_2312_ = lean_box(0);
lean_inc(v_snd_2308_);
lean_inc(v_v_2295_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f(v_v_2295_, v_snd_2308_, v___y_2297_, v___y_2298_, v___y_2299_, v___y_2300_, v___y_2301_, v___y_2302_, v___y_2303_, v___y_2304_, v___y_2305_, v___y_2306_);
v___y_2313_ = _res.v0;
v___y_2314_ = _res.v1;
}
if (v___y_2314_ == 0)
{
if (lean_obj_tag(v___y_2313_) == 1)
{
lean_object* v_val_2315_; lean_object* v___x_2317_; 
lean_dec(v_snd_2308_);
v_val_2315_ = lean_ctor_get(v___y_2313_, 0);
lean_inc(v_val_2315_);
lean_dec_ref_known(v___y_2313_, 1);
if (v_isShared_2311_ == 0)
{
lean_ctor_set(v___x_2310_, 1, v_val_2315_);
lean_ctor_set(v___x_2310_, 0, v___x_2312_);
v___x_2317_ = v___x_2310_;
goto v_reusejp_2316_;
}
else
{
lean_object* v_reuseFailAlloc_2320_; 
v_reuseFailAlloc_2320_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2320_, 0, v___x_2312_);
lean_ctor_set(v_reuseFailAlloc_2320_, 1, v_val_2315_);
v___x_2317_ = v_reuseFailAlloc_2320_;
goto v_reusejp_2316_;
}
v_reusejp_2316_:
{
v_a_2296_ = v___x_2317_;
goto _start;
}
}
else
{
lean_object* v___x_2321_; lean_object* v___x_2323_; 
lean_dec(v___y_2313_);
lean_dec(v_v_2295_);
lean_inc(v_snd_2308_);
v___x_2321_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2321_, 0, v_snd_2308_);
if (v_isShared_2311_ == 0)
{
lean_ctor_set(v___x_2310_, 0, v___x_2321_);
v___x_2323_ = v___x_2310_;
goto v_reusejp_2322_;
}
else
{
lean_object* v_reuseFailAlloc_2325_; 
v_reuseFailAlloc_2325_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2325_, 0, v___x_2321_);
lean_ctor_set(v_reuseFailAlloc_2325_, 1, v_snd_2308_);
v___x_2323_ = v_reuseFailAlloc_2325_;
goto v_reusejp_2322_;
}
v_reusejp_2322_:
{
uint8_t v_tag_2324_; 
v_tag_2324_ = 0;
struct lean_results_1 _res = {v___x_2323_, v_tag_2324_};
return _res;
}
}
}
else
{
uint8_t v_tag_2326_; 
lean_del_object(v___x_2310_);
lean_dec(v_snd_2308_);
lean_dec(v_v_2295_);
v_tag_2326_ = 1;
struct lean_results_1 _res = {v___y_2313_, v_tag_2326_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_spec__0___redArg___boxed(lean_object* v_v_2329_, lean_object* v_a_2330_, lean_object* v___y_2331_, lean_object* v___y_2332_, lean_object* v___y_2333_, lean_object* v___y_2334_, lean_object* v___y_2335_, lean_object* v___y_2336_, lean_object* v___y_2337_, lean_object* v___y_2338_, lean_object* v___y_2339_, lean_object* v___y_2340_, lean_object* v___y_2341_){
_start:
{
lean_object* v_res_2342_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_spec__0___redArg(v_v_2329_, v_a_2330_, v___y_2331_, v___y_2332_, v___y_2333_, v___y_2334_, v___y_2335_, v___y_2336_, v___y_2337_, v___y_2338_, v___y_2339_, v___y_2340_);
v_res_2342_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2342_, 0, _res.v0);
}
lean_dec(v___y_2340_);
lean_dec_ref(v___y_2339_);
lean_dec(v___y_2338_);
lean_dec_ref(v___y_2337_);
lean_dec(v___y_2336_);
lean_dec_ref(v___y_2335_);
lean_dec(v___y_2334_);
lean_dec_ref(v___y_2333_);
lean_dec(v___y_2332_);
lean_dec(v___y_2331_);
return v_res_2342_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq(lean_object* v_c_2343_, lean_object* v_a_2344_, lean_object* v_a_2345_, lean_object* v_a_2346_, lean_object* v_a_2347_, lean_object* v_a_2348_, lean_object* v_a_2349_, lean_object* v_a_2350_, lean_object* v_a_2351_, lean_object* v_a_2352_, lean_object* v_a_2353_){
_start:
{
lean_object* v_p_2355_; 
v_p_2355_ = lean_ctor_get(v_c_2343_, 0);
if (lean_ptr_tag(v_p_2355_) == 1)
{
lean_object* v_v_2356_; lean_object* v___x_2357_; lean_object* v___x_2358_; lean_object* v___y_2359_; uint8_t v___y_2360_; 
v_v_2356_ = lean_ctor_get(v_p_2355_, 1);
lean_inc(v_v_2356_);
v___x_2357_ = lean_box(0);
v___x_2358_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2358_, 0, v___x_2357_);
lean_ctor_set(v___x_2358_, 1, v_c_2343_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_spec__0___redArg(v_v_2356_, v___x_2358_, v_a_2344_, v_a_2345_, v_a_2346_, v_a_2347_, v_a_2348_, v_a_2349_, v_a_2350_, v_a_2351_, v_a_2352_, v_a_2353_);
v___y_2359_ = _res.v0;
v___y_2360_ = _res.v1;
}
if (v___y_2360_ == 0)
{
lean_object* v_fst_2361_; 
v_fst_2361_ = lean_ctor_get(v___y_2359_, 0);
if (!lean_is_scalar(v_fst_2361_))
{
lean_object* v_val_2364_; uint8_t v_tag_2365_; 
lean_inc_ref(v_fst_2361_);
lean_dec(v___y_2359_);
v_val_2364_ = lean_ctor_get(v_fst_2361_, 0);
lean_inc(v_val_2364_);
lean_dec_ref_known(v_fst_2361_, 1);
v_tag_2365_ = 0;
struct lean_results_1 _res = {v_val_2364_, v_tag_2365_};
return _res;
}
else
{
lean_object* v_snd_2362_; uint8_t v_tag_2363_; 
v_snd_2362_ = lean_ctor_get(v___y_2359_, 1);
lean_inc(v_snd_2362_);
lean_dec(v___y_2359_);
v_tag_2363_ = 0;
struct lean_results_1 _res = {v_snd_2362_, v_tag_2363_};
return _res;
}
}
else
{
uint8_t v_tag_2366_; 
v_tag_2366_ = 1;
struct lean_results_1 _res = {v___y_2359_, v_tag_2366_};
return _res;
}
}
else
{
return l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_throwUnexpected___redArg(v_c_2343_, v_a_2344_, v_a_2350_, v_a_2351_, v_a_2352_, v_a_2353_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq___boxed(lean_object* v_c_2369_, lean_object* v_a_2370_, lean_object* v_a_2371_, lean_object* v_a_2372_, lean_object* v_a_2373_, lean_object* v_a_2374_, lean_object* v_a_2375_, lean_object* v_a_2376_, lean_object* v_a_2377_, lean_object* v_a_2378_, lean_object* v_a_2379_, lean_object* v_a_2380_){
_start:
{
lean_object* v_res_2381_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq(v_c_2369_, v_a_2370_, v_a_2371_, v_a_2372_, v_a_2373_, v_a_2374_, v_a_2375_, v_a_2376_, v_a_2377_, v_a_2378_, v_a_2379_);
v_res_2381_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2381_, 0, _res.v0);
}
lean_dec(v_a_2379_);
lean_dec_ref(v_a_2378_);
lean_dec(v_a_2377_);
lean_dec_ref(v_a_2376_);
lean_dec(v_a_2375_);
lean_dec_ref(v_a_2374_);
lean_dec(v_a_2373_);
lean_dec_ref(v_a_2372_);
lean_dec(v_a_2371_);
lean_dec(v_a_2370_);
return v_res_2381_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_spec__0(lean_object* v_v_2382_, lean_object* v_inst_2383_, lean_object* v_a_2384_, lean_object* v___y_2385_, lean_object* v___y_2386_, lean_object* v___y_2387_, lean_object* v___y_2388_, lean_object* v___y_2389_, lean_object* v___y_2390_, lean_object* v___y_2391_, lean_object* v___y_2392_, lean_object* v___y_2393_, lean_object* v___y_2394_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_spec__0___redArg(v_v_2382_, v_a_2384_, v___y_2385_, v___y_2386_, v___y_2387_, v___y_2388_, v___y_2389_, v___y_2390_, v___y_2391_, v___y_2392_, v___y_2393_, v___y_2394_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_spec__0___boxed(lean_object* v_v_2398_, lean_object* v_inst_2399_, lean_object* v_a_2400_, lean_object* v___y_2401_, lean_object* v___y_2402_, lean_object* v___y_2403_, lean_object* v___y_2404_, lean_object* v___y_2405_, lean_object* v___y_2406_, lean_object* v___y_2407_, lean_object* v___y_2408_, lean_object* v___y_2409_, lean_object* v___y_2410_, lean_object* v___y_2411_){
_start:
{
lean_object* v_res_2412_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_spec__0(v_v_2398_, v_inst_2399_, v_a_2400_, v___y_2401_, v___y_2402_, v___y_2403_, v___y_2404_, v___y_2405_, v___y_2406_, v___y_2407_, v___y_2408_, v___y_2409_, v___y_2410_);
v_res_2412_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2412_, 0, _res.v0);
}
lean_dec(v___y_2410_);
lean_dec_ref(v___y_2409_);
lean_dec(v___y_2408_);
lean_dec_ref(v___y_2407_);
lean_dec(v___y_2406_);
lean_dec_ref(v___y_2405_);
lean_dec(v___y_2404_);
lean_dec_ref(v___y_2403_);
lean_dec(v___y_2402_);
lean_dec(v___y_2401_);
return v_res_2412_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl_spec__0_spec__0(lean_object* v_a_2413_, lean_object* v_x_2414_, size_t v_x_2415_, size_t v_x_2416_){
_start:
{
if (lean_ptr_tag(v_x_2414_) == 0)
{
lean_object* v_cs_2417_; size_t v_j_2418_; lean_object* v___x_2419_; lean_object* v___x_2420_; uint8_t v___x_2421_; 
v_cs_2417_ = lean_ctor_get(v_x_2414_, 0);
v_j_2418_ = lean_usize_shift_right(v_x_2415_, v_x_2416_);
v___x_2419_ = lean_usize_to_nat(v_j_2418_);
v___x_2420_ = lean_array_get_size(v_cs_2417_);
v___x_2421_ = lean_nat_dec_lt(v___x_2419_, v___x_2420_);
if (v___x_2421_ == 0)
{
lean_dec(v___x_2419_);
lean_dec_ref(v_a_2413_);
return v_x_2414_;
}
else
{
lean_object* v___x_2423_; uint8_t v_isShared_2424_; uint8_t v_isSharedCheck_2440_; 
lean_inc_ref(v_cs_2417_);
v_isSharedCheck_2440_ = !lean_is_exclusive(v_x_2414_);
if (v_isSharedCheck_2440_ == 0)
{
lean_object* v_unused_2441_; 
v_unused_2441_ = lean_ctor_get(v_x_2414_, 0);
lean_dec(v_unused_2441_);
v___x_2423_ = v_x_2414_;
v_isShared_2424_ = v_isSharedCheck_2440_;
goto v_resetjp_2422_;
}
else
{
lean_dec(v_x_2414_);
v___x_2423_ = lean_box(0);
v_isShared_2424_ = v_isSharedCheck_2440_;
goto v_resetjp_2422_;
}
v_resetjp_2422_:
{
size_t v___x_2425_; size_t v___x_2426_; size_t v___x_2427_; size_t v_i_2428_; size_t v___x_2429_; size_t v_shift_2430_; lean_object* v_xs_2431_; lean_object* v_v_2432_; lean_object* v___x_2433_; lean_object* v_xs_x27_2434_; lean_object* v___x_2435_; lean_object* v___x_2436_; lean_object* v___x_2438_; 
v___x_2425_ = ((size_t)1ULL);
v___x_2426_ = lean_usize_shift_left(v___x_2425_, v_x_2416_);
v___x_2427_ = lean_usize_sub(v___x_2426_, v___x_2425_);
v_i_2428_ = lean_usize_land(v_x_2415_, v___x_2427_);
v___x_2429_ = ((size_t)5ULL);
v_shift_2430_ = lean_usize_sub(v_x_2416_, v___x_2429_);
v_xs_2431_ = lean_ensure_exclusive_array(v_cs_2417_);
v_v_2432_ = lean_array_fget_borrowed(v_xs_2431_, v___x_2419_);
v___x_2433_ = lean_box(0);
v_xs_x27_2434_ = lean_array_fset_exclusive_no_dec(v_xs_2431_, v___x_2419_, v___x_2433_);
v___x_2435_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl_spec__0_spec__0(v_a_2413_, v_v_2432_, v_i_2428_, v_shift_2430_);
v___x_2436_ = lean_array_fset(v_xs_x27_2434_, v___x_2419_, v___x_2435_);
lean_dec(v___x_2419_);
if (v_isShared_2424_ == 0)
{
lean_ctor_set(v___x_2423_, 0, v___x_2436_);
v___x_2438_ = v___x_2423_;
goto v_reusejp_2437_;
}
else
{
lean_object* v_reuseFailAlloc_2439_; 
v_reuseFailAlloc_2439_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2439_, 0, v___x_2436_);
v___x_2438_ = v_reuseFailAlloc_2439_;
goto v_reusejp_2437_;
}
v_reusejp_2437_:
{
return v___x_2438_;
}
}
}
}
else
{
lean_object* v_vs_2442_; lean_object* v___x_2443_; lean_object* v___x_2444_; uint8_t v___x_2445_; 
v_vs_2442_ = lean_ctor_get(v_x_2414_, 0);
v___x_2443_ = lean_usize_to_nat(v_x_2415_);
v___x_2444_ = lean_array_get_size(v_vs_2442_);
v___x_2445_ = lean_nat_dec_lt(v___x_2443_, v___x_2444_);
if (v___x_2445_ == 0)
{
lean_dec(v___x_2443_);
lean_dec_ref(v_a_2413_);
return v_x_2414_;
}
else
{
lean_object* v___x_2447_; uint8_t v_isShared_2448_; uint8_t v_isSharedCheck_2458_; 
lean_inc_ref(v_vs_2442_);
v_isSharedCheck_2458_ = !lean_is_exclusive(v_x_2414_);
if (v_isSharedCheck_2458_ == 0)
{
lean_object* v_unused_2459_; 
v_unused_2459_ = lean_ctor_get(v_x_2414_, 0);
lean_dec(v_unused_2459_);
v___x_2447_ = v_x_2414_;
v_isShared_2448_ = v_isSharedCheck_2458_;
goto v_resetjp_2446_;
}
else
{
lean_dec(v_x_2414_);
v___x_2447_ = lean_box(0);
v_isShared_2448_ = v_isSharedCheck_2458_;
goto v_resetjp_2446_;
}
v_resetjp_2446_:
{
lean_object* v_xs_2449_; lean_object* v_v_2450_; lean_object* v___x_2451_; lean_object* v_xs_x27_2452_; lean_object* v___x_2453_; lean_object* v___x_2454_; lean_object* v___x_2456_; 
v_xs_2449_ = lean_ensure_exclusive_array(v_vs_2442_);
v_v_2450_ = lean_array_fget_borrowed(v_xs_2449_, v___x_2443_);
v___x_2451_ = lean_box(0);
v_xs_x27_2452_ = lean_array_fset_exclusive_no_dec(v_xs_2449_, v___x_2443_, v___x_2451_);
v___x_2453_ = l_Lean_PersistentArray_push___redArg(v_v_2450_, v_a_2413_);
v___x_2454_ = lean_array_fset(v_xs_x27_2452_, v___x_2443_, v___x_2453_);
lean_dec(v___x_2443_);
if (v_isShared_2448_ == 0)
{
lean_ctor_set(v___x_2447_, 0, v___x_2454_);
v___x_2456_ = v___x_2447_;
goto v_reusejp_2455_;
}
else
{
lean_object* v_reuseFailAlloc_2457_; 
v_reuseFailAlloc_2457_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2457_, 0, v___x_2454_);
v___x_2456_ = v_reuseFailAlloc_2457_;
goto v_reusejp_2455_;
}
v_reusejp_2455_:
{
return v___x_2456_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl_spec__0_spec__0___boxed(lean_object* v_a_2460_, lean_object* v_x_2461_, lean_object* v_x_2462_, lean_object* v_x_2463_){
_start:
{
size_t v_x_63730__boxed_2464_; size_t v_x_63731__boxed_2465_; lean_object* v_res_2466_; 
v_x_63730__boxed_2464_ = lean_unbox_usize(v_x_2462_);
lean_dec(v_x_2462_);
v_x_63731__boxed_2465_ = lean_unbox_usize(v_x_2463_);
lean_dec(v_x_2463_);
v_res_2466_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl_spec__0_spec__0(v_a_2460_, v_x_2461_, v_x_63730__boxed_2464_, v_x_63731__boxed_2465_);
return v_res_2466_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl_spec__0(lean_object* v_a_2467_, lean_object* v_t_2468_, lean_object* v_i_2469_){
_start:
{
lean_object* v_root_2470_; lean_object* v_tail_2471_; lean_object* v_size_2472_; size_t v_shift_2473_; lean_object* v_tailOff_2474_; lean_object* v___x_2476_; uint8_t v_isShared_2477_; uint8_t v_isSharedCheck_2499_; 
v_root_2470_ = lean_ctor_get(v_t_2468_, 0);
v_tail_2471_ = lean_ctor_get(v_t_2468_, 1);
v_size_2472_ = lean_ctor_get(v_t_2468_, 2);
v_shift_2473_ = lean_ctor_get_usize(v_t_2468_, 4);
v_tailOff_2474_ = lean_ctor_get(v_t_2468_, 3);
v_isSharedCheck_2499_ = !lean_is_exclusive(v_t_2468_);
if (v_isSharedCheck_2499_ == 0)
{
v___x_2476_ = v_t_2468_;
v_isShared_2477_ = v_isSharedCheck_2499_;
goto v_resetjp_2475_;
}
else
{
lean_inc(v_tailOff_2474_);
lean_inc(v_size_2472_);
lean_inc(v_tail_2471_);
lean_inc(v_root_2470_);
lean_dec(v_t_2468_);
v___x_2476_ = lean_box(0);
v_isShared_2477_ = v_isSharedCheck_2499_;
goto v_resetjp_2475_;
}
v_resetjp_2475_:
{
uint8_t v___x_2478_; 
v___x_2478_ = lean_nat_dec_le(v_tailOff_2474_, v_i_2469_);
if (v___x_2478_ == 0)
{
size_t v___x_2479_; lean_object* v___x_2480_; lean_object* v___x_2482_; 
v___x_2479_ = lean_usize_of_nat(v_i_2469_);
v___x_2480_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl_spec__0_spec__0(v_a_2467_, v_root_2470_, v___x_2479_, v_shift_2473_);
if (v_isShared_2477_ == 0)
{
lean_ctor_set(v___x_2476_, 0, v___x_2480_);
v___x_2482_ = v___x_2476_;
goto v_reusejp_2481_;
}
else
{
lean_object* v_reuseFailAlloc_2483_; 
v_reuseFailAlloc_2483_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_2483_, 0, v___x_2480_);
lean_ctor_set(v_reuseFailAlloc_2483_, 1, v_tail_2471_);
lean_ctor_set(v_reuseFailAlloc_2483_, 2, v_size_2472_);
lean_ctor_set(v_reuseFailAlloc_2483_, 3, v_tailOff_2474_);
lean_ctor_set_usize(v_reuseFailAlloc_2483_, 4, v_shift_2473_);
v___x_2482_ = v_reuseFailAlloc_2483_;
goto v_reusejp_2481_;
}
v_reusejp_2481_:
{
return v___x_2482_;
}
}
else
{
lean_object* v___x_2484_; lean_object* v___x_2485_; uint8_t v___x_2486_; 
v___x_2484_ = lean_nat_sub(v_i_2469_, v_tailOff_2474_);
v___x_2485_ = lean_array_get_size(v_tail_2471_);
v___x_2486_ = lean_nat_dec_lt(v___x_2484_, v___x_2485_);
if (v___x_2486_ == 0)
{
lean_object* v___x_2488_; 
lean_dec(v___x_2484_);
lean_dec_ref(v_a_2467_);
if (v_isShared_2477_ == 0)
{
v___x_2488_ = v___x_2476_;
goto v_reusejp_2487_;
}
else
{
lean_object* v_reuseFailAlloc_2489_; 
v_reuseFailAlloc_2489_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_2489_, 0, v_root_2470_);
lean_ctor_set(v_reuseFailAlloc_2489_, 1, v_tail_2471_);
lean_ctor_set(v_reuseFailAlloc_2489_, 2, v_size_2472_);
lean_ctor_set(v_reuseFailAlloc_2489_, 3, v_tailOff_2474_);
lean_ctor_set_usize(v_reuseFailAlloc_2489_, 4, v_shift_2473_);
v___x_2488_ = v_reuseFailAlloc_2489_;
goto v_reusejp_2487_;
}
v_reusejp_2487_:
{
return v___x_2488_;
}
}
else
{
lean_object* v_xs_2490_; lean_object* v_v_2491_; lean_object* v___x_2492_; lean_object* v_xs_x27_2493_; lean_object* v___x_2494_; lean_object* v___x_2495_; lean_object* v___x_2497_; 
v_xs_2490_ = lean_ensure_exclusive_array(v_tail_2471_);
v_v_2491_ = lean_array_fget_borrowed(v_xs_2490_, v___x_2484_);
v___x_2492_ = lean_box(0);
v_xs_x27_2493_ = lean_array_fset_exclusive_no_dec(v_xs_2490_, v___x_2484_, v___x_2492_);
v___x_2494_ = l_Lean_PersistentArray_push___redArg(v_v_2491_, v_a_2467_);
v___x_2495_ = lean_array_fset(v_xs_x27_2493_, v___x_2484_, v___x_2494_);
lean_dec(v___x_2484_);
if (v_isShared_2477_ == 0)
{
lean_ctor_set(v___x_2476_, 1, v___x_2495_);
v___x_2497_ = v___x_2476_;
goto v_reusejp_2496_;
}
else
{
lean_object* v_reuseFailAlloc_2498_; 
v_reuseFailAlloc_2498_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_2498_, 0, v_root_2470_);
lean_ctor_set(v_reuseFailAlloc_2498_, 1, v___x_2495_);
lean_ctor_set(v_reuseFailAlloc_2498_, 2, v_size_2472_);
lean_ctor_set(v_reuseFailAlloc_2498_, 3, v_tailOff_2474_);
lean_ctor_set_usize(v_reuseFailAlloc_2498_, 4, v_shift_2473_);
v___x_2497_ = v_reuseFailAlloc_2498_;
goto v_reusejp_2496_;
}
v_reusejp_2496_:
{
return v___x_2497_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl_spec__0___boxed(lean_object* v_a_2500_, lean_object* v_t_2501_, lean_object* v_i_2502_){
_start:
{
lean_object* v_res_2503_; 
v_res_2503_ = l_Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl_spec__0(v_a_2500_, v_t_2501_, v_i_2502_);
lean_dec(v_i_2502_);
return v_res_2503_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___lam__0(lean_object* v_a_2504_, lean_object* v_v_2505_, lean_object* v_s_2506_){
_start:
{
lean_object* v_vars_2507_; lean_object* v_varMap_2508_; lean_object* v_varsHistory_2509_; lean_object* v_natToIntMap_2510_; lean_object* v_natDef_2511_; lean_object* v_dvds_2512_; lean_object* v_lowers_2513_; lean_object* v_uppers_2514_; lean_object* v_diseqs_2515_; lean_object* v_elimEqs_2516_; lean_object* v_active_2517_; lean_object* v_elimStack_2518_; lean_object* v_occurs_2519_; lean_object* v_assignment_2520_; lean_object* v_nextCnstrId_2521_; uint8_t v_caseSplits_2522_; lean_object* v_steps_2523_; lean_object* v_penalties_2524_; lean_object* v_numReorderRequests_2525_; lean_object* v_conflict_x3f_2526_; lean_object* v_diseqSplits_2527_; lean_object* v_divMod_2528_; uint8_t v_usedCommRing_2529_; lean_object* v_nonlinearOccs_2530_; lean_object* v___x_2532_; uint8_t v_isShared_2533_; uint8_t v_isSharedCheck_2538_; 
v_vars_2507_ = lean_ctor_get(v_s_2506_, 0);
v_varMap_2508_ = lean_ctor_get(v_s_2506_, 1);
v_varsHistory_2509_ = lean_ctor_get(v_s_2506_, 2);
v_natToIntMap_2510_ = lean_ctor_get(v_s_2506_, 3);
v_natDef_2511_ = lean_ctor_get(v_s_2506_, 4);
v_dvds_2512_ = lean_ctor_get(v_s_2506_, 5);
v_lowers_2513_ = lean_ctor_get(v_s_2506_, 6);
v_uppers_2514_ = lean_ctor_get(v_s_2506_, 7);
v_diseqs_2515_ = lean_ctor_get(v_s_2506_, 8);
v_elimEqs_2516_ = lean_ctor_get(v_s_2506_, 9);
v_active_2517_ = lean_ctor_get(v_s_2506_, 10);
v_elimStack_2518_ = lean_ctor_get(v_s_2506_, 11);
v_occurs_2519_ = lean_ctor_get(v_s_2506_, 12);
v_assignment_2520_ = lean_ctor_get(v_s_2506_, 13);
v_nextCnstrId_2521_ = lean_ctor_get(v_s_2506_, 14);
v_caseSplits_2522_ = lean_ctor_get_uint8(v_s_2506_, sizeof(void*)*22);
v_steps_2523_ = lean_ctor_get(v_s_2506_, 15);
v_penalties_2524_ = lean_ctor_get(v_s_2506_, 16);
v_numReorderRequests_2525_ = lean_ctor_get(v_s_2506_, 17);
v_conflict_x3f_2526_ = lean_ctor_get(v_s_2506_, 18);
v_diseqSplits_2527_ = lean_ctor_get(v_s_2506_, 19);
v_divMod_2528_ = lean_ctor_get(v_s_2506_, 20);
v_usedCommRing_2529_ = lean_ctor_get_uint8(v_s_2506_, sizeof(void*)*22 + 1);
v_nonlinearOccs_2530_ = lean_ctor_get(v_s_2506_, 21);
v_isSharedCheck_2538_ = !lean_is_exclusive(v_s_2506_);
if (v_isSharedCheck_2538_ == 0)
{
v___x_2532_ = v_s_2506_;
v_isShared_2533_ = v_isSharedCheck_2538_;
goto v_resetjp_2531_;
}
else
{
lean_inc(v_nonlinearOccs_2530_);
lean_inc(v_divMod_2528_);
lean_inc(v_diseqSplits_2527_);
lean_inc(v_conflict_x3f_2526_);
lean_inc(v_numReorderRequests_2525_);
lean_inc(v_penalties_2524_);
lean_inc(v_steps_2523_);
lean_inc(v_nextCnstrId_2521_);
lean_inc(v_assignment_2520_);
lean_inc(v_occurs_2519_);
lean_inc(v_elimStack_2518_);
lean_inc(v_active_2517_);
lean_inc(v_elimEqs_2516_);
lean_inc(v_diseqs_2515_);
lean_inc(v_uppers_2514_);
lean_inc(v_lowers_2513_);
lean_inc(v_dvds_2512_);
lean_inc(v_natDef_2511_);
lean_inc(v_natToIntMap_2510_);
lean_inc(v_varsHistory_2509_);
lean_inc(v_varMap_2508_);
lean_inc(v_vars_2507_);
lean_dec(v_s_2506_);
v___x_2532_ = lean_box(0);
v_isShared_2533_ = v_isSharedCheck_2538_;
goto v_resetjp_2531_;
}
v_resetjp_2531_:
{
lean_object* v___x_2534_; lean_object* v___x_2536_; 
v___x_2534_ = l_Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl_spec__0(v_a_2504_, v_lowers_2513_, v_v_2505_);
if (v_isShared_2533_ == 0)
{
lean_ctor_set(v___x_2532_, 6, v___x_2534_);
v___x_2536_ = v___x_2532_;
goto v_reusejp_2535_;
}
else
{
lean_object* v_reuseFailAlloc_2537_; 
v_reuseFailAlloc_2537_ = lean_alloc_ctor(0, 22, 2);
lean_ctor_set(v_reuseFailAlloc_2537_, 0, v_vars_2507_);
lean_ctor_set(v_reuseFailAlloc_2537_, 1, v_varMap_2508_);
lean_ctor_set(v_reuseFailAlloc_2537_, 2, v_varsHistory_2509_);
lean_ctor_set(v_reuseFailAlloc_2537_, 3, v_natToIntMap_2510_);
lean_ctor_set(v_reuseFailAlloc_2537_, 4, v_natDef_2511_);
lean_ctor_set(v_reuseFailAlloc_2537_, 5, v_dvds_2512_);
lean_ctor_set(v_reuseFailAlloc_2537_, 6, v___x_2534_);
lean_ctor_set(v_reuseFailAlloc_2537_, 7, v_uppers_2514_);
lean_ctor_set(v_reuseFailAlloc_2537_, 8, v_diseqs_2515_);
lean_ctor_set(v_reuseFailAlloc_2537_, 9, v_elimEqs_2516_);
lean_ctor_set(v_reuseFailAlloc_2537_, 10, v_active_2517_);
lean_ctor_set(v_reuseFailAlloc_2537_, 11, v_elimStack_2518_);
lean_ctor_set(v_reuseFailAlloc_2537_, 12, v_occurs_2519_);
lean_ctor_set(v_reuseFailAlloc_2537_, 13, v_assignment_2520_);
lean_ctor_set(v_reuseFailAlloc_2537_, 14, v_nextCnstrId_2521_);
lean_ctor_set(v_reuseFailAlloc_2537_, 15, v_steps_2523_);
lean_ctor_set(v_reuseFailAlloc_2537_, 16, v_penalties_2524_);
lean_ctor_set(v_reuseFailAlloc_2537_, 17, v_numReorderRequests_2525_);
lean_ctor_set(v_reuseFailAlloc_2537_, 18, v_conflict_x3f_2526_);
lean_ctor_set(v_reuseFailAlloc_2537_, 19, v_diseqSplits_2527_);
lean_ctor_set(v_reuseFailAlloc_2537_, 20, v_divMod_2528_);
lean_ctor_set(v_reuseFailAlloc_2537_, 21, v_nonlinearOccs_2530_);
lean_ctor_set_uint8(v_reuseFailAlloc_2537_, sizeof(void*)*22, v_caseSplits_2522_);
lean_ctor_set_uint8(v_reuseFailAlloc_2537_, sizeof(void*)*22 + 1, v_usedCommRing_2529_);
v___x_2536_ = v_reuseFailAlloc_2537_;
goto v_reusejp_2535_;
}
v_reusejp_2535_:
{
return v___x_2536_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___lam__0___boxed(lean_object* v_a_2539_, lean_object* v_v_2540_, lean_object* v_s_2541_){
_start:
{
lean_object* v_res_2542_; 
v_res_2542_ = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___lam__0(v_a_2539_, v_v_2540_, v_s_2541_);
lean_dec(v_v_2540_);
return v_res_2542_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___lam__1(lean_object* v_a_2543_, lean_object* v_v_2544_, lean_object* v_s_2545_){
_start:
{
lean_object* v_vars_2546_; lean_object* v_varMap_2547_; lean_object* v_varsHistory_2548_; lean_object* v_natToIntMap_2549_; lean_object* v_natDef_2550_; lean_object* v_dvds_2551_; lean_object* v_lowers_2552_; lean_object* v_uppers_2553_; lean_object* v_diseqs_2554_; lean_object* v_elimEqs_2555_; lean_object* v_active_2556_; lean_object* v_elimStack_2557_; lean_object* v_occurs_2558_; lean_object* v_assignment_2559_; lean_object* v_nextCnstrId_2560_; uint8_t v_caseSplits_2561_; lean_object* v_steps_2562_; lean_object* v_penalties_2563_; lean_object* v_numReorderRequests_2564_; lean_object* v_conflict_x3f_2565_; lean_object* v_diseqSplits_2566_; lean_object* v_divMod_2567_; uint8_t v_usedCommRing_2568_; lean_object* v_nonlinearOccs_2569_; lean_object* v___x_2571_; uint8_t v_isShared_2572_; uint8_t v_isSharedCheck_2577_; 
v_vars_2546_ = lean_ctor_get(v_s_2545_, 0);
v_varMap_2547_ = lean_ctor_get(v_s_2545_, 1);
v_varsHistory_2548_ = lean_ctor_get(v_s_2545_, 2);
v_natToIntMap_2549_ = lean_ctor_get(v_s_2545_, 3);
v_natDef_2550_ = lean_ctor_get(v_s_2545_, 4);
v_dvds_2551_ = lean_ctor_get(v_s_2545_, 5);
v_lowers_2552_ = lean_ctor_get(v_s_2545_, 6);
v_uppers_2553_ = lean_ctor_get(v_s_2545_, 7);
v_diseqs_2554_ = lean_ctor_get(v_s_2545_, 8);
v_elimEqs_2555_ = lean_ctor_get(v_s_2545_, 9);
v_active_2556_ = lean_ctor_get(v_s_2545_, 10);
v_elimStack_2557_ = lean_ctor_get(v_s_2545_, 11);
v_occurs_2558_ = lean_ctor_get(v_s_2545_, 12);
v_assignment_2559_ = lean_ctor_get(v_s_2545_, 13);
v_nextCnstrId_2560_ = lean_ctor_get(v_s_2545_, 14);
v_caseSplits_2561_ = lean_ctor_get_uint8(v_s_2545_, sizeof(void*)*22);
v_steps_2562_ = lean_ctor_get(v_s_2545_, 15);
v_penalties_2563_ = lean_ctor_get(v_s_2545_, 16);
v_numReorderRequests_2564_ = lean_ctor_get(v_s_2545_, 17);
v_conflict_x3f_2565_ = lean_ctor_get(v_s_2545_, 18);
v_diseqSplits_2566_ = lean_ctor_get(v_s_2545_, 19);
v_divMod_2567_ = lean_ctor_get(v_s_2545_, 20);
v_usedCommRing_2568_ = lean_ctor_get_uint8(v_s_2545_, sizeof(void*)*22 + 1);
v_nonlinearOccs_2569_ = lean_ctor_get(v_s_2545_, 21);
v_isSharedCheck_2577_ = !lean_is_exclusive(v_s_2545_);
if (v_isSharedCheck_2577_ == 0)
{
v___x_2571_ = v_s_2545_;
v_isShared_2572_ = v_isSharedCheck_2577_;
goto v_resetjp_2570_;
}
else
{
lean_inc(v_nonlinearOccs_2569_);
lean_inc(v_divMod_2567_);
lean_inc(v_diseqSplits_2566_);
lean_inc(v_conflict_x3f_2565_);
lean_inc(v_numReorderRequests_2564_);
lean_inc(v_penalties_2563_);
lean_inc(v_steps_2562_);
lean_inc(v_nextCnstrId_2560_);
lean_inc(v_assignment_2559_);
lean_inc(v_occurs_2558_);
lean_inc(v_elimStack_2557_);
lean_inc(v_active_2556_);
lean_inc(v_elimEqs_2555_);
lean_inc(v_diseqs_2554_);
lean_inc(v_uppers_2553_);
lean_inc(v_lowers_2552_);
lean_inc(v_dvds_2551_);
lean_inc(v_natDef_2550_);
lean_inc(v_natToIntMap_2549_);
lean_inc(v_varsHistory_2548_);
lean_inc(v_varMap_2547_);
lean_inc(v_vars_2546_);
lean_dec(v_s_2545_);
v___x_2571_ = lean_box(0);
v_isShared_2572_ = v_isSharedCheck_2577_;
goto v_resetjp_2570_;
}
v_resetjp_2570_:
{
lean_object* v___x_2573_; lean_object* v___x_2575_; 
v___x_2573_ = l_Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl_spec__0(v_a_2543_, v_uppers_2553_, v_v_2544_);
if (v_isShared_2572_ == 0)
{
lean_ctor_set(v___x_2571_, 7, v___x_2573_);
v___x_2575_ = v___x_2571_;
goto v_reusejp_2574_;
}
else
{
lean_object* v_reuseFailAlloc_2576_; 
v_reuseFailAlloc_2576_ = lean_alloc_ctor(0, 22, 2);
lean_ctor_set(v_reuseFailAlloc_2576_, 0, v_vars_2546_);
lean_ctor_set(v_reuseFailAlloc_2576_, 1, v_varMap_2547_);
lean_ctor_set(v_reuseFailAlloc_2576_, 2, v_varsHistory_2548_);
lean_ctor_set(v_reuseFailAlloc_2576_, 3, v_natToIntMap_2549_);
lean_ctor_set(v_reuseFailAlloc_2576_, 4, v_natDef_2550_);
lean_ctor_set(v_reuseFailAlloc_2576_, 5, v_dvds_2551_);
lean_ctor_set(v_reuseFailAlloc_2576_, 6, v_lowers_2552_);
lean_ctor_set(v_reuseFailAlloc_2576_, 7, v___x_2573_);
lean_ctor_set(v_reuseFailAlloc_2576_, 8, v_diseqs_2554_);
lean_ctor_set(v_reuseFailAlloc_2576_, 9, v_elimEqs_2555_);
lean_ctor_set(v_reuseFailAlloc_2576_, 10, v_active_2556_);
lean_ctor_set(v_reuseFailAlloc_2576_, 11, v_elimStack_2557_);
lean_ctor_set(v_reuseFailAlloc_2576_, 12, v_occurs_2558_);
lean_ctor_set(v_reuseFailAlloc_2576_, 13, v_assignment_2559_);
lean_ctor_set(v_reuseFailAlloc_2576_, 14, v_nextCnstrId_2560_);
lean_ctor_set(v_reuseFailAlloc_2576_, 15, v_steps_2562_);
lean_ctor_set(v_reuseFailAlloc_2576_, 16, v_penalties_2563_);
lean_ctor_set(v_reuseFailAlloc_2576_, 17, v_numReorderRequests_2564_);
lean_ctor_set(v_reuseFailAlloc_2576_, 18, v_conflict_x3f_2565_);
lean_ctor_set(v_reuseFailAlloc_2576_, 19, v_diseqSplits_2566_);
lean_ctor_set(v_reuseFailAlloc_2576_, 20, v_divMod_2567_);
lean_ctor_set(v_reuseFailAlloc_2576_, 21, v_nonlinearOccs_2569_);
lean_ctor_set_uint8(v_reuseFailAlloc_2576_, sizeof(void*)*22, v_caseSplits_2561_);
lean_ctor_set_uint8(v_reuseFailAlloc_2576_, sizeof(void*)*22 + 1, v_usedCommRing_2568_);
v___x_2575_ = v_reuseFailAlloc_2576_;
goto v_reusejp_2574_;
}
v_reusejp_2574_:
{
return v___x_2575_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___lam__1___boxed(lean_object* v_a_2578_, lean_object* v_v_2579_, lean_object* v_s_2580_){
_start:
{
lean_object* v_res_2581_; 
v_res_2581_ = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___lam__1(v_a_2578_, v_v_2579_, v_s_2580_);
lean_dec(v_v_2579_);
return v_res_2581_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__3(void){
_start:
{
lean_object* v___x_2589_; lean_object* v___x_2590_; lean_object* v___x_2591_; 
v___x_2589_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__2));
v___x_2590_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__5));
v___x_2591_ = l_Lean_Name_append(v___x_2590_, v___x_2589_);
return v___x_2591_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__6(void){
_start:
{
lean_object* v___x_2598_; lean_object* v___x_2599_; lean_object* v___x_2600_; 
v___x_2598_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__5));
v___x_2599_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__5));
v___x_2600_ = l_Lean_Name_append(v___x_2599_, v___x_2598_);
return v___x_2600_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__9(void){
_start:
{
lean_object* v___x_2607_; lean_object* v___x_2608_; lean_object* v___x_2609_; 
v___x_2607_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__8));
v___x_2608_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__5));
v___x_2609_ = l_Lean_Name_append(v___x_2608_, v___x_2607_);
return v___x_2609_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__11(void){
_start:
{
lean_object* v___x_2614_; lean_object* v___x_2615_; lean_object* v___x_2616_; 
v___x_2614_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__10));
v___x_2615_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__5));
v___x_2616_ = l_Lean_Name_append(v___x_2615_, v___x_2614_);
return v___x_2616_;
}
}
LEAN_EXPORT lean_object* lean_grind_cutsat_assert_le(lean_object* v_c_2617_, lean_object* v_a_2618_, lean_object* v_a_2619_, lean_object* v_a_2620_, lean_object* v_a_2621_, lean_object* v_a_2622_, lean_object* v_a_2623_, lean_object* v_a_2624_, lean_object* v_a_2625_, lean_object* v_a_2626_, lean_object* v_a_2627_){
_start:
{
lean_object* v___y_2633_; lean_object* v___y_2634_; lean_object* v___y_2635_; lean_object* v___y_2636_; lean_object* v___y_2647_; lean_object* v___y_2648_; lean_object* v___y_2649_; lean_object* v___y_2650_; lean_object* v___y_2651_; lean_object* v___y_2652_; lean_object* v___y_2653_; lean_object* v___y_2654_; lean_object* v___y_2655_; lean_object* v___y_2656_; lean_object* v___y_2666_; lean_object* v___y_2667_; lean_object* v___y_2668_; lean_object* v___y_2669_; lean_object* v___y_2670_; lean_object* v___y_2671_; lean_object* v___y_2672_; lean_object* v___y_2673_; lean_object* v___y_2674_; lean_object* v___y_2675_; lean_object* v___y_2676_; lean_object* v___y_2688_; uint8_t v___y_2689_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_inconsistent___redArg(v_a_2618_, v_a_2626_);
v___y_2688_ = _res.v0;
v___y_2689_ = _res.v1;
}
if (v___y_2689_ == 0)
{
uint8_t v___x_2690_; 
v___x_2690_ = lean_unbox(v___y_2688_);
lean_dec(v___y_2688_);
if (v___x_2690_ == 0)
{
lean_object* v_toCold_2691_; lean_object* v_options_2692_; lean_object* v_inheritedTraceOptions_2693_; uint8_t v_hasTrace_2694_; lean_object* v___y_2696_; lean_object* v___y_2697_; lean_object* v___y_2698_; lean_object* v___y_2699_; lean_object* v___y_2700_; lean_object* v___y_2701_; lean_object* v___y_2702_; lean_object* v___y_2703_; lean_object* v___y_2704_; lean_object* v___y_2705_; 
v_toCold_2691_ = lean_ctor_get(v_a_2626_, 0);
v_options_2692_ = lean_ctor_get(v_toCold_2691_, 2);
v_inheritedTraceOptions_2693_ = lean_ctor_get(v_toCold_2691_, 11);
v_hasTrace_2694_ = lean_ctor_get_uint8(v_options_2692_, sizeof(void*)*1);
if (v_hasTrace_2694_ == 0)
{
v___y_2696_ = v_a_2618_;
v___y_2697_ = v_a_2619_;
v___y_2698_ = v_a_2620_;
v___y_2699_ = v_a_2621_;
v___y_2700_ = v_a_2622_;
v___y_2701_ = v_a_2623_;
v___y_2702_ = v_a_2624_;
v___y_2703_ = v_a_2625_;
v___y_2704_ = v_a_2626_;
v___y_2705_ = v_a_2627_;
goto v___jp_2695_;
}
else
{
lean_object* v___x_2763_; lean_object* v___x_2764_; uint8_t v___x_2765_; 
v___x_2763_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__10));
v___x_2764_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__11, &l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__11_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__11);
v___x_2765_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2693_, v_options_2692_, v___x_2764_);
if (v___x_2765_ == 0)
{
v___y_2696_ = v_a_2618_;
v___y_2697_ = v_a_2619_;
v___y_2698_ = v_a_2620_;
v___y_2699_ = v_a_2621_;
v___y_2700_ = v_a_2622_;
v___y_2701_ = v_a_2623_;
v___y_2702_ = v_a_2624_;
v___y_2703_ = v_a_2625_;
v___y_2704_ = v_a_2626_;
v___y_2705_ = v_a_2627_;
goto v___jp_2695_;
}
else
{
lean_object* v___y_2766_; uint8_t v___y_2767_; 
lean_inc_ref(v_c_2617_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_pp___redArg(v_c_2617_, v_a_2618_, v_a_2626_);
v___y_2766_ = _res.v0;
v___y_2767_ = _res.v1;
}
if (v___y_2767_ == 0)
{
lean_object* v___x_2768_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq_spec__0___redArg(v___x_2763_, v___y_2766_, v_a_2624_, v_a_2625_, v_a_2626_, v_a_2627_);
v___x_2768_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2768_, 0, _res.v0);
}
if (lean_ptr_tag(v___x_2768_) == 0)
{
lean_dec_ref_known(v___x_2768_, 1);
v___y_2696_ = v_a_2618_;
v___y_2697_ = v_a_2619_;
v___y_2698_ = v_a_2620_;
v___y_2699_ = v_a_2621_;
v___y_2700_ = v_a_2622_;
v___y_2701_ = v_a_2623_;
v___y_2702_ = v_a_2624_;
v___y_2703_ = v_a_2625_;
v___y_2704_ = v_a_2626_;
v___y_2705_ = v_a_2627_;
goto v___jp_2695_;
}
else
{
lean_dec_ref(v_c_2617_);
return v___x_2768_;
}
}
else
{
lean_object* v___x_2769_; 
lean_dec_ref(v_c_2617_);
v___x_2769_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2769_, 0, v___y_2766_);
return v___x_2769_;
}
}
}
v___jp_2695_:
{
lean_object* v___x_2706_; lean_object* v___y_2707_; uint8_t v___y_2708_; 
v___x_2706_ = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_norm(v_c_2617_);
lean_inc_ref(v___y_2704_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applySubsts(v___x_2706_, v___y_2696_, v___y_2697_, v___y_2698_, v___y_2699_, v___y_2700_, v___y_2701_, v___y_2702_, v___y_2703_, v___y_2704_, v___y_2705_);
v___y_2707_ = _res.v0;
v___y_2708_ = _res.v1;
}
if (v___y_2708_ == 0)
{
lean_object* v_p_2709_; uint8_t v___x_2710_; 
v_p_2709_ = lean_ctor_get(v___y_2707_, 0);
v___x_2710_ = l_Int_Internal_Linear_Poly_isUnsatLe(v_p_2709_);
if (v___x_2710_ == 0)
{
uint8_t v___x_2711_; 
v___x_2711_ = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_isTrivial(v___y_2707_);
if (v___x_2711_ == 0)
{
if (lean_ptr_tag(v_p_2709_) == 1)
{
lean_object* v_k_2712_; lean_object* v_v_2713_; lean_object* v___y_2714_; uint8_t v___y_2715_; 
v_k_2712_ = lean_ctor_get(v_p_2709_, 0);
lean_inc(v_k_2712_);
v_v_2713_ = lean_ctor_get(v_p_2709_, 1);
lean_inc(v_v_2713_);
lean_inc(v___y_2707_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_findEq(v___y_2707_, v___y_2696_, v___y_2697_, v___y_2698_, v___y_2699_, v___y_2700_, v___y_2701_, v___y_2702_, v___y_2703_, v___y_2704_, v___y_2705_);
v___y_2714_ = _res.v0;
v___y_2715_ = _res.v1;
}
if (v___y_2715_ == 0)
{
uint8_t v___x_2716_; 
v___x_2716_ = lean_unbox(v___y_2714_);
lean_dec(v___y_2714_);
if (v___x_2716_ == 0)
{
lean_object* v___y_2717_; uint8_t v___y_2718_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq(v___y_2707_, v___y_2696_, v___y_2697_, v___y_2698_, v___y_2699_, v___y_2700_, v___y_2701_, v___y_2702_, v___y_2703_, v___y_2704_, v___y_2705_);
v___y_2717_ = _res.v0;
v___y_2718_ = _res.v1;
}
if (v___y_2718_ == 0)
{
lean_object* v___y_2719_; uint8_t v___y_2720_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_markStored___redArg(v___y_2717_, v___y_2696_);
v___y_2719_ = _res.v0;
v___y_2720_ = _res.v1;
}
if (v___y_2720_ == 0)
{
lean_object* v_toCold_2721_; lean_object* v_options_2722_; lean_object* v_inheritedTraceOptions_2723_; uint8_t v_hasTrace_2724_; lean_object* v___f_2725_; lean_object* v___f_2726_; 
v_toCold_2721_ = lean_ctor_get(v___y_2704_, 0);
v_options_2722_ = lean_ctor_get(v_toCold_2721_, 2);
v_inheritedTraceOptions_2723_ = lean_ctor_get(v_toCold_2721_, 11);
v_hasTrace_2724_ = lean_ctor_get_uint8(v_options_2722_, sizeof(void*)*1);
lean_inc_n(v_v_2713_, 2);
lean_inc_n(v___y_2719_, 2);
v___f_2725_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___lam__0___boxed), 3, 2);
lean_closure_set(v___f_2725_, 0, v___y_2719_);
lean_closure_set(v___f_2725_, 1, v_v_2713_);
v___f_2726_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___lam__1___boxed), 3, 2);
lean_closure_set(v___f_2726_, 0, v___y_2719_);
lean_closure_set(v___f_2726_, 1, v_v_2713_);
if (v_hasTrace_2724_ == 0)
{
v___y_2647_ = v_v_2713_;
v___y_2648_ = v___f_2725_;
v___y_2649_ = v_k_2712_;
v___y_2650_ = v___y_2719_;
v___y_2651_ = v___f_2726_;
v___y_2652_ = v___y_2696_;
v___y_2653_ = v___y_2702_;
v___y_2654_ = v___y_2703_;
v___y_2655_ = v___y_2704_;
v___y_2656_ = v___y_2705_;
goto v___jp_2646_;
}
else
{
lean_object* v___x_2727_; lean_object* v___x_2728_; uint8_t v___x_2729_; 
v___x_2727_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__2));
v___x_2728_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__3, &l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__3_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__3);
v___x_2729_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2723_, v_options_2722_, v___x_2728_);
if (v___x_2729_ == 0)
{
v___y_2647_ = v_v_2713_;
v___y_2648_ = v___f_2725_;
v___y_2649_ = v_k_2712_;
v___y_2650_ = v___y_2719_;
v___y_2651_ = v___f_2726_;
v___y_2652_ = v___y_2696_;
v___y_2653_ = v___y_2702_;
v___y_2654_ = v___y_2703_;
v___y_2655_ = v___y_2704_;
v___y_2656_ = v___y_2705_;
goto v___jp_2646_;
}
else
{
lean_object* v___y_2730_; uint8_t v___y_2731_; 
lean_inc(v___y_2719_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_pp___redArg(v___y_2719_, v___y_2696_, v___y_2704_);
v___y_2730_ = _res.v0;
v___y_2731_ = _res.v1;
}
if (v___y_2731_ == 0)
{
lean_object* v___x_2732_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq_spec__0___redArg(v___x_2727_, v___y_2730_, v___y_2702_, v___y_2703_, v___y_2704_, v___y_2705_);
v___x_2732_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2732_, 0, _res.v0);
}
if (lean_ptr_tag(v___x_2732_) == 0)
{
lean_dec_ref_known(v___x_2732_, 1);
v___y_2647_ = v_v_2713_;
v___y_2648_ = v___f_2725_;
v___y_2649_ = v_k_2712_;
v___y_2650_ = v___y_2719_;
v___y_2651_ = v___f_2726_;
v___y_2652_ = v___y_2696_;
v___y_2653_ = v___y_2702_;
v___y_2654_ = v___y_2703_;
v___y_2655_ = v___y_2704_;
v___y_2656_ = v___y_2705_;
goto v___jp_2646_;
}
else
{
lean_dec_ref(v___f_2726_);
lean_dec_ref(v___f_2725_);
lean_dec(v___y_2719_);
lean_dec(v_v_2713_);
lean_dec(v_k_2712_);
return v___x_2732_;
}
}
else
{
lean_object* v___x_2733_; 
lean_dec_ref(v___f_2726_);
lean_dec_ref(v___f_2725_);
lean_dec(v___y_2719_);
lean_dec(v_v_2713_);
lean_dec(v_k_2712_);
v___x_2733_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2733_, 0, v___y_2730_);
return v___x_2733_;
}
}
}
}
else
{
lean_object* v___x_2734_; 
lean_dec(v_v_2713_);
lean_dec(v_k_2712_);
v___x_2734_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2734_, 0, v___y_2719_);
return v___x_2734_;
}
}
else
{
lean_object* v___x_2735_; 
lean_dec(v_v_2713_);
lean_dec(v_k_2712_);
v___x_2735_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2735_, 0, v___y_2717_);
return v___x_2735_;
}
}
else
{
lean_object* v___x_2736_; lean_object* v___x_2737_; 
lean_dec(v_v_2713_);
lean_dec(v_k_2712_);
lean_dec(v___y_2707_);
v___x_2736_ = lean_box(0);
v___x_2737_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2737_, 0, v___x_2736_);
return v___x_2737_;
}
}
else
{
lean_object* v___x_2738_; 
lean_dec(v_v_2713_);
lean_dec(v_k_2712_);
lean_dec(v___y_2707_);
v___x_2738_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2738_, 0, v___y_2714_);
return v___x_2738_;
}
}
else
{
lean_object* v___x_2739_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_throwUnexpected___redArg(v___y_2707_, v___y_2696_, v___y_2702_, v___y_2703_, v___y_2704_, v___y_2705_);
v___x_2739_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2739_, 0, _res.v0);
}
return v___x_2739_;
}
}
else
{
lean_object* v_toCold_2740_; lean_object* v_options_2741_; uint8_t v_hasTrace_2742_; 
v_toCold_2740_ = lean_ctor_get(v___y_2704_, 0);
v_options_2741_ = lean_ctor_get(v_toCold_2740_, 2);
v_hasTrace_2742_ = lean_ctor_get_uint8(v_options_2741_, sizeof(void*)*1);
if (v_hasTrace_2742_ == 0)
{
lean_dec(v___y_2707_);
goto v___jp_2629_;
}
else
{
lean_object* v_inheritedTraceOptions_2743_; lean_object* v___x_2744_; lean_object* v___x_2745_; uint8_t v___x_2746_; 
v_inheritedTraceOptions_2743_ = lean_ctor_get(v_toCold_2740_, 11);
v___x_2744_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__5));
v___x_2745_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__6, &l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__6_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__6);
v___x_2746_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2743_, v_options_2741_, v___x_2745_);
if (v___x_2746_ == 0)
{
lean_dec(v___y_2707_);
goto v___jp_2629_;
}
else
{
lean_object* v___y_2747_; uint8_t v___y_2748_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_pp___redArg(v___y_2707_, v___y_2696_, v___y_2704_);
v___y_2747_ = _res.v0;
v___y_2748_ = _res.v1;
}
if (v___y_2748_ == 0)
{
lean_object* v___x_2749_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq_spec__0___redArg(v___x_2744_, v___y_2747_, v___y_2702_, v___y_2703_, v___y_2704_, v___y_2705_);
v___x_2749_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2749_, 0, _res.v0);
}
if (lean_ptr_tag(v___x_2749_) == 0)
{
lean_dec_ref_known(v___x_2749_, 1);
goto v___jp_2629_;
}
else
{
return v___x_2749_;
}
}
else
{
lean_object* v___x_2750_; 
v___x_2750_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2750_, 0, v___y_2747_);
return v___x_2750_;
}
}
}
}
}
else
{
lean_object* v_toCold_2751_; lean_object* v_options_2752_; uint8_t v_hasTrace_2753_; 
v_toCold_2751_ = lean_ctor_get(v___y_2704_, 0);
v_options_2752_ = lean_ctor_get(v_toCold_2751_, 2);
v_hasTrace_2753_ = lean_ctor_get_uint8(v_options_2752_, sizeof(void*)*1);
if (v_hasTrace_2753_ == 0)
{
v___y_2666_ = v___y_2707_;
v___y_2667_ = v___y_2696_;
v___y_2668_ = v___y_2697_;
v___y_2669_ = v___y_2698_;
v___y_2670_ = v___y_2699_;
v___y_2671_ = v___y_2700_;
v___y_2672_ = v___y_2701_;
v___y_2673_ = v___y_2702_;
v___y_2674_ = v___y_2703_;
v___y_2675_ = v___y_2704_;
v___y_2676_ = v___y_2705_;
goto v___jp_2665_;
}
else
{
lean_object* v_inheritedTraceOptions_2754_; lean_object* v___x_2755_; lean_object* v___x_2756_; uint8_t v___x_2757_; 
v_inheritedTraceOptions_2754_ = lean_ctor_get(v_toCold_2751_, 11);
v___x_2755_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__8));
v___x_2756_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__9, &l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__9_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___closed__9);
v___x_2757_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2754_, v_options_2752_, v___x_2756_);
if (v___x_2757_ == 0)
{
v___y_2666_ = v___y_2707_;
v___y_2667_ = v___y_2696_;
v___y_2668_ = v___y_2697_;
v___y_2669_ = v___y_2698_;
v___y_2670_ = v___y_2699_;
v___y_2671_ = v___y_2700_;
v___y_2672_ = v___y_2701_;
v___y_2673_ = v___y_2702_;
v___y_2674_ = v___y_2703_;
v___y_2675_ = v___y_2704_;
v___y_2676_ = v___y_2705_;
goto v___jp_2665_;
}
else
{
lean_object* v___y_2758_; uint8_t v___y_2759_; 
lean_inc(v___y_2707_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_pp___redArg(v___y_2707_, v___y_2696_, v___y_2704_);
v___y_2758_ = _res.v0;
v___y_2759_ = _res.v1;
}
if (v___y_2759_ == 0)
{
lean_object* v___x_2760_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq_spec__0___redArg(v___x_2755_, v___y_2758_, v___y_2702_, v___y_2703_, v___y_2704_, v___y_2705_);
v___x_2760_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2760_, 0, _res.v0);
}
if (lean_ptr_tag(v___x_2760_) == 0)
{
lean_dec_ref_known(v___x_2760_, 1);
v___y_2666_ = v___y_2707_;
v___y_2667_ = v___y_2696_;
v___y_2668_ = v___y_2697_;
v___y_2669_ = v___y_2698_;
v___y_2670_ = v___y_2699_;
v___y_2671_ = v___y_2700_;
v___y_2672_ = v___y_2701_;
v___y_2673_ = v___y_2702_;
v___y_2674_ = v___y_2703_;
v___y_2675_ = v___y_2704_;
v___y_2676_ = v___y_2705_;
goto v___jp_2665_;
}
else
{
lean_dec(v___y_2707_);
return v___x_2760_;
}
}
else
{
lean_object* v___x_2761_; 
lean_dec(v___y_2707_);
v___x_2761_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2761_, 0, v___y_2758_);
return v___x_2761_;
}
}
}
}
}
else
{
lean_object* v___x_2762_; 
v___x_2762_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2762_, 0, v___y_2707_);
return v___x_2762_;
}
}
}
else
{
lean_object* v___x_2770_; lean_object* v___x_2771_; 
lean_dec_ref(v_c_2617_);
v___x_2770_ = lean_box(0);
v___x_2771_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2771_, 0, v___x_2770_);
return v___x_2771_;
}
}
else
{
lean_object* v___x_2772_; 
lean_dec_ref(v_c_2617_);
v___x_2772_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2772_, 0, v___y_2688_);
return v___x_2772_;
}
v___jp_2629_:
{
lean_object* v___x_2630_; lean_object* v___x_2631_; 
v___x_2630_ = lean_box(0);
v___x_2631_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2631_, 0, v___x_2630_);
return v___x_2631_;
}
v___jp_2632_:
{
lean_object* v___y_2637_; uint8_t v___y_2638_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_satisfied___redArg(v___y_2634_, v___y_2635_, v___y_2636_);
v___y_2637_ = _res.v0;
v___y_2638_ = _res.v1;
}
if (v___y_2638_ == 0)
{
uint8_t v___x_2639_; uint8_t v___x_2640_; uint8_t v___x_2641_; 
v___x_2639_ = 0;
v___x_2640_ = lean_unbox(v___y_2637_);
lean_dec(v___y_2637_);
v___x_2641_ = l_Lean_instBEqLBool_beq(v___x_2640_, v___x_2639_);
if (v___x_2641_ == 0)
{
lean_object* v___x_2642_; lean_object* v___x_2643_; 
lean_dec(v___y_2633_);
v___x_2642_ = lean_box(0);
v___x_2643_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2643_, 0, v___x_2642_);
return v___x_2643_;
}
else
{
lean_object* v___x_2644_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_resetAssignmentFrom___redArg(v___y_2633_, v___y_2635_);
v___x_2644_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2644_, 0, _res.v0);
}
return v___x_2644_;
}
}
else
{
lean_object* v___x_2645_; 
lean_dec(v___y_2633_);
v___x_2645_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2645_, 0, v___y_2637_);
return v___x_2645_;
}
}
v___jp_2646_:
{
lean_object* v_p_2657_; lean_object* v___x_2658_; 
v_p_2657_ = lean_ctor_get(v___y_2650_, 0);
lean_inc_ref(v_p_2657_);
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_updateOccs___redArg(v_p_2657_, v___y_2652_, v___y_2653_, v___y_2654_, v___y_2655_, v___y_2656_);
v___x_2658_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2658_, 0, _res.v0);
}
if (lean_ptr_tag(v___x_2658_) == 0)
{
lean_object* v___x_2659_; uint8_t v___x_2660_; 
lean_dec_ref_known(v___x_2658_, 1);
v___x_2659_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__9, &l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__9_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__9);
v___x_2660_ = lean_int_dec_lt(v___y_2649_, v___x_2659_);
lean_dec(v___y_2649_);
if (v___x_2660_ == 0)
{
lean_object* v___x_2661_; lean_object* v___x_2662_; 
lean_dec_ref(v___y_2648_);
v___x_2661_ = l_Lean_Meta_Grind_Arith_Cutsat_cutsatExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_2661_, v___y_2651_, v___y_2652_);
v___x_2662_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2662_, 0, _res.v0);
}
if (lean_ptr_tag(v___x_2662_) == 0)
{
lean_dec_ref_known(v___x_2662_, 1);
v___y_2633_ = v___y_2647_;
v___y_2634_ = v___y_2650_;
v___y_2635_ = v___y_2652_;
v___y_2636_ = v___y_2655_;
goto v___jp_2632_;
}
else
{
lean_dec_ref(v___y_2650_);
lean_dec(v___y_2647_);
return v___x_2662_;
}
}
else
{
lean_object* v___x_2663_; lean_object* v___x_2664_; 
lean_dec_ref(v___y_2651_);
v___x_2663_ = l_Lean_Meta_Grind_Arith_Cutsat_cutsatExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_2663_, v___y_2648_, v___y_2652_);
v___x_2664_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2664_, 0, _res.v0);
}
if (lean_ptr_tag(v___x_2664_) == 0)
{
lean_dec_ref_known(v___x_2664_, 1);
v___y_2633_ = v___y_2647_;
v___y_2634_ = v___y_2650_;
v___y_2635_ = v___y_2652_;
v___y_2636_ = v___y_2655_;
goto v___jp_2632_;
}
else
{
lean_dec_ref(v___y_2650_);
lean_dec(v___y_2647_);
return v___x_2664_;
}
}
}
else
{
lean_dec_ref(v___y_2651_);
lean_dec_ref(v___y_2650_);
lean_dec(v___y_2649_);
lean_dec_ref(v___y_2648_);
lean_dec(v___y_2647_);
return v___x_2658_;
}
}
v___jp_2665_:
{
lean_object* v___x_2677_; lean_object* v___x_2678_; 
v___x_2677_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2677_, 0, v___y_2666_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_setInconsistent(v___x_2677_, v___y_2667_, v___y_2668_, v___y_2669_, v___y_2670_, v___y_2671_, v___y_2672_, v___y_2673_, v___y_2674_, v___y_2675_, v___y_2676_);
v___x_2678_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2678_, 0, _res.v0);
}
if (lean_ptr_tag(v___x_2678_) == 0)
{
lean_object* v___x_2680_; uint8_t v_isShared_2681_; uint8_t v_isSharedCheck_2686_; 
v_isSharedCheck_2686_ = !lean_is_exclusive(v___x_2678_);
if (v_isSharedCheck_2686_ == 0)
{
lean_object* v_unused_2687_; 
v_unused_2687_ = lean_ctor_get(v___x_2678_, 0);
lean_dec(v_unused_2687_);
v___x_2680_ = v___x_2678_;
v_isShared_2681_ = v_isSharedCheck_2686_;
goto v_resetjp_2679_;
}
else
{
lean_dec(v___x_2678_);
v___x_2680_ = lean_box(0);
v_isShared_2681_ = v_isSharedCheck_2686_;
goto v_resetjp_2679_;
}
v_resetjp_2679_:
{
lean_object* v___x_2682_; lean_object* v___x_2684_; 
v___x_2682_ = lean_box(0);
if (v_isShared_2681_ == 0)
{
lean_ctor_set(v___x_2680_, 0, v___x_2682_);
v___x_2684_ = v___x_2680_;
goto v_reusejp_2683_;
}
else
{
lean_object* v_reuseFailAlloc_2685_; 
v_reuseFailAlloc_2685_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2685_, 0, v___x_2682_);
v___x_2684_ = v_reuseFailAlloc_2685_;
goto v_reusejp_2683_;
}
v_reusejp_2683_:
{
return v___x_2684_;
}
}
}
else
{
return v___x_2678_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertImpl___boxed(lean_object* v_c_2773_, lean_object* v_a_2774_, lean_object* v_a_2775_, lean_object* v_a_2776_, lean_object* v_a_2777_, lean_object* v_a_2778_, lean_object* v_a_2779_, lean_object* v_a_2780_, lean_object* v_a_2781_, lean_object* v_a_2782_, lean_object* v_a_2783_, lean_object* v_a_2784_){
_start:
{
lean_object* v_res_2785_; 
v_res_2785_ = lean_grind_cutsat_assert_le(v_c_2773_, v_a_2774_, v_a_2775_, v_a_2776_, v_a_2777_, v_a_2778_, v_a_2779_, v_a_2780_, v_a_2781_, v_a_2782_, v_a_2783_);
lean_dec(v_a_2783_);
lean_dec_ref(v_a_2782_);
lean_dec(v_a_2781_);
lean_dec_ref(v_a_2780_);
lean_dec(v_a_2779_);
lean_dec_ref(v_a_2778_);
lean_dec(v_a_2777_);
lean_dec_ref(v_a_2776_);
lean_dec(v_a_2775_);
lean_dec(v_a_2774_);
return v_res_2785_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertCore(lean_object* v_c_2786_, lean_object* v_a_2787_, lean_object* v_a_2788_, lean_object* v_a_2789_, lean_object* v_a_2790_, lean_object* v_a_2791_, lean_object* v_a_2792_, lean_object* v_a_2793_, lean_object* v_a_2794_, lean_object* v_a_2795_, lean_object* v_a_2796_){
_start:
{
lean_object* v_p_2798_; lean_object* v___y_2799_; uint8_t v___y_2800_; 
v_p_2798_ = lean_ctor_get(v_c_2786_, 0);
lean_inc_ref(v_p_2798_);
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_normCommRing_x3f(v_p_2798_, v_a_2787_, v_a_2788_, v_a_2789_, v_a_2790_, v_a_2791_, v_a_2792_, v_a_2793_, v_a_2794_, v_a_2795_, v_a_2796_);
v___y_2799_ = _res.v0;
v___y_2800_ = _res.v1;
}
if (v___y_2800_ == 0)
{
if (lean_obj_tag(v___y_2799_) == 1)
{
lean_object* v_val_2801_; lean_object* v_snd_2802_; lean_object* v_fst_2803_; lean_object* v_fst_2804_; lean_object* v_snd_2805_; lean_object* v___x_2806_; lean_object* v___x_2807_; lean_object* v___x_2808_; lean_object* v___x_2809_; 
v_val_2801_ = lean_ctor_get(v___y_2799_, 0);
lean_inc(v_val_2801_);
lean_dec_ref_known(v___y_2799_, 1);
v_snd_2802_ = lean_ctor_get(v_val_2801_, 1);
lean_inc(v_snd_2802_);
v_fst_2803_ = lean_ctor_get(v_val_2801_, 0);
lean_inc(v_fst_2803_);
lean_dec(v_val_2801_);
v_fst_2804_ = lean_ctor_get(v_snd_2802_, 0);
lean_inc(v_fst_2804_);
v_snd_2805_ = lean_ctor_get(v_snd_2802_, 1);
lean_inc(v_snd_2805_);
lean_dec(v_snd_2802_);
v___x_2806_ = lean_alloc_ctor(19, 3, 0);
lean_ctor_set(v___x_2806_, 0, v_c_2786_);
lean_ctor_set(v___x_2806_, 1, v_fst_2803_);
lean_ctor_set(v___x_2806_, 2, v_fst_2804_);
v___x_2807_ = lean_box(0);
v___x_2808_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2808_, 0, v_snd_2805_);
lean_ctor_set(v___x_2808_, 1, v___x_2806_);
lean_ctor_set(v___x_2808_, 2, v___x_2807_);
v___x_2809_ = lean_grind_cutsat_assert_le(v___x_2808_, v_a_2787_, v_a_2788_, v_a_2789_, v_a_2790_, v_a_2791_, v_a_2792_, v_a_2793_, v_a_2794_, v_a_2795_, v_a_2796_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2809_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2809_);
lean_dec_ref(v___x_2809_);
return _res;
}
else
{
lean_object* v___x_2810_; 
lean_dec(v___y_2799_);
v___x_2810_ = lean_grind_cutsat_assert_le(v_c_2786_, v_a_2787_, v_a_2788_, v_a_2789_, v_a_2790_, v_a_2791_, v_a_2792_, v_a_2793_, v_a_2794_, v_a_2795_, v_a_2796_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2810_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2810_);
lean_dec_ref(v___x_2810_);
return _res;
}
}
else
{
uint8_t v_tag_2811_; 
lean_dec_ref(v_c_2786_);
v_tag_2811_ = 1;
struct lean_results_1 _res = {v___y_2799_, v_tag_2811_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertCore___boxed(lean_object* v_c_2812_, lean_object* v_a_2813_, lean_object* v_a_2814_, lean_object* v_a_2815_, lean_object* v_a_2816_, lean_object* v_a_2817_, lean_object* v_a_2818_, lean_object* v_a_2819_, lean_object* v_a_2820_, lean_object* v_a_2821_, lean_object* v_a_2822_, lean_object* v_a_2823_){
_start:
{
lean_object* v_res_2824_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertCore(v_c_2812_, v_a_2813_, v_a_2814_, v_a_2815_, v_a_2816_, v_a_2817_, v_a_2818_, v_a_2819_, v_a_2820_, v_a_2821_, v_a_2822_);
v_res_2824_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2824_, 0, _res.v0);
}
lean_dec(v_a_2822_);
lean_dec_ref(v_a_2821_);
lean_dec(v_a_2820_);
lean_dec_ref(v_a_2819_);
lean_dec(v_a_2818_);
lean_dec_ref(v_a_2817_);
lean_dec(v_a_2816_);
lean_dec_ref(v_a_2815_);
lean_dec(v_a_2814_);
lean_dec(v_a_2813_);
return v_res_2824_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__3(void){
_start:
{
lean_object* v___x_2830_; lean_object* v___x_2831_; 
v___x_2830_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7_spec__11___redArg___closed__0, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7_spec__11___redArg___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7_spec__11___redArg___closed__0);
v___x_2831_ = lean_int_neg(v___x_2830_);
return v___x_2831_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__6(void){
_start:
{
lean_object* v___x_2838_; lean_object* v___x_2839_; lean_object* v___x_2840_; 
v___x_2838_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__5));
v___x_2839_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__5));
v___x_2840_ = l_Lean_Name_append(v___x_2839_, v___x_2838_);
return v___x_2840_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__8(void){
_start:
{
lean_object* v___x_2842_; lean_object* v___x_2843_; 
v___x_2842_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__7));
v___x_2843_ = l_Lean_stringToMessageData(v___x_2842_);
return v___x_2843_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__10(void){
_start:
{
lean_object* v___x_2845_; lean_object* v___x_2846_; 
v___x_2845_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__9));
v___x_2846_ = l_Lean_stringToMessageData(v___x_2845_);
return v___x_2846_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe(lean_object* v_e_2847_, uint8_t v_eqTrue_2848_, lean_object* v_a_2849_, lean_object* v_a_2850_, lean_object* v_a_2851_, lean_object* v_a_2852_, lean_object* v_a_2853_, lean_object* v_a_2854_, lean_object* v_a_2855_, lean_object* v_a_2856_, lean_object* v_a_2857_, lean_object* v_a_2858_){
_start:
{
lean_object* v_c_2861_; lean_object* v___y_2862_; lean_object* v___y_2863_; lean_object* v___y_2864_; lean_object* v___y_2865_; lean_object* v___y_2866_; lean_object* v___y_2867_; lean_object* v___y_2868_; lean_object* v___y_2869_; lean_object* v___y_2870_; lean_object* v___y_2871_; lean_object* v___y_2880_; lean_object* v___y_2881_; lean_object* v___y_2882_; lean_object* v___y_2883_; lean_object* v___y_2884_; lean_object* v___y_2885_; lean_object* v___y_2886_; lean_object* v___y_2887_; lean_object* v___y_2888_; lean_object* v___y_2889_; lean_object* v___y_2890_; lean_object* v___y_2891_; lean_object* v___y_2892_; lean_object* v___y_2898_; uint8_t v___y_2899_; 
lean_inc_ref(v_e_2847_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_2847_, v_a_2856_);
v___y_2898_ = _res.v0;
v___y_2899_ = _res.v1;
}
if (v___y_2899_ == 0)
{
lean_object* v___x_2900_; uint8_t v___x_2901_; 
v___x_2900_ = l_Lean_Expr_cleanupAnnotations(v___y_2898_);
lean_dec(v___y_2898_);
v___x_2901_ = l_Lean_Expr_isApp(v___x_2900_);
if (v___x_2901_ == 0)
{
lean_dec_ref(v___x_2900_);
lean_dec_ref(v_e_2847_);
goto v___jp_2876_;
}
else
{
lean_object* v___x_2902_; uint8_t v___x_2903_; 
v___x_2902_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2900_);
v___x_2903_ = l_Lean_Expr_isApp(v___x_2902_);
if (v___x_2903_ == 0)
{
lean_dec_ref(v___x_2902_);
lean_dec_ref(v___x_2900_);
lean_dec_ref(v_e_2847_);
goto v___jp_2876_;
}
else
{
lean_object* v___x_2904_; uint8_t v___x_2905_; 
v___x_2904_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2902_);
v___x_2905_ = l_Lean_Expr_isApp(v___x_2904_);
if (v___x_2905_ == 0)
{
lean_dec_ref(v___x_2904_);
lean_dec_ref(v___x_2902_);
lean_dec_ref(v___x_2900_);
lean_dec_ref(v_e_2847_);
goto v___jp_2876_;
}
else
{
lean_object* v___x_2906_; uint8_t v___x_2907_; 
v___x_2906_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2904_);
v___x_2907_ = l_Lean_Expr_isApp(v___x_2906_);
if (v___x_2907_ == 0)
{
lean_dec_ref(v___x_2906_);
lean_dec_ref(v___x_2904_);
lean_dec_ref(v___x_2902_);
lean_dec_ref(v___x_2900_);
lean_dec_ref(v_e_2847_);
goto v___jp_2876_;
}
else
{
lean_object* v___x_2908_; lean_object* v___x_2909_; uint8_t v___x_2910_; 
v___x_2908_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2906_);
lean_dec_ref(v___x_2906_);
v___x_2909_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__2));
v___x_2910_ = l_Lean_Expr_isConstOf(v___x_2908_, v___x_2909_);
lean_dec_ref(v___x_2908_);
if (v___x_2910_ == 0)
{
lean_dec_ref(v___x_2904_);
lean_dec_ref(v___x_2902_);
lean_dec_ref(v___x_2900_);
lean_dec_ref(v_e_2847_);
goto v___jp_2876_;
}
else
{
lean_object* v_arg_2911_; lean_object* v_arg_2912_; lean_object* v___y_2914_; lean_object* v___y_2915_; lean_object* v___y_2916_; lean_object* v___y_2917_; lean_object* v___y_2918_; lean_object* v___y_2919_; lean_object* v___y_2920_; lean_object* v___y_2921_; lean_object* v___y_2922_; lean_object* v___y_2923_; lean_object* v___y_2940_; lean_object* v___y_2941_; lean_object* v___y_2942_; lean_object* v___y_2943_; lean_object* v___y_2944_; lean_object* v___y_2945_; lean_object* v___y_2946_; lean_object* v___y_2947_; lean_object* v___y_2948_; lean_object* v___y_2949_; lean_object* v_arg_2962_; lean_object* v___y_2963_; uint8_t v___y_2964_; 
v_arg_2911_ = lean_ctor_get(v___x_2900_, 1);
lean_inc_ref(v_arg_2911_);
lean_dec_ref(v___x_2900_);
v_arg_2912_ = lean_ctor_get(v___x_2902_, 1);
lean_inc_ref(v_arg_2912_);
lean_dec_ref(v___x_2902_);
v_arg_2962_ = lean_ctor_get(v___x_2904_, 1);
lean_inc_ref(v_arg_2962_);
lean_dec_ref(v___x_2904_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstLEInt___redArg(v_arg_2962_, v_a_2856_);
v___y_2963_ = _res.v0;
v___y_2964_ = _res.v1;
}
if (v___y_2964_ == 0)
{
uint8_t v___x_2965_; 
v___x_2965_ = lean_unbox(v___y_2963_);
lean_dec(v___y_2963_);
if (v___x_2965_ == 0)
{
lean_object* v___x_2966_; uint8_t v_tag_2967_; 
lean_dec_ref(v_arg_2912_);
lean_dec_ref(v_arg_2911_);
lean_dec_ref(v_e_2847_);
v___x_2966_ = lean_box(0);
v_tag_2967_ = 0;
struct lean_results_1 _res = {v___x_2966_, v_tag_2967_};
return _res;
}
else
{
lean_object* v___y_2968_; uint8_t v___y_2969_; 
lean_inc_ref(v_arg_2911_);
{
struct lean_results_1 _res = l_Lean_Meta_getIntValue_x3f(v_arg_2911_, v_a_2855_, v_a_2856_, v_a_2857_, v_a_2858_);
v___y_2968_ = _res.v0;
v___y_2969_ = _res.v1;
}
if (v___y_2969_ == 0)
{
if (lean_obj_tag(v___y_2968_) == 1)
{
lean_object* v_val_2970_; lean_object* v___x_2971_; uint8_t v___x_2972_; 
v_val_2970_ = lean_ctor_get(v___y_2968_, 0);
lean_inc(v_val_2970_);
lean_dec_ref_known(v___y_2968_, 1);
v___x_2971_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__9, &l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__9_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq___closed__9);
v___x_2972_ = lean_int_dec_eq(v_val_2970_, v___x_2971_);
lean_dec(v_val_2970_);
if (v___x_2972_ == 0)
{
v___y_2940_ = v_a_2849_;
v___y_2941_ = v_a_2850_;
v___y_2942_ = v_a_2851_;
v___y_2943_ = v_a_2852_;
v___y_2944_ = v_a_2853_;
v___y_2945_ = v_a_2854_;
v___y_2946_ = v_a_2855_;
v___y_2947_ = v_a_2856_;
v___y_2948_ = v_a_2857_;
v___y_2949_ = v_a_2858_;
goto v___jp_2939_;
}
else
{
lean_object* v___y_2973_; uint8_t v___y_2974_; 
lean_inc_ref(v_arg_2912_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_toPoly_x3f(v_arg_2912_, v_a_2849_, v_a_2850_, v_a_2851_, v_a_2852_, v_a_2853_, v_a_2854_, v_a_2855_, v_a_2856_, v_a_2857_, v_a_2858_);
v___y_2973_ = _res.v0;
v___y_2974_ = _res.v1;
}
if (v___y_2974_ == 0)
{
if (lean_obj_tag(v___y_2973_) == 1)
{
lean_object* v_val_2975_; lean_object* v___x_2977_; uint8_t v_isShared_2978_; uint8_t v_isSharedCheck_3014_; 
lean_dec_ref(v_arg_2912_);
lean_dec_ref(v_arg_2911_);
v_val_2975_ = lean_ctor_get(v___y_2973_, 0);
v_isSharedCheck_3014_ = !lean_is_exclusive(v___y_2973_);
if (v_isSharedCheck_3014_ == 0)
{
v___x_2977_ = v___y_2973_;
v_isShared_2978_ = v_isSharedCheck_3014_;
goto v_resetjp_2976_;
}
else
{
lean_inc(v_val_2975_);
lean_dec(v___y_2973_);
v___x_2977_ = lean_box(0);
v_isShared_2978_ = v_isSharedCheck_3014_;
goto v_resetjp_2976_;
}
v_resetjp_2976_:
{
lean_object* v___y_2980_; lean_object* v___y_2981_; lean_object* v___y_2982_; lean_object* v___y_2983_; lean_object* v___y_2984_; lean_object* v___y_2985_; lean_object* v___y_2986_; lean_object* v___y_2987_; lean_object* v___y_2988_; lean_object* v___y_2989_; lean_object* v_toCold_3002_; lean_object* v_options_3003_; uint8_t v_hasTrace_3004_; 
v_toCold_3002_ = lean_ctor_get(v_a_2857_, 0);
v_options_3003_ = lean_ctor_get(v_toCold_3002_, 2);
v_hasTrace_3004_ = lean_ctor_get_uint8(v_options_3003_, sizeof(void*)*1);
if (v_hasTrace_3004_ == 0)
{
v___y_2980_ = v_a_2849_;
v___y_2981_ = v_a_2850_;
v___y_2982_ = v_a_2851_;
v___y_2983_ = v_a_2852_;
v___y_2984_ = v_a_2853_;
v___y_2985_ = v_a_2854_;
v___y_2986_ = v_a_2855_;
v___y_2987_ = v_a_2856_;
v___y_2988_ = v_a_2857_;
v___y_2989_ = v_a_2858_;
goto v___jp_2979_;
}
else
{
lean_object* v_inheritedTraceOptions_3005_; lean_object* v___x_3006_; lean_object* v___x_3007_; uint8_t v___x_3008_; 
v_inheritedTraceOptions_3005_ = lean_ctor_get(v_toCold_3002_, 11);
v___x_3006_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__5));
v___x_3007_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__6, &l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__6_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__6);
v___x_3008_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3005_, v_options_3003_, v___x_3007_);
if (v___x_3008_ == 0)
{
v___y_2980_ = v_a_2849_;
v___y_2981_ = v_a_2850_;
v___y_2982_ = v_a_2851_;
v___y_2983_ = v_a_2852_;
v___y_2984_ = v_a_2853_;
v___y_2985_ = v_a_2854_;
v___y_2986_ = v_a_2855_;
v___y_2987_ = v_a_2856_;
v___y_2988_ = v_a_2857_;
v___y_2989_ = v_a_2858_;
goto v___jp_2979_;
}
else
{
lean_object* v___x_3009_; lean_object* v___x_3010_; lean_object* v___x_3011_; lean_object* v___y_3012_; uint8_t v___y_3013_; 
v___x_3009_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__10, &l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__10_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__10);
lean_inc_ref(v_e_2847_);
v___x_3010_ = l_Lean_MessageData_ofExpr(v_e_2847_);
v___x_3011_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3011_, 0, v___x_3009_);
lean_ctor_set(v___x_3011_, 1, v___x_3010_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq_spec__0___redArg(v___x_3006_, v___x_3011_, v_a_2855_, v_a_2856_, v_a_2857_, v_a_2858_);
v___y_3012_ = _res.v0;
v___y_3013_ = _res.v1;
}
if (v___y_3013_ == 0)
{
lean_dec(v___y_3012_);
v___y_2980_ = v_a_2849_;
v___y_2981_ = v_a_2850_;
v___y_2982_ = v_a_2851_;
v___y_2983_ = v_a_2852_;
v___y_2984_ = v_a_2853_;
v___y_2985_ = v_a_2854_;
v___y_2986_ = v_a_2855_;
v___y_2987_ = v_a_2856_;
v___y_2988_ = v_a_2857_;
v___y_2989_ = v_a_2858_;
goto v___jp_2979_;
}
else
{
lean_del_object(v___x_2977_);
lean_dec(v_val_2975_);
lean_dec_ref(v_e_2847_);
struct lean_results_1 _res = {v___y_3012_, v___y_3013_};
return _res;
}
}
}
v___jp_2979_:
{
if (v_eqTrue_2848_ == 0)
{
lean_object* v___x_2990_; lean_object* v___x_2991_; lean_object* v___x_2992_; lean_object* v___x_2993_; lean_object* v___x_2994_; lean_object* v___x_2995_; lean_object* v___x_2996_; 
lean_del_object(v___x_2977_);
v___x_2990_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7_spec__11___redArg___closed__0, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7_spec__11___redArg___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7_spec__11___redArg___closed__0);
v___x_2991_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__3, &l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__3_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__3);
lean_inc(v_val_2975_);
v___x_2992_ = l_Int_Internal_Linear_Poly_mul(v_val_2975_, v___x_2991_);
v___x_2993_ = l_Int_Internal_Linear_Poly_addConst(v___x_2992_, v___x_2990_);
v___x_2994_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2994_, 0, v_e_2847_);
lean_ctor_set(v___x_2994_, 1, v_val_2975_);
v___x_2995_ = lean_box(0);
v___x_2996_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2996_, 0, v___x_2993_);
lean_ctor_set(v___x_2996_, 1, v___x_2994_);
lean_ctor_set(v___x_2996_, 2, v___x_2995_);
v_c_2861_ = v___x_2996_;
v___y_2862_ = v___y_2980_;
v___y_2863_ = v___y_2981_;
v___y_2864_ = v___y_2982_;
v___y_2865_ = v___y_2983_;
v___y_2866_ = v___y_2984_;
v___y_2867_ = v___y_2985_;
v___y_2868_ = v___y_2986_;
v___y_2869_ = v___y_2987_;
v___y_2870_ = v___y_2988_;
v___y_2871_ = v___y_2989_;
goto v___jp_2860_;
}
else
{
lean_object* v___x_2998_; 
if (v_isShared_2978_ == 0)
{
lean_ctor_set_tag(v___x_2977_, 0);
lean_ctor_set(v___x_2977_, 0, v_e_2847_);
v___x_2998_ = v___x_2977_;
goto v_reusejp_2997_;
}
else
{
lean_object* v_reuseFailAlloc_3001_; 
v_reuseFailAlloc_3001_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3001_, 0, v_e_2847_);
v___x_2998_ = v_reuseFailAlloc_3001_;
goto v_reusejp_2997_;
}
v_reusejp_2997_:
{
lean_object* v___x_2999_; lean_object* v___x_3000_; 
v___x_2999_ = lean_box(0);
v___x_3000_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3000_, 0, v_val_2975_);
lean_ctor_set(v___x_3000_, 1, v___x_2998_);
lean_ctor_set(v___x_3000_, 2, v___x_2999_);
v_c_2861_ = v___x_3000_;
v___y_2862_ = v___y_2980_;
v___y_2863_ = v___y_2981_;
v___y_2864_ = v___y_2982_;
v___y_2865_ = v___y_2983_;
v___y_2866_ = v___y_2984_;
v___y_2867_ = v___y_2985_;
v___y_2868_ = v___y_2986_;
v___y_2869_ = v___y_2987_;
v___y_2870_ = v___y_2988_;
v___y_2871_ = v___y_2989_;
goto v___jp_2860_;
}
}
}
}
}
else
{
lean_dec(v___y_2973_);
v___y_2940_ = v_a_2849_;
v___y_2941_ = v_a_2850_;
v___y_2942_ = v_a_2851_;
v___y_2943_ = v_a_2852_;
v___y_2944_ = v_a_2853_;
v___y_2945_ = v_a_2854_;
v___y_2946_ = v_a_2855_;
v___y_2947_ = v_a_2856_;
v___y_2948_ = v_a_2857_;
v___y_2949_ = v_a_2858_;
goto v___jp_2939_;
}
}
else
{
uint8_t v_tag_3015_; 
lean_dec_ref(v_arg_2912_);
lean_dec_ref(v_arg_2911_);
lean_dec_ref(v_e_2847_);
v_tag_3015_ = 1;
struct lean_results_1 _res = {v___y_2973_, v_tag_3015_};
return _res;
}
}
}
else
{
lean_dec(v___y_2968_);
v___y_2940_ = v_a_2849_;
v___y_2941_ = v_a_2850_;
v___y_2942_ = v_a_2851_;
v___y_2943_ = v_a_2852_;
v___y_2944_ = v_a_2853_;
v___y_2945_ = v_a_2854_;
v___y_2946_ = v_a_2855_;
v___y_2947_ = v_a_2856_;
v___y_2948_ = v_a_2857_;
v___y_2949_ = v_a_2858_;
goto v___jp_2939_;
}
}
else
{
uint8_t v_tag_3016_; 
lean_dec_ref(v_arg_2912_);
lean_dec_ref(v_arg_2911_);
lean_dec_ref(v_e_2847_);
v_tag_3016_ = 1;
struct lean_results_1 _res = {v___y_2968_, v_tag_3016_};
return _res;
}
}
}
else
{
uint8_t v_tag_3017_; 
lean_dec_ref(v_arg_2912_);
lean_dec_ref(v_arg_2911_);
lean_dec_ref(v_e_2847_);
v_tag_3017_ = 1;
struct lean_results_1 _res = {v___y_2963_, v_tag_3017_};
return _res;
}
v___jp_2913_:
{
lean_object* v___y_2924_; uint8_t v___y_2925_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v_e_2847_, v___y_2914_);
v___y_2924_ = _res.v0;
v___y_2925_ = _res.v1;
}
if (v___y_2925_ == 0)
{
lean_object* v___y_2926_; uint8_t v___y_2927_; 
lean_inc(v___y_2924_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_toLinearExpr(v_arg_2912_, v___y_2924_, v___y_2914_, v___y_2915_, v___y_2916_, v___y_2917_, v___y_2918_, v___y_2919_, v___y_2920_, v___y_2921_, v___y_2922_, v___y_2923_);
v___y_2926_ = _res.v0;
v___y_2927_ = _res.v1;
}
if (v___y_2927_ == 0)
{
lean_object* v___y_2928_; uint8_t v___y_2929_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_toLinearExpr(v_arg_2911_, v___y_2924_, v___y_2914_, v___y_2915_, v___y_2916_, v___y_2917_, v___y_2918_, v___y_2919_, v___y_2920_, v___y_2921_, v___y_2922_, v___y_2923_);
v___y_2928_ = _res.v0;
v___y_2929_ = _res.v1;
}
if (v___y_2929_ == 0)
{
lean_object* v___x_2930_; lean_object* v___x_2931_; 
lean_inc(v___y_2928_);
lean_inc(v___y_2926_);
v___x_2930_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_2930_, 0, v___y_2926_);
lean_ctor_set(v___x_2930_, 1, v___y_2928_);
v___x_2931_ = l_Int_Internal_Linear_Expr_norm(v___x_2930_);
lean_dec_ref_known(v___x_2930_, 2);
if (v_eqTrue_2848_ == 0)
{
lean_object* v___x_2932_; lean_object* v___x_2933_; lean_object* v___x_2934_; lean_object* v___x_2935_; 
v___x_2932_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7_spec__11___redArg___closed__0, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7_spec__11___redArg___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7_spec__11___redArg___closed__0);
v___x_2933_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__3, &l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__3_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__3);
v___x_2934_ = l_Int_Internal_Linear_Poly_mul(v___x_2931_, v___x_2933_);
v___x_2935_ = l_Int_Internal_Linear_Poly_addConst(v___x_2934_, v___x_2932_);
v___y_2880_ = v___y_2914_;
v___y_2881_ = v___y_2928_;
v___y_2882_ = v___y_2923_;
v___y_2883_ = v___y_2921_;
v___y_2884_ = v___y_2916_;
v___y_2885_ = v___y_2920_;
v___y_2886_ = v___y_2915_;
v___y_2887_ = v___y_2922_;
v___y_2888_ = v___y_2917_;
v___y_2889_ = v___y_2918_;
v___y_2890_ = v___y_2919_;
v___y_2891_ = v___y_2926_;
v___y_2892_ = v___x_2935_;
goto v___jp_2879_;
}
else
{
v___y_2880_ = v___y_2914_;
v___y_2881_ = v___y_2928_;
v___y_2882_ = v___y_2923_;
v___y_2883_ = v___y_2921_;
v___y_2884_ = v___y_2916_;
v___y_2885_ = v___y_2920_;
v___y_2886_ = v___y_2915_;
v___y_2887_ = v___y_2922_;
v___y_2888_ = v___y_2917_;
v___y_2889_ = v___y_2918_;
v___y_2890_ = v___y_2919_;
v___y_2891_ = v___y_2926_;
v___y_2892_ = v___x_2931_;
goto v___jp_2879_;
}
}
else
{
uint8_t v_tag_2936_; 
lean_dec(v___y_2926_);
lean_dec_ref(v_e_2847_);
v_tag_2936_ = 1;
struct lean_results_1 _res = {v___y_2928_, v_tag_2936_};
return _res;
}
}
else
{
uint8_t v_tag_2937_; 
lean_dec(v___y_2924_);
lean_dec_ref(v_arg_2911_);
lean_dec_ref(v_e_2847_);
v_tag_2937_ = 1;
struct lean_results_1 _res = {v___y_2926_, v_tag_2937_};
return _res;
}
}
else
{
uint8_t v_tag_2938_; 
lean_dec_ref(v_arg_2912_);
lean_dec_ref(v_arg_2911_);
lean_dec_ref(v_e_2847_);
v_tag_2938_ = 1;
struct lean_results_1 _res = {v___y_2924_, v_tag_2938_};
return _res;
}
}
v___jp_2939_:
{
lean_object* v_toCold_2950_; lean_object* v_options_2951_; uint8_t v_hasTrace_2952_; 
v_toCold_2950_ = lean_ctor_get(v___y_2948_, 0);
v_options_2951_ = lean_ctor_get(v_toCold_2950_, 2);
v_hasTrace_2952_ = lean_ctor_get_uint8(v_options_2951_, sizeof(void*)*1);
if (v_hasTrace_2952_ == 0)
{
v___y_2914_ = v___y_2940_;
v___y_2915_ = v___y_2941_;
v___y_2916_ = v___y_2942_;
v___y_2917_ = v___y_2943_;
v___y_2918_ = v___y_2944_;
v___y_2919_ = v___y_2945_;
v___y_2920_ = v___y_2946_;
v___y_2921_ = v___y_2947_;
v___y_2922_ = v___y_2948_;
v___y_2923_ = v___y_2949_;
goto v___jp_2913_;
}
else
{
lean_object* v_inheritedTraceOptions_2953_; lean_object* v___x_2954_; lean_object* v___x_2955_; uint8_t v___x_2956_; 
v_inheritedTraceOptions_2953_ = lean_ctor_get(v_toCold_2950_, 11);
v___x_2954_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__5));
v___x_2955_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__6, &l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__6_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__6);
v___x_2956_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2953_, v_options_2951_, v___x_2955_);
if (v___x_2956_ == 0)
{
v___y_2914_ = v___y_2940_;
v___y_2915_ = v___y_2941_;
v___y_2916_ = v___y_2942_;
v___y_2917_ = v___y_2943_;
v___y_2918_ = v___y_2944_;
v___y_2919_ = v___y_2945_;
v___y_2920_ = v___y_2946_;
v___y_2921_ = v___y_2947_;
v___y_2922_ = v___y_2948_;
v___y_2923_ = v___y_2949_;
goto v___jp_2913_;
}
else
{
lean_object* v___x_2957_; lean_object* v___x_2958_; lean_object* v___x_2959_; lean_object* v___y_2960_; uint8_t v___y_2961_; 
v___x_2957_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__8, &l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__8_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__8);
lean_inc_ref(v_e_2847_);
v___x_2958_ = l_Lean_MessageData_ofExpr(v_e_2847_);
v___x_2959_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2959_, 0, v___x_2957_);
lean_ctor_set(v___x_2959_, 1, v___x_2958_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_LeCnstr_applyEq_spec__0___redArg(v___x_2954_, v___x_2959_, v___y_2946_, v___y_2947_, v___y_2948_, v___y_2949_);
v___y_2960_ = _res.v0;
v___y_2961_ = _res.v1;
}
if (v___y_2961_ == 0)
{
lean_dec(v___y_2960_);
v___y_2914_ = v___y_2940_;
v___y_2915_ = v___y_2941_;
v___y_2916_ = v___y_2942_;
v___y_2917_ = v___y_2943_;
v___y_2918_ = v___y_2944_;
v___y_2919_ = v___y_2945_;
v___y_2920_ = v___y_2946_;
v___y_2921_ = v___y_2947_;
v___y_2922_ = v___y_2948_;
v___y_2923_ = v___y_2949_;
goto v___jp_2913_;
}
else
{
lean_dec_ref(v_arg_2912_);
lean_dec_ref(v_arg_2911_);
lean_dec_ref(v_e_2847_);
struct lean_results_1 _res = {v___y_2960_, v___y_2961_};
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
else
{
uint8_t v_tag_3018_; 
lean_dec_ref(v_e_2847_);
v_tag_3018_ = 1;
struct lean_results_1 _res = {v___y_2898_, v_tag_3018_};
return _res;
}
v___jp_2860_:
{
lean_object* v___y_2872_; uint8_t v___y_2873_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertCore(v_c_2861_, v___y_2862_, v___y_2863_, v___y_2864_, v___y_2865_, v___y_2866_, v___y_2867_, v___y_2868_, v___y_2869_, v___y_2870_, v___y_2871_);
v___y_2872_ = _res.v0;
v___y_2873_ = _res.v1;
}
if (v___y_2873_ == 0)
{
lean_object* v___x_2874_; uint8_t v_tag_2875_; 
lean_dec(v___y_2872_);
v___x_2874_ = lean_box(0);
v_tag_2875_ = 0;
struct lean_results_1 _res = {v___x_2874_, v_tag_2875_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_2872_, v___y_2873_};
return _res;
}
}
v___jp_2876_:
{
lean_object* v___x_2877_; uint8_t v_tag_2878_; 
v___x_2877_ = lean_box(0);
v_tag_2878_ = 0;
struct lean_results_1 _res = {v___x_2877_, v_tag_2878_};
return _res;
}
v___jp_2879_:
{
lean_object* v___x_2893_; lean_object* v___x_2894_; lean_object* v___x_2895_; 
v___x_2893_ = lean_alloc_ctor(3, 3, 1);
lean_ctor_set(v___x_2893_, 0, v_e_2847_);
lean_ctor_set(v___x_2893_, 1, v___y_2891_);
lean_ctor_set(v___x_2893_, 2, v___y_2881_);
lean_ctor_set_uint8(v___x_2893_, sizeof(void*)*3, v_eqTrue_2848_);
v___x_2894_ = lean_box(0);
v___x_2895_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2895_, 0, v___y_2892_);
lean_ctor_set(v___x_2895_, 1, v___x_2893_);
lean_ctor_set(v___x_2895_, 2, v___x_2894_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertCore(v___x_2895_, v___y_2880_, v___y_2886_, v___y_2884_, v___y_2888_, v___y_2889_, v___y_2890_, v___y_2885_, v___y_2883_, v___y_2887_, v___y_2882_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___boxed(lean_object* v_e_3019_, lean_object* v_eqTrue_3020_, lean_object* v_a_3021_, lean_object* v_a_3022_, lean_object* v_a_3023_, lean_object* v_a_3024_, lean_object* v_a_3025_, lean_object* v_a_3026_, lean_object* v_a_3027_, lean_object* v_a_3028_, lean_object* v_a_3029_, lean_object* v_a_3030_, lean_object* v_a_3031_){
_start:
{
uint8_t v_eqTrue_boxed_3032_; lean_object* v_res_3033_; 
v_eqTrue_boxed_3032_ = lean_unbox(v_eqTrue_3020_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe(v_e_3019_, v_eqTrue_boxed_3032_, v_a_3021_, v_a_3022_, v_a_3023_, v_a_3024_, v_a_3025_, v_a_3026_, v_a_3027_, v_a_3028_, v_a_3029_, v_a_3030_);
v_res_3033_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3033_, 0, _res.v0);
}
lean_dec(v_a_3030_);
lean_dec_ref(v_a_3029_);
lean_dec(v_a_3028_);
lean_dec_ref(v_a_3027_);
lean_dec(v_a_3026_);
lean_dec_ref(v_a_3025_);
lean_dec(v_a_3024_);
lean_dec_ref(v_a_3023_);
lean_dec(v_a_3022_);
lean_dec(v_a_3021_);
return v_res_3033_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__0(void){
_start:
{
lean_object* v___x_3034_; lean_object* v___x_3035_; 
v___x_3034_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7_spec__11___redArg___closed__0, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7_spec__11___redArg___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_refineWithDiseq_refineWithDiseqStep_x3f_spec__2_spec__7_spec__11___redArg___closed__0);
v___x_3035_ = l_Lean_mkIntLit(v___x_3034_);
return v___x_3035_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__5(void){
_start:
{
lean_object* v___x_3043_; lean_object* v___x_3044_; lean_object* v___x_3045_; 
v___x_3043_ = lean_box(0);
v___x_3044_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__4));
v___x_3045_ = l_Lean_mkConst(v___x_3044_, v___x_3043_);
return v___x_3045_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__8(void){
_start:
{
lean_object* v___x_3051_; lean_object* v___x_3052_; lean_object* v___x_3053_; 
v___x_3051_ = lean_box(0);
v___x_3052_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__7));
v___x_3053_ = l_Lean_mkConst(v___x_3052_, v___x_3051_);
return v___x_3053_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe(lean_object* v_e_3054_, uint8_t v_eqTrue_3055_, lean_object* v_a_3056_, lean_object* v_a_3057_, lean_object* v_a_3058_, lean_object* v_a_3059_, lean_object* v_a_3060_, lean_object* v_a_3061_, lean_object* v_a_3062_, lean_object* v_a_3063_, lean_object* v_a_3064_, lean_object* v_a_3065_){
_start:
{
lean_object* v___y_3068_; lean_object* v___y_3069_; lean_object* v_fst_3070_; lean_object* v_snd_3071_; lean_object* v___x_3088_; uint8_t v___x_3089_; 
v___x_3088_ = l_Lean_Expr_cleanupAnnotations(v_e_3054_);
v___x_3089_ = l_Lean_Expr_isApp(v___x_3088_);
if (v___x_3089_ == 0)
{
lean_dec_ref(v___x_3088_);
lean_dec_ref(v_e_3054_);
goto v___jp_3085_;
}
else
{
lean_object* v___x_3090_; uint8_t v___x_3091_; 
v___x_3090_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3088_);
v___x_3091_ = l_Lean_Expr_isApp(v___x_3090_);
if (v___x_3091_ == 0)
{
lean_dec_ref(v___x_3090_);
lean_dec_ref(v___x_3088_);
lean_dec_ref(v_e_3054_);
goto v___jp_3085_;
}
else
{
lean_object* v___x_3092_; uint8_t v___x_3093_; 
v___x_3092_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3090_);
v___x_3093_ = l_Lean_Expr_isApp(v___x_3092_);
if (v___x_3093_ == 0)
{
lean_dec_ref(v___x_3092_);
lean_dec_ref(v___x_3090_);
lean_dec_ref(v___x_3088_);
lean_dec_ref(v_e_3054_);
goto v___jp_3085_;
}
else
{
lean_object* v___x_3094_; uint8_t v___x_3095_; 
v___x_3094_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3092_);
lean_dec_ref(v___x_3092_);
v___x_3095_ = l_Lean_Expr_isApp(v___x_3094_);
if (v___x_3095_ == 0)
{
lean_dec_ref(v___x_3094_);
lean_dec_ref(v___x_3090_);
lean_dec_ref(v___x_3088_);
lean_dec_ref(v_e_3054_);
goto v___jp_3085_;
}
else
{
lean_object* v___x_3096_; lean_object* v___x_3097_; uint8_t v___x_3098_; 
v___x_3096_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3094_);
lean_dec_ref(v___x_3094_);
v___x_3097_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__2));
v___x_3098_ = l_Lean_Expr_isConstOf(v___x_3096_, v___x_3097_);
lean_dec_ref(v___x_3096_);
if (v___x_3098_ == 0)
{
lean_dec_ref(v___x_3090_);
lean_dec_ref(v___x_3088_);
lean_dec_ref(v_e_3054_);
goto v___jp_3085_;
}
else
{
lean_object* v_arg_3099_; lean_object* v_arg_3100_; lean_object* v___y_3102_; 
v_arg_3099_ = lean_ctor_get(v___x_3088_, 1);
lean_inc_ref(v_arg_3099_);
lean_dec_ref(v___x_3088_);
v_arg_3100_ = lean_ctor_get(v___x_3090_, 1);
lean_inc_ref(v_arg_3100_);
lean_dec_ref(v___x_3090_);
if (v_eqTrue_3055_ == 0)
{
lean_object* v___x_3119_; 
v___x_3119_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__5, &l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__5_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__5);
v___y_3102_ = v___x_3119_;
goto v___jp_3101_;
}
else
{
lean_object* v___x_3120_; 
v___x_3120_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__8, &l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__8_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__8);
v___y_3102_ = v___x_3120_;
goto v___jp_3101_;
}
v___jp_3101_:
{
lean_object* v___y_3103_; uint8_t v___y_3104_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v_e_3054_, v_a_3056_);
v___y_3103_ = _res.v0;
v___y_3104_ = _res.v1;
}
if (v___y_3104_ == 0)
{
lean_object* v___y_3105_; uint8_t v___y_3106_; 
lean_inc_ref(v_arg_3100_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_natToInt(v_arg_3100_, v_a_3056_, v_a_3057_, v_a_3058_, v_a_3059_, v_a_3060_, v_a_3061_, v_a_3062_, v_a_3063_, v_a_3064_, v_a_3065_);
v___y_3105_ = _res.v0;
v___y_3106_ = _res.v1;
}
if (v___y_3106_ == 0)
{
lean_object* v_fst_3107_; lean_object* v_snd_3108_; lean_object* v___y_3109_; uint8_t v___y_3110_; 
v_fst_3107_ = lean_ctor_get(v___y_3105_, 0);
lean_inc(v_fst_3107_);
v_snd_3108_ = lean_ctor_get(v___y_3105_, 1);
lean_inc(v_snd_3108_);
lean_dec(v___y_3105_);
lean_inc_ref(v_arg_3099_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_natToInt(v_arg_3099_, v_a_3056_, v_a_3057_, v_a_3058_, v_a_3059_, v_a_3060_, v_a_3061_, v_a_3062_, v_a_3063_, v_a_3064_, v_a_3065_);
v___y_3109_ = _res.v0;
v___y_3110_ = _res.v1;
}
if (v___y_3110_ == 0)
{
lean_object* v_fst_3111_; lean_object* v_snd_3112_; lean_object* v___x_3113_; 
v_fst_3111_ = lean_ctor_get(v___y_3109_, 0);
lean_inc_n(v_fst_3111_, 2);
v_snd_3112_ = lean_ctor_get(v___y_3109_, 1);
lean_inc(v_snd_3112_);
lean_dec(v___y_3109_);
lean_inc(v_fst_3107_);
lean_inc_ref(v___y_3102_);
v___x_3113_ = l_Lean_mkApp6(v___y_3102_, v_arg_3100_, v_arg_3099_, v_fst_3107_, v_fst_3111_, v_snd_3108_, v_snd_3112_);
if (v_eqTrue_3055_ == 0)
{
lean_object* v___x_3114_; lean_object* v___x_3115_; 
v___x_3114_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__0, &l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__0_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___closed__0);
v___x_3115_ = l_Lean_mkIntAdd(v_fst_3111_, v___x_3114_);
v___y_3068_ = v___x_3113_;
v___y_3069_ = v___y_3103_;
v_fst_3070_ = v___x_3115_;
v_snd_3071_ = v_fst_3107_;
goto v___jp_3067_;
}
else
{
v___y_3068_ = v___x_3113_;
v___y_3069_ = v___y_3103_;
v_fst_3070_ = v_fst_3107_;
v_snd_3071_ = v_fst_3111_;
goto v___jp_3067_;
}
}
else
{
uint8_t v_tag_3116_; 
lean_dec(v_snd_3108_);
lean_dec(v_fst_3107_);
lean_dec(v___y_3103_);
lean_dec_ref(v_arg_3100_);
lean_dec_ref(v_arg_3099_);
lean_dec_ref(v_e_3054_);
v_tag_3116_ = 1;
struct lean_results_1 _res = {v___y_3109_, v_tag_3116_};
return _res;
}
}
else
{
uint8_t v_tag_3117_; 
lean_dec(v___y_3103_);
lean_dec_ref(v_arg_3100_);
lean_dec_ref(v_arg_3099_);
lean_dec_ref(v_e_3054_);
v_tag_3117_ = 1;
struct lean_results_1 _res = {v___y_3105_, v_tag_3117_};
return _res;
}
}
else
{
uint8_t v_tag_3118_; 
lean_dec_ref(v_arg_3100_);
lean_dec_ref(v_arg_3099_);
lean_dec_ref(v_e_3054_);
v_tag_3118_ = 1;
struct lean_results_1 _res = {v___y_3103_, v_tag_3118_};
return _res;
}
}
}
}
}
}
}
v___jp_3067_:
{
lean_object* v___y_3072_; uint8_t v___y_3073_; 
lean_inc(v___y_3069_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_toLinearExpr(v_fst_3070_, v___y_3069_, v_a_3056_, v_a_3057_, v_a_3058_, v_a_3059_, v_a_3060_, v_a_3061_, v_a_3062_, v_a_3063_, v_a_3064_, v_a_3065_);
v___y_3072_ = _res.v0;
v___y_3073_ = _res.v1;
}
if (v___y_3073_ == 0)
{
lean_object* v___y_3074_; uint8_t v___y_3075_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_toLinearExpr(v_snd_3071_, v___y_3069_, v_a_3056_, v_a_3057_, v_a_3058_, v_a_3059_, v_a_3060_, v_a_3061_, v_a_3062_, v_a_3063_, v_a_3064_, v_a_3065_);
v___y_3074_ = _res.v0;
v___y_3075_ = _res.v1;
}
if (v___y_3075_ == 0)
{
lean_object* v___x_3076_; lean_object* v___x_3077_; lean_object* v___x_3078_; lean_object* v___x_3079_; lean_object* v___x_3080_; 
lean_inc(v___y_3074_);
lean_inc(v___y_3072_);
v___x_3076_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_3076_, 0, v___y_3072_);
lean_ctor_set(v___x_3076_, 1, v___y_3074_);
v___x_3077_ = l_Int_Internal_Linear_Expr_norm(v___x_3076_);
lean_dec_ref_known(v___x_3076_, 2);
v___x_3078_ = lean_alloc_ctor(2, 4, 1);
lean_ctor_set(v___x_3078_, 0, v_e_3054_);
lean_ctor_set(v___x_3078_, 1, v___y_3068_);
lean_ctor_set(v___x_3078_, 2, v___y_3072_);
lean_ctor_set(v___x_3078_, 3, v___y_3074_);
lean_ctor_set_uint8(v___x_3078_, sizeof(void*)*4, v_eqTrue_3055_);
v___x_3079_ = lean_box(0);
v___x_3080_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3080_, 0, v___x_3077_);
lean_ctor_set(v___x_3080_, 1, v___x_3078_);
lean_ctor_set(v___x_3080_, 2, v___x_3079_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr_0__Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assertCore(v___x_3080_, v_a_3056_, v_a_3057_, v_a_3058_, v_a_3059_, v_a_3060_, v_a_3061_, v_a_3062_, v_a_3063_, v_a_3064_, v_a_3065_);
}
else
{
uint8_t v_tag_3083_; 
lean_dec(v___y_3072_);
lean_dec_ref(v___y_3068_);
lean_dec_ref(v_e_3054_);
v_tag_3083_ = 1;
struct lean_results_1 _res = {v___y_3074_, v_tag_3083_};
return _res;
}
}
else
{
uint8_t v_tag_3084_; 
lean_dec_ref(v_snd_3071_);
lean_dec(v___y_3069_);
lean_dec_ref(v___y_3068_);
lean_dec_ref(v_e_3054_);
v_tag_3084_ = 1;
struct lean_results_1 _res = {v___y_3072_, v_tag_3084_};
return _res;
}
}
v___jp_3085_:
{
lean_object* v___x_3086_; uint8_t v_tag_3087_; 
v___x_3086_ = lean_box(0);
v_tag_3087_ = 0;
struct lean_results_1 _res = {v___x_3086_, v_tag_3087_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe___boxed(lean_object* v_e_3121_, lean_object* v_eqTrue_3122_, lean_object* v_a_3123_, lean_object* v_a_3124_, lean_object* v_a_3125_, lean_object* v_a_3126_, lean_object* v_a_3127_, lean_object* v_a_3128_, lean_object* v_a_3129_, lean_object* v_a_3130_, lean_object* v_a_3131_, lean_object* v_a_3132_, lean_object* v_a_3133_){
_start:
{
uint8_t v_eqTrue_boxed_3134_; lean_object* v_res_3135_; 
v_eqTrue_boxed_3134_ = lean_unbox(v_eqTrue_3122_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe(v_e_3121_, v_eqTrue_boxed_3134_, v_a_3123_, v_a_3124_, v_a_3125_, v_a_3126_, v_a_3127_, v_a_3128_, v_a_3129_, v_a_3130_, v_a_3131_, v_a_3132_);
v_res_3135_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3135_, 0, _res.v0);
}
lean_dec(v_a_3132_);
lean_dec_ref(v_a_3131_);
lean_dec(v_a_3130_);
lean_dec_ref(v_a_3129_);
lean_dec(v_a_3128_);
lean_dec_ref(v_a_3127_);
lean_dec(v_a_3126_);
lean_dec_ref(v_a_3125_);
lean_dec(v_a_3124_);
lean_dec(v_a_3123_);
return v_res_3135_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_propagateLe(lean_object* v_e_3141_, uint8_t v_eqTrue_3142_, lean_object* v_a_3143_, lean_object* v_a_3144_, lean_object* v_a_3145_, lean_object* v_a_3146_, lean_object* v_a_3147_, lean_object* v_a_3148_, lean_object* v_a_3149_, lean_object* v_a_3150_, lean_object* v_a_3151_, lean_object* v_a_3152_){
_start:
{
lean_object* v___y_3157_; uint8_t v___y_3158_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getConfig___redArg(v_a_3145_);
v___y_3157_ = _res.v0;
v___y_3158_ = _res.v1;
}
if (v___y_3158_ == 0)
{
uint8_t v_lia_3159_; 
v_lia_3159_ = lean_ctor_get_uint8(v___y_3157_, sizeof(void*)*19 + 25);
lean_dec(v___y_3157_);
if (v_lia_3159_ == 0)
{
lean_object* v___x_3160_; uint8_t v_tag_3161_; 
lean_dec_ref(v_e_3141_);
v___x_3160_ = lean_box(0);
v_tag_3161_ = 0;
struct lean_results_1 _res = {v___x_3160_, v_tag_3161_};
return _res;
}
else
{
lean_object* v___x_3162_; uint8_t v___x_3163_; 
v___x_3162_ = l_Lean_Expr_cleanupAnnotations(v_e_3141_);
v___x_3163_ = l_Lean_Expr_isApp(v___x_3162_);
if (v___x_3163_ == 0)
{
lean_dec_ref(v___x_3162_);
lean_dec_ref(v_e_3141_);
goto v___jp_3154_;
}
else
{
lean_object* v___x_3164_; uint8_t v___x_3165_; 
v___x_3164_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3162_);
lean_dec_ref(v___x_3162_);
v___x_3165_ = l_Lean_Expr_isApp(v___x_3164_);
if (v___x_3165_ == 0)
{
lean_dec_ref(v___x_3164_);
lean_dec_ref(v_e_3141_);
goto v___jp_3154_;
}
else
{
lean_object* v___x_3166_; uint8_t v___x_3167_; 
v___x_3166_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3164_);
lean_dec_ref(v___x_3164_);
v___x_3167_ = l_Lean_Expr_isApp(v___x_3166_);
if (v___x_3167_ == 0)
{
lean_dec_ref(v___x_3166_);
lean_dec_ref(v_e_3141_);
goto v___jp_3154_;
}
else
{
lean_object* v___x_3168_; uint8_t v___x_3169_; 
v___x_3168_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3166_);
lean_dec_ref(v___x_3166_);
v___x_3169_ = l_Lean_Expr_isApp(v___x_3168_);
if (v___x_3169_ == 0)
{
lean_dec_ref(v___x_3168_);
lean_dec_ref(v_e_3141_);
goto v___jp_3154_;
}
else
{
lean_object* v___x_3170_; lean_object* v___x_3171_; uint8_t v___x_3172_; 
v___x_3170_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3168_);
v___x_3171_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe___closed__2));
v___x_3172_ = l_Lean_Expr_isConstOf(v___x_3170_, v___x_3171_);
lean_dec_ref(v___x_3170_);
if (v___x_3172_ == 0)
{
lean_dec_ref(v___x_3168_);
lean_dec_ref(v_e_3141_);
goto v___jp_3154_;
}
else
{
lean_object* v_arg_3173_; lean_object* v___x_3174_; uint8_t v___x_3175_; 
v_arg_3173_ = lean_ctor_get(v___x_3168_, 1);
lean_inc_ref(v_arg_3173_);
lean_dec_ref(v___x_3168_);
v___x_3174_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_propagateLe___closed__0));
v___x_3175_ = l_Lean_Expr_isConstOf(v_arg_3173_, v___x_3174_);
if (v___x_3175_ == 0)
{
lean_object* v___x_3176_; uint8_t v___x_3177_; 
v___x_3176_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_propagateLe___closed__2));
v___x_3177_ = l_Lean_Expr_isConstOf(v_arg_3173_, v___x_3176_);
lean_dec_ref(v_arg_3173_);
if (v___x_3177_ == 0)
{
lean_object* v___x_3178_; uint8_t v_tag_3179_; 
lean_dec_ref(v_e_3141_);
v___x_3178_ = lean_box(0);
v_tag_3179_ = 0;
struct lean_results_1 _res = {v___x_3178_, v_tag_3179_};
return _res;
}
else
{
return l_Lean_Meta_Grind_Arith_Cutsat_propagateIntLe(v_e_3141_, v_eqTrue_3142_, v_a_3143_, v_a_3144_, v_a_3145_, v_a_3146_, v_a_3147_, v_a_3148_, v_a_3149_, v_a_3150_, v_a_3151_, v_a_3152_);
}
}
else
{
lean_dec_ref(v_arg_3173_);
return l_Lean_Meta_Grind_Arith_Cutsat_propagateNatLe(v_e_3141_, v_eqTrue_3142_, v_a_3143_, v_a_3144_, v_a_3145_, v_a_3146_, v_a_3147_, v_a_3148_, v_a_3149_, v_a_3150_, v_a_3151_, v_a_3152_);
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
uint8_t v_tag_3184_; 
lean_dec_ref(v_e_3141_);
v_tag_3184_ = 1;
struct lean_results_1 _res = {v___y_3157_, v_tag_3184_};
return _res;
}
v___jp_3154_:
{
lean_object* v___x_3155_; uint8_t v_tag_3156_; 
v___x_3155_ = lean_box(0);
v_tag_3156_ = 0;
struct lean_results_1 _res = {v___x_3155_, v_tag_3156_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_propagateLe___boxed(lean_object* v_e_3185_, lean_object* v_eqTrue_3186_, lean_object* v_a_3187_, lean_object* v_a_3188_, lean_object* v_a_3189_, lean_object* v_a_3190_, lean_object* v_a_3191_, lean_object* v_a_3192_, lean_object* v_a_3193_, lean_object* v_a_3194_, lean_object* v_a_3195_, lean_object* v_a_3196_, lean_object* v_a_3197_){
_start:
{
uint8_t v_eqTrue_boxed_3198_; lean_object* v_res_3199_; 
v_eqTrue_boxed_3198_ = lean_unbox(v_eqTrue_3186_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_propagateLe(v_e_3185_, v_eqTrue_boxed_3198_, v_a_3187_, v_a_3188_, v_a_3189_, v_a_3190_, v_a_3191_, v_a_3192_, v_a_3193_, v_a_3194_, v_a_3195_, v_a_3196_);
v_res_3199_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3199_, 0, _res.v0);
}
lean_dec(v_a_3196_);
lean_dec_ref(v_a_3195_);
lean_dec(v_a_3194_);
lean_dec_ref(v_a_3193_);
lean_dec(v_a_3192_);
lean_dec_ref(v_a_3191_);
lean_dec(v_a_3190_);
lean_dec_ref(v_a_3189_);
lean_dec(v_a_3188_);
lean_dec(v_a_3187_);
return v_res_3199_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Int_OfNat(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Simp_Arith_Int(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Proof(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_CommRing(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Int_OfNat(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Simp_Arith_Int(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Proof(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_CommRing(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util(uint8_t builtin);
lean_object* initialize_Init_Data_Int_OfNat(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Simp_Arith_Int(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Proof(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_CommRing(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Int_OfNat(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Simp_Arith_Int(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Proof(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_CommRing(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr(builtin);
}
#ifdef __cplusplus
}
#endif
