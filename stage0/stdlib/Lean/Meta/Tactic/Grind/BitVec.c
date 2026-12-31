// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.BitVec
// Imports: import Init.Grind import Init.Data.BitVec.Basic import Lean.Meta.LitValues import Lean.ToExpr import Lean.Meta.Tactic.Grind.Simp public import Lean.Meta.Tactic.Grind.PropagatorAttr import Lean.Util.SafeExponentiation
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
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_getBitVecValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkNatLit(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Goal_getRoot(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_grind_internalize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_mkApp6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_grind_mk_eq_proof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_pushEqCore___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getNatValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_BitVec_rotateRight(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkNumeral(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t l_Lean_isSafeBitVecWidth(lean_object*);
lean_object* l_BitVec_append___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_checkShiftLeft(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_BitVec_shiftLeft(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getRevArg_x21(lean_object*, lean_object*);
lean_object* l_BitVec_extractLsb___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_lxor(lean_object*, lean_object*);
lean_object* l_BitVec_not(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(lean_object*, lean_object*);
lean_object* lean_nat_land(lean_object*, lean_object*);
lean_object* l_BitVec_signExtend(lean_object*, lean_object*, lean_object*);
lean_object* l_BitVec_setWidth(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_lor(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOf(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t l_Nat_testBit(lean_object*, lean_object*);
lean_object* l_Lean_Expr_headBeta(lean_object*);
lean_object* l_Lean_mkLambda(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Expr_constLevels_x21(lean_object*);
lean_object* l_Lean_mkApp5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_BitVec_rotateLeft(lean_object*, lean_object*, lean_object*);
lean_object* l_BitVec_clzFast(lean_object*, lean_object*);
lean_object* l_BitVec_toInt(lean_object*, lean_object*);
lean_object* l_Lean_mkIntLit(lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* l_BitVec_ofNat(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* l_BitVec_replicate(lean_object*, lean_object*, lean_object*);
lean_object* l_BitVec_cpop(lean_object*, lean_object*);
lean_object* l_BitVec_extractLsb_x27___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_BitVec_sshiftRight(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getIntValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_BitVec_ofInt(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "BitVec"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Bool"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(117, 151, 161, 190, 111, 237, 188, 218)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg___closed__3;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(22, 245, 194, 28, 184, 9, 113, 128)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg___closed__5_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg___closed__6;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_getBV_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_getBV_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_getBV_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_getBV_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Grind"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 11, .m_data = "eval_congr₁"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(241, 189, 19, 187, 204, 201, 25, 148)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__3_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__4;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__5;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__6;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__7;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__8_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "refl"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__9_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__8_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__10_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__9_value),LEAN_SCALAR_PTR_LITERAL(72, 6, 107, 181, 0, 125, 21, 187)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__10 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__10_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__11;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binOp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 11, .m_data = "eval_congr₂"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binOp___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binOp___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binOp___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binOp___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binOp___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binOp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binOp___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binOp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(182, 51, 240, 102, 22, 126, 207, 87)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binOp___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binOp___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binOp___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binOp___closed__2;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binOp___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binOp___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binOp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binOp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryBV___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryBV___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryBV(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryBV___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_extendBV___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_extendBV___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_extendBV(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_extendBV___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_extractBV___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_extractBV___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_extractBV(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_extractBV___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binBV___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binBV___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binBV(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binBV___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_shiftBV___lam__0(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_shiftBV___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_shiftBV(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_shiftBV___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_getBitBV___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_getBitBV___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_getBitBV(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_getBitBV___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVNot___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVNot___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateBVNot___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "Complement"};
static const lean_object* l_Lean_Meta_Grind_propagateBVNot___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVNot___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_propagateBVNot___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "complement"};
static const lean_object* l_Lean_Meta_Grind_propagateBVNot___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVNot___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVNot___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateBVNot___closed__0_value),LEAN_SCALAR_PTR_LITERAL(6, 52, 244, 64, 3, 58, 115, 79)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVNot___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBVNot___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateBVNot___closed__1_value),LEAN_SCALAR_PTR_LITERAL(168, 254, 142, 44, 189, 175, 152, 168)}};
static const lean_object* l_Lean_Meta_Grind_propagateBVNot___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVNot___closed__2_value;
static const lean_closure_object l_Lean_Meta_Grind_propagateBVNot___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_propagateBVNot___lam__0___boxed, .m_arity = 12, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_propagateBVNot___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVNot___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVNot(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVNot___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVNot___regBuiltin_Lean_Meta_Grind_propagateBVNot_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_524020944____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVNot___regBuiltin_Lean_Meta_Grind_propagateBVNot_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_524020944____hygCtx___hyg_9____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVClz___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVClz___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateBVClz___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "clz"};
static const lean_object* l_Lean_Meta_Grind_propagateBVClz___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVClz___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVClz___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVClz___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBVClz___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateBVClz___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 156, 207, 111, 211, 81, 174, 218)}};
static const lean_object* l_Lean_Meta_Grind_propagateBVClz___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVClz___closed__1_value;
static const lean_closure_object l_Lean_Meta_Grind_propagateBVClz___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_propagateBVClz___lam__0___boxed, .m_arity = 12, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_propagateBVClz___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVClz___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVClz(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVClz___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVClz___regBuiltin_Lean_Meta_Grind_propagateBVClz_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_3163129259____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVClz___regBuiltin_Lean_Meta_Grind_propagateBVClz_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_3163129259____hygCtx___hyg_9____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVCpop___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVCpop___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateBVCpop___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "cpop"};
static const lean_object* l_Lean_Meta_Grind_propagateBVCpop___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVCpop___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVCpop___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVCpop___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBVCpop___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateBVCpop___closed__0_value),LEAN_SCALAR_PTR_LITERAL(54, 25, 40, 162, 224, 189, 205, 182)}};
static const lean_object* l_Lean_Meta_Grind_propagateBVCpop___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVCpop___closed__1_value;
static const lean_closure_object l_Lean_Meta_Grind_propagateBVCpop___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_propagateBVCpop___lam__0___boxed, .m_arity = 12, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_propagateBVCpop___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVCpop___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVCpop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVCpop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVCpop___regBuiltin_Lean_Meta_Grind_propagateBVCpop_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_4094280043____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVCpop___regBuiltin_Lean_Meta_Grind_propagateBVCpop_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_4094280043____hygCtx___hyg_9____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVMsb___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVMsb___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateBVMsb___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "msb"};
static const lean_object* l_Lean_Meta_Grind_propagateBVMsb___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVMsb___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVMsb___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVMsb___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBVMsb___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateBVMsb___closed__0_value),LEAN_SCALAR_PTR_LITERAL(171, 159, 101, 244, 244, 236, 42, 193)}};
static const lean_object* l_Lean_Meta_Grind_propagateBVMsb___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVMsb___closed__1_value;
static const lean_closure_object l_Lean_Meta_Grind_propagateBVMsb___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_propagateBVMsb___lam__0___boxed, .m_arity = 12, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_propagateBVMsb___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVMsb___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVMsb(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVMsb___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVMsb___regBuiltin_Lean_Meta_Grind_propagateBVMsb_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1379739246____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVMsb___regBuiltin_Lean_Meta_Grind_propagateBVMsb_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1379739246____hygCtx___hyg_9____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVToNat___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVToNat___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateBVToNat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "toNat"};
static const lean_object* l_Lean_Meta_Grind_propagateBVToNat___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVToNat___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVToNat___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVToNat___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBVToNat___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateBVToNat___closed__0_value),LEAN_SCALAR_PTR_LITERAL(142, 44, 53, 46, 180, 233, 253, 99)}};
static const lean_object* l_Lean_Meta_Grind_propagateBVToNat___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVToNat___closed__1_value;
static const lean_closure_object l_Lean_Meta_Grind_propagateBVToNat___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_propagateBVToNat___lam__0___boxed, .m_arity = 12, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_propagateBVToNat___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVToNat___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVToNat(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVToNat___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVToNat___regBuiltin_Lean_Meta_Grind_propagateBVToNat_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1265925494____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVToNat___regBuiltin_Lean_Meta_Grind_propagateBVToNat_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1265925494____hygCtx___hyg_9____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVToInt___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVToInt___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateBVToInt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "toInt"};
static const lean_object* l_Lean_Meta_Grind_propagateBVToInt___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVToInt___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVToInt___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVToInt___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBVToInt___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateBVToInt___closed__0_value),LEAN_SCALAR_PTR_LITERAL(36, 9, 44, 71, 206, 78, 188, 190)}};
static const lean_object* l_Lean_Meta_Grind_propagateBVToInt___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVToInt___closed__1_value;
static const lean_closure_object l_Lean_Meta_Grind_propagateBVToInt___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_propagateBVToInt___lam__0___boxed, .m_arity = 12, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_propagateBVToInt___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVToInt___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVToInt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVToInt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVToInt___regBuiltin_Lean_Meta_Grind_propagateBVToInt_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_2998338308____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVToInt___regBuiltin_Lean_Meta_Grind_propagateBVToInt_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_2998338308____hygCtx___hyg_9____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVOfNat___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVOfNat___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateBVOfNat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ofNat"};
static const lean_object* l_Lean_Meta_Grind_propagateBVOfNat___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVOfNat___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVOfNat___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVOfNat___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBVOfNat___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateBVOfNat___closed__0_value),LEAN_SCALAR_PTR_LITERAL(101, 105, 192, 171, 214, 131, 43, 105)}};
static const lean_object* l_Lean_Meta_Grind_propagateBVOfNat___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVOfNat___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVOfNat(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVOfNat___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVOfNat___regBuiltin_Lean_Meta_Grind_propagateBVOfNat_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1883179728____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVOfNat___regBuiltin_Lean_Meta_Grind_propagateBVOfNat_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1883179728____hygCtx___hyg_9____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVOfInt___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVOfInt___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateBVOfInt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ofInt"};
static const lean_object* l_Lean_Meta_Grind_propagateBVOfInt___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVOfInt___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVOfInt___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVOfInt___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBVOfInt___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateBVOfInt___closed__0_value),LEAN_SCALAR_PTR_LITERAL(247, 33, 171, 14, 158, 104, 202, 91)}};
static const lean_object* l_Lean_Meta_Grind_propagateBVOfInt___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVOfInt___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVOfInt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVOfInt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVOfInt___regBuiltin_Lean_Meta_Grind_propagateBVOfInt_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_4268766526____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVOfInt___regBuiltin_Lean_Meta_Grind_propagateBVOfInt_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_4268766526____hygCtx___hyg_9____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVSetWidth___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVSetWidth___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateBVSetWidth___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "setWidth"};
static const lean_object* l_Lean_Meta_Grind_propagateBVSetWidth___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVSetWidth___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVSetWidth___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVSetWidth___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBVSetWidth___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateBVSetWidth___closed__0_value),LEAN_SCALAR_PTR_LITERAL(156, 6, 252, 142, 19, 176, 54, 12)}};
static const lean_object* l_Lean_Meta_Grind_propagateBVSetWidth___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVSetWidth___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVSetWidth(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVSetWidth___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVSetWidth___regBuiltin_Lean_Meta_Grind_propagateBVSetWidth_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_860079827____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVSetWidth___regBuiltin_Lean_Meta_Grind_propagateBVSetWidth_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_860079827____hygCtx___hyg_9____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVSignExtend___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVSignExtend___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateBVSignExtend___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "signExtend"};
static const lean_object* l_Lean_Meta_Grind_propagateBVSignExtend___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVSignExtend___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVSignExtend___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVSignExtend___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBVSignExtend___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateBVSignExtend___closed__0_value),LEAN_SCALAR_PTR_LITERAL(27, 113, 32, 164, 54, 200, 3, 175)}};
static const lean_object* l_Lean_Meta_Grind_propagateBVSignExtend___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVSignExtend___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVSignExtend(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVSignExtend___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVSignExtend___regBuiltin_Lean_Meta_Grind_propagateBVSignExtend_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_3709470554____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVSignExtend___regBuiltin_Lean_Meta_Grind_propagateBVSignExtend_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_3709470554____hygCtx___hyg_9____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVExtractLsb_x27___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVExtractLsb_x27___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateBVExtractLsb_x27___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "extractLsb'"};
static const lean_object* l_Lean_Meta_Grind_propagateBVExtractLsb_x27___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVExtractLsb_x27___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVExtractLsb_x27___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVExtractLsb_x27___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBVExtractLsb_x27___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateBVExtractLsb_x27___closed__0_value),LEAN_SCALAR_PTR_LITERAL(47, 201, 218, 12, 248, 124, 75, 23)}};
static const lean_object* l_Lean_Meta_Grind_propagateBVExtractLsb_x27___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVExtractLsb_x27___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVExtractLsb_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVExtractLsb_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVExtractLsb_x27___regBuiltin_Lean_Meta_Grind_propagateBVExtractLsb_x27_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_2693654335____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVExtractLsb_x27___regBuiltin_Lean_Meta_Grind_propagateBVExtractLsb_x27_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_2693654335____hygCtx___hyg_9____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVExtractLsb___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVExtractLsb___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateBVExtractLsb___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "extractLsb"};
static const lean_object* l_Lean_Meta_Grind_propagateBVExtractLsb___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVExtractLsb___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVExtractLsb___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVExtractLsb___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBVExtractLsb___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateBVExtractLsb___closed__0_value),LEAN_SCALAR_PTR_LITERAL(37, 192, 253, 234, 186, 255, 105, 184)}};
static const lean_object* l_Lean_Meta_Grind_propagateBVExtractLsb___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVExtractLsb___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVExtractLsb(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVExtractLsb___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVExtractLsb___regBuiltin_Lean_Meta_Grind_propagateBVExtractLsb_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_2382349498____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVExtractLsb___regBuiltin_Lean_Meta_Grind_propagateBVExtractLsb_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_2382349498____hygCtx___hyg_9____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVReplicate___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVReplicate___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateBVReplicate___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "replicate"};
static const lean_object* l_Lean_Meta_Grind_propagateBVReplicate___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVReplicate___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVReplicate___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVReplicate___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBVReplicate___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateBVReplicate___closed__0_value),LEAN_SCALAR_PTR_LITERAL(234, 123, 74, 120, 175, 214, 39, 20)}};
static const lean_object* l_Lean_Meta_Grind_propagateBVReplicate___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVReplicate___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVReplicate(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVReplicate___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVReplicate___regBuiltin_Lean_Meta_Grind_propagateBVReplicate_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_281236239____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVReplicate___regBuiltin_Lean_Meta_Grind_propagateBVReplicate_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_281236239____hygCtx___hyg_9____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVAnd___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVAnd___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateBVAnd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HAnd"};
static const lean_object* l_Lean_Meta_Grind_propagateBVAnd___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVAnd___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_propagateBVAnd___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hAnd"};
static const lean_object* l_Lean_Meta_Grind_propagateBVAnd___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVAnd___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVAnd___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateBVAnd___closed__0_value),LEAN_SCALAR_PTR_LITERAL(222, 205, 8, 181, 48, 134, 168, 175)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVAnd___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBVAnd___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateBVAnd___closed__1_value),LEAN_SCALAR_PTR_LITERAL(54, 171, 107, 112, 94, 43, 106, 200)}};
static const lean_object* l_Lean_Meta_Grind_propagateBVAnd___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVAnd___closed__2_value;
static const lean_closure_object l_Lean_Meta_Grind_propagateBVAnd___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_propagateBVAnd___lam__0___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_propagateBVAnd___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVAnd___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVAnd(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVAnd___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVAnd___regBuiltin_Lean_Meta_Grind_propagateBVAnd_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_317501673____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVAnd___regBuiltin_Lean_Meta_Grind_propagateBVAnd_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_317501673____hygCtx___hyg_9____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVOr___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVOr___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateBVOr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "HOr"};
static const lean_object* l_Lean_Meta_Grind_propagateBVOr___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVOr___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_propagateBVOr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "hOr"};
static const lean_object* l_Lean_Meta_Grind_propagateBVOr___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVOr___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVOr___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateBVOr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(145, 77, 185, 226, 52, 149, 89, 139)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVOr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBVOr___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateBVOr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(45, 86, 165, 237, 21, 139, 25, 132)}};
static const lean_object* l_Lean_Meta_Grind_propagateBVOr___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVOr___closed__2_value;
static const lean_closure_object l_Lean_Meta_Grind_propagateBVOr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_propagateBVOr___lam__0___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_propagateBVOr___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVOr___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVOr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVOr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVOr___regBuiltin_Lean_Meta_Grind_propagateBVOr_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_4272827602____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVOr___regBuiltin_Lean_Meta_Grind_propagateBVOr_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_4272827602____hygCtx___hyg_9____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVXor___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVXor___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateBVXor___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HXor"};
static const lean_object* l_Lean_Meta_Grind_propagateBVXor___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVXor___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_propagateBVXor___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hXor"};
static const lean_object* l_Lean_Meta_Grind_propagateBVXor___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVXor___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVXor___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateBVXor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(92, 198, 212, 133, 26, 7, 147, 78)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVXor___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBVXor___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateBVXor___closed__1_value),LEAN_SCALAR_PTR_LITERAL(109, 159, 33, 254, 118, 42, 120, 166)}};
static const lean_object* l_Lean_Meta_Grind_propagateBVXor___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVXor___closed__2_value;
static const lean_closure_object l_Lean_Meta_Grind_propagateBVXor___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_propagateBVXor___lam__0___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_propagateBVXor___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVXor___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVXor(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVXor___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVXor___regBuiltin_Lean_Meta_Grind_propagateBVXor_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1120302969____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVXor___regBuiltin_Lean_Meta_Grind_propagateBVXor_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1120302969____hygCtx___hyg_9____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVAppend___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVAppend___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateBVAppend___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "HAppend"};
static const lean_object* l_Lean_Meta_Grind_propagateBVAppend___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVAppend___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_propagateBVAppend___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "hAppend"};
static const lean_object* l_Lean_Meta_Grind_propagateBVAppend___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVAppend___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVAppend___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateBVAppend___closed__0_value),LEAN_SCALAR_PTR_LITERAL(137, 35, 233, 160, 196, 216, 250, 31)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVAppend___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBVAppend___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateBVAppend___closed__1_value),LEAN_SCALAR_PTR_LITERAL(181, 97, 51, 176, 35, 131, 5, 233)}};
static const lean_object* l_Lean_Meta_Grind_propagateBVAppend___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVAppend___closed__2_value;
static const lean_closure_object l_Lean_Meta_Grind_propagateBVAppend___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_propagateBVAppend___lam__0___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_propagateBVAppend___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVAppend___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVAppend(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVAppend___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVAppend___regBuiltin_Lean_Meta_Grind_propagateBVAppend_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1194477106____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVAppend___regBuiltin_Lean_Meta_Grind_propagateBVAppend_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1194477106____hygCtx___hyg_9____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVShiftLeft___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVShiftLeft___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateBVShiftLeft___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "shiftLeft"};
static const lean_object* l_Lean_Meta_Grind_propagateBVShiftLeft___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVShiftLeft___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVShiftLeft___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVShiftLeft___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBVShiftLeft___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateBVShiftLeft___closed__0_value),LEAN_SCALAR_PTR_LITERAL(110, 17, 136, 59, 111, 1, 62, 62)}};
static const lean_object* l_Lean_Meta_Grind_propagateBVShiftLeft___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVShiftLeft___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVShiftLeft(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVShiftLeft___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVShiftLeft___regBuiltin_Lean_Meta_Grind_propagateBVShiftLeft_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_3514232501____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVShiftLeft___regBuiltin_Lean_Meta_Grind_propagateBVShiftLeft_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_3514232501____hygCtx___hyg_9____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVUShiftRight___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVUShiftRight___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateBVUShiftRight___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "ushiftRight"};
static const lean_object* l_Lean_Meta_Grind_propagateBVUShiftRight___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVUShiftRight___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVUShiftRight___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVUShiftRight___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBVUShiftRight___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateBVUShiftRight___closed__0_value),LEAN_SCALAR_PTR_LITERAL(174, 43, 145, 207, 67, 123, 27, 127)}};
static const lean_object* l_Lean_Meta_Grind_propagateBVUShiftRight___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVUShiftRight___closed__1_value;
static const lean_closure_object l_Lean_Meta_Grind_propagateBVUShiftRight___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_propagateBVUShiftRight___lam__0___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_propagateBVUShiftRight___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVUShiftRight___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVUShiftRight(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVUShiftRight___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVUShiftRight___regBuiltin_Lean_Meta_Grind_propagateBVUShiftRight_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1878785357____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVUShiftRight___regBuiltin_Lean_Meta_Grind_propagateBVUShiftRight_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1878785357____hygCtx___hyg_9____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVSShiftRight___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVSShiftRight___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateBVSShiftRight___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "sshiftRight"};
static const lean_object* l_Lean_Meta_Grind_propagateBVSShiftRight___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVSShiftRight___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVSShiftRight___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVSShiftRight___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBVSShiftRight___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateBVSShiftRight___closed__0_value),LEAN_SCALAR_PTR_LITERAL(206, 65, 29, 246, 207, 155, 165, 148)}};
static const lean_object* l_Lean_Meta_Grind_propagateBVSShiftRight___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVSShiftRight___closed__1_value;
static const lean_closure_object l_Lean_Meta_Grind_propagateBVSShiftRight___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_propagateBVSShiftRight___lam__0___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_propagateBVSShiftRight___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVSShiftRight___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVSShiftRight(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVSShiftRight___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVSShiftRight___regBuiltin_Lean_Meta_Grind_propagateBVSShiftRight_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_3342532823____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVSShiftRight___regBuiltin_Lean_Meta_Grind_propagateBVSShiftRight_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_3342532823____hygCtx___hyg_9____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVRotateLeft___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVRotateLeft___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateBVRotateLeft___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "rotateLeft"};
static const lean_object* l_Lean_Meta_Grind_propagateBVRotateLeft___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVRotateLeft___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVRotateLeft___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVRotateLeft___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBVRotateLeft___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateBVRotateLeft___closed__0_value),LEAN_SCALAR_PTR_LITERAL(125, 181, 93, 155, 164, 43, 234, 184)}};
static const lean_object* l_Lean_Meta_Grind_propagateBVRotateLeft___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVRotateLeft___closed__1_value;
static const lean_closure_object l_Lean_Meta_Grind_propagateBVRotateLeft___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_propagateBVRotateLeft___lam__0___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_propagateBVRotateLeft___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVRotateLeft___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVRotateLeft(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVRotateLeft___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVRotateLeft___regBuiltin_Lean_Meta_Grind_propagateBVRotateLeft_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1541346404____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVRotateLeft___regBuiltin_Lean_Meta_Grind_propagateBVRotateLeft_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1541346404____hygCtx___hyg_9____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVRotateRight___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVRotateRight___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateBVRotateRight___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "rotateRight"};
static const lean_object* l_Lean_Meta_Grind_propagateBVRotateRight___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVRotateRight___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVRotateRight___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVRotateRight___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBVRotateRight___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateBVRotateRight___closed__0_value),LEAN_SCALAR_PTR_LITERAL(208, 30, 240, 114, 51, 110, 152, 157)}};
static const lean_object* l_Lean_Meta_Grind_propagateBVRotateRight___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVRotateRight___closed__1_value;
static const lean_closure_object l_Lean_Meta_Grind_propagateBVRotateRight___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_propagateBVRotateRight___lam__0___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_propagateBVRotateRight___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVRotateRight___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVRotateRight(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVRotateRight___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVRotateRight___regBuiltin_Lean_Meta_Grind_propagateBVRotateRight_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_2456321972____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVRotateRight___regBuiltin_Lean_Meta_Grind_propagateBVRotateRight_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_2456321972____hygCtx___hyg_9____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_hShiftBV___lam__0(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_hShiftBV___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_hShiftBV(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_hShiftBV___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVHShiftLeft___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVHShiftLeft___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateBVHShiftLeft___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "HShiftLeft"};
static const lean_object* l_Lean_Meta_Grind_propagateBVHShiftLeft___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVHShiftLeft___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_propagateBVHShiftLeft___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "hShiftLeft"};
static const lean_object* l_Lean_Meta_Grind_propagateBVHShiftLeft___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVHShiftLeft___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVHShiftLeft___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateBVHShiftLeft___closed__0_value),LEAN_SCALAR_PTR_LITERAL(215, 217, 51, 89, 252, 54, 156, 169)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVHShiftLeft___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBVHShiftLeft___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateBVHShiftLeft___closed__1_value),LEAN_SCALAR_PTR_LITERAL(181, 245, 218, 3, 224, 235, 179, 59)}};
static const lean_object* l_Lean_Meta_Grind_propagateBVHShiftLeft___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVHShiftLeft___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVHShiftLeft(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVHShiftLeft___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVHShiftLeft___regBuiltin_Lean_Meta_Grind_propagateBVHShiftLeft_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_3470952822____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVHShiftLeft___regBuiltin_Lean_Meta_Grind_propagateBVHShiftLeft_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_3470952822____hygCtx___hyg_9____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVHShiftRight___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVHShiftRight___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateBVHShiftRight___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "HShiftRight"};
static const lean_object* l_Lean_Meta_Grind_propagateBVHShiftRight___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVHShiftRight___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_propagateBVHShiftRight___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "hShiftRight"};
static const lean_object* l_Lean_Meta_Grind_propagateBVHShiftRight___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVHShiftRight___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVHShiftRight___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateBVHShiftRight___closed__0_value),LEAN_SCALAR_PTR_LITERAL(123, 35, 163, 146, 1, 76, 65, 75)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVHShiftRight___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBVHShiftRight___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateBVHShiftRight___closed__1_value),LEAN_SCALAR_PTR_LITERAL(52, 65, 204, 240, 51, 126, 9, 157)}};
static const lean_object* l_Lean_Meta_Grind_propagateBVHShiftRight___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVHShiftRight___closed__2_value;
static const lean_closure_object l_Lean_Meta_Grind_propagateBVHShiftRight___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_propagateBVHShiftRight___lam__0___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_propagateBVHShiftRight___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVHShiftRight___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVHShiftRight(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVHShiftRight___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVHShiftRight___regBuiltin_Lean_Meta_Grind_propagateBVHShiftRight_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1131064821____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVHShiftRight___regBuiltin_Lean_Meta_Grind_propagateBVHShiftRight_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1131064821____hygCtx___hyg_9____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVGetLsbD___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVGetLsbD___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateBVGetLsbD___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "getLsbD"};
static const lean_object* l_Lean_Meta_Grind_propagateBVGetLsbD___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVGetLsbD___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVGetLsbD___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVGetLsbD___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBVGetLsbD___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateBVGetLsbD___closed__0_value),LEAN_SCALAR_PTR_LITERAL(201, 206, 226, 96, 197, 228, 245, 77)}};
static const lean_object* l_Lean_Meta_Grind_propagateBVGetLsbD___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVGetLsbD___closed__1_value;
static const lean_closure_object l_Lean_Meta_Grind_propagateBVGetLsbD___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_propagateBVGetLsbD___lam__0___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_propagateBVGetLsbD___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVGetLsbD___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVGetLsbD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVGetLsbD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVGetLsbD___regBuiltin_Lean_Meta_Grind_propagateBVGetLsbD_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1075602488____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVGetLsbD___regBuiltin_Lean_Meta_Grind_propagateBVGetLsbD_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1075602488____hygCtx___hyg_9____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVGetMsbD___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVGetMsbD___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateBVGetMsbD___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "getMsbD"};
static const lean_object* l_Lean_Meta_Grind_propagateBVGetMsbD___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVGetMsbD___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVGetMsbD___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVGetMsbD___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBVGetMsbD___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateBVGetMsbD___closed__0_value),LEAN_SCALAR_PTR_LITERAL(50, 67, 87, 86, 230, 172, 21, 28)}};
static const lean_object* l_Lean_Meta_Grind_propagateBVGetMsbD___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVGetMsbD___closed__1_value;
static const lean_closure_object l_Lean_Meta_Grind_propagateBVGetMsbD___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_propagateBVGetMsbD___lam__0___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_propagateBVGetMsbD___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVGetMsbD___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVGetMsbD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVGetMsbD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVGetMsbD___regBuiltin_Lean_Meta_Grind_propagateBVGetMsbD_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1507361668____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVGetMsbD___regBuiltin_Lean_Meta_Grind_propagateBVGetMsbD_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1507361668____hygCtx___hyg_9____boxed(lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateBVGetElem___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "GetElem"};
static const lean_object* l_Lean_Meta_Grind_propagateBVGetElem___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVGetElem___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_propagateBVGetElem___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "getElem"};
static const lean_object* l_Lean_Meta_Grind_propagateBVGetElem___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVGetElem___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVGetElem___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateBVGetElem___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 233, 51, 226, 114, 128, 218, 11)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVGetElem___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBVGetElem___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateBVGetElem___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 164, 165, 74, 8, 252, 37, 122)}};
static const lean_object* l_Lean_Meta_Grind_propagateBVGetElem___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVGetElem___closed__2_value;
static const lean_string_object l_Lean_Meta_Grind_propagateBVGetElem___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "instGetElemNatBoolLt"};
static const lean_object* l_Lean_Meta_Grind_propagateBVGetElem___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVGetElem___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVGetElem___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVGetElem___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBVGetElem___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateBVGetElem___closed__3_value),LEAN_SCALAR_PTR_LITERAL(185, 53, 23, 137, 179, 122, 210, 184)}};
static const lean_object* l_Lean_Meta_Grind_propagateBVGetElem___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVGetElem___closed__4_value;
static const lean_string_object l_Lean_Meta_Grind_propagateBVGetElem___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "w"};
static const lean_object* l_Lean_Meta_Grind_propagateBVGetElem___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVGetElem___closed__5_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVGetElem___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateBVGetElem___closed__5_value),LEAN_SCALAR_PTR_LITERAL(238, 128, 149, 182, 175, 207, 218, 129)}};
static const lean_object* l_Lean_Meta_Grind_propagateBVGetElem___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVGetElem___closed__6_value;
static const lean_string_object l_Lean_Meta_Grind_propagateBVGetElem___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "getElem_congr"};
static const lean_object* l_Lean_Meta_Grind_propagateBVGetElem___closed__7 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVGetElem___closed__7_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVGetElem___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVGetElem___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBVGetElem___closed__8_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateBVGetElem___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateBVGetElem___closed__8_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateBVGetElem___closed__7_value),LEAN_SCALAR_PTR_LITERAL(245, 93, 18, 95, 170, 237, 152, 145)}};
static const lean_object* l_Lean_Meta_Grind_propagateBVGetElem___closed__8 = (const lean_object*)&l_Lean_Meta_Grind_propagateBVGetElem___closed__8_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVGetElem(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVGetElem___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVGetElem___regBuiltin_Lean_Meta_Grind_propagateBVGetElem_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_2454187461____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVGetElem___regBuiltin_Lean_Meta_Grind_propagateBVGetElem_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_2454187461____hygCtx___hyg_9____boxed(lean_object*);
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg___closed__2(void){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_4_ = lean_box(0);
v___x_5_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg___closed__1));
v___x_6_ = l_Lean_mkConst(v___x_5_, v___x_4_);
return v___x_6_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg(lean_object* v_n_7_, lean_object* v_v_8_, lean_object* v_a_9_, lean_object* v_a_10_, lean_object* v_a_11_, lean_object* v_a_12_, lean_object* v_a_13_, lean_object* v_a_14_){
_start:
{
lean_object* v___x_16_; lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v___y_19_; uint8_t v___y_20_; 
v___x_16_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg___closed__2, &l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg___closed__2);
v___x_17_ = l_Lean_mkNatLit(v_n_7_);
v___x_18_ = l_Lean_Expr_app___override(v___x_16_, v___x_17_);
{
struct lean_results_1 _res = l_Lean_Meta_mkNumeral(v___x_18_, v_v_8_, v_a_11_, v_a_12_, v_a_13_, v_a_14_);
v___y_19_ = _res.v0;
v___y_20_ = _res.v1;
}
if (v___y_20_ == 0)
{
return l_Lean_Meta_Sym_shareCommon(v___y_19_, v_a_9_, v_a_10_, v_a_11_, v_a_12_, v_a_13_, v_a_14_);
}
else
{
struct lean_results_1 _res = {v___y_19_, v___y_20_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg___boxed(lean_object* v_n_23_, lean_object* v_v_24_, lean_object* v_a_25_, lean_object* v_a_26_, lean_object* v_a_27_, lean_object* v_a_28_, lean_object* v_a_29_, lean_object* v_a_30_, lean_object* v_a_31_){
_start:
{
lean_object* v_res_32_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg(v_n_23_, v_v_24_, v_a_25_, v_a_26_, v_a_27_, v_a_28_, v_a_29_, v_a_30_);
v_res_32_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_32_, 0, _res.v0);
}
lean_dec(v_a_30_);
lean_dec_ref(v_a_29_);
lean_dec(v_a_28_);
lean_dec_ref(v_a_27_);
lean_dec(v_a_26_);
lean_dec_ref(v_a_25_);
return v_res_32_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit(lean_object* v_n_33_, lean_object* v_v_34_, lean_object* v_a_35_, lean_object* v_a_36_, lean_object* v_a_37_, lean_object* v_a_38_, lean_object* v_a_39_, lean_object* v_a_40_, lean_object* v_a_41_, lean_object* v_a_42_, lean_object* v_a_43_, lean_object* v_a_44_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg(v_n_33_, v_v_34_, v_a_39_, v_a_40_, v_a_41_, v_a_42_, v_a_43_, v_a_44_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___boxed(lean_object* v_n_48_, lean_object* v_v_49_, lean_object* v_a_50_, lean_object* v_a_51_, lean_object* v_a_52_, lean_object* v_a_53_, lean_object* v_a_54_, lean_object* v_a_55_, lean_object* v_a_56_, lean_object* v_a_57_, lean_object* v_a_58_, lean_object* v_a_59_, lean_object* v_a_60_){
_start:
{
lean_object* v_res_61_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit(v_n_48_, v_v_49_, v_a_50_, v_a_51_, v_a_52_, v_a_53_, v_a_54_, v_a_55_, v_a_56_, v_a_57_, v_a_58_, v_a_59_);
v_res_61_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_61_, 0, _res.v0);
}
lean_dec(v_a_59_);
lean_dec_ref(v_a_58_);
lean_dec(v_a_57_);
lean_dec_ref(v_a_56_);
lean_dec(v_a_55_);
lean_dec_ref(v_a_54_);
lean_dec(v_a_53_);
lean_dec_ref(v_a_52_);
lean_dec(v_a_51_);
lean_dec(v_a_50_);
return v_res_61_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg___closed__3(void){
_start:
{
lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v___x_69_; 
v___x_67_ = lean_box(0);
v___x_68_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg___closed__2));
v___x_69_ = l_Lean_mkConst(v___x_68_, v___x_67_);
return v___x_69_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg___closed__6(void){
_start:
{
lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; 
v___x_74_ = lean_box(0);
v___x_75_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg___closed__5));
v___x_76_ = l_Lean_mkConst(v___x_75_, v___x_74_);
return v___x_76_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg(uint8_t v_b_77_, lean_object* v_a_78_, lean_object* v_a_79_, lean_object* v_a_80_, lean_object* v_a_81_, lean_object* v_a_82_, lean_object* v_a_83_){
_start:
{
if (v_b_77_ == 0)
{
lean_object* v___x_85_; 
v___x_85_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg___closed__3, &l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg___closed__3);
return l_Lean_Meta_Sym_shareCommon(v___x_85_, v_a_78_, v_a_79_, v_a_80_, v_a_81_, v_a_82_, v_a_83_);
}
else
{
lean_object* v___x_88_; 
v___x_88_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg___closed__6, &l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg___closed__6_once, _init_l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg___closed__6);
return l_Lean_Meta_Sym_shareCommon(v___x_88_, v_a_78_, v_a_79_, v_a_80_, v_a_81_, v_a_82_, v_a_83_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg___boxed(lean_object* v_b_91_, lean_object* v_a_92_, lean_object* v_a_93_, lean_object* v_a_94_, lean_object* v_a_95_, lean_object* v_a_96_, lean_object* v_a_97_, lean_object* v_a_98_){
_start:
{
uint8_t v_b_boxed_99_; lean_object* v_res_100_; 
v_b_boxed_99_ = lean_unbox(v_b_91_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg(v_b_boxed_99_, v_a_92_, v_a_93_, v_a_94_, v_a_95_, v_a_96_, v_a_97_);
v_res_100_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_100_, 0, _res.v0);
}
lean_dec(v_a_97_);
lean_dec_ref(v_a_96_);
lean_dec(v_a_95_);
lean_dec_ref(v_a_94_);
lean_dec(v_a_93_);
lean_dec_ref(v_a_92_);
return v_res_100_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit(uint8_t v_b_101_, lean_object* v_a_102_, lean_object* v_a_103_, lean_object* v_a_104_, lean_object* v_a_105_, lean_object* v_a_106_, lean_object* v_a_107_, lean_object* v_a_108_, lean_object* v_a_109_, lean_object* v_a_110_, lean_object* v_a_111_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg(v_b_101_, v_a_106_, v_a_107_, v_a_108_, v_a_109_, v_a_110_, v_a_111_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___boxed(lean_object* v_b_115_, lean_object* v_a_116_, lean_object* v_a_117_, lean_object* v_a_118_, lean_object* v_a_119_, lean_object* v_a_120_, lean_object* v_a_121_, lean_object* v_a_122_, lean_object* v_a_123_, lean_object* v_a_124_, lean_object* v_a_125_, lean_object* v_a_126_){
_start:
{
uint8_t v_b_boxed_127_; lean_object* v_res_128_; 
v_b_boxed_127_ = lean_unbox(v_b_115_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit(v_b_boxed_127_, v_a_116_, v_a_117_, v_a_118_, v_a_119_, v_a_120_, v_a_121_, v_a_122_, v_a_123_, v_a_124_, v_a_125_);
v_res_128_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_128_, 0, _res.v0);
}
lean_dec(v_a_125_);
lean_dec_ref(v_a_124_);
lean_dec(v_a_123_);
lean_dec_ref(v_a_122_);
lean_dec(v_a_121_);
lean_dec_ref(v_a_120_);
lean_dec(v_a_119_);
lean_dec_ref(v_a_118_);
lean_dec(v_a_117_);
lean_dec(v_a_116_);
return v_res_128_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_getBV_x3f___redArg(lean_object* v_x_129_, lean_object* v_a_130_, lean_object* v_a_131_, lean_object* v_a_132_, lean_object* v_a_133_, lean_object* v_a_134_){
_start:
{
lean_object* v___x_136_; lean_object* v___y_137_; uint8_t v___y_138_; 
v___x_136_ = lean_st_ref_get(v_a_130_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getRoot(v___x_136_, v_x_129_, v_a_131_, v_a_132_, v_a_133_, v_a_134_);
v___y_137_ = _res.v0;
v___y_138_ = _res.v1;
}
lean_dec(v___x_136_);
if (v___y_138_ == 0)
{
return l_Lean_Meta_getBitVecValue_x3f(v___y_137_, v_a_131_, v_a_132_, v_a_133_, v_a_134_);
}
else
{
uint8_t v_tag_141_; 
v_tag_141_ = 1;
struct lean_results_1 _res = {v___y_137_, v_tag_141_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_getBV_x3f___redArg___boxed(lean_object* v_x_142_, lean_object* v_a_143_, lean_object* v_a_144_, lean_object* v_a_145_, lean_object* v_a_146_, lean_object* v_a_147_, lean_object* v_a_148_){
_start:
{
lean_object* v_res_149_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_getBV_x3f___redArg(v_x_142_, v_a_143_, v_a_144_, v_a_145_, v_a_146_, v_a_147_);
v_res_149_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_149_, 0, _res.v0);
}
lean_dec(v_a_147_);
lean_dec_ref(v_a_146_);
lean_dec(v_a_145_);
lean_dec_ref(v_a_144_);
lean_dec(v_a_143_);
return v_res_149_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_getBV_x3f(lean_object* v_x_150_, lean_object* v_a_151_, lean_object* v_a_152_, lean_object* v_a_153_, lean_object* v_a_154_, lean_object* v_a_155_, lean_object* v_a_156_, lean_object* v_a_157_, lean_object* v_a_158_, lean_object* v_a_159_, lean_object* v_a_160_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_getBV_x3f___redArg(v_x_150_, v_a_151_, v_a_157_, v_a_158_, v_a_159_, v_a_160_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_getBV_x3f___boxed(lean_object* v_x_164_, lean_object* v_a_165_, lean_object* v_a_166_, lean_object* v_a_167_, lean_object* v_a_168_, lean_object* v_a_169_, lean_object* v_a_170_, lean_object* v_a_171_, lean_object* v_a_172_, lean_object* v_a_173_, lean_object* v_a_174_, lean_object* v_a_175_){
_start:
{
lean_object* v_res_176_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_getBV_x3f(v_x_164_, v_a_165_, v_a_166_, v_a_167_, v_a_168_, v_a_169_, v_a_170_, v_a_171_, v_a_172_, v_a_173_, v_a_174_);
v_res_176_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_176_, 0, _res.v0);
}
lean_dec(v_a_174_);
lean_dec_ref(v_a_173_);
lean_dec(v_a_172_);
lean_dec_ref(v_a_171_);
lean_dec(v_a_170_);
lean_dec_ref(v_a_169_);
lean_dec(v_a_168_);
lean_dec_ref(v_a_167_);
lean_dec(v_a_166_);
lean_dec(v_a_165_);
return v_res_176_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__4(void){
_start:
{
lean_object* v___x_184_; lean_object* v___x_185_; 
v___x_184_ = lean_unsigned_to_nat(1u);
v___x_185_ = l_Lean_Level_ofNat(v___x_184_);
return v___x_185_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__5(void){
_start:
{
lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; 
v___x_186_ = lean_box(0);
v___x_187_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__4, &l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__4);
v___x_188_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_188_, 0, v___x_187_);
lean_ctor_set(v___x_188_, 1, v___x_186_);
return v___x_188_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__6(void){
_start:
{
lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v___x_191_; 
v___x_189_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__5, &l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__5_once, _init_l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__5);
v___x_190_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__4, &l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__4);
v___x_191_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_191_, 0, v___x_190_);
lean_ctor_set(v___x_191_, 1, v___x_189_);
return v___x_191_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__7(void){
_start:
{
lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v___x_194_; 
v___x_192_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__6, &l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__6_once, _init_l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__6);
v___x_193_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__3));
v___x_194_ = l_Lean_mkConst(v___x_193_, v___x_192_);
return v___x_194_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__11(void){
_start:
{
lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; 
v___x_200_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__5, &l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__5_once, _init_l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__5);
v___x_201_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__10));
v___x_202_ = l_Lean_mkConst(v___x_201_, v___x_200_);
return v___x_202_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp(lean_object* v_e_203_, lean_object* v_eval_204_, lean_object* v_a_205_, lean_object* v_a_206_, lean_object* v_a_207_, lean_object* v_a_208_, lean_object* v_a_209_, lean_object* v_a_210_, lean_object* v_a_211_, lean_object* v_a_212_, lean_object* v_a_213_, lean_object* v_a_214_){
_start:
{
lean_object* v_a_216_; lean_object* v___x_217_; lean_object* v___y_218_; uint8_t v___y_219_; 
v_a_216_ = l_Lean_Expr_appArg_x21(v_e_203_);
v___x_217_ = lean_st_ref_get(v_a_205_);
lean_inc_ref(v_a_216_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getRoot(v___x_217_, v_a_216_, v_a_211_, v_a_212_, v_a_213_, v_a_214_);
v___y_218_ = _res.v0;
v___y_219_ = _res.v1;
}
lean_dec(v___x_217_);
if (v___y_219_ == 0)
{
lean_object* v___x_220_; 
lean_inc(v_a_214_);
lean_inc_ref(v_a_213_);
lean_inc(v_a_212_);
lean_inc_ref(v_a_211_);
lean_inc(v_a_210_);
lean_inc_ref(v_a_209_);
lean_inc(v_a_208_);
lean_inc_ref(v_a_207_);
lean_inc(v_a_206_);
lean_inc(v_a_205_);
lean_inc(v___y_218_);
v___x_220_ = lean_apply_12(v_eval_204_, v___y_218_, v_a_205_, v_a_206_, v_a_207_, v_a_208_, v_a_209_, v_a_210_, v_a_211_, v_a_212_, v_a_213_, v_a_214_, lean_box(0));
if (lean_ptr_tag(v___x_220_) == 0)
{
lean_object* v_a_221_; 
v_a_221_ = lean_ctor_get(v___x_220_, 0);
lean_inc(v_a_221_);
lean_dec_ref_known(v___x_220_, 1);
if (lean_obj_tag(v_a_221_) == 1)
{
lean_object* v_val_222_; lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; 
v_val_222_ = lean_ctor_get(v_a_221_, 0);
lean_inc_n(v_val_222_, 2);
lean_dec_ref_known(v_a_221_, 1);
v___x_223_ = lean_unsigned_to_nat(0u);
v___x_224_ = lean_box(0);
v___x_225_ = lean_grind_internalize(v_val_222_, v___x_223_, v___x_224_, v_a_205_, v_a_206_, v_a_207_, v_a_208_, v_a_209_, v_a_210_, v_a_211_, v_a_212_, v_a_213_, v_a_214_);
if (lean_ptr_tag(v___x_225_) == 0)
{
lean_object* v___x_226_; 
lean_dec_ref_known(v___x_225_, 1);
lean_inc_ref(v_e_203_);
v___x_226_ = lean_infer_type(v_e_203_, v_a_211_, v_a_212_, v_a_213_, v_a_214_);
if (lean_ptr_tag(v___x_226_) == 0)
{
lean_object* v_a_227_; lean_object* v___x_228_; 
v_a_227_ = lean_ctor_get(v___x_226_, 0);
lean_inc(v_a_227_);
lean_dec_ref_known(v___x_226_, 1);
lean_inc_ref(v_a_216_);
v___x_228_ = lean_infer_type(v_a_216_, v_a_211_, v_a_212_, v_a_213_, v_a_214_);
if (lean_ptr_tag(v___x_228_) == 0)
{
lean_object* v_a_229_; lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_233_; 
v_a_229_ = lean_ctor_get(v___x_228_, 0);
lean_inc(v_a_229_);
lean_dec_ref_known(v___x_228_, 1);
v___x_230_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__7, &l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__7_once, _init_l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__7);
v___x_231_ = l_Lean_Expr_appFn_x21(v_e_203_);
lean_inc(v_val_222_);
lean_inc(v___y_218_);
lean_inc_ref(v_a_216_);
lean_inc(v_a_227_);
v___x_232_ = l_Lean_mkApp6(v___x_230_, v_a_229_, v_a_227_, v___x_231_, v_a_216_, v___y_218_, v_val_222_);
v___x_233_ = lean_grind_mk_eq_proof(v_a_216_, v___y_218_, v_a_205_, v_a_206_, v_a_207_, v_a_208_, v_a_209_, v_a_210_, v_a_211_, v_a_212_, v_a_213_, v_a_214_);
if (lean_ptr_tag(v___x_233_) == 0)
{
lean_object* v_a_234_; lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; uint8_t v___x_238_; 
v_a_234_ = lean_ctor_get(v___x_233_, 0);
lean_inc(v_a_234_);
lean_dec_ref_known(v___x_233_, 1);
v___x_235_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__11, &l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__11_once, _init_l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__11);
lean_inc(v_val_222_);
v___x_236_ = l_Lean_mkAppB(v___x_235_, v_a_227_, v_val_222_);
v___x_237_ = l_Lean_mkAppB(v___x_232_, v_a_234_, v___x_236_);
v___x_238_ = 0;
return l_Lean_Meta_Grind_pushEqCore___redArg(v_e_203_, v_val_222_, v___x_237_, v___x_238_, v_a_205_, v_a_207_, v_a_211_, v_a_212_, v_a_213_, v_a_214_);
}
else
{
lean_object* v_a_241_; uint8_t v_tag_242_; 
lean_dec_ref(v___x_232_);
lean_dec(v_a_227_);
lean_dec(v_val_222_);
lean_dec_ref(v_e_203_);
v_a_241_ = lean_ctor_get(v___x_233_, 0);
lean_inc(v_a_241_);
lean_dec_ref_known(v___x_233_, 1);
v_tag_242_ = 1;
struct lean_results_1 _res = {v_a_241_, v_tag_242_};
return _res;
}
}
else
{
lean_object* v_a_243_; uint8_t v_tag_244_; 
lean_dec(v_a_227_);
lean_dec(v_val_222_);
lean_dec(v___y_218_);
lean_dec_ref(v_a_216_);
lean_dec_ref(v_e_203_);
v_a_243_ = lean_ctor_get(v___x_228_, 0);
lean_inc(v_a_243_);
lean_dec_ref_known(v___x_228_, 1);
v_tag_244_ = 1;
struct lean_results_1 _res = {v_a_243_, v_tag_244_};
return _res;
}
}
else
{
lean_object* v_a_245_; uint8_t v_tag_246_; 
lean_dec(v_val_222_);
lean_dec(v___y_218_);
lean_dec_ref(v_a_216_);
lean_dec_ref(v_e_203_);
v_a_245_ = lean_ctor_get(v___x_226_, 0);
lean_inc(v_a_245_);
lean_dec_ref_known(v___x_226_, 1);
v_tag_246_ = 1;
struct lean_results_1 _res = {v_a_245_, v_tag_246_};
return _res;
}
}
else
{
lean_dec(v_val_222_);
lean_dec(v___y_218_);
lean_dec_ref(v_a_216_);
lean_dec_ref(v_e_203_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_225_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_225_);
lean_dec_ref(v___x_225_);
return _res;
}
}
else
{
lean_object* v___x_247_; uint8_t v_tag_248_; 
lean_dec(v_a_221_);
lean_dec(v___y_218_);
lean_dec_ref(v_a_216_);
lean_dec_ref(v_e_203_);
v___x_247_ = lean_box(0);
v_tag_248_ = 0;
struct lean_results_1 _res = {v___x_247_, v_tag_248_};
return _res;
}
}
else
{
lean_object* v_a_249_; uint8_t v_tag_250_; 
lean_dec(v___y_218_);
lean_dec_ref(v_a_216_);
lean_dec_ref(v_e_203_);
v_a_249_ = lean_ctor_get(v___x_220_, 0);
lean_inc(v_a_249_);
lean_dec_ref_known(v___x_220_, 1);
v_tag_250_ = 1;
struct lean_results_1 _res = {v_a_249_, v_tag_250_};
return _res;
}
}
else
{
uint8_t v_tag_251_; 
lean_dec_ref(v_a_216_);
lean_dec_ref(v_eval_204_);
lean_dec_ref(v_e_203_);
v_tag_251_ = 1;
struct lean_results_1 _res = {v___y_218_, v_tag_251_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___boxed(lean_object* v_e_252_, lean_object* v_eval_253_, lean_object* v_a_254_, lean_object* v_a_255_, lean_object* v_a_256_, lean_object* v_a_257_, lean_object* v_a_258_, lean_object* v_a_259_, lean_object* v_a_260_, lean_object* v_a_261_, lean_object* v_a_262_, lean_object* v_a_263_, lean_object* v_a_264_){
_start:
{
lean_object* v_res_265_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp(v_e_252_, v_eval_253_, v_a_254_, v_a_255_, v_a_256_, v_a_257_, v_a_258_, v_a_259_, v_a_260_, v_a_261_, v_a_262_, v_a_263_);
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
return v_res_265_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binOp___closed__2(void){
_start:
{
lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; 
v___x_271_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__6, &l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__6_once, _init_l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__6);
v___x_272_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__4, &l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__4);
v___x_273_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_273_, 0, v___x_272_);
lean_ctor_set(v___x_273_, 1, v___x_271_);
return v___x_273_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binOp___closed__3(void){
_start:
{
lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; 
v___x_274_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binOp___closed__2, &l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binOp___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binOp___closed__2);
v___x_275_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binOp___closed__1));
v___x_276_ = l_Lean_mkConst(v___x_275_, v___x_274_);
return v___x_276_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binOp(lean_object* v_e_277_, lean_object* v_eval_278_, lean_object* v_a_279_, lean_object* v_a_280_, lean_object* v_a_281_, lean_object* v_a_282_, lean_object* v_a_283_, lean_object* v_a_284_, lean_object* v_a_285_, lean_object* v_a_286_, lean_object* v_a_287_, lean_object* v_a_288_){
_start:
{
lean_object* v_a_u2082_290_; lean_object* v___x_291_; lean_object* v_a_u2081_292_; lean_object* v___x_293_; lean_object* v___y_294_; uint8_t v___y_295_; 
v_a_u2082_290_ = l_Lean_Expr_appArg_x21(v_e_277_);
v___x_291_ = l_Lean_Expr_appFn_x21(v_e_277_);
v_a_u2081_292_ = l_Lean_Expr_appArg_x21(v___x_291_);
v___x_293_ = lean_st_ref_get(v_a_279_);
lean_inc_ref(v_a_u2081_292_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getRoot(v___x_293_, v_a_u2081_292_, v_a_285_, v_a_286_, v_a_287_, v_a_288_);
v___y_294_ = _res.v0;
v___y_295_ = _res.v1;
}
lean_dec(v___x_293_);
if (v___y_295_ == 0)
{
lean_object* v___x_296_; lean_object* v___y_297_; uint8_t v___y_298_; 
v___x_296_ = lean_st_ref_get(v_a_279_);
lean_inc_ref(v_a_u2082_290_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getRoot(v___x_296_, v_a_u2082_290_, v_a_285_, v_a_286_, v_a_287_, v_a_288_);
v___y_297_ = _res.v0;
v___y_298_ = _res.v1;
}
lean_dec(v___x_296_);
if (v___y_298_ == 0)
{
lean_object* v___x_299_; 
lean_inc(v_a_288_);
lean_inc_ref(v_a_287_);
lean_inc(v_a_286_);
lean_inc_ref(v_a_285_);
lean_inc(v_a_284_);
lean_inc_ref(v_a_283_);
lean_inc(v_a_282_);
lean_inc_ref(v_a_281_);
lean_inc(v_a_280_);
lean_inc(v_a_279_);
lean_inc(v___y_297_);
lean_inc(v___y_294_);
v___x_299_ = lean_apply_13(v_eval_278_, v___y_294_, v___y_297_, v_a_279_, v_a_280_, v_a_281_, v_a_282_, v_a_283_, v_a_284_, v_a_285_, v_a_286_, v_a_287_, v_a_288_, lean_box(0));
if (lean_ptr_tag(v___x_299_) == 0)
{
lean_object* v_a_300_; 
v_a_300_ = lean_ctor_get(v___x_299_, 0);
lean_inc(v_a_300_);
lean_dec_ref_known(v___x_299_, 1);
if (lean_obj_tag(v_a_300_) == 1)
{
lean_object* v_val_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; 
v_val_301_ = lean_ctor_get(v_a_300_, 0);
lean_inc_n(v_val_301_, 2);
lean_dec_ref_known(v_a_300_, 1);
v___x_302_ = lean_unsigned_to_nat(0u);
v___x_303_ = lean_box(0);
v___x_304_ = lean_grind_internalize(v_val_301_, v___x_302_, v___x_303_, v_a_279_, v_a_280_, v_a_281_, v_a_282_, v_a_283_, v_a_284_, v_a_285_, v_a_286_, v_a_287_, v_a_288_);
if (lean_ptr_tag(v___x_304_) == 0)
{
lean_object* v___x_305_; 
lean_dec_ref_known(v___x_304_, 1);
lean_inc_ref(v_e_277_);
v___x_305_ = lean_infer_type(v_e_277_, v_a_285_, v_a_286_, v_a_287_, v_a_288_);
if (lean_ptr_tag(v___x_305_) == 0)
{
lean_object* v_a_306_; lean_object* v___x_307_; 
v_a_306_ = lean_ctor_get(v___x_305_, 0);
lean_inc(v_a_306_);
lean_dec_ref_known(v___x_305_, 1);
lean_inc_ref(v_a_u2081_292_);
v___x_307_ = lean_infer_type(v_a_u2081_292_, v_a_285_, v_a_286_, v_a_287_, v_a_288_);
if (lean_ptr_tag(v___x_307_) == 0)
{
lean_object* v_a_308_; lean_object* v___x_309_; 
v_a_308_ = lean_ctor_get(v___x_307_, 0);
lean_inc(v_a_308_);
lean_dec_ref_known(v___x_307_, 1);
lean_inc_ref(v_a_u2082_290_);
v___x_309_ = lean_infer_type(v_a_u2082_290_, v_a_285_, v_a_286_, v_a_287_, v_a_288_);
if (lean_ptr_tag(v___x_309_) == 0)
{
lean_object* v_a_310_; lean_object* v___x_311_; lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; 
v_a_310_ = lean_ctor_get(v___x_309_, 0);
lean_inc(v_a_310_);
lean_dec_ref_known(v___x_309_, 1);
v___x_311_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binOp___closed__3, &l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binOp___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binOp___closed__3);
v___x_312_ = l_Lean_Expr_appFn_x21(v___x_291_);
lean_dec_ref(v___x_291_);
lean_inc(v_val_301_);
lean_inc(v___y_297_);
lean_inc_ref(v_a_u2082_290_);
lean_inc(v___y_294_);
lean_inc_ref(v_a_u2081_292_);
lean_inc(v_a_306_);
v___x_313_ = l_Lean_mkApp9(v___x_311_, v_a_308_, v_a_310_, v_a_306_, v___x_312_, v_a_u2081_292_, v___y_294_, v_a_u2082_290_, v___y_297_, v_val_301_);
v___x_314_ = lean_grind_mk_eq_proof(v_a_u2081_292_, v___y_294_, v_a_279_, v_a_280_, v_a_281_, v_a_282_, v_a_283_, v_a_284_, v_a_285_, v_a_286_, v_a_287_, v_a_288_);
if (lean_ptr_tag(v___x_314_) == 0)
{
lean_object* v_a_315_; lean_object* v___x_316_; 
v_a_315_ = lean_ctor_get(v___x_314_, 0);
lean_inc(v_a_315_);
lean_dec_ref_known(v___x_314_, 1);
v___x_316_ = lean_grind_mk_eq_proof(v_a_u2082_290_, v___y_297_, v_a_279_, v_a_280_, v_a_281_, v_a_282_, v_a_283_, v_a_284_, v_a_285_, v_a_286_, v_a_287_, v_a_288_);
if (lean_ptr_tag(v___x_316_) == 0)
{
lean_object* v_a_317_; lean_object* v___x_318_; lean_object* v___x_319_; lean_object* v___x_320_; uint8_t v___x_321_; 
v_a_317_ = lean_ctor_get(v___x_316_, 0);
lean_inc(v_a_317_);
lean_dec_ref_known(v___x_316_, 1);
v___x_318_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__11, &l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__11_once, _init_l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__11);
lean_inc(v_val_301_);
v___x_319_ = l_Lean_mkAppB(v___x_318_, v_a_306_, v_val_301_);
v___x_320_ = l_Lean_mkApp3(v___x_313_, v_a_315_, v_a_317_, v___x_319_);
v___x_321_ = 0;
return l_Lean_Meta_Grind_pushEqCore___redArg(v_e_277_, v_val_301_, v___x_320_, v___x_321_, v_a_279_, v_a_281_, v_a_285_, v_a_286_, v_a_287_, v_a_288_);
}
else
{
lean_object* v_a_324_; uint8_t v_tag_325_; 
lean_dec(v_a_315_);
lean_dec_ref(v___x_313_);
lean_dec(v_a_306_);
lean_dec(v_val_301_);
lean_dec_ref(v_e_277_);
v_a_324_ = lean_ctor_get(v___x_316_, 0);
lean_inc(v_a_324_);
lean_dec_ref_known(v___x_316_, 1);
v_tag_325_ = 1;
struct lean_results_1 _res = {v_a_324_, v_tag_325_};
return _res;
}
}
else
{
lean_object* v_a_326_; uint8_t v_tag_327_; 
lean_dec_ref(v___x_313_);
lean_dec(v_a_306_);
lean_dec(v_val_301_);
lean_dec(v___y_297_);
lean_dec_ref(v_a_u2082_290_);
lean_dec_ref(v_e_277_);
v_a_326_ = lean_ctor_get(v___x_314_, 0);
lean_inc(v_a_326_);
lean_dec_ref_known(v___x_314_, 1);
v_tag_327_ = 1;
struct lean_results_1 _res = {v_a_326_, v_tag_327_};
return _res;
}
}
else
{
lean_object* v_a_328_; uint8_t v_tag_329_; 
lean_dec(v_a_308_);
lean_dec(v_a_306_);
lean_dec(v_val_301_);
lean_dec(v___y_297_);
lean_dec(v___y_294_);
lean_dec_ref(v_a_u2081_292_);
lean_dec_ref(v___x_291_);
lean_dec_ref(v_a_u2082_290_);
lean_dec_ref(v_e_277_);
v_a_328_ = lean_ctor_get(v___x_309_, 0);
lean_inc(v_a_328_);
lean_dec_ref_known(v___x_309_, 1);
v_tag_329_ = 1;
struct lean_results_1 _res = {v_a_328_, v_tag_329_};
return _res;
}
}
else
{
lean_object* v_a_330_; uint8_t v_tag_331_; 
lean_dec(v_a_306_);
lean_dec(v_val_301_);
lean_dec(v___y_297_);
lean_dec(v___y_294_);
lean_dec_ref(v_a_u2081_292_);
lean_dec_ref(v___x_291_);
lean_dec_ref(v_a_u2082_290_);
lean_dec_ref(v_e_277_);
v_a_330_ = lean_ctor_get(v___x_307_, 0);
lean_inc(v_a_330_);
lean_dec_ref_known(v___x_307_, 1);
v_tag_331_ = 1;
struct lean_results_1 _res = {v_a_330_, v_tag_331_};
return _res;
}
}
else
{
lean_object* v_a_332_; uint8_t v_tag_333_; 
lean_dec(v_val_301_);
lean_dec(v___y_297_);
lean_dec(v___y_294_);
lean_dec_ref(v_a_u2081_292_);
lean_dec_ref(v___x_291_);
lean_dec_ref(v_a_u2082_290_);
lean_dec_ref(v_e_277_);
v_a_332_ = lean_ctor_get(v___x_305_, 0);
lean_inc(v_a_332_);
lean_dec_ref_known(v___x_305_, 1);
v_tag_333_ = 1;
struct lean_results_1 _res = {v_a_332_, v_tag_333_};
return _res;
}
}
else
{
lean_dec(v_val_301_);
lean_dec(v___y_297_);
lean_dec(v___y_294_);
lean_dec_ref(v_a_u2081_292_);
lean_dec_ref(v___x_291_);
lean_dec_ref(v_a_u2082_290_);
lean_dec_ref(v_e_277_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_304_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_304_);
lean_dec_ref(v___x_304_);
return _res;
}
}
else
{
lean_object* v___x_334_; uint8_t v_tag_335_; 
lean_dec(v_a_300_);
lean_dec(v___y_297_);
lean_dec(v___y_294_);
lean_dec_ref(v_a_u2081_292_);
lean_dec_ref(v___x_291_);
lean_dec_ref(v_a_u2082_290_);
lean_dec_ref(v_e_277_);
v___x_334_ = lean_box(0);
v_tag_335_ = 0;
struct lean_results_1 _res = {v___x_334_, v_tag_335_};
return _res;
}
}
else
{
lean_object* v_a_336_; uint8_t v_tag_337_; 
lean_dec(v___y_297_);
lean_dec(v___y_294_);
lean_dec_ref(v_a_u2081_292_);
lean_dec_ref(v___x_291_);
lean_dec_ref(v_a_u2082_290_);
lean_dec_ref(v_e_277_);
v_a_336_ = lean_ctor_get(v___x_299_, 0);
lean_inc(v_a_336_);
lean_dec_ref_known(v___x_299_, 1);
v_tag_337_ = 1;
struct lean_results_1 _res = {v_a_336_, v_tag_337_};
return _res;
}
}
else
{
uint8_t v_tag_338_; 
lean_dec(v___y_294_);
lean_dec_ref(v_a_u2081_292_);
lean_dec_ref(v___x_291_);
lean_dec_ref(v_a_u2082_290_);
lean_dec_ref(v_eval_278_);
lean_dec_ref(v_e_277_);
v_tag_338_ = 1;
struct lean_results_1 _res = {v___y_297_, v_tag_338_};
return _res;
}
}
else
{
uint8_t v_tag_339_; 
lean_dec_ref(v_a_u2081_292_);
lean_dec_ref(v___x_291_);
lean_dec_ref(v_a_u2082_290_);
lean_dec_ref(v_eval_278_);
lean_dec_ref(v_e_277_);
v_tag_339_ = 1;
struct lean_results_1 _res = {v___y_294_, v_tag_339_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binOp___boxed(lean_object* v_e_340_, lean_object* v_eval_341_, lean_object* v_a_342_, lean_object* v_a_343_, lean_object* v_a_344_, lean_object* v_a_345_, lean_object* v_a_346_, lean_object* v_a_347_, lean_object* v_a_348_, lean_object* v_a_349_, lean_object* v_a_350_, lean_object* v_a_351_, lean_object* v_a_352_){
_start:
{
lean_object* v_res_353_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binOp(v_e_340_, v_eval_341_, v_a_342_, v_a_343_, v_a_344_, v_a_345_, v_a_346_, v_a_347_, v_a_348_, v_a_349_, v_a_350_, v_a_351_);
v_res_353_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_353_, 0, _res.v0);
}
lean_dec(v_a_351_);
lean_dec_ref(v_a_350_);
lean_dec(v_a_349_);
lean_dec_ref(v_a_348_);
lean_dec(v_a_347_);
lean_dec_ref(v_a_346_);
lean_dec(v_a_345_);
lean_dec_ref(v_a_344_);
lean_dec(v_a_343_);
lean_dec(v_a_342_);
return v_res_353_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryBV___lam__0(lean_object* v_op_354_, lean_object* v_r_355_, lean_object* v___y_356_, lean_object* v___y_357_, lean_object* v___y_358_, lean_object* v___y_359_, lean_object* v___y_360_, lean_object* v___y_361_, lean_object* v___y_362_, lean_object* v___y_363_, lean_object* v___y_364_, lean_object* v___y_365_){
_start:
{
lean_object* v___y_367_; uint8_t v___y_368_; 
{
struct lean_results_1 _res = l_Lean_Meta_getBitVecValue_x3f(v_r_355_, v___y_362_, v___y_363_, v___y_364_, v___y_365_);
v___y_367_ = _res.v0;
v___y_368_ = _res.v1;
}
if (v___y_368_ == 0)
{
if (lean_obj_tag(v___y_367_) == 1)
{
lean_object* v_val_369_; lean_object* v___x_371_; uint8_t v_isShared_372_; uint8_t v_isSharedCheck_383_; 
v_val_369_ = lean_ctor_get(v___y_367_, 0);
v_isSharedCheck_383_ = !lean_is_exclusive(v___y_367_);
if (v_isSharedCheck_383_ == 0)
{
v___x_371_ = v___y_367_;
v_isShared_372_ = v_isSharedCheck_383_;
goto v_resetjp_370_;
}
else
{
lean_inc(v_val_369_);
lean_dec(v___y_367_);
v___x_371_ = lean_box(0);
v_isShared_372_ = v_isSharedCheck_383_;
goto v_resetjp_370_;
}
v_resetjp_370_:
{
lean_object* v_fst_373_; lean_object* v_snd_374_; lean_object* v___x_375_; lean_object* v___y_376_; uint8_t v___y_377_; 
v_fst_373_ = lean_ctor_get(v_val_369_, 0);
lean_inc_n(v_fst_373_, 2);
v_snd_374_ = lean_ctor_get(v_val_369_, 1);
lean_inc(v_snd_374_);
lean_dec(v_val_369_);
v___x_375_ = lean_apply_2(v_op_354_, v_fst_373_, v_snd_374_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg(v_fst_373_, v___x_375_, v___y_360_, v___y_361_, v___y_362_, v___y_363_, v___y_364_, v___y_365_);
v___y_376_ = _res.v0;
v___y_377_ = _res.v1;
}
if (v___y_377_ == 0)
{
lean_object* v___x_379_; 
if (v_isShared_372_ == 0)
{
lean_ctor_set(v___x_371_, 0, v___y_376_);
v___x_379_ = v___x_371_;
goto v_reusejp_378_;
}
else
{
lean_object* v_reuseFailAlloc_381_; 
v_reuseFailAlloc_381_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_381_, 0, v___y_376_);
v___x_379_ = v_reuseFailAlloc_381_;
goto v_reusejp_378_;
}
v_reusejp_378_:
{
uint8_t v_tag_380_; 
v_tag_380_ = 0;
struct lean_results_1 _res = {v___x_379_, v_tag_380_};
return _res;
}
}
else
{
uint8_t v_tag_382_; 
lean_del_object(v___x_371_);
v_tag_382_ = 1;
struct lean_results_1 _res = {v___y_376_, v_tag_382_};
return _res;
}
}
}
else
{
lean_object* v___x_384_; uint8_t v_tag_385_; 
lean_dec(v___y_367_);
lean_dec_ref(v_op_354_);
v___x_384_ = lean_box(0);
v_tag_385_ = 0;
struct lean_results_1 _res = {v___x_384_, v_tag_385_};
return _res;
}
}
else
{
uint8_t v_tag_386_; 
lean_dec_ref(v_op_354_);
v_tag_386_ = 1;
struct lean_results_1 _res = {v___y_367_, v_tag_386_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryBV___lam__0___boxed(lean_object* v_op_387_, lean_object* v_r_388_, lean_object* v___y_389_, lean_object* v___y_390_, lean_object* v___y_391_, lean_object* v___y_392_, lean_object* v___y_393_, lean_object* v___y_394_, lean_object* v___y_395_, lean_object* v___y_396_, lean_object* v___y_397_, lean_object* v___y_398_, lean_object* v___y_399_){
_start:
{
lean_object* v_res_400_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryBV___lam__0(v_op_387_, v_r_388_, v___y_389_, v___y_390_, v___y_391_, v___y_392_, v___y_393_, v___y_394_, v___y_395_, v___y_396_, v___y_397_, v___y_398_);
v_res_400_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_400_, 0, _res.v0);
}
lean_dec(v___y_398_);
lean_dec_ref(v___y_397_);
lean_dec(v___y_396_);
lean_dec_ref(v___y_395_);
lean_dec(v___y_394_);
lean_dec_ref(v___y_393_);
lean_dec(v___y_392_);
lean_dec_ref(v___y_391_);
lean_dec(v___y_390_);
lean_dec(v___y_389_);
return v_res_400_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryBV(lean_object* v_declName_401_, lean_object* v_arity_402_, lean_object* v_op_403_, lean_object* v_e_404_, lean_object* v_a_405_, lean_object* v_a_406_, lean_object* v_a_407_, lean_object* v_a_408_, lean_object* v_a_409_, lean_object* v_a_410_, lean_object* v_a_411_, lean_object* v_a_412_, lean_object* v_a_413_, lean_object* v_a_414_){
_start:
{
uint8_t v___x_416_; 
v___x_416_ = l_Lean_Expr_isAppOfArity(v_e_404_, v_declName_401_, v_arity_402_);
if (v___x_416_ == 0)
{
lean_object* v___x_417_; uint8_t v_tag_418_; 
lean_dec_ref(v_e_404_);
lean_dec_ref(v_op_403_);
v___x_417_ = lean_box(0);
v_tag_418_ = 0;
struct lean_results_1 _res = {v___x_417_, v_tag_418_};
return _res;
}
else
{
lean_object* v___f_419_; 
v___f_419_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryBV___lam__0___boxed), 13, 1);
lean_closure_set(v___f_419_, 0, v_op_403_);
return l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp(v_e_404_, v___f_419_, v_a_405_, v_a_406_, v_a_407_, v_a_408_, v_a_409_, v_a_410_, v_a_411_, v_a_412_, v_a_413_, v_a_414_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryBV___boxed(lean_object* v_declName_422_, lean_object* v_arity_423_, lean_object* v_op_424_, lean_object* v_e_425_, lean_object* v_a_426_, lean_object* v_a_427_, lean_object* v_a_428_, lean_object* v_a_429_, lean_object* v_a_430_, lean_object* v_a_431_, lean_object* v_a_432_, lean_object* v_a_433_, lean_object* v_a_434_, lean_object* v_a_435_, lean_object* v_a_436_){
_start:
{
lean_object* v_res_437_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryBV(v_declName_422_, v_arity_423_, v_op_424_, v_e_425_, v_a_426_, v_a_427_, v_a_428_, v_a_429_, v_a_430_, v_a_431_, v_a_432_, v_a_433_, v_a_434_, v_a_435_);
v_res_437_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_437_, 0, _res.v0);
}
lean_dec(v_a_435_);
lean_dec_ref(v_a_434_);
lean_dec(v_a_433_);
lean_dec_ref(v_a_432_);
lean_dec(v_a_431_);
lean_dec_ref(v_a_430_);
lean_dec(v_a_429_);
lean_dec_ref(v_a_428_);
lean_dec(v_a_427_);
lean_dec(v_a_426_);
lean_dec(v_declName_422_);
return v_res_437_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_extendBV___lam__0(lean_object* v_op_438_, lean_object* v_val_439_, lean_object* v_r_440_, lean_object* v___y_441_, lean_object* v___y_442_, lean_object* v___y_443_, lean_object* v___y_444_, lean_object* v___y_445_, lean_object* v___y_446_, lean_object* v___y_447_, lean_object* v___y_448_, lean_object* v___y_449_, lean_object* v___y_450_){
_start:
{
lean_object* v___y_452_; uint8_t v___y_453_; 
{
struct lean_results_1 _res = l_Lean_Meta_getBitVecValue_x3f(v_r_440_, v___y_447_, v___y_448_, v___y_449_, v___y_450_);
v___y_452_ = _res.v0;
v___y_453_ = _res.v1;
}
if (v___y_453_ == 0)
{
if (lean_obj_tag(v___y_452_) == 1)
{
lean_object* v_val_454_; lean_object* v___x_456_; uint8_t v_isShared_457_; uint8_t v_isSharedCheck_468_; 
v_val_454_ = lean_ctor_get(v___y_452_, 0);
v_isSharedCheck_468_ = !lean_is_exclusive(v___y_452_);
if (v_isSharedCheck_468_ == 0)
{
v___x_456_ = v___y_452_;
v_isShared_457_ = v_isSharedCheck_468_;
goto v_resetjp_455_;
}
else
{
lean_inc(v_val_454_);
lean_dec(v___y_452_);
v___x_456_ = lean_box(0);
v_isShared_457_ = v_isSharedCheck_468_;
goto v_resetjp_455_;
}
v_resetjp_455_:
{
lean_object* v_fst_458_; lean_object* v_snd_459_; lean_object* v___x_460_; lean_object* v___y_461_; uint8_t v___y_462_; 
v_fst_458_ = lean_ctor_get(v_val_454_, 0);
lean_inc(v_fst_458_);
v_snd_459_ = lean_ctor_get(v_val_454_, 1);
lean_inc(v_snd_459_);
lean_dec(v_val_454_);
lean_inc(v_val_439_);
v___x_460_ = lean_apply_3(v_op_438_, v_fst_458_, v_val_439_, v_snd_459_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg(v_val_439_, v___x_460_, v___y_445_, v___y_446_, v___y_447_, v___y_448_, v___y_449_, v___y_450_);
v___y_461_ = _res.v0;
v___y_462_ = _res.v1;
}
if (v___y_462_ == 0)
{
lean_object* v___x_464_; 
if (v_isShared_457_ == 0)
{
lean_ctor_set(v___x_456_, 0, v___y_461_);
v___x_464_ = v___x_456_;
goto v_reusejp_463_;
}
else
{
lean_object* v_reuseFailAlloc_466_; 
v_reuseFailAlloc_466_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_466_, 0, v___y_461_);
v___x_464_ = v_reuseFailAlloc_466_;
goto v_reusejp_463_;
}
v_reusejp_463_:
{
uint8_t v_tag_465_; 
v_tag_465_ = 0;
struct lean_results_1 _res = {v___x_464_, v_tag_465_};
return _res;
}
}
else
{
uint8_t v_tag_467_; 
lean_del_object(v___x_456_);
v_tag_467_ = 1;
struct lean_results_1 _res = {v___y_461_, v_tag_467_};
return _res;
}
}
}
else
{
lean_object* v___x_469_; uint8_t v_tag_470_; 
lean_dec(v___y_452_);
lean_dec(v_val_439_);
lean_dec_ref(v_op_438_);
v___x_469_ = lean_box(0);
v_tag_470_ = 0;
struct lean_results_1 _res = {v___x_469_, v_tag_470_};
return _res;
}
}
else
{
uint8_t v_tag_471_; 
lean_dec(v_val_439_);
lean_dec_ref(v_op_438_);
v_tag_471_ = 1;
struct lean_results_1 _res = {v___y_452_, v_tag_471_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_extendBV___lam__0___boxed(lean_object* v_op_472_, lean_object* v_val_473_, lean_object* v_r_474_, lean_object* v___y_475_, lean_object* v___y_476_, lean_object* v___y_477_, lean_object* v___y_478_, lean_object* v___y_479_, lean_object* v___y_480_, lean_object* v___y_481_, lean_object* v___y_482_, lean_object* v___y_483_, lean_object* v___y_484_, lean_object* v___y_485_){
_start:
{
lean_object* v_res_486_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_extendBV___lam__0(v_op_472_, v_val_473_, v_r_474_, v___y_475_, v___y_476_, v___y_477_, v___y_478_, v___y_479_, v___y_480_, v___y_481_, v___y_482_, v___y_483_, v___y_484_);
v_res_486_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_486_, 0, _res.v0);
}
lean_dec(v___y_484_);
lean_dec_ref(v___y_483_);
lean_dec(v___y_482_);
lean_dec_ref(v___y_481_);
lean_dec(v___y_480_);
lean_dec_ref(v___y_479_);
lean_dec(v___y_478_);
lean_dec_ref(v___y_477_);
lean_dec(v___y_476_);
lean_dec(v___y_475_);
return v_res_486_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_extendBV(lean_object* v_declName_487_, lean_object* v_op_488_, lean_object* v_e_489_, lean_object* v_a_490_, lean_object* v_a_491_, lean_object* v_a_492_, lean_object* v_a_493_, lean_object* v_a_494_, lean_object* v_a_495_, lean_object* v_a_496_, lean_object* v_a_497_, lean_object* v_a_498_, lean_object* v_a_499_){
_start:
{
lean_object* v___x_501_; uint8_t v___x_502_; 
v___x_501_ = lean_unsigned_to_nat(3u);
v___x_502_ = l_Lean_Expr_isAppOfArity(v_e_489_, v_declName_487_, v___x_501_);
if (v___x_502_ == 0)
{
lean_object* v___x_503_; uint8_t v_tag_504_; 
lean_dec_ref(v_e_489_);
lean_dec_ref(v_op_488_);
v___x_503_ = lean_box(0);
v_tag_504_ = 0;
struct lean_results_1 _res = {v___x_503_, v_tag_504_};
return _res;
}
else
{
lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v___y_510_; uint8_t v___y_511_; 
v___x_505_ = lean_unsigned_to_nat(1u);
v___x_506_ = l_Lean_Expr_getAppNumArgs(v_e_489_);
v___x_507_ = lean_nat_sub(v___x_506_, v___x_505_);
lean_dec(v___x_506_);
v___x_508_ = lean_nat_sub(v___x_507_, v___x_505_);
lean_dec(v___x_507_);
v___x_509_ = l_Lean_Expr_getRevArg_x21(v_e_489_, v___x_508_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v___x_509_, v_a_496_, v_a_497_, v_a_498_, v_a_499_);
v___y_510_ = _res.v0;
v___y_511_ = _res.v1;
}
lean_dec_ref(v___x_509_);
if (v___y_511_ == 0)
{
if (lean_obj_tag(v___y_510_) == 1)
{
lean_object* v_val_512_; uint8_t v___x_513_; 
v_val_512_ = lean_ctor_get(v___y_510_, 0);
lean_inc(v_val_512_);
lean_dec_ref_known(v___y_510_, 1);
v___x_513_ = l_Lean_isSafeBitVecWidth(v_val_512_);
if (v___x_513_ == 0)
{
lean_object* v___x_514_; uint8_t v_tag_515_; 
lean_dec(v_val_512_);
lean_dec_ref(v_e_489_);
lean_dec_ref(v_op_488_);
v___x_514_ = lean_box(0);
v_tag_515_ = 0;
struct lean_results_1 _res = {v___x_514_, v_tag_515_};
return _res;
}
else
{
lean_object* v___f_516_; 
v___f_516_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_extendBV___lam__0___boxed), 14, 2);
lean_closure_set(v___f_516_, 0, v_op_488_);
lean_closure_set(v___f_516_, 1, v_val_512_);
return l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp(v_e_489_, v___f_516_, v_a_490_, v_a_491_, v_a_492_, v_a_493_, v_a_494_, v_a_495_, v_a_496_, v_a_497_, v_a_498_, v_a_499_);
}
}
else
{
lean_object* v___x_519_; uint8_t v_tag_520_; 
lean_dec(v___y_510_);
lean_dec_ref(v_e_489_);
lean_dec_ref(v_op_488_);
v___x_519_ = lean_box(0);
v_tag_520_ = 0;
struct lean_results_1 _res = {v___x_519_, v_tag_520_};
return _res;
}
}
else
{
uint8_t v_tag_521_; 
lean_dec_ref(v_e_489_);
lean_dec_ref(v_op_488_);
v_tag_521_ = 1;
struct lean_results_1 _res = {v___y_510_, v_tag_521_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_extendBV___boxed(lean_object* v_declName_522_, lean_object* v_op_523_, lean_object* v_e_524_, lean_object* v_a_525_, lean_object* v_a_526_, lean_object* v_a_527_, lean_object* v_a_528_, lean_object* v_a_529_, lean_object* v_a_530_, lean_object* v_a_531_, lean_object* v_a_532_, lean_object* v_a_533_, lean_object* v_a_534_, lean_object* v_a_535_){
_start:
{
lean_object* v_res_536_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_extendBV(v_declName_522_, v_op_523_, v_e_524_, v_a_525_, v_a_526_, v_a_527_, v_a_528_, v_a_529_, v_a_530_, v_a_531_, v_a_532_, v_a_533_, v_a_534_);
v_res_536_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_536_, 0, _res.v0);
}
lean_dec(v_a_534_);
lean_dec_ref(v_a_533_);
lean_dec(v_a_532_);
lean_dec_ref(v_a_531_);
lean_dec(v_a_530_);
lean_dec_ref(v_a_529_);
lean_dec(v_a_528_);
lean_dec_ref(v_a_527_);
lean_dec(v_a_526_);
lean_dec(v_a_525_);
lean_dec(v_declName_522_);
return v_res_536_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_extractBV___lam__0(lean_object* v_op_537_, lean_object* v_val_538_, lean_object* v_val_539_, lean_object* v___x_540_, lean_object* v_r_541_, lean_object* v___y_542_, lean_object* v___y_543_, lean_object* v___y_544_, lean_object* v___y_545_, lean_object* v___y_546_, lean_object* v___y_547_, lean_object* v___y_548_, lean_object* v___y_549_, lean_object* v___y_550_, lean_object* v___y_551_){
_start:
{
lean_object* v___y_553_; uint8_t v___y_554_; 
{
struct lean_results_1 _res = l_Lean_Meta_getBitVecValue_x3f(v_r_541_, v___y_548_, v___y_549_, v___y_550_, v___y_551_);
v___y_553_ = _res.v0;
v___y_554_ = _res.v1;
}
if (v___y_554_ == 0)
{
if (lean_obj_tag(v___y_553_) == 1)
{
lean_object* v_val_555_; lean_object* v___x_557_; uint8_t v_isShared_558_; uint8_t v_isSharedCheck_569_; 
v_val_555_ = lean_ctor_get(v___y_553_, 0);
v_isSharedCheck_569_ = !lean_is_exclusive(v___y_553_);
if (v_isSharedCheck_569_ == 0)
{
v___x_557_ = v___y_553_;
v_isShared_558_ = v_isSharedCheck_569_;
goto v_resetjp_556_;
}
else
{
lean_inc(v_val_555_);
lean_dec(v___y_553_);
v___x_557_ = lean_box(0);
v_isShared_558_ = v_isSharedCheck_569_;
goto v_resetjp_556_;
}
v_resetjp_556_:
{
lean_object* v_fst_559_; lean_object* v_snd_560_; lean_object* v___x_561_; lean_object* v___y_562_; uint8_t v___y_563_; 
v_fst_559_ = lean_ctor_get(v_val_555_, 0);
lean_inc(v_fst_559_);
v_snd_560_ = lean_ctor_get(v_val_555_, 1);
lean_inc(v_snd_560_);
lean_dec(v_val_555_);
v___x_561_ = lean_apply_4(v_op_537_, v_fst_559_, v_val_538_, v_val_539_, v_snd_560_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg(v___x_540_, v___x_561_, v___y_546_, v___y_547_, v___y_548_, v___y_549_, v___y_550_, v___y_551_);
v___y_562_ = _res.v0;
v___y_563_ = _res.v1;
}
if (v___y_563_ == 0)
{
lean_object* v___x_565_; 
if (v_isShared_558_ == 0)
{
lean_ctor_set(v___x_557_, 0, v___y_562_);
v___x_565_ = v___x_557_;
goto v_reusejp_564_;
}
else
{
lean_object* v_reuseFailAlloc_567_; 
v_reuseFailAlloc_567_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_567_, 0, v___y_562_);
v___x_565_ = v_reuseFailAlloc_567_;
goto v_reusejp_564_;
}
v_reusejp_564_:
{
uint8_t v_tag_566_; 
v_tag_566_ = 0;
struct lean_results_1 _res = {v___x_565_, v_tag_566_};
return _res;
}
}
else
{
uint8_t v_tag_568_; 
lean_del_object(v___x_557_);
v_tag_568_ = 1;
struct lean_results_1 _res = {v___y_562_, v_tag_568_};
return _res;
}
}
}
else
{
lean_object* v___x_570_; uint8_t v_tag_571_; 
lean_dec(v___y_553_);
lean_dec(v___x_540_);
lean_dec(v_val_539_);
lean_dec(v_val_538_);
lean_dec_ref(v_op_537_);
v___x_570_ = lean_box(0);
v_tag_571_ = 0;
struct lean_results_1 _res = {v___x_570_, v_tag_571_};
return _res;
}
}
else
{
uint8_t v_tag_572_; 
lean_dec(v___x_540_);
lean_dec(v_val_539_);
lean_dec(v_val_538_);
lean_dec_ref(v_op_537_);
v_tag_572_ = 1;
struct lean_results_1 _res = {v___y_553_, v_tag_572_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_extractBV___lam__0___boxed(lean_object* v_op_573_, lean_object* v_val_574_, lean_object* v_val_575_, lean_object* v___x_576_, lean_object* v_r_577_, lean_object* v___y_578_, lean_object* v___y_579_, lean_object* v___y_580_, lean_object* v___y_581_, lean_object* v___y_582_, lean_object* v___y_583_, lean_object* v___y_584_, lean_object* v___y_585_, lean_object* v___y_586_, lean_object* v___y_587_, lean_object* v___y_588_){
_start:
{
lean_object* v_res_589_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_extractBV___lam__0(v_op_573_, v_val_574_, v_val_575_, v___x_576_, v_r_577_, v___y_578_, v___y_579_, v___y_580_, v___y_581_, v___y_582_, v___y_583_, v___y_584_, v___y_585_, v___y_586_, v___y_587_);
v_res_589_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_589_, 0, _res.v0);
}
lean_dec(v___y_587_);
lean_dec_ref(v___y_586_);
lean_dec(v___y_585_);
lean_dec_ref(v___y_584_);
lean_dec(v___y_583_);
lean_dec_ref(v___y_582_);
lean_dec(v___y_581_);
lean_dec_ref(v___y_580_);
lean_dec(v___y_579_);
lean_dec(v___y_578_);
return v_res_589_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_extractBV(lean_object* v_declName_590_, lean_object* v_width_591_, lean_object* v_op_592_, lean_object* v_e_593_, lean_object* v_a_594_, lean_object* v_a_595_, lean_object* v_a_596_, lean_object* v_a_597_, lean_object* v_a_598_, lean_object* v_a_599_, lean_object* v_a_600_, lean_object* v_a_601_, lean_object* v_a_602_, lean_object* v_a_603_){
_start:
{
lean_object* v___x_605_; uint8_t v___x_606_; 
v___x_605_ = lean_unsigned_to_nat(4u);
v___x_606_ = l_Lean_Expr_isAppOfArity(v_e_593_, v_declName_590_, v___x_605_);
if (v___x_606_ == 0)
{
lean_object* v___x_607_; uint8_t v_tag_608_; 
lean_dec_ref(v_e_593_);
lean_dec_ref(v_op_592_);
lean_dec_ref(v_width_591_);
v___x_607_ = lean_box(0);
v_tag_608_ = 0;
struct lean_results_1 _res = {v___x_607_, v_tag_608_};
return _res;
}
else
{
lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___y_614_; uint8_t v___y_615_; 
v___x_609_ = lean_unsigned_to_nat(1u);
v___x_610_ = l_Lean_Expr_getAppNumArgs(v_e_593_);
v___x_611_ = lean_nat_sub(v___x_610_, v___x_609_);
v___x_612_ = lean_nat_sub(v___x_611_, v___x_609_);
lean_dec(v___x_611_);
v___x_613_ = l_Lean_Expr_getRevArg_x21(v_e_593_, v___x_612_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v___x_613_, v_a_600_, v_a_601_, v_a_602_, v_a_603_);
v___y_614_ = _res.v0;
v___y_615_ = _res.v1;
}
lean_dec_ref(v___x_613_);
if (v___y_615_ == 0)
{
if (lean_obj_tag(v___y_614_) == 1)
{
lean_object* v_val_616_; lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___y_621_; uint8_t v___y_622_; 
v_val_616_ = lean_ctor_get(v___y_614_, 0);
lean_inc(v_val_616_);
lean_dec_ref_known(v___y_614_, 1);
v___x_617_ = lean_unsigned_to_nat(2u);
v___x_618_ = lean_nat_sub(v___x_610_, v___x_617_);
lean_dec(v___x_610_);
v___x_619_ = lean_nat_sub(v___x_618_, v___x_609_);
lean_dec(v___x_618_);
v___x_620_ = l_Lean_Expr_getRevArg_x21(v_e_593_, v___x_619_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v___x_620_, v_a_600_, v_a_601_, v_a_602_, v_a_603_);
v___y_621_ = _res.v0;
v___y_622_ = _res.v1;
}
lean_dec_ref(v___x_620_);
if (v___y_622_ == 0)
{
if (lean_obj_tag(v___y_621_) == 1)
{
lean_object* v_val_623_; lean_object* v___x_624_; uint8_t v___x_625_; 
v_val_623_ = lean_ctor_get(v___y_621_, 0);
lean_inc_n(v_val_623_, 2);
lean_dec_ref_known(v___y_621_, 1);
lean_inc(v_val_616_);
v___x_624_ = lean_apply_2(v_width_591_, v_val_616_, v_val_623_);
v___x_625_ = l_Lean_isSafeBitVecWidth(v___x_624_);
if (v___x_625_ == 0)
{
lean_object* v___x_626_; uint8_t v_tag_627_; 
lean_dec(v___x_624_);
lean_dec(v_val_623_);
lean_dec(v_val_616_);
lean_dec_ref(v_e_593_);
lean_dec_ref(v_op_592_);
v___x_626_ = lean_box(0);
v_tag_627_ = 0;
struct lean_results_1 _res = {v___x_626_, v_tag_627_};
return _res;
}
else
{
lean_object* v___f_628_; 
v___f_628_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_extractBV___lam__0___boxed), 16, 4);
lean_closure_set(v___f_628_, 0, v_op_592_);
lean_closure_set(v___f_628_, 1, v_val_616_);
lean_closure_set(v___f_628_, 2, v_val_623_);
lean_closure_set(v___f_628_, 3, v___x_624_);
return l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp(v_e_593_, v___f_628_, v_a_594_, v_a_595_, v_a_596_, v_a_597_, v_a_598_, v_a_599_, v_a_600_, v_a_601_, v_a_602_, v_a_603_);
}
}
else
{
lean_object* v___x_631_; uint8_t v_tag_632_; 
lean_dec(v___y_621_);
lean_dec(v_val_616_);
lean_dec_ref(v_e_593_);
lean_dec_ref(v_op_592_);
lean_dec_ref(v_width_591_);
v___x_631_ = lean_box(0);
v_tag_632_ = 0;
struct lean_results_1 _res = {v___x_631_, v_tag_632_};
return _res;
}
}
else
{
uint8_t v_tag_633_; 
lean_dec(v_val_616_);
lean_dec_ref(v_e_593_);
lean_dec_ref(v_op_592_);
lean_dec_ref(v_width_591_);
v_tag_633_ = 1;
struct lean_results_1 _res = {v___y_621_, v_tag_633_};
return _res;
}
}
else
{
lean_object* v___x_634_; uint8_t v_tag_635_; 
lean_dec(v___y_614_);
lean_dec(v___x_610_);
lean_dec_ref(v_e_593_);
lean_dec_ref(v_op_592_);
lean_dec_ref(v_width_591_);
v___x_634_ = lean_box(0);
v_tag_635_ = 0;
struct lean_results_1 _res = {v___x_634_, v_tag_635_};
return _res;
}
}
else
{
uint8_t v_tag_636_; 
lean_dec(v___x_610_);
lean_dec_ref(v_e_593_);
lean_dec_ref(v_op_592_);
lean_dec_ref(v_width_591_);
v_tag_636_ = 1;
struct lean_results_1 _res = {v___y_614_, v_tag_636_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_extractBV___boxed(lean_object* v_declName_637_, lean_object* v_width_638_, lean_object* v_op_639_, lean_object* v_e_640_, lean_object* v_a_641_, lean_object* v_a_642_, lean_object* v_a_643_, lean_object* v_a_644_, lean_object* v_a_645_, lean_object* v_a_646_, lean_object* v_a_647_, lean_object* v_a_648_, lean_object* v_a_649_, lean_object* v_a_650_, lean_object* v_a_651_){
_start:
{
lean_object* v_res_652_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_extractBV(v_declName_637_, v_width_638_, v_op_639_, v_e_640_, v_a_641_, v_a_642_, v_a_643_, v_a_644_, v_a_645_, v_a_646_, v_a_647_, v_a_648_, v_a_649_, v_a_650_);
v_res_652_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_652_, 0, _res.v0);
}
lean_dec(v_a_650_);
lean_dec_ref(v_a_649_);
lean_dec(v_a_648_);
lean_dec_ref(v_a_647_);
lean_dec(v_a_646_);
lean_dec_ref(v_a_645_);
lean_dec(v_a_644_);
lean_dec_ref(v_a_643_);
lean_dec(v_a_642_);
lean_dec(v_a_641_);
lean_dec(v_declName_637_);
return v_res_652_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binBV___lam__0(lean_object* v_op_653_, lean_object* v_r_u2081_654_, lean_object* v_r_u2082_655_, lean_object* v___y_656_, lean_object* v___y_657_, lean_object* v___y_658_, lean_object* v___y_659_, lean_object* v___y_660_, lean_object* v___y_661_, lean_object* v___y_662_, lean_object* v___y_663_, lean_object* v___y_664_, lean_object* v___y_665_){
_start:
{
lean_object* v___y_667_; uint8_t v___y_668_; 
{
struct lean_results_1 _res = l_Lean_Meta_getBitVecValue_x3f(v_r_u2081_654_, v___y_662_, v___y_663_, v___y_664_, v___y_665_);
v___y_667_ = _res.v0;
v___y_668_ = _res.v1;
}
if (v___y_668_ == 0)
{
if (lean_obj_tag(v___y_667_) == 1)
{
lean_object* v_val_669_; lean_object* v_fst_670_; lean_object* v_snd_671_; lean_object* v___y_672_; uint8_t v___y_673_; 
v_val_669_ = lean_ctor_get(v___y_667_, 0);
lean_inc(v_val_669_);
lean_dec_ref_known(v___y_667_, 1);
v_fst_670_ = lean_ctor_get(v_val_669_, 0);
lean_inc(v_fst_670_);
v_snd_671_ = lean_ctor_get(v_val_669_, 1);
lean_inc(v_snd_671_);
lean_dec(v_val_669_);
{
struct lean_results_1 _res = l_Lean_Meta_getBitVecValue_x3f(v_r_u2082_655_, v___y_662_, v___y_663_, v___y_664_, v___y_665_);
v___y_672_ = _res.v0;
v___y_673_ = _res.v1;
}
if (v___y_673_ == 0)
{
if (lean_obj_tag(v___y_672_) == 1)
{
lean_object* v_val_674_; lean_object* v___x_676_; uint8_t v_isShared_677_; uint8_t v_isSharedCheck_691_; 
v_val_674_ = lean_ctor_get(v___y_672_, 0);
v_isSharedCheck_691_ = !lean_is_exclusive(v___y_672_);
if (v_isSharedCheck_691_ == 0)
{
v___x_676_ = v___y_672_;
v_isShared_677_ = v_isSharedCheck_691_;
goto v_resetjp_675_;
}
else
{
lean_inc(v_val_674_);
lean_dec(v___y_672_);
v___x_676_ = lean_box(0);
v_isShared_677_ = v_isSharedCheck_691_;
goto v_resetjp_675_;
}
v_resetjp_675_:
{
lean_object* v_fst_678_; lean_object* v_snd_679_; uint8_t v___x_680_; 
v_fst_678_ = lean_ctor_get(v_val_674_, 0);
lean_inc(v_fst_678_);
v_snd_679_ = lean_ctor_get(v_val_674_, 1);
lean_inc(v_snd_679_);
lean_dec(v_val_674_);
v___x_680_ = lean_nat_dec_eq(v_fst_670_, v_fst_678_);
lean_dec(v_fst_678_);
if (v___x_680_ == 0)
{
lean_object* v___x_681_; uint8_t v_tag_682_; 
lean_dec(v_snd_679_);
lean_del_object(v___x_676_);
lean_dec(v_snd_671_);
lean_dec(v_fst_670_);
lean_dec_ref(v_op_653_);
v___x_681_ = lean_box(0);
v_tag_682_ = 0;
struct lean_results_1 _res = {v___x_681_, v_tag_682_};
return _res;
}
else
{
lean_object* v___x_683_; lean_object* v___y_684_; uint8_t v___y_685_; 
lean_inc(v_fst_670_);
v___x_683_ = lean_apply_3(v_op_653_, v_fst_670_, v_snd_671_, v_snd_679_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg(v_fst_670_, v___x_683_, v___y_660_, v___y_661_, v___y_662_, v___y_663_, v___y_664_, v___y_665_);
v___y_684_ = _res.v0;
v___y_685_ = _res.v1;
}
if (v___y_685_ == 0)
{
lean_object* v___x_687_; 
if (v_isShared_677_ == 0)
{
lean_ctor_set(v___x_676_, 0, v___y_684_);
v___x_687_ = v___x_676_;
goto v_reusejp_686_;
}
else
{
lean_object* v_reuseFailAlloc_689_; 
v_reuseFailAlloc_689_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_689_, 0, v___y_684_);
v___x_687_ = v_reuseFailAlloc_689_;
goto v_reusejp_686_;
}
v_reusejp_686_:
{
uint8_t v_tag_688_; 
v_tag_688_ = 0;
struct lean_results_1 _res = {v___x_687_, v_tag_688_};
return _res;
}
}
else
{
uint8_t v_tag_690_; 
lean_del_object(v___x_676_);
v_tag_690_ = 1;
struct lean_results_1 _res = {v___y_684_, v_tag_690_};
return _res;
}
}
}
}
else
{
lean_object* v___x_692_; uint8_t v_tag_693_; 
lean_dec(v___y_672_);
lean_dec(v_snd_671_);
lean_dec(v_fst_670_);
lean_dec_ref(v_op_653_);
v___x_692_ = lean_box(0);
v_tag_693_ = 0;
struct lean_results_1 _res = {v___x_692_, v_tag_693_};
return _res;
}
}
else
{
uint8_t v_tag_694_; 
lean_dec(v_snd_671_);
lean_dec(v_fst_670_);
lean_dec_ref(v_op_653_);
v_tag_694_ = 1;
struct lean_results_1 _res = {v___y_672_, v_tag_694_};
return _res;
}
}
else
{
lean_object* v___x_695_; uint8_t v_tag_696_; 
lean_dec(v___y_667_);
lean_dec_ref(v_r_u2082_655_);
lean_dec_ref(v_op_653_);
v___x_695_ = lean_box(0);
v_tag_696_ = 0;
struct lean_results_1 _res = {v___x_695_, v_tag_696_};
return _res;
}
}
else
{
uint8_t v_tag_697_; 
lean_dec_ref(v_r_u2082_655_);
lean_dec_ref(v_op_653_);
v_tag_697_ = 1;
struct lean_results_1 _res = {v___y_667_, v_tag_697_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binBV___lam__0___boxed(lean_object* v_op_698_, lean_object* v_r_u2081_699_, lean_object* v_r_u2082_700_, lean_object* v___y_701_, lean_object* v___y_702_, lean_object* v___y_703_, lean_object* v___y_704_, lean_object* v___y_705_, lean_object* v___y_706_, lean_object* v___y_707_, lean_object* v___y_708_, lean_object* v___y_709_, lean_object* v___y_710_, lean_object* v___y_711_){
_start:
{
lean_object* v_res_712_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binBV___lam__0(v_op_698_, v_r_u2081_699_, v_r_u2082_700_, v___y_701_, v___y_702_, v___y_703_, v___y_704_, v___y_705_, v___y_706_, v___y_707_, v___y_708_, v___y_709_, v___y_710_);
v_res_712_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_712_, 0, _res.v0);
}
lean_dec(v___y_710_);
lean_dec_ref(v___y_709_);
lean_dec(v___y_708_);
lean_dec_ref(v___y_707_);
lean_dec(v___y_706_);
lean_dec_ref(v___y_705_);
lean_dec(v___y_704_);
lean_dec_ref(v___y_703_);
lean_dec(v___y_702_);
lean_dec(v___y_701_);
return v_res_712_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binBV(lean_object* v_declName_713_, lean_object* v_arity_714_, lean_object* v_op_715_, lean_object* v_e_716_, lean_object* v_a_717_, lean_object* v_a_718_, lean_object* v_a_719_, lean_object* v_a_720_, lean_object* v_a_721_, lean_object* v_a_722_, lean_object* v_a_723_, lean_object* v_a_724_, lean_object* v_a_725_, lean_object* v_a_726_){
_start:
{
uint8_t v___x_728_; 
v___x_728_ = l_Lean_Expr_isAppOfArity(v_e_716_, v_declName_713_, v_arity_714_);
if (v___x_728_ == 0)
{
lean_object* v___x_729_; uint8_t v_tag_730_; 
lean_dec_ref(v_e_716_);
lean_dec_ref(v_op_715_);
v___x_729_ = lean_box(0);
v_tag_730_ = 0;
struct lean_results_1 _res = {v___x_729_, v_tag_730_};
return _res;
}
else
{
lean_object* v___f_731_; 
v___f_731_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binBV___lam__0___boxed), 14, 1);
lean_closure_set(v___f_731_, 0, v_op_715_);
return l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binOp(v_e_716_, v___f_731_, v_a_717_, v_a_718_, v_a_719_, v_a_720_, v_a_721_, v_a_722_, v_a_723_, v_a_724_, v_a_725_, v_a_726_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binBV___boxed(lean_object* v_declName_734_, lean_object* v_arity_735_, lean_object* v_op_736_, lean_object* v_e_737_, lean_object* v_a_738_, lean_object* v_a_739_, lean_object* v_a_740_, lean_object* v_a_741_, lean_object* v_a_742_, lean_object* v_a_743_, lean_object* v_a_744_, lean_object* v_a_745_, lean_object* v_a_746_, lean_object* v_a_747_, lean_object* v_a_748_){
_start:
{
lean_object* v_res_749_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binBV(v_declName_734_, v_arity_735_, v_op_736_, v_e_737_, v_a_738_, v_a_739_, v_a_740_, v_a_741_, v_a_742_, v_a_743_, v_a_744_, v_a_745_, v_a_746_, v_a_747_);
v_res_749_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_749_, 0, _res.v0);
}
lean_dec(v_a_747_);
lean_dec_ref(v_a_746_);
lean_dec(v_a_745_);
lean_dec_ref(v_a_744_);
lean_dec(v_a_743_);
lean_dec_ref(v_a_742_);
lean_dec(v_a_741_);
lean_dec_ref(v_a_740_);
lean_dec(v_a_739_);
lean_dec(v_a_738_);
lean_dec(v_declName_734_);
return v_res_749_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_shiftBV___lam__0(lean_object* v_op_750_, uint8_t v_isLeftShift_751_, uint8_t v___x_752_, lean_object* v_r_u2081_753_, lean_object* v_r_u2082_754_, lean_object* v___y_755_, lean_object* v___y_756_, lean_object* v___y_757_, lean_object* v___y_758_, lean_object* v___y_759_, lean_object* v___y_760_, lean_object* v___y_761_, lean_object* v___y_762_, lean_object* v___y_763_, lean_object* v___y_764_){
_start:
{
lean_object* v___y_766_; uint8_t v___y_767_; 
{
struct lean_results_1 _res = l_Lean_Meta_getBitVecValue_x3f(v_r_u2081_753_, v___y_761_, v___y_762_, v___y_763_, v___y_764_);
v___y_766_ = _res.v0;
v___y_767_ = _res.v1;
}
if (v___y_767_ == 0)
{
if (lean_obj_tag(v___y_766_) == 1)
{
lean_object* v_val_768_; lean_object* v_fst_769_; lean_object* v_snd_770_; lean_object* v___y_771_; uint8_t v___y_772_; 
v_val_768_ = lean_ctor_get(v___y_766_, 0);
lean_inc(v_val_768_);
lean_dec_ref_known(v___y_766_, 1);
v_fst_769_ = lean_ctor_get(v_val_768_, 0);
lean_inc(v_fst_769_);
v_snd_770_ = lean_ctor_get(v_val_768_, 1);
lean_inc(v_snd_770_);
lean_dec(v_val_768_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v_r_u2082_754_, v___y_761_, v___y_762_, v___y_763_, v___y_764_);
v___y_771_ = _res.v0;
v___y_772_ = _res.v1;
}
if (v___y_772_ == 0)
{
if (lean_obj_tag(v___y_771_) == 1)
{
lean_object* v_val_773_; lean_object* v___x_775_; uint8_t v_isShared_776_; uint8_t v_isSharedCheck_798_; 
v_val_773_ = lean_ctor_get(v___y_771_, 0);
v_isSharedCheck_798_ = !lean_is_exclusive(v___y_771_);
if (v_isSharedCheck_798_ == 0)
{
v___x_775_ = v___y_771_;
v_isShared_776_ = v_isSharedCheck_798_;
goto v_resetjp_774_;
}
else
{
lean_inc(v_val_773_);
lean_dec(v___y_771_);
v___x_775_ = lean_box(0);
v_isShared_776_ = v_isSharedCheck_798_;
goto v_resetjp_774_;
}
v_resetjp_774_:
{
lean_object* v___y_778_; lean_object* v___y_779_; lean_object* v___y_780_; lean_object* v___y_781_; lean_object* v___y_782_; lean_object* v___y_783_; 
if (v_isLeftShift_751_ == 0)
{
v___y_778_ = v___y_759_;
v___y_779_ = v___y_760_;
v___y_780_ = v___y_761_;
v___y_781_ = v___y_762_;
v___y_782_ = v___y_763_;
v___y_783_ = v___y_764_;
goto v___jp_777_;
}
else
{
lean_object* v___y_792_; uint8_t v___y_793_; 
{
struct lean_results_1 _res = l_Lean_checkShiftLeft(v_snd_770_, v_val_773_, v___x_752_, v___y_763_, v___y_764_);
v___y_792_ = _res.v0;
v___y_793_ = _res.v1;
}
if (v___y_793_ == 0)
{
uint8_t v___x_794_; 
v___x_794_ = lean_unbox(v___y_792_);
lean_dec(v___y_792_);
if (v___x_794_ == 0)
{
lean_object* v___x_795_; uint8_t v_tag_796_; 
lean_del_object(v___x_775_);
lean_dec(v_val_773_);
lean_dec(v_snd_770_);
lean_dec(v_fst_769_);
lean_dec_ref(v_op_750_);
v___x_795_ = lean_box(0);
v_tag_796_ = 0;
struct lean_results_1 _res = {v___x_795_, v_tag_796_};
return _res;
}
else
{
v___y_778_ = v___y_759_;
v___y_779_ = v___y_760_;
v___y_780_ = v___y_761_;
v___y_781_ = v___y_762_;
v___y_782_ = v___y_763_;
v___y_783_ = v___y_764_;
goto v___jp_777_;
}
}
else
{
uint8_t v_tag_797_; 
lean_del_object(v___x_775_);
lean_dec(v_val_773_);
lean_dec(v_snd_770_);
lean_dec(v_fst_769_);
lean_dec_ref(v_op_750_);
v_tag_797_ = 1;
struct lean_results_1 _res = {v___y_792_, v_tag_797_};
return _res;
}
}
v___jp_777_:
{
lean_object* v___x_784_; lean_object* v___y_785_; uint8_t v___y_786_; 
lean_inc(v_fst_769_);
v___x_784_ = lean_apply_3(v_op_750_, v_fst_769_, v_snd_770_, v_val_773_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg(v_fst_769_, v___x_784_, v___y_778_, v___y_779_, v___y_780_, v___y_781_, v___y_782_, v___y_783_);
v___y_785_ = _res.v0;
v___y_786_ = _res.v1;
}
if (v___y_786_ == 0)
{
lean_object* v___x_788_; 
if (v_isShared_776_ == 0)
{
lean_ctor_set(v___x_775_, 0, v___y_785_);
v___x_788_ = v___x_775_;
goto v_reusejp_787_;
}
else
{
lean_object* v_reuseFailAlloc_790_; 
v_reuseFailAlloc_790_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_790_, 0, v___y_785_);
v___x_788_ = v_reuseFailAlloc_790_;
goto v_reusejp_787_;
}
v_reusejp_787_:
{
uint8_t v_tag_789_; 
v_tag_789_ = 0;
struct lean_results_1 _res = {v___x_788_, v_tag_789_};
return _res;
}
}
else
{
uint8_t v_tag_791_; 
lean_del_object(v___x_775_);
v_tag_791_ = 1;
struct lean_results_1 _res = {v___y_785_, v_tag_791_};
return _res;
}
}
}
}
else
{
lean_object* v___x_799_; uint8_t v_tag_800_; 
lean_dec(v___y_771_);
lean_dec(v_snd_770_);
lean_dec(v_fst_769_);
lean_dec_ref(v_op_750_);
v___x_799_ = lean_box(0);
v_tag_800_ = 0;
struct lean_results_1 _res = {v___x_799_, v_tag_800_};
return _res;
}
}
else
{
uint8_t v_tag_801_; 
lean_dec(v_snd_770_);
lean_dec(v_fst_769_);
lean_dec_ref(v_op_750_);
v_tag_801_ = 1;
struct lean_results_1 _res = {v___y_771_, v_tag_801_};
return _res;
}
}
else
{
lean_object* v___x_802_; uint8_t v_tag_803_; 
lean_dec(v___y_766_);
lean_dec_ref(v_op_750_);
v___x_802_ = lean_box(0);
v_tag_803_ = 0;
struct lean_results_1 _res = {v___x_802_, v_tag_803_};
return _res;
}
}
else
{
uint8_t v_tag_804_; 
lean_dec_ref(v_op_750_);
v_tag_804_ = 1;
struct lean_results_1 _res = {v___y_766_, v_tag_804_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_shiftBV___lam__0___boxed(lean_object* v_op_805_, lean_object* v_isLeftShift_806_, lean_object* v___x_807_, lean_object* v_r_u2081_808_, lean_object* v_r_u2082_809_, lean_object* v___y_810_, lean_object* v___y_811_, lean_object* v___y_812_, lean_object* v___y_813_, lean_object* v___y_814_, lean_object* v___y_815_, lean_object* v___y_816_, lean_object* v___y_817_, lean_object* v___y_818_, lean_object* v___y_819_, lean_object* v___y_820_){
_start:
{
uint8_t v_isLeftShift_boxed_821_; uint8_t v___x_5594__boxed_822_; lean_object* v_res_823_; 
v_isLeftShift_boxed_821_ = lean_unbox(v_isLeftShift_806_);
v___x_5594__boxed_822_ = lean_unbox(v___x_807_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_shiftBV___lam__0(v_op_805_, v_isLeftShift_boxed_821_, v___x_5594__boxed_822_, v_r_u2081_808_, v_r_u2082_809_, v___y_810_, v___y_811_, v___y_812_, v___y_813_, v___y_814_, v___y_815_, v___y_816_, v___y_817_, v___y_818_, v___y_819_);
v_res_823_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_823_, 0, _res.v0);
}
lean_dec(v___y_819_);
lean_dec_ref(v___y_818_);
lean_dec(v___y_817_);
lean_dec_ref(v___y_816_);
lean_dec(v___y_815_);
lean_dec_ref(v___y_814_);
lean_dec(v___y_813_);
lean_dec_ref(v___y_812_);
lean_dec(v___y_811_);
lean_dec(v___y_810_);
lean_dec_ref(v_r_u2082_809_);
return v_res_823_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_shiftBV(lean_object* v_declName_824_, lean_object* v_arity_825_, lean_object* v_op_826_, lean_object* v_e_827_, uint8_t v_isLeftShift_828_, lean_object* v_a_829_, lean_object* v_a_830_, lean_object* v_a_831_, lean_object* v_a_832_, lean_object* v_a_833_, lean_object* v_a_834_, lean_object* v_a_835_, lean_object* v_a_836_, lean_object* v_a_837_, lean_object* v_a_838_){
_start:
{
uint8_t v___x_840_; 
v___x_840_ = l_Lean_Expr_isAppOfArity(v_e_827_, v_declName_824_, v_arity_825_);
if (v___x_840_ == 0)
{
lean_object* v___x_841_; uint8_t v_tag_842_; 
lean_dec_ref(v_e_827_);
lean_dec_ref(v_op_826_);
v___x_841_ = lean_box(0);
v_tag_842_ = 0;
struct lean_results_1 _res = {v___x_841_, v_tag_842_};
return _res;
}
else
{
lean_object* v___x_843_; lean_object* v___x_844_; lean_object* v___f_845_; 
v___x_843_ = lean_box(v_isLeftShift_828_);
v___x_844_ = lean_box(v___x_840_);
v___f_845_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_shiftBV___lam__0___boxed), 16, 3);
lean_closure_set(v___f_845_, 0, v_op_826_);
lean_closure_set(v___f_845_, 1, v___x_843_);
lean_closure_set(v___f_845_, 2, v___x_844_);
return l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binOp(v_e_827_, v___f_845_, v_a_829_, v_a_830_, v_a_831_, v_a_832_, v_a_833_, v_a_834_, v_a_835_, v_a_836_, v_a_837_, v_a_838_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_shiftBV___boxed(lean_object* v_declName_848_, lean_object* v_arity_849_, lean_object* v_op_850_, lean_object* v_e_851_, lean_object* v_isLeftShift_852_, lean_object* v_a_853_, lean_object* v_a_854_, lean_object* v_a_855_, lean_object* v_a_856_, lean_object* v_a_857_, lean_object* v_a_858_, lean_object* v_a_859_, lean_object* v_a_860_, lean_object* v_a_861_, lean_object* v_a_862_, lean_object* v_a_863_){
_start:
{
uint8_t v_isLeftShift_boxed_864_; lean_object* v_res_865_; 
v_isLeftShift_boxed_864_ = lean_unbox(v_isLeftShift_852_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_shiftBV(v_declName_848_, v_arity_849_, v_op_850_, v_e_851_, v_isLeftShift_boxed_864_, v_a_853_, v_a_854_, v_a_855_, v_a_856_, v_a_857_, v_a_858_, v_a_859_, v_a_860_, v_a_861_, v_a_862_);
v_res_865_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_865_, 0, _res.v0);
}
lean_dec(v_a_862_);
lean_dec_ref(v_a_861_);
lean_dec(v_a_860_);
lean_dec_ref(v_a_859_);
lean_dec(v_a_858_);
lean_dec_ref(v_a_857_);
lean_dec(v_a_856_);
lean_dec_ref(v_a_855_);
lean_dec(v_a_854_);
lean_dec(v_a_853_);
lean_dec(v_declName_848_);
return v_res_865_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_getBitBV___lam__0(lean_object* v_op_866_, lean_object* v_r_u2081_867_, lean_object* v_r_u2082_868_, lean_object* v___y_869_, lean_object* v___y_870_, lean_object* v___y_871_, lean_object* v___y_872_, lean_object* v___y_873_, lean_object* v___y_874_, lean_object* v___y_875_, lean_object* v___y_876_, lean_object* v___y_877_, lean_object* v___y_878_){
_start:
{
lean_object* v___y_880_; uint8_t v___y_881_; 
{
struct lean_results_1 _res = l_Lean_Meta_getBitVecValue_x3f(v_r_u2081_867_, v___y_875_, v___y_876_, v___y_877_, v___y_878_);
v___y_880_ = _res.v0;
v___y_881_ = _res.v1;
}
if (v___y_881_ == 0)
{
if (lean_obj_tag(v___y_880_) == 1)
{
lean_object* v_val_882_; lean_object* v_fst_883_; lean_object* v_snd_884_; lean_object* v___y_885_; uint8_t v___y_886_; 
v_val_882_ = lean_ctor_get(v___y_880_, 0);
lean_inc(v_val_882_);
lean_dec_ref_known(v___y_880_, 1);
v_fst_883_ = lean_ctor_get(v_val_882_, 0);
lean_inc(v_fst_883_);
v_snd_884_ = lean_ctor_get(v_val_882_, 1);
lean_inc(v_snd_884_);
lean_dec(v_val_882_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v_r_u2082_868_, v___y_875_, v___y_876_, v___y_877_, v___y_878_);
v___y_885_ = _res.v0;
v___y_886_ = _res.v1;
}
if (v___y_886_ == 0)
{
if (lean_obj_tag(v___y_885_) == 1)
{
lean_object* v_val_887_; lean_object* v___x_889_; uint8_t v_isShared_890_; uint8_t v_isSharedCheck_900_; 
v_val_887_ = lean_ctor_get(v___y_885_, 0);
v_isSharedCheck_900_ = !lean_is_exclusive(v___y_885_);
if (v_isSharedCheck_900_ == 0)
{
v___x_889_ = v___y_885_;
v_isShared_890_ = v_isSharedCheck_900_;
goto v_resetjp_888_;
}
else
{
lean_inc(v_val_887_);
lean_dec(v___y_885_);
v___x_889_ = lean_box(0);
v_isShared_890_ = v_isSharedCheck_900_;
goto v_resetjp_888_;
}
v_resetjp_888_:
{
lean_object* v___x_891_; uint8_t v___x_892_; lean_object* v___y_893_; uint8_t v___y_894_; 
v___x_891_ = lean_apply_3(v_op_866_, v_fst_883_, v_snd_884_, v_val_887_);
v___x_892_ = lean_unbox(v___x_891_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg(v___x_892_, v___y_873_, v___y_874_, v___y_875_, v___y_876_, v___y_877_, v___y_878_);
v___y_893_ = _res.v0;
v___y_894_ = _res.v1;
}
if (v___y_894_ == 0)
{
lean_object* v___x_896_; 
if (v_isShared_890_ == 0)
{
lean_ctor_set(v___x_889_, 0, v___y_893_);
v___x_896_ = v___x_889_;
goto v_reusejp_895_;
}
else
{
lean_object* v_reuseFailAlloc_898_; 
v_reuseFailAlloc_898_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_898_, 0, v___y_893_);
v___x_896_ = v_reuseFailAlloc_898_;
goto v_reusejp_895_;
}
v_reusejp_895_:
{
uint8_t v_tag_897_; 
v_tag_897_ = 0;
struct lean_results_1 _res = {v___x_896_, v_tag_897_};
return _res;
}
}
else
{
uint8_t v_tag_899_; 
lean_del_object(v___x_889_);
v_tag_899_ = 1;
struct lean_results_1 _res = {v___y_893_, v_tag_899_};
return _res;
}
}
}
else
{
lean_object* v___x_901_; uint8_t v_tag_902_; 
lean_dec(v___y_885_);
lean_dec(v_snd_884_);
lean_dec(v_fst_883_);
lean_dec_ref(v_op_866_);
v___x_901_ = lean_box(0);
v_tag_902_ = 0;
struct lean_results_1 _res = {v___x_901_, v_tag_902_};
return _res;
}
}
else
{
uint8_t v_tag_903_; 
lean_dec(v_snd_884_);
lean_dec(v_fst_883_);
lean_dec_ref(v_op_866_);
v_tag_903_ = 1;
struct lean_results_1 _res = {v___y_885_, v_tag_903_};
return _res;
}
}
else
{
lean_object* v___x_904_; uint8_t v_tag_905_; 
lean_dec(v___y_880_);
lean_dec_ref(v_op_866_);
v___x_904_ = lean_box(0);
v_tag_905_ = 0;
struct lean_results_1 _res = {v___x_904_, v_tag_905_};
return _res;
}
}
else
{
uint8_t v_tag_906_; 
lean_dec_ref(v_op_866_);
v_tag_906_ = 1;
struct lean_results_1 _res = {v___y_880_, v_tag_906_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_getBitBV___lam__0___boxed(lean_object* v_op_907_, lean_object* v_r_u2081_908_, lean_object* v_r_u2082_909_, lean_object* v___y_910_, lean_object* v___y_911_, lean_object* v___y_912_, lean_object* v___y_913_, lean_object* v___y_914_, lean_object* v___y_915_, lean_object* v___y_916_, lean_object* v___y_917_, lean_object* v___y_918_, lean_object* v___y_919_, lean_object* v___y_920_){
_start:
{
lean_object* v_res_921_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_getBitBV___lam__0(v_op_907_, v_r_u2081_908_, v_r_u2082_909_, v___y_910_, v___y_911_, v___y_912_, v___y_913_, v___y_914_, v___y_915_, v___y_916_, v___y_917_, v___y_918_, v___y_919_);
v_res_921_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_921_, 0, _res.v0);
}
lean_dec(v___y_919_);
lean_dec_ref(v___y_918_);
lean_dec(v___y_917_);
lean_dec_ref(v___y_916_);
lean_dec(v___y_915_);
lean_dec_ref(v___y_914_);
lean_dec(v___y_913_);
lean_dec_ref(v___y_912_);
lean_dec(v___y_911_);
lean_dec(v___y_910_);
lean_dec_ref(v_r_u2082_909_);
return v_res_921_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_getBitBV(lean_object* v_declName_922_, lean_object* v_op_923_, lean_object* v_e_924_, lean_object* v_a_925_, lean_object* v_a_926_, lean_object* v_a_927_, lean_object* v_a_928_, lean_object* v_a_929_, lean_object* v_a_930_, lean_object* v_a_931_, lean_object* v_a_932_, lean_object* v_a_933_, lean_object* v_a_934_){
_start:
{
lean_object* v___x_936_; uint8_t v___x_937_; 
v___x_936_ = lean_unsigned_to_nat(3u);
v___x_937_ = l_Lean_Expr_isAppOfArity(v_e_924_, v_declName_922_, v___x_936_);
if (v___x_937_ == 0)
{
lean_object* v___x_938_; uint8_t v_tag_939_; 
lean_dec_ref(v_e_924_);
lean_dec_ref(v_op_923_);
v___x_938_ = lean_box(0);
v_tag_939_ = 0;
struct lean_results_1 _res = {v___x_938_, v_tag_939_};
return _res;
}
else
{
lean_object* v___f_940_; 
v___f_940_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_getBitBV___lam__0___boxed), 14, 1);
lean_closure_set(v___f_940_, 0, v_op_923_);
return l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binOp(v_e_924_, v___f_940_, v_a_925_, v_a_926_, v_a_927_, v_a_928_, v_a_929_, v_a_930_, v_a_931_, v_a_932_, v_a_933_, v_a_934_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_getBitBV___boxed(lean_object* v_declName_943_, lean_object* v_op_944_, lean_object* v_e_945_, lean_object* v_a_946_, lean_object* v_a_947_, lean_object* v_a_948_, lean_object* v_a_949_, lean_object* v_a_950_, lean_object* v_a_951_, lean_object* v_a_952_, lean_object* v_a_953_, lean_object* v_a_954_, lean_object* v_a_955_, lean_object* v_a_956_){
_start:
{
lean_object* v_res_957_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_getBitBV(v_declName_943_, v_op_944_, v_e_945_, v_a_946_, v_a_947_, v_a_948_, v_a_949_, v_a_950_, v_a_951_, v_a_952_, v_a_953_, v_a_954_, v_a_955_);
v_res_957_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_957_, 0, _res.v0);
}
lean_dec(v_a_955_);
lean_dec_ref(v_a_954_);
lean_dec(v_a_953_);
lean_dec_ref(v_a_952_);
lean_dec(v_a_951_);
lean_dec_ref(v_a_950_);
lean_dec(v_a_949_);
lean_dec_ref(v_a_948_);
lean_dec(v_a_947_);
lean_dec(v_a_946_);
lean_dec(v_declName_943_);
return v_res_957_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVNot___lam__0(lean_object* v_r_958_, lean_object* v___y_959_, lean_object* v___y_960_, lean_object* v___y_961_, lean_object* v___y_962_, lean_object* v___y_963_, lean_object* v___y_964_, lean_object* v___y_965_, lean_object* v___y_966_, lean_object* v___y_967_, lean_object* v___y_968_){
_start:
{
lean_object* v___y_970_; uint8_t v___y_971_; 
{
struct lean_results_1 _res = l_Lean_Meta_getBitVecValue_x3f(v_r_958_, v___y_965_, v___y_966_, v___y_967_, v___y_968_);
v___y_970_ = _res.v0;
v___y_971_ = _res.v1;
}
if (v___y_971_ == 0)
{
if (lean_obj_tag(v___y_970_) == 1)
{
lean_object* v_val_972_; lean_object* v___x_974_; uint8_t v_isShared_975_; uint8_t v_isSharedCheck_986_; 
v_val_972_ = lean_ctor_get(v___y_970_, 0);
v_isSharedCheck_986_ = !lean_is_exclusive(v___y_970_);
if (v_isSharedCheck_986_ == 0)
{
v___x_974_ = v___y_970_;
v_isShared_975_ = v_isSharedCheck_986_;
goto v_resetjp_973_;
}
else
{
lean_inc(v_val_972_);
lean_dec(v___y_970_);
v___x_974_ = lean_box(0);
v_isShared_975_ = v_isSharedCheck_986_;
goto v_resetjp_973_;
}
v_resetjp_973_:
{
lean_object* v_fst_976_; lean_object* v_snd_977_; lean_object* v___x_978_; lean_object* v___y_979_; uint8_t v___y_980_; 
v_fst_976_ = lean_ctor_get(v_val_972_, 0);
lean_inc(v_fst_976_);
v_snd_977_ = lean_ctor_get(v_val_972_, 1);
lean_inc(v_snd_977_);
lean_dec(v_val_972_);
v___x_978_ = l_BitVec_not(v_fst_976_, v_snd_977_);
lean_dec(v_snd_977_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg(v_fst_976_, v___x_978_, v___y_963_, v___y_964_, v___y_965_, v___y_966_, v___y_967_, v___y_968_);
v___y_979_ = _res.v0;
v___y_980_ = _res.v1;
}
if (v___y_980_ == 0)
{
lean_object* v___x_982_; 
if (v_isShared_975_ == 0)
{
lean_ctor_set(v___x_974_, 0, v___y_979_);
v___x_982_ = v___x_974_;
goto v_reusejp_981_;
}
else
{
lean_object* v_reuseFailAlloc_984_; 
v_reuseFailAlloc_984_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_984_, 0, v___y_979_);
v___x_982_ = v_reuseFailAlloc_984_;
goto v_reusejp_981_;
}
v_reusejp_981_:
{
uint8_t v_tag_983_; 
v_tag_983_ = 0;
struct lean_results_1 _res = {v___x_982_, v_tag_983_};
return _res;
}
}
else
{
uint8_t v_tag_985_; 
lean_del_object(v___x_974_);
v_tag_985_ = 1;
struct lean_results_1 _res = {v___y_979_, v_tag_985_};
return _res;
}
}
}
else
{
lean_object* v___x_987_; uint8_t v_tag_988_; 
lean_dec(v___y_970_);
v___x_987_ = lean_box(0);
v_tag_988_ = 0;
struct lean_results_1 _res = {v___x_987_, v_tag_988_};
return _res;
}
}
else
{
uint8_t v_tag_989_; 
v_tag_989_ = 1;
struct lean_results_1 _res = {v___y_970_, v_tag_989_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVNot___lam__0___boxed(lean_object* v_r_990_, lean_object* v___y_991_, lean_object* v___y_992_, lean_object* v___y_993_, lean_object* v___y_994_, lean_object* v___y_995_, lean_object* v___y_996_, lean_object* v___y_997_, lean_object* v___y_998_, lean_object* v___y_999_, lean_object* v___y_1000_, lean_object* v___y_1001_){
_start:
{
lean_object* v_res_1002_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVNot___lam__0(v_r_990_, v___y_991_, v___y_992_, v___y_993_, v___y_994_, v___y_995_, v___y_996_, v___y_997_, v___y_998_, v___y_999_, v___y_1000_);
v_res_1002_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1002_, 0, _res.v0);
}
lean_dec(v___y_1000_);
lean_dec_ref(v___y_999_);
lean_dec(v___y_998_);
lean_dec_ref(v___y_997_);
lean_dec(v___y_996_);
lean_dec_ref(v___y_995_);
lean_dec(v___y_994_);
lean_dec_ref(v___y_993_);
lean_dec(v___y_992_);
lean_dec(v___y_991_);
return v_res_1002_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVNot(lean_object* v_e_1009_, lean_object* v_a_1010_, lean_object* v_a_1011_, lean_object* v_a_1012_, lean_object* v_a_1013_, lean_object* v_a_1014_, lean_object* v_a_1015_, lean_object* v_a_1016_, lean_object* v_a_1017_, lean_object* v_a_1018_, lean_object* v_a_1019_){
_start:
{
lean_object* v___x_1021_; lean_object* v___x_1022_; uint8_t v___x_1023_; 
v___x_1021_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVNot___closed__2));
v___x_1022_ = lean_unsigned_to_nat(3u);
v___x_1023_ = l_Lean_Expr_isAppOfArity(v_e_1009_, v___x_1021_, v___x_1022_);
if (v___x_1023_ == 0)
{
lean_object* v___x_1024_; uint8_t v_tag_1025_; 
lean_dec_ref(v_e_1009_);
v___x_1024_ = lean_box(0);
v_tag_1025_ = 0;
struct lean_results_1 _res = {v___x_1024_, v_tag_1025_};
return _res;
}
else
{
lean_object* v___f_1026_; 
v___f_1026_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVNot___closed__3));
return l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp(v_e_1009_, v___f_1026_, v_a_1010_, v_a_1011_, v_a_1012_, v_a_1013_, v_a_1014_, v_a_1015_, v_a_1016_, v_a_1017_, v_a_1018_, v_a_1019_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVNot___boxed(lean_object* v_e_1029_, lean_object* v_a_1030_, lean_object* v_a_1031_, lean_object* v_a_1032_, lean_object* v_a_1033_, lean_object* v_a_1034_, lean_object* v_a_1035_, lean_object* v_a_1036_, lean_object* v_a_1037_, lean_object* v_a_1038_, lean_object* v_a_1039_, lean_object* v_a_1040_){
_start:
{
lean_object* v_res_1041_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVNot(v_e_1029_, v_a_1030_, v_a_1031_, v_a_1032_, v_a_1033_, v_a_1034_, v_a_1035_, v_a_1036_, v_a_1037_, v_a_1038_, v_a_1039_);
v_res_1041_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1041_, 0, _res.v0);
}
lean_dec(v_a_1039_);
lean_dec_ref(v_a_1038_);
lean_dec(v_a_1037_);
lean_dec_ref(v_a_1036_);
lean_dec(v_a_1035_);
lean_dec_ref(v_a_1034_);
lean_dec(v_a_1033_);
lean_dec_ref(v_a_1032_);
lean_dec(v_a_1031_);
lean_dec(v_a_1030_);
return v_res_1041_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVNot___regBuiltin_Lean_Meta_Grind_propagateBVNot_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_524020944____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_1043_; lean_object* v___x_1044_; 
v___x_1043_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVNot___closed__2));
v___x_1044_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateBVNot___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(v___x_1043_, v___x_1044_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVNot___regBuiltin_Lean_Meta_Grind_propagateBVNot_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_524020944____hygCtx___hyg_9____boxed(lean_object* v_a_1047_){
_start:
{
lean_object* v_res_1048_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVNot___regBuiltin_Lean_Meta_Grind_propagateBVNot_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_524020944____hygCtx___hyg_9_();
v_res_1048_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1048_, 0, _res.v0);
}
return v_res_1048_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVClz___lam__0(lean_object* v_r_1049_, lean_object* v___y_1050_, lean_object* v___y_1051_, lean_object* v___y_1052_, lean_object* v___y_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_, lean_object* v___y_1058_, lean_object* v___y_1059_){
_start:
{
lean_object* v___y_1061_; uint8_t v___y_1062_; 
{
struct lean_results_1 _res = l_Lean_Meta_getBitVecValue_x3f(v_r_1049_, v___y_1056_, v___y_1057_, v___y_1058_, v___y_1059_);
v___y_1061_ = _res.v0;
v___y_1062_ = _res.v1;
}
if (v___y_1062_ == 0)
{
if (lean_obj_tag(v___y_1061_) == 1)
{
lean_object* v_val_1063_; lean_object* v___x_1065_; uint8_t v_isShared_1066_; uint8_t v_isSharedCheck_1077_; 
v_val_1063_ = lean_ctor_get(v___y_1061_, 0);
v_isSharedCheck_1077_ = !lean_is_exclusive(v___y_1061_);
if (v_isSharedCheck_1077_ == 0)
{
v___x_1065_ = v___y_1061_;
v_isShared_1066_ = v_isSharedCheck_1077_;
goto v_resetjp_1064_;
}
else
{
lean_inc(v_val_1063_);
lean_dec(v___y_1061_);
v___x_1065_ = lean_box(0);
v_isShared_1066_ = v_isSharedCheck_1077_;
goto v_resetjp_1064_;
}
v_resetjp_1064_:
{
lean_object* v_fst_1067_; lean_object* v_snd_1068_; lean_object* v___x_1069_; lean_object* v___y_1070_; uint8_t v___y_1071_; 
v_fst_1067_ = lean_ctor_get(v_val_1063_, 0);
lean_inc(v_fst_1067_);
v_snd_1068_ = lean_ctor_get(v_val_1063_, 1);
lean_inc(v_snd_1068_);
lean_dec(v_val_1063_);
v___x_1069_ = l_BitVec_clzFast(v_fst_1067_, v_snd_1068_);
lean_dec(v_snd_1068_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg(v_fst_1067_, v___x_1069_, v___y_1054_, v___y_1055_, v___y_1056_, v___y_1057_, v___y_1058_, v___y_1059_);
v___y_1070_ = _res.v0;
v___y_1071_ = _res.v1;
}
if (v___y_1071_ == 0)
{
lean_object* v___x_1073_; 
if (v_isShared_1066_ == 0)
{
lean_ctor_set(v___x_1065_, 0, v___y_1070_);
v___x_1073_ = v___x_1065_;
goto v_reusejp_1072_;
}
else
{
lean_object* v_reuseFailAlloc_1075_; 
v_reuseFailAlloc_1075_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1075_, 0, v___y_1070_);
v___x_1073_ = v_reuseFailAlloc_1075_;
goto v_reusejp_1072_;
}
v_reusejp_1072_:
{
uint8_t v_tag_1074_; 
v_tag_1074_ = 0;
struct lean_results_1 _res = {v___x_1073_, v_tag_1074_};
return _res;
}
}
else
{
uint8_t v_tag_1076_; 
lean_del_object(v___x_1065_);
v_tag_1076_ = 1;
struct lean_results_1 _res = {v___y_1070_, v_tag_1076_};
return _res;
}
}
}
else
{
lean_object* v___x_1078_; uint8_t v_tag_1079_; 
lean_dec(v___y_1061_);
v___x_1078_ = lean_box(0);
v_tag_1079_ = 0;
struct lean_results_1 _res = {v___x_1078_, v_tag_1079_};
return _res;
}
}
else
{
uint8_t v_tag_1080_; 
v_tag_1080_ = 1;
struct lean_results_1 _res = {v___y_1061_, v_tag_1080_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVClz___lam__0___boxed(lean_object* v_r_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_, lean_object* v___y_1090_, lean_object* v___y_1091_, lean_object* v___y_1092_){
_start:
{
lean_object* v_res_1093_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVClz___lam__0(v_r_1081_, v___y_1082_, v___y_1083_, v___y_1084_, v___y_1085_, v___y_1086_, v___y_1087_, v___y_1088_, v___y_1089_, v___y_1090_, v___y_1091_);
v_res_1093_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1093_, 0, _res.v0);
}
lean_dec(v___y_1091_);
lean_dec_ref(v___y_1090_);
lean_dec(v___y_1089_);
lean_dec_ref(v___y_1088_);
lean_dec(v___y_1087_);
lean_dec_ref(v___y_1086_);
lean_dec(v___y_1085_);
lean_dec_ref(v___y_1084_);
lean_dec(v___y_1083_);
lean_dec(v___y_1082_);
return v_res_1093_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVClz(lean_object* v_e_1099_, lean_object* v_a_1100_, lean_object* v_a_1101_, lean_object* v_a_1102_, lean_object* v_a_1103_, lean_object* v_a_1104_, lean_object* v_a_1105_, lean_object* v_a_1106_, lean_object* v_a_1107_, lean_object* v_a_1108_, lean_object* v_a_1109_){
_start:
{
lean_object* v___x_1111_; lean_object* v___x_1112_; uint8_t v___x_1113_; 
v___x_1111_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVClz___closed__1));
v___x_1112_ = lean_unsigned_to_nat(2u);
v___x_1113_ = l_Lean_Expr_isAppOfArity(v_e_1099_, v___x_1111_, v___x_1112_);
if (v___x_1113_ == 0)
{
lean_object* v___x_1114_; uint8_t v_tag_1115_; 
lean_dec_ref(v_e_1099_);
v___x_1114_ = lean_box(0);
v_tag_1115_ = 0;
struct lean_results_1 _res = {v___x_1114_, v_tag_1115_};
return _res;
}
else
{
lean_object* v___f_1116_; 
v___f_1116_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVClz___closed__2));
return l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp(v_e_1099_, v___f_1116_, v_a_1100_, v_a_1101_, v_a_1102_, v_a_1103_, v_a_1104_, v_a_1105_, v_a_1106_, v_a_1107_, v_a_1108_, v_a_1109_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVClz___boxed(lean_object* v_e_1119_, lean_object* v_a_1120_, lean_object* v_a_1121_, lean_object* v_a_1122_, lean_object* v_a_1123_, lean_object* v_a_1124_, lean_object* v_a_1125_, lean_object* v_a_1126_, lean_object* v_a_1127_, lean_object* v_a_1128_, lean_object* v_a_1129_, lean_object* v_a_1130_){
_start:
{
lean_object* v_res_1131_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVClz(v_e_1119_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_, v_a_1124_, v_a_1125_, v_a_1126_, v_a_1127_, v_a_1128_, v_a_1129_);
v_res_1131_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1131_, 0, _res.v0);
}
lean_dec(v_a_1129_);
lean_dec_ref(v_a_1128_);
lean_dec(v_a_1127_);
lean_dec_ref(v_a_1126_);
lean_dec(v_a_1125_);
lean_dec_ref(v_a_1124_);
lean_dec(v_a_1123_);
lean_dec_ref(v_a_1122_);
lean_dec(v_a_1121_);
lean_dec(v_a_1120_);
return v_res_1131_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVClz___regBuiltin_Lean_Meta_Grind_propagateBVClz_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_3163129259____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_1133_; lean_object* v___x_1134_; 
v___x_1133_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVClz___closed__1));
v___x_1134_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateBVClz___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(v___x_1133_, v___x_1134_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVClz___regBuiltin_Lean_Meta_Grind_propagateBVClz_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_3163129259____hygCtx___hyg_9____boxed(lean_object* v_a_1137_){
_start:
{
lean_object* v_res_1138_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVClz___regBuiltin_Lean_Meta_Grind_propagateBVClz_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_3163129259____hygCtx___hyg_9_();
v_res_1138_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1138_, 0, _res.v0);
}
return v_res_1138_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVCpop___lam__0(lean_object* v_r_1139_, lean_object* v___y_1140_, lean_object* v___y_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_, lean_object* v___y_1144_, lean_object* v___y_1145_, lean_object* v___y_1146_, lean_object* v___y_1147_, lean_object* v___y_1148_, lean_object* v___y_1149_){
_start:
{
lean_object* v___y_1151_; uint8_t v___y_1152_; 
{
struct lean_results_1 _res = l_Lean_Meta_getBitVecValue_x3f(v_r_1139_, v___y_1146_, v___y_1147_, v___y_1148_, v___y_1149_);
v___y_1151_ = _res.v0;
v___y_1152_ = _res.v1;
}
if (v___y_1152_ == 0)
{
if (lean_obj_tag(v___y_1151_) == 1)
{
lean_object* v_val_1153_; lean_object* v___x_1155_; uint8_t v_isShared_1156_; uint8_t v_isSharedCheck_1167_; 
v_val_1153_ = lean_ctor_get(v___y_1151_, 0);
v_isSharedCheck_1167_ = !lean_is_exclusive(v___y_1151_);
if (v_isSharedCheck_1167_ == 0)
{
v___x_1155_ = v___y_1151_;
v_isShared_1156_ = v_isSharedCheck_1167_;
goto v_resetjp_1154_;
}
else
{
lean_inc(v_val_1153_);
lean_dec(v___y_1151_);
v___x_1155_ = lean_box(0);
v_isShared_1156_ = v_isSharedCheck_1167_;
goto v_resetjp_1154_;
}
v_resetjp_1154_:
{
lean_object* v_fst_1157_; lean_object* v_snd_1158_; lean_object* v___x_1159_; lean_object* v___y_1160_; uint8_t v___y_1161_; 
v_fst_1157_ = lean_ctor_get(v_val_1153_, 0);
lean_inc_n(v_fst_1157_, 2);
v_snd_1158_ = lean_ctor_get(v_val_1153_, 1);
lean_inc(v_snd_1158_);
lean_dec(v_val_1153_);
v___x_1159_ = l_BitVec_cpop(v_fst_1157_, v_snd_1158_);
lean_dec(v_snd_1158_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg(v_fst_1157_, v___x_1159_, v___y_1144_, v___y_1145_, v___y_1146_, v___y_1147_, v___y_1148_, v___y_1149_);
v___y_1160_ = _res.v0;
v___y_1161_ = _res.v1;
}
if (v___y_1161_ == 0)
{
lean_object* v___x_1163_; 
if (v_isShared_1156_ == 0)
{
lean_ctor_set(v___x_1155_, 0, v___y_1160_);
v___x_1163_ = v___x_1155_;
goto v_reusejp_1162_;
}
else
{
lean_object* v_reuseFailAlloc_1165_; 
v_reuseFailAlloc_1165_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1165_, 0, v___y_1160_);
v___x_1163_ = v_reuseFailAlloc_1165_;
goto v_reusejp_1162_;
}
v_reusejp_1162_:
{
uint8_t v_tag_1164_; 
v_tag_1164_ = 0;
struct lean_results_1 _res = {v___x_1163_, v_tag_1164_};
return _res;
}
}
else
{
uint8_t v_tag_1166_; 
lean_del_object(v___x_1155_);
v_tag_1166_ = 1;
struct lean_results_1 _res = {v___y_1160_, v_tag_1166_};
return _res;
}
}
}
else
{
lean_object* v___x_1168_; uint8_t v_tag_1169_; 
lean_dec(v___y_1151_);
v___x_1168_ = lean_box(0);
v_tag_1169_ = 0;
struct lean_results_1 _res = {v___x_1168_, v_tag_1169_};
return _res;
}
}
else
{
uint8_t v_tag_1170_; 
v_tag_1170_ = 1;
struct lean_results_1 _res = {v___y_1151_, v_tag_1170_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVCpop___lam__0___boxed(lean_object* v_r_1171_, lean_object* v___y_1172_, lean_object* v___y_1173_, lean_object* v___y_1174_, lean_object* v___y_1175_, lean_object* v___y_1176_, lean_object* v___y_1177_, lean_object* v___y_1178_, lean_object* v___y_1179_, lean_object* v___y_1180_, lean_object* v___y_1181_, lean_object* v___y_1182_){
_start:
{
lean_object* v_res_1183_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVCpop___lam__0(v_r_1171_, v___y_1172_, v___y_1173_, v___y_1174_, v___y_1175_, v___y_1176_, v___y_1177_, v___y_1178_, v___y_1179_, v___y_1180_, v___y_1181_);
v_res_1183_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1183_, 0, _res.v0);
}
lean_dec(v___y_1181_);
lean_dec_ref(v___y_1180_);
lean_dec(v___y_1179_);
lean_dec_ref(v___y_1178_);
lean_dec(v___y_1177_);
lean_dec_ref(v___y_1176_);
lean_dec(v___y_1175_);
lean_dec_ref(v___y_1174_);
lean_dec(v___y_1173_);
lean_dec(v___y_1172_);
return v_res_1183_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVCpop(lean_object* v_e_1189_, lean_object* v_a_1190_, lean_object* v_a_1191_, lean_object* v_a_1192_, lean_object* v_a_1193_, lean_object* v_a_1194_, lean_object* v_a_1195_, lean_object* v_a_1196_, lean_object* v_a_1197_, lean_object* v_a_1198_, lean_object* v_a_1199_){
_start:
{
lean_object* v___x_1201_; lean_object* v___x_1202_; uint8_t v___x_1203_; 
v___x_1201_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVCpop___closed__1));
v___x_1202_ = lean_unsigned_to_nat(2u);
v___x_1203_ = l_Lean_Expr_isAppOfArity(v_e_1189_, v___x_1201_, v___x_1202_);
if (v___x_1203_ == 0)
{
lean_object* v___x_1204_; uint8_t v_tag_1205_; 
lean_dec_ref(v_e_1189_);
v___x_1204_ = lean_box(0);
v_tag_1205_ = 0;
struct lean_results_1 _res = {v___x_1204_, v_tag_1205_};
return _res;
}
else
{
lean_object* v___f_1206_; 
v___f_1206_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVCpop___closed__2));
return l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp(v_e_1189_, v___f_1206_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_, v_a_1194_, v_a_1195_, v_a_1196_, v_a_1197_, v_a_1198_, v_a_1199_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVCpop___boxed(lean_object* v_e_1209_, lean_object* v_a_1210_, lean_object* v_a_1211_, lean_object* v_a_1212_, lean_object* v_a_1213_, lean_object* v_a_1214_, lean_object* v_a_1215_, lean_object* v_a_1216_, lean_object* v_a_1217_, lean_object* v_a_1218_, lean_object* v_a_1219_, lean_object* v_a_1220_){
_start:
{
lean_object* v_res_1221_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVCpop(v_e_1209_, v_a_1210_, v_a_1211_, v_a_1212_, v_a_1213_, v_a_1214_, v_a_1215_, v_a_1216_, v_a_1217_, v_a_1218_, v_a_1219_);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVCpop___regBuiltin_Lean_Meta_Grind_propagateBVCpop_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_4094280043____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_1223_; lean_object* v___x_1224_; 
v___x_1223_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVCpop___closed__1));
v___x_1224_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateBVCpop___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(v___x_1223_, v___x_1224_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVCpop___regBuiltin_Lean_Meta_Grind_propagateBVCpop_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_4094280043____hygCtx___hyg_9____boxed(lean_object* v_a_1227_){
_start:
{
lean_object* v_res_1228_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVCpop___regBuiltin_Lean_Meta_Grind_propagateBVCpop_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_4094280043____hygCtx___hyg_9_();
v_res_1228_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1228_, 0, _res.v0);
}
return v_res_1228_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVMsb___lam__0(lean_object* v_r_1229_, lean_object* v___y_1230_, lean_object* v___y_1231_, lean_object* v___y_1232_, lean_object* v___y_1233_, lean_object* v___y_1234_, lean_object* v___y_1235_, lean_object* v___y_1236_, lean_object* v___y_1237_, lean_object* v___y_1238_, lean_object* v___y_1239_){
_start:
{
lean_object* v___y_1241_; uint8_t v___y_1242_; 
{
struct lean_results_1 _res = l_Lean_Meta_getBitVecValue_x3f(v_r_1229_, v___y_1236_, v___y_1237_, v___y_1238_, v___y_1239_);
v___y_1241_ = _res.v0;
v___y_1242_ = _res.v1;
}
if (v___y_1242_ == 0)
{
uint8_t v___y_1244_; 
if (lean_obj_tag(v___y_1241_) == 1)
{
lean_object* v_val_1250_; lean_object* v_fst_1251_; lean_object* v_snd_1252_; lean_object* v___x_1253_; uint8_t v___x_1254_; 
v_val_1250_ = lean_ctor_get(v___y_1241_, 0);
lean_inc(v_val_1250_);
lean_dec_ref_known(v___y_1241_, 1);
v_fst_1251_ = lean_ctor_get(v_val_1250_, 0);
lean_inc(v_fst_1251_);
v_snd_1252_ = lean_ctor_get(v_val_1250_, 1);
lean_inc(v_snd_1252_);
lean_dec(v_val_1250_);
v___x_1253_ = lean_unsigned_to_nat(0u);
v___x_1254_ = lean_nat_dec_lt(v___x_1253_, v_fst_1251_);
if (v___x_1254_ == 0)
{
lean_dec(v_snd_1252_);
lean_dec(v_fst_1251_);
v___y_1244_ = v___x_1254_;
goto v___jp_1243_;
}
else
{
lean_object* v___x_1255_; lean_object* v___x_1256_; uint8_t v___x_1257_; 
v___x_1255_ = lean_unsigned_to_nat(1u);
v___x_1256_ = lean_nat_sub(v_fst_1251_, v___x_1255_);
lean_dec(v_fst_1251_);
v___x_1257_ = l_Nat_testBit(v_snd_1252_, v___x_1256_);
lean_dec(v___x_1256_);
lean_dec(v_snd_1252_);
v___y_1244_ = v___x_1257_;
goto v___jp_1243_;
}
}
else
{
lean_object* v___x_1258_; uint8_t v_tag_1259_; 
lean_dec(v___y_1241_);
v___x_1258_ = lean_box(0);
v_tag_1259_ = 0;
struct lean_results_1 _res = {v___x_1258_, v_tag_1259_};
return _res;
}
v___jp_1243_:
{
lean_object* v___y_1245_; uint8_t v___y_1246_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg(v___y_1244_, v___y_1234_, v___y_1235_, v___y_1236_, v___y_1237_, v___y_1238_, v___y_1239_);
v___y_1245_ = _res.v0;
v___y_1246_ = _res.v1;
}
if (v___y_1246_ == 0)
{
lean_object* v___x_1247_; uint8_t v_tag_1248_; 
v___x_1247_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1247_, 0, v___y_1245_);
v_tag_1248_ = 0;
struct lean_results_1 _res = {v___x_1247_, v_tag_1248_};
return _res;
}
else
{
uint8_t v_tag_1249_; 
v_tag_1249_ = 1;
struct lean_results_1 _res = {v___y_1245_, v_tag_1249_};
return _res;
}
}
}
else
{
uint8_t v_tag_1260_; 
v_tag_1260_ = 1;
struct lean_results_1 _res = {v___y_1241_, v_tag_1260_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVMsb___lam__0___boxed(lean_object* v_r_1261_, lean_object* v___y_1262_, lean_object* v___y_1263_, lean_object* v___y_1264_, lean_object* v___y_1265_, lean_object* v___y_1266_, lean_object* v___y_1267_, lean_object* v___y_1268_, lean_object* v___y_1269_, lean_object* v___y_1270_, lean_object* v___y_1271_, lean_object* v___y_1272_){
_start:
{
lean_object* v_res_1273_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVMsb___lam__0(v_r_1261_, v___y_1262_, v___y_1263_, v___y_1264_, v___y_1265_, v___y_1266_, v___y_1267_, v___y_1268_, v___y_1269_, v___y_1270_, v___y_1271_);
v_res_1273_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1273_, 0, _res.v0);
}
lean_dec(v___y_1271_);
lean_dec_ref(v___y_1270_);
lean_dec(v___y_1269_);
lean_dec_ref(v___y_1268_);
lean_dec(v___y_1267_);
lean_dec_ref(v___y_1266_);
lean_dec(v___y_1265_);
lean_dec_ref(v___y_1264_);
lean_dec(v___y_1263_);
lean_dec(v___y_1262_);
return v_res_1273_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVMsb(lean_object* v_e_1279_, lean_object* v_a_1280_, lean_object* v_a_1281_, lean_object* v_a_1282_, lean_object* v_a_1283_, lean_object* v_a_1284_, lean_object* v_a_1285_, lean_object* v_a_1286_, lean_object* v_a_1287_, lean_object* v_a_1288_, lean_object* v_a_1289_){
_start:
{
lean_object* v___x_1291_; lean_object* v___x_1292_; uint8_t v___x_1293_; 
v___x_1291_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVMsb___closed__1));
v___x_1292_ = lean_unsigned_to_nat(2u);
v___x_1293_ = l_Lean_Expr_isAppOfArity(v_e_1279_, v___x_1291_, v___x_1292_);
if (v___x_1293_ == 0)
{
lean_object* v___x_1294_; uint8_t v_tag_1295_; 
lean_dec_ref(v_e_1279_);
v___x_1294_ = lean_box(0);
v_tag_1295_ = 0;
struct lean_results_1 _res = {v___x_1294_, v_tag_1295_};
return _res;
}
else
{
lean_object* v___f_1296_; 
v___f_1296_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVMsb___closed__2));
return l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp(v_e_1279_, v___f_1296_, v_a_1280_, v_a_1281_, v_a_1282_, v_a_1283_, v_a_1284_, v_a_1285_, v_a_1286_, v_a_1287_, v_a_1288_, v_a_1289_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVMsb___boxed(lean_object* v_e_1299_, lean_object* v_a_1300_, lean_object* v_a_1301_, lean_object* v_a_1302_, lean_object* v_a_1303_, lean_object* v_a_1304_, lean_object* v_a_1305_, lean_object* v_a_1306_, lean_object* v_a_1307_, lean_object* v_a_1308_, lean_object* v_a_1309_, lean_object* v_a_1310_){
_start:
{
lean_object* v_res_1311_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVMsb(v_e_1299_, v_a_1300_, v_a_1301_, v_a_1302_, v_a_1303_, v_a_1304_, v_a_1305_, v_a_1306_, v_a_1307_, v_a_1308_, v_a_1309_);
v_res_1311_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1311_, 0, _res.v0);
}
lean_dec(v_a_1309_);
lean_dec_ref(v_a_1308_);
lean_dec(v_a_1307_);
lean_dec_ref(v_a_1306_);
lean_dec(v_a_1305_);
lean_dec_ref(v_a_1304_);
lean_dec(v_a_1303_);
lean_dec_ref(v_a_1302_);
lean_dec(v_a_1301_);
lean_dec(v_a_1300_);
return v_res_1311_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVMsb___regBuiltin_Lean_Meta_Grind_propagateBVMsb_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1379739246____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_1313_; lean_object* v___x_1314_; 
v___x_1313_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVMsb___closed__1));
v___x_1314_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateBVMsb___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(v___x_1313_, v___x_1314_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVMsb___regBuiltin_Lean_Meta_Grind_propagateBVMsb_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1379739246____hygCtx___hyg_9____boxed(lean_object* v_a_1317_){
_start:
{
lean_object* v_res_1318_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVMsb___regBuiltin_Lean_Meta_Grind_propagateBVMsb_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1379739246____hygCtx___hyg_9_();
v_res_1318_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1318_, 0, _res.v0);
}
return v_res_1318_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVToNat___lam__0(lean_object* v_r_1319_, lean_object* v___y_1320_, lean_object* v___y_1321_, lean_object* v___y_1322_, lean_object* v___y_1323_, lean_object* v___y_1324_, lean_object* v___y_1325_, lean_object* v___y_1326_, lean_object* v___y_1327_, lean_object* v___y_1328_, lean_object* v___y_1329_){
_start:
{
lean_object* v___y_1331_; uint8_t v___y_1332_; 
{
struct lean_results_1 _res = l_Lean_Meta_getBitVecValue_x3f(v_r_1319_, v___y_1326_, v___y_1327_, v___y_1328_, v___y_1329_);
v___y_1331_ = _res.v0;
v___y_1332_ = _res.v1;
}
if (v___y_1332_ == 0)
{
if (lean_obj_tag(v___y_1331_) == 1)
{
lean_object* v_val_1333_; lean_object* v___x_1335_; uint8_t v_isShared_1336_; uint8_t v_isSharedCheck_1346_; 
v_val_1333_ = lean_ctor_get(v___y_1331_, 0);
v_isSharedCheck_1346_ = !lean_is_exclusive(v___y_1331_);
if (v_isSharedCheck_1346_ == 0)
{
v___x_1335_ = v___y_1331_;
v_isShared_1336_ = v_isSharedCheck_1346_;
goto v_resetjp_1334_;
}
else
{
lean_inc(v_val_1333_);
lean_dec(v___y_1331_);
v___x_1335_ = lean_box(0);
v_isShared_1336_ = v_isSharedCheck_1346_;
goto v_resetjp_1334_;
}
v_resetjp_1334_:
{
lean_object* v_snd_1337_; lean_object* v___x_1338_; lean_object* v___y_1339_; uint8_t v___y_1340_; 
v_snd_1337_ = lean_ctor_get(v_val_1333_, 1);
lean_inc(v_snd_1337_);
lean_dec(v_val_1333_);
v___x_1338_ = l_Lean_mkNatLit(v_snd_1337_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v___x_1338_, v___y_1324_, v___y_1325_, v___y_1326_, v___y_1327_, v___y_1328_, v___y_1329_);
v___y_1339_ = _res.v0;
v___y_1340_ = _res.v1;
}
if (v___y_1340_ == 0)
{
lean_object* v___x_1342_; 
if (v_isShared_1336_ == 0)
{
lean_ctor_set(v___x_1335_, 0, v___y_1339_);
v___x_1342_ = v___x_1335_;
goto v_reusejp_1341_;
}
else
{
lean_object* v_reuseFailAlloc_1344_; 
v_reuseFailAlloc_1344_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1344_, 0, v___y_1339_);
v___x_1342_ = v_reuseFailAlloc_1344_;
goto v_reusejp_1341_;
}
v_reusejp_1341_:
{
uint8_t v_tag_1343_; 
v_tag_1343_ = 0;
struct lean_results_1 _res = {v___x_1342_, v_tag_1343_};
return _res;
}
}
else
{
uint8_t v_tag_1345_; 
lean_del_object(v___x_1335_);
v_tag_1345_ = 1;
struct lean_results_1 _res = {v___y_1339_, v_tag_1345_};
return _res;
}
}
}
else
{
lean_object* v___x_1347_; uint8_t v_tag_1348_; 
lean_dec(v___y_1331_);
v___x_1347_ = lean_box(0);
v_tag_1348_ = 0;
struct lean_results_1 _res = {v___x_1347_, v_tag_1348_};
return _res;
}
}
else
{
uint8_t v_tag_1349_; 
v_tag_1349_ = 1;
struct lean_results_1 _res = {v___y_1331_, v_tag_1349_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVToNat___lam__0___boxed(lean_object* v_r_1350_, lean_object* v___y_1351_, lean_object* v___y_1352_, lean_object* v___y_1353_, lean_object* v___y_1354_, lean_object* v___y_1355_, lean_object* v___y_1356_, lean_object* v___y_1357_, lean_object* v___y_1358_, lean_object* v___y_1359_, lean_object* v___y_1360_, lean_object* v___y_1361_){
_start:
{
lean_object* v_res_1362_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVToNat___lam__0(v_r_1350_, v___y_1351_, v___y_1352_, v___y_1353_, v___y_1354_, v___y_1355_, v___y_1356_, v___y_1357_, v___y_1358_, v___y_1359_, v___y_1360_);
v_res_1362_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1362_, 0, _res.v0);
}
lean_dec(v___y_1360_);
lean_dec_ref(v___y_1359_);
lean_dec(v___y_1358_);
lean_dec_ref(v___y_1357_);
lean_dec(v___y_1356_);
lean_dec_ref(v___y_1355_);
lean_dec(v___y_1354_);
lean_dec_ref(v___y_1353_);
lean_dec(v___y_1352_);
lean_dec(v___y_1351_);
return v_res_1362_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVToNat(lean_object* v_e_1368_, lean_object* v_a_1369_, lean_object* v_a_1370_, lean_object* v_a_1371_, lean_object* v_a_1372_, lean_object* v_a_1373_, lean_object* v_a_1374_, lean_object* v_a_1375_, lean_object* v_a_1376_, lean_object* v_a_1377_, lean_object* v_a_1378_){
_start:
{
lean_object* v___x_1380_; lean_object* v___x_1381_; uint8_t v___x_1382_; 
v___x_1380_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVToNat___closed__1));
v___x_1381_ = lean_unsigned_to_nat(2u);
v___x_1382_ = l_Lean_Expr_isAppOfArity(v_e_1368_, v___x_1380_, v___x_1381_);
if (v___x_1382_ == 0)
{
lean_object* v___x_1383_; uint8_t v_tag_1384_; 
lean_dec_ref(v_e_1368_);
v___x_1383_ = lean_box(0);
v_tag_1384_ = 0;
struct lean_results_1 _res = {v___x_1383_, v_tag_1384_};
return _res;
}
else
{
lean_object* v___f_1385_; 
v___f_1385_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVToNat___closed__2));
return l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp(v_e_1368_, v___f_1385_, v_a_1369_, v_a_1370_, v_a_1371_, v_a_1372_, v_a_1373_, v_a_1374_, v_a_1375_, v_a_1376_, v_a_1377_, v_a_1378_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVToNat___boxed(lean_object* v_e_1388_, lean_object* v_a_1389_, lean_object* v_a_1390_, lean_object* v_a_1391_, lean_object* v_a_1392_, lean_object* v_a_1393_, lean_object* v_a_1394_, lean_object* v_a_1395_, lean_object* v_a_1396_, lean_object* v_a_1397_, lean_object* v_a_1398_, lean_object* v_a_1399_){
_start:
{
lean_object* v_res_1400_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVToNat(v_e_1388_, v_a_1389_, v_a_1390_, v_a_1391_, v_a_1392_, v_a_1393_, v_a_1394_, v_a_1395_, v_a_1396_, v_a_1397_, v_a_1398_);
v_res_1400_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1400_, 0, _res.v0);
}
lean_dec(v_a_1398_);
lean_dec_ref(v_a_1397_);
lean_dec(v_a_1396_);
lean_dec_ref(v_a_1395_);
lean_dec(v_a_1394_);
lean_dec_ref(v_a_1393_);
lean_dec(v_a_1392_);
lean_dec_ref(v_a_1391_);
lean_dec(v_a_1390_);
lean_dec(v_a_1389_);
return v_res_1400_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVToNat___regBuiltin_Lean_Meta_Grind_propagateBVToNat_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1265925494____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_1402_; lean_object* v___x_1403_; 
v___x_1402_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVToNat___closed__1));
v___x_1403_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateBVToNat___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(v___x_1402_, v___x_1403_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVToNat___regBuiltin_Lean_Meta_Grind_propagateBVToNat_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1265925494____hygCtx___hyg_9____boxed(lean_object* v_a_1406_){
_start:
{
lean_object* v_res_1407_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVToNat___regBuiltin_Lean_Meta_Grind_propagateBVToNat_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1265925494____hygCtx___hyg_9_();
v_res_1407_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1407_, 0, _res.v0);
}
return v_res_1407_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVToInt___lam__0(lean_object* v_r_1408_, lean_object* v___y_1409_, lean_object* v___y_1410_, lean_object* v___y_1411_, lean_object* v___y_1412_, lean_object* v___y_1413_, lean_object* v___y_1414_, lean_object* v___y_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_, lean_object* v___y_1418_){
_start:
{
lean_object* v___y_1420_; uint8_t v___y_1421_; 
{
struct lean_results_1 _res = l_Lean_Meta_getBitVecValue_x3f(v_r_1408_, v___y_1415_, v___y_1416_, v___y_1417_, v___y_1418_);
v___y_1420_ = _res.v0;
v___y_1421_ = _res.v1;
}
if (v___y_1421_ == 0)
{
if (lean_obj_tag(v___y_1420_) == 1)
{
lean_object* v_val_1422_; lean_object* v___x_1424_; uint8_t v_isShared_1425_; uint8_t v_isSharedCheck_1437_; 
v_val_1422_ = lean_ctor_get(v___y_1420_, 0);
v_isSharedCheck_1437_ = !lean_is_exclusive(v___y_1420_);
if (v_isSharedCheck_1437_ == 0)
{
v___x_1424_ = v___y_1420_;
v_isShared_1425_ = v_isSharedCheck_1437_;
goto v_resetjp_1423_;
}
else
{
lean_inc(v_val_1422_);
lean_dec(v___y_1420_);
v___x_1424_ = lean_box(0);
v_isShared_1425_ = v_isSharedCheck_1437_;
goto v_resetjp_1423_;
}
v_resetjp_1423_:
{
lean_object* v_fst_1426_; lean_object* v_snd_1427_; lean_object* v___x_1428_; lean_object* v___x_1429_; lean_object* v___y_1430_; uint8_t v___y_1431_; 
v_fst_1426_ = lean_ctor_get(v_val_1422_, 0);
lean_inc(v_fst_1426_);
v_snd_1427_ = lean_ctor_get(v_val_1422_, 1);
lean_inc(v_snd_1427_);
lean_dec(v_val_1422_);
v___x_1428_ = l_BitVec_toInt(v_fst_1426_, v_snd_1427_);
lean_dec(v_fst_1426_);
v___x_1429_ = l_Lean_mkIntLit(v___x_1428_);
lean_dec(v___x_1428_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v___x_1429_, v___y_1413_, v___y_1414_, v___y_1415_, v___y_1416_, v___y_1417_, v___y_1418_);
v___y_1430_ = _res.v0;
v___y_1431_ = _res.v1;
}
if (v___y_1431_ == 0)
{
lean_object* v___x_1433_; 
if (v_isShared_1425_ == 0)
{
lean_ctor_set(v___x_1424_, 0, v___y_1430_);
v___x_1433_ = v___x_1424_;
goto v_reusejp_1432_;
}
else
{
lean_object* v_reuseFailAlloc_1435_; 
v_reuseFailAlloc_1435_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1435_, 0, v___y_1430_);
v___x_1433_ = v_reuseFailAlloc_1435_;
goto v_reusejp_1432_;
}
v_reusejp_1432_:
{
uint8_t v_tag_1434_; 
v_tag_1434_ = 0;
struct lean_results_1 _res = {v___x_1433_, v_tag_1434_};
return _res;
}
}
else
{
uint8_t v_tag_1436_; 
lean_del_object(v___x_1424_);
v_tag_1436_ = 1;
struct lean_results_1 _res = {v___y_1430_, v_tag_1436_};
return _res;
}
}
}
else
{
lean_object* v___x_1438_; uint8_t v_tag_1439_; 
lean_dec(v___y_1420_);
v___x_1438_ = lean_box(0);
v_tag_1439_ = 0;
struct lean_results_1 _res = {v___x_1438_, v_tag_1439_};
return _res;
}
}
else
{
uint8_t v_tag_1440_; 
v_tag_1440_ = 1;
struct lean_results_1 _res = {v___y_1420_, v_tag_1440_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVToInt___lam__0___boxed(lean_object* v_r_1441_, lean_object* v___y_1442_, lean_object* v___y_1443_, lean_object* v___y_1444_, lean_object* v___y_1445_, lean_object* v___y_1446_, lean_object* v___y_1447_, lean_object* v___y_1448_, lean_object* v___y_1449_, lean_object* v___y_1450_, lean_object* v___y_1451_, lean_object* v___y_1452_){
_start:
{
lean_object* v_res_1453_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVToInt___lam__0(v_r_1441_, v___y_1442_, v___y_1443_, v___y_1444_, v___y_1445_, v___y_1446_, v___y_1447_, v___y_1448_, v___y_1449_, v___y_1450_, v___y_1451_);
v_res_1453_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1453_, 0, _res.v0);
}
lean_dec(v___y_1451_);
lean_dec_ref(v___y_1450_);
lean_dec(v___y_1449_);
lean_dec_ref(v___y_1448_);
lean_dec(v___y_1447_);
lean_dec_ref(v___y_1446_);
lean_dec(v___y_1445_);
lean_dec_ref(v___y_1444_);
lean_dec(v___y_1443_);
lean_dec(v___y_1442_);
return v_res_1453_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVToInt(lean_object* v_e_1459_, lean_object* v_a_1460_, lean_object* v_a_1461_, lean_object* v_a_1462_, lean_object* v_a_1463_, lean_object* v_a_1464_, lean_object* v_a_1465_, lean_object* v_a_1466_, lean_object* v_a_1467_, lean_object* v_a_1468_, lean_object* v_a_1469_){
_start:
{
lean_object* v___x_1471_; lean_object* v___x_1472_; uint8_t v___x_1473_; 
v___x_1471_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVToInt___closed__1));
v___x_1472_ = lean_unsigned_to_nat(2u);
v___x_1473_ = l_Lean_Expr_isAppOfArity(v_e_1459_, v___x_1471_, v___x_1472_);
if (v___x_1473_ == 0)
{
lean_object* v___x_1474_; uint8_t v_tag_1475_; 
lean_dec_ref(v_e_1459_);
v___x_1474_ = lean_box(0);
v_tag_1475_ = 0;
struct lean_results_1 _res = {v___x_1474_, v_tag_1475_};
return _res;
}
else
{
lean_object* v___f_1476_; 
v___f_1476_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVToInt___closed__2));
return l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp(v_e_1459_, v___f_1476_, v_a_1460_, v_a_1461_, v_a_1462_, v_a_1463_, v_a_1464_, v_a_1465_, v_a_1466_, v_a_1467_, v_a_1468_, v_a_1469_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVToInt___boxed(lean_object* v_e_1479_, lean_object* v_a_1480_, lean_object* v_a_1481_, lean_object* v_a_1482_, lean_object* v_a_1483_, lean_object* v_a_1484_, lean_object* v_a_1485_, lean_object* v_a_1486_, lean_object* v_a_1487_, lean_object* v_a_1488_, lean_object* v_a_1489_, lean_object* v_a_1490_){
_start:
{
lean_object* v_res_1491_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVToInt(v_e_1479_, v_a_1480_, v_a_1481_, v_a_1482_, v_a_1483_, v_a_1484_, v_a_1485_, v_a_1486_, v_a_1487_, v_a_1488_, v_a_1489_);
v_res_1491_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1491_, 0, _res.v0);
}
lean_dec(v_a_1489_);
lean_dec_ref(v_a_1488_);
lean_dec(v_a_1487_);
lean_dec_ref(v_a_1486_);
lean_dec(v_a_1485_);
lean_dec_ref(v_a_1484_);
lean_dec(v_a_1483_);
lean_dec_ref(v_a_1482_);
lean_dec(v_a_1481_);
lean_dec(v_a_1480_);
return v_res_1491_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVToInt___regBuiltin_Lean_Meta_Grind_propagateBVToInt_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_2998338308____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_1493_; lean_object* v___x_1494_; 
v___x_1493_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVToInt___closed__1));
v___x_1494_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateBVToInt___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(v___x_1493_, v___x_1494_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVToInt___regBuiltin_Lean_Meta_Grind_propagateBVToInt_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_2998338308____hygCtx___hyg_9____boxed(lean_object* v_a_1497_){
_start:
{
lean_object* v_res_1498_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVToInt___regBuiltin_Lean_Meta_Grind_propagateBVToInt_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_2998338308____hygCtx___hyg_9_();
v_res_1498_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1498_, 0, _res.v0);
}
return v_res_1498_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVOfNat___lam__0(lean_object* v_val_1499_, lean_object* v_r_1500_, lean_object* v___y_1501_, lean_object* v___y_1502_, lean_object* v___y_1503_, lean_object* v___y_1504_, lean_object* v___y_1505_, lean_object* v___y_1506_, lean_object* v___y_1507_, lean_object* v___y_1508_, lean_object* v___y_1509_, lean_object* v___y_1510_){
_start:
{
lean_object* v___y_1512_; uint8_t v___y_1513_; 
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v_r_1500_, v___y_1507_, v___y_1508_, v___y_1509_, v___y_1510_);
v___y_1512_ = _res.v0;
v___y_1513_ = _res.v1;
}
if (v___y_1513_ == 0)
{
if (lean_obj_tag(v___y_1512_) == 1)
{
lean_object* v_val_1514_; lean_object* v___x_1516_; uint8_t v_isShared_1517_; uint8_t v_isSharedCheck_1526_; 
v_val_1514_ = lean_ctor_get(v___y_1512_, 0);
v_isSharedCheck_1526_ = !lean_is_exclusive(v___y_1512_);
if (v_isSharedCheck_1526_ == 0)
{
v___x_1516_ = v___y_1512_;
v_isShared_1517_ = v_isSharedCheck_1526_;
goto v_resetjp_1515_;
}
else
{
lean_inc(v_val_1514_);
lean_dec(v___y_1512_);
v___x_1516_ = lean_box(0);
v_isShared_1517_ = v_isSharedCheck_1526_;
goto v_resetjp_1515_;
}
v_resetjp_1515_:
{
lean_object* v___x_1518_; lean_object* v___y_1519_; uint8_t v___y_1520_; 
v___x_1518_ = l_BitVec_ofNat(v_val_1499_, v_val_1514_);
lean_dec(v_val_1514_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg(v_val_1499_, v___x_1518_, v___y_1505_, v___y_1506_, v___y_1507_, v___y_1508_, v___y_1509_, v___y_1510_);
v___y_1519_ = _res.v0;
v___y_1520_ = _res.v1;
}
if (v___y_1520_ == 0)
{
lean_object* v___x_1522_; 
if (v_isShared_1517_ == 0)
{
lean_ctor_set(v___x_1516_, 0, v___y_1519_);
v___x_1522_ = v___x_1516_;
goto v_reusejp_1521_;
}
else
{
lean_object* v_reuseFailAlloc_1524_; 
v_reuseFailAlloc_1524_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1524_, 0, v___y_1519_);
v___x_1522_ = v_reuseFailAlloc_1524_;
goto v_reusejp_1521_;
}
v_reusejp_1521_:
{
uint8_t v_tag_1523_; 
v_tag_1523_ = 0;
struct lean_results_1 _res = {v___x_1522_, v_tag_1523_};
return _res;
}
}
else
{
uint8_t v_tag_1525_; 
lean_del_object(v___x_1516_);
v_tag_1525_ = 1;
struct lean_results_1 _res = {v___y_1519_, v_tag_1525_};
return _res;
}
}
}
else
{
lean_object* v___x_1527_; uint8_t v_tag_1528_; 
lean_dec(v___y_1512_);
lean_dec(v_val_1499_);
v___x_1527_ = lean_box(0);
v_tag_1528_ = 0;
struct lean_results_1 _res = {v___x_1527_, v_tag_1528_};
return _res;
}
}
else
{
uint8_t v_tag_1529_; 
lean_dec(v_val_1499_);
v_tag_1529_ = 1;
struct lean_results_1 _res = {v___y_1512_, v_tag_1529_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVOfNat___lam__0___boxed(lean_object* v_val_1530_, lean_object* v_r_1531_, lean_object* v___y_1532_, lean_object* v___y_1533_, lean_object* v___y_1534_, lean_object* v___y_1535_, lean_object* v___y_1536_, lean_object* v___y_1537_, lean_object* v___y_1538_, lean_object* v___y_1539_, lean_object* v___y_1540_, lean_object* v___y_1541_, lean_object* v___y_1542_){
_start:
{
lean_object* v_res_1543_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVOfNat___lam__0(v_val_1530_, v_r_1531_, v___y_1532_, v___y_1533_, v___y_1534_, v___y_1535_, v___y_1536_, v___y_1537_, v___y_1538_, v___y_1539_, v___y_1540_, v___y_1541_);
v_res_1543_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1543_, 0, _res.v0);
}
lean_dec(v___y_1541_);
lean_dec_ref(v___y_1540_);
lean_dec(v___y_1539_);
lean_dec_ref(v___y_1538_);
lean_dec(v___y_1537_);
lean_dec_ref(v___y_1536_);
lean_dec(v___y_1535_);
lean_dec_ref(v___y_1534_);
lean_dec(v___y_1533_);
lean_dec(v___y_1532_);
lean_dec_ref(v_r_1531_);
return v_res_1543_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVOfNat(lean_object* v_e_1548_, lean_object* v_a_1549_, lean_object* v_a_1550_, lean_object* v_a_1551_, lean_object* v_a_1552_, lean_object* v_a_1553_, lean_object* v_a_1554_, lean_object* v_a_1555_, lean_object* v_a_1556_, lean_object* v_a_1557_, lean_object* v_a_1558_){
_start:
{
lean_object* v___x_1560_; lean_object* v___x_1561_; uint8_t v___x_1562_; 
v___x_1560_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVOfNat___closed__1));
v___x_1561_ = lean_unsigned_to_nat(2u);
v___x_1562_ = l_Lean_Expr_isAppOfArity(v_e_1548_, v___x_1560_, v___x_1561_);
if (v___x_1562_ == 0)
{
lean_object* v___x_1563_; uint8_t v_tag_1564_; 
lean_dec_ref(v_e_1548_);
v___x_1563_ = lean_box(0);
v_tag_1564_ = 0;
struct lean_results_1 _res = {v___x_1563_, v_tag_1564_};
return _res;
}
else
{
lean_object* v___x_1565_; lean_object* v___x_1566_; lean_object* v___x_1567_; lean_object* v___x_1568_; lean_object* v___y_1569_; uint8_t v___y_1570_; 
v___x_1565_ = l_Lean_Expr_getAppNumArgs(v_e_1548_);
v___x_1566_ = lean_unsigned_to_nat(1u);
v___x_1567_ = lean_nat_sub(v___x_1565_, v___x_1566_);
lean_dec(v___x_1565_);
v___x_1568_ = l_Lean_Expr_getRevArg_x21(v_e_1548_, v___x_1567_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v___x_1568_, v_a_1555_, v_a_1556_, v_a_1557_, v_a_1558_);
v___y_1569_ = _res.v0;
v___y_1570_ = _res.v1;
}
lean_dec_ref(v___x_1568_);
if (v___y_1570_ == 0)
{
if (lean_obj_tag(v___y_1569_) == 1)
{
lean_object* v_val_1571_; uint8_t v___x_1572_; 
v_val_1571_ = lean_ctor_get(v___y_1569_, 0);
lean_inc(v_val_1571_);
lean_dec_ref_known(v___y_1569_, 1);
v___x_1572_ = l_Lean_isSafeBitVecWidth(v_val_1571_);
if (v___x_1572_ == 0)
{
lean_object* v___x_1573_; uint8_t v_tag_1574_; 
lean_dec(v_val_1571_);
lean_dec_ref(v_e_1548_);
v___x_1573_ = lean_box(0);
v_tag_1574_ = 0;
struct lean_results_1 _res = {v___x_1573_, v_tag_1574_};
return _res;
}
else
{
lean_object* v___f_1575_; 
v___f_1575_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateBVOfNat___lam__0___boxed), 13, 1);
lean_closure_set(v___f_1575_, 0, v_val_1571_);
return l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp(v_e_1548_, v___f_1575_, v_a_1549_, v_a_1550_, v_a_1551_, v_a_1552_, v_a_1553_, v_a_1554_, v_a_1555_, v_a_1556_, v_a_1557_, v_a_1558_);
}
}
else
{
lean_object* v___x_1578_; uint8_t v_tag_1579_; 
lean_dec(v___y_1569_);
lean_dec_ref(v_e_1548_);
v___x_1578_ = lean_box(0);
v_tag_1579_ = 0;
struct lean_results_1 _res = {v___x_1578_, v_tag_1579_};
return _res;
}
}
else
{
uint8_t v_tag_1580_; 
lean_dec_ref(v_e_1548_);
v_tag_1580_ = 1;
struct lean_results_1 _res = {v___y_1569_, v_tag_1580_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVOfNat___boxed(lean_object* v_e_1581_, lean_object* v_a_1582_, lean_object* v_a_1583_, lean_object* v_a_1584_, lean_object* v_a_1585_, lean_object* v_a_1586_, lean_object* v_a_1587_, lean_object* v_a_1588_, lean_object* v_a_1589_, lean_object* v_a_1590_, lean_object* v_a_1591_, lean_object* v_a_1592_){
_start:
{
lean_object* v_res_1593_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVOfNat(v_e_1581_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_, v_a_1586_, v_a_1587_, v_a_1588_, v_a_1589_, v_a_1590_, v_a_1591_);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVOfNat___regBuiltin_Lean_Meta_Grind_propagateBVOfNat_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1883179728____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_1595_; lean_object* v___x_1596_; 
v___x_1595_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVOfNat___closed__1));
v___x_1596_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateBVOfNat___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(v___x_1595_, v___x_1596_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVOfNat___regBuiltin_Lean_Meta_Grind_propagateBVOfNat_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1883179728____hygCtx___hyg_9____boxed(lean_object* v_a_1599_){
_start:
{
lean_object* v_res_1600_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVOfNat___regBuiltin_Lean_Meta_Grind_propagateBVOfNat_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1883179728____hygCtx___hyg_9_();
v_res_1600_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1600_, 0, _res.v0);
}
return v_res_1600_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVOfInt___lam__0(lean_object* v_val_1601_, lean_object* v_r_1602_, lean_object* v___y_1603_, lean_object* v___y_1604_, lean_object* v___y_1605_, lean_object* v___y_1606_, lean_object* v___y_1607_, lean_object* v___y_1608_, lean_object* v___y_1609_, lean_object* v___y_1610_, lean_object* v___y_1611_, lean_object* v___y_1612_){
_start:
{
lean_object* v___y_1614_; uint8_t v___y_1615_; 
{
struct lean_results_1 _res = l_Lean_Meta_getIntValue_x3f(v_r_1602_, v___y_1609_, v___y_1610_, v___y_1611_, v___y_1612_);
v___y_1614_ = _res.v0;
v___y_1615_ = _res.v1;
}
if (v___y_1615_ == 0)
{
if (lean_obj_tag(v___y_1614_) == 1)
{
lean_object* v_val_1616_; lean_object* v___x_1618_; uint8_t v_isShared_1619_; uint8_t v_isSharedCheck_1628_; 
v_val_1616_ = lean_ctor_get(v___y_1614_, 0);
v_isSharedCheck_1628_ = !lean_is_exclusive(v___y_1614_);
if (v_isSharedCheck_1628_ == 0)
{
v___x_1618_ = v___y_1614_;
v_isShared_1619_ = v_isSharedCheck_1628_;
goto v_resetjp_1617_;
}
else
{
lean_inc(v_val_1616_);
lean_dec(v___y_1614_);
v___x_1618_ = lean_box(0);
v_isShared_1619_ = v_isSharedCheck_1628_;
goto v_resetjp_1617_;
}
v_resetjp_1617_:
{
lean_object* v___x_1620_; lean_object* v___y_1621_; uint8_t v___y_1622_; 
v___x_1620_ = l_BitVec_ofInt(v_val_1601_, v_val_1616_);
lean_dec(v_val_1616_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg(v_val_1601_, v___x_1620_, v___y_1607_, v___y_1608_, v___y_1609_, v___y_1610_, v___y_1611_, v___y_1612_);
v___y_1621_ = _res.v0;
v___y_1622_ = _res.v1;
}
if (v___y_1622_ == 0)
{
lean_object* v___x_1624_; 
if (v_isShared_1619_ == 0)
{
lean_ctor_set(v___x_1618_, 0, v___y_1621_);
v___x_1624_ = v___x_1618_;
goto v_reusejp_1623_;
}
else
{
lean_object* v_reuseFailAlloc_1626_; 
v_reuseFailAlloc_1626_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1626_, 0, v___y_1621_);
v___x_1624_ = v_reuseFailAlloc_1626_;
goto v_reusejp_1623_;
}
v_reusejp_1623_:
{
uint8_t v_tag_1625_; 
v_tag_1625_ = 0;
struct lean_results_1 _res = {v___x_1624_, v_tag_1625_};
return _res;
}
}
else
{
uint8_t v_tag_1627_; 
lean_del_object(v___x_1618_);
v_tag_1627_ = 1;
struct lean_results_1 _res = {v___y_1621_, v_tag_1627_};
return _res;
}
}
}
else
{
lean_object* v___x_1629_; uint8_t v_tag_1630_; 
lean_dec(v___y_1614_);
lean_dec(v_val_1601_);
v___x_1629_ = lean_box(0);
v_tag_1630_ = 0;
struct lean_results_1 _res = {v___x_1629_, v_tag_1630_};
return _res;
}
}
else
{
uint8_t v_tag_1631_; 
lean_dec(v_val_1601_);
v_tag_1631_ = 1;
struct lean_results_1 _res = {v___y_1614_, v_tag_1631_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVOfInt___lam__0___boxed(lean_object* v_val_1632_, lean_object* v_r_1633_, lean_object* v___y_1634_, lean_object* v___y_1635_, lean_object* v___y_1636_, lean_object* v___y_1637_, lean_object* v___y_1638_, lean_object* v___y_1639_, lean_object* v___y_1640_, lean_object* v___y_1641_, lean_object* v___y_1642_, lean_object* v___y_1643_, lean_object* v___y_1644_){
_start:
{
lean_object* v_res_1645_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVOfInt___lam__0(v_val_1632_, v_r_1633_, v___y_1634_, v___y_1635_, v___y_1636_, v___y_1637_, v___y_1638_, v___y_1639_, v___y_1640_, v___y_1641_, v___y_1642_, v___y_1643_);
v_res_1645_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1645_, 0, _res.v0);
}
lean_dec(v___y_1643_);
lean_dec_ref(v___y_1642_);
lean_dec(v___y_1641_);
lean_dec_ref(v___y_1640_);
lean_dec(v___y_1639_);
lean_dec_ref(v___y_1638_);
lean_dec(v___y_1637_);
lean_dec_ref(v___y_1636_);
lean_dec(v___y_1635_);
lean_dec(v___y_1634_);
return v_res_1645_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVOfInt(lean_object* v_e_1650_, lean_object* v_a_1651_, lean_object* v_a_1652_, lean_object* v_a_1653_, lean_object* v_a_1654_, lean_object* v_a_1655_, lean_object* v_a_1656_, lean_object* v_a_1657_, lean_object* v_a_1658_, lean_object* v_a_1659_, lean_object* v_a_1660_){
_start:
{
lean_object* v___x_1662_; lean_object* v___x_1663_; uint8_t v___x_1664_; 
v___x_1662_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVOfInt___closed__1));
v___x_1663_ = lean_unsigned_to_nat(2u);
v___x_1664_ = l_Lean_Expr_isAppOfArity(v_e_1650_, v___x_1662_, v___x_1663_);
if (v___x_1664_ == 0)
{
lean_object* v___x_1665_; uint8_t v_tag_1666_; 
lean_dec_ref(v_e_1650_);
v___x_1665_ = lean_box(0);
v_tag_1666_ = 0;
struct lean_results_1 _res = {v___x_1665_, v_tag_1666_};
return _res;
}
else
{
lean_object* v___x_1667_; lean_object* v___x_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; lean_object* v___y_1671_; uint8_t v___y_1672_; 
v___x_1667_ = l_Lean_Expr_getAppNumArgs(v_e_1650_);
v___x_1668_ = lean_unsigned_to_nat(1u);
v___x_1669_ = lean_nat_sub(v___x_1667_, v___x_1668_);
lean_dec(v___x_1667_);
v___x_1670_ = l_Lean_Expr_getRevArg_x21(v_e_1650_, v___x_1669_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v___x_1670_, v_a_1657_, v_a_1658_, v_a_1659_, v_a_1660_);
v___y_1671_ = _res.v0;
v___y_1672_ = _res.v1;
}
lean_dec_ref(v___x_1670_);
if (v___y_1672_ == 0)
{
if (lean_obj_tag(v___y_1671_) == 1)
{
lean_object* v_val_1673_; uint8_t v___x_1674_; 
v_val_1673_ = lean_ctor_get(v___y_1671_, 0);
lean_inc(v_val_1673_);
lean_dec_ref_known(v___y_1671_, 1);
v___x_1674_ = l_Lean_isSafeBitVecWidth(v_val_1673_);
if (v___x_1674_ == 0)
{
lean_object* v___x_1675_; uint8_t v_tag_1676_; 
lean_dec(v_val_1673_);
lean_dec_ref(v_e_1650_);
v___x_1675_ = lean_box(0);
v_tag_1676_ = 0;
struct lean_results_1 _res = {v___x_1675_, v_tag_1676_};
return _res;
}
else
{
lean_object* v___f_1677_; 
v___f_1677_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateBVOfInt___lam__0___boxed), 13, 1);
lean_closure_set(v___f_1677_, 0, v_val_1673_);
return l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp(v_e_1650_, v___f_1677_, v_a_1651_, v_a_1652_, v_a_1653_, v_a_1654_, v_a_1655_, v_a_1656_, v_a_1657_, v_a_1658_, v_a_1659_, v_a_1660_);
}
}
else
{
lean_object* v___x_1680_; uint8_t v_tag_1681_; 
lean_dec(v___y_1671_);
lean_dec_ref(v_e_1650_);
v___x_1680_ = lean_box(0);
v_tag_1681_ = 0;
struct lean_results_1 _res = {v___x_1680_, v_tag_1681_};
return _res;
}
}
else
{
uint8_t v_tag_1682_; 
lean_dec_ref(v_e_1650_);
v_tag_1682_ = 1;
struct lean_results_1 _res = {v___y_1671_, v_tag_1682_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVOfInt___boxed(lean_object* v_e_1683_, lean_object* v_a_1684_, lean_object* v_a_1685_, lean_object* v_a_1686_, lean_object* v_a_1687_, lean_object* v_a_1688_, lean_object* v_a_1689_, lean_object* v_a_1690_, lean_object* v_a_1691_, lean_object* v_a_1692_, lean_object* v_a_1693_, lean_object* v_a_1694_){
_start:
{
lean_object* v_res_1695_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVOfInt(v_e_1683_, v_a_1684_, v_a_1685_, v_a_1686_, v_a_1687_, v_a_1688_, v_a_1689_, v_a_1690_, v_a_1691_, v_a_1692_, v_a_1693_);
v_res_1695_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1695_, 0, _res.v0);
}
lean_dec(v_a_1693_);
lean_dec_ref(v_a_1692_);
lean_dec(v_a_1691_);
lean_dec_ref(v_a_1690_);
lean_dec(v_a_1689_);
lean_dec_ref(v_a_1688_);
lean_dec(v_a_1687_);
lean_dec_ref(v_a_1686_);
lean_dec(v_a_1685_);
lean_dec(v_a_1684_);
return v_res_1695_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVOfInt___regBuiltin_Lean_Meta_Grind_propagateBVOfInt_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_4268766526____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_1697_; lean_object* v___x_1698_; 
v___x_1697_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVOfInt___closed__1));
v___x_1698_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateBVOfInt___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(v___x_1697_, v___x_1698_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVOfInt___regBuiltin_Lean_Meta_Grind_propagateBVOfInt_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_4268766526____hygCtx___hyg_9____boxed(lean_object* v_a_1701_){
_start:
{
lean_object* v_res_1702_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVOfInt___regBuiltin_Lean_Meta_Grind_propagateBVOfInt_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_4268766526____hygCtx___hyg_9_();
v_res_1702_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1702_, 0, _res.v0);
}
return v_res_1702_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVSetWidth___lam__0(lean_object* v_val_1703_, lean_object* v_r_1704_, lean_object* v___y_1705_, lean_object* v___y_1706_, lean_object* v___y_1707_, lean_object* v___y_1708_, lean_object* v___y_1709_, lean_object* v___y_1710_, lean_object* v___y_1711_, lean_object* v___y_1712_, lean_object* v___y_1713_, lean_object* v___y_1714_){
_start:
{
lean_object* v___y_1716_; uint8_t v___y_1717_; 
{
struct lean_results_1 _res = l_Lean_Meta_getBitVecValue_x3f(v_r_1704_, v___y_1711_, v___y_1712_, v___y_1713_, v___y_1714_);
v___y_1716_ = _res.v0;
v___y_1717_ = _res.v1;
}
if (v___y_1717_ == 0)
{
if (lean_obj_tag(v___y_1716_) == 1)
{
lean_object* v_val_1718_; lean_object* v___x_1720_; uint8_t v_isShared_1721_; uint8_t v_isSharedCheck_1732_; 
v_val_1718_ = lean_ctor_get(v___y_1716_, 0);
v_isSharedCheck_1732_ = !lean_is_exclusive(v___y_1716_);
if (v_isSharedCheck_1732_ == 0)
{
v___x_1720_ = v___y_1716_;
v_isShared_1721_ = v_isSharedCheck_1732_;
goto v_resetjp_1719_;
}
else
{
lean_inc(v_val_1718_);
lean_dec(v___y_1716_);
v___x_1720_ = lean_box(0);
v_isShared_1721_ = v_isSharedCheck_1732_;
goto v_resetjp_1719_;
}
v_resetjp_1719_:
{
lean_object* v_fst_1722_; lean_object* v_snd_1723_; lean_object* v___x_1724_; lean_object* v___y_1725_; uint8_t v___y_1726_; 
v_fst_1722_ = lean_ctor_get(v_val_1718_, 0);
lean_inc(v_fst_1722_);
v_snd_1723_ = lean_ctor_get(v_val_1718_, 1);
lean_inc(v_snd_1723_);
lean_dec(v_val_1718_);
v___x_1724_ = l_BitVec_setWidth(v_fst_1722_, v_val_1703_, v_snd_1723_);
lean_dec(v_snd_1723_);
lean_dec(v_fst_1722_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg(v_val_1703_, v___x_1724_, v___y_1709_, v___y_1710_, v___y_1711_, v___y_1712_, v___y_1713_, v___y_1714_);
v___y_1725_ = _res.v0;
v___y_1726_ = _res.v1;
}
if (v___y_1726_ == 0)
{
lean_object* v___x_1728_; 
if (v_isShared_1721_ == 0)
{
lean_ctor_set(v___x_1720_, 0, v___y_1725_);
v___x_1728_ = v___x_1720_;
goto v_reusejp_1727_;
}
else
{
lean_object* v_reuseFailAlloc_1730_; 
v_reuseFailAlloc_1730_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1730_, 0, v___y_1725_);
v___x_1728_ = v_reuseFailAlloc_1730_;
goto v_reusejp_1727_;
}
v_reusejp_1727_:
{
uint8_t v_tag_1729_; 
v_tag_1729_ = 0;
struct lean_results_1 _res = {v___x_1728_, v_tag_1729_};
return _res;
}
}
else
{
uint8_t v_tag_1731_; 
lean_del_object(v___x_1720_);
v_tag_1731_ = 1;
struct lean_results_1 _res = {v___y_1725_, v_tag_1731_};
return _res;
}
}
}
else
{
lean_object* v___x_1733_; uint8_t v_tag_1734_; 
lean_dec(v___y_1716_);
lean_dec(v_val_1703_);
v___x_1733_ = lean_box(0);
v_tag_1734_ = 0;
struct lean_results_1 _res = {v___x_1733_, v_tag_1734_};
return _res;
}
}
else
{
uint8_t v_tag_1735_; 
lean_dec(v_val_1703_);
v_tag_1735_ = 1;
struct lean_results_1 _res = {v___y_1716_, v_tag_1735_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVSetWidth___lam__0___boxed(lean_object* v_val_1736_, lean_object* v_r_1737_, lean_object* v___y_1738_, lean_object* v___y_1739_, lean_object* v___y_1740_, lean_object* v___y_1741_, lean_object* v___y_1742_, lean_object* v___y_1743_, lean_object* v___y_1744_, lean_object* v___y_1745_, lean_object* v___y_1746_, lean_object* v___y_1747_, lean_object* v___y_1748_){
_start:
{
lean_object* v_res_1749_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVSetWidth___lam__0(v_val_1736_, v_r_1737_, v___y_1738_, v___y_1739_, v___y_1740_, v___y_1741_, v___y_1742_, v___y_1743_, v___y_1744_, v___y_1745_, v___y_1746_, v___y_1747_);
v_res_1749_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1749_, 0, _res.v0);
}
lean_dec(v___y_1747_);
lean_dec_ref(v___y_1746_);
lean_dec(v___y_1745_);
lean_dec_ref(v___y_1744_);
lean_dec(v___y_1743_);
lean_dec_ref(v___y_1742_);
lean_dec(v___y_1741_);
lean_dec_ref(v___y_1740_);
lean_dec(v___y_1739_);
lean_dec(v___y_1738_);
return v_res_1749_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVSetWidth(lean_object* v_e_1754_, lean_object* v_a_1755_, lean_object* v_a_1756_, lean_object* v_a_1757_, lean_object* v_a_1758_, lean_object* v_a_1759_, lean_object* v_a_1760_, lean_object* v_a_1761_, lean_object* v_a_1762_, lean_object* v_a_1763_, lean_object* v_a_1764_){
_start:
{
lean_object* v___x_1766_; lean_object* v___x_1767_; uint8_t v___x_1768_; 
v___x_1766_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVSetWidth___closed__1));
v___x_1767_ = lean_unsigned_to_nat(3u);
v___x_1768_ = l_Lean_Expr_isAppOfArity(v_e_1754_, v___x_1766_, v___x_1767_);
if (v___x_1768_ == 0)
{
lean_object* v___x_1769_; uint8_t v_tag_1770_; 
lean_dec_ref(v_e_1754_);
v___x_1769_ = lean_box(0);
v_tag_1770_ = 0;
struct lean_results_1 _res = {v___x_1769_, v_tag_1770_};
return _res;
}
else
{
lean_object* v___x_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; lean_object* v___x_1774_; lean_object* v___x_1775_; lean_object* v___y_1776_; uint8_t v___y_1777_; 
v___x_1771_ = lean_unsigned_to_nat(1u);
v___x_1772_ = l_Lean_Expr_getAppNumArgs(v_e_1754_);
v___x_1773_ = lean_nat_sub(v___x_1772_, v___x_1771_);
lean_dec(v___x_1772_);
v___x_1774_ = lean_nat_sub(v___x_1773_, v___x_1771_);
lean_dec(v___x_1773_);
v___x_1775_ = l_Lean_Expr_getRevArg_x21(v_e_1754_, v___x_1774_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v___x_1775_, v_a_1761_, v_a_1762_, v_a_1763_, v_a_1764_);
v___y_1776_ = _res.v0;
v___y_1777_ = _res.v1;
}
lean_dec_ref(v___x_1775_);
if (v___y_1777_ == 0)
{
if (lean_obj_tag(v___y_1776_) == 1)
{
lean_object* v_val_1778_; uint8_t v___x_1779_; 
v_val_1778_ = lean_ctor_get(v___y_1776_, 0);
lean_inc(v_val_1778_);
lean_dec_ref_known(v___y_1776_, 1);
v___x_1779_ = l_Lean_isSafeBitVecWidth(v_val_1778_);
if (v___x_1779_ == 0)
{
lean_object* v___x_1780_; uint8_t v_tag_1781_; 
lean_dec(v_val_1778_);
lean_dec_ref(v_e_1754_);
v___x_1780_ = lean_box(0);
v_tag_1781_ = 0;
struct lean_results_1 _res = {v___x_1780_, v_tag_1781_};
return _res;
}
else
{
lean_object* v___f_1782_; 
v___f_1782_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateBVSetWidth___lam__0___boxed), 13, 1);
lean_closure_set(v___f_1782_, 0, v_val_1778_);
return l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp(v_e_1754_, v___f_1782_, v_a_1755_, v_a_1756_, v_a_1757_, v_a_1758_, v_a_1759_, v_a_1760_, v_a_1761_, v_a_1762_, v_a_1763_, v_a_1764_);
}
}
else
{
lean_object* v___x_1785_; uint8_t v_tag_1786_; 
lean_dec(v___y_1776_);
lean_dec_ref(v_e_1754_);
v___x_1785_ = lean_box(0);
v_tag_1786_ = 0;
struct lean_results_1 _res = {v___x_1785_, v_tag_1786_};
return _res;
}
}
else
{
uint8_t v_tag_1787_; 
lean_dec_ref(v_e_1754_);
v_tag_1787_ = 1;
struct lean_results_1 _res = {v___y_1776_, v_tag_1787_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVSetWidth___boxed(lean_object* v_e_1788_, lean_object* v_a_1789_, lean_object* v_a_1790_, lean_object* v_a_1791_, lean_object* v_a_1792_, lean_object* v_a_1793_, lean_object* v_a_1794_, lean_object* v_a_1795_, lean_object* v_a_1796_, lean_object* v_a_1797_, lean_object* v_a_1798_, lean_object* v_a_1799_){
_start:
{
lean_object* v_res_1800_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVSetWidth(v_e_1788_, v_a_1789_, v_a_1790_, v_a_1791_, v_a_1792_, v_a_1793_, v_a_1794_, v_a_1795_, v_a_1796_, v_a_1797_, v_a_1798_);
v_res_1800_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1800_, 0, _res.v0);
}
lean_dec(v_a_1798_);
lean_dec_ref(v_a_1797_);
lean_dec(v_a_1796_);
lean_dec_ref(v_a_1795_);
lean_dec(v_a_1794_);
lean_dec_ref(v_a_1793_);
lean_dec(v_a_1792_);
lean_dec_ref(v_a_1791_);
lean_dec(v_a_1790_);
lean_dec(v_a_1789_);
return v_res_1800_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVSetWidth___regBuiltin_Lean_Meta_Grind_propagateBVSetWidth_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_860079827____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_1802_; lean_object* v___x_1803_; 
v___x_1802_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVSetWidth___closed__1));
v___x_1803_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateBVSetWidth___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(v___x_1802_, v___x_1803_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVSetWidth___regBuiltin_Lean_Meta_Grind_propagateBVSetWidth_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_860079827____hygCtx___hyg_9____boxed(lean_object* v_a_1806_){
_start:
{
lean_object* v_res_1807_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVSetWidth___regBuiltin_Lean_Meta_Grind_propagateBVSetWidth_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_860079827____hygCtx___hyg_9_();
v_res_1807_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1807_, 0, _res.v0);
}
return v_res_1807_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVSignExtend___lam__0(lean_object* v_val_1808_, lean_object* v_r_1809_, lean_object* v___y_1810_, lean_object* v___y_1811_, lean_object* v___y_1812_, lean_object* v___y_1813_, lean_object* v___y_1814_, lean_object* v___y_1815_, lean_object* v___y_1816_, lean_object* v___y_1817_, lean_object* v___y_1818_, lean_object* v___y_1819_){
_start:
{
lean_object* v___y_1821_; uint8_t v___y_1822_; 
{
struct lean_results_1 _res = l_Lean_Meta_getBitVecValue_x3f(v_r_1809_, v___y_1816_, v___y_1817_, v___y_1818_, v___y_1819_);
v___y_1821_ = _res.v0;
v___y_1822_ = _res.v1;
}
if (v___y_1822_ == 0)
{
if (lean_obj_tag(v___y_1821_) == 1)
{
lean_object* v_val_1823_; lean_object* v___x_1825_; uint8_t v_isShared_1826_; uint8_t v_isSharedCheck_1837_; 
v_val_1823_ = lean_ctor_get(v___y_1821_, 0);
v_isSharedCheck_1837_ = !lean_is_exclusive(v___y_1821_);
if (v_isSharedCheck_1837_ == 0)
{
v___x_1825_ = v___y_1821_;
v_isShared_1826_ = v_isSharedCheck_1837_;
goto v_resetjp_1824_;
}
else
{
lean_inc(v_val_1823_);
lean_dec(v___y_1821_);
v___x_1825_ = lean_box(0);
v_isShared_1826_ = v_isSharedCheck_1837_;
goto v_resetjp_1824_;
}
v_resetjp_1824_:
{
lean_object* v_fst_1827_; lean_object* v_snd_1828_; lean_object* v___x_1829_; lean_object* v___y_1830_; uint8_t v___y_1831_; 
v_fst_1827_ = lean_ctor_get(v_val_1823_, 0);
lean_inc(v_fst_1827_);
v_snd_1828_ = lean_ctor_get(v_val_1823_, 1);
lean_inc(v_snd_1828_);
lean_dec(v_val_1823_);
v___x_1829_ = l_BitVec_signExtend(v_fst_1827_, v_val_1808_, v_snd_1828_);
lean_dec(v_fst_1827_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg(v_val_1808_, v___x_1829_, v___y_1814_, v___y_1815_, v___y_1816_, v___y_1817_, v___y_1818_, v___y_1819_);
v___y_1830_ = _res.v0;
v___y_1831_ = _res.v1;
}
if (v___y_1831_ == 0)
{
lean_object* v___x_1833_; 
if (v_isShared_1826_ == 0)
{
lean_ctor_set(v___x_1825_, 0, v___y_1830_);
v___x_1833_ = v___x_1825_;
goto v_reusejp_1832_;
}
else
{
lean_object* v_reuseFailAlloc_1835_; 
v_reuseFailAlloc_1835_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1835_, 0, v___y_1830_);
v___x_1833_ = v_reuseFailAlloc_1835_;
goto v_reusejp_1832_;
}
v_reusejp_1832_:
{
uint8_t v_tag_1834_; 
v_tag_1834_ = 0;
struct lean_results_1 _res = {v___x_1833_, v_tag_1834_};
return _res;
}
}
else
{
uint8_t v_tag_1836_; 
lean_del_object(v___x_1825_);
v_tag_1836_ = 1;
struct lean_results_1 _res = {v___y_1830_, v_tag_1836_};
return _res;
}
}
}
else
{
lean_object* v___x_1838_; uint8_t v_tag_1839_; 
lean_dec(v___y_1821_);
lean_dec(v_val_1808_);
v___x_1838_ = lean_box(0);
v_tag_1839_ = 0;
struct lean_results_1 _res = {v___x_1838_, v_tag_1839_};
return _res;
}
}
else
{
uint8_t v_tag_1840_; 
lean_dec(v_val_1808_);
v_tag_1840_ = 1;
struct lean_results_1 _res = {v___y_1821_, v_tag_1840_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVSignExtend___lam__0___boxed(lean_object* v_val_1841_, lean_object* v_r_1842_, lean_object* v___y_1843_, lean_object* v___y_1844_, lean_object* v___y_1845_, lean_object* v___y_1846_, lean_object* v___y_1847_, lean_object* v___y_1848_, lean_object* v___y_1849_, lean_object* v___y_1850_, lean_object* v___y_1851_, lean_object* v___y_1852_, lean_object* v___y_1853_){
_start:
{
lean_object* v_res_1854_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVSignExtend___lam__0(v_val_1841_, v_r_1842_, v___y_1843_, v___y_1844_, v___y_1845_, v___y_1846_, v___y_1847_, v___y_1848_, v___y_1849_, v___y_1850_, v___y_1851_, v___y_1852_);
v_res_1854_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1854_, 0, _res.v0);
}
lean_dec(v___y_1852_);
lean_dec_ref(v___y_1851_);
lean_dec(v___y_1850_);
lean_dec_ref(v___y_1849_);
lean_dec(v___y_1848_);
lean_dec_ref(v___y_1847_);
lean_dec(v___y_1846_);
lean_dec_ref(v___y_1845_);
lean_dec(v___y_1844_);
lean_dec(v___y_1843_);
return v_res_1854_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVSignExtend(lean_object* v_e_1859_, lean_object* v_a_1860_, lean_object* v_a_1861_, lean_object* v_a_1862_, lean_object* v_a_1863_, lean_object* v_a_1864_, lean_object* v_a_1865_, lean_object* v_a_1866_, lean_object* v_a_1867_, lean_object* v_a_1868_, lean_object* v_a_1869_){
_start:
{
lean_object* v___x_1871_; lean_object* v___x_1872_; uint8_t v___x_1873_; 
v___x_1871_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVSignExtend___closed__1));
v___x_1872_ = lean_unsigned_to_nat(3u);
v___x_1873_ = l_Lean_Expr_isAppOfArity(v_e_1859_, v___x_1871_, v___x_1872_);
if (v___x_1873_ == 0)
{
lean_object* v___x_1874_; uint8_t v_tag_1875_; 
lean_dec_ref(v_e_1859_);
v___x_1874_ = lean_box(0);
v_tag_1875_ = 0;
struct lean_results_1 _res = {v___x_1874_, v_tag_1875_};
return _res;
}
else
{
lean_object* v___x_1876_; lean_object* v___x_1877_; lean_object* v___x_1878_; lean_object* v___x_1879_; lean_object* v___x_1880_; lean_object* v___y_1881_; uint8_t v___y_1882_; 
v___x_1876_ = lean_unsigned_to_nat(1u);
v___x_1877_ = l_Lean_Expr_getAppNumArgs(v_e_1859_);
v___x_1878_ = lean_nat_sub(v___x_1877_, v___x_1876_);
lean_dec(v___x_1877_);
v___x_1879_ = lean_nat_sub(v___x_1878_, v___x_1876_);
lean_dec(v___x_1878_);
v___x_1880_ = l_Lean_Expr_getRevArg_x21(v_e_1859_, v___x_1879_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v___x_1880_, v_a_1866_, v_a_1867_, v_a_1868_, v_a_1869_);
v___y_1881_ = _res.v0;
v___y_1882_ = _res.v1;
}
lean_dec_ref(v___x_1880_);
if (v___y_1882_ == 0)
{
if (lean_obj_tag(v___y_1881_) == 1)
{
lean_object* v_val_1883_; uint8_t v___x_1884_; 
v_val_1883_ = lean_ctor_get(v___y_1881_, 0);
lean_inc(v_val_1883_);
lean_dec_ref_known(v___y_1881_, 1);
v___x_1884_ = l_Lean_isSafeBitVecWidth(v_val_1883_);
if (v___x_1884_ == 0)
{
lean_object* v___x_1885_; uint8_t v_tag_1886_; 
lean_dec(v_val_1883_);
lean_dec_ref(v_e_1859_);
v___x_1885_ = lean_box(0);
v_tag_1886_ = 0;
struct lean_results_1 _res = {v___x_1885_, v_tag_1886_};
return _res;
}
else
{
lean_object* v___f_1887_; 
v___f_1887_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateBVSignExtend___lam__0___boxed), 13, 1);
lean_closure_set(v___f_1887_, 0, v_val_1883_);
return l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp(v_e_1859_, v___f_1887_, v_a_1860_, v_a_1861_, v_a_1862_, v_a_1863_, v_a_1864_, v_a_1865_, v_a_1866_, v_a_1867_, v_a_1868_, v_a_1869_);
}
}
else
{
lean_object* v___x_1890_; uint8_t v_tag_1891_; 
lean_dec(v___y_1881_);
lean_dec_ref(v_e_1859_);
v___x_1890_ = lean_box(0);
v_tag_1891_ = 0;
struct lean_results_1 _res = {v___x_1890_, v_tag_1891_};
return _res;
}
}
else
{
uint8_t v_tag_1892_; 
lean_dec_ref(v_e_1859_);
v_tag_1892_ = 1;
struct lean_results_1 _res = {v___y_1881_, v_tag_1892_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVSignExtend___boxed(lean_object* v_e_1893_, lean_object* v_a_1894_, lean_object* v_a_1895_, lean_object* v_a_1896_, lean_object* v_a_1897_, lean_object* v_a_1898_, lean_object* v_a_1899_, lean_object* v_a_1900_, lean_object* v_a_1901_, lean_object* v_a_1902_, lean_object* v_a_1903_, lean_object* v_a_1904_){
_start:
{
lean_object* v_res_1905_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVSignExtend(v_e_1893_, v_a_1894_, v_a_1895_, v_a_1896_, v_a_1897_, v_a_1898_, v_a_1899_, v_a_1900_, v_a_1901_, v_a_1902_, v_a_1903_);
v_res_1905_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1905_, 0, _res.v0);
}
lean_dec(v_a_1903_);
lean_dec_ref(v_a_1902_);
lean_dec(v_a_1901_);
lean_dec_ref(v_a_1900_);
lean_dec(v_a_1899_);
lean_dec_ref(v_a_1898_);
lean_dec(v_a_1897_);
lean_dec_ref(v_a_1896_);
lean_dec(v_a_1895_);
lean_dec(v_a_1894_);
return v_res_1905_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVSignExtend___regBuiltin_Lean_Meta_Grind_propagateBVSignExtend_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_3709470554____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_1907_; lean_object* v___x_1908_; 
v___x_1907_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVSignExtend___closed__1));
v___x_1908_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateBVSignExtend___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(v___x_1907_, v___x_1908_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVSignExtend___regBuiltin_Lean_Meta_Grind_propagateBVSignExtend_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_3709470554____hygCtx___hyg_9____boxed(lean_object* v_a_1911_){
_start:
{
lean_object* v_res_1912_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVSignExtend___regBuiltin_Lean_Meta_Grind_propagateBVSignExtend_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_3709470554____hygCtx___hyg_9_();
v_res_1912_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1912_, 0, _res.v0);
}
return v_res_1912_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVExtractLsb_x27___lam__0(lean_object* v_val_1913_, lean_object* v_val_1914_, lean_object* v_r_1915_, lean_object* v___y_1916_, lean_object* v___y_1917_, lean_object* v___y_1918_, lean_object* v___y_1919_, lean_object* v___y_1920_, lean_object* v___y_1921_, lean_object* v___y_1922_, lean_object* v___y_1923_, lean_object* v___y_1924_, lean_object* v___y_1925_){
_start:
{
lean_object* v___y_1927_; uint8_t v___y_1928_; 
{
struct lean_results_1 _res = l_Lean_Meta_getBitVecValue_x3f(v_r_1915_, v___y_1922_, v___y_1923_, v___y_1924_, v___y_1925_);
v___y_1927_ = _res.v0;
v___y_1928_ = _res.v1;
}
if (v___y_1928_ == 0)
{
if (lean_obj_tag(v___y_1927_) == 1)
{
lean_object* v_val_1929_; lean_object* v___x_1931_; uint8_t v_isShared_1932_; uint8_t v_isSharedCheck_1942_; 
v_val_1929_ = lean_ctor_get(v___y_1927_, 0);
v_isSharedCheck_1942_ = !lean_is_exclusive(v___y_1927_);
if (v_isSharedCheck_1942_ == 0)
{
v___x_1931_ = v___y_1927_;
v_isShared_1932_ = v_isSharedCheck_1942_;
goto v_resetjp_1930_;
}
else
{
lean_inc(v_val_1929_);
lean_dec(v___y_1927_);
v___x_1931_ = lean_box(0);
v_isShared_1932_ = v_isSharedCheck_1942_;
goto v_resetjp_1930_;
}
v_resetjp_1930_:
{
lean_object* v_snd_1933_; lean_object* v___x_1934_; lean_object* v___y_1935_; uint8_t v___y_1936_; 
v_snd_1933_ = lean_ctor_get(v_val_1929_, 1);
lean_inc(v_snd_1933_);
lean_dec(v_val_1929_);
v___x_1934_ = l_BitVec_extractLsb_x27___redArg(v_val_1913_, v_val_1914_, v_snd_1933_);
lean_dec(v_snd_1933_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg(v_val_1914_, v___x_1934_, v___y_1920_, v___y_1921_, v___y_1922_, v___y_1923_, v___y_1924_, v___y_1925_);
v___y_1935_ = _res.v0;
v___y_1936_ = _res.v1;
}
if (v___y_1936_ == 0)
{
lean_object* v___x_1938_; 
if (v_isShared_1932_ == 0)
{
lean_ctor_set(v___x_1931_, 0, v___y_1935_);
v___x_1938_ = v___x_1931_;
goto v_reusejp_1937_;
}
else
{
lean_object* v_reuseFailAlloc_1940_; 
v_reuseFailAlloc_1940_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1940_, 0, v___y_1935_);
v___x_1938_ = v_reuseFailAlloc_1940_;
goto v_reusejp_1937_;
}
v_reusejp_1937_:
{
uint8_t v_tag_1939_; 
v_tag_1939_ = 0;
struct lean_results_1 _res = {v___x_1938_, v_tag_1939_};
return _res;
}
}
else
{
uint8_t v_tag_1941_; 
lean_del_object(v___x_1931_);
v_tag_1941_ = 1;
struct lean_results_1 _res = {v___y_1935_, v_tag_1941_};
return _res;
}
}
}
else
{
lean_object* v___x_1943_; uint8_t v_tag_1944_; 
lean_dec(v___y_1927_);
lean_dec(v_val_1914_);
v___x_1943_ = lean_box(0);
v_tag_1944_ = 0;
struct lean_results_1 _res = {v___x_1943_, v_tag_1944_};
return _res;
}
}
else
{
uint8_t v_tag_1945_; 
lean_dec(v_val_1914_);
v_tag_1945_ = 1;
struct lean_results_1 _res = {v___y_1927_, v_tag_1945_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVExtractLsb_x27___lam__0___boxed(lean_object* v_val_1946_, lean_object* v_val_1947_, lean_object* v_r_1948_, lean_object* v___y_1949_, lean_object* v___y_1950_, lean_object* v___y_1951_, lean_object* v___y_1952_, lean_object* v___y_1953_, lean_object* v___y_1954_, lean_object* v___y_1955_, lean_object* v___y_1956_, lean_object* v___y_1957_, lean_object* v___y_1958_, lean_object* v___y_1959_){
_start:
{
lean_object* v_res_1960_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVExtractLsb_x27___lam__0(v_val_1946_, v_val_1947_, v_r_1948_, v___y_1949_, v___y_1950_, v___y_1951_, v___y_1952_, v___y_1953_, v___y_1954_, v___y_1955_, v___y_1956_, v___y_1957_, v___y_1958_);
v_res_1960_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1960_, 0, _res.v0);
}
lean_dec(v___y_1958_);
lean_dec_ref(v___y_1957_);
lean_dec(v___y_1956_);
lean_dec_ref(v___y_1955_);
lean_dec(v___y_1954_);
lean_dec_ref(v___y_1953_);
lean_dec(v___y_1952_);
lean_dec_ref(v___y_1951_);
lean_dec(v___y_1950_);
lean_dec(v___y_1949_);
lean_dec(v_val_1946_);
return v_res_1960_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVExtractLsb_x27(lean_object* v_e_1965_, lean_object* v_a_1966_, lean_object* v_a_1967_, lean_object* v_a_1968_, lean_object* v_a_1969_, lean_object* v_a_1970_, lean_object* v_a_1971_, lean_object* v_a_1972_, lean_object* v_a_1973_, lean_object* v_a_1974_, lean_object* v_a_1975_){
_start:
{
lean_object* v___x_1977_; lean_object* v___x_1978_; uint8_t v___x_1979_; 
v___x_1977_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVExtractLsb_x27___closed__1));
v___x_1978_ = lean_unsigned_to_nat(4u);
v___x_1979_ = l_Lean_Expr_isAppOfArity(v_e_1965_, v___x_1977_, v___x_1978_);
if (v___x_1979_ == 0)
{
lean_object* v___x_1980_; uint8_t v_tag_1981_; 
lean_dec_ref(v_e_1965_);
v___x_1980_ = lean_box(0);
v_tag_1981_ = 0;
struct lean_results_1 _res = {v___x_1980_, v_tag_1981_};
return _res;
}
else
{
lean_object* v___x_1982_; lean_object* v___x_1983_; lean_object* v___x_1984_; lean_object* v___x_1985_; lean_object* v___x_1986_; lean_object* v___y_1987_; uint8_t v___y_1988_; 
v___x_1982_ = lean_unsigned_to_nat(1u);
v___x_1983_ = l_Lean_Expr_getAppNumArgs(v_e_1965_);
v___x_1984_ = lean_nat_sub(v___x_1983_, v___x_1982_);
v___x_1985_ = lean_nat_sub(v___x_1984_, v___x_1982_);
lean_dec(v___x_1984_);
v___x_1986_ = l_Lean_Expr_getRevArg_x21(v_e_1965_, v___x_1985_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v___x_1986_, v_a_1972_, v_a_1973_, v_a_1974_, v_a_1975_);
v___y_1987_ = _res.v0;
v___y_1988_ = _res.v1;
}
lean_dec_ref(v___x_1986_);
if (v___y_1988_ == 0)
{
if (lean_obj_tag(v___y_1987_) == 1)
{
lean_object* v_val_1989_; lean_object* v___x_1990_; lean_object* v___x_1991_; lean_object* v___x_1992_; lean_object* v___x_1993_; lean_object* v___y_1994_; uint8_t v___y_1995_; 
v_val_1989_ = lean_ctor_get(v___y_1987_, 0);
lean_inc(v_val_1989_);
lean_dec_ref_known(v___y_1987_, 1);
v___x_1990_ = lean_unsigned_to_nat(2u);
v___x_1991_ = lean_nat_sub(v___x_1983_, v___x_1990_);
lean_dec(v___x_1983_);
v___x_1992_ = lean_nat_sub(v___x_1991_, v___x_1982_);
lean_dec(v___x_1991_);
v___x_1993_ = l_Lean_Expr_getRevArg_x21(v_e_1965_, v___x_1992_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v___x_1993_, v_a_1972_, v_a_1973_, v_a_1974_, v_a_1975_);
v___y_1994_ = _res.v0;
v___y_1995_ = _res.v1;
}
lean_dec_ref(v___x_1993_);
if (v___y_1995_ == 0)
{
if (lean_obj_tag(v___y_1994_) == 1)
{
lean_object* v_val_1996_; uint8_t v___x_1997_; 
v_val_1996_ = lean_ctor_get(v___y_1994_, 0);
lean_inc(v_val_1996_);
lean_dec_ref_known(v___y_1994_, 1);
v___x_1997_ = l_Lean_isSafeBitVecWidth(v_val_1996_);
if (v___x_1997_ == 0)
{
lean_object* v___x_1998_; uint8_t v_tag_1999_; 
lean_dec(v_val_1996_);
lean_dec(v_val_1989_);
lean_dec_ref(v_e_1965_);
v___x_1998_ = lean_box(0);
v_tag_1999_ = 0;
struct lean_results_1 _res = {v___x_1998_, v_tag_1999_};
return _res;
}
else
{
lean_object* v___f_2000_; 
v___f_2000_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateBVExtractLsb_x27___lam__0___boxed), 14, 2);
lean_closure_set(v___f_2000_, 0, v_val_1989_);
lean_closure_set(v___f_2000_, 1, v_val_1996_);
return l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp(v_e_1965_, v___f_2000_, v_a_1966_, v_a_1967_, v_a_1968_, v_a_1969_, v_a_1970_, v_a_1971_, v_a_1972_, v_a_1973_, v_a_1974_, v_a_1975_);
}
}
else
{
lean_object* v___x_2003_; uint8_t v_tag_2004_; 
lean_dec(v___y_1994_);
lean_dec(v_val_1989_);
lean_dec_ref(v_e_1965_);
v___x_2003_ = lean_box(0);
v_tag_2004_ = 0;
struct lean_results_1 _res = {v___x_2003_, v_tag_2004_};
return _res;
}
}
else
{
uint8_t v_tag_2005_; 
lean_dec(v_val_1989_);
lean_dec_ref(v_e_1965_);
v_tag_2005_ = 1;
struct lean_results_1 _res = {v___y_1994_, v_tag_2005_};
return _res;
}
}
else
{
lean_object* v___x_2006_; uint8_t v_tag_2007_; 
lean_dec(v___y_1987_);
lean_dec(v___x_1983_);
lean_dec_ref(v_e_1965_);
v___x_2006_ = lean_box(0);
v_tag_2007_ = 0;
struct lean_results_1 _res = {v___x_2006_, v_tag_2007_};
return _res;
}
}
else
{
uint8_t v_tag_2008_; 
lean_dec(v___x_1983_);
lean_dec_ref(v_e_1965_);
v_tag_2008_ = 1;
struct lean_results_1 _res = {v___y_1987_, v_tag_2008_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVExtractLsb_x27___boxed(lean_object* v_e_2009_, lean_object* v_a_2010_, lean_object* v_a_2011_, lean_object* v_a_2012_, lean_object* v_a_2013_, lean_object* v_a_2014_, lean_object* v_a_2015_, lean_object* v_a_2016_, lean_object* v_a_2017_, lean_object* v_a_2018_, lean_object* v_a_2019_, lean_object* v_a_2020_){
_start:
{
lean_object* v_res_2021_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVExtractLsb_x27(v_e_2009_, v_a_2010_, v_a_2011_, v_a_2012_, v_a_2013_, v_a_2014_, v_a_2015_, v_a_2016_, v_a_2017_, v_a_2018_, v_a_2019_);
v_res_2021_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2021_, 0, _res.v0);
}
lean_dec(v_a_2019_);
lean_dec_ref(v_a_2018_);
lean_dec(v_a_2017_);
lean_dec_ref(v_a_2016_);
lean_dec(v_a_2015_);
lean_dec_ref(v_a_2014_);
lean_dec(v_a_2013_);
lean_dec_ref(v_a_2012_);
lean_dec(v_a_2011_);
lean_dec(v_a_2010_);
return v_res_2021_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVExtractLsb_x27___regBuiltin_Lean_Meta_Grind_propagateBVExtractLsb_x27_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_2693654335____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_2023_; lean_object* v___x_2024_; 
v___x_2023_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVExtractLsb_x27___closed__1));
v___x_2024_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateBVExtractLsb_x27___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(v___x_2023_, v___x_2024_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVExtractLsb_x27___regBuiltin_Lean_Meta_Grind_propagateBVExtractLsb_x27_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_2693654335____hygCtx___hyg_9____boxed(lean_object* v_a_2027_){
_start:
{
lean_object* v_res_2028_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVExtractLsb_x27___regBuiltin_Lean_Meta_Grind_propagateBVExtractLsb_x27_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_2693654335____hygCtx___hyg_9_();
v_res_2028_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2028_, 0, _res.v0);
}
return v_res_2028_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVExtractLsb___lam__0(lean_object* v_val_2029_, lean_object* v_val_2030_, lean_object* v___x_2031_, lean_object* v_r_2032_, lean_object* v___y_2033_, lean_object* v___y_2034_, lean_object* v___y_2035_, lean_object* v___y_2036_, lean_object* v___y_2037_, lean_object* v___y_2038_, lean_object* v___y_2039_, lean_object* v___y_2040_, lean_object* v___y_2041_, lean_object* v___y_2042_){
_start:
{
lean_object* v___y_2044_; uint8_t v___y_2045_; 
{
struct lean_results_1 _res = l_Lean_Meta_getBitVecValue_x3f(v_r_2032_, v___y_2039_, v___y_2040_, v___y_2041_, v___y_2042_);
v___y_2044_ = _res.v0;
v___y_2045_ = _res.v1;
}
if (v___y_2045_ == 0)
{
if (lean_obj_tag(v___y_2044_) == 1)
{
lean_object* v_val_2046_; lean_object* v___x_2048_; uint8_t v_isShared_2049_; uint8_t v_isSharedCheck_2059_; 
v_val_2046_ = lean_ctor_get(v___y_2044_, 0);
v_isSharedCheck_2059_ = !lean_is_exclusive(v___y_2044_);
if (v_isSharedCheck_2059_ == 0)
{
v___x_2048_ = v___y_2044_;
v_isShared_2049_ = v_isSharedCheck_2059_;
goto v_resetjp_2047_;
}
else
{
lean_inc(v_val_2046_);
lean_dec(v___y_2044_);
v___x_2048_ = lean_box(0);
v_isShared_2049_ = v_isSharedCheck_2059_;
goto v_resetjp_2047_;
}
v_resetjp_2047_:
{
lean_object* v_snd_2050_; lean_object* v___x_2051_; lean_object* v___y_2052_; uint8_t v___y_2053_; 
v_snd_2050_ = lean_ctor_get(v_val_2046_, 1);
lean_inc(v_snd_2050_);
lean_dec(v_val_2046_);
v___x_2051_ = l_BitVec_extractLsb___redArg(v_val_2029_, v_val_2030_, v_snd_2050_);
lean_dec(v_snd_2050_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg(v___x_2031_, v___x_2051_, v___y_2037_, v___y_2038_, v___y_2039_, v___y_2040_, v___y_2041_, v___y_2042_);
v___y_2052_ = _res.v0;
v___y_2053_ = _res.v1;
}
if (v___y_2053_ == 0)
{
lean_object* v___x_2055_; 
if (v_isShared_2049_ == 0)
{
lean_ctor_set(v___x_2048_, 0, v___y_2052_);
v___x_2055_ = v___x_2048_;
goto v_reusejp_2054_;
}
else
{
lean_object* v_reuseFailAlloc_2057_; 
v_reuseFailAlloc_2057_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2057_, 0, v___y_2052_);
v___x_2055_ = v_reuseFailAlloc_2057_;
goto v_reusejp_2054_;
}
v_reusejp_2054_:
{
uint8_t v_tag_2056_; 
v_tag_2056_ = 0;
struct lean_results_1 _res = {v___x_2055_, v_tag_2056_};
return _res;
}
}
else
{
uint8_t v_tag_2058_; 
lean_del_object(v___x_2048_);
v_tag_2058_ = 1;
struct lean_results_1 _res = {v___y_2052_, v_tag_2058_};
return _res;
}
}
}
else
{
lean_object* v___x_2060_; uint8_t v_tag_2061_; 
lean_dec(v___y_2044_);
lean_dec(v___x_2031_);
v___x_2060_ = lean_box(0);
v_tag_2061_ = 0;
struct lean_results_1 _res = {v___x_2060_, v_tag_2061_};
return _res;
}
}
else
{
uint8_t v_tag_2062_; 
lean_dec(v___x_2031_);
v_tag_2062_ = 1;
struct lean_results_1 _res = {v___y_2044_, v_tag_2062_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVExtractLsb___lam__0___boxed(lean_object* v_val_2063_, lean_object* v_val_2064_, lean_object* v___x_2065_, lean_object* v_r_2066_, lean_object* v___y_2067_, lean_object* v___y_2068_, lean_object* v___y_2069_, lean_object* v___y_2070_, lean_object* v___y_2071_, lean_object* v___y_2072_, lean_object* v___y_2073_, lean_object* v___y_2074_, lean_object* v___y_2075_, lean_object* v___y_2076_, lean_object* v___y_2077_){
_start:
{
lean_object* v_res_2078_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVExtractLsb___lam__0(v_val_2063_, v_val_2064_, v___x_2065_, v_r_2066_, v___y_2067_, v___y_2068_, v___y_2069_, v___y_2070_, v___y_2071_, v___y_2072_, v___y_2073_, v___y_2074_, v___y_2075_, v___y_2076_);
v_res_2078_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2078_, 0, _res.v0);
}
lean_dec(v___y_2076_);
lean_dec_ref(v___y_2075_);
lean_dec(v___y_2074_);
lean_dec_ref(v___y_2073_);
lean_dec(v___y_2072_);
lean_dec_ref(v___y_2071_);
lean_dec(v___y_2070_);
lean_dec_ref(v___y_2069_);
lean_dec(v___y_2068_);
lean_dec(v___y_2067_);
lean_dec(v_val_2064_);
lean_dec(v_val_2063_);
return v_res_2078_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVExtractLsb(lean_object* v_e_2083_, lean_object* v_a_2084_, lean_object* v_a_2085_, lean_object* v_a_2086_, lean_object* v_a_2087_, lean_object* v_a_2088_, lean_object* v_a_2089_, lean_object* v_a_2090_, lean_object* v_a_2091_, lean_object* v_a_2092_, lean_object* v_a_2093_){
_start:
{
lean_object* v___x_2095_; lean_object* v___x_2096_; uint8_t v___x_2097_; 
v___x_2095_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVExtractLsb___closed__1));
v___x_2096_ = lean_unsigned_to_nat(4u);
v___x_2097_ = l_Lean_Expr_isAppOfArity(v_e_2083_, v___x_2095_, v___x_2096_);
if (v___x_2097_ == 0)
{
lean_object* v___x_2098_; uint8_t v_tag_2099_; 
lean_dec_ref(v_e_2083_);
v___x_2098_ = lean_box(0);
v_tag_2099_ = 0;
struct lean_results_1 _res = {v___x_2098_, v_tag_2099_};
return _res;
}
else
{
lean_object* v___x_2100_; lean_object* v___x_2101_; lean_object* v___x_2102_; lean_object* v___x_2103_; lean_object* v___x_2104_; lean_object* v___y_2105_; uint8_t v___y_2106_; 
v___x_2100_ = lean_unsigned_to_nat(1u);
v___x_2101_ = l_Lean_Expr_getAppNumArgs(v_e_2083_);
v___x_2102_ = lean_nat_sub(v___x_2101_, v___x_2100_);
v___x_2103_ = lean_nat_sub(v___x_2102_, v___x_2100_);
lean_dec(v___x_2102_);
v___x_2104_ = l_Lean_Expr_getRevArg_x21(v_e_2083_, v___x_2103_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v___x_2104_, v_a_2090_, v_a_2091_, v_a_2092_, v_a_2093_);
v___y_2105_ = _res.v0;
v___y_2106_ = _res.v1;
}
lean_dec_ref(v___x_2104_);
if (v___y_2106_ == 0)
{
if (lean_obj_tag(v___y_2105_) == 1)
{
lean_object* v_val_2107_; lean_object* v___x_2108_; lean_object* v___x_2109_; lean_object* v___x_2110_; lean_object* v___x_2111_; lean_object* v___y_2112_; uint8_t v___y_2113_; 
v_val_2107_ = lean_ctor_get(v___y_2105_, 0);
lean_inc(v_val_2107_);
lean_dec_ref_known(v___y_2105_, 1);
v___x_2108_ = lean_unsigned_to_nat(2u);
v___x_2109_ = lean_nat_sub(v___x_2101_, v___x_2108_);
lean_dec(v___x_2101_);
v___x_2110_ = lean_nat_sub(v___x_2109_, v___x_2100_);
lean_dec(v___x_2109_);
v___x_2111_ = l_Lean_Expr_getRevArg_x21(v_e_2083_, v___x_2110_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v___x_2111_, v_a_2090_, v_a_2091_, v_a_2092_, v_a_2093_);
v___y_2112_ = _res.v0;
v___y_2113_ = _res.v1;
}
lean_dec_ref(v___x_2111_);
if (v___y_2113_ == 0)
{
if (lean_obj_tag(v___y_2112_) == 1)
{
lean_object* v_val_2114_; lean_object* v___x_2115_; lean_object* v___x_2116_; uint8_t v___x_2117_; 
v_val_2114_ = lean_ctor_get(v___y_2112_, 0);
lean_inc(v_val_2114_);
lean_dec_ref_known(v___y_2112_, 1);
v___x_2115_ = lean_nat_sub(v_val_2107_, v_val_2114_);
v___x_2116_ = lean_nat_add(v___x_2115_, v___x_2100_);
lean_dec(v___x_2115_);
v___x_2117_ = l_Lean_isSafeBitVecWidth(v___x_2116_);
if (v___x_2117_ == 0)
{
lean_object* v___x_2118_; uint8_t v_tag_2119_; 
lean_dec(v___x_2116_);
lean_dec(v_val_2114_);
lean_dec(v_val_2107_);
lean_dec_ref(v_e_2083_);
v___x_2118_ = lean_box(0);
v_tag_2119_ = 0;
struct lean_results_1 _res = {v___x_2118_, v_tag_2119_};
return _res;
}
else
{
lean_object* v___f_2120_; 
v___f_2120_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateBVExtractLsb___lam__0___boxed), 15, 3);
lean_closure_set(v___f_2120_, 0, v_val_2107_);
lean_closure_set(v___f_2120_, 1, v_val_2114_);
lean_closure_set(v___f_2120_, 2, v___x_2116_);
return l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp(v_e_2083_, v___f_2120_, v_a_2084_, v_a_2085_, v_a_2086_, v_a_2087_, v_a_2088_, v_a_2089_, v_a_2090_, v_a_2091_, v_a_2092_, v_a_2093_);
}
}
else
{
lean_object* v___x_2123_; uint8_t v_tag_2124_; 
lean_dec(v___y_2112_);
lean_dec(v_val_2107_);
lean_dec_ref(v_e_2083_);
v___x_2123_ = lean_box(0);
v_tag_2124_ = 0;
struct lean_results_1 _res = {v___x_2123_, v_tag_2124_};
return _res;
}
}
else
{
uint8_t v_tag_2125_; 
lean_dec(v_val_2107_);
lean_dec_ref(v_e_2083_);
v_tag_2125_ = 1;
struct lean_results_1 _res = {v___y_2112_, v_tag_2125_};
return _res;
}
}
else
{
lean_object* v___x_2126_; uint8_t v_tag_2127_; 
lean_dec(v___y_2105_);
lean_dec(v___x_2101_);
lean_dec_ref(v_e_2083_);
v___x_2126_ = lean_box(0);
v_tag_2127_ = 0;
struct lean_results_1 _res = {v___x_2126_, v_tag_2127_};
return _res;
}
}
else
{
uint8_t v_tag_2128_; 
lean_dec(v___x_2101_);
lean_dec_ref(v_e_2083_);
v_tag_2128_ = 1;
struct lean_results_1 _res = {v___y_2105_, v_tag_2128_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVExtractLsb___boxed(lean_object* v_e_2129_, lean_object* v_a_2130_, lean_object* v_a_2131_, lean_object* v_a_2132_, lean_object* v_a_2133_, lean_object* v_a_2134_, lean_object* v_a_2135_, lean_object* v_a_2136_, lean_object* v_a_2137_, lean_object* v_a_2138_, lean_object* v_a_2139_, lean_object* v_a_2140_){
_start:
{
lean_object* v_res_2141_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVExtractLsb(v_e_2129_, v_a_2130_, v_a_2131_, v_a_2132_, v_a_2133_, v_a_2134_, v_a_2135_, v_a_2136_, v_a_2137_, v_a_2138_, v_a_2139_);
v_res_2141_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2141_, 0, _res.v0);
}
lean_dec(v_a_2139_);
lean_dec_ref(v_a_2138_);
lean_dec(v_a_2137_);
lean_dec_ref(v_a_2136_);
lean_dec(v_a_2135_);
lean_dec_ref(v_a_2134_);
lean_dec(v_a_2133_);
lean_dec_ref(v_a_2132_);
lean_dec(v_a_2131_);
lean_dec(v_a_2130_);
return v_res_2141_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVExtractLsb___regBuiltin_Lean_Meta_Grind_propagateBVExtractLsb_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_2382349498____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_2143_; lean_object* v___x_2144_; 
v___x_2143_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVExtractLsb___closed__1));
v___x_2144_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateBVExtractLsb___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(v___x_2143_, v___x_2144_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVExtractLsb___regBuiltin_Lean_Meta_Grind_propagateBVExtractLsb_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_2382349498____hygCtx___hyg_9____boxed(lean_object* v_a_2147_){
_start:
{
lean_object* v_res_2148_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVExtractLsb___regBuiltin_Lean_Meta_Grind_propagateBVExtractLsb_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_2382349498____hygCtx___hyg_9_();
v_res_2148_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2148_, 0, _res.v0);
}
return v_res_2148_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVReplicate___lam__0(lean_object* v_val_2149_, lean_object* v_r_2150_, lean_object* v___y_2151_, lean_object* v___y_2152_, lean_object* v___y_2153_, lean_object* v___y_2154_, lean_object* v___y_2155_, lean_object* v___y_2156_, lean_object* v___y_2157_, lean_object* v___y_2158_, lean_object* v___y_2159_, lean_object* v___y_2160_){
_start:
{
lean_object* v___y_2162_; uint8_t v___y_2163_; 
{
struct lean_results_1 _res = l_Lean_Meta_getBitVecValue_x3f(v_r_2150_, v___y_2157_, v___y_2158_, v___y_2159_, v___y_2160_);
v___y_2162_ = _res.v0;
v___y_2163_ = _res.v1;
}
if (v___y_2163_ == 0)
{
if (lean_obj_tag(v___y_2162_) == 1)
{
lean_object* v_val_2164_; lean_object* v___x_2166_; uint8_t v_isShared_2167_; uint8_t v_isSharedCheck_2182_; 
v_val_2164_ = lean_ctor_get(v___y_2162_, 0);
v_isSharedCheck_2182_ = !lean_is_exclusive(v___y_2162_);
if (v_isSharedCheck_2182_ == 0)
{
v___x_2166_ = v___y_2162_;
v_isShared_2167_ = v_isSharedCheck_2182_;
goto v_resetjp_2165_;
}
else
{
lean_inc(v_val_2164_);
lean_dec(v___y_2162_);
v___x_2166_ = lean_box(0);
v_isShared_2167_ = v_isSharedCheck_2182_;
goto v_resetjp_2165_;
}
v_resetjp_2165_:
{
lean_object* v_fst_2168_; lean_object* v_snd_2169_; lean_object* v___x_2170_; uint8_t v___x_2171_; 
v_fst_2168_ = lean_ctor_get(v_val_2164_, 0);
lean_inc(v_fst_2168_);
v_snd_2169_ = lean_ctor_get(v_val_2164_, 1);
lean_inc(v_snd_2169_);
lean_dec(v_val_2164_);
v___x_2170_ = lean_nat_mul(v_fst_2168_, v_val_2149_);
v___x_2171_ = l_Lean_isSafeBitVecWidth(v___x_2170_);
if (v___x_2171_ == 0)
{
lean_object* v___x_2172_; uint8_t v_tag_2173_; 
lean_dec(v___x_2170_);
lean_dec(v_snd_2169_);
lean_dec(v_fst_2168_);
lean_del_object(v___x_2166_);
v___x_2172_ = lean_box(0);
v_tag_2173_ = 0;
struct lean_results_1 _res = {v___x_2172_, v_tag_2173_};
return _res;
}
else
{
lean_object* v___x_2174_; lean_object* v___y_2175_; uint8_t v___y_2176_; 
v___x_2174_ = l_BitVec_replicate(v_fst_2168_, v_val_2149_, v_snd_2169_);
lean_dec(v_snd_2169_);
lean_dec(v_fst_2168_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg(v___x_2170_, v___x_2174_, v___y_2155_, v___y_2156_, v___y_2157_, v___y_2158_, v___y_2159_, v___y_2160_);
v___y_2175_ = _res.v0;
v___y_2176_ = _res.v1;
}
if (v___y_2176_ == 0)
{
lean_object* v___x_2178_; 
if (v_isShared_2167_ == 0)
{
lean_ctor_set(v___x_2166_, 0, v___y_2175_);
v___x_2178_ = v___x_2166_;
goto v_reusejp_2177_;
}
else
{
lean_object* v_reuseFailAlloc_2180_; 
v_reuseFailAlloc_2180_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2180_, 0, v___y_2175_);
v___x_2178_ = v_reuseFailAlloc_2180_;
goto v_reusejp_2177_;
}
v_reusejp_2177_:
{
uint8_t v_tag_2179_; 
v_tag_2179_ = 0;
struct lean_results_1 _res = {v___x_2178_, v_tag_2179_};
return _res;
}
}
else
{
uint8_t v_tag_2181_; 
lean_del_object(v___x_2166_);
v_tag_2181_ = 1;
struct lean_results_1 _res = {v___y_2175_, v_tag_2181_};
return _res;
}
}
}
}
else
{
lean_object* v___x_2183_; uint8_t v_tag_2184_; 
lean_dec(v___y_2162_);
v___x_2183_ = lean_box(0);
v_tag_2184_ = 0;
struct lean_results_1 _res = {v___x_2183_, v_tag_2184_};
return _res;
}
}
else
{
uint8_t v_tag_2185_; 
v_tag_2185_ = 1;
struct lean_results_1 _res = {v___y_2162_, v_tag_2185_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVReplicate___lam__0___boxed(lean_object* v_val_2186_, lean_object* v_r_2187_, lean_object* v___y_2188_, lean_object* v___y_2189_, lean_object* v___y_2190_, lean_object* v___y_2191_, lean_object* v___y_2192_, lean_object* v___y_2193_, lean_object* v___y_2194_, lean_object* v___y_2195_, lean_object* v___y_2196_, lean_object* v___y_2197_, lean_object* v___y_2198_){
_start:
{
lean_object* v_res_2199_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVReplicate___lam__0(v_val_2186_, v_r_2187_, v___y_2188_, v___y_2189_, v___y_2190_, v___y_2191_, v___y_2192_, v___y_2193_, v___y_2194_, v___y_2195_, v___y_2196_, v___y_2197_);
v_res_2199_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2199_, 0, _res.v0);
}
lean_dec(v___y_2197_);
lean_dec_ref(v___y_2196_);
lean_dec(v___y_2195_);
lean_dec_ref(v___y_2194_);
lean_dec(v___y_2193_);
lean_dec_ref(v___y_2192_);
lean_dec(v___y_2191_);
lean_dec_ref(v___y_2190_);
lean_dec(v___y_2189_);
lean_dec(v___y_2188_);
lean_dec(v_val_2186_);
return v_res_2199_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVReplicate(lean_object* v_e_2204_, lean_object* v_a_2205_, lean_object* v_a_2206_, lean_object* v_a_2207_, lean_object* v_a_2208_, lean_object* v_a_2209_, lean_object* v_a_2210_, lean_object* v_a_2211_, lean_object* v_a_2212_, lean_object* v_a_2213_, lean_object* v_a_2214_){
_start:
{
lean_object* v___x_2216_; lean_object* v___x_2217_; uint8_t v___x_2218_; 
v___x_2216_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVReplicate___closed__1));
v___x_2217_ = lean_unsigned_to_nat(3u);
v___x_2218_ = l_Lean_Expr_isAppOfArity(v_e_2204_, v___x_2216_, v___x_2217_);
if (v___x_2218_ == 0)
{
lean_object* v___x_2219_; uint8_t v_tag_2220_; 
lean_dec_ref(v_e_2204_);
v___x_2219_ = lean_box(0);
v_tag_2220_ = 0;
struct lean_results_1 _res = {v___x_2219_, v_tag_2220_};
return _res;
}
else
{
lean_object* v___x_2221_; lean_object* v___x_2222_; lean_object* v___x_2223_; lean_object* v___x_2224_; lean_object* v___x_2225_; lean_object* v___y_2226_; uint8_t v___y_2227_; 
v___x_2221_ = lean_unsigned_to_nat(1u);
v___x_2222_ = l_Lean_Expr_getAppNumArgs(v_e_2204_);
v___x_2223_ = lean_nat_sub(v___x_2222_, v___x_2221_);
lean_dec(v___x_2222_);
v___x_2224_ = lean_nat_sub(v___x_2223_, v___x_2221_);
lean_dec(v___x_2223_);
v___x_2225_ = l_Lean_Expr_getRevArg_x21(v_e_2204_, v___x_2224_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v___x_2225_, v_a_2211_, v_a_2212_, v_a_2213_, v_a_2214_);
v___y_2226_ = _res.v0;
v___y_2227_ = _res.v1;
}
lean_dec_ref(v___x_2225_);
if (v___y_2227_ == 0)
{
if (lean_obj_tag(v___y_2226_) == 1)
{
lean_object* v_val_2228_; lean_object* v___f_2229_; 
v_val_2228_ = lean_ctor_get(v___y_2226_, 0);
lean_inc(v_val_2228_);
lean_dec_ref_known(v___y_2226_, 1);
v___f_2229_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateBVReplicate___lam__0___boxed), 13, 1);
lean_closure_set(v___f_2229_, 0, v_val_2228_);
return l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp(v_e_2204_, v___f_2229_, v_a_2205_, v_a_2206_, v_a_2207_, v_a_2208_, v_a_2209_, v_a_2210_, v_a_2211_, v_a_2212_, v_a_2213_, v_a_2214_);
}
else
{
lean_object* v___x_2232_; uint8_t v_tag_2233_; 
lean_dec(v___y_2226_);
lean_dec_ref(v_e_2204_);
v___x_2232_ = lean_box(0);
v_tag_2233_ = 0;
struct lean_results_1 _res = {v___x_2232_, v_tag_2233_};
return _res;
}
}
else
{
uint8_t v_tag_2234_; 
lean_dec_ref(v_e_2204_);
v_tag_2234_ = 1;
struct lean_results_1 _res = {v___y_2226_, v_tag_2234_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVReplicate___boxed(lean_object* v_e_2235_, lean_object* v_a_2236_, lean_object* v_a_2237_, lean_object* v_a_2238_, lean_object* v_a_2239_, lean_object* v_a_2240_, lean_object* v_a_2241_, lean_object* v_a_2242_, lean_object* v_a_2243_, lean_object* v_a_2244_, lean_object* v_a_2245_, lean_object* v_a_2246_){
_start:
{
lean_object* v_res_2247_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVReplicate(v_e_2235_, v_a_2236_, v_a_2237_, v_a_2238_, v_a_2239_, v_a_2240_, v_a_2241_, v_a_2242_, v_a_2243_, v_a_2244_, v_a_2245_);
v_res_2247_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2247_, 0, _res.v0);
}
lean_dec(v_a_2245_);
lean_dec_ref(v_a_2244_);
lean_dec(v_a_2243_);
lean_dec_ref(v_a_2242_);
lean_dec(v_a_2241_);
lean_dec_ref(v_a_2240_);
lean_dec(v_a_2239_);
lean_dec_ref(v_a_2238_);
lean_dec(v_a_2237_);
lean_dec(v_a_2236_);
return v_res_2247_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVReplicate___regBuiltin_Lean_Meta_Grind_propagateBVReplicate_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_281236239____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_2249_; lean_object* v___x_2250_; 
v___x_2249_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVReplicate___closed__1));
v___x_2250_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateBVReplicate___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(v___x_2249_, v___x_2250_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVReplicate___regBuiltin_Lean_Meta_Grind_propagateBVReplicate_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_281236239____hygCtx___hyg_9____boxed(lean_object* v_a_2253_){
_start:
{
lean_object* v_res_2254_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVReplicate___regBuiltin_Lean_Meta_Grind_propagateBVReplicate_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_281236239____hygCtx___hyg_9_();
v_res_2254_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2254_, 0, _res.v0);
}
return v_res_2254_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVAnd___lam__0(lean_object* v_r_u2081_2255_, lean_object* v_r_u2082_2256_, lean_object* v___y_2257_, lean_object* v___y_2258_, lean_object* v___y_2259_, lean_object* v___y_2260_, lean_object* v___y_2261_, lean_object* v___y_2262_, lean_object* v___y_2263_, lean_object* v___y_2264_, lean_object* v___y_2265_, lean_object* v___y_2266_){
_start:
{
lean_object* v___y_2268_; uint8_t v___y_2269_; 
{
struct lean_results_1 _res = l_Lean_Meta_getBitVecValue_x3f(v_r_u2081_2255_, v___y_2263_, v___y_2264_, v___y_2265_, v___y_2266_);
v___y_2268_ = _res.v0;
v___y_2269_ = _res.v1;
}
if (v___y_2269_ == 0)
{
if (lean_obj_tag(v___y_2268_) == 1)
{
lean_object* v_val_2270_; lean_object* v_fst_2271_; lean_object* v_snd_2272_; lean_object* v___y_2273_; uint8_t v___y_2274_; 
v_val_2270_ = lean_ctor_get(v___y_2268_, 0);
lean_inc(v_val_2270_);
lean_dec_ref_known(v___y_2268_, 1);
v_fst_2271_ = lean_ctor_get(v_val_2270_, 0);
lean_inc(v_fst_2271_);
v_snd_2272_ = lean_ctor_get(v_val_2270_, 1);
lean_inc(v_snd_2272_);
lean_dec(v_val_2270_);
{
struct lean_results_1 _res = l_Lean_Meta_getBitVecValue_x3f(v_r_u2082_2256_, v___y_2263_, v___y_2264_, v___y_2265_, v___y_2266_);
v___y_2273_ = _res.v0;
v___y_2274_ = _res.v1;
}
if (v___y_2274_ == 0)
{
if (lean_obj_tag(v___y_2273_) == 1)
{
lean_object* v_val_2275_; lean_object* v___x_2277_; uint8_t v_isShared_2278_; uint8_t v_isSharedCheck_2292_; 
v_val_2275_ = lean_ctor_get(v___y_2273_, 0);
v_isSharedCheck_2292_ = !lean_is_exclusive(v___y_2273_);
if (v_isSharedCheck_2292_ == 0)
{
v___x_2277_ = v___y_2273_;
v_isShared_2278_ = v_isSharedCheck_2292_;
goto v_resetjp_2276_;
}
else
{
lean_inc(v_val_2275_);
lean_dec(v___y_2273_);
v___x_2277_ = lean_box(0);
v_isShared_2278_ = v_isSharedCheck_2292_;
goto v_resetjp_2276_;
}
v_resetjp_2276_:
{
lean_object* v_fst_2279_; lean_object* v_snd_2280_; uint8_t v___x_2281_; 
v_fst_2279_ = lean_ctor_get(v_val_2275_, 0);
lean_inc(v_fst_2279_);
v_snd_2280_ = lean_ctor_get(v_val_2275_, 1);
lean_inc(v_snd_2280_);
lean_dec(v_val_2275_);
v___x_2281_ = lean_nat_dec_eq(v_fst_2271_, v_fst_2279_);
lean_dec(v_fst_2279_);
if (v___x_2281_ == 0)
{
lean_object* v___x_2282_; uint8_t v_tag_2283_; 
lean_dec(v_snd_2280_);
lean_del_object(v___x_2277_);
lean_dec(v_snd_2272_);
lean_dec(v_fst_2271_);
v___x_2282_ = lean_box(0);
v_tag_2283_ = 0;
struct lean_results_1 _res = {v___x_2282_, v_tag_2283_};
return _res;
}
else
{
lean_object* v___x_2284_; lean_object* v___y_2285_; uint8_t v___y_2286_; 
v___x_2284_ = lean_nat_land(v_snd_2272_, v_snd_2280_);
lean_dec(v_snd_2280_);
lean_dec(v_snd_2272_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg(v_fst_2271_, v___x_2284_, v___y_2261_, v___y_2262_, v___y_2263_, v___y_2264_, v___y_2265_, v___y_2266_);
v___y_2285_ = _res.v0;
v___y_2286_ = _res.v1;
}
if (v___y_2286_ == 0)
{
lean_object* v___x_2288_; 
if (v_isShared_2278_ == 0)
{
lean_ctor_set(v___x_2277_, 0, v___y_2285_);
v___x_2288_ = v___x_2277_;
goto v_reusejp_2287_;
}
else
{
lean_object* v_reuseFailAlloc_2290_; 
v_reuseFailAlloc_2290_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2290_, 0, v___y_2285_);
v___x_2288_ = v_reuseFailAlloc_2290_;
goto v_reusejp_2287_;
}
v_reusejp_2287_:
{
uint8_t v_tag_2289_; 
v_tag_2289_ = 0;
struct lean_results_1 _res = {v___x_2288_, v_tag_2289_};
return _res;
}
}
else
{
uint8_t v_tag_2291_; 
lean_del_object(v___x_2277_);
v_tag_2291_ = 1;
struct lean_results_1 _res = {v___y_2285_, v_tag_2291_};
return _res;
}
}
}
}
else
{
lean_object* v___x_2293_; uint8_t v_tag_2294_; 
lean_dec(v___y_2273_);
lean_dec(v_snd_2272_);
lean_dec(v_fst_2271_);
v___x_2293_ = lean_box(0);
v_tag_2294_ = 0;
struct lean_results_1 _res = {v___x_2293_, v_tag_2294_};
return _res;
}
}
else
{
uint8_t v_tag_2295_; 
lean_dec(v_snd_2272_);
lean_dec(v_fst_2271_);
v_tag_2295_ = 1;
struct lean_results_1 _res = {v___y_2273_, v_tag_2295_};
return _res;
}
}
else
{
lean_object* v___x_2296_; uint8_t v_tag_2297_; 
lean_dec(v___y_2268_);
lean_dec_ref(v_r_u2082_2256_);
v___x_2296_ = lean_box(0);
v_tag_2297_ = 0;
struct lean_results_1 _res = {v___x_2296_, v_tag_2297_};
return _res;
}
}
else
{
uint8_t v_tag_2298_; 
lean_dec_ref(v_r_u2082_2256_);
v_tag_2298_ = 1;
struct lean_results_1 _res = {v___y_2268_, v_tag_2298_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVAnd___lam__0___boxed(lean_object* v_r_u2081_2299_, lean_object* v_r_u2082_2300_, lean_object* v___y_2301_, lean_object* v___y_2302_, lean_object* v___y_2303_, lean_object* v___y_2304_, lean_object* v___y_2305_, lean_object* v___y_2306_, lean_object* v___y_2307_, lean_object* v___y_2308_, lean_object* v___y_2309_, lean_object* v___y_2310_, lean_object* v___y_2311_){
_start:
{
lean_object* v_res_2312_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVAnd___lam__0(v_r_u2081_2299_, v_r_u2082_2300_, v___y_2301_, v___y_2302_, v___y_2303_, v___y_2304_, v___y_2305_, v___y_2306_, v___y_2307_, v___y_2308_, v___y_2309_, v___y_2310_);
v_res_2312_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2312_, 0, _res.v0);
}
lean_dec(v___y_2310_);
lean_dec_ref(v___y_2309_);
lean_dec(v___y_2308_);
lean_dec_ref(v___y_2307_);
lean_dec(v___y_2306_);
lean_dec_ref(v___y_2305_);
lean_dec(v___y_2304_);
lean_dec_ref(v___y_2303_);
lean_dec(v___y_2302_);
lean_dec(v___y_2301_);
return v_res_2312_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVAnd(lean_object* v_e_2319_, lean_object* v_a_2320_, lean_object* v_a_2321_, lean_object* v_a_2322_, lean_object* v_a_2323_, lean_object* v_a_2324_, lean_object* v_a_2325_, lean_object* v_a_2326_, lean_object* v_a_2327_, lean_object* v_a_2328_, lean_object* v_a_2329_){
_start:
{
lean_object* v___x_2331_; lean_object* v___x_2332_; uint8_t v___x_2333_; 
v___x_2331_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVAnd___closed__2));
v___x_2332_ = lean_unsigned_to_nat(6u);
v___x_2333_ = l_Lean_Expr_isAppOfArity(v_e_2319_, v___x_2331_, v___x_2332_);
if (v___x_2333_ == 0)
{
lean_object* v___x_2334_; uint8_t v_tag_2335_; 
lean_dec_ref(v_e_2319_);
v___x_2334_ = lean_box(0);
v_tag_2335_ = 0;
struct lean_results_1 _res = {v___x_2334_, v_tag_2335_};
return _res;
}
else
{
lean_object* v___f_2336_; 
v___f_2336_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVAnd___closed__3));
return l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binOp(v_e_2319_, v___f_2336_, v_a_2320_, v_a_2321_, v_a_2322_, v_a_2323_, v_a_2324_, v_a_2325_, v_a_2326_, v_a_2327_, v_a_2328_, v_a_2329_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVAnd___boxed(lean_object* v_e_2339_, lean_object* v_a_2340_, lean_object* v_a_2341_, lean_object* v_a_2342_, lean_object* v_a_2343_, lean_object* v_a_2344_, lean_object* v_a_2345_, lean_object* v_a_2346_, lean_object* v_a_2347_, lean_object* v_a_2348_, lean_object* v_a_2349_, lean_object* v_a_2350_){
_start:
{
lean_object* v_res_2351_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVAnd(v_e_2339_, v_a_2340_, v_a_2341_, v_a_2342_, v_a_2343_, v_a_2344_, v_a_2345_, v_a_2346_, v_a_2347_, v_a_2348_, v_a_2349_);
v_res_2351_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2351_, 0, _res.v0);
}
lean_dec(v_a_2349_);
lean_dec_ref(v_a_2348_);
lean_dec(v_a_2347_);
lean_dec_ref(v_a_2346_);
lean_dec(v_a_2345_);
lean_dec_ref(v_a_2344_);
lean_dec(v_a_2343_);
lean_dec_ref(v_a_2342_);
lean_dec(v_a_2341_);
lean_dec(v_a_2340_);
return v_res_2351_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVAnd___regBuiltin_Lean_Meta_Grind_propagateBVAnd_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_317501673____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_2353_; lean_object* v___x_2354_; 
v___x_2353_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVAnd___closed__2));
v___x_2354_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateBVAnd___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(v___x_2353_, v___x_2354_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVAnd___regBuiltin_Lean_Meta_Grind_propagateBVAnd_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_317501673____hygCtx___hyg_9____boxed(lean_object* v_a_2357_){
_start:
{
lean_object* v_res_2358_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVAnd___regBuiltin_Lean_Meta_Grind_propagateBVAnd_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_317501673____hygCtx___hyg_9_();
v_res_2358_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2358_, 0, _res.v0);
}
return v_res_2358_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVOr___lam__0(lean_object* v_r_u2081_2359_, lean_object* v_r_u2082_2360_, lean_object* v___y_2361_, lean_object* v___y_2362_, lean_object* v___y_2363_, lean_object* v___y_2364_, lean_object* v___y_2365_, lean_object* v___y_2366_, lean_object* v___y_2367_, lean_object* v___y_2368_, lean_object* v___y_2369_, lean_object* v___y_2370_){
_start:
{
lean_object* v___y_2372_; uint8_t v___y_2373_; 
{
struct lean_results_1 _res = l_Lean_Meta_getBitVecValue_x3f(v_r_u2081_2359_, v___y_2367_, v___y_2368_, v___y_2369_, v___y_2370_);
v___y_2372_ = _res.v0;
v___y_2373_ = _res.v1;
}
if (v___y_2373_ == 0)
{
if (lean_obj_tag(v___y_2372_) == 1)
{
lean_object* v_val_2374_; lean_object* v_fst_2375_; lean_object* v_snd_2376_; lean_object* v___y_2377_; uint8_t v___y_2378_; 
v_val_2374_ = lean_ctor_get(v___y_2372_, 0);
lean_inc(v_val_2374_);
lean_dec_ref_known(v___y_2372_, 1);
v_fst_2375_ = lean_ctor_get(v_val_2374_, 0);
lean_inc(v_fst_2375_);
v_snd_2376_ = lean_ctor_get(v_val_2374_, 1);
lean_inc(v_snd_2376_);
lean_dec(v_val_2374_);
{
struct lean_results_1 _res = l_Lean_Meta_getBitVecValue_x3f(v_r_u2082_2360_, v___y_2367_, v___y_2368_, v___y_2369_, v___y_2370_);
v___y_2377_ = _res.v0;
v___y_2378_ = _res.v1;
}
if (v___y_2378_ == 0)
{
if (lean_obj_tag(v___y_2377_) == 1)
{
lean_object* v_val_2379_; lean_object* v___x_2381_; uint8_t v_isShared_2382_; uint8_t v_isSharedCheck_2396_; 
v_val_2379_ = lean_ctor_get(v___y_2377_, 0);
v_isSharedCheck_2396_ = !lean_is_exclusive(v___y_2377_);
if (v_isSharedCheck_2396_ == 0)
{
v___x_2381_ = v___y_2377_;
v_isShared_2382_ = v_isSharedCheck_2396_;
goto v_resetjp_2380_;
}
else
{
lean_inc(v_val_2379_);
lean_dec(v___y_2377_);
v___x_2381_ = lean_box(0);
v_isShared_2382_ = v_isSharedCheck_2396_;
goto v_resetjp_2380_;
}
v_resetjp_2380_:
{
lean_object* v_fst_2383_; lean_object* v_snd_2384_; uint8_t v___x_2385_; 
v_fst_2383_ = lean_ctor_get(v_val_2379_, 0);
lean_inc(v_fst_2383_);
v_snd_2384_ = lean_ctor_get(v_val_2379_, 1);
lean_inc(v_snd_2384_);
lean_dec(v_val_2379_);
v___x_2385_ = lean_nat_dec_eq(v_fst_2375_, v_fst_2383_);
lean_dec(v_fst_2383_);
if (v___x_2385_ == 0)
{
lean_object* v___x_2386_; uint8_t v_tag_2387_; 
lean_dec(v_snd_2384_);
lean_del_object(v___x_2381_);
lean_dec(v_snd_2376_);
lean_dec(v_fst_2375_);
v___x_2386_ = lean_box(0);
v_tag_2387_ = 0;
struct lean_results_1 _res = {v___x_2386_, v_tag_2387_};
return _res;
}
else
{
lean_object* v___x_2388_; lean_object* v___y_2389_; uint8_t v___y_2390_; 
v___x_2388_ = lean_nat_lor(v_snd_2376_, v_snd_2384_);
lean_dec(v_snd_2384_);
lean_dec(v_snd_2376_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg(v_fst_2375_, v___x_2388_, v___y_2365_, v___y_2366_, v___y_2367_, v___y_2368_, v___y_2369_, v___y_2370_);
v___y_2389_ = _res.v0;
v___y_2390_ = _res.v1;
}
if (v___y_2390_ == 0)
{
lean_object* v___x_2392_; 
if (v_isShared_2382_ == 0)
{
lean_ctor_set(v___x_2381_, 0, v___y_2389_);
v___x_2392_ = v___x_2381_;
goto v_reusejp_2391_;
}
else
{
lean_object* v_reuseFailAlloc_2394_; 
v_reuseFailAlloc_2394_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2394_, 0, v___y_2389_);
v___x_2392_ = v_reuseFailAlloc_2394_;
goto v_reusejp_2391_;
}
v_reusejp_2391_:
{
uint8_t v_tag_2393_; 
v_tag_2393_ = 0;
struct lean_results_1 _res = {v___x_2392_, v_tag_2393_};
return _res;
}
}
else
{
uint8_t v_tag_2395_; 
lean_del_object(v___x_2381_);
v_tag_2395_ = 1;
struct lean_results_1 _res = {v___y_2389_, v_tag_2395_};
return _res;
}
}
}
}
else
{
lean_object* v___x_2397_; uint8_t v_tag_2398_; 
lean_dec(v___y_2377_);
lean_dec(v_snd_2376_);
lean_dec(v_fst_2375_);
v___x_2397_ = lean_box(0);
v_tag_2398_ = 0;
struct lean_results_1 _res = {v___x_2397_, v_tag_2398_};
return _res;
}
}
else
{
uint8_t v_tag_2399_; 
lean_dec(v_snd_2376_);
lean_dec(v_fst_2375_);
v_tag_2399_ = 1;
struct lean_results_1 _res = {v___y_2377_, v_tag_2399_};
return _res;
}
}
else
{
lean_object* v___x_2400_; uint8_t v_tag_2401_; 
lean_dec(v___y_2372_);
lean_dec_ref(v_r_u2082_2360_);
v___x_2400_ = lean_box(0);
v_tag_2401_ = 0;
struct lean_results_1 _res = {v___x_2400_, v_tag_2401_};
return _res;
}
}
else
{
uint8_t v_tag_2402_; 
lean_dec_ref(v_r_u2082_2360_);
v_tag_2402_ = 1;
struct lean_results_1 _res = {v___y_2372_, v_tag_2402_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVOr___lam__0___boxed(lean_object* v_r_u2081_2403_, lean_object* v_r_u2082_2404_, lean_object* v___y_2405_, lean_object* v___y_2406_, lean_object* v___y_2407_, lean_object* v___y_2408_, lean_object* v___y_2409_, lean_object* v___y_2410_, lean_object* v___y_2411_, lean_object* v___y_2412_, lean_object* v___y_2413_, lean_object* v___y_2414_, lean_object* v___y_2415_){
_start:
{
lean_object* v_res_2416_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVOr___lam__0(v_r_u2081_2403_, v_r_u2082_2404_, v___y_2405_, v___y_2406_, v___y_2407_, v___y_2408_, v___y_2409_, v___y_2410_, v___y_2411_, v___y_2412_, v___y_2413_, v___y_2414_);
v_res_2416_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2416_, 0, _res.v0);
}
lean_dec(v___y_2414_);
lean_dec_ref(v___y_2413_);
lean_dec(v___y_2412_);
lean_dec_ref(v___y_2411_);
lean_dec(v___y_2410_);
lean_dec_ref(v___y_2409_);
lean_dec(v___y_2408_);
lean_dec_ref(v___y_2407_);
lean_dec(v___y_2406_);
lean_dec(v___y_2405_);
return v_res_2416_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVOr(lean_object* v_e_2423_, lean_object* v_a_2424_, lean_object* v_a_2425_, lean_object* v_a_2426_, lean_object* v_a_2427_, lean_object* v_a_2428_, lean_object* v_a_2429_, lean_object* v_a_2430_, lean_object* v_a_2431_, lean_object* v_a_2432_, lean_object* v_a_2433_){
_start:
{
lean_object* v___x_2435_; lean_object* v___x_2436_; uint8_t v___x_2437_; 
v___x_2435_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVOr___closed__2));
v___x_2436_ = lean_unsigned_to_nat(6u);
v___x_2437_ = l_Lean_Expr_isAppOfArity(v_e_2423_, v___x_2435_, v___x_2436_);
if (v___x_2437_ == 0)
{
lean_object* v___x_2438_; uint8_t v_tag_2439_; 
lean_dec_ref(v_e_2423_);
v___x_2438_ = lean_box(0);
v_tag_2439_ = 0;
struct lean_results_1 _res = {v___x_2438_, v_tag_2439_};
return _res;
}
else
{
lean_object* v___f_2440_; 
v___f_2440_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVOr___closed__3));
return l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binOp(v_e_2423_, v___f_2440_, v_a_2424_, v_a_2425_, v_a_2426_, v_a_2427_, v_a_2428_, v_a_2429_, v_a_2430_, v_a_2431_, v_a_2432_, v_a_2433_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVOr___boxed(lean_object* v_e_2443_, lean_object* v_a_2444_, lean_object* v_a_2445_, lean_object* v_a_2446_, lean_object* v_a_2447_, lean_object* v_a_2448_, lean_object* v_a_2449_, lean_object* v_a_2450_, lean_object* v_a_2451_, lean_object* v_a_2452_, lean_object* v_a_2453_, lean_object* v_a_2454_){
_start:
{
lean_object* v_res_2455_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVOr(v_e_2443_, v_a_2444_, v_a_2445_, v_a_2446_, v_a_2447_, v_a_2448_, v_a_2449_, v_a_2450_, v_a_2451_, v_a_2452_, v_a_2453_);
v_res_2455_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2455_, 0, _res.v0);
}
lean_dec(v_a_2453_);
lean_dec_ref(v_a_2452_);
lean_dec(v_a_2451_);
lean_dec_ref(v_a_2450_);
lean_dec(v_a_2449_);
lean_dec_ref(v_a_2448_);
lean_dec(v_a_2447_);
lean_dec_ref(v_a_2446_);
lean_dec(v_a_2445_);
lean_dec(v_a_2444_);
return v_res_2455_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVOr___regBuiltin_Lean_Meta_Grind_propagateBVOr_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_4272827602____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_2457_; lean_object* v___x_2458_; 
v___x_2457_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVOr___closed__2));
v___x_2458_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateBVOr___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(v___x_2457_, v___x_2458_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVOr___regBuiltin_Lean_Meta_Grind_propagateBVOr_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_4272827602____hygCtx___hyg_9____boxed(lean_object* v_a_2461_){
_start:
{
lean_object* v_res_2462_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVOr___regBuiltin_Lean_Meta_Grind_propagateBVOr_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_4272827602____hygCtx___hyg_9_();
v_res_2462_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2462_, 0, _res.v0);
}
return v_res_2462_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVXor___lam__0(lean_object* v_r_u2081_2463_, lean_object* v_r_u2082_2464_, lean_object* v___y_2465_, lean_object* v___y_2466_, lean_object* v___y_2467_, lean_object* v___y_2468_, lean_object* v___y_2469_, lean_object* v___y_2470_, lean_object* v___y_2471_, lean_object* v___y_2472_, lean_object* v___y_2473_, lean_object* v___y_2474_){
_start:
{
lean_object* v___y_2476_; uint8_t v___y_2477_; 
{
struct lean_results_1 _res = l_Lean_Meta_getBitVecValue_x3f(v_r_u2081_2463_, v___y_2471_, v___y_2472_, v___y_2473_, v___y_2474_);
v___y_2476_ = _res.v0;
v___y_2477_ = _res.v1;
}
if (v___y_2477_ == 0)
{
if (lean_obj_tag(v___y_2476_) == 1)
{
lean_object* v_val_2478_; lean_object* v_fst_2479_; lean_object* v_snd_2480_; lean_object* v___y_2481_; uint8_t v___y_2482_; 
v_val_2478_ = lean_ctor_get(v___y_2476_, 0);
lean_inc(v_val_2478_);
lean_dec_ref_known(v___y_2476_, 1);
v_fst_2479_ = lean_ctor_get(v_val_2478_, 0);
lean_inc(v_fst_2479_);
v_snd_2480_ = lean_ctor_get(v_val_2478_, 1);
lean_inc(v_snd_2480_);
lean_dec(v_val_2478_);
{
struct lean_results_1 _res = l_Lean_Meta_getBitVecValue_x3f(v_r_u2082_2464_, v___y_2471_, v___y_2472_, v___y_2473_, v___y_2474_);
v___y_2481_ = _res.v0;
v___y_2482_ = _res.v1;
}
if (v___y_2482_ == 0)
{
if (lean_obj_tag(v___y_2481_) == 1)
{
lean_object* v_val_2483_; lean_object* v___x_2485_; uint8_t v_isShared_2486_; uint8_t v_isSharedCheck_2500_; 
v_val_2483_ = lean_ctor_get(v___y_2481_, 0);
v_isSharedCheck_2500_ = !lean_is_exclusive(v___y_2481_);
if (v_isSharedCheck_2500_ == 0)
{
v___x_2485_ = v___y_2481_;
v_isShared_2486_ = v_isSharedCheck_2500_;
goto v_resetjp_2484_;
}
else
{
lean_inc(v_val_2483_);
lean_dec(v___y_2481_);
v___x_2485_ = lean_box(0);
v_isShared_2486_ = v_isSharedCheck_2500_;
goto v_resetjp_2484_;
}
v_resetjp_2484_:
{
lean_object* v_fst_2487_; lean_object* v_snd_2488_; uint8_t v___x_2489_; 
v_fst_2487_ = lean_ctor_get(v_val_2483_, 0);
lean_inc(v_fst_2487_);
v_snd_2488_ = lean_ctor_get(v_val_2483_, 1);
lean_inc(v_snd_2488_);
lean_dec(v_val_2483_);
v___x_2489_ = lean_nat_dec_eq(v_fst_2479_, v_fst_2487_);
lean_dec(v_fst_2487_);
if (v___x_2489_ == 0)
{
lean_object* v___x_2490_; uint8_t v_tag_2491_; 
lean_dec(v_snd_2488_);
lean_del_object(v___x_2485_);
lean_dec(v_snd_2480_);
lean_dec(v_fst_2479_);
v___x_2490_ = lean_box(0);
v_tag_2491_ = 0;
struct lean_results_1 _res = {v___x_2490_, v_tag_2491_};
return _res;
}
else
{
lean_object* v___x_2492_; lean_object* v___y_2493_; uint8_t v___y_2494_; 
v___x_2492_ = lean_nat_lxor(v_snd_2480_, v_snd_2488_);
lean_dec(v_snd_2488_);
lean_dec(v_snd_2480_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg(v_fst_2479_, v___x_2492_, v___y_2469_, v___y_2470_, v___y_2471_, v___y_2472_, v___y_2473_, v___y_2474_);
v___y_2493_ = _res.v0;
v___y_2494_ = _res.v1;
}
if (v___y_2494_ == 0)
{
lean_object* v___x_2496_; 
if (v_isShared_2486_ == 0)
{
lean_ctor_set(v___x_2485_, 0, v___y_2493_);
v___x_2496_ = v___x_2485_;
goto v_reusejp_2495_;
}
else
{
lean_object* v_reuseFailAlloc_2498_; 
v_reuseFailAlloc_2498_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2498_, 0, v___y_2493_);
v___x_2496_ = v_reuseFailAlloc_2498_;
goto v_reusejp_2495_;
}
v_reusejp_2495_:
{
uint8_t v_tag_2497_; 
v_tag_2497_ = 0;
struct lean_results_1 _res = {v___x_2496_, v_tag_2497_};
return _res;
}
}
else
{
uint8_t v_tag_2499_; 
lean_del_object(v___x_2485_);
v_tag_2499_ = 1;
struct lean_results_1 _res = {v___y_2493_, v_tag_2499_};
return _res;
}
}
}
}
else
{
lean_object* v___x_2501_; uint8_t v_tag_2502_; 
lean_dec(v___y_2481_);
lean_dec(v_snd_2480_);
lean_dec(v_fst_2479_);
v___x_2501_ = lean_box(0);
v_tag_2502_ = 0;
struct lean_results_1 _res = {v___x_2501_, v_tag_2502_};
return _res;
}
}
else
{
uint8_t v_tag_2503_; 
lean_dec(v_snd_2480_);
lean_dec(v_fst_2479_);
v_tag_2503_ = 1;
struct lean_results_1 _res = {v___y_2481_, v_tag_2503_};
return _res;
}
}
else
{
lean_object* v___x_2504_; uint8_t v_tag_2505_; 
lean_dec(v___y_2476_);
lean_dec_ref(v_r_u2082_2464_);
v___x_2504_ = lean_box(0);
v_tag_2505_ = 0;
struct lean_results_1 _res = {v___x_2504_, v_tag_2505_};
return _res;
}
}
else
{
uint8_t v_tag_2506_; 
lean_dec_ref(v_r_u2082_2464_);
v_tag_2506_ = 1;
struct lean_results_1 _res = {v___y_2476_, v_tag_2506_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVXor___lam__0___boxed(lean_object* v_r_u2081_2507_, lean_object* v_r_u2082_2508_, lean_object* v___y_2509_, lean_object* v___y_2510_, lean_object* v___y_2511_, lean_object* v___y_2512_, lean_object* v___y_2513_, lean_object* v___y_2514_, lean_object* v___y_2515_, lean_object* v___y_2516_, lean_object* v___y_2517_, lean_object* v___y_2518_, lean_object* v___y_2519_){
_start:
{
lean_object* v_res_2520_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVXor___lam__0(v_r_u2081_2507_, v_r_u2082_2508_, v___y_2509_, v___y_2510_, v___y_2511_, v___y_2512_, v___y_2513_, v___y_2514_, v___y_2515_, v___y_2516_, v___y_2517_, v___y_2518_);
v_res_2520_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2520_, 0, _res.v0);
}
lean_dec(v___y_2518_);
lean_dec_ref(v___y_2517_);
lean_dec(v___y_2516_);
lean_dec_ref(v___y_2515_);
lean_dec(v___y_2514_);
lean_dec_ref(v___y_2513_);
lean_dec(v___y_2512_);
lean_dec_ref(v___y_2511_);
lean_dec(v___y_2510_);
lean_dec(v___y_2509_);
return v_res_2520_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVXor(lean_object* v_e_2527_, lean_object* v_a_2528_, lean_object* v_a_2529_, lean_object* v_a_2530_, lean_object* v_a_2531_, lean_object* v_a_2532_, lean_object* v_a_2533_, lean_object* v_a_2534_, lean_object* v_a_2535_, lean_object* v_a_2536_, lean_object* v_a_2537_){
_start:
{
lean_object* v___x_2539_; lean_object* v___x_2540_; uint8_t v___x_2541_; 
v___x_2539_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVXor___closed__2));
v___x_2540_ = lean_unsigned_to_nat(6u);
v___x_2541_ = l_Lean_Expr_isAppOfArity(v_e_2527_, v___x_2539_, v___x_2540_);
if (v___x_2541_ == 0)
{
lean_object* v___x_2542_; uint8_t v_tag_2543_; 
lean_dec_ref(v_e_2527_);
v___x_2542_ = lean_box(0);
v_tag_2543_ = 0;
struct lean_results_1 _res = {v___x_2542_, v_tag_2543_};
return _res;
}
else
{
lean_object* v___f_2544_; 
v___f_2544_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVXor___closed__3));
return l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binOp(v_e_2527_, v___f_2544_, v_a_2528_, v_a_2529_, v_a_2530_, v_a_2531_, v_a_2532_, v_a_2533_, v_a_2534_, v_a_2535_, v_a_2536_, v_a_2537_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVXor___boxed(lean_object* v_e_2547_, lean_object* v_a_2548_, lean_object* v_a_2549_, lean_object* v_a_2550_, lean_object* v_a_2551_, lean_object* v_a_2552_, lean_object* v_a_2553_, lean_object* v_a_2554_, lean_object* v_a_2555_, lean_object* v_a_2556_, lean_object* v_a_2557_, lean_object* v_a_2558_){
_start:
{
lean_object* v_res_2559_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVXor(v_e_2547_, v_a_2548_, v_a_2549_, v_a_2550_, v_a_2551_, v_a_2552_, v_a_2553_, v_a_2554_, v_a_2555_, v_a_2556_, v_a_2557_);
v_res_2559_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2559_, 0, _res.v0);
}
lean_dec(v_a_2557_);
lean_dec_ref(v_a_2556_);
lean_dec(v_a_2555_);
lean_dec_ref(v_a_2554_);
lean_dec(v_a_2553_);
lean_dec_ref(v_a_2552_);
lean_dec(v_a_2551_);
lean_dec_ref(v_a_2550_);
lean_dec(v_a_2549_);
lean_dec(v_a_2548_);
return v_res_2559_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVXor___regBuiltin_Lean_Meta_Grind_propagateBVXor_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1120302969____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_2561_; lean_object* v___x_2562_; 
v___x_2561_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVXor___closed__2));
v___x_2562_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateBVXor___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(v___x_2561_, v___x_2562_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVXor___regBuiltin_Lean_Meta_Grind_propagateBVXor_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1120302969____hygCtx___hyg_9____boxed(lean_object* v_a_2565_){
_start:
{
lean_object* v_res_2566_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVXor___regBuiltin_Lean_Meta_Grind_propagateBVXor_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1120302969____hygCtx___hyg_9_();
v_res_2566_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2566_, 0, _res.v0);
}
return v_res_2566_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVAppend___lam__0(lean_object* v_r_u2081_2567_, lean_object* v_r_u2082_2568_, lean_object* v___y_2569_, lean_object* v___y_2570_, lean_object* v___y_2571_, lean_object* v___y_2572_, lean_object* v___y_2573_, lean_object* v___y_2574_, lean_object* v___y_2575_, lean_object* v___y_2576_, lean_object* v___y_2577_, lean_object* v___y_2578_){
_start:
{
lean_object* v___y_2580_; uint8_t v___y_2581_; 
{
struct lean_results_1 _res = l_Lean_Meta_getBitVecValue_x3f(v_r_u2081_2567_, v___y_2575_, v___y_2576_, v___y_2577_, v___y_2578_);
v___y_2580_ = _res.v0;
v___y_2581_ = _res.v1;
}
if (v___y_2581_ == 0)
{
if (lean_obj_tag(v___y_2580_) == 1)
{
lean_object* v_val_2582_; lean_object* v_fst_2583_; lean_object* v_snd_2584_; lean_object* v___y_2585_; uint8_t v___y_2586_; 
v_val_2582_ = lean_ctor_get(v___y_2580_, 0);
lean_inc(v_val_2582_);
lean_dec_ref_known(v___y_2580_, 1);
v_fst_2583_ = lean_ctor_get(v_val_2582_, 0);
lean_inc(v_fst_2583_);
v_snd_2584_ = lean_ctor_get(v_val_2582_, 1);
lean_inc(v_snd_2584_);
lean_dec(v_val_2582_);
{
struct lean_results_1 _res = l_Lean_Meta_getBitVecValue_x3f(v_r_u2082_2568_, v___y_2575_, v___y_2576_, v___y_2577_, v___y_2578_);
v___y_2585_ = _res.v0;
v___y_2586_ = _res.v1;
}
if (v___y_2586_ == 0)
{
if (lean_obj_tag(v___y_2585_) == 1)
{
lean_object* v_val_2587_; lean_object* v___x_2589_; uint8_t v_isShared_2590_; uint8_t v_isSharedCheck_2605_; 
v_val_2587_ = lean_ctor_get(v___y_2585_, 0);
v_isSharedCheck_2605_ = !lean_is_exclusive(v___y_2585_);
if (v_isSharedCheck_2605_ == 0)
{
v___x_2589_ = v___y_2585_;
v_isShared_2590_ = v_isSharedCheck_2605_;
goto v_resetjp_2588_;
}
else
{
lean_inc(v_val_2587_);
lean_dec(v___y_2585_);
v___x_2589_ = lean_box(0);
v_isShared_2590_ = v_isSharedCheck_2605_;
goto v_resetjp_2588_;
}
v_resetjp_2588_:
{
lean_object* v_fst_2591_; lean_object* v_snd_2592_; lean_object* v___x_2593_; uint8_t v___x_2594_; 
v_fst_2591_ = lean_ctor_get(v_val_2587_, 0);
lean_inc(v_fst_2591_);
v_snd_2592_ = lean_ctor_get(v_val_2587_, 1);
lean_inc(v_snd_2592_);
lean_dec(v_val_2587_);
v___x_2593_ = lean_nat_add(v_fst_2583_, v_fst_2591_);
lean_dec(v_fst_2583_);
v___x_2594_ = l_Lean_isSafeBitVecWidth(v___x_2593_);
if (v___x_2594_ == 0)
{
lean_object* v___x_2595_; uint8_t v_tag_2596_; 
lean_dec(v___x_2593_);
lean_dec(v_snd_2592_);
lean_dec(v_fst_2591_);
lean_del_object(v___x_2589_);
lean_dec(v_snd_2584_);
v___x_2595_ = lean_box(0);
v_tag_2596_ = 0;
struct lean_results_1 _res = {v___x_2595_, v_tag_2596_};
return _res;
}
else
{
lean_object* v___x_2597_; lean_object* v___y_2598_; uint8_t v___y_2599_; 
v___x_2597_ = l_BitVec_append___redArg(v_fst_2591_, v_snd_2584_, v_snd_2592_);
lean_dec(v_snd_2592_);
lean_dec(v_snd_2584_);
lean_dec(v_fst_2591_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg(v___x_2593_, v___x_2597_, v___y_2573_, v___y_2574_, v___y_2575_, v___y_2576_, v___y_2577_, v___y_2578_);
v___y_2598_ = _res.v0;
v___y_2599_ = _res.v1;
}
if (v___y_2599_ == 0)
{
lean_object* v___x_2601_; 
if (v_isShared_2590_ == 0)
{
lean_ctor_set(v___x_2589_, 0, v___y_2598_);
v___x_2601_ = v___x_2589_;
goto v_reusejp_2600_;
}
else
{
lean_object* v_reuseFailAlloc_2603_; 
v_reuseFailAlloc_2603_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2603_, 0, v___y_2598_);
v___x_2601_ = v_reuseFailAlloc_2603_;
goto v_reusejp_2600_;
}
v_reusejp_2600_:
{
uint8_t v_tag_2602_; 
v_tag_2602_ = 0;
struct lean_results_1 _res = {v___x_2601_, v_tag_2602_};
return _res;
}
}
else
{
uint8_t v_tag_2604_; 
lean_del_object(v___x_2589_);
v_tag_2604_ = 1;
struct lean_results_1 _res = {v___y_2598_, v_tag_2604_};
return _res;
}
}
}
}
else
{
lean_object* v___x_2606_; uint8_t v_tag_2607_; 
lean_dec(v___y_2585_);
lean_dec(v_snd_2584_);
lean_dec(v_fst_2583_);
v___x_2606_ = lean_box(0);
v_tag_2607_ = 0;
struct lean_results_1 _res = {v___x_2606_, v_tag_2607_};
return _res;
}
}
else
{
uint8_t v_tag_2608_; 
lean_dec(v_snd_2584_);
lean_dec(v_fst_2583_);
v_tag_2608_ = 1;
struct lean_results_1 _res = {v___y_2585_, v_tag_2608_};
return _res;
}
}
else
{
lean_object* v___x_2609_; uint8_t v_tag_2610_; 
lean_dec(v___y_2580_);
lean_dec_ref(v_r_u2082_2568_);
v___x_2609_ = lean_box(0);
v_tag_2610_ = 0;
struct lean_results_1 _res = {v___x_2609_, v_tag_2610_};
return _res;
}
}
else
{
uint8_t v_tag_2611_; 
lean_dec_ref(v_r_u2082_2568_);
v_tag_2611_ = 1;
struct lean_results_1 _res = {v___y_2580_, v_tag_2611_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVAppend___lam__0___boxed(lean_object* v_r_u2081_2612_, lean_object* v_r_u2082_2613_, lean_object* v___y_2614_, lean_object* v___y_2615_, lean_object* v___y_2616_, lean_object* v___y_2617_, lean_object* v___y_2618_, lean_object* v___y_2619_, lean_object* v___y_2620_, lean_object* v___y_2621_, lean_object* v___y_2622_, lean_object* v___y_2623_, lean_object* v___y_2624_){
_start:
{
lean_object* v_res_2625_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVAppend___lam__0(v_r_u2081_2612_, v_r_u2082_2613_, v___y_2614_, v___y_2615_, v___y_2616_, v___y_2617_, v___y_2618_, v___y_2619_, v___y_2620_, v___y_2621_, v___y_2622_, v___y_2623_);
v_res_2625_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2625_, 0, _res.v0);
}
lean_dec(v___y_2623_);
lean_dec_ref(v___y_2622_);
lean_dec(v___y_2621_);
lean_dec_ref(v___y_2620_);
lean_dec(v___y_2619_);
lean_dec_ref(v___y_2618_);
lean_dec(v___y_2617_);
lean_dec_ref(v___y_2616_);
lean_dec(v___y_2615_);
lean_dec(v___y_2614_);
return v_res_2625_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVAppend(lean_object* v_e_2632_, lean_object* v_a_2633_, lean_object* v_a_2634_, lean_object* v_a_2635_, lean_object* v_a_2636_, lean_object* v_a_2637_, lean_object* v_a_2638_, lean_object* v_a_2639_, lean_object* v_a_2640_, lean_object* v_a_2641_, lean_object* v_a_2642_){
_start:
{
lean_object* v___x_2644_; lean_object* v___x_2645_; uint8_t v___x_2646_; 
v___x_2644_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVAppend___closed__2));
v___x_2645_ = lean_unsigned_to_nat(6u);
v___x_2646_ = l_Lean_Expr_isAppOfArity(v_e_2632_, v___x_2644_, v___x_2645_);
if (v___x_2646_ == 0)
{
lean_object* v___x_2647_; uint8_t v_tag_2648_; 
lean_dec_ref(v_e_2632_);
v___x_2647_ = lean_box(0);
v_tag_2648_ = 0;
struct lean_results_1 _res = {v___x_2647_, v_tag_2648_};
return _res;
}
else
{
lean_object* v___f_2649_; lean_object* v___x_2650_; 
v___f_2649_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVAppend___closed__3));
lean_inc_ref(v_e_2632_);
v___x_2650_ = lean_infer_type(v_e_2632_, v_a_2639_, v_a_2640_, v_a_2641_, v_a_2642_);
if (lean_ptr_tag(v___x_2650_) == 0)
{
lean_object* v_a_2651_; lean_object* v___x_2652_; uint8_t v___x_2653_; 
v_a_2651_ = lean_ctor_get(v___x_2650_, 0);
lean_inc(v_a_2651_);
lean_dec_ref_known(v___x_2650_, 1);
v___x_2652_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg___closed__1));
v___x_2653_ = l_Lean_Expr_isAppOf(v_a_2651_, v___x_2652_);
lean_dec(v_a_2651_);
if (v___x_2653_ == 0)
{
lean_object* v___x_2654_; uint8_t v_tag_2655_; 
lean_dec_ref(v_e_2632_);
v___x_2654_ = lean_box(0);
v_tag_2655_ = 0;
struct lean_results_1 _res = {v___x_2654_, v_tag_2655_};
return _res;
}
else
{
return l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binOp(v_e_2632_, v___f_2649_, v_a_2633_, v_a_2634_, v_a_2635_, v_a_2636_, v_a_2637_, v_a_2638_, v_a_2639_, v_a_2640_, v_a_2641_, v_a_2642_);
}
}
else
{
lean_object* v_a_2658_; uint8_t v_tag_2659_; 
lean_dec_ref(v_e_2632_);
v_a_2658_ = lean_ctor_get(v___x_2650_, 0);
lean_inc(v_a_2658_);
lean_dec_ref_known(v___x_2650_, 1);
v_tag_2659_ = 1;
struct lean_results_1 _res = {v_a_2658_, v_tag_2659_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVAppend___boxed(lean_object* v_e_2660_, lean_object* v_a_2661_, lean_object* v_a_2662_, lean_object* v_a_2663_, lean_object* v_a_2664_, lean_object* v_a_2665_, lean_object* v_a_2666_, lean_object* v_a_2667_, lean_object* v_a_2668_, lean_object* v_a_2669_, lean_object* v_a_2670_, lean_object* v_a_2671_){
_start:
{
lean_object* v_res_2672_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVAppend(v_e_2660_, v_a_2661_, v_a_2662_, v_a_2663_, v_a_2664_, v_a_2665_, v_a_2666_, v_a_2667_, v_a_2668_, v_a_2669_, v_a_2670_);
v_res_2672_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2672_, 0, _res.v0);
}
lean_dec(v_a_2670_);
lean_dec_ref(v_a_2669_);
lean_dec(v_a_2668_);
lean_dec_ref(v_a_2667_);
lean_dec(v_a_2666_);
lean_dec_ref(v_a_2665_);
lean_dec(v_a_2664_);
lean_dec_ref(v_a_2663_);
lean_dec(v_a_2662_);
lean_dec(v_a_2661_);
return v_res_2672_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVAppend___regBuiltin_Lean_Meta_Grind_propagateBVAppend_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1194477106____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_2674_; lean_object* v___x_2675_; 
v___x_2674_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVAppend___closed__2));
v___x_2675_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateBVAppend___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(v___x_2674_, v___x_2675_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVAppend___regBuiltin_Lean_Meta_Grind_propagateBVAppend_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1194477106____hygCtx___hyg_9____boxed(lean_object* v_a_2678_){
_start:
{
lean_object* v_res_2679_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVAppend___regBuiltin_Lean_Meta_Grind_propagateBVAppend_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1194477106____hygCtx___hyg_9_();
v_res_2679_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2679_, 0, _res.v0);
}
return v_res_2679_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVShiftLeft___lam__0(uint8_t v___x_2680_, lean_object* v_r_u2081_2681_, lean_object* v_r_u2082_2682_, lean_object* v___y_2683_, lean_object* v___y_2684_, lean_object* v___y_2685_, lean_object* v___y_2686_, lean_object* v___y_2687_, lean_object* v___y_2688_, lean_object* v___y_2689_, lean_object* v___y_2690_, lean_object* v___y_2691_, lean_object* v___y_2692_){
_start:
{
lean_object* v___y_2694_; uint8_t v___y_2695_; 
{
struct lean_results_1 _res = l_Lean_Meta_getBitVecValue_x3f(v_r_u2081_2681_, v___y_2689_, v___y_2690_, v___y_2691_, v___y_2692_);
v___y_2694_ = _res.v0;
v___y_2695_ = _res.v1;
}
if (v___y_2695_ == 0)
{
if (lean_obj_tag(v___y_2694_) == 1)
{
lean_object* v_val_2696_; lean_object* v_fst_2697_; lean_object* v_snd_2698_; lean_object* v___y_2699_; uint8_t v___y_2700_; 
v_val_2696_ = lean_ctor_get(v___y_2694_, 0);
lean_inc(v_val_2696_);
lean_dec_ref_known(v___y_2694_, 1);
v_fst_2697_ = lean_ctor_get(v_val_2696_, 0);
lean_inc(v_fst_2697_);
v_snd_2698_ = lean_ctor_get(v_val_2696_, 1);
lean_inc(v_snd_2698_);
lean_dec(v_val_2696_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v_r_u2082_2682_, v___y_2689_, v___y_2690_, v___y_2691_, v___y_2692_);
v___y_2699_ = _res.v0;
v___y_2700_ = _res.v1;
}
if (v___y_2700_ == 0)
{
if (lean_obj_tag(v___y_2699_) == 1)
{
lean_object* v_val_2701_; lean_object* v___x_2703_; uint8_t v_isShared_2704_; uint8_t v_isSharedCheck_2719_; 
v_val_2701_ = lean_ctor_get(v___y_2699_, 0);
v_isSharedCheck_2719_ = !lean_is_exclusive(v___y_2699_);
if (v_isSharedCheck_2719_ == 0)
{
v___x_2703_ = v___y_2699_;
v_isShared_2704_ = v_isSharedCheck_2719_;
goto v_resetjp_2702_;
}
else
{
lean_inc(v_val_2701_);
lean_dec(v___y_2699_);
v___x_2703_ = lean_box(0);
v_isShared_2704_ = v_isSharedCheck_2719_;
goto v_resetjp_2702_;
}
v_resetjp_2702_:
{
lean_object* v___y_2705_; uint8_t v___y_2706_; 
{
struct lean_results_1 _res = l_Lean_checkShiftLeft(v_snd_2698_, v_val_2701_, v___x_2680_, v___y_2691_, v___y_2692_);
v___y_2705_ = _res.v0;
v___y_2706_ = _res.v1;
}
if (v___y_2706_ == 0)
{
uint8_t v___x_2707_; 
v___x_2707_ = lean_unbox(v___y_2705_);
lean_dec(v___y_2705_);
if (v___x_2707_ == 0)
{
lean_object* v___x_2708_; uint8_t v_tag_2709_; 
lean_del_object(v___x_2703_);
lean_dec(v_val_2701_);
lean_dec(v_snd_2698_);
lean_dec(v_fst_2697_);
v___x_2708_ = lean_box(0);
v_tag_2709_ = 0;
struct lean_results_1 _res = {v___x_2708_, v_tag_2709_};
return _res;
}
else
{
lean_object* v___x_2710_; lean_object* v___y_2711_; uint8_t v___y_2712_; 
v___x_2710_ = l_BitVec_shiftLeft(v_fst_2697_, v_snd_2698_, v_val_2701_);
lean_dec(v_val_2701_);
lean_dec(v_snd_2698_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg(v_fst_2697_, v___x_2710_, v___y_2687_, v___y_2688_, v___y_2689_, v___y_2690_, v___y_2691_, v___y_2692_);
v___y_2711_ = _res.v0;
v___y_2712_ = _res.v1;
}
if (v___y_2712_ == 0)
{
lean_object* v___x_2714_; 
if (v_isShared_2704_ == 0)
{
lean_ctor_set(v___x_2703_, 0, v___y_2711_);
v___x_2714_ = v___x_2703_;
goto v_reusejp_2713_;
}
else
{
lean_object* v_reuseFailAlloc_2716_; 
v_reuseFailAlloc_2716_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2716_, 0, v___y_2711_);
v___x_2714_ = v_reuseFailAlloc_2716_;
goto v_reusejp_2713_;
}
v_reusejp_2713_:
{
uint8_t v_tag_2715_; 
v_tag_2715_ = 0;
struct lean_results_1 _res = {v___x_2714_, v_tag_2715_};
return _res;
}
}
else
{
uint8_t v_tag_2717_; 
lean_del_object(v___x_2703_);
v_tag_2717_ = 1;
struct lean_results_1 _res = {v___y_2711_, v_tag_2717_};
return _res;
}
}
}
else
{
uint8_t v_tag_2718_; 
lean_del_object(v___x_2703_);
lean_dec(v_val_2701_);
lean_dec(v_snd_2698_);
lean_dec(v_fst_2697_);
v_tag_2718_ = 1;
struct lean_results_1 _res = {v___y_2705_, v_tag_2718_};
return _res;
}
}
}
else
{
lean_object* v___x_2720_; uint8_t v_tag_2721_; 
lean_dec(v___y_2699_);
lean_dec(v_snd_2698_);
lean_dec(v_fst_2697_);
v___x_2720_ = lean_box(0);
v_tag_2721_ = 0;
struct lean_results_1 _res = {v___x_2720_, v_tag_2721_};
return _res;
}
}
else
{
uint8_t v_tag_2722_; 
lean_dec(v_snd_2698_);
lean_dec(v_fst_2697_);
v_tag_2722_ = 1;
struct lean_results_1 _res = {v___y_2699_, v_tag_2722_};
return _res;
}
}
else
{
lean_object* v___x_2723_; uint8_t v_tag_2724_; 
lean_dec(v___y_2694_);
v___x_2723_ = lean_box(0);
v_tag_2724_ = 0;
struct lean_results_1 _res = {v___x_2723_, v_tag_2724_};
return _res;
}
}
else
{
uint8_t v_tag_2725_; 
v_tag_2725_ = 1;
struct lean_results_1 _res = {v___y_2694_, v_tag_2725_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVShiftLeft___lam__0___boxed(lean_object* v___x_2726_, lean_object* v_r_u2081_2727_, lean_object* v_r_u2082_2728_, lean_object* v___y_2729_, lean_object* v___y_2730_, lean_object* v___y_2731_, lean_object* v___y_2732_, lean_object* v___y_2733_, lean_object* v___y_2734_, lean_object* v___y_2735_, lean_object* v___y_2736_, lean_object* v___y_2737_, lean_object* v___y_2738_, lean_object* v___y_2739_){
_start:
{
uint8_t v___x_154__boxed_2740_; lean_object* v_res_2741_; 
v___x_154__boxed_2740_ = lean_unbox(v___x_2726_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVShiftLeft___lam__0(v___x_154__boxed_2740_, v_r_u2081_2727_, v_r_u2082_2728_, v___y_2729_, v___y_2730_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_, v___y_2735_, v___y_2736_, v___y_2737_, v___y_2738_);
v_res_2741_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2741_, 0, _res.v0);
}
lean_dec(v___y_2738_);
lean_dec_ref(v___y_2737_);
lean_dec(v___y_2736_);
lean_dec_ref(v___y_2735_);
lean_dec(v___y_2734_);
lean_dec_ref(v___y_2733_);
lean_dec(v___y_2732_);
lean_dec_ref(v___y_2731_);
lean_dec(v___y_2730_);
lean_dec(v___y_2729_);
lean_dec_ref(v_r_u2082_2728_);
return v_res_2741_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVShiftLeft(lean_object* v_e_2746_, lean_object* v_a_2747_, lean_object* v_a_2748_, lean_object* v_a_2749_, lean_object* v_a_2750_, lean_object* v_a_2751_, lean_object* v_a_2752_, lean_object* v_a_2753_, lean_object* v_a_2754_, lean_object* v_a_2755_, lean_object* v_a_2756_){
_start:
{
lean_object* v___x_2758_; lean_object* v___x_2759_; uint8_t v___x_2760_; 
v___x_2758_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVShiftLeft___closed__1));
v___x_2759_ = lean_unsigned_to_nat(3u);
v___x_2760_ = l_Lean_Expr_isAppOfArity(v_e_2746_, v___x_2758_, v___x_2759_);
if (v___x_2760_ == 0)
{
lean_object* v___x_2761_; uint8_t v_tag_2762_; 
lean_dec_ref(v_e_2746_);
v___x_2761_ = lean_box(0);
v_tag_2762_ = 0;
struct lean_results_1 _res = {v___x_2761_, v_tag_2762_};
return _res;
}
else
{
lean_object* v___x_2763_; lean_object* v___f_2764_; 
v___x_2763_ = lean_box(v___x_2760_);
v___f_2764_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateBVShiftLeft___lam__0___boxed), 14, 1);
lean_closure_set(v___f_2764_, 0, v___x_2763_);
return l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binOp(v_e_2746_, v___f_2764_, v_a_2747_, v_a_2748_, v_a_2749_, v_a_2750_, v_a_2751_, v_a_2752_, v_a_2753_, v_a_2754_, v_a_2755_, v_a_2756_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVShiftLeft___boxed(lean_object* v_e_2767_, lean_object* v_a_2768_, lean_object* v_a_2769_, lean_object* v_a_2770_, lean_object* v_a_2771_, lean_object* v_a_2772_, lean_object* v_a_2773_, lean_object* v_a_2774_, lean_object* v_a_2775_, lean_object* v_a_2776_, lean_object* v_a_2777_, lean_object* v_a_2778_){
_start:
{
lean_object* v_res_2779_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVShiftLeft(v_e_2767_, v_a_2768_, v_a_2769_, v_a_2770_, v_a_2771_, v_a_2772_, v_a_2773_, v_a_2774_, v_a_2775_, v_a_2776_, v_a_2777_);
v_res_2779_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2779_, 0, _res.v0);
}
lean_dec(v_a_2777_);
lean_dec_ref(v_a_2776_);
lean_dec(v_a_2775_);
lean_dec_ref(v_a_2774_);
lean_dec(v_a_2773_);
lean_dec_ref(v_a_2772_);
lean_dec(v_a_2771_);
lean_dec_ref(v_a_2770_);
lean_dec(v_a_2769_);
lean_dec(v_a_2768_);
return v_res_2779_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVShiftLeft___regBuiltin_Lean_Meta_Grind_propagateBVShiftLeft_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_3514232501____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_2781_; lean_object* v___x_2782_; 
v___x_2781_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVShiftLeft___closed__1));
v___x_2782_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateBVShiftLeft___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(v___x_2781_, v___x_2782_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVShiftLeft___regBuiltin_Lean_Meta_Grind_propagateBVShiftLeft_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_3514232501____hygCtx___hyg_9____boxed(lean_object* v_a_2785_){
_start:
{
lean_object* v_res_2786_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVShiftLeft___regBuiltin_Lean_Meta_Grind_propagateBVShiftLeft_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_3514232501____hygCtx___hyg_9_();
v_res_2786_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2786_, 0, _res.v0);
}
return v_res_2786_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVUShiftRight___lam__0(lean_object* v_r_u2081_2787_, lean_object* v_r_u2082_2788_, lean_object* v___y_2789_, lean_object* v___y_2790_, lean_object* v___y_2791_, lean_object* v___y_2792_, lean_object* v___y_2793_, lean_object* v___y_2794_, lean_object* v___y_2795_, lean_object* v___y_2796_, lean_object* v___y_2797_, lean_object* v___y_2798_){
_start:
{
lean_object* v___y_2800_; uint8_t v___y_2801_; 
{
struct lean_results_1 _res = l_Lean_Meta_getBitVecValue_x3f(v_r_u2081_2787_, v___y_2795_, v___y_2796_, v___y_2797_, v___y_2798_);
v___y_2800_ = _res.v0;
v___y_2801_ = _res.v1;
}
if (v___y_2801_ == 0)
{
if (lean_obj_tag(v___y_2800_) == 1)
{
lean_object* v_val_2802_; lean_object* v_fst_2803_; lean_object* v_snd_2804_; lean_object* v___y_2805_; uint8_t v___y_2806_; 
v_val_2802_ = lean_ctor_get(v___y_2800_, 0);
lean_inc(v_val_2802_);
lean_dec_ref_known(v___y_2800_, 1);
v_fst_2803_ = lean_ctor_get(v_val_2802_, 0);
lean_inc(v_fst_2803_);
v_snd_2804_ = lean_ctor_get(v_val_2802_, 1);
lean_inc(v_snd_2804_);
lean_dec(v_val_2802_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v_r_u2082_2788_, v___y_2795_, v___y_2796_, v___y_2797_, v___y_2798_);
v___y_2805_ = _res.v0;
v___y_2806_ = _res.v1;
}
if (v___y_2806_ == 0)
{
if (lean_obj_tag(v___y_2805_) == 1)
{
lean_object* v_val_2807_; lean_object* v___x_2809_; uint8_t v_isShared_2810_; uint8_t v_isSharedCheck_2819_; 
v_val_2807_ = lean_ctor_get(v___y_2805_, 0);
v_isSharedCheck_2819_ = !lean_is_exclusive(v___y_2805_);
if (v_isSharedCheck_2819_ == 0)
{
v___x_2809_ = v___y_2805_;
v_isShared_2810_ = v_isSharedCheck_2819_;
goto v_resetjp_2808_;
}
else
{
lean_inc(v_val_2807_);
lean_dec(v___y_2805_);
v___x_2809_ = lean_box(0);
v_isShared_2810_ = v_isSharedCheck_2819_;
goto v_resetjp_2808_;
}
v_resetjp_2808_:
{
lean_object* v___x_2811_; lean_object* v___y_2812_; uint8_t v___y_2813_; 
v___x_2811_ = lean_nat_shiftr(v_snd_2804_, v_val_2807_);
lean_dec(v_val_2807_);
lean_dec(v_snd_2804_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg(v_fst_2803_, v___x_2811_, v___y_2793_, v___y_2794_, v___y_2795_, v___y_2796_, v___y_2797_, v___y_2798_);
v___y_2812_ = _res.v0;
v___y_2813_ = _res.v1;
}
if (v___y_2813_ == 0)
{
lean_object* v___x_2815_; 
if (v_isShared_2810_ == 0)
{
lean_ctor_set(v___x_2809_, 0, v___y_2812_);
v___x_2815_ = v___x_2809_;
goto v_reusejp_2814_;
}
else
{
lean_object* v_reuseFailAlloc_2817_; 
v_reuseFailAlloc_2817_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2817_, 0, v___y_2812_);
v___x_2815_ = v_reuseFailAlloc_2817_;
goto v_reusejp_2814_;
}
v_reusejp_2814_:
{
uint8_t v_tag_2816_; 
v_tag_2816_ = 0;
struct lean_results_1 _res = {v___x_2815_, v_tag_2816_};
return _res;
}
}
else
{
uint8_t v_tag_2818_; 
lean_del_object(v___x_2809_);
v_tag_2818_ = 1;
struct lean_results_1 _res = {v___y_2812_, v_tag_2818_};
return _res;
}
}
}
else
{
lean_object* v___x_2820_; uint8_t v_tag_2821_; 
lean_dec(v___y_2805_);
lean_dec(v_snd_2804_);
lean_dec(v_fst_2803_);
v___x_2820_ = lean_box(0);
v_tag_2821_ = 0;
struct lean_results_1 _res = {v___x_2820_, v_tag_2821_};
return _res;
}
}
else
{
uint8_t v_tag_2822_; 
lean_dec(v_snd_2804_);
lean_dec(v_fst_2803_);
v_tag_2822_ = 1;
struct lean_results_1 _res = {v___y_2805_, v_tag_2822_};
return _res;
}
}
else
{
lean_object* v___x_2823_; uint8_t v_tag_2824_; 
lean_dec(v___y_2800_);
v___x_2823_ = lean_box(0);
v_tag_2824_ = 0;
struct lean_results_1 _res = {v___x_2823_, v_tag_2824_};
return _res;
}
}
else
{
uint8_t v_tag_2825_; 
v_tag_2825_ = 1;
struct lean_results_1 _res = {v___y_2800_, v_tag_2825_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVUShiftRight___lam__0___boxed(lean_object* v_r_u2081_2826_, lean_object* v_r_u2082_2827_, lean_object* v___y_2828_, lean_object* v___y_2829_, lean_object* v___y_2830_, lean_object* v___y_2831_, lean_object* v___y_2832_, lean_object* v___y_2833_, lean_object* v___y_2834_, lean_object* v___y_2835_, lean_object* v___y_2836_, lean_object* v___y_2837_, lean_object* v___y_2838_){
_start:
{
lean_object* v_res_2839_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVUShiftRight___lam__0(v_r_u2081_2826_, v_r_u2082_2827_, v___y_2828_, v___y_2829_, v___y_2830_, v___y_2831_, v___y_2832_, v___y_2833_, v___y_2834_, v___y_2835_, v___y_2836_, v___y_2837_);
v_res_2839_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2839_, 0, _res.v0);
}
lean_dec(v___y_2837_);
lean_dec_ref(v___y_2836_);
lean_dec(v___y_2835_);
lean_dec_ref(v___y_2834_);
lean_dec(v___y_2833_);
lean_dec_ref(v___y_2832_);
lean_dec(v___y_2831_);
lean_dec_ref(v___y_2830_);
lean_dec(v___y_2829_);
lean_dec(v___y_2828_);
lean_dec_ref(v_r_u2082_2827_);
return v_res_2839_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVUShiftRight(lean_object* v_e_2845_, lean_object* v_a_2846_, lean_object* v_a_2847_, lean_object* v_a_2848_, lean_object* v_a_2849_, lean_object* v_a_2850_, lean_object* v_a_2851_, lean_object* v_a_2852_, lean_object* v_a_2853_, lean_object* v_a_2854_, lean_object* v_a_2855_){
_start:
{
lean_object* v___x_2857_; lean_object* v___x_2858_; uint8_t v___x_2859_; 
v___x_2857_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVUShiftRight___closed__1));
v___x_2858_ = lean_unsigned_to_nat(3u);
v___x_2859_ = l_Lean_Expr_isAppOfArity(v_e_2845_, v___x_2857_, v___x_2858_);
if (v___x_2859_ == 0)
{
lean_object* v___x_2860_; uint8_t v_tag_2861_; 
lean_dec_ref(v_e_2845_);
v___x_2860_ = lean_box(0);
v_tag_2861_ = 0;
struct lean_results_1 _res = {v___x_2860_, v_tag_2861_};
return _res;
}
else
{
lean_object* v___f_2862_; 
v___f_2862_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVUShiftRight___closed__2));
return l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binOp(v_e_2845_, v___f_2862_, v_a_2846_, v_a_2847_, v_a_2848_, v_a_2849_, v_a_2850_, v_a_2851_, v_a_2852_, v_a_2853_, v_a_2854_, v_a_2855_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVUShiftRight___boxed(lean_object* v_e_2865_, lean_object* v_a_2866_, lean_object* v_a_2867_, lean_object* v_a_2868_, lean_object* v_a_2869_, lean_object* v_a_2870_, lean_object* v_a_2871_, lean_object* v_a_2872_, lean_object* v_a_2873_, lean_object* v_a_2874_, lean_object* v_a_2875_, lean_object* v_a_2876_){
_start:
{
lean_object* v_res_2877_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVUShiftRight(v_e_2865_, v_a_2866_, v_a_2867_, v_a_2868_, v_a_2869_, v_a_2870_, v_a_2871_, v_a_2872_, v_a_2873_, v_a_2874_, v_a_2875_);
v_res_2877_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2877_, 0, _res.v0);
}
lean_dec(v_a_2875_);
lean_dec_ref(v_a_2874_);
lean_dec(v_a_2873_);
lean_dec_ref(v_a_2872_);
lean_dec(v_a_2871_);
lean_dec_ref(v_a_2870_);
lean_dec(v_a_2869_);
lean_dec_ref(v_a_2868_);
lean_dec(v_a_2867_);
lean_dec(v_a_2866_);
return v_res_2877_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVUShiftRight___regBuiltin_Lean_Meta_Grind_propagateBVUShiftRight_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1878785357____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_2879_; lean_object* v___x_2880_; 
v___x_2879_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVUShiftRight___closed__1));
v___x_2880_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateBVUShiftRight___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(v___x_2879_, v___x_2880_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVUShiftRight___regBuiltin_Lean_Meta_Grind_propagateBVUShiftRight_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1878785357____hygCtx___hyg_9____boxed(lean_object* v_a_2883_){
_start:
{
lean_object* v_res_2884_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVUShiftRight___regBuiltin_Lean_Meta_Grind_propagateBVUShiftRight_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1878785357____hygCtx___hyg_9_();
v_res_2884_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2884_, 0, _res.v0);
}
return v_res_2884_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVSShiftRight___lam__0(lean_object* v_r_u2081_2885_, lean_object* v_r_u2082_2886_, lean_object* v___y_2887_, lean_object* v___y_2888_, lean_object* v___y_2889_, lean_object* v___y_2890_, lean_object* v___y_2891_, lean_object* v___y_2892_, lean_object* v___y_2893_, lean_object* v___y_2894_, lean_object* v___y_2895_, lean_object* v___y_2896_){
_start:
{
lean_object* v___y_2898_; uint8_t v___y_2899_; 
{
struct lean_results_1 _res = l_Lean_Meta_getBitVecValue_x3f(v_r_u2081_2885_, v___y_2893_, v___y_2894_, v___y_2895_, v___y_2896_);
v___y_2898_ = _res.v0;
v___y_2899_ = _res.v1;
}
if (v___y_2899_ == 0)
{
if (lean_obj_tag(v___y_2898_) == 1)
{
lean_object* v_val_2900_; lean_object* v_fst_2901_; lean_object* v_snd_2902_; lean_object* v___y_2903_; uint8_t v___y_2904_; 
v_val_2900_ = lean_ctor_get(v___y_2898_, 0);
lean_inc(v_val_2900_);
lean_dec_ref_known(v___y_2898_, 1);
v_fst_2901_ = lean_ctor_get(v_val_2900_, 0);
lean_inc(v_fst_2901_);
v_snd_2902_ = lean_ctor_get(v_val_2900_, 1);
lean_inc(v_snd_2902_);
lean_dec(v_val_2900_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v_r_u2082_2886_, v___y_2893_, v___y_2894_, v___y_2895_, v___y_2896_);
v___y_2903_ = _res.v0;
v___y_2904_ = _res.v1;
}
if (v___y_2904_ == 0)
{
if (lean_obj_tag(v___y_2903_) == 1)
{
lean_object* v_val_2905_; lean_object* v___x_2907_; uint8_t v_isShared_2908_; uint8_t v_isSharedCheck_2917_; 
v_val_2905_ = lean_ctor_get(v___y_2903_, 0);
v_isSharedCheck_2917_ = !lean_is_exclusive(v___y_2903_);
if (v_isSharedCheck_2917_ == 0)
{
v___x_2907_ = v___y_2903_;
v_isShared_2908_ = v_isSharedCheck_2917_;
goto v_resetjp_2906_;
}
else
{
lean_inc(v_val_2905_);
lean_dec(v___y_2903_);
v___x_2907_ = lean_box(0);
v_isShared_2908_ = v_isSharedCheck_2917_;
goto v_resetjp_2906_;
}
v_resetjp_2906_:
{
lean_object* v___x_2909_; lean_object* v___y_2910_; uint8_t v___y_2911_; 
v___x_2909_ = l_BitVec_sshiftRight(v_fst_2901_, v_snd_2902_, v_val_2905_);
lean_dec(v_val_2905_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg(v_fst_2901_, v___x_2909_, v___y_2891_, v___y_2892_, v___y_2893_, v___y_2894_, v___y_2895_, v___y_2896_);
v___y_2910_ = _res.v0;
v___y_2911_ = _res.v1;
}
if (v___y_2911_ == 0)
{
lean_object* v___x_2913_; 
if (v_isShared_2908_ == 0)
{
lean_ctor_set(v___x_2907_, 0, v___y_2910_);
v___x_2913_ = v___x_2907_;
goto v_reusejp_2912_;
}
else
{
lean_object* v_reuseFailAlloc_2915_; 
v_reuseFailAlloc_2915_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2915_, 0, v___y_2910_);
v___x_2913_ = v_reuseFailAlloc_2915_;
goto v_reusejp_2912_;
}
v_reusejp_2912_:
{
uint8_t v_tag_2914_; 
v_tag_2914_ = 0;
struct lean_results_1 _res = {v___x_2913_, v_tag_2914_};
return _res;
}
}
else
{
uint8_t v_tag_2916_; 
lean_del_object(v___x_2907_);
v_tag_2916_ = 1;
struct lean_results_1 _res = {v___y_2910_, v_tag_2916_};
return _res;
}
}
}
else
{
lean_object* v___x_2918_; uint8_t v_tag_2919_; 
lean_dec(v___y_2903_);
lean_dec(v_snd_2902_);
lean_dec(v_fst_2901_);
v___x_2918_ = lean_box(0);
v_tag_2919_ = 0;
struct lean_results_1 _res = {v___x_2918_, v_tag_2919_};
return _res;
}
}
else
{
uint8_t v_tag_2920_; 
lean_dec(v_snd_2902_);
lean_dec(v_fst_2901_);
v_tag_2920_ = 1;
struct lean_results_1 _res = {v___y_2903_, v_tag_2920_};
return _res;
}
}
else
{
lean_object* v___x_2921_; uint8_t v_tag_2922_; 
lean_dec(v___y_2898_);
v___x_2921_ = lean_box(0);
v_tag_2922_ = 0;
struct lean_results_1 _res = {v___x_2921_, v_tag_2922_};
return _res;
}
}
else
{
uint8_t v_tag_2923_; 
v_tag_2923_ = 1;
struct lean_results_1 _res = {v___y_2898_, v_tag_2923_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVSShiftRight___lam__0___boxed(lean_object* v_r_u2081_2924_, lean_object* v_r_u2082_2925_, lean_object* v___y_2926_, lean_object* v___y_2927_, lean_object* v___y_2928_, lean_object* v___y_2929_, lean_object* v___y_2930_, lean_object* v___y_2931_, lean_object* v___y_2932_, lean_object* v___y_2933_, lean_object* v___y_2934_, lean_object* v___y_2935_, lean_object* v___y_2936_){
_start:
{
lean_object* v_res_2937_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVSShiftRight___lam__0(v_r_u2081_2924_, v_r_u2082_2925_, v___y_2926_, v___y_2927_, v___y_2928_, v___y_2929_, v___y_2930_, v___y_2931_, v___y_2932_, v___y_2933_, v___y_2934_, v___y_2935_);
v_res_2937_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2937_, 0, _res.v0);
}
lean_dec(v___y_2935_);
lean_dec_ref(v___y_2934_);
lean_dec(v___y_2933_);
lean_dec_ref(v___y_2932_);
lean_dec(v___y_2931_);
lean_dec_ref(v___y_2930_);
lean_dec(v___y_2929_);
lean_dec_ref(v___y_2928_);
lean_dec(v___y_2927_);
lean_dec(v___y_2926_);
lean_dec_ref(v_r_u2082_2925_);
return v_res_2937_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVSShiftRight(lean_object* v_e_2943_, lean_object* v_a_2944_, lean_object* v_a_2945_, lean_object* v_a_2946_, lean_object* v_a_2947_, lean_object* v_a_2948_, lean_object* v_a_2949_, lean_object* v_a_2950_, lean_object* v_a_2951_, lean_object* v_a_2952_, lean_object* v_a_2953_){
_start:
{
lean_object* v___x_2955_; lean_object* v___x_2956_; uint8_t v___x_2957_; 
v___x_2955_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVSShiftRight___closed__1));
v___x_2956_ = lean_unsigned_to_nat(3u);
v___x_2957_ = l_Lean_Expr_isAppOfArity(v_e_2943_, v___x_2955_, v___x_2956_);
if (v___x_2957_ == 0)
{
lean_object* v___x_2958_; uint8_t v_tag_2959_; 
lean_dec_ref(v_e_2943_);
v___x_2958_ = lean_box(0);
v_tag_2959_ = 0;
struct lean_results_1 _res = {v___x_2958_, v_tag_2959_};
return _res;
}
else
{
lean_object* v___f_2960_; 
v___f_2960_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVSShiftRight___closed__2));
return l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binOp(v_e_2943_, v___f_2960_, v_a_2944_, v_a_2945_, v_a_2946_, v_a_2947_, v_a_2948_, v_a_2949_, v_a_2950_, v_a_2951_, v_a_2952_, v_a_2953_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVSShiftRight___boxed(lean_object* v_e_2963_, lean_object* v_a_2964_, lean_object* v_a_2965_, lean_object* v_a_2966_, lean_object* v_a_2967_, lean_object* v_a_2968_, lean_object* v_a_2969_, lean_object* v_a_2970_, lean_object* v_a_2971_, lean_object* v_a_2972_, lean_object* v_a_2973_, lean_object* v_a_2974_){
_start:
{
lean_object* v_res_2975_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVSShiftRight(v_e_2963_, v_a_2964_, v_a_2965_, v_a_2966_, v_a_2967_, v_a_2968_, v_a_2969_, v_a_2970_, v_a_2971_, v_a_2972_, v_a_2973_);
v_res_2975_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2975_, 0, _res.v0);
}
lean_dec(v_a_2973_);
lean_dec_ref(v_a_2972_);
lean_dec(v_a_2971_);
lean_dec_ref(v_a_2970_);
lean_dec(v_a_2969_);
lean_dec_ref(v_a_2968_);
lean_dec(v_a_2967_);
lean_dec_ref(v_a_2966_);
lean_dec(v_a_2965_);
lean_dec(v_a_2964_);
return v_res_2975_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVSShiftRight___regBuiltin_Lean_Meta_Grind_propagateBVSShiftRight_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_3342532823____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_2977_; lean_object* v___x_2978_; 
v___x_2977_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVSShiftRight___closed__1));
v___x_2978_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateBVSShiftRight___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(v___x_2977_, v___x_2978_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVSShiftRight___regBuiltin_Lean_Meta_Grind_propagateBVSShiftRight_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_3342532823____hygCtx___hyg_9____boxed(lean_object* v_a_2981_){
_start:
{
lean_object* v_res_2982_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVSShiftRight___regBuiltin_Lean_Meta_Grind_propagateBVSShiftRight_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_3342532823____hygCtx___hyg_9_();
v_res_2982_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2982_, 0, _res.v0);
}
return v_res_2982_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVRotateLeft___lam__0(lean_object* v_r_u2081_2983_, lean_object* v_r_u2082_2984_, lean_object* v___y_2985_, lean_object* v___y_2986_, lean_object* v___y_2987_, lean_object* v___y_2988_, lean_object* v___y_2989_, lean_object* v___y_2990_, lean_object* v___y_2991_, lean_object* v___y_2992_, lean_object* v___y_2993_, lean_object* v___y_2994_){
_start:
{
lean_object* v___y_2996_; uint8_t v___y_2997_; 
{
struct lean_results_1 _res = l_Lean_Meta_getBitVecValue_x3f(v_r_u2081_2983_, v___y_2991_, v___y_2992_, v___y_2993_, v___y_2994_);
v___y_2996_ = _res.v0;
v___y_2997_ = _res.v1;
}
if (v___y_2997_ == 0)
{
if (lean_obj_tag(v___y_2996_) == 1)
{
lean_object* v_val_2998_; lean_object* v_fst_2999_; lean_object* v_snd_3000_; lean_object* v___y_3001_; uint8_t v___y_3002_; 
v_val_2998_ = lean_ctor_get(v___y_2996_, 0);
lean_inc(v_val_2998_);
lean_dec_ref_known(v___y_2996_, 1);
v_fst_2999_ = lean_ctor_get(v_val_2998_, 0);
lean_inc(v_fst_2999_);
v_snd_3000_ = lean_ctor_get(v_val_2998_, 1);
lean_inc(v_snd_3000_);
lean_dec(v_val_2998_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v_r_u2082_2984_, v___y_2991_, v___y_2992_, v___y_2993_, v___y_2994_);
v___y_3001_ = _res.v0;
v___y_3002_ = _res.v1;
}
if (v___y_3002_ == 0)
{
if (lean_obj_tag(v___y_3001_) == 1)
{
lean_object* v_val_3003_; lean_object* v___x_3005_; uint8_t v_isShared_3006_; uint8_t v_isSharedCheck_3015_; 
v_val_3003_ = lean_ctor_get(v___y_3001_, 0);
v_isSharedCheck_3015_ = !lean_is_exclusive(v___y_3001_);
if (v_isSharedCheck_3015_ == 0)
{
v___x_3005_ = v___y_3001_;
v_isShared_3006_ = v_isSharedCheck_3015_;
goto v_resetjp_3004_;
}
else
{
lean_inc(v_val_3003_);
lean_dec(v___y_3001_);
v___x_3005_ = lean_box(0);
v_isShared_3006_ = v_isSharedCheck_3015_;
goto v_resetjp_3004_;
}
v_resetjp_3004_:
{
lean_object* v___x_3007_; lean_object* v___y_3008_; uint8_t v___y_3009_; 
v___x_3007_ = l_BitVec_rotateLeft(v_fst_2999_, v_snd_3000_, v_val_3003_);
lean_dec(v_val_3003_);
lean_dec(v_snd_3000_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg(v_fst_2999_, v___x_3007_, v___y_2989_, v___y_2990_, v___y_2991_, v___y_2992_, v___y_2993_, v___y_2994_);
v___y_3008_ = _res.v0;
v___y_3009_ = _res.v1;
}
if (v___y_3009_ == 0)
{
lean_object* v___x_3011_; 
if (v_isShared_3006_ == 0)
{
lean_ctor_set(v___x_3005_, 0, v___y_3008_);
v___x_3011_ = v___x_3005_;
goto v_reusejp_3010_;
}
else
{
lean_object* v_reuseFailAlloc_3013_; 
v_reuseFailAlloc_3013_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3013_, 0, v___y_3008_);
v___x_3011_ = v_reuseFailAlloc_3013_;
goto v_reusejp_3010_;
}
v_reusejp_3010_:
{
uint8_t v_tag_3012_; 
v_tag_3012_ = 0;
struct lean_results_1 _res = {v___x_3011_, v_tag_3012_};
return _res;
}
}
else
{
uint8_t v_tag_3014_; 
lean_del_object(v___x_3005_);
v_tag_3014_ = 1;
struct lean_results_1 _res = {v___y_3008_, v_tag_3014_};
return _res;
}
}
}
else
{
lean_object* v___x_3016_; uint8_t v_tag_3017_; 
lean_dec(v___y_3001_);
lean_dec(v_snd_3000_);
lean_dec(v_fst_2999_);
v___x_3016_ = lean_box(0);
v_tag_3017_ = 0;
struct lean_results_1 _res = {v___x_3016_, v_tag_3017_};
return _res;
}
}
else
{
uint8_t v_tag_3018_; 
lean_dec(v_snd_3000_);
lean_dec(v_fst_2999_);
v_tag_3018_ = 1;
struct lean_results_1 _res = {v___y_3001_, v_tag_3018_};
return _res;
}
}
else
{
lean_object* v___x_3019_; uint8_t v_tag_3020_; 
lean_dec(v___y_2996_);
v___x_3019_ = lean_box(0);
v_tag_3020_ = 0;
struct lean_results_1 _res = {v___x_3019_, v_tag_3020_};
return _res;
}
}
else
{
uint8_t v_tag_3021_; 
v_tag_3021_ = 1;
struct lean_results_1 _res = {v___y_2996_, v_tag_3021_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVRotateLeft___lam__0___boxed(lean_object* v_r_u2081_3022_, lean_object* v_r_u2082_3023_, lean_object* v___y_3024_, lean_object* v___y_3025_, lean_object* v___y_3026_, lean_object* v___y_3027_, lean_object* v___y_3028_, lean_object* v___y_3029_, lean_object* v___y_3030_, lean_object* v___y_3031_, lean_object* v___y_3032_, lean_object* v___y_3033_, lean_object* v___y_3034_){
_start:
{
lean_object* v_res_3035_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVRotateLeft___lam__0(v_r_u2081_3022_, v_r_u2082_3023_, v___y_3024_, v___y_3025_, v___y_3026_, v___y_3027_, v___y_3028_, v___y_3029_, v___y_3030_, v___y_3031_, v___y_3032_, v___y_3033_);
v_res_3035_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3035_, 0, _res.v0);
}
lean_dec(v___y_3033_);
lean_dec_ref(v___y_3032_);
lean_dec(v___y_3031_);
lean_dec_ref(v___y_3030_);
lean_dec(v___y_3029_);
lean_dec_ref(v___y_3028_);
lean_dec(v___y_3027_);
lean_dec_ref(v___y_3026_);
lean_dec(v___y_3025_);
lean_dec(v___y_3024_);
lean_dec_ref(v_r_u2082_3023_);
return v_res_3035_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVRotateLeft(lean_object* v_e_3041_, lean_object* v_a_3042_, lean_object* v_a_3043_, lean_object* v_a_3044_, lean_object* v_a_3045_, lean_object* v_a_3046_, lean_object* v_a_3047_, lean_object* v_a_3048_, lean_object* v_a_3049_, lean_object* v_a_3050_, lean_object* v_a_3051_){
_start:
{
lean_object* v___x_3053_; lean_object* v___x_3054_; uint8_t v___x_3055_; 
v___x_3053_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVRotateLeft___closed__1));
v___x_3054_ = lean_unsigned_to_nat(3u);
v___x_3055_ = l_Lean_Expr_isAppOfArity(v_e_3041_, v___x_3053_, v___x_3054_);
if (v___x_3055_ == 0)
{
lean_object* v___x_3056_; uint8_t v_tag_3057_; 
lean_dec_ref(v_e_3041_);
v___x_3056_ = lean_box(0);
v_tag_3057_ = 0;
struct lean_results_1 _res = {v___x_3056_, v_tag_3057_};
return _res;
}
else
{
lean_object* v___f_3058_; 
v___f_3058_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVRotateLeft___closed__2));
return l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binOp(v_e_3041_, v___f_3058_, v_a_3042_, v_a_3043_, v_a_3044_, v_a_3045_, v_a_3046_, v_a_3047_, v_a_3048_, v_a_3049_, v_a_3050_, v_a_3051_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVRotateLeft___boxed(lean_object* v_e_3061_, lean_object* v_a_3062_, lean_object* v_a_3063_, lean_object* v_a_3064_, lean_object* v_a_3065_, lean_object* v_a_3066_, lean_object* v_a_3067_, lean_object* v_a_3068_, lean_object* v_a_3069_, lean_object* v_a_3070_, lean_object* v_a_3071_, lean_object* v_a_3072_){
_start:
{
lean_object* v_res_3073_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVRotateLeft(v_e_3061_, v_a_3062_, v_a_3063_, v_a_3064_, v_a_3065_, v_a_3066_, v_a_3067_, v_a_3068_, v_a_3069_, v_a_3070_, v_a_3071_);
v_res_3073_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3073_, 0, _res.v0);
}
lean_dec(v_a_3071_);
lean_dec_ref(v_a_3070_);
lean_dec(v_a_3069_);
lean_dec_ref(v_a_3068_);
lean_dec(v_a_3067_);
lean_dec_ref(v_a_3066_);
lean_dec(v_a_3065_);
lean_dec_ref(v_a_3064_);
lean_dec(v_a_3063_);
lean_dec(v_a_3062_);
return v_res_3073_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVRotateLeft___regBuiltin_Lean_Meta_Grind_propagateBVRotateLeft_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1541346404____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_3075_; lean_object* v___x_3076_; 
v___x_3075_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVRotateLeft___closed__1));
v___x_3076_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateBVRotateLeft___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(v___x_3075_, v___x_3076_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVRotateLeft___regBuiltin_Lean_Meta_Grind_propagateBVRotateLeft_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1541346404____hygCtx___hyg_9____boxed(lean_object* v_a_3079_){
_start:
{
lean_object* v_res_3080_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVRotateLeft___regBuiltin_Lean_Meta_Grind_propagateBVRotateLeft_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1541346404____hygCtx___hyg_9_();
v_res_3080_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3080_, 0, _res.v0);
}
return v_res_3080_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVRotateRight___lam__0(lean_object* v_r_u2081_3081_, lean_object* v_r_u2082_3082_, lean_object* v___y_3083_, lean_object* v___y_3084_, lean_object* v___y_3085_, lean_object* v___y_3086_, lean_object* v___y_3087_, lean_object* v___y_3088_, lean_object* v___y_3089_, lean_object* v___y_3090_, lean_object* v___y_3091_, lean_object* v___y_3092_){
_start:
{
lean_object* v___y_3094_; uint8_t v___y_3095_; 
{
struct lean_results_1 _res = l_Lean_Meta_getBitVecValue_x3f(v_r_u2081_3081_, v___y_3089_, v___y_3090_, v___y_3091_, v___y_3092_);
v___y_3094_ = _res.v0;
v___y_3095_ = _res.v1;
}
if (v___y_3095_ == 0)
{
if (lean_obj_tag(v___y_3094_) == 1)
{
lean_object* v_val_3096_; lean_object* v_fst_3097_; lean_object* v_snd_3098_; lean_object* v___y_3099_; uint8_t v___y_3100_; 
v_val_3096_ = lean_ctor_get(v___y_3094_, 0);
lean_inc(v_val_3096_);
lean_dec_ref_known(v___y_3094_, 1);
v_fst_3097_ = lean_ctor_get(v_val_3096_, 0);
lean_inc(v_fst_3097_);
v_snd_3098_ = lean_ctor_get(v_val_3096_, 1);
lean_inc(v_snd_3098_);
lean_dec(v_val_3096_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v_r_u2082_3082_, v___y_3089_, v___y_3090_, v___y_3091_, v___y_3092_);
v___y_3099_ = _res.v0;
v___y_3100_ = _res.v1;
}
if (v___y_3100_ == 0)
{
if (lean_obj_tag(v___y_3099_) == 1)
{
lean_object* v_val_3101_; lean_object* v___x_3103_; uint8_t v_isShared_3104_; uint8_t v_isSharedCheck_3113_; 
v_val_3101_ = lean_ctor_get(v___y_3099_, 0);
v_isSharedCheck_3113_ = !lean_is_exclusive(v___y_3099_);
if (v_isSharedCheck_3113_ == 0)
{
v___x_3103_ = v___y_3099_;
v_isShared_3104_ = v_isSharedCheck_3113_;
goto v_resetjp_3102_;
}
else
{
lean_inc(v_val_3101_);
lean_dec(v___y_3099_);
v___x_3103_ = lean_box(0);
v_isShared_3104_ = v_isSharedCheck_3113_;
goto v_resetjp_3102_;
}
v_resetjp_3102_:
{
lean_object* v___x_3105_; lean_object* v___y_3106_; uint8_t v___y_3107_; 
v___x_3105_ = l_BitVec_rotateRight(v_fst_3097_, v_snd_3098_, v_val_3101_);
lean_dec(v_val_3101_);
lean_dec(v_snd_3098_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg(v_fst_3097_, v___x_3105_, v___y_3087_, v___y_3088_, v___y_3089_, v___y_3090_, v___y_3091_, v___y_3092_);
v___y_3106_ = _res.v0;
v___y_3107_ = _res.v1;
}
if (v___y_3107_ == 0)
{
lean_object* v___x_3109_; 
if (v_isShared_3104_ == 0)
{
lean_ctor_set(v___x_3103_, 0, v___y_3106_);
v___x_3109_ = v___x_3103_;
goto v_reusejp_3108_;
}
else
{
lean_object* v_reuseFailAlloc_3111_; 
v_reuseFailAlloc_3111_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3111_, 0, v___y_3106_);
v___x_3109_ = v_reuseFailAlloc_3111_;
goto v_reusejp_3108_;
}
v_reusejp_3108_:
{
uint8_t v_tag_3110_; 
v_tag_3110_ = 0;
struct lean_results_1 _res = {v___x_3109_, v_tag_3110_};
return _res;
}
}
else
{
uint8_t v_tag_3112_; 
lean_del_object(v___x_3103_);
v_tag_3112_ = 1;
struct lean_results_1 _res = {v___y_3106_, v_tag_3112_};
return _res;
}
}
}
else
{
lean_object* v___x_3114_; uint8_t v_tag_3115_; 
lean_dec(v___y_3099_);
lean_dec(v_snd_3098_);
lean_dec(v_fst_3097_);
v___x_3114_ = lean_box(0);
v_tag_3115_ = 0;
struct lean_results_1 _res = {v___x_3114_, v_tag_3115_};
return _res;
}
}
else
{
uint8_t v_tag_3116_; 
lean_dec(v_snd_3098_);
lean_dec(v_fst_3097_);
v_tag_3116_ = 1;
struct lean_results_1 _res = {v___y_3099_, v_tag_3116_};
return _res;
}
}
else
{
lean_object* v___x_3117_; uint8_t v_tag_3118_; 
lean_dec(v___y_3094_);
v___x_3117_ = lean_box(0);
v_tag_3118_ = 0;
struct lean_results_1 _res = {v___x_3117_, v_tag_3118_};
return _res;
}
}
else
{
uint8_t v_tag_3119_; 
v_tag_3119_ = 1;
struct lean_results_1 _res = {v___y_3094_, v_tag_3119_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVRotateRight___lam__0___boxed(lean_object* v_r_u2081_3120_, lean_object* v_r_u2082_3121_, lean_object* v___y_3122_, lean_object* v___y_3123_, lean_object* v___y_3124_, lean_object* v___y_3125_, lean_object* v___y_3126_, lean_object* v___y_3127_, lean_object* v___y_3128_, lean_object* v___y_3129_, lean_object* v___y_3130_, lean_object* v___y_3131_, lean_object* v___y_3132_){
_start:
{
lean_object* v_res_3133_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVRotateRight___lam__0(v_r_u2081_3120_, v_r_u2082_3121_, v___y_3122_, v___y_3123_, v___y_3124_, v___y_3125_, v___y_3126_, v___y_3127_, v___y_3128_, v___y_3129_, v___y_3130_, v___y_3131_);
v_res_3133_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3133_, 0, _res.v0);
}
lean_dec(v___y_3131_);
lean_dec_ref(v___y_3130_);
lean_dec(v___y_3129_);
lean_dec_ref(v___y_3128_);
lean_dec(v___y_3127_);
lean_dec_ref(v___y_3126_);
lean_dec(v___y_3125_);
lean_dec_ref(v___y_3124_);
lean_dec(v___y_3123_);
lean_dec(v___y_3122_);
lean_dec_ref(v_r_u2082_3121_);
return v_res_3133_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVRotateRight(lean_object* v_e_3139_, lean_object* v_a_3140_, lean_object* v_a_3141_, lean_object* v_a_3142_, lean_object* v_a_3143_, lean_object* v_a_3144_, lean_object* v_a_3145_, lean_object* v_a_3146_, lean_object* v_a_3147_, lean_object* v_a_3148_, lean_object* v_a_3149_){
_start:
{
lean_object* v___x_3151_; lean_object* v___x_3152_; uint8_t v___x_3153_; 
v___x_3151_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVRotateRight___closed__1));
v___x_3152_ = lean_unsigned_to_nat(3u);
v___x_3153_ = l_Lean_Expr_isAppOfArity(v_e_3139_, v___x_3151_, v___x_3152_);
if (v___x_3153_ == 0)
{
lean_object* v___x_3154_; uint8_t v_tag_3155_; 
lean_dec_ref(v_e_3139_);
v___x_3154_ = lean_box(0);
v_tag_3155_ = 0;
struct lean_results_1 _res = {v___x_3154_, v_tag_3155_};
return _res;
}
else
{
lean_object* v___f_3156_; 
v___f_3156_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVRotateRight___closed__2));
return l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binOp(v_e_3139_, v___f_3156_, v_a_3140_, v_a_3141_, v_a_3142_, v_a_3143_, v_a_3144_, v_a_3145_, v_a_3146_, v_a_3147_, v_a_3148_, v_a_3149_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVRotateRight___boxed(lean_object* v_e_3159_, lean_object* v_a_3160_, lean_object* v_a_3161_, lean_object* v_a_3162_, lean_object* v_a_3163_, lean_object* v_a_3164_, lean_object* v_a_3165_, lean_object* v_a_3166_, lean_object* v_a_3167_, lean_object* v_a_3168_, lean_object* v_a_3169_, lean_object* v_a_3170_){
_start:
{
lean_object* v_res_3171_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVRotateRight(v_e_3159_, v_a_3160_, v_a_3161_, v_a_3162_, v_a_3163_, v_a_3164_, v_a_3165_, v_a_3166_, v_a_3167_, v_a_3168_, v_a_3169_);
v_res_3171_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3171_, 0, _res.v0);
}
lean_dec(v_a_3169_);
lean_dec_ref(v_a_3168_);
lean_dec(v_a_3167_);
lean_dec_ref(v_a_3166_);
lean_dec(v_a_3165_);
lean_dec_ref(v_a_3164_);
lean_dec(v_a_3163_);
lean_dec_ref(v_a_3162_);
lean_dec(v_a_3161_);
lean_dec(v_a_3160_);
return v_res_3171_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVRotateRight___regBuiltin_Lean_Meta_Grind_propagateBVRotateRight_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_2456321972____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_3173_; lean_object* v___x_3174_; 
v___x_3173_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVRotateRight___closed__1));
v___x_3174_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateBVRotateRight___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(v___x_3173_, v___x_3174_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVRotateRight___regBuiltin_Lean_Meta_Grind_propagateBVRotateRight_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_2456321972____hygCtx___hyg_9____boxed(lean_object* v_a_3177_){
_start:
{
lean_object* v_res_3178_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVRotateRight___regBuiltin_Lean_Meta_Grind_propagateBVRotateRight_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_2456321972____hygCtx___hyg_9_();
v_res_3178_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3178_, 0, _res.v0);
}
return v_res_3178_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_hShiftBV___lam__0(lean_object* v_op_3179_, uint8_t v_isLeftShift_3180_, uint8_t v___x_3181_, lean_object* v_r_u2081_3182_, lean_object* v_r_u2082_3183_, lean_object* v___y_3184_, lean_object* v___y_3185_, lean_object* v___y_3186_, lean_object* v___y_3187_, lean_object* v___y_3188_, lean_object* v___y_3189_, lean_object* v___y_3190_, lean_object* v___y_3191_, lean_object* v___y_3192_, lean_object* v___y_3193_){
_start:
{
lean_object* v___y_3195_; uint8_t v___y_3196_; 
{
struct lean_results_1 _res = l_Lean_Meta_getBitVecValue_x3f(v_r_u2081_3182_, v___y_3190_, v___y_3191_, v___y_3192_, v___y_3193_);
v___y_3195_ = _res.v0;
v___y_3196_ = _res.v1;
}
if (v___y_3196_ == 0)
{
if (lean_obj_tag(v___y_3195_) == 1)
{
lean_object* v_val_3197_; lean_object* v___x_3199_; uint8_t v_isShared_3200_; uint8_t v_isSharedCheck_3244_; 
v_val_3197_ = lean_ctor_get(v___y_3195_, 0);
v_isSharedCheck_3244_ = !lean_is_exclusive(v___y_3195_);
if (v_isSharedCheck_3244_ == 0)
{
v___x_3199_ = v___y_3195_;
v_isShared_3200_ = v_isSharedCheck_3244_;
goto v_resetjp_3198_;
}
else
{
lean_inc(v_val_3197_);
lean_dec(v___y_3195_);
v___x_3199_ = lean_box(0);
v_isShared_3200_ = v_isSharedCheck_3244_;
goto v_resetjp_3198_;
}
v_resetjp_3198_:
{
lean_object* v_fst_3201_; lean_object* v_snd_3202_; lean_object* v___y_3204_; lean_object* v___y_3205_; lean_object* v___y_3206_; lean_object* v___y_3207_; lean_object* v___y_3208_; lean_object* v___y_3209_; lean_object* v___y_3210_; lean_object* v_i_3220_; lean_object* v___y_3221_; lean_object* v___y_3222_; lean_object* v___y_3223_; lean_object* v___y_3224_; lean_object* v___y_3225_; lean_object* v___y_3226_; lean_object* v___y_3233_; uint8_t v___y_3234_; 
v_fst_3201_ = lean_ctor_get(v_val_3197_, 0);
lean_inc(v_fst_3201_);
v_snd_3202_ = lean_ctor_get(v_val_3197_, 1);
lean_inc(v_snd_3202_);
lean_dec(v_val_3197_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v_r_u2082_3183_, v___y_3190_, v___y_3191_, v___y_3192_, v___y_3193_);
v___y_3233_ = _res.v0;
v___y_3234_ = _res.v1;
}
if (v___y_3234_ == 0)
{
if (lean_obj_tag(v___y_3233_) == 1)
{
lean_object* v_val_3235_; 
lean_dec_ref(v_r_u2082_3183_);
v_val_3235_ = lean_ctor_get(v___y_3233_, 0);
lean_inc(v_val_3235_);
lean_dec_ref_known(v___y_3233_, 1);
v_i_3220_ = v_val_3235_;
v___y_3221_ = v___y_3188_;
v___y_3222_ = v___y_3189_;
v___y_3223_ = v___y_3190_;
v___y_3224_ = v___y_3191_;
v___y_3225_ = v___y_3192_;
v___y_3226_ = v___y_3193_;
goto v___jp_3219_;
}
else
{
lean_object* v___y_3236_; uint8_t v___y_3237_; 
lean_dec(v___y_3233_);
{
struct lean_results_1 _res = l_Lean_Meta_getBitVecValue_x3f(v_r_u2082_3183_, v___y_3190_, v___y_3191_, v___y_3192_, v___y_3193_);
v___y_3236_ = _res.v0;
v___y_3237_ = _res.v1;
}
if (v___y_3237_ == 0)
{
if (lean_obj_tag(v___y_3236_) == 1)
{
lean_object* v_val_3238_; lean_object* v_snd_3239_; 
v_val_3238_ = lean_ctor_get(v___y_3236_, 0);
lean_inc(v_val_3238_);
lean_dec_ref_known(v___y_3236_, 1);
v_snd_3239_ = lean_ctor_get(v_val_3238_, 1);
lean_inc(v_snd_3239_);
lean_dec(v_val_3238_);
v_i_3220_ = v_snd_3239_;
v___y_3221_ = v___y_3188_;
v___y_3222_ = v___y_3189_;
v___y_3223_ = v___y_3190_;
v___y_3224_ = v___y_3191_;
v___y_3225_ = v___y_3192_;
v___y_3226_ = v___y_3193_;
goto v___jp_3219_;
}
else
{
lean_object* v___x_3240_; uint8_t v_tag_3241_; 
lean_dec(v___y_3236_);
lean_dec(v_snd_3202_);
lean_dec(v_fst_3201_);
lean_del_object(v___x_3199_);
lean_dec_ref(v_op_3179_);
v___x_3240_ = lean_box(0);
v_tag_3241_ = 0;
struct lean_results_1 _res = {v___x_3240_, v_tag_3241_};
return _res;
}
}
else
{
uint8_t v_tag_3242_; 
lean_dec(v_snd_3202_);
lean_dec(v_fst_3201_);
lean_del_object(v___x_3199_);
lean_dec_ref(v_op_3179_);
v_tag_3242_ = 1;
struct lean_results_1 _res = {v___y_3236_, v_tag_3242_};
return _res;
}
}
}
else
{
uint8_t v_tag_3243_; 
lean_dec(v_snd_3202_);
lean_dec(v_fst_3201_);
lean_del_object(v___x_3199_);
lean_dec_ref(v_r_u2082_3183_);
lean_dec_ref(v_op_3179_);
v_tag_3243_ = 1;
struct lean_results_1 _res = {v___y_3233_, v_tag_3243_};
return _res;
}
v___jp_3203_:
{
lean_object* v___x_3211_; lean_object* v___y_3212_; uint8_t v___y_3213_; 
lean_inc(v_fst_3201_);
v___x_3211_ = lean_apply_3(v_op_3179_, v_fst_3201_, v_snd_3202_, v___y_3204_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg(v_fst_3201_, v___x_3211_, v___y_3205_, v___y_3206_, v___y_3207_, v___y_3208_, v___y_3209_, v___y_3210_);
v___y_3212_ = _res.v0;
v___y_3213_ = _res.v1;
}
if (v___y_3213_ == 0)
{
lean_object* v___x_3215_; 
if (v_isShared_3200_ == 0)
{
lean_ctor_set(v___x_3199_, 0, v___y_3212_);
v___x_3215_ = v___x_3199_;
goto v_reusejp_3214_;
}
else
{
lean_object* v_reuseFailAlloc_3217_; 
v_reuseFailAlloc_3217_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3217_, 0, v___y_3212_);
v___x_3215_ = v_reuseFailAlloc_3217_;
goto v_reusejp_3214_;
}
v_reusejp_3214_:
{
uint8_t v_tag_3216_; 
v_tag_3216_ = 0;
struct lean_results_1 _res = {v___x_3215_, v_tag_3216_};
return _res;
}
}
else
{
uint8_t v_tag_3218_; 
lean_del_object(v___x_3199_);
v_tag_3218_ = 1;
struct lean_results_1 _res = {v___y_3212_, v_tag_3218_};
return _res;
}
}
v___jp_3219_:
{
if (v_isLeftShift_3180_ == 0)
{
v___y_3204_ = v_i_3220_;
v___y_3205_ = v___y_3221_;
v___y_3206_ = v___y_3222_;
v___y_3207_ = v___y_3223_;
v___y_3208_ = v___y_3224_;
v___y_3209_ = v___y_3225_;
v___y_3210_ = v___y_3226_;
goto v___jp_3203_;
}
else
{
lean_object* v___y_3227_; uint8_t v___y_3228_; 
{
struct lean_results_1 _res = l_Lean_checkShiftLeft(v_snd_3202_, v_i_3220_, v___x_3181_, v___y_3225_, v___y_3226_);
v___y_3227_ = _res.v0;
v___y_3228_ = _res.v1;
}
if (v___y_3228_ == 0)
{
uint8_t v___x_3229_; 
v___x_3229_ = lean_unbox(v___y_3227_);
lean_dec(v___y_3227_);
if (v___x_3229_ == 0)
{
lean_object* v___x_3230_; uint8_t v_tag_3231_; 
lean_dec(v_i_3220_);
lean_dec(v_snd_3202_);
lean_dec(v_fst_3201_);
lean_del_object(v___x_3199_);
lean_dec_ref(v_op_3179_);
v___x_3230_ = lean_box(0);
v_tag_3231_ = 0;
struct lean_results_1 _res = {v___x_3230_, v_tag_3231_};
return _res;
}
else
{
v___y_3204_ = v_i_3220_;
v___y_3205_ = v___y_3221_;
v___y_3206_ = v___y_3222_;
v___y_3207_ = v___y_3223_;
v___y_3208_ = v___y_3224_;
v___y_3209_ = v___y_3225_;
v___y_3210_ = v___y_3226_;
goto v___jp_3203_;
}
}
else
{
uint8_t v_tag_3232_; 
lean_dec(v_i_3220_);
lean_dec(v_snd_3202_);
lean_dec(v_fst_3201_);
lean_del_object(v___x_3199_);
lean_dec_ref(v_op_3179_);
v_tag_3232_ = 1;
struct lean_results_1 _res = {v___y_3227_, v_tag_3232_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_3245_; uint8_t v_tag_3246_; 
lean_dec(v___y_3195_);
lean_dec_ref(v_r_u2082_3183_);
lean_dec_ref(v_op_3179_);
v___x_3245_ = lean_box(0);
v_tag_3246_ = 0;
struct lean_results_1 _res = {v___x_3245_, v_tag_3246_};
return _res;
}
}
else
{
uint8_t v_tag_3247_; 
lean_dec_ref(v_r_u2082_3183_);
lean_dec_ref(v_op_3179_);
v_tag_3247_ = 1;
struct lean_results_1 _res = {v___y_3195_, v_tag_3247_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_hShiftBV___lam__0___boxed(lean_object* v_op_3248_, lean_object* v_isLeftShift_3249_, lean_object* v___x_3250_, lean_object* v_r_u2081_3251_, lean_object* v_r_u2082_3252_, lean_object* v___y_3253_, lean_object* v___y_3254_, lean_object* v___y_3255_, lean_object* v___y_3256_, lean_object* v___y_3257_, lean_object* v___y_3258_, lean_object* v___y_3259_, lean_object* v___y_3260_, lean_object* v___y_3261_, lean_object* v___y_3262_, lean_object* v___y_3263_){
_start:
{
uint8_t v_isLeftShift_boxed_3264_; uint8_t v___x_8547__boxed_3265_; lean_object* v_res_3266_; 
v_isLeftShift_boxed_3264_ = lean_unbox(v_isLeftShift_3249_);
v___x_8547__boxed_3265_ = lean_unbox(v___x_3250_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_hShiftBV___lam__0(v_op_3248_, v_isLeftShift_boxed_3264_, v___x_8547__boxed_3265_, v_r_u2081_3251_, v_r_u2082_3252_, v___y_3253_, v___y_3254_, v___y_3255_, v___y_3256_, v___y_3257_, v___y_3258_, v___y_3259_, v___y_3260_, v___y_3261_, v___y_3262_);
v_res_3266_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3266_, 0, _res.v0);
}
lean_dec(v___y_3262_);
lean_dec_ref(v___y_3261_);
lean_dec(v___y_3260_);
lean_dec_ref(v___y_3259_);
lean_dec(v___y_3258_);
lean_dec_ref(v___y_3257_);
lean_dec(v___y_3256_);
lean_dec_ref(v___y_3255_);
lean_dec(v___y_3254_);
lean_dec(v___y_3253_);
return v_res_3266_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_hShiftBV(lean_object* v_declName_3267_, lean_object* v_op_3268_, lean_object* v_e_3269_, uint8_t v_isLeftShift_3270_, lean_object* v_a_3271_, lean_object* v_a_3272_, lean_object* v_a_3273_, lean_object* v_a_3274_, lean_object* v_a_3275_, lean_object* v_a_3276_, lean_object* v_a_3277_, lean_object* v_a_3278_, lean_object* v_a_3279_, lean_object* v_a_3280_){
_start:
{
lean_object* v___x_3282_; uint8_t v___x_3283_; 
v___x_3282_ = lean_unsigned_to_nat(6u);
v___x_3283_ = l_Lean_Expr_isAppOfArity(v_e_3269_, v_declName_3267_, v___x_3282_);
if (v___x_3283_ == 0)
{
lean_object* v___x_3284_; uint8_t v_tag_3285_; 
lean_dec_ref(v_e_3269_);
lean_dec_ref(v_op_3268_);
v___x_3284_ = lean_box(0);
v_tag_3285_ = 0;
struct lean_results_1 _res = {v___x_3284_, v_tag_3285_};
return _res;
}
else
{
lean_object* v___x_3286_; lean_object* v___x_3287_; lean_object* v___f_3288_; 
v___x_3286_ = lean_box(v_isLeftShift_3270_);
v___x_3287_ = lean_box(v___x_3283_);
v___f_3288_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_hShiftBV___lam__0___boxed), 16, 3);
lean_closure_set(v___f_3288_, 0, v_op_3268_);
lean_closure_set(v___f_3288_, 1, v___x_3286_);
lean_closure_set(v___f_3288_, 2, v___x_3287_);
return l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binOp(v_e_3269_, v___f_3288_, v_a_3271_, v_a_3272_, v_a_3273_, v_a_3274_, v_a_3275_, v_a_3276_, v_a_3277_, v_a_3278_, v_a_3279_, v_a_3280_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_hShiftBV___boxed(lean_object* v_declName_3291_, lean_object* v_op_3292_, lean_object* v_e_3293_, lean_object* v_isLeftShift_3294_, lean_object* v_a_3295_, lean_object* v_a_3296_, lean_object* v_a_3297_, lean_object* v_a_3298_, lean_object* v_a_3299_, lean_object* v_a_3300_, lean_object* v_a_3301_, lean_object* v_a_3302_, lean_object* v_a_3303_, lean_object* v_a_3304_, lean_object* v_a_3305_){
_start:
{
uint8_t v_isLeftShift_boxed_3306_; lean_object* v_res_3307_; 
v_isLeftShift_boxed_3306_ = lean_unbox(v_isLeftShift_3294_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_hShiftBV(v_declName_3291_, v_op_3292_, v_e_3293_, v_isLeftShift_boxed_3306_, v_a_3295_, v_a_3296_, v_a_3297_, v_a_3298_, v_a_3299_, v_a_3300_, v_a_3301_, v_a_3302_, v_a_3303_, v_a_3304_);
v_res_3307_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3307_, 0, _res.v0);
}
lean_dec(v_a_3304_);
lean_dec_ref(v_a_3303_);
lean_dec(v_a_3302_);
lean_dec_ref(v_a_3301_);
lean_dec(v_a_3300_);
lean_dec_ref(v_a_3299_);
lean_dec(v_a_3298_);
lean_dec_ref(v_a_3297_);
lean_dec(v_a_3296_);
lean_dec(v_a_3295_);
lean_dec(v_declName_3291_);
return v_res_3307_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVHShiftLeft___lam__0(uint8_t v___x_3308_, lean_object* v_r_u2081_3309_, lean_object* v_r_u2082_3310_, lean_object* v___y_3311_, lean_object* v___y_3312_, lean_object* v___y_3313_, lean_object* v___y_3314_, lean_object* v___y_3315_, lean_object* v___y_3316_, lean_object* v___y_3317_, lean_object* v___y_3318_, lean_object* v___y_3319_, lean_object* v___y_3320_){
_start:
{
lean_object* v___y_3322_; uint8_t v___y_3323_; 
{
struct lean_results_1 _res = l_Lean_Meta_getBitVecValue_x3f(v_r_u2081_3309_, v___y_3317_, v___y_3318_, v___y_3319_, v___y_3320_);
v___y_3322_ = _res.v0;
v___y_3323_ = _res.v1;
}
if (v___y_3323_ == 0)
{
if (lean_obj_tag(v___y_3322_) == 1)
{
lean_object* v_val_3324_; lean_object* v___x_3326_; uint8_t v_isShared_3327_; uint8_t v_isSharedCheck_3363_; 
v_val_3324_ = lean_ctor_get(v___y_3322_, 0);
v_isSharedCheck_3363_ = !lean_is_exclusive(v___y_3322_);
if (v_isSharedCheck_3363_ == 0)
{
v___x_3326_ = v___y_3322_;
v_isShared_3327_ = v_isSharedCheck_3363_;
goto v_resetjp_3325_;
}
else
{
lean_inc(v_val_3324_);
lean_dec(v___y_3322_);
v___x_3326_ = lean_box(0);
v_isShared_3327_ = v_isSharedCheck_3363_;
goto v_resetjp_3325_;
}
v_resetjp_3325_:
{
lean_object* v_fst_3328_; lean_object* v_snd_3329_; lean_object* v_i_3331_; lean_object* v___y_3332_; lean_object* v___y_3333_; lean_object* v___y_3334_; lean_object* v___y_3335_; lean_object* v___y_3336_; lean_object* v___y_3337_; lean_object* v___y_3352_; uint8_t v___y_3353_; 
v_fst_3328_ = lean_ctor_get(v_val_3324_, 0);
lean_inc(v_fst_3328_);
v_snd_3329_ = lean_ctor_get(v_val_3324_, 1);
lean_inc(v_snd_3329_);
lean_dec(v_val_3324_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v_r_u2082_3310_, v___y_3317_, v___y_3318_, v___y_3319_, v___y_3320_);
v___y_3352_ = _res.v0;
v___y_3353_ = _res.v1;
}
if (v___y_3353_ == 0)
{
if (lean_obj_tag(v___y_3352_) == 1)
{
lean_object* v_val_3354_; 
lean_dec_ref(v_r_u2082_3310_);
v_val_3354_ = lean_ctor_get(v___y_3352_, 0);
lean_inc(v_val_3354_);
lean_dec_ref_known(v___y_3352_, 1);
v_i_3331_ = v_val_3354_;
v___y_3332_ = v___y_3315_;
v___y_3333_ = v___y_3316_;
v___y_3334_ = v___y_3317_;
v___y_3335_ = v___y_3318_;
v___y_3336_ = v___y_3319_;
v___y_3337_ = v___y_3320_;
goto v___jp_3330_;
}
else
{
lean_object* v___y_3355_; uint8_t v___y_3356_; 
lean_dec(v___y_3352_);
{
struct lean_results_1 _res = l_Lean_Meta_getBitVecValue_x3f(v_r_u2082_3310_, v___y_3317_, v___y_3318_, v___y_3319_, v___y_3320_);
v___y_3355_ = _res.v0;
v___y_3356_ = _res.v1;
}
if (v___y_3356_ == 0)
{
if (lean_obj_tag(v___y_3355_) == 1)
{
lean_object* v_val_3357_; lean_object* v_snd_3358_; 
v_val_3357_ = lean_ctor_get(v___y_3355_, 0);
lean_inc(v_val_3357_);
lean_dec_ref_known(v___y_3355_, 1);
v_snd_3358_ = lean_ctor_get(v_val_3357_, 1);
lean_inc(v_snd_3358_);
lean_dec(v_val_3357_);
v_i_3331_ = v_snd_3358_;
v___y_3332_ = v___y_3315_;
v___y_3333_ = v___y_3316_;
v___y_3334_ = v___y_3317_;
v___y_3335_ = v___y_3318_;
v___y_3336_ = v___y_3319_;
v___y_3337_ = v___y_3320_;
goto v___jp_3330_;
}
else
{
lean_object* v___x_3359_; uint8_t v_tag_3360_; 
lean_dec(v___y_3355_);
lean_dec(v_snd_3329_);
lean_dec(v_fst_3328_);
lean_del_object(v___x_3326_);
v___x_3359_ = lean_box(0);
v_tag_3360_ = 0;
struct lean_results_1 _res = {v___x_3359_, v_tag_3360_};
return _res;
}
}
else
{
uint8_t v_tag_3361_; 
lean_dec(v_snd_3329_);
lean_dec(v_fst_3328_);
lean_del_object(v___x_3326_);
v_tag_3361_ = 1;
struct lean_results_1 _res = {v___y_3355_, v_tag_3361_};
return _res;
}
}
}
else
{
uint8_t v_tag_3362_; 
lean_dec(v_snd_3329_);
lean_dec(v_fst_3328_);
lean_del_object(v___x_3326_);
lean_dec_ref(v_r_u2082_3310_);
v_tag_3362_ = 1;
struct lean_results_1 _res = {v___y_3352_, v_tag_3362_};
return _res;
}
v___jp_3330_:
{
lean_object* v___y_3338_; uint8_t v___y_3339_; 
{
struct lean_results_1 _res = l_Lean_checkShiftLeft(v_snd_3329_, v_i_3331_, v___x_3308_, v___y_3336_, v___y_3337_);
v___y_3338_ = _res.v0;
v___y_3339_ = _res.v1;
}
if (v___y_3339_ == 0)
{
uint8_t v___x_3340_; 
v___x_3340_ = lean_unbox(v___y_3338_);
lean_dec(v___y_3338_);
if (v___x_3340_ == 0)
{
lean_object* v___x_3341_; uint8_t v_tag_3342_; 
lean_dec(v_i_3331_);
lean_dec(v_snd_3329_);
lean_dec(v_fst_3328_);
lean_del_object(v___x_3326_);
v___x_3341_ = lean_box(0);
v_tag_3342_ = 0;
struct lean_results_1 _res = {v___x_3341_, v_tag_3342_};
return _res;
}
else
{
lean_object* v___x_3343_; lean_object* v___y_3344_; uint8_t v___y_3345_; 
v___x_3343_ = l_BitVec_shiftLeft(v_fst_3328_, v_snd_3329_, v_i_3331_);
lean_dec(v_i_3331_);
lean_dec(v_snd_3329_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg(v_fst_3328_, v___x_3343_, v___y_3332_, v___y_3333_, v___y_3334_, v___y_3335_, v___y_3336_, v___y_3337_);
v___y_3344_ = _res.v0;
v___y_3345_ = _res.v1;
}
if (v___y_3345_ == 0)
{
lean_object* v___x_3347_; 
if (v_isShared_3327_ == 0)
{
lean_ctor_set(v___x_3326_, 0, v___y_3344_);
v___x_3347_ = v___x_3326_;
goto v_reusejp_3346_;
}
else
{
lean_object* v_reuseFailAlloc_3349_; 
v_reuseFailAlloc_3349_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3349_, 0, v___y_3344_);
v___x_3347_ = v_reuseFailAlloc_3349_;
goto v_reusejp_3346_;
}
v_reusejp_3346_:
{
uint8_t v_tag_3348_; 
v_tag_3348_ = 0;
struct lean_results_1 _res = {v___x_3347_, v_tag_3348_};
return _res;
}
}
else
{
uint8_t v_tag_3350_; 
lean_del_object(v___x_3326_);
v_tag_3350_ = 1;
struct lean_results_1 _res = {v___y_3344_, v_tag_3350_};
return _res;
}
}
}
else
{
uint8_t v_tag_3351_; 
lean_dec(v_i_3331_);
lean_dec(v_snd_3329_);
lean_dec(v_fst_3328_);
lean_del_object(v___x_3326_);
v_tag_3351_ = 1;
struct lean_results_1 _res = {v___y_3338_, v_tag_3351_};
return _res;
}
}
}
}
else
{
lean_object* v___x_3364_; uint8_t v_tag_3365_; 
lean_dec(v___y_3322_);
lean_dec_ref(v_r_u2082_3310_);
v___x_3364_ = lean_box(0);
v_tag_3365_ = 0;
struct lean_results_1 _res = {v___x_3364_, v_tag_3365_};
return _res;
}
}
else
{
uint8_t v_tag_3366_; 
lean_dec_ref(v_r_u2082_3310_);
v_tag_3366_ = 1;
struct lean_results_1 _res = {v___y_3322_, v_tag_3366_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVHShiftLeft___lam__0___boxed(lean_object* v___x_3367_, lean_object* v_r_u2081_3368_, lean_object* v_r_u2082_3369_, lean_object* v___y_3370_, lean_object* v___y_3371_, lean_object* v___y_3372_, lean_object* v___y_3373_, lean_object* v___y_3374_, lean_object* v___y_3375_, lean_object* v___y_3376_, lean_object* v___y_3377_, lean_object* v___y_3378_, lean_object* v___y_3379_, lean_object* v___y_3380_){
_start:
{
uint8_t v___x_202__boxed_3381_; lean_object* v_res_3382_; 
v___x_202__boxed_3381_ = lean_unbox(v___x_3367_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVHShiftLeft___lam__0(v___x_202__boxed_3381_, v_r_u2081_3368_, v_r_u2082_3369_, v___y_3370_, v___y_3371_, v___y_3372_, v___y_3373_, v___y_3374_, v___y_3375_, v___y_3376_, v___y_3377_, v___y_3378_, v___y_3379_);
v_res_3382_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3382_, 0, _res.v0);
}
lean_dec(v___y_3379_);
lean_dec_ref(v___y_3378_);
lean_dec(v___y_3377_);
lean_dec_ref(v___y_3376_);
lean_dec(v___y_3375_);
lean_dec_ref(v___y_3374_);
lean_dec(v___y_3373_);
lean_dec_ref(v___y_3372_);
lean_dec(v___y_3371_);
lean_dec(v___y_3370_);
return v_res_3382_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVHShiftLeft(lean_object* v_e_3388_, lean_object* v_a_3389_, lean_object* v_a_3390_, lean_object* v_a_3391_, lean_object* v_a_3392_, lean_object* v_a_3393_, lean_object* v_a_3394_, lean_object* v_a_3395_, lean_object* v_a_3396_, lean_object* v_a_3397_, lean_object* v_a_3398_){
_start:
{
lean_object* v___x_3400_; lean_object* v___x_3401_; uint8_t v___x_3402_; 
v___x_3400_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVHShiftLeft___closed__2));
v___x_3401_ = lean_unsigned_to_nat(6u);
v___x_3402_ = l_Lean_Expr_isAppOfArity(v_e_3388_, v___x_3400_, v___x_3401_);
if (v___x_3402_ == 0)
{
lean_object* v___x_3403_; uint8_t v_tag_3404_; 
lean_dec_ref(v_e_3388_);
v___x_3403_ = lean_box(0);
v_tag_3404_ = 0;
struct lean_results_1 _res = {v___x_3403_, v_tag_3404_};
return _res;
}
else
{
lean_object* v___x_3405_; lean_object* v___f_3406_; 
v___x_3405_ = lean_box(v___x_3402_);
v___f_3406_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateBVHShiftLeft___lam__0___boxed), 14, 1);
lean_closure_set(v___f_3406_, 0, v___x_3405_);
return l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binOp(v_e_3388_, v___f_3406_, v_a_3389_, v_a_3390_, v_a_3391_, v_a_3392_, v_a_3393_, v_a_3394_, v_a_3395_, v_a_3396_, v_a_3397_, v_a_3398_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVHShiftLeft___boxed(lean_object* v_e_3409_, lean_object* v_a_3410_, lean_object* v_a_3411_, lean_object* v_a_3412_, lean_object* v_a_3413_, lean_object* v_a_3414_, lean_object* v_a_3415_, lean_object* v_a_3416_, lean_object* v_a_3417_, lean_object* v_a_3418_, lean_object* v_a_3419_, lean_object* v_a_3420_){
_start:
{
lean_object* v_res_3421_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVHShiftLeft(v_e_3409_, v_a_3410_, v_a_3411_, v_a_3412_, v_a_3413_, v_a_3414_, v_a_3415_, v_a_3416_, v_a_3417_, v_a_3418_, v_a_3419_);
v_res_3421_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3421_, 0, _res.v0);
}
lean_dec(v_a_3419_);
lean_dec_ref(v_a_3418_);
lean_dec(v_a_3417_);
lean_dec_ref(v_a_3416_);
lean_dec(v_a_3415_);
lean_dec_ref(v_a_3414_);
lean_dec(v_a_3413_);
lean_dec_ref(v_a_3412_);
lean_dec(v_a_3411_);
lean_dec(v_a_3410_);
return v_res_3421_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVHShiftLeft___regBuiltin_Lean_Meta_Grind_propagateBVHShiftLeft_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_3470952822____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_3423_; lean_object* v___x_3424_; 
v___x_3423_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVHShiftLeft___closed__2));
v___x_3424_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateBVHShiftLeft___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(v___x_3423_, v___x_3424_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVHShiftLeft___regBuiltin_Lean_Meta_Grind_propagateBVHShiftLeft_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_3470952822____hygCtx___hyg_9____boxed(lean_object* v_a_3427_){
_start:
{
lean_object* v_res_3428_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVHShiftLeft___regBuiltin_Lean_Meta_Grind_propagateBVHShiftLeft_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_3470952822____hygCtx___hyg_9_();
v_res_3428_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3428_, 0, _res.v0);
}
return v_res_3428_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVHShiftRight___lam__0(lean_object* v_r_u2081_3429_, lean_object* v_r_u2082_3430_, lean_object* v___y_3431_, lean_object* v___y_3432_, lean_object* v___y_3433_, lean_object* v___y_3434_, lean_object* v___y_3435_, lean_object* v___y_3436_, lean_object* v___y_3437_, lean_object* v___y_3438_, lean_object* v___y_3439_, lean_object* v___y_3440_){
_start:
{
lean_object* v___y_3442_; uint8_t v___y_3443_; 
{
struct lean_results_1 _res = l_Lean_Meta_getBitVecValue_x3f(v_r_u2081_3429_, v___y_3437_, v___y_3438_, v___y_3439_, v___y_3440_);
v___y_3442_ = _res.v0;
v___y_3443_ = _res.v1;
}
if (v___y_3443_ == 0)
{
if (lean_obj_tag(v___y_3442_) == 1)
{
lean_object* v_val_3444_; lean_object* v___x_3446_; uint8_t v_isShared_3447_; uint8_t v_isSharedCheck_3477_; 
v_val_3444_ = lean_ctor_get(v___y_3442_, 0);
v_isSharedCheck_3477_ = !lean_is_exclusive(v___y_3442_);
if (v_isSharedCheck_3477_ == 0)
{
v___x_3446_ = v___y_3442_;
v_isShared_3447_ = v_isSharedCheck_3477_;
goto v_resetjp_3445_;
}
else
{
lean_inc(v_val_3444_);
lean_dec(v___y_3442_);
v___x_3446_ = lean_box(0);
v_isShared_3447_ = v_isSharedCheck_3477_;
goto v_resetjp_3445_;
}
v_resetjp_3445_:
{
lean_object* v_fst_3448_; lean_object* v_snd_3449_; lean_object* v_i_3451_; lean_object* v___y_3452_; lean_object* v___y_3453_; lean_object* v___y_3454_; lean_object* v___y_3455_; lean_object* v___y_3456_; lean_object* v___y_3457_; lean_object* v___y_3466_; uint8_t v___y_3467_; 
v_fst_3448_ = lean_ctor_get(v_val_3444_, 0);
lean_inc(v_fst_3448_);
v_snd_3449_ = lean_ctor_get(v_val_3444_, 1);
lean_inc(v_snd_3449_);
lean_dec(v_val_3444_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v_r_u2082_3430_, v___y_3437_, v___y_3438_, v___y_3439_, v___y_3440_);
v___y_3466_ = _res.v0;
v___y_3467_ = _res.v1;
}
if (v___y_3467_ == 0)
{
if (lean_obj_tag(v___y_3466_) == 1)
{
lean_object* v_val_3468_; 
lean_dec_ref(v_r_u2082_3430_);
v_val_3468_ = lean_ctor_get(v___y_3466_, 0);
lean_inc(v_val_3468_);
lean_dec_ref_known(v___y_3466_, 1);
v_i_3451_ = v_val_3468_;
v___y_3452_ = v___y_3435_;
v___y_3453_ = v___y_3436_;
v___y_3454_ = v___y_3437_;
v___y_3455_ = v___y_3438_;
v___y_3456_ = v___y_3439_;
v___y_3457_ = v___y_3440_;
goto v___jp_3450_;
}
else
{
lean_object* v___y_3469_; uint8_t v___y_3470_; 
lean_dec(v___y_3466_);
{
struct lean_results_1 _res = l_Lean_Meta_getBitVecValue_x3f(v_r_u2082_3430_, v___y_3437_, v___y_3438_, v___y_3439_, v___y_3440_);
v___y_3469_ = _res.v0;
v___y_3470_ = _res.v1;
}
if (v___y_3470_ == 0)
{
if (lean_obj_tag(v___y_3469_) == 1)
{
lean_object* v_val_3471_; lean_object* v_snd_3472_; 
v_val_3471_ = lean_ctor_get(v___y_3469_, 0);
lean_inc(v_val_3471_);
lean_dec_ref_known(v___y_3469_, 1);
v_snd_3472_ = lean_ctor_get(v_val_3471_, 1);
lean_inc(v_snd_3472_);
lean_dec(v_val_3471_);
v_i_3451_ = v_snd_3472_;
v___y_3452_ = v___y_3435_;
v___y_3453_ = v___y_3436_;
v___y_3454_ = v___y_3437_;
v___y_3455_ = v___y_3438_;
v___y_3456_ = v___y_3439_;
v___y_3457_ = v___y_3440_;
goto v___jp_3450_;
}
else
{
lean_object* v___x_3473_; uint8_t v_tag_3474_; 
lean_dec(v___y_3469_);
lean_dec(v_snd_3449_);
lean_dec(v_fst_3448_);
lean_del_object(v___x_3446_);
v___x_3473_ = lean_box(0);
v_tag_3474_ = 0;
struct lean_results_1 _res = {v___x_3473_, v_tag_3474_};
return _res;
}
}
else
{
uint8_t v_tag_3475_; 
lean_dec(v_snd_3449_);
lean_dec(v_fst_3448_);
lean_del_object(v___x_3446_);
v_tag_3475_ = 1;
struct lean_results_1 _res = {v___y_3469_, v_tag_3475_};
return _res;
}
}
}
else
{
uint8_t v_tag_3476_; 
lean_dec(v_snd_3449_);
lean_dec(v_fst_3448_);
lean_del_object(v___x_3446_);
lean_dec_ref(v_r_u2082_3430_);
v_tag_3476_ = 1;
struct lean_results_1 _res = {v___y_3466_, v_tag_3476_};
return _res;
}
v___jp_3450_:
{
lean_object* v___x_3458_; lean_object* v___y_3459_; uint8_t v___y_3460_; 
v___x_3458_ = lean_nat_shiftr(v_snd_3449_, v_i_3451_);
lean_dec(v_i_3451_);
lean_dec(v_snd_3449_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBVLit___redArg(v_fst_3448_, v___x_3458_, v___y_3452_, v___y_3453_, v___y_3454_, v___y_3455_, v___y_3456_, v___y_3457_);
v___y_3459_ = _res.v0;
v___y_3460_ = _res.v1;
}
if (v___y_3460_ == 0)
{
lean_object* v___x_3462_; 
if (v_isShared_3447_ == 0)
{
lean_ctor_set(v___x_3446_, 0, v___y_3459_);
v___x_3462_ = v___x_3446_;
goto v_reusejp_3461_;
}
else
{
lean_object* v_reuseFailAlloc_3464_; 
v_reuseFailAlloc_3464_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3464_, 0, v___y_3459_);
v___x_3462_ = v_reuseFailAlloc_3464_;
goto v_reusejp_3461_;
}
v_reusejp_3461_:
{
uint8_t v_tag_3463_; 
v_tag_3463_ = 0;
struct lean_results_1 _res = {v___x_3462_, v_tag_3463_};
return _res;
}
}
else
{
uint8_t v_tag_3465_; 
lean_del_object(v___x_3446_);
v_tag_3465_ = 1;
struct lean_results_1 _res = {v___y_3459_, v_tag_3465_};
return _res;
}
}
}
}
else
{
lean_object* v___x_3478_; uint8_t v_tag_3479_; 
lean_dec(v___y_3442_);
lean_dec_ref(v_r_u2082_3430_);
v___x_3478_ = lean_box(0);
v_tag_3479_ = 0;
struct lean_results_1 _res = {v___x_3478_, v_tag_3479_};
return _res;
}
}
else
{
uint8_t v_tag_3480_; 
lean_dec_ref(v_r_u2082_3430_);
v_tag_3480_ = 1;
struct lean_results_1 _res = {v___y_3442_, v_tag_3480_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVHShiftRight___lam__0___boxed(lean_object* v_r_u2081_3481_, lean_object* v_r_u2082_3482_, lean_object* v___y_3483_, lean_object* v___y_3484_, lean_object* v___y_3485_, lean_object* v___y_3486_, lean_object* v___y_3487_, lean_object* v___y_3488_, lean_object* v___y_3489_, lean_object* v___y_3490_, lean_object* v___y_3491_, lean_object* v___y_3492_, lean_object* v___y_3493_){
_start:
{
lean_object* v_res_3494_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVHShiftRight___lam__0(v_r_u2081_3481_, v_r_u2082_3482_, v___y_3483_, v___y_3484_, v___y_3485_, v___y_3486_, v___y_3487_, v___y_3488_, v___y_3489_, v___y_3490_, v___y_3491_, v___y_3492_);
v_res_3494_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3494_, 0, _res.v0);
}
lean_dec(v___y_3492_);
lean_dec_ref(v___y_3491_);
lean_dec(v___y_3490_);
lean_dec_ref(v___y_3489_);
lean_dec(v___y_3488_);
lean_dec_ref(v___y_3487_);
lean_dec(v___y_3486_);
lean_dec_ref(v___y_3485_);
lean_dec(v___y_3484_);
lean_dec(v___y_3483_);
return v_res_3494_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVHShiftRight(lean_object* v_e_3501_, lean_object* v_a_3502_, lean_object* v_a_3503_, lean_object* v_a_3504_, lean_object* v_a_3505_, lean_object* v_a_3506_, lean_object* v_a_3507_, lean_object* v_a_3508_, lean_object* v_a_3509_, lean_object* v_a_3510_, lean_object* v_a_3511_){
_start:
{
lean_object* v___x_3513_; lean_object* v___x_3514_; uint8_t v___x_3515_; 
v___x_3513_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVHShiftRight___closed__2));
v___x_3514_ = lean_unsigned_to_nat(6u);
v___x_3515_ = l_Lean_Expr_isAppOfArity(v_e_3501_, v___x_3513_, v___x_3514_);
if (v___x_3515_ == 0)
{
lean_object* v___x_3516_; uint8_t v_tag_3517_; 
lean_dec_ref(v_e_3501_);
v___x_3516_ = lean_box(0);
v_tag_3517_ = 0;
struct lean_results_1 _res = {v___x_3516_, v_tag_3517_};
return _res;
}
else
{
lean_object* v___f_3518_; 
v___f_3518_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVHShiftRight___closed__3));
return l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binOp(v_e_3501_, v___f_3518_, v_a_3502_, v_a_3503_, v_a_3504_, v_a_3505_, v_a_3506_, v_a_3507_, v_a_3508_, v_a_3509_, v_a_3510_, v_a_3511_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVHShiftRight___boxed(lean_object* v_e_3521_, lean_object* v_a_3522_, lean_object* v_a_3523_, lean_object* v_a_3524_, lean_object* v_a_3525_, lean_object* v_a_3526_, lean_object* v_a_3527_, lean_object* v_a_3528_, lean_object* v_a_3529_, lean_object* v_a_3530_, lean_object* v_a_3531_, lean_object* v_a_3532_){
_start:
{
lean_object* v_res_3533_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVHShiftRight(v_e_3521_, v_a_3522_, v_a_3523_, v_a_3524_, v_a_3525_, v_a_3526_, v_a_3527_, v_a_3528_, v_a_3529_, v_a_3530_, v_a_3531_);
v_res_3533_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3533_, 0, _res.v0);
}
lean_dec(v_a_3531_);
lean_dec_ref(v_a_3530_);
lean_dec(v_a_3529_);
lean_dec_ref(v_a_3528_);
lean_dec(v_a_3527_);
lean_dec_ref(v_a_3526_);
lean_dec(v_a_3525_);
lean_dec_ref(v_a_3524_);
lean_dec(v_a_3523_);
lean_dec(v_a_3522_);
return v_res_3533_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVHShiftRight___regBuiltin_Lean_Meta_Grind_propagateBVHShiftRight_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1131064821____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_3535_; lean_object* v___x_3536_; 
v___x_3535_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVHShiftRight___closed__2));
v___x_3536_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateBVHShiftRight___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(v___x_3535_, v___x_3536_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVHShiftRight___regBuiltin_Lean_Meta_Grind_propagateBVHShiftRight_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1131064821____hygCtx___hyg_9____boxed(lean_object* v_a_3539_){
_start:
{
lean_object* v_res_3540_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVHShiftRight___regBuiltin_Lean_Meta_Grind_propagateBVHShiftRight_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1131064821____hygCtx___hyg_9_();
v_res_3540_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3540_, 0, _res.v0);
}
return v_res_3540_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVGetLsbD___lam__0(lean_object* v_r_u2081_3541_, lean_object* v_r_u2082_3542_, lean_object* v___y_3543_, lean_object* v___y_3544_, lean_object* v___y_3545_, lean_object* v___y_3546_, lean_object* v___y_3547_, lean_object* v___y_3548_, lean_object* v___y_3549_, lean_object* v___y_3550_, lean_object* v___y_3551_, lean_object* v___y_3552_){
_start:
{
lean_object* v___y_3554_; uint8_t v___y_3555_; 
{
struct lean_results_1 _res = l_Lean_Meta_getBitVecValue_x3f(v_r_u2081_3541_, v___y_3549_, v___y_3550_, v___y_3551_, v___y_3552_);
v___y_3554_ = _res.v0;
v___y_3555_ = _res.v1;
}
if (v___y_3555_ == 0)
{
if (lean_obj_tag(v___y_3554_) == 1)
{
lean_object* v_val_3556_; lean_object* v_snd_3557_; lean_object* v___y_3558_; uint8_t v___y_3559_; 
v_val_3556_ = lean_ctor_get(v___y_3554_, 0);
lean_inc(v_val_3556_);
lean_dec_ref_known(v___y_3554_, 1);
v_snd_3557_ = lean_ctor_get(v_val_3556_, 1);
lean_inc(v_snd_3557_);
lean_dec(v_val_3556_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v_r_u2082_3542_, v___y_3549_, v___y_3550_, v___y_3551_, v___y_3552_);
v___y_3558_ = _res.v0;
v___y_3559_ = _res.v1;
}
if (v___y_3559_ == 0)
{
if (lean_obj_tag(v___y_3558_) == 1)
{
lean_object* v_val_3560_; lean_object* v___x_3562_; uint8_t v_isShared_3563_; uint8_t v_isSharedCheck_3572_; 
v_val_3560_ = lean_ctor_get(v___y_3558_, 0);
v_isSharedCheck_3572_ = !lean_is_exclusive(v___y_3558_);
if (v_isSharedCheck_3572_ == 0)
{
v___x_3562_ = v___y_3558_;
v_isShared_3563_ = v_isSharedCheck_3572_;
goto v_resetjp_3561_;
}
else
{
lean_inc(v_val_3560_);
lean_dec(v___y_3558_);
v___x_3562_ = lean_box(0);
v_isShared_3563_ = v_isSharedCheck_3572_;
goto v_resetjp_3561_;
}
v_resetjp_3561_:
{
uint8_t v___x_3564_; lean_object* v___y_3565_; uint8_t v___y_3566_; 
v___x_3564_ = l_Nat_testBit(v_snd_3557_, v_val_3560_);
lean_dec(v_val_3560_);
lean_dec(v_snd_3557_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg(v___x_3564_, v___y_3547_, v___y_3548_, v___y_3549_, v___y_3550_, v___y_3551_, v___y_3552_);
v___y_3565_ = _res.v0;
v___y_3566_ = _res.v1;
}
if (v___y_3566_ == 0)
{
lean_object* v___x_3568_; 
if (v_isShared_3563_ == 0)
{
lean_ctor_set(v___x_3562_, 0, v___y_3565_);
v___x_3568_ = v___x_3562_;
goto v_reusejp_3567_;
}
else
{
lean_object* v_reuseFailAlloc_3570_; 
v_reuseFailAlloc_3570_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3570_, 0, v___y_3565_);
v___x_3568_ = v_reuseFailAlloc_3570_;
goto v_reusejp_3567_;
}
v_reusejp_3567_:
{
uint8_t v_tag_3569_; 
v_tag_3569_ = 0;
struct lean_results_1 _res = {v___x_3568_, v_tag_3569_};
return _res;
}
}
else
{
uint8_t v_tag_3571_; 
lean_del_object(v___x_3562_);
v_tag_3571_ = 1;
struct lean_results_1 _res = {v___y_3565_, v_tag_3571_};
return _res;
}
}
}
else
{
lean_object* v___x_3573_; uint8_t v_tag_3574_; 
lean_dec(v___y_3558_);
lean_dec(v_snd_3557_);
v___x_3573_ = lean_box(0);
v_tag_3574_ = 0;
struct lean_results_1 _res = {v___x_3573_, v_tag_3574_};
return _res;
}
}
else
{
uint8_t v_tag_3575_; 
lean_dec(v_snd_3557_);
v_tag_3575_ = 1;
struct lean_results_1 _res = {v___y_3558_, v_tag_3575_};
return _res;
}
}
else
{
lean_object* v___x_3576_; uint8_t v_tag_3577_; 
lean_dec(v___y_3554_);
v___x_3576_ = lean_box(0);
v_tag_3577_ = 0;
struct lean_results_1 _res = {v___x_3576_, v_tag_3577_};
return _res;
}
}
else
{
uint8_t v_tag_3578_; 
v_tag_3578_ = 1;
struct lean_results_1 _res = {v___y_3554_, v_tag_3578_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVGetLsbD___lam__0___boxed(lean_object* v_r_u2081_3579_, lean_object* v_r_u2082_3580_, lean_object* v___y_3581_, lean_object* v___y_3582_, lean_object* v___y_3583_, lean_object* v___y_3584_, lean_object* v___y_3585_, lean_object* v___y_3586_, lean_object* v___y_3587_, lean_object* v___y_3588_, lean_object* v___y_3589_, lean_object* v___y_3590_, lean_object* v___y_3591_){
_start:
{
lean_object* v_res_3592_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVGetLsbD___lam__0(v_r_u2081_3579_, v_r_u2082_3580_, v___y_3581_, v___y_3582_, v___y_3583_, v___y_3584_, v___y_3585_, v___y_3586_, v___y_3587_, v___y_3588_, v___y_3589_, v___y_3590_);
v_res_3592_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3592_, 0, _res.v0);
}
lean_dec(v___y_3590_);
lean_dec_ref(v___y_3589_);
lean_dec(v___y_3588_);
lean_dec_ref(v___y_3587_);
lean_dec(v___y_3586_);
lean_dec_ref(v___y_3585_);
lean_dec(v___y_3584_);
lean_dec_ref(v___y_3583_);
lean_dec(v___y_3582_);
lean_dec(v___y_3581_);
lean_dec_ref(v_r_u2082_3580_);
return v_res_3592_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVGetLsbD(lean_object* v_e_3598_, lean_object* v_a_3599_, lean_object* v_a_3600_, lean_object* v_a_3601_, lean_object* v_a_3602_, lean_object* v_a_3603_, lean_object* v_a_3604_, lean_object* v_a_3605_, lean_object* v_a_3606_, lean_object* v_a_3607_, lean_object* v_a_3608_){
_start:
{
lean_object* v___x_3610_; lean_object* v___x_3611_; uint8_t v___x_3612_; 
v___x_3610_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVGetLsbD___closed__1));
v___x_3611_ = lean_unsigned_to_nat(3u);
v___x_3612_ = l_Lean_Expr_isAppOfArity(v_e_3598_, v___x_3610_, v___x_3611_);
if (v___x_3612_ == 0)
{
lean_object* v___x_3613_; uint8_t v_tag_3614_; 
lean_dec_ref(v_e_3598_);
v___x_3613_ = lean_box(0);
v_tag_3614_ = 0;
struct lean_results_1 _res = {v___x_3613_, v_tag_3614_};
return _res;
}
else
{
lean_object* v___f_3615_; 
v___f_3615_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVGetLsbD___closed__2));
return l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binOp(v_e_3598_, v___f_3615_, v_a_3599_, v_a_3600_, v_a_3601_, v_a_3602_, v_a_3603_, v_a_3604_, v_a_3605_, v_a_3606_, v_a_3607_, v_a_3608_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVGetLsbD___boxed(lean_object* v_e_3618_, lean_object* v_a_3619_, lean_object* v_a_3620_, lean_object* v_a_3621_, lean_object* v_a_3622_, lean_object* v_a_3623_, lean_object* v_a_3624_, lean_object* v_a_3625_, lean_object* v_a_3626_, lean_object* v_a_3627_, lean_object* v_a_3628_, lean_object* v_a_3629_){
_start:
{
lean_object* v_res_3630_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVGetLsbD(v_e_3618_, v_a_3619_, v_a_3620_, v_a_3621_, v_a_3622_, v_a_3623_, v_a_3624_, v_a_3625_, v_a_3626_, v_a_3627_, v_a_3628_);
v_res_3630_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3630_, 0, _res.v0);
}
lean_dec(v_a_3628_);
lean_dec_ref(v_a_3627_);
lean_dec(v_a_3626_);
lean_dec_ref(v_a_3625_);
lean_dec(v_a_3624_);
lean_dec_ref(v_a_3623_);
lean_dec(v_a_3622_);
lean_dec_ref(v_a_3621_);
lean_dec(v_a_3620_);
lean_dec(v_a_3619_);
return v_res_3630_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVGetLsbD___regBuiltin_Lean_Meta_Grind_propagateBVGetLsbD_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1075602488____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_3632_; lean_object* v___x_3633_; 
v___x_3632_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVGetLsbD___closed__1));
v___x_3633_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateBVGetLsbD___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(v___x_3632_, v___x_3633_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVGetLsbD___regBuiltin_Lean_Meta_Grind_propagateBVGetLsbD_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1075602488____hygCtx___hyg_9____boxed(lean_object* v_a_3636_){
_start:
{
lean_object* v_res_3637_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVGetLsbD___regBuiltin_Lean_Meta_Grind_propagateBVGetLsbD_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1075602488____hygCtx___hyg_9_();
v_res_3637_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3637_, 0, _res.v0);
}
return v_res_3637_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVGetMsbD___lam__0(lean_object* v_r_u2081_3638_, lean_object* v_r_u2082_3639_, lean_object* v___y_3640_, lean_object* v___y_3641_, lean_object* v___y_3642_, lean_object* v___y_3643_, lean_object* v___y_3644_, lean_object* v___y_3645_, lean_object* v___y_3646_, lean_object* v___y_3647_, lean_object* v___y_3648_, lean_object* v___y_3649_){
_start:
{
lean_object* v___y_3651_; uint8_t v___y_3652_; 
{
struct lean_results_1 _res = l_Lean_Meta_getBitVecValue_x3f(v_r_u2081_3638_, v___y_3646_, v___y_3647_, v___y_3648_, v___y_3649_);
v___y_3651_ = _res.v0;
v___y_3652_ = _res.v1;
}
if (v___y_3652_ == 0)
{
if (lean_obj_tag(v___y_3651_) == 1)
{
lean_object* v_val_3653_; lean_object* v___x_3655_; uint8_t v_isShared_3656_; uint8_t v_isSharedCheck_3679_; 
v_val_3653_ = lean_ctor_get(v___y_3651_, 0);
v_isSharedCheck_3679_ = !lean_is_exclusive(v___y_3651_);
if (v_isSharedCheck_3679_ == 0)
{
v___x_3655_ = v___y_3651_;
v_isShared_3656_ = v_isSharedCheck_3679_;
goto v_resetjp_3654_;
}
else
{
lean_inc(v_val_3653_);
lean_dec(v___y_3651_);
v___x_3655_ = lean_box(0);
v_isShared_3656_ = v_isSharedCheck_3679_;
goto v_resetjp_3654_;
}
v_resetjp_3654_:
{
lean_object* v_fst_3657_; lean_object* v_snd_3658_; lean_object* v___y_3659_; uint8_t v___y_3660_; 
v_fst_3657_ = lean_ctor_get(v_val_3653_, 0);
lean_inc(v_fst_3657_);
v_snd_3658_ = lean_ctor_get(v_val_3653_, 1);
lean_inc(v_snd_3658_);
lean_dec(v_val_3653_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v_r_u2082_3639_, v___y_3646_, v___y_3647_, v___y_3648_, v___y_3649_);
v___y_3659_ = _res.v0;
v___y_3660_ = _res.v1;
}
if (v___y_3660_ == 0)
{
uint8_t v___y_3662_; 
if (lean_obj_tag(v___y_3659_) == 1)
{
lean_object* v_val_3670_; uint8_t v___x_3671_; 
v_val_3670_ = lean_ctor_get(v___y_3659_, 0);
lean_inc(v_val_3670_);
lean_dec_ref_known(v___y_3659_, 1);
v___x_3671_ = lean_nat_dec_lt(v_val_3670_, v_fst_3657_);
if (v___x_3671_ == 0)
{
lean_dec(v_val_3670_);
lean_dec(v_snd_3658_);
lean_dec(v_fst_3657_);
v___y_3662_ = v___x_3671_;
goto v___jp_3661_;
}
else
{
lean_object* v___x_3672_; lean_object* v___x_3673_; lean_object* v___x_3674_; uint8_t v___x_3675_; 
v___x_3672_ = lean_unsigned_to_nat(1u);
v___x_3673_ = lean_nat_sub(v_fst_3657_, v___x_3672_);
lean_dec(v_fst_3657_);
v___x_3674_ = lean_nat_sub(v___x_3673_, v_val_3670_);
lean_dec(v_val_3670_);
lean_dec(v___x_3673_);
v___x_3675_ = l_Nat_testBit(v_snd_3658_, v___x_3674_);
lean_dec(v___x_3674_);
lean_dec(v_snd_3658_);
v___y_3662_ = v___x_3675_;
goto v___jp_3661_;
}
}
else
{
lean_object* v___x_3676_; uint8_t v_tag_3677_; 
lean_dec(v___y_3659_);
lean_dec(v_snd_3658_);
lean_dec(v_fst_3657_);
lean_del_object(v___x_3655_);
v___x_3676_ = lean_box(0);
v_tag_3677_ = 0;
struct lean_results_1 _res = {v___x_3676_, v_tag_3677_};
return _res;
}
v___jp_3661_:
{
lean_object* v___y_3663_; uint8_t v___y_3664_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg(v___y_3662_, v___y_3644_, v___y_3645_, v___y_3646_, v___y_3647_, v___y_3648_, v___y_3649_);
v___y_3663_ = _res.v0;
v___y_3664_ = _res.v1;
}
if (v___y_3664_ == 0)
{
lean_object* v___x_3666_; 
if (v_isShared_3656_ == 0)
{
lean_ctor_set(v___x_3655_, 0, v___y_3663_);
v___x_3666_ = v___x_3655_;
goto v_reusejp_3665_;
}
else
{
lean_object* v_reuseFailAlloc_3668_; 
v_reuseFailAlloc_3668_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3668_, 0, v___y_3663_);
v___x_3666_ = v_reuseFailAlloc_3668_;
goto v_reusejp_3665_;
}
v_reusejp_3665_:
{
uint8_t v_tag_3667_; 
v_tag_3667_ = 0;
struct lean_results_1 _res = {v___x_3666_, v_tag_3667_};
return _res;
}
}
else
{
uint8_t v_tag_3669_; 
lean_del_object(v___x_3655_);
v_tag_3669_ = 1;
struct lean_results_1 _res = {v___y_3663_, v_tag_3669_};
return _res;
}
}
}
else
{
uint8_t v_tag_3678_; 
lean_dec(v_snd_3658_);
lean_dec(v_fst_3657_);
lean_del_object(v___x_3655_);
v_tag_3678_ = 1;
struct lean_results_1 _res = {v___y_3659_, v_tag_3678_};
return _res;
}
}
}
else
{
lean_object* v___x_3680_; uint8_t v_tag_3681_; 
lean_dec(v___y_3651_);
v___x_3680_ = lean_box(0);
v_tag_3681_ = 0;
struct lean_results_1 _res = {v___x_3680_, v_tag_3681_};
return _res;
}
}
else
{
uint8_t v_tag_3682_; 
v_tag_3682_ = 1;
struct lean_results_1 _res = {v___y_3651_, v_tag_3682_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVGetMsbD___lam__0___boxed(lean_object* v_r_u2081_3683_, lean_object* v_r_u2082_3684_, lean_object* v___y_3685_, lean_object* v___y_3686_, lean_object* v___y_3687_, lean_object* v___y_3688_, lean_object* v___y_3689_, lean_object* v___y_3690_, lean_object* v___y_3691_, lean_object* v___y_3692_, lean_object* v___y_3693_, lean_object* v___y_3694_, lean_object* v___y_3695_){
_start:
{
lean_object* v_res_3696_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVGetMsbD___lam__0(v_r_u2081_3683_, v_r_u2082_3684_, v___y_3685_, v___y_3686_, v___y_3687_, v___y_3688_, v___y_3689_, v___y_3690_, v___y_3691_, v___y_3692_, v___y_3693_, v___y_3694_);
v_res_3696_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3696_, 0, _res.v0);
}
lean_dec(v___y_3694_);
lean_dec_ref(v___y_3693_);
lean_dec(v___y_3692_);
lean_dec_ref(v___y_3691_);
lean_dec(v___y_3690_);
lean_dec_ref(v___y_3689_);
lean_dec(v___y_3688_);
lean_dec_ref(v___y_3687_);
lean_dec(v___y_3686_);
lean_dec(v___y_3685_);
lean_dec_ref(v_r_u2082_3684_);
return v_res_3696_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVGetMsbD(lean_object* v_e_3702_, lean_object* v_a_3703_, lean_object* v_a_3704_, lean_object* v_a_3705_, lean_object* v_a_3706_, lean_object* v_a_3707_, lean_object* v_a_3708_, lean_object* v_a_3709_, lean_object* v_a_3710_, lean_object* v_a_3711_, lean_object* v_a_3712_){
_start:
{
lean_object* v___x_3714_; lean_object* v___x_3715_; uint8_t v___x_3716_; 
v___x_3714_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVGetMsbD___closed__1));
v___x_3715_ = lean_unsigned_to_nat(3u);
v___x_3716_ = l_Lean_Expr_isAppOfArity(v_e_3702_, v___x_3714_, v___x_3715_);
if (v___x_3716_ == 0)
{
lean_object* v___x_3717_; uint8_t v_tag_3718_; 
lean_dec_ref(v_e_3702_);
v___x_3717_ = lean_box(0);
v_tag_3718_ = 0;
struct lean_results_1 _res = {v___x_3717_, v_tag_3718_};
return _res;
}
else
{
lean_object* v___f_3719_; 
v___f_3719_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVGetMsbD___closed__2));
return l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_binOp(v_e_3702_, v___f_3719_, v_a_3703_, v_a_3704_, v_a_3705_, v_a_3706_, v_a_3707_, v_a_3708_, v_a_3709_, v_a_3710_, v_a_3711_, v_a_3712_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVGetMsbD___boxed(lean_object* v_e_3722_, lean_object* v_a_3723_, lean_object* v_a_3724_, lean_object* v_a_3725_, lean_object* v_a_3726_, lean_object* v_a_3727_, lean_object* v_a_3728_, lean_object* v_a_3729_, lean_object* v_a_3730_, lean_object* v_a_3731_, lean_object* v_a_3732_, lean_object* v_a_3733_){
_start:
{
lean_object* v_res_3734_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVGetMsbD(v_e_3722_, v_a_3723_, v_a_3724_, v_a_3725_, v_a_3726_, v_a_3727_, v_a_3728_, v_a_3729_, v_a_3730_, v_a_3731_, v_a_3732_);
v_res_3734_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3734_, 0, _res.v0);
}
lean_dec(v_a_3732_);
lean_dec_ref(v_a_3731_);
lean_dec(v_a_3730_);
lean_dec_ref(v_a_3729_);
lean_dec(v_a_3728_);
lean_dec_ref(v_a_3727_);
lean_dec(v_a_3726_);
lean_dec_ref(v_a_3725_);
lean_dec(v_a_3724_);
lean_dec(v_a_3723_);
return v_res_3734_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVGetMsbD___regBuiltin_Lean_Meta_Grind_propagateBVGetMsbD_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1507361668____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_3736_; lean_object* v___x_3737_; 
v___x_3736_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVGetMsbD___closed__1));
v___x_3737_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateBVGetMsbD___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(v___x_3736_, v___x_3737_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVGetMsbD___regBuiltin_Lean_Meta_Grind_propagateBVGetMsbD_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1507361668____hygCtx___hyg_9____boxed(lean_object* v_a_3740_){
_start:
{
lean_object* v_res_3741_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVGetMsbD___regBuiltin_Lean_Meta_Grind_propagateBVGetMsbD_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1507361668____hygCtx___hyg_9_();
v_res_3741_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3741_, 0, _res.v0);
}
return v_res_3741_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBVGetElem(lean_object* v_e_3759_, lean_object* v_a_3760_, lean_object* v_a_3761_, lean_object* v_a_3762_, lean_object* v_a_3763_, lean_object* v_a_3764_, lean_object* v_a_3765_, lean_object* v_a_3766_, lean_object* v_a_3767_, lean_object* v_a_3768_, lean_object* v_a_3769_){
_start:
{
lean_object* v___x_3774_; uint8_t v___x_3775_; 
v___x_3774_ = l_Lean_Expr_cleanupAnnotations(v_e_3759_);
v___x_3775_ = l_Lean_Expr_isApp(v___x_3774_);
if (v___x_3775_ == 0)
{
lean_dec_ref(v___x_3774_);
lean_dec_ref(v_e_3759_);
goto v___jp_3771_;
}
else
{
lean_object* v___x_3776_; uint8_t v___x_3777_; 
v___x_3776_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3774_);
v___x_3777_ = l_Lean_Expr_isApp(v___x_3776_);
if (v___x_3777_ == 0)
{
lean_dec_ref(v___x_3776_);
lean_dec_ref(v___x_3774_);
lean_dec_ref(v_e_3759_);
goto v___jp_3771_;
}
else
{
lean_object* v___x_3778_; uint8_t v___x_3779_; 
v___x_3778_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3776_);
v___x_3779_ = l_Lean_Expr_isApp(v___x_3778_);
if (v___x_3779_ == 0)
{
lean_dec_ref(v___x_3778_);
lean_dec_ref(v___x_3776_);
lean_dec_ref(v___x_3774_);
lean_dec_ref(v_e_3759_);
goto v___jp_3771_;
}
else
{
lean_object* v___x_3780_; uint8_t v___x_3781_; 
v___x_3780_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3778_);
v___x_3781_ = l_Lean_Expr_isApp(v___x_3780_);
if (v___x_3781_ == 0)
{
lean_dec_ref(v___x_3780_);
lean_dec_ref(v___x_3778_);
lean_dec_ref(v___x_3776_);
lean_dec_ref(v___x_3774_);
lean_dec_ref(v_e_3759_);
goto v___jp_3771_;
}
else
{
lean_object* v___x_3782_; uint8_t v___x_3783_; 
v___x_3782_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3780_);
v___x_3783_ = l_Lean_Expr_isApp(v___x_3782_);
if (v___x_3783_ == 0)
{
lean_dec_ref(v___x_3782_);
lean_dec_ref(v___x_3780_);
lean_dec_ref(v___x_3778_);
lean_dec_ref(v___x_3776_);
lean_dec_ref(v___x_3774_);
lean_dec_ref(v_e_3759_);
goto v___jp_3771_;
}
else
{
lean_object* v___x_3784_; uint8_t v___x_3785_; 
v___x_3784_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3782_);
v___x_3785_ = l_Lean_Expr_isApp(v___x_3784_);
if (v___x_3785_ == 0)
{
lean_dec_ref(v___x_3784_);
lean_dec_ref(v___x_3782_);
lean_dec_ref(v___x_3780_);
lean_dec_ref(v___x_3778_);
lean_dec_ref(v___x_3776_);
lean_dec_ref(v___x_3774_);
lean_dec_ref(v_e_3759_);
goto v___jp_3771_;
}
else
{
lean_object* v___x_3786_; uint8_t v___x_3787_; 
v___x_3786_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3784_);
v___x_3787_ = l_Lean_Expr_isApp(v___x_3786_);
if (v___x_3787_ == 0)
{
lean_dec_ref(v___x_3786_);
lean_dec_ref(v___x_3784_);
lean_dec_ref(v___x_3782_);
lean_dec_ref(v___x_3780_);
lean_dec_ref(v___x_3778_);
lean_dec_ref(v___x_3776_);
lean_dec_ref(v___x_3774_);
lean_dec_ref(v_e_3759_);
goto v___jp_3771_;
}
else
{
lean_object* v___x_3788_; uint8_t v___x_3789_; 
v___x_3788_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3786_);
v___x_3789_ = l_Lean_Expr_isApp(v___x_3788_);
if (v___x_3789_ == 0)
{
lean_dec_ref(v___x_3788_);
lean_dec_ref(v___x_3786_);
lean_dec_ref(v___x_3784_);
lean_dec_ref(v___x_3782_);
lean_dec_ref(v___x_3780_);
lean_dec_ref(v___x_3778_);
lean_dec_ref(v___x_3776_);
lean_dec_ref(v___x_3774_);
lean_dec_ref(v_e_3759_);
goto v___jp_3771_;
}
else
{
lean_object* v___x_3790_; lean_object* v___x_3791_; uint8_t v___x_3792_; 
v___x_3790_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3788_);
v___x_3791_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVGetElem___closed__2));
v___x_3792_ = l_Lean_Expr_isConstOf(v___x_3790_, v___x_3791_);
if (v___x_3792_ == 0)
{
lean_dec_ref(v___x_3790_);
lean_dec_ref(v___x_3788_);
lean_dec_ref(v___x_3786_);
lean_dec_ref(v___x_3784_);
lean_dec_ref(v___x_3782_);
lean_dec_ref(v___x_3780_);
lean_dec_ref(v___x_3778_);
lean_dec_ref(v___x_3776_);
lean_dec_ref(v___x_3774_);
lean_dec_ref(v_e_3759_);
goto v___jp_3771_;
}
else
{
lean_object* v_arg_3793_; lean_object* v___x_3794_; uint8_t v___x_3795_; 
v_arg_3793_ = lean_ctor_get(v___x_3780_, 1);
lean_inc_ref(v_arg_3793_);
lean_dec_ref(v___x_3780_);
v___x_3794_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVGetElem___closed__4));
v___x_3795_ = l_Lean_Expr_isAppOf(v_arg_3793_, v___x_3794_);
if (v___x_3795_ == 0)
{
lean_object* v___x_3796_; uint8_t v_tag_3797_; 
lean_dec_ref(v_arg_3793_);
lean_dec_ref(v___x_3790_);
lean_dec_ref(v___x_3788_);
lean_dec_ref(v___x_3786_);
lean_dec_ref(v___x_3784_);
lean_dec_ref(v___x_3782_);
lean_dec_ref(v___x_3778_);
lean_dec_ref(v___x_3776_);
lean_dec_ref(v___x_3774_);
lean_dec_ref(v_e_3759_);
v___x_3796_ = lean_box(0);
v_tag_3797_ = 0;
struct lean_results_1 _res = {v___x_3796_, v_tag_3797_};
return _res;
}
else
{
lean_object* v_arg_3798_; lean_object* v_arg_3799_; lean_object* v_arg_3800_; lean_object* v_arg_3801_; lean_object* v_arg_3802_; lean_object* v_arg_3803_; lean_object* v_arg_3804_; lean_object* v___x_3805_; lean_object* v___y_3806_; uint8_t v___y_3807_; 
v_arg_3798_ = lean_ctor_get(v___x_3774_, 1);
lean_inc_ref(v_arg_3798_);
lean_dec_ref(v___x_3774_);
v_arg_3799_ = lean_ctor_get(v___x_3776_, 1);
lean_inc_ref_n(v_arg_3799_, 2);
lean_dec_ref(v___x_3776_);
v_arg_3800_ = lean_ctor_get(v___x_3778_, 1);
lean_inc_ref(v_arg_3800_);
lean_dec_ref(v___x_3778_);
v_arg_3801_ = lean_ctor_get(v___x_3782_, 1);
lean_inc_ref(v_arg_3801_);
lean_dec_ref(v___x_3782_);
v_arg_3802_ = lean_ctor_get(v___x_3784_, 1);
lean_inc_ref(v_arg_3802_);
lean_dec_ref(v___x_3784_);
v_arg_3803_ = lean_ctor_get(v___x_3786_, 1);
lean_inc_ref(v_arg_3803_);
lean_dec_ref(v___x_3786_);
v_arg_3804_ = lean_ctor_get(v___x_3788_, 1);
lean_inc_ref(v_arg_3804_);
lean_dec_ref(v___x_3788_);
v___x_3805_ = lean_st_ref_get(v_a_3760_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getRoot(v___x_3805_, v_arg_3799_, v_a_3766_, v_a_3767_, v_a_3768_, v_a_3769_);
v___y_3806_ = _res.v0;
v___y_3807_ = _res.v1;
}
lean_dec(v___x_3805_);
if (v___y_3807_ == 0)
{
lean_object* v___y_3808_; uint8_t v___y_3809_; 
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v___y_3806_, v_a_3766_, v_a_3767_, v_a_3768_, v_a_3769_);
v___y_3808_ = _res.v0;
v___y_3809_ = _res.v1;
}
if (v___y_3809_ == 0)
{
if (lean_obj_tag(v___y_3808_) == 1)
{
lean_object* v_val_3810_; lean_object* v___x_3811_; lean_object* v___y_3812_; uint8_t v___y_3813_; 
v_val_3810_ = lean_ctor_get(v___y_3808_, 0);
lean_inc(v_val_3810_);
lean_dec_ref_known(v___y_3808_, 1);
v___x_3811_ = lean_st_ref_get(v_a_3760_);
lean_inc_ref(v_arg_3800_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getRoot(v___x_3811_, v_arg_3800_, v_a_3766_, v_a_3767_, v_a_3768_, v_a_3769_);
v___y_3812_ = _res.v0;
v___y_3813_ = _res.v1;
}
lean_dec(v___x_3811_);
if (v___y_3813_ == 0)
{
lean_object* v___y_3814_; uint8_t v___y_3815_; 
lean_inc(v___y_3812_);
{
struct lean_results_1 _res = l_Lean_Meta_getBitVecValue_x3f(v___y_3812_, v_a_3766_, v_a_3767_, v_a_3768_, v_a_3769_);
v___y_3814_ = _res.v0;
v___y_3815_ = _res.v1;
}
if (v___y_3815_ == 0)
{
if (lean_obj_tag(v___y_3814_) == 1)
{
lean_object* v_val_3816_; lean_object* v_fst_3817_; lean_object* v_snd_3818_; uint8_t v___x_3819_; 
v_val_3816_ = lean_ctor_get(v___y_3814_, 0);
lean_inc(v_val_3816_);
lean_dec_ref_known(v___y_3814_, 1);
v_fst_3817_ = lean_ctor_get(v_val_3816_, 0);
lean_inc(v_fst_3817_);
v_snd_3818_ = lean_ctor_get(v_val_3816_, 1);
lean_inc(v_snd_3818_);
lean_dec(v_val_3816_);
v___x_3819_ = lean_nat_dec_lt(v_val_3810_, v_fst_3817_);
lean_dec(v_fst_3817_);
if (v___x_3819_ == 0)
{
lean_object* v___x_3820_; uint8_t v_tag_3821_; 
lean_dec(v_snd_3818_);
lean_dec(v___y_3812_);
lean_dec(v_val_3810_);
lean_dec(v___y_3806_);
lean_dec_ref(v_arg_3804_);
lean_dec_ref(v_arg_3803_);
lean_dec_ref(v_arg_3802_);
lean_dec_ref(v_arg_3801_);
lean_dec_ref(v_arg_3800_);
lean_dec_ref(v_arg_3799_);
lean_dec_ref(v_arg_3798_);
lean_dec_ref(v_arg_3793_);
lean_dec_ref(v___x_3790_);
lean_dec_ref(v_e_3759_);
v___x_3820_ = lean_box(0);
v_tag_3821_ = 0;
struct lean_results_1 _res = {v___x_3820_, v_tag_3821_};
return _res;
}
else
{
uint8_t v___x_3822_; lean_object* v___y_3823_; uint8_t v___y_3824_; 
v___x_3822_ = l_Nat_testBit(v_snd_3818_, v_val_3810_);
lean_dec(v_val_3810_);
lean_dec(v_snd_3818_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_mkBoolLit___redArg(v___x_3822_, v_a_3764_, v_a_3765_, v_a_3766_, v_a_3767_, v_a_3768_, v_a_3769_);
v___y_3823_ = _res.v0;
v___y_3824_ = _res.v1;
}
if (v___y_3824_ == 0)
{
lean_object* v___x_3825_; lean_object* v___x_3826_; lean_object* v___x_3827_; 
v___x_3825_ = lean_unsigned_to_nat(0u);
v___x_3826_ = lean_box(0);
lean_inc(v___y_3823_);
v___x_3827_ = lean_grind_internalize(v___y_3823_, v___x_3825_, v___x_3826_, v_a_3760_, v_a_3761_, v_a_3762_, v_a_3763_, v_a_3764_, v_a_3765_, v_a_3766_, v_a_3767_, v_a_3768_, v_a_3769_);
if (lean_ptr_tag(v___x_3827_) == 0)
{
lean_object* v___x_3828_; uint8_t v___x_3829_; lean_object* v___x_3830_; lean_object* v___x_3831_; lean_object* v___x_3832_; lean_object* v___x_3833_; lean_object* v___x_3834_; lean_object* v___x_3835_; lean_object* v___x_3836_; lean_object* v___x_3837_; lean_object* v___x_3838_; lean_object* v___x_3839_; lean_object* v___x_3840_; 
lean_dec_ref_known(v___x_3827_, 1);
v___x_3828_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVGetElem___closed__6));
v___x_3829_ = 0;
lean_inc_n(v___y_3806_, 2);
lean_inc_n(v___y_3812_, 2);
lean_inc_ref(v_arg_3801_);
v___x_3830_ = l_Lean_mkAppB(v_arg_3801_, v___y_3812_, v___y_3806_);
v___x_3831_ = l_Lean_Expr_headBeta(v___x_3830_);
lean_dec_ref(v___x_3830_);
v___x_3832_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__11, &l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__11_once, _init_l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_unaryOp___closed__11);
lean_inc_n(v___y_3823_, 2);
lean_inc_ref(v_arg_3802_);
v___x_3833_ = l_Lean_mkAppB(v___x_3832_, v_arg_3802_, v___y_3823_);
v___x_3834_ = l_Lean_mkLambda(v___x_3828_, v___x_3829_, v___x_3831_, v___x_3833_);
v___x_3835_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVGetElem___closed__8));
v___x_3836_ = l_Lean_Expr_constLevels_x21(v___x_3790_);
lean_dec_ref(v___x_3790_);
v___x_3837_ = l_Lean_mkConst(v___x_3835_, v___x_3836_);
lean_inc_ref(v_arg_3800_);
v___x_3838_ = l_Lean_mkApp6(v___x_3837_, v_arg_3804_, v_arg_3803_, v_arg_3802_, v_arg_3801_, v_arg_3793_, v_arg_3800_);
lean_inc_ref(v_arg_3799_);
v___x_3839_ = l_Lean_mkApp5(v___x_3838_, v___y_3812_, v_arg_3799_, v___y_3806_, v_arg_3798_, v___y_3823_);
v___x_3840_ = lean_grind_mk_eq_proof(v_arg_3800_, v___y_3812_, v_a_3760_, v_a_3761_, v_a_3762_, v_a_3763_, v_a_3764_, v_a_3765_, v_a_3766_, v_a_3767_, v_a_3768_, v_a_3769_);
if (lean_ptr_tag(v___x_3840_) == 0)
{
lean_object* v_a_3841_; lean_object* v___x_3842_; 
v_a_3841_ = lean_ctor_get(v___x_3840_, 0);
lean_inc(v_a_3841_);
lean_dec_ref_known(v___x_3840_, 1);
v___x_3842_ = lean_grind_mk_eq_proof(v_arg_3799_, v___y_3806_, v_a_3760_, v_a_3761_, v_a_3762_, v_a_3763_, v_a_3764_, v_a_3765_, v_a_3766_, v_a_3767_, v_a_3768_, v_a_3769_);
if (lean_ptr_tag(v___x_3842_) == 0)
{
lean_object* v_a_3843_; lean_object* v___x_3844_; uint8_t v___x_3845_; 
v_a_3843_ = lean_ctor_get(v___x_3842_, 0);
lean_inc(v_a_3843_);
lean_dec_ref_known(v___x_3842_, 1);
v___x_3844_ = l_Lean_mkApp3(v___x_3839_, v_a_3841_, v_a_3843_, v___x_3834_);
v___x_3845_ = 0;
return l_Lean_Meta_Grind_pushEqCore___redArg(v_e_3759_, v___y_3823_, v___x_3844_, v___x_3845_, v_a_3760_, v_a_3762_, v_a_3766_, v_a_3767_, v_a_3768_, v_a_3769_);
}
else
{
lean_object* v_a_3848_; uint8_t v_tag_3849_; 
lean_dec(v_a_3841_);
lean_dec_ref(v___x_3839_);
lean_dec_ref(v___x_3834_);
lean_dec(v___y_3823_);
lean_dec_ref(v_e_3759_);
v_a_3848_ = lean_ctor_get(v___x_3842_, 0);
lean_inc(v_a_3848_);
lean_dec_ref_known(v___x_3842_, 1);
v_tag_3849_ = 1;
struct lean_results_1 _res = {v_a_3848_, v_tag_3849_};
return _res;
}
}
else
{
lean_object* v_a_3850_; uint8_t v_tag_3851_; 
lean_dec_ref(v___x_3839_);
lean_dec_ref(v___x_3834_);
lean_dec(v___y_3823_);
lean_dec(v___y_3806_);
lean_dec_ref(v_arg_3799_);
lean_dec_ref(v_e_3759_);
v_a_3850_ = lean_ctor_get(v___x_3840_, 0);
lean_inc(v_a_3850_);
lean_dec_ref_known(v___x_3840_, 1);
v_tag_3851_ = 1;
struct lean_results_1 _res = {v_a_3850_, v_tag_3851_};
return _res;
}
}
else
{
lean_dec(v___y_3823_);
lean_dec(v___y_3812_);
lean_dec(v___y_3806_);
lean_dec_ref(v_arg_3804_);
lean_dec_ref(v_arg_3803_);
lean_dec_ref(v_arg_3802_);
lean_dec_ref(v_arg_3801_);
lean_dec_ref(v_arg_3800_);
lean_dec_ref(v_arg_3799_);
lean_dec_ref(v_arg_3798_);
lean_dec_ref(v_arg_3793_);
lean_dec_ref(v___x_3790_);
lean_dec_ref(v_e_3759_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3827_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3827_);
lean_dec_ref(v___x_3827_);
return _res;
}
}
else
{
uint8_t v_tag_3852_; 
lean_dec(v___y_3812_);
lean_dec(v___y_3806_);
lean_dec_ref(v_arg_3804_);
lean_dec_ref(v_arg_3803_);
lean_dec_ref(v_arg_3802_);
lean_dec_ref(v_arg_3801_);
lean_dec_ref(v_arg_3800_);
lean_dec_ref(v_arg_3799_);
lean_dec_ref(v_arg_3798_);
lean_dec_ref(v_arg_3793_);
lean_dec_ref(v___x_3790_);
lean_dec_ref(v_e_3759_);
v_tag_3852_ = 1;
struct lean_results_1 _res = {v___y_3823_, v_tag_3852_};
return _res;
}
}
}
else
{
lean_object* v___x_3853_; uint8_t v_tag_3854_; 
lean_dec(v___y_3814_);
lean_dec(v___y_3812_);
lean_dec(v_val_3810_);
lean_dec(v___y_3806_);
lean_dec_ref(v_arg_3804_);
lean_dec_ref(v_arg_3803_);
lean_dec_ref(v_arg_3802_);
lean_dec_ref(v_arg_3801_);
lean_dec_ref(v_arg_3800_);
lean_dec_ref(v_arg_3799_);
lean_dec_ref(v_arg_3798_);
lean_dec_ref(v_arg_3793_);
lean_dec_ref(v___x_3790_);
lean_dec_ref(v_e_3759_);
v___x_3853_ = lean_box(0);
v_tag_3854_ = 0;
struct lean_results_1 _res = {v___x_3853_, v_tag_3854_};
return _res;
}
}
else
{
uint8_t v_tag_3855_; 
lean_dec(v___y_3812_);
lean_dec(v_val_3810_);
lean_dec(v___y_3806_);
lean_dec_ref(v_arg_3804_);
lean_dec_ref(v_arg_3803_);
lean_dec_ref(v_arg_3802_);
lean_dec_ref(v_arg_3801_);
lean_dec_ref(v_arg_3800_);
lean_dec_ref(v_arg_3799_);
lean_dec_ref(v_arg_3798_);
lean_dec_ref(v_arg_3793_);
lean_dec_ref(v___x_3790_);
lean_dec_ref(v_e_3759_);
v_tag_3855_ = 1;
struct lean_results_1 _res = {v___y_3814_, v_tag_3855_};
return _res;
}
}
else
{
uint8_t v_tag_3856_; 
lean_dec(v_val_3810_);
lean_dec(v___y_3806_);
lean_dec_ref(v_arg_3804_);
lean_dec_ref(v_arg_3803_);
lean_dec_ref(v_arg_3802_);
lean_dec_ref(v_arg_3801_);
lean_dec_ref(v_arg_3800_);
lean_dec_ref(v_arg_3799_);
lean_dec_ref(v_arg_3798_);
lean_dec_ref(v_arg_3793_);
lean_dec_ref(v___x_3790_);
lean_dec_ref(v_e_3759_);
v_tag_3856_ = 1;
struct lean_results_1 _res = {v___y_3812_, v_tag_3856_};
return _res;
}
}
else
{
lean_object* v___x_3857_; uint8_t v_tag_3858_; 
lean_dec(v___y_3808_);
lean_dec(v___y_3806_);
lean_dec_ref(v_arg_3804_);
lean_dec_ref(v_arg_3803_);
lean_dec_ref(v_arg_3802_);
lean_dec_ref(v_arg_3801_);
lean_dec_ref(v_arg_3800_);
lean_dec_ref(v_arg_3799_);
lean_dec_ref(v_arg_3798_);
lean_dec_ref(v_arg_3793_);
lean_dec_ref(v___x_3790_);
lean_dec_ref(v_e_3759_);
v___x_3857_ = lean_box(0);
v_tag_3858_ = 0;
struct lean_results_1 _res = {v___x_3857_, v_tag_3858_};
return _res;
}
}
else
{
uint8_t v_tag_3859_; 
lean_dec(v___y_3806_);
lean_dec_ref(v_arg_3804_);
lean_dec_ref(v_arg_3803_);
lean_dec_ref(v_arg_3802_);
lean_dec_ref(v_arg_3801_);
lean_dec_ref(v_arg_3800_);
lean_dec_ref(v_arg_3799_);
lean_dec_ref(v_arg_3798_);
lean_dec_ref(v_arg_3793_);
lean_dec_ref(v___x_3790_);
lean_dec_ref(v_e_3759_);
v_tag_3859_ = 1;
struct lean_results_1 _res = {v___y_3808_, v_tag_3859_};
return _res;
}
}
else
{
uint8_t v_tag_3860_; 
lean_dec_ref(v_arg_3804_);
lean_dec_ref(v_arg_3803_);
lean_dec_ref(v_arg_3802_);
lean_dec_ref(v_arg_3801_);
lean_dec_ref(v_arg_3800_);
lean_dec_ref(v_arg_3799_);
lean_dec_ref(v_arg_3798_);
lean_dec_ref(v_arg_3793_);
lean_dec_ref(v___x_3790_);
lean_dec_ref(v_e_3759_);
v_tag_3860_ = 1;
struct lean_results_1 _res = {v___y_3806_, v_tag_3860_};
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
}
v___jp_3771_:
{
lean_object* v___x_3772_; uint8_t v_tag_3773_; 
v___x_3772_ = lean_box(0);
v_tag_3773_ = 0;
struct lean_results_1 _res = {v___x_3772_, v_tag_3773_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBVGetElem___boxed(lean_object* v_e_3861_, lean_object* v_a_3862_, lean_object* v_a_3863_, lean_object* v_a_3864_, lean_object* v_a_3865_, lean_object* v_a_3866_, lean_object* v_a_3867_, lean_object* v_a_3868_, lean_object* v_a_3869_, lean_object* v_a_3870_, lean_object* v_a_3871_, lean_object* v_a_3872_){
_start:
{
lean_object* v_res_3873_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBVGetElem(v_e_3861_, v_a_3862_, v_a_3863_, v_a_3864_, v_a_3865_, v_a_3866_, v_a_3867_, v_a_3868_, v_a_3869_, v_a_3870_, v_a_3871_);
v_res_3873_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3873_, 0, _res.v0);
}
lean_dec(v_a_3871_);
lean_dec_ref(v_a_3870_);
lean_dec(v_a_3869_);
lean_dec_ref(v_a_3868_);
lean_dec(v_a_3867_);
lean_dec_ref(v_a_3866_);
lean_dec(v_a_3865_);
lean_dec_ref(v_a_3864_);
lean_dec(v_a_3863_);
lean_dec(v_a_3862_);
return v_res_3873_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVGetElem___regBuiltin_Lean_Meta_Grind_propagateBVGetElem_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_2454187461____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_3875_; lean_object* v___x_3876_; 
v___x_3875_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBVGetElem___closed__2));
v___x_3876_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateBVGetElem___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(v___x_3875_, v___x_3876_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVGetElem___regBuiltin_Lean_Meta_Grind_propagateBVGetElem_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_2454187461____hygCtx___hyg_9____boxed(lean_object* v_a_3879_){
_start:
{
lean_object* v_res_3880_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVGetElem___regBuiltin_Lean_Meta_Grind_propagateBVGetElem_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_2454187461____hygCtx___hyg_9_();
v_res_3880_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3880_, 0, _res.v0);
}
return v_res_3880_;
}
}
lean_object* runtime_initialize_Init_Grind(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_BitVec_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_LitValues(uint8_t builtin);
lean_object* runtime_initialize_Lean_ToExpr(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Simp(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_PropagatorAttr(uint8_t builtin);
lean_object* runtime_initialize_Lean_Util_SafeExponentiation(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_BitVec(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Grind(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_BitVec_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_LitValues(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_ToExpr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_PropagatorAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_SafeExponentiation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVNot___regBuiltin_Lean_Meta_Grind_propagateBVNot_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_524020944____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVClz___regBuiltin_Lean_Meta_Grind_propagateBVClz_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_3163129259____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVCpop___regBuiltin_Lean_Meta_Grind_propagateBVCpop_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_4094280043____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVMsb___regBuiltin_Lean_Meta_Grind_propagateBVMsb_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1379739246____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVToNat___regBuiltin_Lean_Meta_Grind_propagateBVToNat_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1265925494____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVToInt___regBuiltin_Lean_Meta_Grind_propagateBVToInt_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_2998338308____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVOfNat___regBuiltin_Lean_Meta_Grind_propagateBVOfNat_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1883179728____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVOfInt___regBuiltin_Lean_Meta_Grind_propagateBVOfInt_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_4268766526____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVSetWidth___regBuiltin_Lean_Meta_Grind_propagateBVSetWidth_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_860079827____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVSignExtend___regBuiltin_Lean_Meta_Grind_propagateBVSignExtend_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_3709470554____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVExtractLsb_x27___regBuiltin_Lean_Meta_Grind_propagateBVExtractLsb_x27_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_2693654335____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVExtractLsb___regBuiltin_Lean_Meta_Grind_propagateBVExtractLsb_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_2382349498____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVReplicate___regBuiltin_Lean_Meta_Grind_propagateBVReplicate_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_281236239____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVAnd___regBuiltin_Lean_Meta_Grind_propagateBVAnd_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_317501673____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVOr___regBuiltin_Lean_Meta_Grind_propagateBVOr_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_4272827602____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVXor___regBuiltin_Lean_Meta_Grind_propagateBVXor_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1120302969____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVAppend___regBuiltin_Lean_Meta_Grind_propagateBVAppend_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1194477106____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVShiftLeft___regBuiltin_Lean_Meta_Grind_propagateBVShiftLeft_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_3514232501____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVUShiftRight___regBuiltin_Lean_Meta_Grind_propagateBVUShiftRight_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1878785357____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVSShiftRight___regBuiltin_Lean_Meta_Grind_propagateBVSShiftRight_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_3342532823____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVRotateLeft___regBuiltin_Lean_Meta_Grind_propagateBVRotateLeft_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1541346404____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVRotateRight___regBuiltin_Lean_Meta_Grind_propagateBVRotateRight_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_2456321972____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVHShiftLeft___regBuiltin_Lean_Meta_Grind_propagateBVHShiftLeft_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_3470952822____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVHShiftRight___regBuiltin_Lean_Meta_Grind_propagateBVHShiftRight_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1131064821____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVGetLsbD___regBuiltin_Lean_Meta_Grind_propagateBVGetLsbD_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1075602488____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVGetMsbD___regBuiltin_Lean_Meta_Grind_propagateBVGetMsbD_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_1507361668____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_BitVec_0__Lean_Meta_Grind_propagateBVGetElem___regBuiltin_Lean_Meta_Grind_propagateBVGetElem_declare__1_00___x40_Lean_Meta_Tactic_Grind_BitVec_2454187461____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_BitVec(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Grind(uint8_t builtin);
lean_object* initialize_Init_Data_BitVec_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_LitValues(uint8_t builtin);
lean_object* initialize_Lean_ToExpr(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Simp(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_PropagatorAttr(uint8_t builtin);
lean_object* initialize_Lean_Util_SafeExponentiation(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_BitVec(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Grind(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_BitVec_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_LitValues(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_ToExpr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_PropagatorAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Util_SafeExponentiation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_BitVec(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_BitVec(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_BitVec(builtin);
}
#ifdef __cplusplus
}
#endif
