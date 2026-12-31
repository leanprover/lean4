// Lean compiler output
// Module: Lean.Meta.Tactic.Simp.Arith.Int.Simp
// Imports: public import Lean.Meta.Tactic.Simp.Arith.Util public import Lean.Meta.Tactic.Simp.Arith.Int.Basic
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
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_abs(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_gcd(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_int_neg(lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkIntLit(lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Level_succ___override(lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Simp_Arith_Int_toLinearExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Int_Internal_Linear_Expr_norm(lean_object*);
lean_object* l_Int_Internal_Linear_Poly_toExpr(lean_object*);
uint8_t l_Int_Internal_Linear_instBEqExpr_beq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_Arith_Int_toContextExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Simp_Arith_Int_ofLinearExpr(lean_object*);
lean_object* l_Lean_Meta_Simp_Arith_Int_ofPoly(lean_object*);
extern lean_object* l_Lean_eagerReflBoolTrue;
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Int_Internal_Linear_Expr_denoteExpr___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Int_Internal_Linear_Poly_denoteExpr___redArg(lean_object*, lean_object*);
lean_object* l_Lean_mkIntEq(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkExpectedPropHint(lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_mkSort(lean_object*);
lean_object* l_Lean_mkPropEq(lean_object*, lean_object*);
lean_object* l_Lean_mkApp6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Int_Internal_Linear_Poly_div(lean_object*, lean_object*);
lean_object* l_Lean_mkIntLE(lean_object*, lean_object*);
uint8_t lean_int_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Int_toNat(lean_object*);
lean_object* l_Lean_instToExprInt_mkNat(lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Int_Internal_Linear_Poly_getConst(lean_object*);
lean_object* lean_int_emod(lean_object*, lean_object*);
uint8_t lean_int_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_mkApp5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_Arith_Int_leCnstr_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Int_Internal_Linear_Poly_isUnsatLe(lean_object*);
uint8_t l_Int_Internal_Linear_Poly_isValidLe(lean_object*);
uint8_t l_Lean_Expr_isAppOf(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_mkIntAdd(lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_Arith_Int_dvdCnstr_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkIntDvd(lean_object*, lean_object*);
lean_object* l_Int_Internal_Linear_Poly_gcdCoeffs(lean_object*, lean_object*);
lean_object* lean_int_ediv(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_Arith_Int_eqCnstr_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Int_Internal_Linear_Poly_isUnsatEq(lean_object*);
uint8_t l_Int_Internal_Linear_Poly_isValidEq(lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* l_Lean_mkNatLit(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_Arith_Int_Simp_0__Int_Internal_Linear_Poly_gcdAll_go(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_Arith_Int_Simp_0__Int_Internal_Linear_Poly_gcdAll_go___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_gcdAll(lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_gcdAll___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_Arith_Int_Simp_0__Int_Internal_Linear_Poly_gcdCoeffs_x27_go(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_Arith_Int_Simp_0__Int_Internal_Linear_Poly_gcdCoeffs_x27_go___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_gcdCoeffs_x27(lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_gcdCoeffs_x27___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Meta_Simp_Arith_Int_simpEq_x3f_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__0;
static const lean_string_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "False"};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__1 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(227, 122, 176, 177, 50, 175, 152, 12)}};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__2 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__3;
static const lean_string_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Int"};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__4 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__4_value;
static const lean_string_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Internal"};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__5 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__5_value;
static const lean_string_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Linear"};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__6 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__6_value;
static const lean_string_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "eq_eq_false_of_divCoeff_k"};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__7 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__7_value;
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__8_value_aux_0),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__5_value),LEAN_SCALAR_PTR_LITERAL(80, 75, 231, 118, 66, 61, 134, 150)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__8_value_aux_1),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__6_value),LEAN_SCALAR_PTR_LITERAL(57, 190, 3, 113, 15, 121, 86, 21)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__8_value_aux_2),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__7_value),LEAN_SCALAR_PTR_LITERAL(186, 201, 183, 205, 148, 206, 35, 35)}};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__8 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__8_value;
static lean_once_cell_t l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__9;
static const lean_string_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Neg"};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__10 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__10_value;
static const lean_string_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "neg"};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__11 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__11_value;
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__10_value),LEAN_SCALAR_PTR_LITERAL(94, 4, 109, 108, 64, 81, 153, 133)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__12_value_aux_0),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__11_value),LEAN_SCALAR_PTR_LITERAL(105, 26, 70, 221, 245, 238, 127, 238)}};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__12 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__12_value;
static lean_once_cell_t l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__13;
static lean_once_cell_t l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__14;
static lean_once_cell_t l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__15;
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__16 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__16_value;
static lean_once_cell_t l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__17;
static const lean_string_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "instNegInt"};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__18 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__18_value;
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__19_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__19_value_aux_0),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__18_value),LEAN_SCALAR_PTR_LITERAL(217, 109, 233, 1, 211, 122, 77, 88)}};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__19 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__19_value;
static lean_once_cell_t l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__20;
static lean_once_cell_t l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__21;
static const lean_string_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "norm_eq_coeff_k"};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__22 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__22_value;
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__23_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__23_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__23_value_aux_0),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__5_value),LEAN_SCALAR_PTR_LITERAL(80, 75, 231, 118, 66, 61, 134, 150)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__23_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__23_value_aux_1),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__6_value),LEAN_SCALAR_PTR_LITERAL(57, 190, 3, 113, 15, 121, 86, 21)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__23_value_aux_2),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__22_value),LEAN_SCALAR_PTR_LITERAL(26, 10, 48, 215, 225, 31, 230, 249)}};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__23 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__23_value;
static lean_once_cell_t l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__24;
static const lean_string_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "norm_eq_k"};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__25 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__25_value;
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__26_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__26_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__26_value_aux_0),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__5_value),LEAN_SCALAR_PTR_LITERAL(80, 75, 231, 118, 66, 61, 134, 150)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__26_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__26_value_aux_1),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__6_value),LEAN_SCALAR_PTR_LITERAL(57, 190, 3, 113, 15, 121, 86, 21)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__26_value_aux_2),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__25_value),LEAN_SCALAR_PTR_LITERAL(251, 163, 246, 73, 9, 174, 23, 99)}};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__26 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__26_value;
static lean_once_cell_t l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__27;
static lean_once_cell_t l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__28;
static lean_once_cell_t l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__29;
static const lean_string_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "norm_eq_var_const_k"};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__30 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__30_value;
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__31_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__31_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__31_value_aux_0),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__5_value),LEAN_SCALAR_PTR_LITERAL(80, 75, 231, 118, 66, 61, 134, 150)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__31_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__31_value_aux_1),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__6_value),LEAN_SCALAR_PTR_LITERAL(57, 190, 3, 113, 15, 121, 86, 21)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__31_value_aux_2),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__30_value),LEAN_SCALAR_PTR_LITERAL(236, 215, 111, 153, 219, 202, 88, 30)}};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__31 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__31_value;
static lean_once_cell_t l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__32_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__32;
static lean_once_cell_t l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__33_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__33;
static const lean_string_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "norm_eq_var_k"};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__34 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__34_value;
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__35_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__35_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__35_value_aux_0),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__5_value),LEAN_SCALAR_PTR_LITERAL(80, 75, 231, 118, 66, 61, 134, 150)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__35_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__35_value_aux_1),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__6_value),LEAN_SCALAR_PTR_LITERAL(57, 190, 3, 113, 15, 121, 86, 21)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__35_value_aux_2),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__34_value),LEAN_SCALAR_PTR_LITERAL(186, 129, 136, 100, 163, 147, 30, 176)}};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__35 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__35_value;
static lean_once_cell_t l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__36_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__36;
static const lean_string_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "True"};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__37 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__37_value;
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__37_value),LEAN_SCALAR_PTR_LITERAL(78, 21, 103, 131, 118, 13, 187, 164)}};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__38 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__38_value;
static lean_once_cell_t l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__39_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__39;
static const lean_string_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "eq_eq_true_k"};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__40 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__40_value;
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__41_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__41_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__41_value_aux_0),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__5_value),LEAN_SCALAR_PTR_LITERAL(80, 75, 231, 118, 66, 61, 134, 150)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__41_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__41_value_aux_1),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__6_value),LEAN_SCALAR_PTR_LITERAL(57, 190, 3, 113, 15, 121, 86, 21)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__41_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__41_value_aux_2),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__40_value),LEAN_SCALAR_PTR_LITERAL(9, 28, 141, 228, 181, 95, 165, 158)}};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__41 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__41_value;
static lean_once_cell_t l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__42_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__42;
static const lean_string_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "eq_eq_false_k"};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__43 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__43_value;
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__44_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__44_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__44_value_aux_0),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__5_value),LEAN_SCALAR_PTR_LITERAL(80, 75, 231, 118, 66, 61, 134, 150)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__44_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__44_value_aux_1),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__6_value),LEAN_SCALAR_PTR_LITERAL(57, 190, 3, 113, 15, 121, 86, 21)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__44_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__44_value_aux_2),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__43_value),LEAN_SCALAR_PTR_LITERAL(40, 101, 72, 170, 22, 188, 204, 54)}};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__44 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__44_value;
static lean_once_cell_t l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__45_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__45;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_Arith_Int_simpEq_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "norm_le_coeff_k"};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__0 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__5_value),LEAN_SCALAR_PTR_LITERAL(80, 75, 231, 118, 66, 61, 134, 150)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__1_value_aux_1),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__6_value),LEAN_SCALAR_PTR_LITERAL(57, 190, 3, 113, 15, 121, 86, 21)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__1_value_aux_2),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(142, 43, 64, 104, 55, 2, 154, 187)}};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__1 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__2;
static const lean_string_object l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "norm_le_coeff_tight_k"};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__3 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__5_value),LEAN_SCALAR_PTR_LITERAL(80, 75, 231, 118, 66, 61, 134, 150)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__4_value_aux_1),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__6_value),LEAN_SCALAR_PTR_LITERAL(57, 190, 3, 113, 15, 121, 86, 21)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__4_value_aux_2),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__3_value),LEAN_SCALAR_PTR_LITERAL(95, 18, 27, 86, 242, 246, 103, 255)}};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__4 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__4_value;
static lean_once_cell_t l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__5;
static const lean_string_object l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "norm_le_k"};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__6 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__6_value;
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__7_value_aux_0),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__5_value),LEAN_SCALAR_PTR_LITERAL(80, 75, 231, 118, 66, 61, 134, 150)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__7_value_aux_1),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__6_value),LEAN_SCALAR_PTR_LITERAL(57, 190, 3, 113, 15, 121, 86, 21)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__7_value_aux_2),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__6_value),LEAN_SCALAR_PTR_LITERAL(5, 178, 20, 8, 20, 241, 64, 31)}};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__7 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__7_value;
static lean_once_cell_t l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__8;
static const lean_string_object l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "le_eq_true_k"};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__9 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__9_value;
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__10_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__10_value_aux_0),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__5_value),LEAN_SCALAR_PTR_LITERAL(80, 75, 231, 118, 66, 61, 134, 150)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__10_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__10_value_aux_1),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__6_value),LEAN_SCALAR_PTR_LITERAL(57, 190, 3, 113, 15, 121, 86, 21)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__10_value_aux_2),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__9_value),LEAN_SCALAR_PTR_LITERAL(164, 96, 66, 240, 24, 135, 42, 34)}};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__10 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__10_value;
static lean_once_cell_t l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__11;
static const lean_string_object l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "le_eq_false_k"};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__12 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__12_value;
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__13_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__13_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__13_value_aux_0),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__5_value),LEAN_SCALAR_PTR_LITERAL(80, 75, 231, 118, 66, 61, 134, 150)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__13_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__13_value_aux_1),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__6_value),LEAN_SCALAR_PTR_LITERAL(57, 190, 3, 113, 15, 121, 86, 21)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__13_value_aux_2),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__12_value),LEAN_SCALAR_PTR_LITERAL(247, 96, 152, 201, 233, 33, 159, 24)}};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__13 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__13_value;
static lean_once_cell_t l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__14;
static const lean_string_object l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "LE"};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__15 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__15_value;
static const lean_string_object l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "le"};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__16 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__16_value;
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__17_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__15_value),LEAN_SCALAR_PTR_LITERAL(216, 149, 183, 186, 191, 145, 216, 115)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__17_value_aux_0),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__16_value),LEAN_SCALAR_PTR_LITERAL(109, 14, 90, 172, 72, 170, 136, 101)}};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__17 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__17_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_Arith_Int_simpLe_x3f(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__0 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__0_value;
static const lean_string_object l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trans"};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__1 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(157, 40, 198, 234, 16, 168, 79, 243)}};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__2 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__3;
static lean_once_cell_t l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__4;
static lean_once_cell_t l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__5;
static lean_once_cell_t l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__6;
static const lean_string_object l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Not"};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__7 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__7_value;
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__7_value),LEAN_SCALAR_PTR_LITERAL(185, 11, 203, 55, 27, 192, 137, 230)}};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__8 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__8_value;
static const lean_string_object l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "GT"};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__9 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__9_value;
static const lean_string_object l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "gt"};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__10 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__10_value;
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__9_value),LEAN_SCALAR_PTR_LITERAL(240, 16, 15, 58, 66, 186, 138, 31)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__11_value_aux_0),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__10_value),LEAN_SCALAR_PTR_LITERAL(239, 75, 137, 103, 59, 22, 209, 130)}};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__11 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__11_value;
static const lean_string_object l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "LT"};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__12 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__12_value;
static const lean_string_object l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "lt"};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__13 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__13_value;
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__14_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__12_value),LEAN_SCALAR_PTR_LITERAL(71, 235, 154, 184, 62, 135, 30, 248)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__14_value_aux_0),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__13_value),LEAN_SCALAR_PTR_LITERAL(54, 235, 251, 9, 4, 74, 57, 164)}};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__14 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__14_value;
static const lean_string_object l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "GE"};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__15 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__15_value;
static const lean_string_object l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "ge"};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__16 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__16_value;
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__17_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__15_value),LEAN_SCALAR_PTR_LITERAL(74, 169, 4, 72, 62, 21, 91, 24)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__17_value_aux_0),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__16_value),LEAN_SCALAR_PTR_LITERAL(71, 88, 92, 156, 129, 215, 23, 77)}};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__17 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__17_value;
static lean_once_cell_t l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__18;
static const lean_string_object l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "not_le_eq"};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__19 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__19_value;
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__20_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__20_value_aux_0),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__19_value),LEAN_SCALAR_PTR_LITERAL(77, 74, 162, 108, 148, 71, 165, 71)}};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__20 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__20_value;
static lean_once_cell_t l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__21;
static const lean_string_object l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "not_ge_eq"};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__22 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__22_value;
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__23_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__23_value_aux_0),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__22_value),LEAN_SCALAR_PTR_LITERAL(87, 141, 152, 40, 61, 44, 151, 4)}};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__23 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__23_value;
static lean_once_cell_t l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__24;
static const lean_string_object l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "not_lt_eq"};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__25 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__25_value;
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__26_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__26_value_aux_0),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__25_value),LEAN_SCALAR_PTR_LITERAL(214, 41, 233, 126, 147, 68, 29, 47)}};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__26 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__26_value;
static lean_once_cell_t l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__27;
static const lean_string_object l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "not_gt_eq"};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__28 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__28_value;
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__29_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__29_value_aux_0),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__28_value),LEAN_SCALAR_PTR_LITERAL(250, 161, 48, 12, 204, 229, 102, 4)}};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__29 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__29_value;
static lean_once_cell_t l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__30_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__30;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_Arith_Int_simpRel_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "norm_dvd_gcd_k"};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__0 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__5_value),LEAN_SCALAR_PTR_LITERAL(80, 75, 231, 118, 66, 61, 134, 150)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__1_value_aux_1),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__6_value),LEAN_SCALAR_PTR_LITERAL(57, 190, 3, 113, 15, 121, 86, 21)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__1_value_aux_2),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 106, 38, 133, 67, 94, 41, 13)}};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__1 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__2;
static const lean_string_object l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "norm_dvd_k"};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__3 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__5_value),LEAN_SCALAR_PTR_LITERAL(80, 75, 231, 118, 66, 61, 134, 150)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__4_value_aux_1),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__6_value),LEAN_SCALAR_PTR_LITERAL(57, 190, 3, 113, 15, 121, 86, 21)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__4_value_aux_2),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__3_value),LEAN_SCALAR_PTR_LITERAL(5, 165, 25, 74, 41, 128, 38, 221)}};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__4 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__4_value;
static lean_once_cell_t l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__5;
static const lean_string_object l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "dvd_eq_false_k"};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__6 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__6_value;
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__7_value_aux_0),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__5_value),LEAN_SCALAR_PTR_LITERAL(80, 75, 231, 118, 66, 61, 134, 150)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__7_value_aux_1),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__6_value),LEAN_SCALAR_PTR_LITERAL(57, 190, 3, 113, 15, 121, 86, 21)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__7_value_aux_2),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__6_value),LEAN_SCALAR_PTR_LITERAL(117, 102, 106, 70, 60, 85, 98, 101)}};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__7 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__7_value;
static lean_once_cell_t l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__8;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Simp_Arith_Int_simpExpr_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Expr"};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpExpr_x3f___closed__0 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpExpr_x3f___closed__0_value;
static const lean_string_object l_Lean_Meta_Simp_Arith_Int_simpExpr_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "eq_of_norm_eq_k"};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpExpr_x3f___closed__1 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpExpr_x3f___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpExpr_x3f___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpExpr_x3f___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpExpr_x3f___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__5_value),LEAN_SCALAR_PTR_LITERAL(80, 75, 231, 118, 66, 61, 134, 150)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpExpr_x3f___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpExpr_x3f___closed__2_value_aux_1),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__6_value),LEAN_SCALAR_PTR_LITERAL(57, 190, 3, 113, 15, 121, 86, 21)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpExpr_x3f___closed__2_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpExpr_x3f___closed__2_value_aux_2),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpExpr_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(151, 251, 136, 155, 162, 62, 241, 107)}};
static const lean_ctor_object l_Lean_Meta_Simp_Arith_Int_simpExpr_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpExpr_x3f___closed__2_value_aux_3),((lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpExpr_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(8, 59, 192, 17, 181, 145, 15, 206)}};
static const lean_object* l_Lean_Meta_Simp_Arith_Int_simpExpr_x3f___closed__2 = (const lean_object*)&l_Lean_Meta_Simp_Arith_Int_simpExpr_x3f___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Simp_Arith_Int_simpExpr_x3f___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_Arith_Int_simpExpr_x3f___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_Arith_Int_simpExpr_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Arith_Int_simpExpr_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_Arith_Int_Simp_0__Int_Internal_Linear_Poly_gcdAll_go(lean_object* v_k_1_, lean_object* v_p_2_){
_start:
{
lean_object* v___x_3_; uint8_t v___x_4_; 
v___x_3_ = lean_unsigned_to_nat(1u);
v___x_4_ = lean_nat_dec_eq(v_k_1_, v___x_3_);
if (v___x_4_ == 0)
{
if (lean_ptr_tag(v_p_2_) == 0)
{
lean_object* v_k_5_; lean_object* v___x_6_; lean_object* v___x_7_; 
v_k_5_ = lean_ctor_get(v_p_2_, 0);
v___x_6_ = lean_nat_abs(v_k_5_);
v___x_7_ = lean_nat_gcd(v_k_1_, v___x_6_);
lean_dec(v___x_6_);
lean_dec(v_k_1_);
return v___x_7_;
}
else
{
lean_object* v_k_8_; lean_object* v_p_9_; lean_object* v___x_10_; lean_object* v___x_11_; 
v_k_8_ = lean_ctor_get(v_p_2_, 0);
v_p_9_ = lean_ctor_get(v_p_2_, 2);
v___x_10_ = lean_nat_abs(v_k_8_);
v___x_11_ = lean_nat_gcd(v_k_1_, v___x_10_);
lean_dec(v___x_10_);
lean_dec(v_k_1_);
v_k_1_ = v___x_11_;
v_p_2_ = v_p_9_;
goto _start;
}
}
else
{
return v_k_1_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_Arith_Int_Simp_0__Int_Internal_Linear_Poly_gcdAll_go___boxed(lean_object* v_k_13_, lean_object* v_p_14_){
_start:
{
lean_object* v_res_15_; 
v_res_15_ = l___private_Lean_Meta_Tactic_Simp_Arith_Int_Simp_0__Int_Internal_Linear_Poly_gcdAll_go(v_k_13_, v_p_14_);
lean_dec_ref(v_p_14_);
return v_res_15_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_gcdAll(lean_object* v_x_16_){
_start:
{
if (lean_ptr_tag(v_x_16_) == 0)
{
lean_object* v_k_17_; lean_object* v___x_18_; 
v_k_17_ = lean_ctor_get(v_x_16_, 0);
v___x_18_ = lean_nat_abs(v_k_17_);
return v___x_18_;
}
else
{
lean_object* v_k_19_; lean_object* v_p_20_; lean_object* v___x_21_; lean_object* v___x_22_; 
v_k_19_ = lean_ctor_get(v_x_16_, 0);
v_p_20_ = lean_ctor_get(v_x_16_, 2);
v___x_21_ = lean_nat_abs(v_k_19_);
v___x_22_ = l___private_Lean_Meta_Tactic_Simp_Arith_Int_Simp_0__Int_Internal_Linear_Poly_gcdAll_go(v___x_21_, v_p_20_);
return v___x_22_;
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_gcdAll___boxed(lean_object* v_x_23_){
_start:
{
lean_object* v_res_24_; 
v_res_24_ = l_Int_Internal_Linear_Poly_gcdAll(v_x_23_);
lean_dec_ref(v_x_23_);
return v_res_24_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_Arith_Int_Simp_0__Int_Internal_Linear_Poly_gcdCoeffs_x27_go(lean_object* v_k_25_, lean_object* v_p_26_){
_start:
{
lean_object* v___x_27_; uint8_t v___x_28_; 
v___x_27_ = lean_unsigned_to_nat(1u);
v___x_28_ = lean_nat_dec_eq(v_k_25_, v___x_27_);
if (v___x_28_ == 0)
{
if (lean_ptr_tag(v_p_26_) == 0)
{
return v_k_25_;
}
else
{
lean_object* v_k_29_; lean_object* v_p_30_; lean_object* v___x_31_; lean_object* v___x_32_; 
v_k_29_ = lean_ctor_get(v_p_26_, 0);
v_p_30_ = lean_ctor_get(v_p_26_, 2);
v___x_31_ = lean_nat_abs(v_k_29_);
v___x_32_ = lean_nat_gcd(v_k_25_, v___x_31_);
lean_dec(v___x_31_);
lean_dec(v_k_25_);
v_k_25_ = v___x_32_;
v_p_26_ = v_p_30_;
goto _start;
}
}
else
{
return v_k_25_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_Arith_Int_Simp_0__Int_Internal_Linear_Poly_gcdCoeffs_x27_go___boxed(lean_object* v_k_34_, lean_object* v_p_35_){
_start:
{
lean_object* v_res_36_; 
v_res_36_ = l___private_Lean_Meta_Tactic_Simp_Arith_Int_Simp_0__Int_Internal_Linear_Poly_gcdCoeffs_x27_go(v_k_34_, v_p_35_);
lean_dec_ref(v_p_35_);
return v_res_36_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_gcdCoeffs_x27(lean_object* v_x_37_){
_start:
{
if (lean_ptr_tag(v_x_37_) == 0)
{
lean_object* v___x_38_; 
v___x_38_ = lean_unsigned_to_nat(1u);
return v___x_38_;
}
else
{
lean_object* v_k_39_; lean_object* v_p_40_; lean_object* v___x_41_; lean_object* v___x_42_; 
v_k_39_ = lean_ctor_get(v_x_37_, 0);
v_p_40_ = lean_ctor_get(v_x_37_, 2);
v___x_41_ = lean_nat_abs(v_k_39_);
v___x_42_ = l___private_Lean_Meta_Tactic_Simp_Arith_Int_Simp_0__Int_Internal_Linear_Poly_gcdCoeffs_x27_go(v___x_41_, v_p_40_);
return v___x_42_;
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_gcdCoeffs_x27___boxed(lean_object* v_x_43_){
_start:
{
lean_object* v_res_44_; 
v_res_44_ = l_Int_Internal_Linear_Poly_gcdCoeffs_x27(v_x_43_);
lean_dec_ref(v_x_43_);
return v_res_44_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Meta_Simp_Arith_Int_simpEq_x3f_spec__0(lean_object* v_a_45_){
_start:
{
lean_object* v___x_46_; 
v___x_46_ = lean_nat_to_int(v_a_45_);
return v___x_46_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___lam__0(lean_object* v___x_47_, lean_object* v_snd_48_, lean_object* v_x_49_){
_start:
{
lean_object* v___x_50_; 
v___x_50_ = lean_array_get_borrowed(v___x_47_, v_snd_48_, v_x_49_);
lean_inc(v___x_50_);
return v___x_50_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___lam__0___boxed(lean_object* v___x_51_, lean_object* v_snd_52_, lean_object* v_x_53_){
_start:
{
lean_object* v_res_54_; 
v_res_54_ = l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___lam__0(v___x_51_, v_snd_52_, v_x_53_);
lean_dec(v_x_53_);
lean_dec_ref(v_snd_52_);
lean_dec_ref(v___x_51_);
return v_res_54_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__0(void){
_start:
{
lean_object* v___x_55_; lean_object* v___x_56_; 
v___x_55_ = lean_unsigned_to_nat(0u);
v___x_56_ = lean_nat_to_int(v___x_55_);
return v___x_56_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__3(void){
_start:
{
lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; 
v___x_60_ = lean_box(0);
v___x_61_ = ((lean_object*)(l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__2));
v___x_62_ = l_Lean_mkConst(v___x_61_, v___x_60_);
return v___x_62_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__9(void){
_start:
{
lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; 
v___x_72_ = lean_box(0);
v___x_73_ = ((lean_object*)(l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__8));
v___x_74_ = l_Lean_mkConst(v___x_73_, v___x_72_);
return v___x_74_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__13(void){
_start:
{
lean_object* v___x_80_; lean_object* v___x_81_; 
v___x_80_ = lean_unsigned_to_nat(0u);
v___x_81_ = l_Lean_Level_ofNat(v___x_80_);
return v___x_81_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__14(void){
_start:
{
lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; 
v___x_82_ = lean_box(0);
v___x_83_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__13, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__13_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__13);
v___x_84_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_84_, 0, v___x_83_);
lean_ctor_set(v___x_84_, 1, v___x_82_);
return v___x_84_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__15(void){
_start:
{
lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___x_87_; 
v___x_85_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__14, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__14_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__14);
v___x_86_ = ((lean_object*)(l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__12));
v___x_87_ = l_Lean_Expr_const___override(v___x_86_, v___x_85_);
return v___x_87_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__17(void){
_start:
{
lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; 
v___x_90_ = lean_box(0);
v___x_91_ = ((lean_object*)(l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__16));
v___x_92_ = l_Lean_Expr_const___override(v___x_91_, v___x_90_);
return v___x_92_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__20(void){
_start:
{
lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; 
v___x_97_ = lean_box(0);
v___x_98_ = ((lean_object*)(l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__19));
v___x_99_ = l_Lean_Expr_const___override(v___x_98_, v___x_97_);
return v___x_99_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__21(void){
_start:
{
lean_object* v___x_100_; lean_object* v___x_101_; 
v___x_100_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__0, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__0_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__0);
v___x_101_ = l_Lean_mkIntLit(v___x_100_);
return v___x_101_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__24(void){
_start:
{
lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___x_110_; 
v___x_108_ = lean_box(0);
v___x_109_ = ((lean_object*)(l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__23));
v___x_110_ = l_Lean_mkConst(v___x_109_, v___x_108_);
return v___x_110_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__27(void){
_start:
{
lean_object* v___x_117_; lean_object* v___x_118_; lean_object* v___x_119_; 
v___x_117_ = lean_box(0);
v___x_118_ = ((lean_object*)(l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__26));
v___x_119_ = l_Lean_mkConst(v___x_118_, v___x_117_);
return v___x_119_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__28(void){
_start:
{
lean_object* v___x_120_; lean_object* v___x_121_; 
v___x_120_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__0, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__0_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__0);
v___x_121_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_121_, 0, v___x_120_);
return v___x_121_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__29(void){
_start:
{
lean_object* v___x_122_; lean_object* v___x_123_; 
v___x_122_ = lean_unsigned_to_nat(1u);
v___x_123_ = lean_nat_to_int(v___x_122_);
return v___x_123_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__32(void){
_start:
{
lean_object* v___x_130_; lean_object* v___x_131_; lean_object* v___x_132_; 
v___x_130_ = lean_box(0);
v___x_131_ = ((lean_object*)(l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__31));
v___x_132_ = l_Lean_mkConst(v___x_131_, v___x_130_);
return v___x_132_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__33(void){
_start:
{
lean_object* v___x_133_; lean_object* v___x_134_; 
v___x_133_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__29, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__29_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__29);
v___x_134_ = lean_int_neg(v___x_133_);
return v___x_134_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__36(void){
_start:
{
lean_object* v___x_141_; lean_object* v___x_142_; lean_object* v___x_143_; 
v___x_141_ = lean_box(0);
v___x_142_ = ((lean_object*)(l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__35));
v___x_143_ = l_Lean_mkConst(v___x_142_, v___x_141_);
return v___x_143_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__39(void){
_start:
{
lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; 
v___x_147_ = lean_box(0);
v___x_148_ = ((lean_object*)(l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__38));
v___x_149_ = l_Lean_mkConst(v___x_148_, v___x_147_);
return v___x_149_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__42(void){
_start:
{
lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; 
v___x_156_ = lean_box(0);
v___x_157_ = ((lean_object*)(l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__41));
v___x_158_ = l_Lean_mkConst(v___x_157_, v___x_156_);
return v___x_158_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__45(void){
_start:
{
lean_object* v___x_165_; lean_object* v___x_166_; lean_object* v___x_167_; 
v___x_165_ = lean_box(0);
v___x_166_ = ((lean_object*)(l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__44));
v___x_167_ = l_Lean_mkConst(v___x_166_, v___x_165_);
return v___x_167_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_Arith_Int_simpEq_x3f(lean_object* v_e_168_, lean_object* v_a_169_, lean_object* v_a_170_, lean_object* v_a_171_, lean_object* v_a_172_){
_start:
{
lean_object* v___x_174_; lean_object* v___y_175_; uint8_t v___y_176_; 
v___x_174_ = l_Lean_instInhabitedExpr;
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Arith_Int_eqCnstr_x3f(v_e_168_, v_a_169_, v_a_170_, v_a_171_, v_a_172_);
v___y_175_ = _res.v0;
v___y_176_ = _res.v1;
}
if (v___y_176_ == 0)
{
if (lean_obj_tag(v___y_175_) == 1)
{
lean_object* v_val_177_; lean_object* v___x_179_; uint8_t v_isShared_180_; uint8_t v_isSharedCheck_431_; 
v_val_177_ = lean_ctor_get(v___y_175_, 0);
v_isSharedCheck_431_ = !lean_is_exclusive(v___y_175_);
if (v_isSharedCheck_431_ == 0)
{
v___x_179_ = v___y_175_;
v_isShared_180_ = v_isSharedCheck_431_;
goto v_resetjp_178_;
}
else
{
lean_inc(v_val_177_);
lean_dec(v___y_175_);
v___x_179_ = lean_box(0);
v_isShared_180_ = v_isSharedCheck_431_;
goto v_resetjp_178_;
}
v_resetjp_178_:
{
lean_object* v_snd_181_; lean_object* v_fst_182_; lean_object* v___x_184_; uint8_t v_isShared_185_; uint8_t v_isSharedCheck_430_; 
v_snd_181_ = lean_ctor_get(v_val_177_, 1);
v_fst_182_ = lean_ctor_get(v_val_177_, 0);
v_isSharedCheck_430_ = !lean_is_exclusive(v_val_177_);
if (v_isSharedCheck_430_ == 0)
{
v___x_184_ = v_val_177_;
v_isShared_185_ = v_isSharedCheck_430_;
goto v_resetjp_183_;
}
else
{
lean_inc(v_snd_181_);
lean_inc(v_fst_182_);
lean_dec(v_val_177_);
v___x_184_ = lean_box(0);
v_isShared_185_ = v_isSharedCheck_430_;
goto v_resetjp_183_;
}
v_resetjp_183_:
{
lean_object* v_fst_186_; lean_object* v_snd_187_; lean_object* v___x_189_; uint8_t v_isShared_190_; uint8_t v_isSharedCheck_429_; 
v_fst_186_ = lean_ctor_get(v_snd_181_, 0);
v_snd_187_ = lean_ctor_get(v_snd_181_, 1);
v_isSharedCheck_429_ = !lean_is_exclusive(v_snd_181_);
if (v_isSharedCheck_429_ == 0)
{
v___x_189_ = v_snd_181_;
v_isShared_190_ = v_isSharedCheck_429_;
goto v_resetjp_188_;
}
else
{
lean_inc(v_snd_187_);
lean_inc(v_fst_186_);
lean_dec(v_snd_181_);
v___x_189_ = lean_box(0);
v_isShared_190_ = v_isSharedCheck_429_;
goto v_resetjp_188_;
}
v_resetjp_188_:
{
lean_object* v___f_191_; lean_object* v___y_192_; uint8_t v___y_193_; 
lean_inc(v_snd_187_);
v___f_191_ = lean_alloc_closure((void*)(l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___lam__0___boxed), 3, 2);
lean_closure_set(v___f_191_, 0, v___x_174_);
lean_closure_set(v___f_191_, 1, v_snd_187_);
lean_inc(v_fst_182_);
lean_inc_ref(v___f_191_);
{
struct lean_results_1 _res = l_Int_Internal_Linear_Expr_denoteExpr___redArg(v___f_191_, v_fst_182_);
v___y_192_ = _res.v0;
v___y_193_ = _res.v1;
}
if (v___y_193_ == 0)
{
lean_object* v___y_194_; uint8_t v___y_195_; 
lean_inc(v_fst_186_);
lean_inc_ref(v___f_191_);
{
struct lean_results_1 _res = l_Int_Internal_Linear_Expr_denoteExpr___redArg(v___f_191_, v_fst_186_);
v___y_194_ = _res.v0;
v___y_195_ = _res.v1;
}
if (v___y_195_ == 0)
{
lean_object* v___x_196_; lean_object* v___y_198_; lean_object* v___y_199_; lean_object* v___y_200_; lean_object* v___y_201_; lean_object* v___y_202_; lean_object* v___y_203_; lean_object* v___y_216_; lean_object* v___y_217_; lean_object* v___y_218_; lean_object* v___y_219_; lean_object* v___y_220_; lean_object* v___y_221_; lean_object* v___y_222_; lean_object* v___x_232_; lean_object* v___x_233_; lean_object* v___y_235_; lean_object* v___y_236_; lean_object* v___y_237_; lean_object* v___y_238_; lean_object* v___y_307_; lean_object* v___y_308_; lean_object* v___y_309_; lean_object* v___y_310_; uint8_t v___x_317_; 
v___x_196_ = l_Lean_mkIntEq(v___y_192_, v___y_194_);
lean_inc(v_fst_186_);
lean_inc(v_fst_182_);
v___x_232_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_232_, 0, v_fst_182_);
lean_ctor_set(v___x_232_, 1, v_fst_186_);
v___x_233_ = l_Int_Internal_Linear_Expr_norm(v___x_232_);
lean_dec_ref_known(v___x_232_, 2);
v___x_317_ = l_Int_Internal_Linear_Poly_isUnsatEq(v___x_233_);
if (v___x_317_ == 0)
{
uint8_t v___x_318_; 
v___x_318_ = l_Int_Internal_Linear_Poly_isValidEq(v___x_233_);
if (v___x_318_ == 0)
{
if (lean_ptr_tag(v___x_233_) == 1)
{
lean_object* v_k_319_; lean_object* v_v_320_; lean_object* v_p_321_; lean_object* v___x_322_; uint8_t v___x_323_; 
v_k_319_ = lean_ctor_get(v___x_233_, 0);
v_v_320_ = lean_ctor_get(v___x_233_, 1);
v_p_321_ = lean_ctor_get(v___x_233_, 2);
lean_inc_ref(v_p_321_);
v___x_322_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__29, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__29_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__29);
v___x_323_ = lean_int_dec_eq(v_k_319_, v___x_322_);
if (v___x_323_ == 0)
{
lean_dec_ref(v_p_321_);
v___y_307_ = v_a_169_;
v___y_308_ = v_a_170_;
v___y_309_ = v_a_171_;
v___y_310_ = v_a_172_;
goto v___jp_306_;
}
else
{
if (lean_ptr_tag(v_p_321_) == 0)
{
lean_object* v_k_324_; lean_object* v___x_326_; uint8_t v_isShared_327_; uint8_t v_isSharedCheck_363_; 
lean_inc(v_v_320_);
lean_dec_ref_known(v___x_233_, 3);
lean_dec_ref(v___f_191_);
lean_del_object(v___x_189_);
lean_del_object(v___x_184_);
lean_del_object(v___x_179_);
v_k_324_ = lean_ctor_get(v_p_321_, 0);
v_isSharedCheck_363_ = !lean_is_exclusive(v_p_321_);
if (v_isSharedCheck_363_ == 0)
{
v___x_326_ = v_p_321_;
v_isShared_327_ = v_isSharedCheck_363_;
goto v_resetjp_325_;
}
else
{
lean_inc(v_k_324_);
lean_dec(v_p_321_);
v___x_326_ = lean_box(0);
v_isShared_327_ = v_isSharedCheck_363_;
goto v_resetjp_325_;
}
v_resetjp_325_:
{
lean_object* v___x_328_; lean_object* v___y_330_; lean_object* v___x_351_; lean_object* v___x_352_; uint8_t v___x_353_; 
v___x_328_ = lean_array_get_borrowed(v___x_174_, v_snd_187_, v_v_320_);
v___x_351_ = lean_int_neg(v_k_324_);
lean_dec(v_k_324_);
v___x_352_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__0, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__0_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__0);
v___x_353_ = lean_int_dec_le(v___x_352_, v___x_351_);
if (v___x_353_ == 0)
{
lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; 
v___x_354_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__15, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__15_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__15);
v___x_355_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__17, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__17_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__17);
v___x_356_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__20, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__20_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__20);
v___x_357_ = lean_int_neg(v___x_351_);
lean_dec(v___x_351_);
v___x_358_ = l_Int_toNat(v___x_357_);
lean_dec(v___x_357_);
v___x_359_ = l_Lean_instToExprInt_mkNat(v___x_358_);
v___x_360_ = l_Lean_mkApp3(v___x_354_, v___x_355_, v___x_356_, v___x_359_);
v___y_330_ = v___x_360_;
goto v___jp_329_;
}
else
{
lean_object* v___x_361_; lean_object* v___x_362_; 
v___x_361_ = l_Int_toNat(v___x_351_);
lean_dec(v___x_351_);
v___x_362_ = l_Lean_instToExprInt_mkNat(v___x_361_);
v___y_330_ = v___x_362_;
goto v___jp_329_;
}
v___jp_329_:
{
lean_object* v___x_331_; uint8_t v___x_332_; 
lean_inc_ref(v___y_330_);
lean_inc(v___x_328_);
v___x_331_ = l_Lean_mkIntEq(v___x_328_, v___y_330_);
v___x_332_ = lean_expr_eqv(v___x_331_, v___x_196_);
if (v___x_332_ == 0)
{
lean_object* v___y_333_; uint8_t v___y_334_; 
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Arith_Int_toContextExpr(v_snd_187_, v_a_169_, v_a_170_, v_a_171_, v_a_172_);
v___y_333_ = _res.v0;
v___y_334_ = _res.v1;
}
if (v___y_334_ == 0)
{
lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_345_; 
v___x_335_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__32, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__32_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__32);
v___x_336_ = l_Lean_Meta_Simp_Arith_Int_ofLinearExpr(v_fst_182_);
v___x_337_ = l_Lean_Meta_Simp_Arith_Int_ofLinearExpr(v_fst_186_);
v___x_338_ = l_Lean_mkNatLit(v_v_320_);
v___x_339_ = l_Lean_eagerReflBoolTrue;
v___x_340_ = l_Lean_mkApp6(v___x_335_, v___y_333_, v___x_336_, v___x_337_, v___x_338_, v___y_330_, v___x_339_);
lean_inc_ref(v___x_331_);
v___x_341_ = l_Lean_mkPropEq(v___x_196_, v___x_331_);
v___x_342_ = l_Lean_Meta_mkExpectedPropHint(v___x_340_, v___x_341_);
v___x_343_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_343_, 0, v___x_331_);
lean_ctor_set(v___x_343_, 1, v___x_342_);
if (v_isShared_327_ == 0)
{
lean_ctor_set_tag(v___x_326_, 1);
lean_ctor_set(v___x_326_, 0, v___x_343_);
v___x_345_ = v___x_326_;
goto v_reusejp_344_;
}
else
{
lean_object* v_reuseFailAlloc_347_; 
v_reuseFailAlloc_347_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_347_, 0, v___x_343_);
v___x_345_ = v_reuseFailAlloc_347_;
goto v_reusejp_344_;
}
v_reusejp_344_:
{
uint8_t v_tag_346_; 
v_tag_346_ = 0;
struct lean_results_1 _res = {v___x_345_, v_tag_346_};
return _res;
}
}
else
{
uint8_t v_tag_348_; 
lean_dec_ref(v___x_331_);
lean_dec_ref(v___y_330_);
lean_del_object(v___x_326_);
lean_dec(v_v_320_);
lean_dec_ref(v___x_196_);
lean_dec(v_fst_186_);
lean_dec(v_fst_182_);
v_tag_348_ = 1;
struct lean_results_1 _res = {v___y_333_, v_tag_348_};
return _res;
}
}
else
{
lean_object* v___x_349_; uint8_t v_tag_350_; 
lean_dec_ref(v___x_331_);
lean_dec_ref(v___y_330_);
lean_del_object(v___x_326_);
lean_dec(v_v_320_);
lean_dec_ref(v___x_196_);
lean_dec(v_snd_187_);
lean_dec(v_fst_186_);
lean_dec(v_fst_182_);
v___x_349_ = lean_box(0);
v_tag_350_ = 0;
struct lean_results_1 _res = {v___x_349_, v_tag_350_};
return _res;
}
}
}
}
else
{
lean_object* v_k_364_; lean_object* v_v_365_; lean_object* v_p_366_; lean_object* v___x_367_; uint8_t v___x_368_; 
v_k_364_ = lean_ctor_get(v_p_321_, 0);
lean_inc(v_k_364_);
v_v_365_ = lean_ctor_get(v_p_321_, 1);
lean_inc(v_v_365_);
v_p_366_ = lean_ctor_get(v_p_321_, 2);
lean_inc_ref(v_p_366_);
lean_dec_ref_known(v_p_321_, 3);
v___x_367_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__33, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__33_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__33);
v___x_368_ = lean_int_dec_eq(v_k_364_, v___x_367_);
lean_dec(v_k_364_);
if (v___x_368_ == 0)
{
lean_dec_ref(v_p_366_);
lean_dec(v_v_365_);
v___y_307_ = v_a_169_;
v___y_308_ = v_a_170_;
v___y_309_ = v_a_171_;
v___y_310_ = v_a_172_;
goto v___jp_306_;
}
else
{
if (lean_ptr_tag(v_p_366_) == 0)
{
lean_object* v_k_369_; lean_object* v___x_371_; uint8_t v_isShared_372_; uint8_t v_isSharedCheck_398_; 
v_k_369_ = lean_ctor_get(v_p_366_, 0);
v_isSharedCheck_398_ = !lean_is_exclusive(v_p_366_);
if (v_isSharedCheck_398_ == 0)
{
v___x_371_ = v_p_366_;
v_isShared_372_ = v_isSharedCheck_398_;
goto v_resetjp_370_;
}
else
{
lean_inc(v_k_369_);
lean_dec(v_p_366_);
v___x_371_ = lean_box(0);
v_isShared_372_ = v_isSharedCheck_398_;
goto v_resetjp_370_;
}
v_resetjp_370_:
{
lean_object* v___x_373_; uint8_t v___x_374_; 
v___x_373_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__0, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__0_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__0);
v___x_374_ = lean_int_dec_eq(v_k_369_, v___x_373_);
lean_dec(v_k_369_);
if (v___x_374_ == 0)
{
lean_del_object(v___x_371_);
lean_dec(v_v_365_);
v___y_307_ = v_a_169_;
v___y_308_ = v_a_170_;
v___y_309_ = v_a_171_;
v___y_310_ = v_a_172_;
goto v___jp_306_;
}
else
{
lean_object* v___x_375_; lean_object* v___x_376_; lean_object* v___x_377_; uint8_t v___x_378_; 
lean_inc(v_v_320_);
lean_dec_ref_known(v___x_233_, 3);
lean_dec_ref(v___f_191_);
lean_del_object(v___x_189_);
lean_del_object(v___x_184_);
lean_del_object(v___x_179_);
v___x_375_ = lean_array_get_borrowed(v___x_174_, v_snd_187_, v_v_320_);
v___x_376_ = lean_array_get_borrowed(v___x_174_, v_snd_187_, v_v_365_);
lean_inc(v___x_376_);
lean_inc(v___x_375_);
v___x_377_ = l_Lean_mkIntEq(v___x_375_, v___x_376_);
v___x_378_ = lean_expr_eqv(v___x_377_, v___x_196_);
if (v___x_378_ == 0)
{
lean_object* v___y_379_; uint8_t v___y_380_; 
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Arith_Int_toContextExpr(v_snd_187_, v_a_169_, v_a_170_, v_a_171_, v_a_172_);
v___y_379_ = _res.v0;
v___y_380_ = _res.v1;
}
if (v___y_380_ == 0)
{
lean_object* v___x_381_; lean_object* v___x_382_; lean_object* v___x_383_; lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v___x_392_; 
v___x_381_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__36, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__36_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__36);
v___x_382_ = l_Lean_Meta_Simp_Arith_Int_ofLinearExpr(v_fst_182_);
v___x_383_ = l_Lean_Meta_Simp_Arith_Int_ofLinearExpr(v_fst_186_);
v___x_384_ = l_Lean_mkNatLit(v_v_320_);
v___x_385_ = l_Lean_mkNatLit(v_v_365_);
v___x_386_ = l_Lean_eagerReflBoolTrue;
v___x_387_ = l_Lean_mkApp6(v___x_381_, v___y_379_, v___x_382_, v___x_383_, v___x_384_, v___x_385_, v___x_386_);
lean_inc_ref(v___x_377_);
v___x_388_ = l_Lean_mkPropEq(v___x_196_, v___x_377_);
v___x_389_ = l_Lean_Meta_mkExpectedPropHint(v___x_387_, v___x_388_);
v___x_390_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_390_, 0, v___x_377_);
lean_ctor_set(v___x_390_, 1, v___x_389_);
if (v_isShared_372_ == 0)
{
lean_ctor_set_tag(v___x_371_, 1);
lean_ctor_set(v___x_371_, 0, v___x_390_);
v___x_392_ = v___x_371_;
goto v_reusejp_391_;
}
else
{
lean_object* v_reuseFailAlloc_394_; 
v_reuseFailAlloc_394_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_394_, 0, v___x_390_);
v___x_392_ = v_reuseFailAlloc_394_;
goto v_reusejp_391_;
}
v_reusejp_391_:
{
uint8_t v_tag_393_; 
v_tag_393_ = 0;
struct lean_results_1 _res = {v___x_392_, v_tag_393_};
return _res;
}
}
else
{
uint8_t v_tag_395_; 
lean_dec_ref(v___x_377_);
lean_del_object(v___x_371_);
lean_dec(v_v_365_);
lean_dec(v_v_320_);
lean_dec_ref(v___x_196_);
lean_dec(v_fst_186_);
lean_dec(v_fst_182_);
v_tag_395_ = 1;
struct lean_results_1 _res = {v___y_379_, v_tag_395_};
return _res;
}
}
else
{
lean_object* v___x_396_; uint8_t v_tag_397_; 
lean_dec_ref(v___x_377_);
lean_del_object(v___x_371_);
lean_dec(v_v_365_);
lean_dec(v_v_320_);
lean_dec_ref(v___x_196_);
lean_dec(v_snd_187_);
lean_dec(v_fst_186_);
lean_dec(v_fst_182_);
v___x_396_ = lean_box(0);
v_tag_397_ = 0;
struct lean_results_1 _res = {v___x_396_, v_tag_397_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v_p_366_);
lean_dec(v_v_365_);
v___y_307_ = v_a_169_;
v___y_308_ = v_a_170_;
v___y_309_ = v_a_171_;
v___y_310_ = v_a_172_;
goto v___jp_306_;
}
}
}
}
}
else
{
v___y_307_ = v_a_169_;
v___y_308_ = v_a_170_;
v___y_309_ = v_a_171_;
v___y_310_ = v_a_172_;
goto v___jp_306_;
}
}
else
{
lean_object* v___x_399_; lean_object* v___y_400_; uint8_t v___y_401_; 
lean_dec_ref(v___x_233_);
lean_dec_ref(v___f_191_);
lean_del_object(v___x_189_);
lean_del_object(v___x_184_);
lean_del_object(v___x_179_);
v___x_399_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__39, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__39_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__39);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Arith_Int_toContextExpr(v_snd_187_, v_a_169_, v_a_170_, v_a_171_, v_a_172_);
v___y_400_ = _res.v0;
v___y_401_ = _res.v1;
}
if (v___y_401_ == 0)
{
lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v___x_404_; lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; uint8_t v_tag_411_; 
v___x_402_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__42, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__42_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__42);
v___x_403_ = l_Lean_Meta_Simp_Arith_Int_ofLinearExpr(v_fst_182_);
v___x_404_ = l_Lean_Meta_Simp_Arith_Int_ofLinearExpr(v_fst_186_);
v___x_405_ = l_Lean_eagerReflBoolTrue;
v___x_406_ = l_Lean_mkApp4(v___x_402_, v___y_400_, v___x_403_, v___x_404_, v___x_405_);
v___x_407_ = l_Lean_mkPropEq(v___x_196_, v___x_399_);
v___x_408_ = l_Lean_Meta_mkExpectedPropHint(v___x_406_, v___x_407_);
v___x_409_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_409_, 0, v___x_399_);
lean_ctor_set(v___x_409_, 1, v___x_408_);
v___x_410_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_410_, 0, v___x_409_);
v_tag_411_ = 0;
struct lean_results_1 _res = {v___x_410_, v_tag_411_};
return _res;
}
else
{
uint8_t v_tag_412_; 
lean_dec_ref(v___x_196_);
lean_dec(v_fst_186_);
lean_dec(v_fst_182_);
v_tag_412_ = 1;
struct lean_results_1 _res = {v___y_400_, v_tag_412_};
return _res;
}
}
}
else
{
lean_object* v___x_413_; lean_object* v___y_414_; uint8_t v___y_415_; 
lean_dec_ref(v___x_233_);
lean_dec_ref(v___f_191_);
lean_del_object(v___x_189_);
lean_del_object(v___x_184_);
lean_del_object(v___x_179_);
v___x_413_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__3, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__3_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__3);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Arith_Int_toContextExpr(v_snd_187_, v_a_169_, v_a_170_, v_a_171_, v_a_172_);
v___y_414_ = _res.v0;
v___y_415_ = _res.v1;
}
if (v___y_415_ == 0)
{
lean_object* v___x_416_; lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; uint8_t v_tag_425_; 
v___x_416_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__45, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__45_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__45);
v___x_417_ = l_Lean_Meta_Simp_Arith_Int_ofLinearExpr(v_fst_182_);
v___x_418_ = l_Lean_Meta_Simp_Arith_Int_ofLinearExpr(v_fst_186_);
v___x_419_ = l_Lean_eagerReflBoolTrue;
v___x_420_ = l_Lean_mkApp4(v___x_416_, v___y_414_, v___x_417_, v___x_418_, v___x_419_);
v___x_421_ = l_Lean_mkPropEq(v___x_196_, v___x_413_);
v___x_422_ = l_Lean_Meta_mkExpectedPropHint(v___x_420_, v___x_421_);
v___x_423_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_423_, 0, v___x_413_);
lean_ctor_set(v___x_423_, 1, v___x_422_);
v___x_424_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_424_, 0, v___x_423_);
v_tag_425_ = 0;
struct lean_results_1 _res = {v___x_424_, v_tag_425_};
return _res;
}
else
{
uint8_t v_tag_426_; 
lean_dec_ref(v___x_196_);
lean_dec(v_fst_186_);
lean_dec(v_fst_182_);
v_tag_426_ = 1;
struct lean_results_1 _res = {v___y_414_, v_tag_426_};
return _res;
}
}
v___jp_197_:
{
lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___x_206_; lean_object* v___x_207_; lean_object* v___x_209_; 
v___x_204_ = l_Lean_eagerReflBoolTrue;
lean_inc_ref(v___y_200_);
v___x_205_ = l_Lean_mkApp5(v___y_200_, v___y_199_, v___y_198_, v___y_202_, v___y_203_, v___x_204_);
lean_inc_ref_n(v___y_201_, 2);
v___x_206_ = l_Lean_mkPropEq(v___x_196_, v___y_201_);
v___x_207_ = l_Lean_Meta_mkExpectedPropHint(v___x_205_, v___x_206_);
if (v_isShared_190_ == 0)
{
lean_ctor_set(v___x_189_, 1, v___x_207_);
lean_ctor_set(v___x_189_, 0, v___y_201_);
v___x_209_ = v___x_189_;
goto v_reusejp_208_;
}
else
{
lean_object* v_reuseFailAlloc_214_; 
v_reuseFailAlloc_214_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_214_, 0, v___y_201_);
lean_ctor_set(v_reuseFailAlloc_214_, 1, v___x_207_);
v___x_209_ = v_reuseFailAlloc_214_;
goto v_reusejp_208_;
}
v_reusejp_208_:
{
lean_object* v___x_211_; 
if (v_isShared_180_ == 0)
{
lean_ctor_set(v___x_179_, 0, v___x_209_);
v___x_211_ = v___x_179_;
goto v_reusejp_210_;
}
else
{
lean_object* v_reuseFailAlloc_213_; 
v_reuseFailAlloc_213_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_213_, 0, v___x_209_);
v___x_211_ = v_reuseFailAlloc_213_;
goto v_reusejp_210_;
}
v_reusejp_210_:
{
uint8_t v_tag_212_; 
v_tag_212_ = 0;
struct lean_results_1 _res = {v___x_211_, v_tag_212_};
return _res;
}
}
}
v___jp_215_:
{
lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; lean_object* v___x_226_; lean_object* v___x_228_; 
v___x_223_ = l_Lean_eagerReflBoolTrue;
lean_inc_ref(v___y_219_);
v___x_224_ = l_Lean_mkApp6(v___y_219_, v___y_218_, v___y_216_, v___y_217_, v___y_221_, v___y_222_, v___x_223_);
lean_inc_ref(v___y_220_);
v___x_225_ = l_Lean_mkPropEq(v___x_196_, v___y_220_);
v___x_226_ = l_Lean_Meta_mkExpectedPropHint(v___x_224_, v___x_225_);
if (v_isShared_185_ == 0)
{
lean_ctor_set(v___x_184_, 1, v___x_226_);
lean_ctor_set(v___x_184_, 0, v___y_220_);
v___x_228_ = v___x_184_;
goto v_reusejp_227_;
}
else
{
lean_object* v_reuseFailAlloc_231_; 
v_reuseFailAlloc_231_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_231_, 0, v___y_220_);
lean_ctor_set(v_reuseFailAlloc_231_, 1, v___x_226_);
v___x_228_ = v_reuseFailAlloc_231_;
goto v_reusejp_227_;
}
v_reusejp_227_:
{
lean_object* v___x_229_; uint8_t v_tag_230_; 
v___x_229_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_229_, 0, v___x_228_);
v_tag_230_ = 0;
struct lean_results_1 _res = {v___x_229_, v_tag_230_};
return _res;
}
}
v___jp_234_:
{
lean_object* v___x_239_; lean_object* v___x_240_; uint8_t v___x_241_; 
v___x_239_ = l_Int_Internal_Linear_Poly_gcdCoeffs_x27(v___x_233_);
v___x_240_ = lean_unsigned_to_nat(1u);
v___x_241_ = lean_nat_dec_eq(v___x_239_, v___x_240_);
if (v___x_241_ == 0)
{
lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; uint8_t v___x_246_; 
v___x_242_ = l_Int_Internal_Linear_Poly_getConst(v___x_233_);
v___x_243_ = lean_nat_to_int(v___x_239_);
v___x_244_ = lean_int_emod(v___x_242_, v___x_243_);
lean_dec(v___x_242_);
v___x_245_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__0, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__0_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__0);
v___x_246_ = lean_int_dec_eq(v___x_244_, v___x_245_);
lean_dec(v___x_244_);
if (v___x_246_ == 0)
{
lean_object* v___x_247_; lean_object* v___y_248_; uint8_t v___y_249_; 
lean_dec_ref(v___x_233_);
lean_dec_ref(v___f_191_);
lean_del_object(v___x_184_);
v___x_247_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__3, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__3_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__3);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Arith_Int_toContextExpr(v_snd_187_, v___y_238_, v___y_237_, v___y_236_, v___y_235_);
v___y_248_ = _res.v0;
v___y_249_ = _res.v1;
}
if (v___y_249_ == 0)
{
lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; uint8_t v___x_253_; 
v___x_250_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__9, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__9_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__9);
v___x_251_ = l_Lean_Meta_Simp_Arith_Int_ofLinearExpr(v_fst_182_);
v___x_252_ = l_Lean_Meta_Simp_Arith_Int_ofLinearExpr(v_fst_186_);
v___x_253_ = lean_int_dec_le(v___x_245_, v___x_243_);
if (v___x_253_ == 0)
{
lean_object* v___x_254_; lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; 
v___x_254_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__15, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__15_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__15);
v___x_255_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__17, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__17_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__17);
v___x_256_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__20, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__20_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__20);
v___x_257_ = lean_int_neg(v___x_243_);
lean_dec(v___x_243_);
v___x_258_ = l_Int_toNat(v___x_257_);
lean_dec(v___x_257_);
v___x_259_ = l_Lean_instToExprInt_mkNat(v___x_258_);
v___x_260_ = l_Lean_mkApp3(v___x_254_, v___x_255_, v___x_256_, v___x_259_);
v___y_198_ = v___x_251_;
v___y_199_ = v___y_248_;
v___y_200_ = v___x_250_;
v___y_201_ = v___x_247_;
v___y_202_ = v___x_252_;
v___y_203_ = v___x_260_;
goto v___jp_197_;
}
else
{
lean_object* v___x_261_; lean_object* v___x_262_; 
v___x_261_ = l_Int_toNat(v___x_243_);
lean_dec(v___x_243_);
v___x_262_ = l_Lean_instToExprInt_mkNat(v___x_261_);
v___y_198_ = v___x_251_;
v___y_199_ = v___y_248_;
v___y_200_ = v___x_250_;
v___y_201_ = v___x_247_;
v___y_202_ = v___x_252_;
v___y_203_ = v___x_262_;
goto v___jp_197_;
}
}
else
{
uint8_t v_tag_263_; 
lean_dec(v___x_243_);
lean_dec_ref(v___x_196_);
lean_del_object(v___x_189_);
lean_dec(v_fst_186_);
lean_dec(v_fst_182_);
lean_del_object(v___x_179_);
v_tag_263_ = 1;
struct lean_results_1 _res = {v___y_248_, v_tag_263_};
return _res;
}
}
else
{
lean_object* v___x_264_; lean_object* v___y_265_; uint8_t v___y_266_; 
lean_del_object(v___x_189_);
lean_del_object(v___x_179_);
v___x_264_ = l_Int_Internal_Linear_Poly_div(v___x_243_, v___x_233_);
lean_inc_ref(v___x_264_);
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_denoteExpr___redArg(v___f_191_, v___x_264_);
v___y_265_ = _res.v0;
v___y_266_ = _res.v1;
}
if (v___y_266_ == 0)
{
lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___y_269_; uint8_t v___y_270_; 
v___x_267_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__21, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__21_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__21);
v___x_268_ = l_Lean_mkIntEq(v___y_265_, v___x_267_);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Arith_Int_toContextExpr(v_snd_187_, v___y_238_, v___y_237_, v___y_236_, v___y_235_);
v___y_269_ = _res.v0;
v___y_270_ = _res.v1;
}
if (v___y_270_ == 0)
{
lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; uint8_t v___x_275_; 
v___x_271_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__24, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__24_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__24);
v___x_272_ = l_Lean_Meta_Simp_Arith_Int_ofLinearExpr(v_fst_182_);
v___x_273_ = l_Lean_Meta_Simp_Arith_Int_ofLinearExpr(v_fst_186_);
v___x_274_ = l_Lean_Meta_Simp_Arith_Int_ofPoly(v___x_264_);
v___x_275_ = lean_int_dec_le(v___x_245_, v___x_243_);
if (v___x_275_ == 0)
{
lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_282_; 
v___x_276_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__15, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__15_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__15);
v___x_277_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__17, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__17_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__17);
v___x_278_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__20, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__20_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__20);
v___x_279_ = lean_int_neg(v___x_243_);
lean_dec(v___x_243_);
v___x_280_ = l_Int_toNat(v___x_279_);
lean_dec(v___x_279_);
v___x_281_ = l_Lean_instToExprInt_mkNat(v___x_280_);
v___x_282_ = l_Lean_mkApp3(v___x_276_, v___x_277_, v___x_278_, v___x_281_);
v___y_216_ = v___x_272_;
v___y_217_ = v___x_273_;
v___y_218_ = v___y_269_;
v___y_219_ = v___x_271_;
v___y_220_ = v___x_268_;
v___y_221_ = v___x_274_;
v___y_222_ = v___x_282_;
goto v___jp_215_;
}
else
{
lean_object* v___x_283_; lean_object* v___x_284_; 
v___x_283_ = l_Int_toNat(v___x_243_);
lean_dec(v___x_243_);
v___x_284_ = l_Lean_instToExprInt_mkNat(v___x_283_);
v___y_216_ = v___x_272_;
v___y_217_ = v___x_273_;
v___y_218_ = v___y_269_;
v___y_219_ = v___x_271_;
v___y_220_ = v___x_268_;
v___y_221_ = v___x_274_;
v___y_222_ = v___x_284_;
goto v___jp_215_;
}
}
else
{
uint8_t v_tag_285_; 
lean_dec_ref(v___x_268_);
lean_dec_ref(v___x_264_);
lean_dec(v___x_243_);
lean_dec_ref(v___x_196_);
lean_dec(v_fst_186_);
lean_del_object(v___x_184_);
lean_dec(v_fst_182_);
v_tag_285_ = 1;
struct lean_results_1 _res = {v___y_269_, v_tag_285_};
return _res;
}
}
else
{
uint8_t v_tag_286_; 
lean_dec_ref(v___x_264_);
lean_dec(v___x_243_);
lean_dec_ref(v___x_196_);
lean_dec(v_snd_187_);
lean_dec(v_fst_186_);
lean_del_object(v___x_184_);
lean_dec(v_fst_182_);
v_tag_286_ = 1;
struct lean_results_1 _res = {v___y_265_, v_tag_286_};
return _res;
}
}
}
else
{
lean_object* v___y_287_; uint8_t v___y_288_; 
lean_dec(v___x_239_);
lean_del_object(v___x_189_);
lean_del_object(v___x_184_);
lean_del_object(v___x_179_);
lean_inc_ref(v___x_233_);
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_denoteExpr___redArg(v___f_191_, v___x_233_);
v___y_287_ = _res.v0;
v___y_288_ = _res.v1;
}
if (v___y_288_ == 0)
{
lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___y_291_; uint8_t v___y_292_; 
v___x_289_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__21, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__21_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__21);
v___x_290_ = l_Lean_mkIntEq(v___y_287_, v___x_289_);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Arith_Int_toContextExpr(v_snd_187_, v___y_238_, v___y_237_, v___y_236_, v___y_235_);
v___y_291_ = _res.v0;
v___y_292_ = _res.v1;
}
if (v___y_292_ == 0)
{
lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; uint8_t v_tag_303_; 
v___x_293_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__27, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__27_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__27);
v___x_294_ = l_Lean_Meta_Simp_Arith_Int_ofLinearExpr(v_fst_182_);
v___x_295_ = l_Lean_Meta_Simp_Arith_Int_ofLinearExpr(v_fst_186_);
v___x_296_ = l_Lean_Meta_Simp_Arith_Int_ofPoly(v___x_233_);
v___x_297_ = l_Lean_eagerReflBoolTrue;
v___x_298_ = l_Lean_mkApp5(v___x_293_, v___y_291_, v___x_294_, v___x_295_, v___x_296_, v___x_297_);
lean_inc_ref(v___x_290_);
v___x_299_ = l_Lean_mkPropEq(v___x_196_, v___x_290_);
v___x_300_ = l_Lean_Meta_mkExpectedPropHint(v___x_298_, v___x_299_);
v___x_301_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_301_, 0, v___x_290_);
lean_ctor_set(v___x_301_, 1, v___x_300_);
v___x_302_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_302_, 0, v___x_301_);
v_tag_303_ = 0;
struct lean_results_1 _res = {v___x_302_, v_tag_303_};
return _res;
}
else
{
uint8_t v_tag_304_; 
lean_dec_ref(v___x_290_);
lean_dec_ref(v___x_233_);
lean_dec_ref(v___x_196_);
lean_dec(v_fst_186_);
lean_dec(v_fst_182_);
v_tag_304_ = 1;
struct lean_results_1 _res = {v___y_291_, v_tag_304_};
return _res;
}
}
else
{
uint8_t v_tag_305_; 
lean_dec_ref(v___x_233_);
lean_dec_ref(v___x_196_);
lean_dec(v_snd_187_);
lean_dec(v_fst_186_);
lean_dec(v_fst_182_);
v_tag_305_ = 1;
struct lean_results_1 _res = {v___y_287_, v_tag_305_};
return _res;
}
}
}
v___jp_306_:
{
lean_object* v___x_311_; uint8_t v___x_312_; 
lean_inc_ref(v___x_233_);
v___x_311_ = l_Int_Internal_Linear_Poly_toExpr(v___x_233_);
v___x_312_ = l_Int_Internal_Linear_instBEqExpr_beq(v___x_311_, v_fst_182_);
lean_dec_ref(v___x_311_);
if (v___x_312_ == 0)
{
v___y_235_ = v___y_310_;
v___y_236_ = v___y_309_;
v___y_237_ = v___y_308_;
v___y_238_ = v___y_307_;
goto v___jp_234_;
}
else
{
lean_object* v___x_313_; uint8_t v___x_314_; 
v___x_313_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__28, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__28_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__28);
v___x_314_ = l_Int_Internal_Linear_instBEqExpr_beq(v_fst_186_, v___x_313_);
if (v___x_314_ == 0)
{
v___y_235_ = v___y_310_;
v___y_236_ = v___y_309_;
v___y_237_ = v___y_308_;
v___y_238_ = v___y_307_;
goto v___jp_234_;
}
else
{
lean_object* v___x_315_; uint8_t v_tag_316_; 
lean_dec_ref(v___x_233_);
lean_dec_ref(v___x_196_);
lean_dec_ref(v___f_191_);
lean_del_object(v___x_189_);
lean_dec(v_snd_187_);
lean_dec(v_fst_186_);
lean_del_object(v___x_184_);
lean_dec(v_fst_182_);
lean_del_object(v___x_179_);
v___x_315_ = lean_box(0);
v_tag_316_ = 0;
struct lean_results_1 _res = {v___x_315_, v_tag_316_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_427_; 
lean_dec(v___y_192_);
lean_dec_ref(v___f_191_);
lean_del_object(v___x_189_);
lean_dec(v_snd_187_);
lean_dec(v_fst_186_);
lean_del_object(v___x_184_);
lean_dec(v_fst_182_);
lean_del_object(v___x_179_);
v_tag_427_ = 1;
struct lean_results_1 _res = {v___y_194_, v_tag_427_};
return _res;
}
}
else
{
uint8_t v_tag_428_; 
lean_dec_ref(v___f_191_);
lean_del_object(v___x_189_);
lean_dec(v_snd_187_);
lean_dec(v_fst_186_);
lean_del_object(v___x_184_);
lean_dec(v_fst_182_);
lean_del_object(v___x_179_);
v_tag_428_ = 1;
struct lean_results_1 _res = {v___y_192_, v_tag_428_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_432_; uint8_t v_tag_433_; 
lean_dec(v___y_175_);
v___x_432_ = lean_box(0);
v_tag_433_ = 0;
struct lean_results_1 _res = {v___x_432_, v_tag_433_};
return _res;
}
}
else
{
uint8_t v_tag_434_; 
v_tag_434_ = 1;
struct lean_results_1 _res = {v___y_175_, v_tag_434_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___boxed(lean_object* v_e_435_, lean_object* v_a_436_, lean_object* v_a_437_, lean_object* v_a_438_, lean_object* v_a_439_, lean_object* v_a_440_){
_start:
{
lean_object* v_res_441_; 
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Arith_Int_simpEq_x3f(v_e_435_, v_a_436_, v_a_437_, v_a_438_, v_a_439_);
v_res_441_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_441_, 0, _res.v0);
}
lean_dec(v_a_439_);
lean_dec_ref(v_a_438_);
lean_dec(v_a_437_);
lean_dec_ref(v_a_436_);
return v_res_441_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__2(void){
_start:
{
lean_object* v___x_448_; lean_object* v___x_449_; lean_object* v___x_450_; 
v___x_448_ = lean_box(0);
v___x_449_ = ((lean_object*)(l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__1));
v___x_450_ = l_Lean_mkConst(v___x_449_, v___x_448_);
return v___x_450_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__5(void){
_start:
{
lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; 
v___x_457_ = lean_box(0);
v___x_458_ = ((lean_object*)(l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__4));
v___x_459_ = l_Lean_mkConst(v___x_458_, v___x_457_);
return v___x_459_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__8(void){
_start:
{
lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v___x_468_; 
v___x_466_ = lean_box(0);
v___x_467_ = ((lean_object*)(l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__7));
v___x_468_ = l_Lean_mkConst(v___x_467_, v___x_466_);
return v___x_468_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__11(void){
_start:
{
lean_object* v___x_475_; lean_object* v___x_476_; lean_object* v___x_477_; 
v___x_475_ = lean_box(0);
v___x_476_ = ((lean_object*)(l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__10));
v___x_477_ = l_Lean_mkConst(v___x_476_, v___x_475_);
return v___x_477_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__14(void){
_start:
{
lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v___x_486_; 
v___x_484_ = lean_box(0);
v___x_485_ = ((lean_object*)(l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__13));
v___x_486_ = l_Lean_mkConst(v___x_485_, v___x_484_);
return v___x_486_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_Arith_Int_simpLe_x3f(lean_object* v_e_492_, uint8_t v_checkIfModified_493_, lean_object* v_a_494_, lean_object* v_a_495_, lean_object* v_a_496_, lean_object* v_a_497_){
_start:
{
lean_object* v___y_500_; lean_object* v___y_501_; lean_object* v_h_502_; lean_object* v___y_509_; lean_object* v___y_510_; lean_object* v___y_511_; lean_object* v___y_512_; lean_object* v___y_513_; lean_object* v___y_514_; lean_object* v___y_515_; lean_object* v___y_516_; lean_object* v___y_520_; lean_object* v___y_521_; lean_object* v___y_522_; lean_object* v___y_523_; lean_object* v___y_524_; lean_object* v___y_525_; lean_object* v___y_526_; lean_object* v___y_527_; lean_object* v___y_531_; lean_object* v___y_532_; lean_object* v___y_533_; lean_object* v___y_534_; lean_object* v___y_535_; lean_object* v___y_536_; lean_object* v___y_537_; lean_object* v___y_538_; lean_object* v___y_539_; uint8_t v___y_540_; lean_object* v___y_590_; lean_object* v___y_591_; lean_object* v___y_592_; lean_object* v___y_593_; lean_object* v___y_594_; lean_object* v___y_595_; lean_object* v___x_625_; uint8_t v___y_627_; lean_object* v___x_706_; uint8_t v___x_707_; 
v___x_625_ = l_Lean_instInhabitedExpr;
v___x_706_ = ((lean_object*)(l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__17));
v___x_707_ = l_Lean_Expr_isAppOf(v_e_492_, v___x_706_);
if (v___x_707_ == 0)
{
v___y_627_ = v___x_707_;
goto v___jp_626_;
}
else
{
v___y_627_ = v_checkIfModified_493_;
goto v___jp_626_;
}
v___jp_499_:
{
lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; uint8_t v_tag_507_; 
lean_inc_ref(v___y_501_);
v___x_503_ = l_Lean_mkPropEq(v___y_500_, v___y_501_);
v___x_504_ = l_Lean_Meta_mkExpectedPropHint(v_h_502_, v___x_503_);
v___x_505_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_505_, 0, v___y_501_);
lean_ctor_set(v___x_505_, 1, v___x_504_);
v___x_506_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_506_, 0, v___x_505_);
v_tag_507_ = 0;
struct lean_results_1 _res = {v___x_506_, v_tag_507_};
return _res;
}
v___jp_508_:
{
lean_object* v___x_517_; lean_object* v___x_518_; 
v___x_517_ = l_Lean_eagerReflBoolTrue;
lean_inc_ref(v___y_511_);
v___x_518_ = l_Lean_mkApp6(v___y_511_, v___y_515_, v___y_510_, v___y_513_, v___y_514_, v___y_516_, v___x_517_);
v___y_500_ = v___y_509_;
v___y_501_ = v___y_512_;
v_h_502_ = v___x_518_;
goto v___jp_499_;
}
v___jp_519_:
{
lean_object* v___x_528_; lean_object* v___x_529_; 
v___x_528_ = l_Lean_eagerReflBoolTrue;
lean_inc_ref(v___y_526_);
v___x_529_ = l_Lean_mkApp6(v___y_526_, v___y_525_, v___y_521_, v___y_522_, v___y_523_, v___y_527_, v___x_528_);
v___y_500_ = v___y_520_;
v___y_501_ = v___y_524_;
v_h_502_ = v___x_529_;
goto v___jp_499_;
}
v___jp_530_:
{
lean_object* v___x_541_; lean_object* v___y_542_; uint8_t v___y_543_; 
v___x_541_ = l_Int_Internal_Linear_Poly_div(v___y_533_, v___y_539_);
lean_inc_ref(v___x_541_);
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_denoteExpr___redArg(v___y_535_, v___x_541_);
v___y_542_ = _res.v0;
v___y_543_ = _res.v1;
}
if (v___y_543_ == 0)
{
lean_object* v___x_544_; lean_object* v___x_545_; 
v___x_544_ = l_Lean_mkIntLit(v___y_532_);
v___x_545_ = l_Lean_mkIntLE(v___y_542_, v___x_544_);
if (v___y_540_ == 0)
{
lean_object* v___y_546_; uint8_t v___y_547_; 
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Arith_Int_toContextExpr(v___y_537_, v_a_494_, v_a_495_, v_a_496_, v_a_497_);
v___y_546_ = _res.v0;
v___y_547_ = _res.v1;
}
if (v___y_547_ == 0)
{
lean_object* v___x_548_; lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; uint8_t v___x_553_; 
v___x_548_ = lean_box(0);
v___x_549_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__2, &l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__2_once, _init_l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__2);
v___x_550_ = l_Lean_Meta_Simp_Arith_Int_ofLinearExpr(v___y_536_);
v___x_551_ = l_Lean_Meta_Simp_Arith_Int_ofLinearExpr(v___y_534_);
v___x_552_ = l_Lean_Meta_Simp_Arith_Int_ofPoly(v___x_541_);
v___x_553_ = lean_int_dec_le(v___y_532_, v___y_533_);
if (v___x_553_ == 0)
{
lean_object* v___x_554_; lean_object* v___x_555_; lean_object* v___x_556_; lean_object* v___x_557_; lean_object* v___x_558_; lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; 
v___x_554_ = ((lean_object*)(l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__12));
v___x_555_ = l_Lean_Level_ofNat(v___y_538_);
v___x_556_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_556_, 0, v___x_555_);
lean_ctor_set(v___x_556_, 1, v___x_548_);
v___x_557_ = l_Lean_Expr_const___override(v___x_554_, v___x_556_);
v___x_558_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__17, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__17_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__17);
v___x_559_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__20, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__20_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__20);
v___x_560_ = lean_int_neg(v___y_533_);
lean_dec(v___y_533_);
v___x_561_ = l_Int_toNat(v___x_560_);
lean_dec(v___x_560_);
v___x_562_ = l_Lean_instToExprInt_mkNat(v___x_561_);
v___x_563_ = l_Lean_mkApp3(v___x_557_, v___x_558_, v___x_559_, v___x_562_);
v___y_520_ = v___y_531_;
v___y_521_ = v___x_550_;
v___y_522_ = v___x_551_;
v___y_523_ = v___x_552_;
v___y_524_ = v___x_545_;
v___y_525_ = v___y_546_;
v___y_526_ = v___x_549_;
v___y_527_ = v___x_563_;
goto v___jp_519_;
}
else
{
lean_object* v___x_564_; lean_object* v___x_565_; 
v___x_564_ = l_Int_toNat(v___y_533_);
lean_dec(v___y_533_);
v___x_565_ = l_Lean_instToExprInt_mkNat(v___x_564_);
v___y_520_ = v___y_531_;
v___y_521_ = v___x_550_;
v___y_522_ = v___x_551_;
v___y_523_ = v___x_552_;
v___y_524_ = v___x_545_;
v___y_525_ = v___y_546_;
v___y_526_ = v___x_549_;
v___y_527_ = v___x_565_;
goto v___jp_519_;
}
}
else
{
uint8_t v_tag_566_; 
lean_dec_ref(v___x_545_);
lean_dec_ref(v___x_541_);
lean_dec_ref(v___y_536_);
lean_dec_ref(v___y_534_);
lean_dec(v___y_533_);
lean_dec_ref(v___y_531_);
v_tag_566_ = 1;
struct lean_results_1 _res = {v___y_546_, v_tag_566_};
return _res;
}
}
else
{
lean_object* v___y_567_; uint8_t v___y_568_; 
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Arith_Int_toContextExpr(v___y_537_, v_a_494_, v_a_495_, v_a_496_, v_a_497_);
v___y_567_ = _res.v0;
v___y_568_ = _res.v1;
}
if (v___y_568_ == 0)
{
lean_object* v___x_569_; lean_object* v___x_570_; lean_object* v___x_571_; lean_object* v___x_572_; lean_object* v___x_573_; uint8_t v___x_574_; 
v___x_569_ = lean_box(0);
v___x_570_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__5, &l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__5_once, _init_l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__5);
v___x_571_ = l_Lean_Meta_Simp_Arith_Int_ofLinearExpr(v___y_536_);
v___x_572_ = l_Lean_Meta_Simp_Arith_Int_ofLinearExpr(v___y_534_);
v___x_573_ = l_Lean_Meta_Simp_Arith_Int_ofPoly(v___x_541_);
v___x_574_ = lean_int_dec_le(v___y_532_, v___y_533_);
if (v___x_574_ == 0)
{
lean_object* v___x_575_; lean_object* v___x_576_; lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; lean_object* v___x_583_; lean_object* v___x_584_; 
v___x_575_ = ((lean_object*)(l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__12));
v___x_576_ = l_Lean_Level_ofNat(v___y_538_);
v___x_577_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_577_, 0, v___x_576_);
lean_ctor_set(v___x_577_, 1, v___x_569_);
v___x_578_ = l_Lean_Expr_const___override(v___x_575_, v___x_577_);
v___x_579_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__17, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__17_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__17);
v___x_580_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__20, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__20_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__20);
v___x_581_ = lean_int_neg(v___y_533_);
lean_dec(v___y_533_);
v___x_582_ = l_Int_toNat(v___x_581_);
lean_dec(v___x_581_);
v___x_583_ = l_Lean_instToExprInt_mkNat(v___x_582_);
v___x_584_ = l_Lean_mkApp3(v___x_578_, v___x_579_, v___x_580_, v___x_583_);
v___y_509_ = v___y_531_;
v___y_510_ = v___x_571_;
v___y_511_ = v___x_570_;
v___y_512_ = v___x_545_;
v___y_513_ = v___x_572_;
v___y_514_ = v___x_573_;
v___y_515_ = v___y_567_;
v___y_516_ = v___x_584_;
goto v___jp_508_;
}
else
{
lean_object* v___x_585_; lean_object* v___x_586_; 
v___x_585_ = l_Int_toNat(v___y_533_);
lean_dec(v___y_533_);
v___x_586_ = l_Lean_instToExprInt_mkNat(v___x_585_);
v___y_509_ = v___y_531_;
v___y_510_ = v___x_571_;
v___y_511_ = v___x_570_;
v___y_512_ = v___x_545_;
v___y_513_ = v___x_572_;
v___y_514_ = v___x_573_;
v___y_515_ = v___y_567_;
v___y_516_ = v___x_586_;
goto v___jp_508_;
}
}
else
{
uint8_t v_tag_587_; 
lean_dec_ref(v___x_545_);
lean_dec_ref(v___x_541_);
lean_dec_ref(v___y_536_);
lean_dec_ref(v___y_534_);
lean_dec(v___y_533_);
lean_dec_ref(v___y_531_);
v_tag_587_ = 1;
struct lean_results_1 _res = {v___y_567_, v_tag_587_};
return _res;
}
}
}
else
{
uint8_t v_tag_588_; 
lean_dec_ref(v___x_541_);
lean_dec_ref(v___y_537_);
lean_dec_ref(v___y_536_);
lean_dec_ref(v___y_534_);
lean_dec(v___y_533_);
lean_dec_ref(v___y_531_);
v_tag_588_ = 1;
struct lean_results_1 _res = {v___y_542_, v_tag_588_};
return _res;
}
}
v___jp_589_:
{
lean_object* v___x_596_; lean_object* v___x_597_; uint8_t v___x_598_; 
v___x_596_ = l_Int_Internal_Linear_Poly_gcdCoeffs_x27(v___y_595_);
v___x_597_ = lean_unsigned_to_nat(1u);
v___x_598_ = lean_nat_dec_eq(v___x_596_, v___x_597_);
if (v___x_598_ == 0)
{
lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; uint8_t v___x_604_; 
v___x_599_ = l_Int_Internal_Linear_Poly_getConst(v___y_595_);
v___x_600_ = lean_nat_to_int(v___x_596_);
v___x_601_ = lean_int_emod(v___x_599_, v___x_600_);
lean_dec(v___x_599_);
v___x_602_ = lean_unsigned_to_nat(0u);
v___x_603_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__0, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__0_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__0);
v___x_604_ = lean_int_dec_eq(v___x_601_, v___x_603_);
lean_dec(v___x_601_);
if (v___x_604_ == 0)
{
uint8_t v___x_605_; 
v___x_605_ = 1;
v___y_531_ = v___y_590_;
v___y_532_ = v___x_603_;
v___y_533_ = v___x_600_;
v___y_534_ = v___y_591_;
v___y_535_ = v___y_592_;
v___y_536_ = v___y_594_;
v___y_537_ = v___y_593_;
v___y_538_ = v___x_602_;
v___y_539_ = v___y_595_;
v___y_540_ = v___x_605_;
goto v___jp_530_;
}
else
{
v___y_531_ = v___y_590_;
v___y_532_ = v___x_603_;
v___y_533_ = v___x_600_;
v___y_534_ = v___y_591_;
v___y_535_ = v___y_592_;
v___y_536_ = v___y_594_;
v___y_537_ = v___y_593_;
v___y_538_ = v___x_602_;
v___y_539_ = v___y_595_;
v___y_540_ = v___x_598_;
goto v___jp_530_;
}
}
else
{
lean_object* v___y_606_; uint8_t v___y_607_; 
lean_dec(v___x_596_);
lean_inc_ref(v___y_595_);
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_denoteExpr___redArg(v___y_592_, v___y_595_);
v___y_606_ = _res.v0;
v___y_607_ = _res.v1;
}
if (v___y_607_ == 0)
{
lean_object* v___x_608_; lean_object* v___x_609_; lean_object* v___y_610_; uint8_t v___y_611_; 
v___x_608_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__21, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__21_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__21);
v___x_609_ = l_Lean_mkIntLE(v___y_606_, v___x_608_);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Arith_Int_toContextExpr(v___y_593_, v_a_494_, v_a_495_, v_a_496_, v_a_497_);
v___y_610_ = _res.v0;
v___y_611_ = _res.v1;
}
if (v___y_611_ == 0)
{
lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; uint8_t v_tag_622_; 
v___x_612_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__8, &l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__8_once, _init_l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__8);
v___x_613_ = l_Lean_Meta_Simp_Arith_Int_ofLinearExpr(v___y_594_);
v___x_614_ = l_Lean_Meta_Simp_Arith_Int_ofLinearExpr(v___y_591_);
v___x_615_ = l_Lean_Meta_Simp_Arith_Int_ofPoly(v___y_595_);
v___x_616_ = l_Lean_eagerReflBoolTrue;
v___x_617_ = l_Lean_mkApp5(v___x_612_, v___y_610_, v___x_613_, v___x_614_, v___x_615_, v___x_616_);
lean_inc_ref(v___x_609_);
v___x_618_ = l_Lean_mkPropEq(v___y_590_, v___x_609_);
v___x_619_ = l_Lean_Meta_mkExpectedPropHint(v___x_617_, v___x_618_);
v___x_620_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_620_, 0, v___x_609_);
lean_ctor_set(v___x_620_, 1, v___x_619_);
v___x_621_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_621_, 0, v___x_620_);
v_tag_622_ = 0;
struct lean_results_1 _res = {v___x_621_, v_tag_622_};
return _res;
}
else
{
uint8_t v_tag_623_; 
lean_dec_ref(v___x_609_);
lean_dec_ref(v___y_595_);
lean_dec_ref(v___y_594_);
lean_dec_ref(v___y_591_);
lean_dec_ref(v___y_590_);
v_tag_623_ = 1;
struct lean_results_1 _res = {v___y_610_, v_tag_623_};
return _res;
}
}
else
{
uint8_t v_tag_624_; 
lean_dec_ref(v___y_595_);
lean_dec_ref(v___y_594_);
lean_dec_ref(v___y_593_);
lean_dec_ref(v___y_591_);
lean_dec_ref(v___y_590_);
v_tag_624_ = 1;
struct lean_results_1 _res = {v___y_606_, v_tag_624_};
return _res;
}
}
}
v___jp_626_:
{
lean_object* v___y_628_; uint8_t v___y_629_; 
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Arith_Int_leCnstr_x3f(v_e_492_, v_a_494_, v_a_495_, v_a_496_, v_a_497_);
v___y_628_ = _res.v0;
v___y_629_ = _res.v1;
}
if (v___y_629_ == 0)
{
if (lean_obj_tag(v___y_628_) == 1)
{
lean_object* v_val_630_; lean_object* v___x_632_; uint8_t v_isShared_633_; uint8_t v_isSharedCheck_702_; 
v_val_630_ = lean_ctor_get(v___y_628_, 0);
v_isSharedCheck_702_ = !lean_is_exclusive(v___y_628_);
if (v_isSharedCheck_702_ == 0)
{
v___x_632_ = v___y_628_;
v_isShared_633_ = v_isSharedCheck_702_;
goto v_resetjp_631_;
}
else
{
lean_inc(v_val_630_);
lean_dec(v___y_628_);
v___x_632_ = lean_box(0);
v_isShared_633_ = v_isSharedCheck_702_;
goto v_resetjp_631_;
}
v_resetjp_631_:
{
lean_object* v_snd_634_; lean_object* v_fst_635_; lean_object* v___x_637_; uint8_t v_isShared_638_; uint8_t v_isSharedCheck_701_; 
v_snd_634_ = lean_ctor_get(v_val_630_, 1);
v_fst_635_ = lean_ctor_get(v_val_630_, 0);
v_isSharedCheck_701_ = !lean_is_exclusive(v_val_630_);
if (v_isSharedCheck_701_ == 0)
{
v___x_637_ = v_val_630_;
v_isShared_638_ = v_isSharedCheck_701_;
goto v_resetjp_636_;
}
else
{
lean_inc(v_snd_634_);
lean_inc(v_fst_635_);
lean_dec(v_val_630_);
v___x_637_ = lean_box(0);
v_isShared_638_ = v_isSharedCheck_701_;
goto v_resetjp_636_;
}
v_resetjp_636_:
{
lean_object* v_fst_639_; lean_object* v_snd_640_; lean_object* v___x_642_; uint8_t v_isShared_643_; uint8_t v_isSharedCheck_700_; 
v_fst_639_ = lean_ctor_get(v_snd_634_, 0);
v_snd_640_ = lean_ctor_get(v_snd_634_, 1);
v_isSharedCheck_700_ = !lean_is_exclusive(v_snd_634_);
if (v_isSharedCheck_700_ == 0)
{
v___x_642_ = v_snd_634_;
v_isShared_643_ = v_isSharedCheck_700_;
goto v_resetjp_641_;
}
else
{
lean_inc(v_snd_640_);
lean_inc(v_fst_639_);
lean_dec(v_snd_634_);
v___x_642_ = lean_box(0);
v_isShared_643_ = v_isSharedCheck_700_;
goto v_resetjp_641_;
}
v_resetjp_641_:
{
lean_object* v___f_644_; lean_object* v___y_645_; uint8_t v___y_646_; 
lean_inc(v_snd_640_);
v___f_644_ = lean_alloc_closure((void*)(l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___lam__0___boxed), 3, 2);
lean_closure_set(v___f_644_, 0, v___x_625_);
lean_closure_set(v___f_644_, 1, v_snd_640_);
lean_inc(v_fst_635_);
lean_inc_ref(v___f_644_);
{
struct lean_results_1 _res = l_Int_Internal_Linear_Expr_denoteExpr___redArg(v___f_644_, v_fst_635_);
v___y_645_ = _res.v0;
v___y_646_ = _res.v1;
}
if (v___y_646_ == 0)
{
lean_object* v___y_647_; uint8_t v___y_648_; 
lean_inc(v_fst_639_);
lean_inc_ref(v___f_644_);
{
struct lean_results_1 _res = l_Int_Internal_Linear_Expr_denoteExpr___redArg(v___f_644_, v_fst_639_);
v___y_647_ = _res.v0;
v___y_648_ = _res.v1;
}
if (v___y_648_ == 0)
{
lean_object* v___x_649_; lean_object* v___x_651_; 
v___x_649_ = l_Lean_mkIntLE(v___y_645_, v___y_647_);
lean_inc(v_fst_639_);
lean_inc(v_fst_635_);
if (v_isShared_638_ == 0)
{
lean_ctor_set_tag(v___x_637_, 3);
lean_ctor_set(v___x_637_, 1, v_fst_639_);
v___x_651_ = v___x_637_;
goto v_reusejp_650_;
}
else
{
lean_object* v_reuseFailAlloc_697_; 
v_reuseFailAlloc_697_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_697_, 0, v_fst_635_);
lean_ctor_set(v_reuseFailAlloc_697_, 1, v_fst_639_);
v___x_651_ = v_reuseFailAlloc_697_;
goto v_reusejp_650_;
}
v_reusejp_650_:
{
lean_object* v___x_652_; uint8_t v___x_653_; 
v___x_652_ = l_Int_Internal_Linear_Expr_norm(v___x_651_);
lean_dec_ref(v___x_651_);
v___x_653_ = l_Int_Internal_Linear_Poly_isUnsatLe(v___x_652_);
if (v___x_653_ == 0)
{
uint8_t v___x_654_; 
v___x_654_ = l_Int_Internal_Linear_Poly_isValidLe(v___x_652_);
if (v___x_654_ == 0)
{
lean_del_object(v___x_642_);
lean_del_object(v___x_632_);
if (v___y_627_ == 0)
{
v___y_590_ = v___x_649_;
v___y_591_ = v_fst_639_;
v___y_592_ = v___f_644_;
v___y_593_ = v_snd_640_;
v___y_594_ = v_fst_635_;
v___y_595_ = v___x_652_;
goto v___jp_589_;
}
else
{
lean_object* v___x_655_; uint8_t v___x_656_; 
lean_inc_ref(v___x_652_);
v___x_655_ = l_Int_Internal_Linear_Poly_toExpr(v___x_652_);
v___x_656_ = l_Int_Internal_Linear_instBEqExpr_beq(v___x_655_, v_fst_635_);
lean_dec_ref(v___x_655_);
if (v___x_656_ == 0)
{
v___y_590_ = v___x_649_;
v___y_591_ = v_fst_639_;
v___y_592_ = v___f_644_;
v___y_593_ = v_snd_640_;
v___y_594_ = v_fst_635_;
v___y_595_ = v___x_652_;
goto v___jp_589_;
}
else
{
lean_object* v___x_657_; uint8_t v___x_658_; 
v___x_657_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__28, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__28_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__28);
v___x_658_ = l_Int_Internal_Linear_instBEqExpr_beq(v_fst_639_, v___x_657_);
if (v___x_658_ == 0)
{
v___y_590_ = v___x_649_;
v___y_591_ = v_fst_639_;
v___y_592_ = v___f_644_;
v___y_593_ = v_snd_640_;
v___y_594_ = v_fst_635_;
v___y_595_ = v___x_652_;
goto v___jp_589_;
}
else
{
lean_object* v___x_659_; uint8_t v_tag_660_; 
lean_dec_ref(v___x_652_);
lean_dec_ref(v___x_649_);
lean_dec_ref(v___f_644_);
lean_dec(v_snd_640_);
lean_dec(v_fst_639_);
lean_dec(v_fst_635_);
v___x_659_ = lean_box(0);
v_tag_660_ = 0;
struct lean_results_1 _res = {v___x_659_, v_tag_660_};
return _res;
}
}
}
}
else
{
lean_object* v___x_661_; lean_object* v___y_662_; uint8_t v___y_663_; 
lean_dec_ref(v___x_652_);
lean_dec_ref(v___f_644_);
v___x_661_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__39, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__39_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__39);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Arith_Int_toContextExpr(v_snd_640_, v_a_494_, v_a_495_, v_a_496_, v_a_497_);
v___y_662_ = _res.v0;
v___y_663_ = _res.v1;
}
if (v___y_663_ == 0)
{
lean_object* v___x_664_; lean_object* v___x_665_; lean_object* v___x_666_; lean_object* v___x_667_; lean_object* v___x_668_; lean_object* v___x_669_; lean_object* v___x_670_; lean_object* v___x_672_; 
v___x_664_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__11, &l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__11_once, _init_l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__11);
v___x_665_ = l_Lean_Meta_Simp_Arith_Int_ofLinearExpr(v_fst_635_);
v___x_666_ = l_Lean_Meta_Simp_Arith_Int_ofLinearExpr(v_fst_639_);
v___x_667_ = l_Lean_eagerReflBoolTrue;
v___x_668_ = l_Lean_mkApp4(v___x_664_, v___y_662_, v___x_665_, v___x_666_, v___x_667_);
v___x_669_ = l_Lean_mkPropEq(v___x_649_, v___x_661_);
v___x_670_ = l_Lean_Meta_mkExpectedPropHint(v___x_668_, v___x_669_);
if (v_isShared_643_ == 0)
{
lean_ctor_set(v___x_642_, 1, v___x_670_);
lean_ctor_set(v___x_642_, 0, v___x_661_);
v___x_672_ = v___x_642_;
goto v_reusejp_671_;
}
else
{
lean_object* v_reuseFailAlloc_677_; 
v_reuseFailAlloc_677_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_677_, 0, v___x_661_);
lean_ctor_set(v_reuseFailAlloc_677_, 1, v___x_670_);
v___x_672_ = v_reuseFailAlloc_677_;
goto v_reusejp_671_;
}
v_reusejp_671_:
{
lean_object* v___x_674_; 
if (v_isShared_633_ == 0)
{
lean_ctor_set(v___x_632_, 0, v___x_672_);
v___x_674_ = v___x_632_;
goto v_reusejp_673_;
}
else
{
lean_object* v_reuseFailAlloc_676_; 
v_reuseFailAlloc_676_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_676_, 0, v___x_672_);
v___x_674_ = v_reuseFailAlloc_676_;
goto v_reusejp_673_;
}
v_reusejp_673_:
{
uint8_t v_tag_675_; 
v_tag_675_ = 0;
struct lean_results_1 _res = {v___x_674_, v_tag_675_};
return _res;
}
}
}
else
{
uint8_t v_tag_678_; 
lean_dec_ref(v___x_649_);
lean_del_object(v___x_642_);
lean_dec(v_fst_639_);
lean_dec(v_fst_635_);
lean_del_object(v___x_632_);
v_tag_678_ = 1;
struct lean_results_1 _res = {v___y_662_, v_tag_678_};
return _res;
}
}
}
else
{
lean_object* v___x_679_; lean_object* v___y_680_; uint8_t v___y_681_; 
lean_dec_ref(v___x_652_);
lean_dec_ref(v___f_644_);
v___x_679_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__3, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__3_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__3);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Arith_Int_toContextExpr(v_snd_640_, v_a_494_, v_a_495_, v_a_496_, v_a_497_);
v___y_680_ = _res.v0;
v___y_681_ = _res.v1;
}
if (v___y_681_ == 0)
{
lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; lean_object* v___x_686_; lean_object* v___x_687_; lean_object* v___x_688_; lean_object* v___x_690_; 
v___x_682_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__14, &l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__14_once, _init_l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__14);
v___x_683_ = l_Lean_Meta_Simp_Arith_Int_ofLinearExpr(v_fst_635_);
v___x_684_ = l_Lean_Meta_Simp_Arith_Int_ofLinearExpr(v_fst_639_);
v___x_685_ = l_Lean_eagerReflBoolTrue;
v___x_686_ = l_Lean_mkApp4(v___x_682_, v___y_680_, v___x_683_, v___x_684_, v___x_685_);
v___x_687_ = l_Lean_mkPropEq(v___x_649_, v___x_679_);
v___x_688_ = l_Lean_Meta_mkExpectedPropHint(v___x_686_, v___x_687_);
if (v_isShared_643_ == 0)
{
lean_ctor_set(v___x_642_, 1, v___x_688_);
lean_ctor_set(v___x_642_, 0, v___x_679_);
v___x_690_ = v___x_642_;
goto v_reusejp_689_;
}
else
{
lean_object* v_reuseFailAlloc_695_; 
v_reuseFailAlloc_695_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_695_, 0, v___x_679_);
lean_ctor_set(v_reuseFailAlloc_695_, 1, v___x_688_);
v___x_690_ = v_reuseFailAlloc_695_;
goto v_reusejp_689_;
}
v_reusejp_689_:
{
lean_object* v___x_692_; 
if (v_isShared_633_ == 0)
{
lean_ctor_set(v___x_632_, 0, v___x_690_);
v___x_692_ = v___x_632_;
goto v_reusejp_691_;
}
else
{
lean_object* v_reuseFailAlloc_694_; 
v_reuseFailAlloc_694_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_694_, 0, v___x_690_);
v___x_692_ = v_reuseFailAlloc_694_;
goto v_reusejp_691_;
}
v_reusejp_691_:
{
uint8_t v_tag_693_; 
v_tag_693_ = 0;
struct lean_results_1 _res = {v___x_692_, v_tag_693_};
return _res;
}
}
}
else
{
uint8_t v_tag_696_; 
lean_dec_ref(v___x_649_);
lean_del_object(v___x_642_);
lean_dec(v_fst_639_);
lean_dec(v_fst_635_);
lean_del_object(v___x_632_);
v_tag_696_ = 1;
struct lean_results_1 _res = {v___y_680_, v_tag_696_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_698_; 
lean_dec(v___y_645_);
lean_dec_ref(v___f_644_);
lean_del_object(v___x_642_);
lean_dec(v_snd_640_);
lean_dec(v_fst_639_);
lean_del_object(v___x_637_);
lean_dec(v_fst_635_);
lean_del_object(v___x_632_);
v_tag_698_ = 1;
struct lean_results_1 _res = {v___y_647_, v_tag_698_};
return _res;
}
}
else
{
uint8_t v_tag_699_; 
lean_dec_ref(v___f_644_);
lean_del_object(v___x_642_);
lean_dec(v_snd_640_);
lean_dec(v_fst_639_);
lean_del_object(v___x_637_);
lean_dec(v_fst_635_);
lean_del_object(v___x_632_);
v_tag_699_ = 1;
struct lean_results_1 _res = {v___y_645_, v_tag_699_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_703_; uint8_t v_tag_704_; 
lean_dec(v___y_628_);
v___x_703_ = lean_box(0);
v_tag_704_ = 0;
struct lean_results_1 _res = {v___x_703_, v_tag_704_};
return _res;
}
}
else
{
uint8_t v_tag_705_; 
v_tag_705_ = 1;
struct lean_results_1 _res = {v___y_628_, v_tag_705_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___boxed(lean_object* v_e_708_, lean_object* v_checkIfModified_709_, lean_object* v_a_710_, lean_object* v_a_711_, lean_object* v_a_712_, lean_object* v_a_713_, lean_object* v_a_714_){
_start:
{
uint8_t v_checkIfModified_boxed_715_; lean_object* v_res_716_; 
v_checkIfModified_boxed_715_ = lean_unbox(v_checkIfModified_709_);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Arith_Int_simpLe_x3f(v_e_708_, v_checkIfModified_boxed_715_, v_a_710_, v_a_711_, v_a_712_, v_a_713_);
v_res_716_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_716_, 0, _res.v0);
}
lean_dec(v_a_713_);
lean_dec_ref(v_a_712_);
lean_dec(v_a_711_);
lean_dec_ref(v_a_710_);
return v_res_716_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__3(void){
_start:
{
lean_object* v___x_722_; lean_object* v___x_723_; 
v___x_722_ = lean_box(0);
v___x_723_ = l_Lean_Level_succ___override(v___x_722_);
return v___x_723_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__4(void){
_start:
{
lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v___x_726_; 
v___x_724_ = lean_box(0);
v___x_725_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__3, &l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__3_once, _init_l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__3);
v___x_726_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_726_, 0, v___x_725_);
lean_ctor_set(v___x_726_, 1, v___x_724_);
return v___x_726_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__5(void){
_start:
{
lean_object* v___x_727_; lean_object* v___x_728_; lean_object* v___x_729_; 
v___x_727_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__4, &l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__4_once, _init_l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__4);
v___x_728_ = ((lean_object*)(l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__2));
v___x_729_ = l_Lean_mkConst(v___x_728_, v___x_727_);
return v___x_729_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__6(void){
_start:
{
lean_object* v___x_730_; lean_object* v___x_731_; 
v___x_730_ = lean_box(0);
v___x_731_ = l_Lean_mkSort(v___x_730_);
return v___x_731_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__18(void){
_start:
{
lean_object* v___x_750_; lean_object* v___x_751_; 
v___x_750_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__29, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__29_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__29);
v___x_751_ = l_Lean_mkIntLit(v___x_750_);
return v___x_751_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__21(void){
_start:
{
lean_object* v___x_756_; lean_object* v___x_757_; lean_object* v___x_758_; 
v___x_756_ = lean_box(0);
v___x_757_ = ((lean_object*)(l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__20));
v___x_758_ = l_Lean_mkConst(v___x_757_, v___x_756_);
return v___x_758_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__24(void){
_start:
{
lean_object* v___x_763_; lean_object* v___x_764_; lean_object* v___x_765_; 
v___x_763_ = lean_box(0);
v___x_764_ = ((lean_object*)(l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__23));
v___x_765_ = l_Lean_mkConst(v___x_764_, v___x_763_);
return v___x_765_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__27(void){
_start:
{
lean_object* v___x_770_; lean_object* v___x_771_; lean_object* v___x_772_; 
v___x_770_ = lean_box(0);
v___x_771_ = ((lean_object*)(l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__26));
v___x_772_ = l_Lean_mkConst(v___x_771_, v___x_770_);
return v___x_772_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__30(void){
_start:
{
lean_object* v___x_777_; lean_object* v___x_778_; lean_object* v___x_779_; 
v___x_777_ = lean_box(0);
v___x_778_ = ((lean_object*)(l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__29));
v___x_779_ = l_Lean_mkConst(v___x_778_, v___x_777_);
return v___x_779_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_Arith_Int_simpRel_x3f(lean_object* v_e_780_, lean_object* v_a_781_, lean_object* v_a_782_, lean_object* v_a_783_, lean_object* v_a_784_){
_start:
{
lean_object* v_val_787_; lean_object* v_h_u2081_788_; lean_object* v___y_789_; lean_object* v___y_790_; lean_object* v___y_791_; lean_object* v___y_792_; lean_object* v___x_823_; lean_object* v___x_824_; uint8_t v___x_825_; 
v___x_823_ = ((lean_object*)(l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__8));
v___x_824_ = lean_unsigned_to_nat(1u);
v___x_825_ = l_Lean_Expr_isAppOfArity(v_e_780_, v___x_823_, v___x_824_);
if (v___x_825_ == 0)
{
uint8_t v___x_826_; 
v___x_826_ = 1;
return l_Lean_Meta_Simp_Arith_Int_simpLe_x3f(v_e_780_, v___x_826_, v_a_781_, v_a_782_, v_a_783_, v_a_784_);
}
else
{
lean_object* v___x_829_; lean_object* v___y_830_; uint8_t v___y_831_; 
v___x_829_ = l_Lean_Expr_appArg_x21(v_e_780_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v___x_829_, v_a_782_);
v___y_830_ = _res.v0;
v___y_831_ = _res.v1;
}
if (v___y_831_ == 0)
{
lean_object* v___x_832_; uint8_t v___x_833_; 
v___x_832_ = l_Lean_Expr_cleanupAnnotations(v___y_830_);
lean_dec(v___y_830_);
v___x_833_ = l_Lean_Expr_isApp(v___x_832_);
if (v___x_833_ == 0)
{
lean_dec_ref(v___x_832_);
lean_dec_ref(v_e_780_);
goto v___jp_820_;
}
else
{
lean_object* v___x_834_; uint8_t v___x_835_; 
v___x_834_ = l_Lean_Expr_appFnCleanup___redArg(v___x_832_);
v___x_835_ = l_Lean_Expr_isApp(v___x_834_);
if (v___x_835_ == 0)
{
lean_dec_ref(v___x_834_);
lean_dec_ref(v___x_832_);
lean_dec_ref(v_e_780_);
goto v___jp_820_;
}
else
{
lean_object* v___x_836_; uint8_t v___x_837_; 
v___x_836_ = l_Lean_Expr_appFnCleanup___redArg(v___x_834_);
v___x_837_ = l_Lean_Expr_isApp(v___x_836_);
if (v___x_837_ == 0)
{
lean_dec_ref(v___x_836_);
lean_dec_ref(v___x_834_);
lean_dec_ref(v___x_832_);
lean_dec_ref(v_e_780_);
goto v___jp_820_;
}
else
{
lean_object* v___x_838_; uint8_t v___x_839_; 
v___x_838_ = l_Lean_Expr_appFnCleanup___redArg(v___x_836_);
lean_dec_ref(v___x_836_);
v___x_839_ = l_Lean_Expr_isApp(v___x_838_);
if (v___x_839_ == 0)
{
lean_dec_ref(v___x_838_);
lean_dec_ref(v___x_834_);
lean_dec_ref(v___x_832_);
lean_dec_ref(v_e_780_);
goto v___jp_820_;
}
else
{
lean_object* v_arg_840_; lean_object* v_arg_841_; lean_object* v_arg_842_; lean_object* v___x_843_; lean_object* v___x_844_; uint8_t v___x_845_; 
v_arg_840_ = lean_ctor_get(v___x_832_, 1);
lean_inc_ref(v_arg_840_);
lean_dec_ref(v___x_832_);
v_arg_841_ = lean_ctor_get(v___x_834_, 1);
lean_inc_ref(v_arg_841_);
lean_dec_ref(v___x_834_);
v_arg_842_ = lean_ctor_get(v___x_838_, 1);
lean_inc_ref(v_arg_842_);
v___x_843_ = l_Lean_Expr_appFnCleanup___redArg(v___x_838_);
lean_dec_ref(v___x_838_);
v___x_844_ = ((lean_object*)(l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__11));
v___x_845_ = l_Lean_Expr_isConstOf(v___x_843_, v___x_844_);
if (v___x_845_ == 0)
{
lean_object* v___x_846_; uint8_t v___x_847_; 
v___x_846_ = ((lean_object*)(l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__14));
v___x_847_ = l_Lean_Expr_isConstOf(v___x_843_, v___x_846_);
if (v___x_847_ == 0)
{
lean_object* v___x_848_; uint8_t v___x_849_; 
v___x_848_ = ((lean_object*)(l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__17));
v___x_849_ = l_Lean_Expr_isConstOf(v___x_843_, v___x_848_);
if (v___x_849_ == 0)
{
lean_object* v___x_850_; uint8_t v___x_851_; 
v___x_850_ = ((lean_object*)(l_Lean_Meta_Simp_Arith_Int_simpLe_x3f___closed__17));
v___x_851_ = l_Lean_Expr_isConstOf(v___x_843_, v___x_850_);
lean_dec_ref(v___x_843_);
if (v___x_851_ == 0)
{
lean_dec_ref(v_arg_842_);
lean_dec_ref(v_arg_841_);
lean_dec_ref(v_arg_840_);
lean_dec_ref(v_e_780_);
goto v___jp_820_;
}
else
{
lean_object* v___y_852_; uint8_t v___y_853_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_arg_842_, v_a_782_);
v___y_852_ = _res.v0;
v___y_853_ = _res.v1;
}
if (v___y_853_ == 0)
{
lean_object* v___x_854_; lean_object* v___x_855_; uint8_t v___x_856_; 
v___x_854_ = l_Lean_Expr_cleanupAnnotations(v___y_852_);
lean_dec(v___y_852_);
v___x_855_ = ((lean_object*)(l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__16));
v___x_856_ = l_Lean_Expr_isConstOf(v___x_854_, v___x_855_);
lean_dec_ref(v___x_854_);
if (v___x_856_ == 0)
{
lean_dec_ref(v_arg_841_);
lean_dec_ref(v_arg_840_);
lean_dec_ref(v_e_780_);
goto v___jp_820_;
}
else
{
lean_object* v___x_857_; lean_object* v___x_858_; lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___x_861_; 
v___x_857_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__18, &l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__18_once, _init_l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__18);
lean_inc_ref(v_arg_840_);
v___x_858_ = l_Lean_mkIntAdd(v_arg_840_, v___x_857_);
lean_inc_ref(v_arg_841_);
v___x_859_ = l_Lean_mkIntLE(v___x_858_, v_arg_841_);
v___x_860_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__21, &l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__21_once, _init_l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__21);
v___x_861_ = l_Lean_mkAppB(v___x_860_, v_arg_841_, v_arg_840_);
v_val_787_ = v___x_859_;
v_h_u2081_788_ = v___x_861_;
v___y_789_ = v_a_781_;
v___y_790_ = v_a_782_;
v___y_791_ = v_a_783_;
v___y_792_ = v_a_784_;
goto v___jp_786_;
}
}
else
{
uint8_t v_tag_862_; 
lean_dec_ref(v_arg_841_);
lean_dec_ref(v_arg_840_);
lean_dec_ref(v_e_780_);
v_tag_862_ = 1;
struct lean_results_1 _res = {v___y_852_, v_tag_862_};
return _res;
}
}
}
else
{
lean_object* v___y_863_; uint8_t v___y_864_; 
lean_dec_ref(v___x_843_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_arg_842_, v_a_782_);
v___y_863_ = _res.v0;
v___y_864_ = _res.v1;
}
if (v___y_864_ == 0)
{
lean_object* v___x_865_; lean_object* v___x_866_; uint8_t v___x_867_; 
v___x_865_ = l_Lean_Expr_cleanupAnnotations(v___y_863_);
lean_dec(v___y_863_);
v___x_866_ = ((lean_object*)(l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__16));
v___x_867_ = l_Lean_Expr_isConstOf(v___x_865_, v___x_866_);
lean_dec_ref(v___x_865_);
if (v___x_867_ == 0)
{
lean_dec_ref(v_arg_841_);
lean_dec_ref(v_arg_840_);
lean_dec_ref(v_e_780_);
goto v___jp_820_;
}
else
{
lean_object* v___x_868_; lean_object* v___x_869_; lean_object* v___x_870_; lean_object* v___x_871_; lean_object* v___x_872_; 
v___x_868_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__18, &l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__18_once, _init_l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__18);
lean_inc_ref(v_arg_841_);
v___x_869_ = l_Lean_mkIntAdd(v_arg_841_, v___x_868_);
lean_inc_ref(v_arg_840_);
v___x_870_ = l_Lean_mkIntLE(v___x_869_, v_arg_840_);
v___x_871_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__24, &l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__24_once, _init_l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__24);
v___x_872_ = l_Lean_mkAppB(v___x_871_, v_arg_841_, v_arg_840_);
v_val_787_ = v___x_870_;
v_h_u2081_788_ = v___x_872_;
v___y_789_ = v_a_781_;
v___y_790_ = v_a_782_;
v___y_791_ = v_a_783_;
v___y_792_ = v_a_784_;
goto v___jp_786_;
}
}
else
{
uint8_t v_tag_873_; 
lean_dec_ref(v_arg_841_);
lean_dec_ref(v_arg_840_);
lean_dec_ref(v_e_780_);
v_tag_873_ = 1;
struct lean_results_1 _res = {v___y_863_, v_tag_873_};
return _res;
}
}
}
else
{
lean_object* v___y_874_; uint8_t v___y_875_; 
lean_dec_ref(v___x_843_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_arg_842_, v_a_782_);
v___y_874_ = _res.v0;
v___y_875_ = _res.v1;
}
if (v___y_875_ == 0)
{
lean_object* v___x_876_; lean_object* v___x_877_; uint8_t v___x_878_; 
v___x_876_ = l_Lean_Expr_cleanupAnnotations(v___y_874_);
lean_dec(v___y_874_);
v___x_877_ = ((lean_object*)(l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__16));
v___x_878_ = l_Lean_Expr_isConstOf(v___x_876_, v___x_877_);
lean_dec_ref(v___x_876_);
if (v___x_878_ == 0)
{
lean_dec_ref(v_arg_841_);
lean_dec_ref(v_arg_840_);
lean_dec_ref(v_e_780_);
goto v___jp_820_;
}
else
{
lean_object* v___x_879_; lean_object* v___x_880_; lean_object* v___x_881_; 
lean_inc_ref(v_arg_841_);
lean_inc_ref(v_arg_840_);
v___x_879_ = l_Lean_mkIntLE(v_arg_840_, v_arg_841_);
v___x_880_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__27, &l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__27_once, _init_l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__27);
v___x_881_ = l_Lean_mkAppB(v___x_880_, v_arg_841_, v_arg_840_);
v_val_787_ = v___x_879_;
v_h_u2081_788_ = v___x_881_;
v___y_789_ = v_a_781_;
v___y_790_ = v_a_782_;
v___y_791_ = v_a_783_;
v___y_792_ = v_a_784_;
goto v___jp_786_;
}
}
else
{
uint8_t v_tag_882_; 
lean_dec_ref(v_arg_841_);
lean_dec_ref(v_arg_840_);
lean_dec_ref(v_e_780_);
v_tag_882_ = 1;
struct lean_results_1 _res = {v___y_874_, v_tag_882_};
return _res;
}
}
}
else
{
lean_object* v___y_883_; uint8_t v___y_884_; 
lean_dec_ref(v___x_843_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_arg_842_, v_a_782_);
v___y_883_ = _res.v0;
v___y_884_ = _res.v1;
}
if (v___y_884_ == 0)
{
lean_object* v___x_885_; lean_object* v___x_886_; uint8_t v___x_887_; 
v___x_885_ = l_Lean_Expr_cleanupAnnotations(v___y_883_);
lean_dec(v___y_883_);
v___x_886_ = ((lean_object*)(l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__16));
v___x_887_ = l_Lean_Expr_isConstOf(v___x_885_, v___x_886_);
lean_dec_ref(v___x_885_);
if (v___x_887_ == 0)
{
lean_dec_ref(v_arg_841_);
lean_dec_ref(v_arg_840_);
lean_dec_ref(v_e_780_);
goto v___jp_820_;
}
else
{
lean_object* v___x_888_; lean_object* v___x_889_; lean_object* v___x_890_; 
lean_inc_ref(v_arg_840_);
lean_inc_ref(v_arg_841_);
v___x_888_ = l_Lean_mkIntLE(v_arg_841_, v_arg_840_);
v___x_889_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__30, &l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__30_once, _init_l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__30);
v___x_890_ = l_Lean_mkAppB(v___x_889_, v_arg_841_, v_arg_840_);
v_val_787_ = v___x_888_;
v_h_u2081_788_ = v___x_890_;
v___y_789_ = v_a_781_;
v___y_790_ = v_a_782_;
v___y_791_ = v_a_783_;
v___y_792_ = v_a_784_;
goto v___jp_786_;
}
}
else
{
uint8_t v_tag_891_; 
lean_dec_ref(v_arg_841_);
lean_dec_ref(v_arg_840_);
lean_dec_ref(v_e_780_);
v_tag_891_ = 1;
struct lean_results_1 _res = {v___y_883_, v_tag_891_};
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
uint8_t v_tag_892_; 
lean_dec_ref(v_e_780_);
v_tag_892_ = 1;
struct lean_results_1 _res = {v___y_830_, v_tag_892_};
return _res;
}
}
v___jp_786_:
{
uint8_t v___x_793_; lean_object* v___y_794_; uint8_t v___y_795_; 
v___x_793_ = 0;
lean_inc_ref(v_val_787_);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Arith_Int_simpLe_x3f(v_val_787_, v___x_793_, v___y_789_, v___y_790_, v___y_791_, v___y_792_);
v___y_794_ = _res.v0;
v___y_795_ = _res.v1;
}
if (v___y_795_ == 0)
{
if (lean_obj_tag(v___y_794_) == 1)
{
lean_object* v_val_796_; lean_object* v___x_798_; uint8_t v_isShared_799_; uint8_t v_isSharedCheck_816_; 
v_val_796_ = lean_ctor_get(v___y_794_, 0);
v_isSharedCheck_816_ = !lean_is_exclusive(v___y_794_);
if (v_isSharedCheck_816_ == 0)
{
v___x_798_ = v___y_794_;
v_isShared_799_ = v_isSharedCheck_816_;
goto v_resetjp_797_;
}
else
{
lean_inc(v_val_796_);
lean_dec(v___y_794_);
v___x_798_ = lean_box(0);
v_isShared_799_ = v_isSharedCheck_816_;
goto v_resetjp_797_;
}
v_resetjp_797_:
{
lean_object* v_fst_800_; lean_object* v_snd_801_; lean_object* v___x_803_; uint8_t v_isShared_804_; uint8_t v_isSharedCheck_815_; 
v_fst_800_ = lean_ctor_get(v_val_796_, 0);
v_snd_801_ = lean_ctor_get(v_val_796_, 1);
v_isSharedCheck_815_ = !lean_is_exclusive(v_val_796_);
if (v_isSharedCheck_815_ == 0)
{
v___x_803_ = v_val_796_;
v_isShared_804_ = v_isSharedCheck_815_;
goto v_resetjp_802_;
}
else
{
lean_inc(v_snd_801_);
lean_inc(v_fst_800_);
lean_dec(v_val_796_);
v___x_803_ = lean_box(0);
v_isShared_804_ = v_isSharedCheck_815_;
goto v_resetjp_802_;
}
v_resetjp_802_:
{
lean_object* v___x_805_; lean_object* v___x_806_; lean_object* v___x_807_; lean_object* v___x_809_; 
v___x_805_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__5, &l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__5_once, _init_l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__5);
v___x_806_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__6, &l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__6_once, _init_l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___closed__6);
lean_inc(v_fst_800_);
v___x_807_ = l_Lean_mkApp6(v___x_805_, v___x_806_, v_e_780_, v_val_787_, v_fst_800_, v_h_u2081_788_, v_snd_801_);
if (v_isShared_804_ == 0)
{
lean_ctor_set(v___x_803_, 1, v___x_807_);
v___x_809_ = v___x_803_;
goto v_reusejp_808_;
}
else
{
lean_object* v_reuseFailAlloc_814_; 
v_reuseFailAlloc_814_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_814_, 0, v_fst_800_);
lean_ctor_set(v_reuseFailAlloc_814_, 1, v___x_807_);
v___x_809_ = v_reuseFailAlloc_814_;
goto v_reusejp_808_;
}
v_reusejp_808_:
{
lean_object* v___x_811_; 
if (v_isShared_799_ == 0)
{
lean_ctor_set(v___x_798_, 0, v___x_809_);
v___x_811_ = v___x_798_;
goto v_reusejp_810_;
}
else
{
lean_object* v_reuseFailAlloc_813_; 
v_reuseFailAlloc_813_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_813_, 0, v___x_809_);
v___x_811_ = v_reuseFailAlloc_813_;
goto v_reusejp_810_;
}
v_reusejp_810_:
{
uint8_t v_tag_812_; 
v_tag_812_ = 0;
struct lean_results_1 _res = {v___x_811_, v_tag_812_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_817_; lean_object* v___x_818_; uint8_t v_tag_819_; 
lean_dec(v___y_794_);
lean_dec_ref(v_e_780_);
v___x_817_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_817_, 0, v_val_787_);
lean_ctor_set(v___x_817_, 1, v_h_u2081_788_);
v___x_818_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_818_, 0, v___x_817_);
v_tag_819_ = 0;
struct lean_results_1 _res = {v___x_818_, v_tag_819_};
return _res;
}
}
else
{
lean_dec_ref(v_h_u2081_788_);
lean_dec_ref(v_val_787_);
lean_dec_ref(v_e_780_);
struct lean_results_1 _res = {v___y_794_, v___y_795_};
return _res;
}
}
v___jp_820_:
{
lean_object* v___x_821_; uint8_t v_tag_822_; 
v___x_821_ = lean_box(0);
v_tag_822_ = 0;
struct lean_results_1 _res = {v___x_821_, v_tag_822_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Arith_Int_simpRel_x3f___boxed(lean_object* v_e_893_, lean_object* v_a_894_, lean_object* v_a_895_, lean_object* v_a_896_, lean_object* v_a_897_, lean_object* v_a_898_){
_start:
{
lean_object* v_res_899_; 
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Arith_Int_simpRel_x3f(v_e_893_, v_a_894_, v_a_895_, v_a_896_, v_a_897_);
v_res_899_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_899_, 0, _res.v0);
}
lean_dec(v_a_897_);
lean_dec_ref(v_a_896_);
lean_dec(v_a_895_);
lean_dec_ref(v_a_894_);
return v_res_899_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__2(void){
_start:
{
lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___x_908_; 
v___x_906_ = lean_box(0);
v___x_907_ = ((lean_object*)(l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__1));
v___x_908_ = l_Lean_mkConst(v___x_907_, v___x_906_);
return v___x_908_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__5(void){
_start:
{
lean_object* v___x_915_; lean_object* v___x_916_; lean_object* v___x_917_; 
v___x_915_ = lean_box(0);
v___x_916_ = ((lean_object*)(l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__4));
v___x_917_ = l_Lean_mkConst(v___x_916_, v___x_915_);
return v___x_917_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__8(void){
_start:
{
lean_object* v___x_924_; lean_object* v___x_925_; lean_object* v___x_926_; 
v___x_924_ = lean_box(0);
v___x_925_ = ((lean_object*)(l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__7));
v___x_926_ = l_Lean_mkConst(v___x_925_, v___x_924_);
return v___x_926_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f(lean_object* v_e_927_, lean_object* v_a_928_, lean_object* v_a_929_, lean_object* v_a_930_, lean_object* v_a_931_){
_start:
{
lean_object* v___y_934_; lean_object* v___y_935_; lean_object* v_h_936_; lean_object* v___y_943_; lean_object* v___y_944_; lean_object* v___y_945_; lean_object* v___y_946_; lean_object* v___y_947_; lean_object* v___y_948_; lean_object* v___y_949_; lean_object* v___y_950_; lean_object* v___y_951_; lean_object* v___x_954_; lean_object* v___y_955_; uint8_t v___y_956_; 
v___x_954_ = l_Lean_instInhabitedExpr;
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Arith_Int_dvdCnstr_x3f(v_e_927_, v_a_928_, v_a_929_, v_a_930_, v_a_931_);
v___y_955_ = _res.v0;
v___y_956_ = _res.v1;
}
if (v___y_956_ == 0)
{
if (lean_obj_tag(v___y_955_) == 1)
{
lean_object* v_val_957_; lean_object* v___x_959_; uint8_t v_isShared_960_; uint8_t v_isSharedCheck_1065_; 
v_val_957_ = lean_ctor_get(v___y_955_, 0);
v_isSharedCheck_1065_ = !lean_is_exclusive(v___y_955_);
if (v_isSharedCheck_1065_ == 0)
{
v___x_959_ = v___y_955_;
v_isShared_960_ = v_isSharedCheck_1065_;
goto v_resetjp_958_;
}
else
{
lean_inc(v_val_957_);
lean_dec(v___y_955_);
v___x_959_ = lean_box(0);
v_isShared_960_ = v_isSharedCheck_1065_;
goto v_resetjp_958_;
}
v_resetjp_958_:
{
lean_object* v_snd_961_; lean_object* v_fst_962_; lean_object* v_fst_963_; lean_object* v_snd_964_; lean_object* v___x_966_; uint8_t v_isShared_967_; uint8_t v_isSharedCheck_1064_; 
v_snd_961_ = lean_ctor_get(v_val_957_, 1);
lean_inc(v_snd_961_);
v_fst_962_ = lean_ctor_get(v_val_957_, 0);
lean_inc(v_fst_962_);
lean_dec(v_val_957_);
v_fst_963_ = lean_ctor_get(v_snd_961_, 0);
v_snd_964_ = lean_ctor_get(v_snd_961_, 1);
v_isSharedCheck_1064_ = !lean_is_exclusive(v_snd_961_);
if (v_isSharedCheck_1064_ == 0)
{
v___x_966_ = v_snd_961_;
v_isShared_967_ = v_isSharedCheck_1064_;
goto v_resetjp_965_;
}
else
{
lean_inc(v_snd_964_);
lean_inc(v_fst_963_);
lean_dec(v_snd_961_);
v___x_966_ = lean_box(0);
v_isShared_967_ = v_isSharedCheck_1064_;
goto v_resetjp_965_;
}
v_resetjp_965_:
{
lean_object* v___x_968_; lean_object* v___y_970_; lean_object* v___y_971_; lean_object* v___y_972_; lean_object* v___y_973_; lean_object* v___y_974_; lean_object* v___y_975_; uint8_t v___x_1003_; 
v___x_968_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__0, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__0_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__0);
v___x_1003_ = lean_int_dec_eq(v_fst_962_, v___x_968_);
if (v___x_1003_ == 0)
{
lean_object* v___f_1004_; lean_object* v___y_1005_; uint8_t v___y_1006_; 
lean_inc(v_snd_964_);
v___f_1004_ = lean_alloc_closure((void*)(l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1004_, 0, v___x_954_);
lean_closure_set(v___f_1004_, 1, v_snd_964_);
lean_inc(v_fst_963_);
lean_inc_ref(v___f_1004_);
{
struct lean_results_1 _res = l_Int_Internal_Linear_Expr_denoteExpr___redArg(v___f_1004_, v_fst_963_);
v___y_1005_ = _res.v0;
v___y_1006_ = _res.v1;
}
if (v___y_1006_ == 0)
{
lean_object* v___y_1008_; uint8_t v___x_1051_; 
v___x_1051_ = lean_int_dec_le(v___x_968_, v_fst_962_);
if (v___x_1051_ == 0)
{
lean_object* v___x_1052_; lean_object* v___x_1053_; lean_object* v___x_1054_; lean_object* v___x_1055_; lean_object* v___x_1056_; lean_object* v___x_1057_; lean_object* v___x_1058_; 
v___x_1052_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__15, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__15_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__15);
v___x_1053_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__17, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__17_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__17);
v___x_1054_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__20, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__20_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__20);
v___x_1055_ = lean_int_neg(v_fst_962_);
v___x_1056_ = l_Int_toNat(v___x_1055_);
lean_dec(v___x_1055_);
v___x_1057_ = l_Lean_instToExprInt_mkNat(v___x_1056_);
v___x_1058_ = l_Lean_mkApp3(v___x_1052_, v___x_1053_, v___x_1054_, v___x_1057_);
v___y_1008_ = v___x_1058_;
goto v___jp_1007_;
}
else
{
lean_object* v___x_1059_; lean_object* v___x_1060_; 
v___x_1059_ = l_Int_toNat(v_fst_962_);
v___x_1060_ = l_Lean_instToExprInt_mkNat(v___x_1059_);
v___y_1008_ = v___x_1060_;
goto v___jp_1007_;
}
v___jp_1007_:
{
lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1012_; lean_object* v___x_1013_; uint8_t v___x_1014_; 
lean_inc_ref(v___y_1008_);
v___x_1009_ = l_Lean_mkIntDvd(v___y_1008_, v___y_1005_);
v___x_1010_ = l_Int_Internal_Linear_Expr_norm(v_fst_963_);
lean_inc(v_fst_962_);
v___x_1011_ = l_Int_Internal_Linear_Poly_gcdCoeffs(v___x_1010_, v_fst_962_);
v___x_1012_ = l_Int_Internal_Linear_Poly_getConst(v___x_1010_);
v___x_1013_ = lean_int_emod(v___x_1012_, v___x_1011_);
lean_dec(v___x_1012_);
v___x_1014_ = lean_int_dec_eq(v___x_1013_, v___x_968_);
lean_dec(v___x_1013_);
if (v___x_1014_ == 0)
{
lean_object* v___x_1015_; lean_object* v___y_1016_; uint8_t v___y_1017_; 
lean_dec(v___x_1011_);
lean_dec_ref(v___x_1010_);
lean_dec_ref(v___f_1004_);
lean_dec(v_fst_962_);
v___x_1015_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__3, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__3_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__3);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Arith_Int_toContextExpr(v_snd_964_, v_a_928_, v_a_929_, v_a_930_, v_a_931_);
v___y_1016_ = _res.v0;
v___y_1017_ = _res.v1;
}
if (v___y_1017_ == 0)
{
lean_object* v___x_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; lean_object* v___x_1022_; lean_object* v___x_1023_; lean_object* v___x_1025_; 
v___x_1018_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__8, &l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__8_once, _init_l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__8);
v___x_1019_ = l_Lean_Meta_Simp_Arith_Int_ofLinearExpr(v_fst_963_);
v___x_1020_ = l_Lean_eagerReflBoolTrue;
v___x_1021_ = l_Lean_mkApp4(v___x_1018_, v___y_1016_, v___y_1008_, v___x_1019_, v___x_1020_);
v___x_1022_ = l_Lean_mkPropEq(v___x_1009_, v___x_1015_);
v___x_1023_ = l_Lean_Meta_mkExpectedPropHint(v___x_1021_, v___x_1022_);
if (v_isShared_967_ == 0)
{
lean_ctor_set(v___x_966_, 1, v___x_1023_);
lean_ctor_set(v___x_966_, 0, v___x_1015_);
v___x_1025_ = v___x_966_;
goto v_reusejp_1024_;
}
else
{
lean_object* v_reuseFailAlloc_1030_; 
v_reuseFailAlloc_1030_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1030_, 0, v___x_1015_);
lean_ctor_set(v_reuseFailAlloc_1030_, 1, v___x_1023_);
v___x_1025_ = v_reuseFailAlloc_1030_;
goto v_reusejp_1024_;
}
v_reusejp_1024_:
{
lean_object* v___x_1027_; 
if (v_isShared_960_ == 0)
{
lean_ctor_set(v___x_959_, 0, v___x_1025_);
v___x_1027_ = v___x_959_;
goto v_reusejp_1026_;
}
else
{
lean_object* v_reuseFailAlloc_1029_; 
v_reuseFailAlloc_1029_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1029_, 0, v___x_1025_);
v___x_1027_ = v_reuseFailAlloc_1029_;
goto v_reusejp_1026_;
}
v_reusejp_1026_:
{
uint8_t v_tag_1028_; 
v_tag_1028_ = 0;
struct lean_results_1 _res = {v___x_1027_, v_tag_1028_};
return _res;
}
}
}
else
{
uint8_t v_tag_1031_; 
lean_dec_ref(v___x_1009_);
lean_dec_ref(v___y_1008_);
lean_del_object(v___x_966_);
lean_dec(v_fst_963_);
lean_del_object(v___x_959_);
v_tag_1031_ = 1;
struct lean_results_1 _res = {v___y_1016_, v_tag_1031_};
return _res;
}
}
else
{
lean_object* v___x_1032_; lean_object* v___x_1033_; uint8_t v___x_1034_; 
lean_del_object(v___x_966_);
lean_del_object(v___x_959_);
v___x_1032_ = l_Int_Internal_Linear_Poly_div(v___x_1011_, v___x_1010_);
lean_inc_ref(v___x_1032_);
v___x_1033_ = l_Int_Internal_Linear_Poly_toExpr(v___x_1032_);
v___x_1034_ = l_Int_Internal_Linear_instBEqExpr_beq(v_fst_963_, v___x_1033_);
lean_dec_ref(v___x_1033_);
if (v___x_1034_ == 0)
{
lean_object* v___x_1035_; lean_object* v___y_1036_; uint8_t v___y_1037_; 
v___x_1035_ = lean_int_ediv(v_fst_962_, v___x_1011_);
lean_dec(v_fst_962_);
lean_inc_ref(v___x_1032_);
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_denoteExpr___redArg(v___f_1004_, v___x_1032_);
v___y_1036_ = _res.v0;
v___y_1037_ = _res.v1;
}
if (v___y_1037_ == 0)
{
uint8_t v___x_1038_; 
v___x_1038_ = lean_int_dec_le(v___x_968_, v___x_1035_);
if (v___x_1038_ == 0)
{
lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; lean_object* v___x_1044_; lean_object* v___x_1045_; 
v___x_1039_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__15, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__15_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__15);
v___x_1040_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__17, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__17_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__17);
v___x_1041_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__20, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__20_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__20);
v___x_1042_ = lean_int_neg(v___x_1035_);
lean_dec(v___x_1035_);
v___x_1043_ = l_Int_toNat(v___x_1042_);
lean_dec(v___x_1042_);
v___x_1044_ = l_Lean_instToExprInt_mkNat(v___x_1043_);
v___x_1045_ = l_Lean_mkApp3(v___x_1039_, v___x_1040_, v___x_1041_, v___x_1044_);
v___y_970_ = v___x_1011_;
v___y_971_ = v___y_1036_;
v___y_972_ = v___x_1032_;
v___y_973_ = v___y_1008_;
v___y_974_ = v___x_1009_;
v___y_975_ = v___x_1045_;
goto v___jp_969_;
}
else
{
lean_object* v___x_1046_; lean_object* v___x_1047_; 
v___x_1046_ = l_Int_toNat(v___x_1035_);
lean_dec(v___x_1035_);
v___x_1047_ = l_Lean_instToExprInt_mkNat(v___x_1046_);
v___y_970_ = v___x_1011_;
v___y_971_ = v___y_1036_;
v___y_972_ = v___x_1032_;
v___y_973_ = v___y_1008_;
v___y_974_ = v___x_1009_;
v___y_975_ = v___x_1047_;
goto v___jp_969_;
}
}
else
{
uint8_t v_tag_1048_; 
lean_dec(v___x_1035_);
lean_dec_ref(v___x_1032_);
lean_dec(v___x_1011_);
lean_dec_ref(v___x_1009_);
lean_dec_ref(v___y_1008_);
lean_dec(v_snd_964_);
lean_dec(v_fst_963_);
v_tag_1048_ = 1;
struct lean_results_1 _res = {v___y_1036_, v_tag_1048_};
return _res;
}
}
else
{
lean_object* v___x_1049_; uint8_t v_tag_1050_; 
lean_dec_ref(v___x_1032_);
lean_dec(v___x_1011_);
lean_dec_ref(v___x_1009_);
lean_dec_ref(v___y_1008_);
lean_dec_ref(v___f_1004_);
lean_dec(v_snd_964_);
lean_dec(v_fst_963_);
lean_dec(v_fst_962_);
v___x_1049_ = lean_box(0);
v_tag_1050_ = 0;
struct lean_results_1 _res = {v___x_1049_, v_tag_1050_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1061_; 
lean_dec_ref(v___f_1004_);
lean_del_object(v___x_966_);
lean_dec(v_snd_964_);
lean_dec(v_fst_963_);
lean_dec(v_fst_962_);
lean_del_object(v___x_959_);
v_tag_1061_ = 1;
struct lean_results_1 _res = {v___y_1005_, v_tag_1061_};
return _res;
}
}
else
{
lean_object* v___x_1062_; uint8_t v_tag_1063_; 
lean_del_object(v___x_966_);
lean_dec(v_snd_964_);
lean_dec(v_fst_963_);
lean_dec(v_fst_962_);
lean_del_object(v___x_959_);
v___x_1062_ = lean_box(0);
v_tag_1063_ = 0;
struct lean_results_1 _res = {v___x_1062_, v_tag_1063_};
return _res;
}
v___jp_969_:
{
lean_object* v___x_976_; lean_object* v___x_977_; uint8_t v___x_978_; 
lean_inc_ref(v___y_975_);
v___x_976_ = l_Lean_mkIntDvd(v___y_975_, v___y_971_);
v___x_977_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__29, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__29_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__29);
v___x_978_ = lean_int_dec_eq(v___y_970_, v___x_977_);
if (v___x_978_ == 0)
{
lean_object* v___y_979_; uint8_t v___y_980_; 
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Arith_Int_toContextExpr(v_snd_964_, v_a_928_, v_a_929_, v_a_930_, v_a_931_);
v___y_979_ = _res.v0;
v___y_980_ = _res.v1;
}
if (v___y_980_ == 0)
{
lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; uint8_t v___x_984_; 
v___x_981_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__2, &l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__2_once, _init_l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__2);
v___x_982_ = l_Lean_Meta_Simp_Arith_Int_ofLinearExpr(v_fst_963_);
v___x_983_ = l_Lean_Meta_Simp_Arith_Int_ofPoly(v___y_972_);
v___x_984_ = lean_int_dec_le(v___x_968_, v___y_970_);
if (v___x_984_ == 0)
{
lean_object* v___x_985_; lean_object* v___x_986_; lean_object* v___x_987_; lean_object* v___x_988_; lean_object* v___x_989_; lean_object* v___x_990_; lean_object* v___x_991_; 
v___x_985_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__15, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__15_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__15);
v___x_986_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__17, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__17_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__17);
v___x_987_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__20, &l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__20_once, _init_l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___closed__20);
v___x_988_ = lean_int_neg(v___y_970_);
lean_dec(v___y_970_);
v___x_989_ = l_Int_toNat(v___x_988_);
lean_dec(v___x_988_);
v___x_990_ = l_Lean_instToExprInt_mkNat(v___x_989_);
v___x_991_ = l_Lean_mkApp3(v___x_985_, v___x_986_, v___x_987_, v___x_990_);
v___y_943_ = v___y_975_;
v___y_944_ = v___x_976_;
v___y_945_ = v___y_979_;
v___y_946_ = v___x_983_;
v___y_947_ = v___x_981_;
v___y_948_ = v___y_973_;
v___y_949_ = v___x_982_;
v___y_950_ = v___y_974_;
v___y_951_ = v___x_991_;
goto v___jp_942_;
}
else
{
lean_object* v___x_992_; lean_object* v___x_993_; 
v___x_992_ = l_Int_toNat(v___y_970_);
lean_dec(v___y_970_);
v___x_993_ = l_Lean_instToExprInt_mkNat(v___x_992_);
v___y_943_ = v___y_975_;
v___y_944_ = v___x_976_;
v___y_945_ = v___y_979_;
v___y_946_ = v___x_983_;
v___y_947_ = v___x_981_;
v___y_948_ = v___y_973_;
v___y_949_ = v___x_982_;
v___y_950_ = v___y_974_;
v___y_951_ = v___x_993_;
goto v___jp_942_;
}
}
else
{
uint8_t v_tag_994_; 
lean_dec_ref(v___x_976_);
lean_dec_ref(v___y_975_);
lean_dec_ref(v___y_974_);
lean_dec_ref(v___y_973_);
lean_dec_ref(v___y_972_);
lean_dec(v___y_970_);
lean_dec(v_fst_963_);
v_tag_994_ = 1;
struct lean_results_1 _res = {v___y_979_, v_tag_994_};
return _res;
}
}
else
{
lean_object* v___y_995_; uint8_t v___y_996_; 
lean_dec_ref(v___y_975_);
lean_dec(v___y_970_);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Arith_Int_toContextExpr(v_snd_964_, v_a_928_, v_a_929_, v_a_930_, v_a_931_);
v___y_995_ = _res.v0;
v___y_996_ = _res.v1;
}
if (v___y_996_ == 0)
{
lean_object* v___x_997_; lean_object* v___x_998_; lean_object* v___x_999_; lean_object* v___x_1000_; lean_object* v___x_1001_; 
v___x_997_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__5, &l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__5_once, _init_l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___closed__5);
v___x_998_ = l_Lean_Meta_Simp_Arith_Int_ofLinearExpr(v_fst_963_);
v___x_999_ = l_Lean_Meta_Simp_Arith_Int_ofPoly(v___y_972_);
v___x_1000_ = l_Lean_eagerReflBoolTrue;
v___x_1001_ = l_Lean_mkApp5(v___x_997_, v___y_995_, v___y_973_, v___x_998_, v___x_999_, v___x_1000_);
v___y_934_ = v___x_976_;
v___y_935_ = v___y_974_;
v_h_936_ = v___x_1001_;
goto v___jp_933_;
}
else
{
uint8_t v_tag_1002_; 
lean_dec_ref(v___x_976_);
lean_dec_ref(v___y_974_);
lean_dec_ref(v___y_973_);
lean_dec_ref(v___y_972_);
lean_dec(v_fst_963_);
v_tag_1002_ = 1;
struct lean_results_1 _res = {v___y_995_, v_tag_1002_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v___x_1066_; uint8_t v_tag_1067_; 
lean_dec(v___y_955_);
v___x_1066_ = lean_box(0);
v_tag_1067_ = 0;
struct lean_results_1 _res = {v___x_1066_, v_tag_1067_};
return _res;
}
}
else
{
uint8_t v_tag_1068_; 
v_tag_1068_ = 1;
struct lean_results_1 _res = {v___y_955_, v_tag_1068_};
return _res;
}
v___jp_933_:
{
lean_object* v___x_937_; lean_object* v___x_938_; lean_object* v___x_939_; lean_object* v___x_940_; uint8_t v_tag_941_; 
lean_inc_ref(v___y_934_);
v___x_937_ = l_Lean_mkPropEq(v___y_935_, v___y_934_);
v___x_938_ = l_Lean_Meta_mkExpectedPropHint(v_h_936_, v___x_937_);
v___x_939_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_939_, 0, v___y_934_);
lean_ctor_set(v___x_939_, 1, v___x_938_);
v___x_940_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_940_, 0, v___x_939_);
v_tag_941_ = 0;
struct lean_results_1 _res = {v___x_940_, v_tag_941_};
return _res;
}
v___jp_942_:
{
lean_object* v___x_952_; lean_object* v___x_953_; 
v___x_952_ = l_Lean_eagerReflBoolTrue;
lean_inc_ref(v___y_947_);
v___x_953_ = l_Lean_mkApp7(v___y_947_, v___y_945_, v___y_948_, v___y_949_, v___y_943_, v___y_946_, v___y_951_, v___x_952_);
v___y_934_ = v___y_944_;
v___y_935_ = v___y_950_;
v_h_936_ = v___x_953_;
goto v___jp_933_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f___boxed(lean_object* v_e_1069_, lean_object* v_a_1070_, lean_object* v_a_1071_, lean_object* v_a_1072_, lean_object* v_a_1073_, lean_object* v_a_1074_){
_start:
{
lean_object* v_res_1075_; 
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Arith_Int_simpDvd_x3f(v_e_1069_, v_a_1070_, v_a_1071_, v_a_1072_, v_a_1073_);
v_res_1075_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1075_, 0, _res.v0);
}
lean_dec(v_a_1073_);
lean_dec_ref(v_a_1072_);
lean_dec(v_a_1071_);
lean_dec_ref(v_a_1070_);
return v_res_1075_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_Arith_Int_simpExpr_x3f___closed__3(void){
_start:
{
lean_object* v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; 
v___x_1084_ = lean_box(0);
v___x_1085_ = ((lean_object*)(l_Lean_Meta_Simp_Arith_Int_simpExpr_x3f___closed__2));
v___x_1086_ = l_Lean_mkConst(v___x_1085_, v___x_1084_);
return v___x_1086_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_Arith_Int_simpExpr_x3f(lean_object* v_lhs_1087_, lean_object* v_a_1088_, lean_object* v_a_1089_, lean_object* v_a_1090_, lean_object* v_a_1091_){
_start:
{
lean_object* v___x_1093_; lean_object* v___y_1094_; uint8_t v___y_1095_; 
v___x_1093_ = l_Lean_instInhabitedExpr;
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Arith_Int_toLinearExpr(v_lhs_1087_, v_a_1088_, v_a_1089_, v_a_1090_, v_a_1091_);
v___y_1094_ = _res.v0;
v___y_1095_ = _res.v1;
}
if (v___y_1095_ == 0)
{
lean_object* v_fst_1096_; lean_object* v_snd_1097_; lean_object* v___x_1099_; uint8_t v_isShared_1100_; uint8_t v_isSharedCheck_1128_; 
v_fst_1096_ = lean_ctor_get(v___y_1094_, 0);
v_snd_1097_ = lean_ctor_get(v___y_1094_, 1);
v_isSharedCheck_1128_ = !lean_is_exclusive(v___y_1094_);
if (v_isSharedCheck_1128_ == 0)
{
v___x_1099_ = v___y_1094_;
v_isShared_1100_ = v_isSharedCheck_1128_;
goto v_resetjp_1098_;
}
else
{
lean_inc(v_snd_1097_);
lean_inc(v_fst_1096_);
lean_dec(v___y_1094_);
v___x_1099_ = lean_box(0);
v_isShared_1100_ = v_isSharedCheck_1128_;
goto v_resetjp_1098_;
}
v_resetjp_1098_:
{
lean_object* v___x_1101_; lean_object* v___x_1102_; uint8_t v___x_1103_; 
v___x_1101_ = l_Int_Internal_Linear_Expr_norm(v_fst_1096_);
lean_inc_ref(v___x_1101_);
v___x_1102_ = l_Int_Internal_Linear_Poly_toExpr(v___x_1101_);
v___x_1103_ = l_Int_Internal_Linear_instBEqExpr_beq(v_fst_1096_, v___x_1102_);
lean_dec_ref(v___x_1102_);
if (v___x_1103_ == 0)
{
lean_object* v___f_1104_; lean_object* v___y_1105_; uint8_t v___y_1106_; 
lean_inc(v_snd_1097_);
v___f_1104_ = lean_alloc_closure((void*)(l_Lean_Meta_Simp_Arith_Int_simpEq_x3f___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1104_, 0, v___x_1093_);
lean_closure_set(v___f_1104_, 1, v_snd_1097_);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Arith_Int_toContextExpr(v_snd_1097_, v_a_1088_, v_a_1089_, v_a_1090_, v_a_1091_);
v___y_1105_ = _res.v0;
v___y_1106_ = _res.v1;
}
if (v___y_1106_ == 0)
{
lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v___y_1112_; uint8_t v___y_1113_; 
v___x_1107_ = lean_obj_once(&l_Lean_Meta_Simp_Arith_Int_simpExpr_x3f___closed__3, &l_Lean_Meta_Simp_Arith_Int_simpExpr_x3f___closed__3_once, _init_l_Lean_Meta_Simp_Arith_Int_simpExpr_x3f___closed__3);
lean_inc(v_fst_1096_);
v___x_1108_ = l_Lean_Meta_Simp_Arith_Int_ofLinearExpr(v_fst_1096_);
lean_inc_ref(v___x_1101_);
v___x_1109_ = l_Lean_Meta_Simp_Arith_Int_ofPoly(v___x_1101_);
v___x_1110_ = l_Lean_eagerReflBoolTrue;
v___x_1111_ = l_Lean_mkApp4(v___x_1107_, v___y_1105_, v___x_1108_, v___x_1109_, v___x_1110_);
lean_inc_ref(v___f_1104_);
{
struct lean_results_1 _res = l_Int_Internal_Linear_Expr_denoteExpr___redArg(v___f_1104_, v_fst_1096_);
v___y_1112_ = _res.v0;
v___y_1113_ = _res.v1;
}
if (v___y_1113_ == 0)
{
lean_object* v___y_1114_; uint8_t v___y_1115_; 
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_denoteExpr___redArg(v___f_1104_, v___x_1101_);
v___y_1114_ = _res.v0;
v___y_1115_ = _res.v1;
}
if (v___y_1115_ == 0)
{
lean_object* v___x_1116_; lean_object* v___x_1117_; lean_object* v___x_1119_; 
lean_inc(v___y_1114_);
v___x_1116_ = l_Lean_mkIntEq(v___y_1112_, v___y_1114_);
v___x_1117_ = l_Lean_Meta_mkExpectedPropHint(v___x_1111_, v___x_1116_);
if (v_isShared_1100_ == 0)
{
lean_ctor_set(v___x_1099_, 1, v___x_1117_);
lean_ctor_set(v___x_1099_, 0, v___y_1114_);
v___x_1119_ = v___x_1099_;
goto v_reusejp_1118_;
}
else
{
lean_object* v_reuseFailAlloc_1122_; 
v_reuseFailAlloc_1122_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1122_, 0, v___y_1114_);
lean_ctor_set(v_reuseFailAlloc_1122_, 1, v___x_1117_);
v___x_1119_ = v_reuseFailAlloc_1122_;
goto v_reusejp_1118_;
}
v_reusejp_1118_:
{
lean_object* v___x_1120_; uint8_t v_tag_1121_; 
v___x_1120_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1120_, 0, v___x_1119_);
v_tag_1121_ = 0;
struct lean_results_1 _res = {v___x_1120_, v_tag_1121_};
return _res;
}
}
else
{
uint8_t v_tag_1123_; 
lean_dec(v___y_1112_);
lean_dec_ref(v___x_1111_);
lean_del_object(v___x_1099_);
v_tag_1123_ = 1;
struct lean_results_1 _res = {v___y_1114_, v_tag_1123_};
return _res;
}
}
else
{
uint8_t v_tag_1124_; 
lean_dec_ref(v___x_1111_);
lean_dec_ref(v___f_1104_);
lean_dec_ref(v___x_1101_);
lean_del_object(v___x_1099_);
v_tag_1124_ = 1;
struct lean_results_1 _res = {v___y_1112_, v_tag_1124_};
return _res;
}
}
else
{
uint8_t v_tag_1125_; 
lean_dec_ref(v___f_1104_);
lean_dec_ref(v___x_1101_);
lean_del_object(v___x_1099_);
lean_dec(v_fst_1096_);
v_tag_1125_ = 1;
struct lean_results_1 _res = {v___y_1105_, v_tag_1125_};
return _res;
}
}
else
{
lean_object* v___x_1126_; uint8_t v_tag_1127_; 
lean_dec_ref(v___x_1101_);
lean_del_object(v___x_1099_);
lean_dec(v_snd_1097_);
lean_dec(v_fst_1096_);
v___x_1126_ = lean_box(0);
v_tag_1127_ = 0;
struct lean_results_1 _res = {v___x_1126_, v_tag_1127_};
return _res;
}
}
}
else
{
uint8_t v_tag_1129_; 
v_tag_1129_ = 1;
struct lean_results_1 _res = {v___y_1094_, v_tag_1129_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Arith_Int_simpExpr_x3f___boxed(lean_object* v_lhs_1130_, lean_object* v_a_1131_, lean_object* v_a_1132_, lean_object* v_a_1133_, lean_object* v_a_1134_, lean_object* v_a_1135_){
_start:
{
lean_object* v_res_1136_; 
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Arith_Int_simpExpr_x3f(v_lhs_1130_, v_a_1131_, v_a_1132_, v_a_1133_, v_a_1134_);
v_res_1136_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1136_, 0, _res.v0);
}
lean_dec(v_a_1134_);
lean_dec_ref(v_a_1133_);
lean_dec(v_a_1132_);
lean_dec_ref(v_a_1131_);
return v_res_1136_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Simp_Arith_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Simp_Arith_Int_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Simp_Arith_Int_Simp(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Simp_Arith_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Simp_Arith_Int_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Simp_Arith_Int_Simp(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Simp_Arith_Util(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Simp_Arith_Int_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Simp_Arith_Int_Simp(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Simp_Arith_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Simp_Arith_Int_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Simp_Arith_Int_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Simp_Arith_Int_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Simp_Arith_Int_Simp(builtin);
}
#ifdef __cplusplus
}
#endif
