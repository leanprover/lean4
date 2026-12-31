// Lean compiler output
// Module: Init.Grind.Ordered.Linarith
// Imports: public import Init.Grind.Ordered.Ring public import Init.Grind.Ring.Field public import Init.Data.Int.Kernel import all Init.Data.Ord.Basic import all Init.Data.AC import Init.LawfulBEqTactics public import Init.Data.Bool public import Init.Data.RArray import Init.Data.Int.DivMod.Lemmas import Init.Data.Nat.Lemmas import Init.Grind.Ordered.Order import Init.Omega import Init.WFTactics import Init.Data.Int.Repr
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
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_int_dec_eq(lean_object*, lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
lean_object* l_Int_repr(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Lean_Grind_IntModule_toNatModule___redArg(lean_object*);
lean_object* l_Lean_RArray_getImpl___redArg(lean_object*, lean_object*);
lean_object* lean_int_mul(lean_object*, lean_object*);
lean_object* lean_int_neg(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_int_add(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_zero_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_zero_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_var_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_var_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_add_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_add_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_sub_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_sub_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_neg_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_neg_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_natMul_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_natMul_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_intMul_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_intMul_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_instInhabitedExpr_default;
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_instInhabitedExpr;
LEAN_EXPORT uint8_t l_Lean_Grind_Linarith_instBEqExpr_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_instBEqExpr_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Grind_Linarith_instBEqExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Grind_Linarith_instBEqExpr_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Grind_Linarith_instBEqExpr___closed__0 = (const lean_object*)&l_Lean_Grind_Linarith_instBEqExpr___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Grind_Linarith_instBEqExpr = (const lean_object*)&l_Lean_Grind_Linarith_instBEqExpr___closed__0_value;
static const lean_string_object l_Lean_Grind_Linarith_instReprExpr_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "Lean.Grind.Linarith.Expr.zero"};
static const lean_object* l_Lean_Grind_Linarith_instReprExpr_repr___closed__0 = (const lean_object*)&l_Lean_Grind_Linarith_instReprExpr_repr___closed__0_value;
static const lean_ctor_object l_Lean_Grind_Linarith_instReprExpr_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Grind_Linarith_instReprExpr_repr___closed__0_value)}};
static const lean_object* l_Lean_Grind_Linarith_instReprExpr_repr___closed__1 = (const lean_object*)&l_Lean_Grind_Linarith_instReprExpr_repr___closed__1_value;
static lean_once_cell_t l_Lean_Grind_Linarith_instReprExpr_repr___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Grind_Linarith_instReprExpr_repr___closed__2;
static lean_once_cell_t l_Lean_Grind_Linarith_instReprExpr_repr___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Grind_Linarith_instReprExpr_repr___closed__3;
static const lean_string_object l_Lean_Grind_Linarith_instReprExpr_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Lean.Grind.Linarith.Expr.var"};
static const lean_object* l_Lean_Grind_Linarith_instReprExpr_repr___closed__4 = (const lean_object*)&l_Lean_Grind_Linarith_instReprExpr_repr___closed__4_value;
static const lean_ctor_object l_Lean_Grind_Linarith_instReprExpr_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Grind_Linarith_instReprExpr_repr___closed__4_value)}};
static const lean_object* l_Lean_Grind_Linarith_instReprExpr_repr___closed__5 = (const lean_object*)&l_Lean_Grind_Linarith_instReprExpr_repr___closed__5_value;
static const lean_ctor_object l_Lean_Grind_Linarith_instReprExpr_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Grind_Linarith_instReprExpr_repr___closed__5_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Grind_Linarith_instReprExpr_repr___closed__6 = (const lean_object*)&l_Lean_Grind_Linarith_instReprExpr_repr___closed__6_value;
static const lean_string_object l_Lean_Grind_Linarith_instReprExpr_repr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Lean.Grind.Linarith.Expr.add"};
static const lean_object* l_Lean_Grind_Linarith_instReprExpr_repr___closed__7 = (const lean_object*)&l_Lean_Grind_Linarith_instReprExpr_repr___closed__7_value;
static const lean_ctor_object l_Lean_Grind_Linarith_instReprExpr_repr___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Grind_Linarith_instReprExpr_repr___closed__7_value)}};
static const lean_object* l_Lean_Grind_Linarith_instReprExpr_repr___closed__8 = (const lean_object*)&l_Lean_Grind_Linarith_instReprExpr_repr___closed__8_value;
static const lean_ctor_object l_Lean_Grind_Linarith_instReprExpr_repr___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Grind_Linarith_instReprExpr_repr___closed__8_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Grind_Linarith_instReprExpr_repr___closed__9 = (const lean_object*)&l_Lean_Grind_Linarith_instReprExpr_repr___closed__9_value;
static const lean_string_object l_Lean_Grind_Linarith_instReprExpr_repr___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Lean.Grind.Linarith.Expr.sub"};
static const lean_object* l_Lean_Grind_Linarith_instReprExpr_repr___closed__10 = (const lean_object*)&l_Lean_Grind_Linarith_instReprExpr_repr___closed__10_value;
static const lean_ctor_object l_Lean_Grind_Linarith_instReprExpr_repr___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Grind_Linarith_instReprExpr_repr___closed__10_value)}};
static const lean_object* l_Lean_Grind_Linarith_instReprExpr_repr___closed__11 = (const lean_object*)&l_Lean_Grind_Linarith_instReprExpr_repr___closed__11_value;
static const lean_ctor_object l_Lean_Grind_Linarith_instReprExpr_repr___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Grind_Linarith_instReprExpr_repr___closed__11_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Grind_Linarith_instReprExpr_repr___closed__12 = (const lean_object*)&l_Lean_Grind_Linarith_instReprExpr_repr___closed__12_value;
static const lean_string_object l_Lean_Grind_Linarith_instReprExpr_repr___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Lean.Grind.Linarith.Expr.neg"};
static const lean_object* l_Lean_Grind_Linarith_instReprExpr_repr___closed__13 = (const lean_object*)&l_Lean_Grind_Linarith_instReprExpr_repr___closed__13_value;
static const lean_ctor_object l_Lean_Grind_Linarith_instReprExpr_repr___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Grind_Linarith_instReprExpr_repr___closed__13_value)}};
static const lean_object* l_Lean_Grind_Linarith_instReprExpr_repr___closed__14 = (const lean_object*)&l_Lean_Grind_Linarith_instReprExpr_repr___closed__14_value;
static const lean_ctor_object l_Lean_Grind_Linarith_instReprExpr_repr___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Grind_Linarith_instReprExpr_repr___closed__14_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Grind_Linarith_instReprExpr_repr___closed__15 = (const lean_object*)&l_Lean_Grind_Linarith_instReprExpr_repr___closed__15_value;
static const lean_string_object l_Lean_Grind_Linarith_instReprExpr_repr___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "Lean.Grind.Linarith.Expr.natMul"};
static const lean_object* l_Lean_Grind_Linarith_instReprExpr_repr___closed__16 = (const lean_object*)&l_Lean_Grind_Linarith_instReprExpr_repr___closed__16_value;
static const lean_ctor_object l_Lean_Grind_Linarith_instReprExpr_repr___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Grind_Linarith_instReprExpr_repr___closed__16_value)}};
static const lean_object* l_Lean_Grind_Linarith_instReprExpr_repr___closed__17 = (const lean_object*)&l_Lean_Grind_Linarith_instReprExpr_repr___closed__17_value;
static const lean_ctor_object l_Lean_Grind_Linarith_instReprExpr_repr___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Grind_Linarith_instReprExpr_repr___closed__17_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Grind_Linarith_instReprExpr_repr___closed__18 = (const lean_object*)&l_Lean_Grind_Linarith_instReprExpr_repr___closed__18_value;
static const lean_string_object l_Lean_Grind_Linarith_instReprExpr_repr___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "Lean.Grind.Linarith.Expr.intMul"};
static const lean_object* l_Lean_Grind_Linarith_instReprExpr_repr___closed__19 = (const lean_object*)&l_Lean_Grind_Linarith_instReprExpr_repr___closed__19_value;
static const lean_ctor_object l_Lean_Grind_Linarith_instReprExpr_repr___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Grind_Linarith_instReprExpr_repr___closed__19_value)}};
static const lean_object* l_Lean_Grind_Linarith_instReprExpr_repr___closed__20 = (const lean_object*)&l_Lean_Grind_Linarith_instReprExpr_repr___closed__20_value;
static const lean_ctor_object l_Lean_Grind_Linarith_instReprExpr_repr___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Grind_Linarith_instReprExpr_repr___closed__20_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Grind_Linarith_instReprExpr_repr___closed__21 = (const lean_object*)&l_Lean_Grind_Linarith_instReprExpr_repr___closed__21_value;
static lean_once_cell_t l_Lean_Grind_Linarith_instReprExpr_repr___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Grind_Linarith_instReprExpr_repr___closed__22;
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_instReprExpr_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_instReprExpr_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Grind_Linarith_instReprExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Grind_Linarith_instReprExpr_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Grind_Linarith_instReprExpr___closed__0 = (const lean_object*)&l_Lean_Grind_Linarith_instReprExpr___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Grind_Linarith_instReprExpr = (const lean_object*)&l_Lean_Grind_Linarith_instReprExpr___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Var_denote___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Var_denote___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Var_denote(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Var_denote___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_denote___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_denote___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_denote(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_denote___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_nil_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_nil_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_add_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_add_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Grind_Linarith_instBEqPoly_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_instBEqPoly_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Grind_Linarith_instBEqPoly___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Grind_Linarith_instBEqPoly_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Grind_Linarith_instBEqPoly___closed__0 = (const lean_object*)&l_Lean_Grind_Linarith_instBEqPoly___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Grind_Linarith_instBEqPoly = (const lean_object*)&l_Lean_Grind_Linarith_instBEqPoly___closed__0_value;
static const lean_string_object l_Lean_Grind_Linarith_instReprPoly_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Lean.Grind.Linarith.Poly.nil"};
static const lean_object* l_Lean_Grind_Linarith_instReprPoly_repr___closed__0 = (const lean_object*)&l_Lean_Grind_Linarith_instReprPoly_repr___closed__0_value;
static const lean_ctor_object l_Lean_Grind_Linarith_instReprPoly_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Grind_Linarith_instReprPoly_repr___closed__0_value)}};
static const lean_object* l_Lean_Grind_Linarith_instReprPoly_repr___closed__1 = (const lean_object*)&l_Lean_Grind_Linarith_instReprPoly_repr___closed__1_value;
static const lean_string_object l_Lean_Grind_Linarith_instReprPoly_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Lean.Grind.Linarith.Poly.add"};
static const lean_object* l_Lean_Grind_Linarith_instReprPoly_repr___closed__2 = (const lean_object*)&l_Lean_Grind_Linarith_instReprPoly_repr___closed__2_value;
static const lean_ctor_object l_Lean_Grind_Linarith_instReprPoly_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Grind_Linarith_instReprPoly_repr___closed__2_value)}};
static const lean_object* l_Lean_Grind_Linarith_instReprPoly_repr___closed__3 = (const lean_object*)&l_Lean_Grind_Linarith_instReprPoly_repr___closed__3_value;
static const lean_ctor_object l_Lean_Grind_Linarith_instReprPoly_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Grind_Linarith_instReprPoly_repr___closed__3_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Grind_Linarith_instReprPoly_repr___closed__4 = (const lean_object*)&l_Lean_Grind_Linarith_instReprPoly_repr___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_instReprPoly_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_instReprPoly_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Grind_Linarith_instReprPoly___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Grind_Linarith_instReprPoly_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Grind_Linarith_instReprPoly___closed__0 = (const lean_object*)&l_Lean_Grind_Linarith_instReprPoly___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Grind_Linarith_instReprPoly = (const lean_object*)&l_Lean_Grind_Linarith_instReprPoly___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denote___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denote___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denote(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denote___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denote_x27_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denote_x27_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denote_x27_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denote_x27_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denote_x27___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denote_x27___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denote_x27(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denote_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_coeff(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_coeff___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_insert(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_norm(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_append(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_append___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_combine(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Grind_Linarith_Expr_toPoly_x27_go_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_toPoly_x27_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_toPoly_x27(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_norm(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_mul_x27(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_mul_x27___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_mul(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_mul___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_leadCoeff(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_leadCoeff___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_ctorIdx___impl(lean_object* v_x_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_tag_nat(v_x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_ctorIdx___impl___boxed(lean_object* v_x_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Lean_Grind_Linarith_Expr_ctorIdx___impl(v_x_3_);
lean_dec(v_x_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_ctorElim___redArg(lean_object* v_t_5_, lean_object* v_k_6_){
_start:
{
switch(lean_obj_tag(v_t_5_))
{
case 0:
{
return v_k_6_;
}
case 1:
{
lean_object* v_i_7_; lean_object* v___x_8_; 
v_i_7_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_i_7_);
lean_dec_ref_known(v_t_5_, 1);
v___x_8_ = lean_apply_1(v_k_6_, v_i_7_);
return v___x_8_;
}
case 4:
{
lean_object* v_a_9_; lean_object* v___x_10_; 
v_a_9_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_a_9_);
lean_dec_ref_known(v_t_5_, 1);
v___x_10_ = lean_apply_1(v_k_6_, v_a_9_);
return v___x_10_;
}
default: 
{
lean_object* v_a_11_; lean_object* v_b_12_; lean_object* v___x_13_; 
v_a_11_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_a_11_);
v_b_12_ = lean_ctor_get(v_t_5_, 1);
lean_inc(v_b_12_);
lean_dec(v_t_5_);
v___x_13_ = lean_apply_2(v_k_6_, v_a_11_, v_b_12_);
return v___x_13_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_ctorElim(lean_object* v_motive_14_, lean_object* v_ctorIdx_15_, lean_object* v_t_16_, lean_object* v_h_17_, lean_object* v_k_18_){
_start:
{
lean_object* v___x_19_; 
v___x_19_ = l_Lean_Grind_Linarith_Expr_ctorElim___redArg(v_t_16_, v_k_18_);
return v___x_19_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_ctorElim___boxed(lean_object* v_motive_20_, lean_object* v_ctorIdx_21_, lean_object* v_t_22_, lean_object* v_h_23_, lean_object* v_k_24_){
_start:
{
lean_object* v_res_25_; 
v_res_25_ = l_Lean_Grind_Linarith_Expr_ctorElim(v_motive_20_, v_ctorIdx_21_, v_t_22_, v_h_23_, v_k_24_);
lean_dec(v_ctorIdx_21_);
return v_res_25_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_zero_elim___redArg(lean_object* v_t_26_, lean_object* v_zero_27_){
_start:
{
lean_object* v___x_28_; 
v___x_28_ = l_Lean_Grind_Linarith_Expr_ctorElim___redArg(v_t_26_, v_zero_27_);
return v___x_28_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_zero_elim(lean_object* v_motive_29_, lean_object* v_t_30_, lean_object* v_h_31_, lean_object* v_zero_32_){
_start:
{
lean_object* v___x_33_; 
v___x_33_ = l_Lean_Grind_Linarith_Expr_ctorElim___redArg(v_t_30_, v_zero_32_);
return v___x_33_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_var_elim___redArg(lean_object* v_t_34_, lean_object* v_var_35_){
_start:
{
lean_object* v___x_36_; 
v___x_36_ = l_Lean_Grind_Linarith_Expr_ctorElim___redArg(v_t_34_, v_var_35_);
return v___x_36_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_var_elim(lean_object* v_motive_37_, lean_object* v_t_38_, lean_object* v_h_39_, lean_object* v_var_40_){
_start:
{
lean_object* v___x_41_; 
v___x_41_ = l_Lean_Grind_Linarith_Expr_ctorElim___redArg(v_t_38_, v_var_40_);
return v___x_41_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_add_elim___redArg(lean_object* v_t_42_, lean_object* v_add_43_){
_start:
{
lean_object* v___x_44_; 
v___x_44_ = l_Lean_Grind_Linarith_Expr_ctorElim___redArg(v_t_42_, v_add_43_);
return v___x_44_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_add_elim(lean_object* v_motive_45_, lean_object* v_t_46_, lean_object* v_h_47_, lean_object* v_add_48_){
_start:
{
lean_object* v___x_49_; 
v___x_49_ = l_Lean_Grind_Linarith_Expr_ctorElim___redArg(v_t_46_, v_add_48_);
return v___x_49_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_sub_elim___redArg(lean_object* v_t_50_, lean_object* v_sub_51_){
_start:
{
lean_object* v___x_52_; 
v___x_52_ = l_Lean_Grind_Linarith_Expr_ctorElim___redArg(v_t_50_, v_sub_51_);
return v___x_52_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_sub_elim(lean_object* v_motive_53_, lean_object* v_t_54_, lean_object* v_h_55_, lean_object* v_sub_56_){
_start:
{
lean_object* v___x_57_; 
v___x_57_ = l_Lean_Grind_Linarith_Expr_ctorElim___redArg(v_t_54_, v_sub_56_);
return v___x_57_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_neg_elim___redArg(lean_object* v_t_58_, lean_object* v_neg_59_){
_start:
{
lean_object* v___x_60_; 
v___x_60_ = l_Lean_Grind_Linarith_Expr_ctorElim___redArg(v_t_58_, v_neg_59_);
return v___x_60_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_neg_elim(lean_object* v_motive_61_, lean_object* v_t_62_, lean_object* v_h_63_, lean_object* v_neg_64_){
_start:
{
lean_object* v___x_65_; 
v___x_65_ = l_Lean_Grind_Linarith_Expr_ctorElim___redArg(v_t_62_, v_neg_64_);
return v___x_65_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_natMul_elim___redArg(lean_object* v_t_66_, lean_object* v_natMul_67_){
_start:
{
lean_object* v___x_68_; 
v___x_68_ = l_Lean_Grind_Linarith_Expr_ctorElim___redArg(v_t_66_, v_natMul_67_);
return v___x_68_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_natMul_elim(lean_object* v_motive_69_, lean_object* v_t_70_, lean_object* v_h_71_, lean_object* v_natMul_72_){
_start:
{
lean_object* v___x_73_; 
v___x_73_ = l_Lean_Grind_Linarith_Expr_ctorElim___redArg(v_t_70_, v_natMul_72_);
return v___x_73_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_intMul_elim___redArg(lean_object* v_t_74_, lean_object* v_intMul_75_){
_start:
{
lean_object* v___x_76_; 
v___x_76_ = l_Lean_Grind_Linarith_Expr_ctorElim___redArg(v_t_74_, v_intMul_75_);
return v___x_76_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_intMul_elim(lean_object* v_motive_77_, lean_object* v_t_78_, lean_object* v_h_79_, lean_object* v_intMul_80_){
_start:
{
lean_object* v___x_81_; 
v___x_81_ = l_Lean_Grind_Linarith_Expr_ctorElim___redArg(v_t_78_, v_intMul_80_);
return v___x_81_;
}
}
static lean_object* _init_l_Lean_Grind_Linarith_instInhabitedExpr_default(void){
_start:
{
lean_object* v___x_82_; 
v___x_82_ = lean_box(0);
return v___x_82_;
}
}
static lean_object* _init_l_Lean_Grind_Linarith_instInhabitedExpr(void){
_start:
{
lean_object* v___x_83_; 
v___x_83_ = lean_box(0);
return v___x_83_;
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_Linarith_instBEqExpr_beq(lean_object* v_x_84_, lean_object* v_x_85_){
_start:
{
lean_object* v_a_87_; lean_object* v_a_88_; lean_object* v_b_89_; lean_object* v_b_90_; 
switch(lean_obj_tag(v_x_84_))
{
case 0:
{
if (lean_obj_tag(v_x_85_) == 0)
{
uint8_t v___x_93_; 
v___x_93_ = 1;
return v___x_93_;
}
else
{
uint8_t v___x_94_; 
v___x_94_ = 0;
return v___x_94_;
}
}
case 1:
{
if (lean_obj_tag(v_x_85_) == 1)
{
lean_object* v_i_95_; lean_object* v_i_96_; uint8_t v___x_97_; 
v_i_95_ = lean_ctor_get(v_x_84_, 0);
v_i_96_ = lean_ctor_get(v_x_85_, 0);
v___x_97_ = lean_nat_dec_eq(v_i_95_, v_i_96_);
return v___x_97_;
}
else
{
uint8_t v___x_98_; 
v___x_98_ = 0;
return v___x_98_;
}
}
case 2:
{
if (lean_obj_tag(v_x_85_) == 2)
{
lean_object* v_a_99_; lean_object* v_b_100_; lean_object* v_a_101_; lean_object* v_b_102_; 
v_a_99_ = lean_ctor_get(v_x_84_, 0);
v_b_100_ = lean_ctor_get(v_x_84_, 1);
v_a_101_ = lean_ctor_get(v_x_85_, 0);
v_b_102_ = lean_ctor_get(v_x_85_, 1);
v_a_87_ = v_a_99_;
v_a_88_ = v_b_100_;
v_b_89_ = v_a_101_;
v_b_90_ = v_b_102_;
goto v___jp_86_;
}
else
{
uint8_t v___x_103_; 
v___x_103_ = 0;
return v___x_103_;
}
}
case 3:
{
if (lean_obj_tag(v_x_85_) == 3)
{
lean_object* v_a_104_; lean_object* v_b_105_; lean_object* v_a_106_; lean_object* v_b_107_; 
v_a_104_ = lean_ctor_get(v_x_84_, 0);
v_b_105_ = lean_ctor_get(v_x_84_, 1);
v_a_106_ = lean_ctor_get(v_x_85_, 0);
v_b_107_ = lean_ctor_get(v_x_85_, 1);
v_a_87_ = v_a_104_;
v_a_88_ = v_b_105_;
v_b_89_ = v_a_106_;
v_b_90_ = v_b_107_;
goto v___jp_86_;
}
else
{
uint8_t v___x_108_; 
v___x_108_ = 0;
return v___x_108_;
}
}
case 4:
{
if (lean_obj_tag(v_x_85_) == 4)
{
lean_object* v_a_109_; lean_object* v_a_110_; 
v_a_109_ = lean_ctor_get(v_x_84_, 0);
v_a_110_ = lean_ctor_get(v_x_85_, 0);
v_x_84_ = v_a_109_;
v_x_85_ = v_a_110_;
goto _start;
}
else
{
uint8_t v___x_112_; 
v___x_112_ = 0;
return v___x_112_;
}
}
case 5:
{
if (lean_obj_tag(v_x_85_) == 5)
{
lean_object* v_k_113_; lean_object* v_a_114_; lean_object* v_k_115_; lean_object* v_a_116_; uint8_t v___x_117_; 
v_k_113_ = lean_ctor_get(v_x_84_, 0);
v_a_114_ = lean_ctor_get(v_x_84_, 1);
v_k_115_ = lean_ctor_get(v_x_85_, 0);
v_a_116_ = lean_ctor_get(v_x_85_, 1);
v___x_117_ = lean_nat_dec_eq(v_k_113_, v_k_115_);
if (v___x_117_ == 0)
{
return v___x_117_;
}
else
{
v_x_84_ = v_a_114_;
v_x_85_ = v_a_116_;
goto _start;
}
}
else
{
uint8_t v___x_119_; 
v___x_119_ = 0;
return v___x_119_;
}
}
case 6:
{
if (lean_obj_tag(v_x_85_) == 6)
{
lean_object* v_k_120_; lean_object* v_a_121_; lean_object* v_k_122_; lean_object* v_a_123_; uint8_t v___x_124_; 
v_k_120_ = lean_ctor_get(v_x_84_, 0);
v_a_121_ = lean_ctor_get(v_x_84_, 1);
v_k_122_ = lean_ctor_get(v_x_85_, 0);
v_a_123_ = lean_ctor_get(v_x_85_, 1);
v___x_124_ = lean_int_dec_eq(v_k_120_, v_k_122_);
if (v___x_124_ == 0)
{
return v___x_124_;
}
else
{
v_x_84_ = v_a_121_;
v_x_85_ = v_a_123_;
goto _start;
}
}
else
{
uint8_t v___x_126_; 
v___x_126_ = 0;
return v___x_126_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_86_:
{
uint8_t v___x_91_; 
v___x_91_ = l_Lean_Grind_Linarith_instBEqExpr_beq(v_a_87_, v_b_89_);
if (v___x_91_ == 0)
{
return v___x_91_;
}
else
{
v_x_84_ = v_a_88_;
v_x_85_ = v_b_90_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_instBEqExpr_beq___boxed(lean_object* v_x_127_, lean_object* v_x_128_){
_start:
{
uint8_t v_res_129_; lean_object* v_r_130_; 
v_res_129_ = l_Lean_Grind_Linarith_instBEqExpr_beq(v_x_127_, v_x_128_);
lean_dec(v_x_128_);
lean_dec(v_x_127_);
v_r_130_ = lean_box(v_res_129_);
return v_r_130_;
}
}
static lean_object* _init_l_Lean_Grind_Linarith_instReprExpr_repr___closed__2(void){
_start:
{
lean_object* v___x_136_; lean_object* v___x_137_; 
v___x_136_ = lean_unsigned_to_nat(2u);
v___x_137_ = lean_nat_to_int(v___x_136_);
return v___x_137_;
}
}
static lean_object* _init_l_Lean_Grind_Linarith_instReprExpr_repr___closed__3(void){
_start:
{
lean_object* v___x_138_; lean_object* v___x_139_; 
v___x_138_ = lean_unsigned_to_nat(1u);
v___x_139_ = lean_nat_to_int(v___x_138_);
return v___x_139_;
}
}
static lean_object* _init_l_Lean_Grind_Linarith_instReprExpr_repr___closed__22(void){
_start:
{
lean_object* v___x_176_; lean_object* v___x_177_; 
v___x_176_ = lean_unsigned_to_nat(0u);
v___x_177_ = lean_nat_to_int(v___x_176_);
return v___x_177_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_instReprExpr_repr(lean_object* v_x_178_, lean_object* v_prec_179_){
_start:
{
lean_object* v___y_181_; 
switch(lean_obj_tag(v_x_178_))
{
case 0:
{
lean_object* v___x_187_; uint8_t v___x_188_; 
v___x_187_ = lean_unsigned_to_nat(1024u);
v___x_188_ = lean_nat_dec_le(v___x_187_, v_prec_179_);
if (v___x_188_ == 0)
{
lean_object* v___x_189_; 
v___x_189_ = lean_obj_once(&l_Lean_Grind_Linarith_instReprExpr_repr___closed__2, &l_Lean_Grind_Linarith_instReprExpr_repr___closed__2_once, _init_l_Lean_Grind_Linarith_instReprExpr_repr___closed__2);
v___y_181_ = v___x_189_;
goto v___jp_180_;
}
else
{
lean_object* v___x_190_; 
v___x_190_ = lean_obj_once(&l_Lean_Grind_Linarith_instReprExpr_repr___closed__3, &l_Lean_Grind_Linarith_instReprExpr_repr___closed__3_once, _init_l_Lean_Grind_Linarith_instReprExpr_repr___closed__3);
v___y_181_ = v___x_190_;
goto v___jp_180_;
}
}
case 1:
{
lean_object* v_i_191_; lean_object* v___x_193_; uint8_t v_isShared_194_; uint8_t v_isSharedCheck_211_; 
v_i_191_ = lean_ctor_get(v_x_178_, 0);
v_isSharedCheck_211_ = !lean_is_exclusive(v_x_178_);
if (v_isSharedCheck_211_ == 0)
{
v___x_193_ = v_x_178_;
v_isShared_194_ = v_isSharedCheck_211_;
goto v_resetjp_192_;
}
else
{
lean_inc(v_i_191_);
lean_dec(v_x_178_);
v___x_193_ = lean_box(0);
v_isShared_194_ = v_isSharedCheck_211_;
goto v_resetjp_192_;
}
v_resetjp_192_:
{
lean_object* v___y_196_; lean_object* v___x_207_; uint8_t v___x_208_; 
v___x_207_ = lean_unsigned_to_nat(1024u);
v___x_208_ = lean_nat_dec_le(v___x_207_, v_prec_179_);
if (v___x_208_ == 0)
{
lean_object* v___x_209_; 
v___x_209_ = lean_obj_once(&l_Lean_Grind_Linarith_instReprExpr_repr___closed__2, &l_Lean_Grind_Linarith_instReprExpr_repr___closed__2_once, _init_l_Lean_Grind_Linarith_instReprExpr_repr___closed__2);
v___y_196_ = v___x_209_;
goto v___jp_195_;
}
else
{
lean_object* v___x_210_; 
v___x_210_ = lean_obj_once(&l_Lean_Grind_Linarith_instReprExpr_repr___closed__3, &l_Lean_Grind_Linarith_instReprExpr_repr___closed__3_once, _init_l_Lean_Grind_Linarith_instReprExpr_repr___closed__3);
v___y_196_ = v___x_210_;
goto v___jp_195_;
}
v___jp_195_:
{
lean_object* v___x_197_; lean_object* v___x_198_; lean_object* v___x_200_; 
v___x_197_ = ((lean_object*)(l_Lean_Grind_Linarith_instReprExpr_repr___closed__6));
v___x_198_ = l_Nat_reprFast(v_i_191_);
lean_dec(v_i_191_);
if (v_isShared_194_ == 0)
{
lean_ctor_set_tag(v___x_193_, 3);
lean_ctor_set(v___x_193_, 0, v___x_198_);
v___x_200_ = v___x_193_;
goto v_reusejp_199_;
}
else
{
lean_object* v_reuseFailAlloc_206_; 
v_reuseFailAlloc_206_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_206_, 0, v___x_198_);
v___x_200_ = v_reuseFailAlloc_206_;
goto v_reusejp_199_;
}
v_reusejp_199_:
{
lean_object* v___x_201_; lean_object* v___x_202_; uint8_t v___x_203_; lean_object* v___x_204_; lean_object* v___x_205_; 
v___x_201_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_201_, 0, v___x_197_);
lean_ctor_set(v___x_201_, 1, v___x_200_);
lean_inc(v___y_196_);
v___x_202_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_202_, 0, v___y_196_);
lean_ctor_set(v___x_202_, 1, v___x_201_);
v___x_203_ = 0;
v___x_204_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_204_, 0, v___x_202_);
lean_ctor_set_uint8(v___x_204_, sizeof(void*)*1, v___x_203_);
v___x_205_ = l_Repr_addAppParen(v___x_204_, v_prec_179_);
return v___x_205_;
}
}
}
}
case 2:
{
lean_object* v_a_212_; lean_object* v_b_213_; lean_object* v___x_215_; uint8_t v_isShared_216_; uint8_t v_isSharedCheck_236_; 
v_a_212_ = lean_ctor_get(v_x_178_, 0);
v_b_213_ = lean_ctor_get(v_x_178_, 1);
v_isSharedCheck_236_ = !lean_is_exclusive(v_x_178_);
if (v_isSharedCheck_236_ == 0)
{
v___x_215_ = v_x_178_;
v_isShared_216_ = v_isSharedCheck_236_;
goto v_resetjp_214_;
}
else
{
lean_inc(v_b_213_);
lean_inc(v_a_212_);
lean_dec(v_x_178_);
v___x_215_ = lean_box(0);
v_isShared_216_ = v_isSharedCheck_236_;
goto v_resetjp_214_;
}
v_resetjp_214_:
{
lean_object* v___x_217_; lean_object* v___y_219_; uint8_t v___x_233_; 
v___x_217_ = lean_unsigned_to_nat(1024u);
v___x_233_ = lean_nat_dec_le(v___x_217_, v_prec_179_);
if (v___x_233_ == 0)
{
lean_object* v___x_234_; 
v___x_234_ = lean_obj_once(&l_Lean_Grind_Linarith_instReprExpr_repr___closed__2, &l_Lean_Grind_Linarith_instReprExpr_repr___closed__2_once, _init_l_Lean_Grind_Linarith_instReprExpr_repr___closed__2);
v___y_219_ = v___x_234_;
goto v___jp_218_;
}
else
{
lean_object* v___x_235_; 
v___x_235_ = lean_obj_once(&l_Lean_Grind_Linarith_instReprExpr_repr___closed__3, &l_Lean_Grind_Linarith_instReprExpr_repr___closed__3_once, _init_l_Lean_Grind_Linarith_instReprExpr_repr___closed__3);
v___y_219_ = v___x_235_;
goto v___jp_218_;
}
v___jp_218_:
{
lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_224_; 
v___x_220_ = lean_box(1);
v___x_221_ = ((lean_object*)(l_Lean_Grind_Linarith_instReprExpr_repr___closed__9));
v___x_222_ = l_Lean_Grind_Linarith_instReprExpr_repr(v_a_212_, v___x_217_);
if (v_isShared_216_ == 0)
{
lean_ctor_set_tag(v___x_215_, 5);
lean_ctor_set(v___x_215_, 1, v___x_222_);
lean_ctor_set(v___x_215_, 0, v___x_221_);
v___x_224_ = v___x_215_;
goto v_reusejp_223_;
}
else
{
lean_object* v_reuseFailAlloc_232_; 
v_reuseFailAlloc_232_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_232_, 0, v___x_221_);
lean_ctor_set(v_reuseFailAlloc_232_, 1, v___x_222_);
v___x_224_ = v_reuseFailAlloc_232_;
goto v_reusejp_223_;
}
v_reusejp_223_:
{
lean_object* v___x_225_; lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; uint8_t v___x_229_; lean_object* v___x_230_; lean_object* v___x_231_; 
v___x_225_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_225_, 0, v___x_224_);
lean_ctor_set(v___x_225_, 1, v___x_220_);
v___x_226_ = l_Lean_Grind_Linarith_instReprExpr_repr(v_b_213_, v___x_217_);
v___x_227_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_227_, 0, v___x_225_);
lean_ctor_set(v___x_227_, 1, v___x_226_);
lean_inc(v___y_219_);
v___x_228_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_228_, 0, v___y_219_);
lean_ctor_set(v___x_228_, 1, v___x_227_);
v___x_229_ = 0;
v___x_230_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_230_, 0, v___x_228_);
lean_ctor_set_uint8(v___x_230_, sizeof(void*)*1, v___x_229_);
v___x_231_ = l_Repr_addAppParen(v___x_230_, v_prec_179_);
return v___x_231_;
}
}
}
}
case 3:
{
lean_object* v_a_237_; lean_object* v_b_238_; lean_object* v___x_240_; uint8_t v_isShared_241_; uint8_t v_isSharedCheck_261_; 
v_a_237_ = lean_ctor_get(v_x_178_, 0);
v_b_238_ = lean_ctor_get(v_x_178_, 1);
v_isSharedCheck_261_ = !lean_is_exclusive(v_x_178_);
if (v_isSharedCheck_261_ == 0)
{
v___x_240_ = v_x_178_;
v_isShared_241_ = v_isSharedCheck_261_;
goto v_resetjp_239_;
}
else
{
lean_inc(v_b_238_);
lean_inc(v_a_237_);
lean_dec(v_x_178_);
v___x_240_ = lean_box(0);
v_isShared_241_ = v_isSharedCheck_261_;
goto v_resetjp_239_;
}
v_resetjp_239_:
{
lean_object* v___x_242_; lean_object* v___y_244_; uint8_t v___x_258_; 
v___x_242_ = lean_unsigned_to_nat(1024u);
v___x_258_ = lean_nat_dec_le(v___x_242_, v_prec_179_);
if (v___x_258_ == 0)
{
lean_object* v___x_259_; 
v___x_259_ = lean_obj_once(&l_Lean_Grind_Linarith_instReprExpr_repr___closed__2, &l_Lean_Grind_Linarith_instReprExpr_repr___closed__2_once, _init_l_Lean_Grind_Linarith_instReprExpr_repr___closed__2);
v___y_244_ = v___x_259_;
goto v___jp_243_;
}
else
{
lean_object* v___x_260_; 
v___x_260_ = lean_obj_once(&l_Lean_Grind_Linarith_instReprExpr_repr___closed__3, &l_Lean_Grind_Linarith_instReprExpr_repr___closed__3_once, _init_l_Lean_Grind_Linarith_instReprExpr_repr___closed__3);
v___y_244_ = v___x_260_;
goto v___jp_243_;
}
v___jp_243_:
{
lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_249_; 
v___x_245_ = lean_box(1);
v___x_246_ = ((lean_object*)(l_Lean_Grind_Linarith_instReprExpr_repr___closed__12));
v___x_247_ = l_Lean_Grind_Linarith_instReprExpr_repr(v_a_237_, v___x_242_);
if (v_isShared_241_ == 0)
{
lean_ctor_set_tag(v___x_240_, 5);
lean_ctor_set(v___x_240_, 1, v___x_247_);
lean_ctor_set(v___x_240_, 0, v___x_246_);
v___x_249_ = v___x_240_;
goto v_reusejp_248_;
}
else
{
lean_object* v_reuseFailAlloc_257_; 
v_reuseFailAlloc_257_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_257_, 0, v___x_246_);
lean_ctor_set(v_reuseFailAlloc_257_, 1, v___x_247_);
v___x_249_ = v_reuseFailAlloc_257_;
goto v_reusejp_248_;
}
v_reusejp_248_:
{
lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; uint8_t v___x_254_; lean_object* v___x_255_; lean_object* v___x_256_; 
v___x_250_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_250_, 0, v___x_249_);
lean_ctor_set(v___x_250_, 1, v___x_245_);
v___x_251_ = l_Lean_Grind_Linarith_instReprExpr_repr(v_b_238_, v___x_242_);
v___x_252_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_252_, 0, v___x_250_);
lean_ctor_set(v___x_252_, 1, v___x_251_);
lean_inc(v___y_244_);
v___x_253_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_253_, 0, v___y_244_);
lean_ctor_set(v___x_253_, 1, v___x_252_);
v___x_254_ = 0;
v___x_255_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_255_, 0, v___x_253_);
lean_ctor_set_uint8(v___x_255_, sizeof(void*)*1, v___x_254_);
v___x_256_ = l_Repr_addAppParen(v___x_255_, v_prec_179_);
return v___x_256_;
}
}
}
}
case 4:
{
lean_object* v_a_262_; lean_object* v___x_263_; lean_object* v___y_265_; uint8_t v___x_273_; 
v_a_262_ = lean_ctor_get(v_x_178_, 0);
lean_inc(v_a_262_);
lean_dec_ref_known(v_x_178_, 1);
v___x_263_ = lean_unsigned_to_nat(1024u);
v___x_273_ = lean_nat_dec_le(v___x_263_, v_prec_179_);
if (v___x_273_ == 0)
{
lean_object* v___x_274_; 
v___x_274_ = lean_obj_once(&l_Lean_Grind_Linarith_instReprExpr_repr___closed__2, &l_Lean_Grind_Linarith_instReprExpr_repr___closed__2_once, _init_l_Lean_Grind_Linarith_instReprExpr_repr___closed__2);
v___y_265_ = v___x_274_;
goto v___jp_264_;
}
else
{
lean_object* v___x_275_; 
v___x_275_ = lean_obj_once(&l_Lean_Grind_Linarith_instReprExpr_repr___closed__3, &l_Lean_Grind_Linarith_instReprExpr_repr___closed__3_once, _init_l_Lean_Grind_Linarith_instReprExpr_repr___closed__3);
v___y_265_ = v___x_275_;
goto v___jp_264_;
}
v___jp_264_:
{
lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___x_269_; uint8_t v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; 
v___x_266_ = ((lean_object*)(l_Lean_Grind_Linarith_instReprExpr_repr___closed__15));
v___x_267_ = l_Lean_Grind_Linarith_instReprExpr_repr(v_a_262_, v___x_263_);
v___x_268_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_268_, 0, v___x_266_);
lean_ctor_set(v___x_268_, 1, v___x_267_);
lean_inc(v___y_265_);
v___x_269_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_269_, 0, v___y_265_);
lean_ctor_set(v___x_269_, 1, v___x_268_);
v___x_270_ = 0;
v___x_271_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_271_, 0, v___x_269_);
lean_ctor_set_uint8(v___x_271_, sizeof(void*)*1, v___x_270_);
v___x_272_ = l_Repr_addAppParen(v___x_271_, v_prec_179_);
return v___x_272_;
}
}
case 5:
{
lean_object* v_k_276_; lean_object* v_a_277_; lean_object* v___x_279_; uint8_t v_isShared_280_; uint8_t v_isSharedCheck_301_; 
v_k_276_ = lean_ctor_get(v_x_178_, 0);
v_a_277_ = lean_ctor_get(v_x_178_, 1);
v_isSharedCheck_301_ = !lean_is_exclusive(v_x_178_);
if (v_isSharedCheck_301_ == 0)
{
v___x_279_ = v_x_178_;
v_isShared_280_ = v_isSharedCheck_301_;
goto v_resetjp_278_;
}
else
{
lean_inc(v_a_277_);
lean_inc(v_k_276_);
lean_dec(v_x_178_);
v___x_279_ = lean_box(0);
v_isShared_280_ = v_isSharedCheck_301_;
goto v_resetjp_278_;
}
v_resetjp_278_:
{
lean_object* v___x_281_; lean_object* v___y_283_; uint8_t v___x_298_; 
v___x_281_ = lean_unsigned_to_nat(1024u);
v___x_298_ = lean_nat_dec_le(v___x_281_, v_prec_179_);
if (v___x_298_ == 0)
{
lean_object* v___x_299_; 
v___x_299_ = lean_obj_once(&l_Lean_Grind_Linarith_instReprExpr_repr___closed__2, &l_Lean_Grind_Linarith_instReprExpr_repr___closed__2_once, _init_l_Lean_Grind_Linarith_instReprExpr_repr___closed__2);
v___y_283_ = v___x_299_;
goto v___jp_282_;
}
else
{
lean_object* v___x_300_; 
v___x_300_ = lean_obj_once(&l_Lean_Grind_Linarith_instReprExpr_repr___closed__3, &l_Lean_Grind_Linarith_instReprExpr_repr___closed__3_once, _init_l_Lean_Grind_Linarith_instReprExpr_repr___closed__3);
v___y_283_ = v___x_300_;
goto v___jp_282_;
}
v___jp_282_:
{
lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_289_; 
v___x_284_ = lean_box(1);
v___x_285_ = ((lean_object*)(l_Lean_Grind_Linarith_instReprExpr_repr___closed__18));
v___x_286_ = l_Nat_reprFast(v_k_276_);
lean_dec(v_k_276_);
v___x_287_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_287_, 0, v___x_286_);
if (v_isShared_280_ == 0)
{
lean_ctor_set(v___x_279_, 1, v___x_287_);
lean_ctor_set(v___x_279_, 0, v___x_285_);
v___x_289_ = v___x_279_;
goto v_reusejp_288_;
}
else
{
lean_object* v_reuseFailAlloc_297_; 
v_reuseFailAlloc_297_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_297_, 0, v___x_285_);
lean_ctor_set(v_reuseFailAlloc_297_, 1, v___x_287_);
v___x_289_ = v_reuseFailAlloc_297_;
goto v_reusejp_288_;
}
v_reusejp_288_:
{
lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; uint8_t v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; 
v___x_290_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_290_, 0, v___x_289_);
lean_ctor_set(v___x_290_, 1, v___x_284_);
v___x_291_ = l_Lean_Grind_Linarith_instReprExpr_repr(v_a_277_, v___x_281_);
v___x_292_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_292_, 0, v___x_290_);
lean_ctor_set(v___x_292_, 1, v___x_291_);
lean_inc(v___y_283_);
v___x_293_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_293_, 0, v___y_283_);
lean_ctor_set(v___x_293_, 1, v___x_292_);
v___x_294_ = 0;
v___x_295_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_295_, 0, v___x_293_);
lean_ctor_set_uint8(v___x_295_, sizeof(void*)*1, v___x_294_);
v___x_296_ = l_Repr_addAppParen(v___x_295_, v_prec_179_);
return v___x_296_;
}
}
}
}
case 6:
{
lean_object* v_k_302_; lean_object* v_a_303_; lean_object* v___x_305_; uint8_t v_isShared_306_; uint8_t v_isSharedCheck_337_; 
v_k_302_ = lean_ctor_get(v_x_178_, 0);
v_a_303_ = lean_ctor_get(v_x_178_, 1);
v_isSharedCheck_337_ = !lean_is_exclusive(v_x_178_);
if (v_isSharedCheck_337_ == 0)
{
v___x_305_ = v_x_178_;
v_isShared_306_ = v_isSharedCheck_337_;
goto v_resetjp_304_;
}
else
{
lean_inc(v_a_303_);
lean_inc(v_k_302_);
lean_dec(v_x_178_);
v___x_305_ = lean_box(0);
v_isShared_306_ = v_isSharedCheck_337_;
goto v_resetjp_304_;
}
v_resetjp_304_:
{
lean_object* v___x_307_; lean_object* v___y_309_; lean_object* v___y_310_; lean_object* v___y_311_; lean_object* v___y_312_; lean_object* v___y_324_; uint8_t v___x_334_; 
v___x_307_ = lean_unsigned_to_nat(1024u);
v___x_334_ = lean_nat_dec_le(v___x_307_, v_prec_179_);
if (v___x_334_ == 0)
{
lean_object* v___x_335_; 
v___x_335_ = lean_obj_once(&l_Lean_Grind_Linarith_instReprExpr_repr___closed__2, &l_Lean_Grind_Linarith_instReprExpr_repr___closed__2_once, _init_l_Lean_Grind_Linarith_instReprExpr_repr___closed__2);
v___y_324_ = v___x_335_;
goto v___jp_323_;
}
else
{
lean_object* v___x_336_; 
v___x_336_ = lean_obj_once(&l_Lean_Grind_Linarith_instReprExpr_repr___closed__3, &l_Lean_Grind_Linarith_instReprExpr_repr___closed__3_once, _init_l_Lean_Grind_Linarith_instReprExpr_repr___closed__3);
v___y_324_ = v___x_336_;
goto v___jp_323_;
}
v___jp_308_:
{
lean_object* v___x_314_; 
lean_inc(v___y_311_);
if (v_isShared_306_ == 0)
{
lean_ctor_set_tag(v___x_305_, 5);
lean_ctor_set(v___x_305_, 1, v___y_312_);
lean_ctor_set(v___x_305_, 0, v___y_311_);
v___x_314_ = v___x_305_;
goto v_reusejp_313_;
}
else
{
lean_object* v_reuseFailAlloc_322_; 
v_reuseFailAlloc_322_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_322_, 0, v___y_311_);
lean_ctor_set(v_reuseFailAlloc_322_, 1, v___y_312_);
v___x_314_ = v_reuseFailAlloc_322_;
goto v_reusejp_313_;
}
v_reusejp_313_:
{
lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; uint8_t v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; 
lean_inc(v___y_309_);
v___x_315_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_315_, 0, v___x_314_);
lean_ctor_set(v___x_315_, 1, v___y_309_);
v___x_316_ = l_Lean_Grind_Linarith_instReprExpr_repr(v_a_303_, v___x_307_);
v___x_317_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_317_, 0, v___x_315_);
lean_ctor_set(v___x_317_, 1, v___x_316_);
lean_inc(v___y_310_);
v___x_318_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_318_, 0, v___y_310_);
lean_ctor_set(v___x_318_, 1, v___x_317_);
v___x_319_ = 0;
v___x_320_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_320_, 0, v___x_318_);
lean_ctor_set_uint8(v___x_320_, sizeof(void*)*1, v___x_319_);
v___x_321_ = l_Repr_addAppParen(v___x_320_, v_prec_179_);
return v___x_321_;
}
}
v___jp_323_:
{
lean_object* v___x_325_; lean_object* v___x_326_; lean_object* v___x_327_; uint8_t v___x_328_; 
v___x_325_ = lean_box(1);
v___x_326_ = ((lean_object*)(l_Lean_Grind_Linarith_instReprExpr_repr___closed__21));
v___x_327_ = lean_obj_once(&l_Lean_Grind_Linarith_instReprExpr_repr___closed__22, &l_Lean_Grind_Linarith_instReprExpr_repr___closed__22_once, _init_l_Lean_Grind_Linarith_instReprExpr_repr___closed__22);
v___x_328_ = lean_int_dec_lt(v_k_302_, v___x_327_);
if (v___x_328_ == 0)
{
lean_object* v___x_329_; lean_object* v___x_330_; 
v___x_329_ = l_Int_repr(v_k_302_);
lean_dec(v_k_302_);
v___x_330_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_330_, 0, v___x_329_);
v___y_309_ = v___x_325_;
v___y_310_ = v___y_324_;
v___y_311_ = v___x_326_;
v___y_312_ = v___x_330_;
goto v___jp_308_;
}
else
{
lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; 
v___x_331_ = l_Int_repr(v_k_302_);
lean_dec(v_k_302_);
v___x_332_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_332_, 0, v___x_331_);
v___x_333_ = l_Repr_addAppParen(v___x_332_, v___x_307_);
v___y_309_ = v___x_325_;
v___y_310_ = v___y_324_;
v___y_311_ = v___x_326_;
v___y_312_ = v___x_333_;
goto v___jp_308_;
}
}
}
}
default: LEAN_UNREACHABLE();
}
v___jp_180_:
{
lean_object* v___x_182_; lean_object* v___x_183_; uint8_t v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; 
v___x_182_ = ((lean_object*)(l_Lean_Grind_Linarith_instReprExpr_repr___closed__1));
lean_inc(v___y_181_);
v___x_183_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_183_, 0, v___y_181_);
lean_ctor_set(v___x_183_, 1, v___x_182_);
v___x_184_ = 0;
v___x_185_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_185_, 0, v___x_183_);
lean_ctor_set_uint8(v___x_185_, sizeof(void*)*1, v___x_184_);
v___x_186_ = l_Repr_addAppParen(v___x_185_, v_prec_179_);
return v___x_186_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_instReprExpr_repr___boxed(lean_object* v_x_338_, lean_object* v_prec_339_){
_start:
{
lean_object* v_res_340_; 
v_res_340_ = l_Lean_Grind_Linarith_instReprExpr_repr(v_x_338_, v_prec_339_);
lean_dec(v_prec_339_);
return v_res_340_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Var_denote___redArg(lean_object* v_ctx_343_, lean_object* v_v_344_){
_start:
{
lean_object* v___x_345_; 
v___x_345_ = l_Lean_RArray_getImpl___redArg(v_ctx_343_, v_v_344_);
return v___x_345_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Var_denote___redArg___boxed(lean_object* v_ctx_346_, lean_object* v_v_347_){
_start:
{
lean_object* v_res_348_; 
v_res_348_ = l_Lean_Grind_Linarith_Var_denote___redArg(v_ctx_346_, v_v_347_);
lean_dec(v_v_347_);
lean_dec_ref(v_ctx_346_);
return v_res_348_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Var_denote(lean_object* v_00_u03b1_349_, lean_object* v_ctx_350_, lean_object* v_v_351_){
_start:
{
lean_object* v___x_352_; 
v___x_352_ = l_Lean_RArray_getImpl___redArg(v_ctx_350_, v_v_351_);
return v___x_352_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Var_denote___boxed(lean_object* v_00_u03b1_353_, lean_object* v_ctx_354_, lean_object* v_v_355_){
_start:
{
lean_object* v_res_356_; 
v_res_356_ = l_Lean_Grind_Linarith_Var_denote(v_00_u03b1_353_, v_ctx_354_, v_v_355_);
lean_dec(v_v_355_);
lean_dec_ref(v_ctx_354_);
return v_res_356_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_denote___redArg(lean_object* v_inst_357_, lean_object* v_ctx_358_, lean_object* v_x_359_){
_start:
{
lean_object* v___x_360_; 
v___x_360_ = l_Lean_Grind_IntModule_toNatModule___redArg(v_inst_357_);
switch(lean_obj_tag(v_x_359_))
{
case 0:
{
lean_object* v_toAddCommMonoid_361_; lean_object* v_toZero_362_; 
v_toAddCommMonoid_361_ = lean_ctor_get(v___x_360_, 0);
lean_inc_ref(v_toAddCommMonoid_361_);
lean_dec_ref(v___x_360_);
lean_dec_ref(v_inst_357_);
v_toZero_362_ = lean_ctor_get(v_toAddCommMonoid_361_, 0);
lean_inc(v_toZero_362_);
lean_dec_ref(v_toAddCommMonoid_361_);
return v_toZero_362_;
}
case 1:
{
lean_object* v_i_363_; lean_object* v___x_364_; 
lean_dec_ref(v___x_360_);
lean_dec_ref(v_inst_357_);
v_i_363_ = lean_ctor_get(v_x_359_, 0);
lean_inc(v_i_363_);
lean_dec_ref_known(v_x_359_, 1);
v___x_364_ = l_Lean_RArray_getImpl___redArg(v_ctx_358_, v_i_363_);
lean_dec(v_i_363_);
return v___x_364_;
}
case 2:
{
lean_object* v_toAddCommMonoid_365_; lean_object* v_toAdd_366_; lean_object* v_a_367_; lean_object* v_b_368_; lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v___x_371_; 
v_toAddCommMonoid_365_ = lean_ctor_get(v___x_360_, 0);
lean_inc_ref(v_toAddCommMonoid_365_);
lean_dec_ref(v___x_360_);
v_toAdd_366_ = lean_ctor_get(v_toAddCommMonoid_365_, 1);
lean_inc(v_toAdd_366_);
lean_dec_ref(v_toAddCommMonoid_365_);
v_a_367_ = lean_ctor_get(v_x_359_, 0);
lean_inc(v_a_367_);
v_b_368_ = lean_ctor_get(v_x_359_, 1);
lean_inc(v_b_368_);
lean_dec_ref_known(v_x_359_, 2);
lean_inc_ref(v_inst_357_);
v___x_369_ = l_Lean_Grind_Linarith_Expr_denote___redArg(v_inst_357_, v_ctx_358_, v_a_367_);
v___x_370_ = l_Lean_Grind_Linarith_Expr_denote___redArg(v_inst_357_, v_ctx_358_, v_b_368_);
v___x_371_ = lean_apply_2(v_toAdd_366_, v___x_369_, v___x_370_);
return v___x_371_;
}
case 3:
{
lean_object* v_toAddCommGroup_372_; lean_object* v_toSub_373_; lean_object* v_a_374_; lean_object* v_b_375_; lean_object* v___x_376_; lean_object* v___x_377_; lean_object* v___x_378_; 
v_toAddCommGroup_372_ = lean_ctor_get(v_inst_357_, 0);
lean_dec_ref(v___x_360_);
v_toSub_373_ = lean_ctor_get(v_toAddCommGroup_372_, 2);
lean_inc(v_toSub_373_);
v_a_374_ = lean_ctor_get(v_x_359_, 0);
lean_inc(v_a_374_);
v_b_375_ = lean_ctor_get(v_x_359_, 1);
lean_inc(v_b_375_);
lean_dec_ref_known(v_x_359_, 2);
lean_inc_ref(v_inst_357_);
v___x_376_ = l_Lean_Grind_Linarith_Expr_denote___redArg(v_inst_357_, v_ctx_358_, v_a_374_);
v___x_377_ = l_Lean_Grind_Linarith_Expr_denote___redArg(v_inst_357_, v_ctx_358_, v_b_375_);
v___x_378_ = lean_apply_2(v_toSub_373_, v___x_376_, v___x_377_);
return v___x_378_;
}
case 4:
{
lean_object* v_toAddCommGroup_379_; lean_object* v_toNeg_380_; lean_object* v_a_381_; lean_object* v___x_382_; lean_object* v___x_383_; 
v_toAddCommGroup_379_ = lean_ctor_get(v_inst_357_, 0);
lean_dec_ref(v___x_360_);
v_toNeg_380_ = lean_ctor_get(v_toAddCommGroup_379_, 1);
lean_inc(v_toNeg_380_);
v_a_381_ = lean_ctor_get(v_x_359_, 0);
lean_inc(v_a_381_);
lean_dec_ref_known(v_x_359_, 1);
v___x_382_ = l_Lean_Grind_Linarith_Expr_denote___redArg(v_inst_357_, v_ctx_358_, v_a_381_);
v___x_383_ = lean_apply_1(v_toNeg_380_, v___x_382_);
return v___x_383_;
}
case 5:
{
lean_object* v_nsmul_384_; lean_object* v_k_385_; lean_object* v_a_386_; lean_object* v___x_387_; lean_object* v___x_388_; 
v_nsmul_384_ = lean_ctor_get(v___x_360_, 1);
lean_inc(v_nsmul_384_);
lean_dec_ref(v___x_360_);
v_k_385_ = lean_ctor_get(v_x_359_, 0);
lean_inc(v_k_385_);
v_a_386_ = lean_ctor_get(v_x_359_, 1);
lean_inc(v_a_386_);
lean_dec_ref_known(v_x_359_, 2);
v___x_387_ = l_Lean_Grind_Linarith_Expr_denote___redArg(v_inst_357_, v_ctx_358_, v_a_386_);
v___x_388_ = lean_apply_2(v_nsmul_384_, v_k_385_, v___x_387_);
return v___x_388_;
}
case 6:
{
lean_object* v_zsmul_389_; lean_object* v_k_390_; lean_object* v_a_391_; lean_object* v___x_392_; lean_object* v___x_393_; 
lean_dec_ref(v___x_360_);
v_zsmul_389_ = lean_ctor_get(v_inst_357_, 2);
lean_inc(v_zsmul_389_);
v_k_390_ = lean_ctor_get(v_x_359_, 0);
lean_inc(v_k_390_);
v_a_391_ = lean_ctor_get(v_x_359_, 1);
lean_inc(v_a_391_);
lean_dec_ref_known(v_x_359_, 2);
v___x_392_ = l_Lean_Grind_Linarith_Expr_denote___redArg(v_inst_357_, v_ctx_358_, v_a_391_);
v___x_393_ = lean_apply_2(v_zsmul_389_, v_k_390_, v___x_392_);
return v___x_393_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_denote___redArg___boxed(lean_object* v_inst_394_, lean_object* v_ctx_395_, lean_object* v_x_396_){
_start:
{
lean_object* v_res_397_; 
v_res_397_ = l_Lean_Grind_Linarith_Expr_denote___redArg(v_inst_394_, v_ctx_395_, v_x_396_);
lean_dec_ref(v_ctx_395_);
return v_res_397_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_denote(lean_object* v_00_u03b1_398_, lean_object* v_inst_399_, lean_object* v_ctx_400_, lean_object* v_x_401_){
_start:
{
lean_object* v___x_402_; 
v___x_402_ = l_Lean_Grind_Linarith_Expr_denote___redArg(v_inst_399_, v_ctx_400_, v_x_401_);
return v___x_402_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_denote___boxed(lean_object* v_00_u03b1_403_, lean_object* v_inst_404_, lean_object* v_ctx_405_, lean_object* v_x_406_){
_start:
{
lean_object* v_res_407_; 
v_res_407_ = l_Lean_Grind_Linarith_Expr_denote(v_00_u03b1_403_, v_inst_404_, v_ctx_405_, v_x_406_);
lean_dec_ref(v_ctx_405_);
return v_res_407_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_ctorIdx___impl(lean_object* v_x_408_){
_start:
{
lean_object* v___x_409_; 
v___x_409_ = lean_obj_tag_nat(v_x_408_);
return v___x_409_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_ctorIdx___impl___boxed(lean_object* v_x_410_){
_start:
{
lean_object* v_res_411_; 
v_res_411_ = l_Lean_Grind_Linarith_Poly_ctorIdx___impl(v_x_410_);
lean_dec(v_x_410_);
return v_res_411_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_ctorElim___redArg(lean_object* v_t_412_, lean_object* v_k_413_){
_start:
{
if (!lean_is_scalar(v_t_412_))
{
lean_object* v_k_414_; lean_object* v_v_415_; lean_object* v_p_416_; lean_object* v___x_417_; 
v_k_414_ = lean_ctor_get(v_t_412_, 0);
lean_inc(v_k_414_);
v_v_415_ = lean_ctor_get(v_t_412_, 1);
lean_inc(v_v_415_);
v_p_416_ = lean_ctor_get(v_t_412_, 2);
lean_inc(v_p_416_);
lean_dec_ref_known(v_t_412_, 3);
v___x_417_ = lean_apply_3(v_k_413_, v_k_414_, v_v_415_, v_p_416_);
return v___x_417_;
}
else
{
return v_k_413_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_ctorElim(lean_object* v_motive_418_, lean_object* v_ctorIdx_419_, lean_object* v_t_420_, lean_object* v_h_421_, lean_object* v_k_422_){
_start:
{
lean_object* v___x_423_; 
v___x_423_ = l_Lean_Grind_Linarith_Poly_ctorElim___redArg(v_t_420_, v_k_422_);
return v___x_423_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_ctorElim___boxed(lean_object* v_motive_424_, lean_object* v_ctorIdx_425_, lean_object* v_t_426_, lean_object* v_h_427_, lean_object* v_k_428_){
_start:
{
lean_object* v_res_429_; 
v_res_429_ = l_Lean_Grind_Linarith_Poly_ctorElim(v_motive_424_, v_ctorIdx_425_, v_t_426_, v_h_427_, v_k_428_);
lean_dec(v_ctorIdx_425_);
return v_res_429_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_nil_elim___redArg(lean_object* v_t_430_, lean_object* v_nil_431_){
_start:
{
lean_object* v___x_432_; 
v___x_432_ = l_Lean_Grind_Linarith_Poly_ctorElim___redArg(v_t_430_, v_nil_431_);
return v___x_432_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_nil_elim(lean_object* v_motive_433_, lean_object* v_t_434_, lean_object* v_h_435_, lean_object* v_nil_436_){
_start:
{
lean_object* v___x_437_; 
v___x_437_ = l_Lean_Grind_Linarith_Poly_ctorElim___redArg(v_t_434_, v_nil_436_);
return v___x_437_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_add_elim___redArg(lean_object* v_t_438_, lean_object* v_add_439_){
_start:
{
lean_object* v___x_440_; 
v___x_440_ = l_Lean_Grind_Linarith_Poly_ctorElim___redArg(v_t_438_, v_add_439_);
return v___x_440_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_add_elim(lean_object* v_motive_441_, lean_object* v_t_442_, lean_object* v_h_443_, lean_object* v_add_444_){
_start:
{
lean_object* v___x_445_; 
v___x_445_ = l_Lean_Grind_Linarith_Poly_ctorElim___redArg(v_t_442_, v_add_444_);
return v___x_445_;
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_Linarith_instBEqPoly_beq(lean_object* v_x_446_, lean_object* v_x_447_){
_start:
{
if (!lean_is_scalar(v_x_446_))
{
if (!lean_is_scalar(v_x_447_))
{
lean_object* v_k_451_; lean_object* v_v_452_; lean_object* v_p_453_; lean_object* v_k_454_; lean_object* v_v_455_; lean_object* v_p_456_; uint8_t v___x_457_; 
v_k_451_ = lean_ctor_get(v_x_446_, 0);
v_v_452_ = lean_ctor_get(v_x_446_, 1);
v_p_453_ = lean_ctor_get(v_x_446_, 2);
v_k_454_ = lean_ctor_get(v_x_447_, 0);
v_v_455_ = lean_ctor_get(v_x_447_, 1);
v_p_456_ = lean_ctor_get(v_x_447_, 2);
v___x_457_ = lean_int_dec_eq(v_k_451_, v_k_454_);
if (v___x_457_ == 0)
{
return v___x_457_;
}
else
{
uint8_t v___x_458_; 
v___x_458_ = lean_nat_dec_eq(v_v_452_, v_v_455_);
if (v___x_458_ == 0)
{
return v___x_458_;
}
else
{
v_x_446_ = v_p_453_;
v_x_447_ = v_p_456_;
goto _start;
}
}
}
else
{
uint8_t v___x_450_; 
v___x_450_ = 0;
return v___x_450_;
}
}
else
{
if (!lean_is_scalar(v_x_447_))
{
uint8_t v___x_449_; 
v___x_449_ = 0;
return v___x_449_;
}
else
{
uint8_t v___x_448_; 
v___x_448_ = 1;
return v___x_448_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_instBEqPoly_beq___boxed(lean_object* v_x_460_, lean_object* v_x_461_){
_start:
{
uint8_t v_res_462_; lean_object* v_r_463_; 
v_res_462_ = l_Lean_Grind_Linarith_instBEqPoly_beq(v_x_460_, v_x_461_);
lean_dec(v_x_461_);
lean_dec(v_x_460_);
v_r_463_ = lean_box(v_res_462_);
return v_r_463_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_instReprPoly_repr(lean_object* v_x_475_, lean_object* v_prec_476_){
_start:
{
lean_object* v___y_478_; 
if (!lean_is_scalar(v_x_475_))
{
lean_object* v_k_488_; lean_object* v_v_489_; lean_object* v_p_490_; lean_object* v___x_491_; lean_object* v___y_493_; lean_object* v___y_494_; lean_object* v___y_495_; lean_object* v___y_496_; lean_object* v___y_510_; uint8_t v___x_520_; 
v_k_488_ = lean_ctor_get(v_x_475_, 0);
v_v_489_ = lean_ctor_get(v_x_475_, 1);
v_p_490_ = lean_ctor_get(v_x_475_, 2);
v___x_491_ = lean_unsigned_to_nat(1024u);
v___x_520_ = lean_nat_dec_le(v___x_491_, v_prec_476_);
if (v___x_520_ == 0)
{
lean_object* v___x_521_; 
v___x_521_ = lean_obj_once(&l_Lean_Grind_Linarith_instReprExpr_repr___closed__2, &l_Lean_Grind_Linarith_instReprExpr_repr___closed__2_once, _init_l_Lean_Grind_Linarith_instReprExpr_repr___closed__2);
v___y_510_ = v___x_521_;
goto v___jp_509_;
}
else
{
lean_object* v___x_522_; 
v___x_522_ = lean_obj_once(&l_Lean_Grind_Linarith_instReprExpr_repr___closed__3, &l_Lean_Grind_Linarith_instReprExpr_repr___closed__3_once, _init_l_Lean_Grind_Linarith_instReprExpr_repr___closed__3);
v___y_510_ = v___x_522_;
goto v___jp_509_;
}
v___jp_492_:
{
lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; uint8_t v___x_506_; lean_object* v___x_507_; lean_object* v___x_508_; 
lean_inc(v___y_494_);
v___x_497_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_497_, 0, v___y_494_);
lean_ctor_set(v___x_497_, 1, v___y_496_);
lean_inc_n(v___y_495_, 2);
v___x_498_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_498_, 0, v___x_497_);
lean_ctor_set(v___x_498_, 1, v___y_495_);
v___x_499_ = l_Nat_reprFast(v_v_489_);
v___x_500_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_500_, 0, v___x_499_);
v___x_501_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_501_, 0, v___x_498_);
lean_ctor_set(v___x_501_, 1, v___x_500_);
v___x_502_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_502_, 0, v___x_501_);
lean_ctor_set(v___x_502_, 1, v___y_495_);
v___x_503_ = l_Lean_Grind_Linarith_instReprPoly_repr(v_p_490_, v___x_491_);
v___x_504_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_504_, 0, v___x_502_);
lean_ctor_set(v___x_504_, 1, v___x_503_);
lean_inc(v___y_493_);
v___x_505_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_505_, 0, v___y_493_);
lean_ctor_set(v___x_505_, 1, v___x_504_);
v___x_506_ = 0;
v___x_507_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_507_, 0, v___x_505_);
lean_ctor_set_uint8(v___x_507_, sizeof(void*)*1, v___x_506_);
v___x_508_ = l_Repr_addAppParen(v___x_507_, v_prec_476_);
return v___x_508_;
}
v___jp_509_:
{
lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; uint8_t v___x_514_; 
v___x_511_ = lean_box(1);
v___x_512_ = ((lean_object*)(l_Lean_Grind_Linarith_instReprPoly_repr___closed__4));
v___x_513_ = lean_obj_once(&l_Lean_Grind_Linarith_instReprExpr_repr___closed__22, &l_Lean_Grind_Linarith_instReprExpr_repr___closed__22_once, _init_l_Lean_Grind_Linarith_instReprExpr_repr___closed__22);
v___x_514_ = lean_int_dec_lt(v_k_488_, v___x_513_);
if (v___x_514_ == 0)
{
lean_object* v___x_515_; lean_object* v___x_516_; 
v___x_515_ = l_Int_repr(v_k_488_);
v___x_516_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_516_, 0, v___x_515_);
v___y_493_ = v___y_510_;
v___y_494_ = v___x_512_;
v___y_495_ = v___x_511_;
v___y_496_ = v___x_516_;
goto v___jp_492_;
}
else
{
lean_object* v___x_517_; lean_object* v___x_518_; lean_object* v___x_519_; 
v___x_517_ = l_Int_repr(v_k_488_);
v___x_518_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_518_, 0, v___x_517_);
v___x_519_ = l_Repr_addAppParen(v___x_518_, v___x_491_);
v___y_493_ = v___y_510_;
v___y_494_ = v___x_512_;
v___y_495_ = v___x_511_;
v___y_496_ = v___x_519_;
goto v___jp_492_;
}
}
}
else
{
lean_object* v___x_484_; uint8_t v___x_485_; 
v___x_484_ = lean_unsigned_to_nat(1024u);
v___x_485_ = lean_nat_dec_le(v___x_484_, v_prec_476_);
if (v___x_485_ == 0)
{
lean_object* v___x_486_; 
v___x_486_ = lean_obj_once(&l_Lean_Grind_Linarith_instReprExpr_repr___closed__2, &l_Lean_Grind_Linarith_instReprExpr_repr___closed__2_once, _init_l_Lean_Grind_Linarith_instReprExpr_repr___closed__2);
v___y_478_ = v___x_486_;
goto v___jp_477_;
}
else
{
lean_object* v___x_487_; 
v___x_487_ = lean_obj_once(&l_Lean_Grind_Linarith_instReprExpr_repr___closed__3, &l_Lean_Grind_Linarith_instReprExpr_repr___closed__3_once, _init_l_Lean_Grind_Linarith_instReprExpr_repr___closed__3);
v___y_478_ = v___x_487_;
goto v___jp_477_;
}
}
v___jp_477_:
{
lean_object* v___x_479_; lean_object* v___x_480_; uint8_t v___x_481_; lean_object* v___x_482_; lean_object* v___x_483_; 
v___x_479_ = ((lean_object*)(l_Lean_Grind_Linarith_instReprPoly_repr___closed__1));
lean_inc(v___y_478_);
v___x_480_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_480_, 0, v___y_478_);
lean_ctor_set(v___x_480_, 1, v___x_479_);
v___x_481_ = 0;
v___x_482_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_482_, 0, v___x_480_);
lean_ctor_set_uint8(v___x_482_, sizeof(void*)*1, v___x_481_);
v___x_483_ = l_Repr_addAppParen(v___x_482_, v_prec_476_);
return v___x_483_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_instReprPoly_repr___boxed(lean_object* v_x_523_, lean_object* v_prec_524_){
_start:
{
lean_object* v_res_525_; 
v_res_525_ = l_Lean_Grind_Linarith_instReprPoly_repr(v_x_523_, v_prec_524_);
lean_dec(v_prec_524_);
lean_dec(v_x_523_);
return v_res_525_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denote___redArg(lean_object* v_inst_528_, lean_object* v_ctx_529_, lean_object* v_p_530_){
_start:
{
lean_object* v___x_531_; lean_object* v_toAddCommMonoid_532_; 
v___x_531_ = l_Lean_Grind_IntModule_toNatModule___redArg(v_inst_528_);
v_toAddCommMonoid_532_ = lean_ctor_get(v___x_531_, 0);
lean_inc_ref(v_toAddCommMonoid_532_);
lean_dec_ref(v___x_531_);
if (!lean_is_scalar(v_p_530_))
{
lean_object* v_toAdd_534_; lean_object* v_zsmul_535_; lean_object* v_k_536_; lean_object* v_v_537_; lean_object* v_p_538_; lean_object* v___x_539_; lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_542_; 
v_toAdd_534_ = lean_ctor_get(v_toAddCommMonoid_532_, 1);
lean_inc(v_toAdd_534_);
lean_dec_ref(v_toAddCommMonoid_532_);
v_zsmul_535_ = lean_ctor_get(v_inst_528_, 2);
v_k_536_ = lean_ctor_get(v_p_530_, 0);
lean_inc(v_k_536_);
v_v_537_ = lean_ctor_get(v_p_530_, 1);
lean_inc(v_v_537_);
v_p_538_ = lean_ctor_get(v_p_530_, 2);
lean_inc(v_p_538_);
lean_dec_ref_known(v_p_530_, 3);
v___x_539_ = l_Lean_RArray_getImpl___redArg(v_ctx_529_, v_v_537_);
lean_dec(v_v_537_);
lean_inc(v_zsmul_535_);
v___x_540_ = lean_apply_2(v_zsmul_535_, v_k_536_, v___x_539_);
v___x_541_ = l_Lean_Grind_Linarith_Poly_denote___redArg(v_inst_528_, v_ctx_529_, v_p_538_);
v___x_542_ = lean_apply_2(v_toAdd_534_, v___x_540_, v___x_541_);
return v___x_542_;
}
else
{
lean_object* v_toZero_533_; 
lean_dec_ref(v_inst_528_);
v_toZero_533_ = lean_ctor_get(v_toAddCommMonoid_532_, 0);
lean_inc(v_toZero_533_);
lean_dec_ref(v_toAddCommMonoid_532_);
return v_toZero_533_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denote___redArg___boxed(lean_object* v_inst_543_, lean_object* v_ctx_544_, lean_object* v_p_545_){
_start:
{
lean_object* v_res_546_; 
v_res_546_ = l_Lean_Grind_Linarith_Poly_denote___redArg(v_inst_543_, v_ctx_544_, v_p_545_);
lean_dec_ref(v_ctx_544_);
return v_res_546_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denote(lean_object* v_00_u03b1_547_, lean_object* v_inst_548_, lean_object* v_ctx_549_, lean_object* v_p_550_){
_start:
{
lean_object* v___x_551_; 
v___x_551_ = l_Lean_Grind_Linarith_Poly_denote___redArg(v_inst_548_, v_ctx_549_, v_p_550_);
return v___x_551_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denote___boxed(lean_object* v_00_u03b1_552_, lean_object* v_inst_553_, lean_object* v_ctx_554_, lean_object* v_p_555_){
_start:
{
lean_object* v_res_556_; 
v_res_556_ = l_Lean_Grind_Linarith_Poly_denote(v_00_u03b1_552_, v_inst_553_, v_ctx_554_, v_p_555_);
lean_dec_ref(v_ctx_554_);
return v_res_556_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denote_x27_go___redArg(lean_object* v_inst_557_, lean_object* v_ctx_558_, lean_object* v_r_559_, lean_object* v_p_560_){
_start:
{
lean_object* v___x_561_; lean_object* v_toAddCommMonoid_562_; 
v___x_561_ = l_Lean_Grind_IntModule_toNatModule___redArg(v_inst_557_);
v_toAddCommMonoid_562_ = lean_ctor_get(v___x_561_, 0);
lean_inc_ref(v_toAddCommMonoid_562_);
lean_dec_ref(v___x_561_);
if (!lean_is_scalar(v_p_560_))
{
lean_object* v_toAdd_563_; lean_object* v_zsmul_564_; lean_object* v_k_565_; lean_object* v_v_566_; lean_object* v_p_567_; lean_object* v___x_568_; uint8_t v___x_569_; 
v_toAdd_563_ = lean_ctor_get(v_toAddCommMonoid_562_, 1);
lean_inc(v_toAdd_563_);
lean_dec_ref(v_toAddCommMonoid_562_);
v_zsmul_564_ = lean_ctor_get(v_inst_557_, 2);
v_k_565_ = lean_ctor_get(v_p_560_, 0);
lean_inc(v_k_565_);
v_v_566_ = lean_ctor_get(v_p_560_, 1);
lean_inc(v_v_566_);
v_p_567_ = lean_ctor_get(v_p_560_, 2);
lean_inc(v_p_567_);
lean_dec_ref_known(v_p_560_, 3);
v___x_568_ = lean_obj_once(&l_Lean_Grind_Linarith_instReprExpr_repr___closed__3, &l_Lean_Grind_Linarith_instReprExpr_repr___closed__3_once, _init_l_Lean_Grind_Linarith_instReprExpr_repr___closed__3);
v___x_569_ = lean_int_dec_eq(v_k_565_, v___x_568_);
if (v___x_569_ == 0)
{
lean_object* v___x_570_; lean_object* v___x_571_; lean_object* v___x_572_; 
v___x_570_ = l_Lean_RArray_getImpl___redArg(v_ctx_558_, v_v_566_);
lean_dec(v_v_566_);
lean_inc(v_zsmul_564_);
v___x_571_ = lean_apply_2(v_zsmul_564_, v_k_565_, v___x_570_);
v___x_572_ = lean_apply_2(v_toAdd_563_, v_r_559_, v___x_571_);
v_r_559_ = v___x_572_;
v_p_560_ = v_p_567_;
goto _start;
}
else
{
lean_object* v___x_574_; lean_object* v___x_575_; 
lean_dec(v_k_565_);
v___x_574_ = l_Lean_RArray_getImpl___redArg(v_ctx_558_, v_v_566_);
lean_dec(v_v_566_);
v___x_575_ = lean_apply_2(v_toAdd_563_, v_r_559_, v___x_574_);
v_r_559_ = v___x_575_;
v_p_560_ = v_p_567_;
goto _start;
}
}
else
{
lean_dec_ref(v_toAddCommMonoid_562_);
lean_dec_ref(v_inst_557_);
return v_r_559_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denote_x27_go___redArg___boxed(lean_object* v_inst_577_, lean_object* v_ctx_578_, lean_object* v_r_579_, lean_object* v_p_580_){
_start:
{
lean_object* v_res_581_; 
v_res_581_ = l_Lean_Grind_Linarith_Poly_denote_x27_go___redArg(v_inst_577_, v_ctx_578_, v_r_579_, v_p_580_);
lean_dec_ref(v_ctx_578_);
return v_res_581_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denote_x27_go(lean_object* v_00_u03b1_582_, lean_object* v_inst_583_, lean_object* v_ctx_584_, lean_object* v_r_585_, lean_object* v_p_586_){
_start:
{
lean_object* v___x_587_; 
v___x_587_ = l_Lean_Grind_Linarith_Poly_denote_x27_go___redArg(v_inst_583_, v_ctx_584_, v_r_585_, v_p_586_);
return v___x_587_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denote_x27_go___boxed(lean_object* v_00_u03b1_588_, lean_object* v_inst_589_, lean_object* v_ctx_590_, lean_object* v_r_591_, lean_object* v_p_592_){
_start:
{
lean_object* v_res_593_; 
v_res_593_ = l_Lean_Grind_Linarith_Poly_denote_x27_go(v_00_u03b1_588_, v_inst_589_, v_ctx_590_, v_r_591_, v_p_592_);
lean_dec_ref(v_ctx_590_);
return v_res_593_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denote_x27___redArg(lean_object* v_inst_594_, lean_object* v_ctx_595_, lean_object* v_p_596_){
_start:
{
lean_object* v___x_597_; lean_object* v_toAddCommMonoid_598_; 
v___x_597_ = l_Lean_Grind_IntModule_toNatModule___redArg(v_inst_594_);
v_toAddCommMonoid_598_ = lean_ctor_get(v___x_597_, 0);
lean_inc_ref(v_toAddCommMonoid_598_);
lean_dec_ref(v___x_597_);
if (!lean_is_scalar(v_p_596_))
{
lean_object* v_zsmul_600_; lean_object* v_k_601_; lean_object* v_v_602_; lean_object* v_p_603_; lean_object* v___x_604_; uint8_t v___x_605_; 
lean_dec_ref(v_toAddCommMonoid_598_);
v_zsmul_600_ = lean_ctor_get(v_inst_594_, 2);
v_k_601_ = lean_ctor_get(v_p_596_, 0);
lean_inc(v_k_601_);
v_v_602_ = lean_ctor_get(v_p_596_, 1);
lean_inc(v_v_602_);
v_p_603_ = lean_ctor_get(v_p_596_, 2);
lean_inc(v_p_603_);
lean_dec_ref_known(v_p_596_, 3);
v___x_604_ = lean_obj_once(&l_Lean_Grind_Linarith_instReprExpr_repr___closed__3, &l_Lean_Grind_Linarith_instReprExpr_repr___closed__3_once, _init_l_Lean_Grind_Linarith_instReprExpr_repr___closed__3);
v___x_605_ = lean_int_dec_eq(v_k_601_, v___x_604_);
if (v___x_605_ == 0)
{
lean_object* v___x_606_; lean_object* v___x_607_; lean_object* v___x_608_; 
v___x_606_ = l_Lean_RArray_getImpl___redArg(v_ctx_595_, v_v_602_);
lean_dec(v_v_602_);
lean_inc(v_zsmul_600_);
v___x_607_ = lean_apply_2(v_zsmul_600_, v_k_601_, v___x_606_);
v___x_608_ = l_Lean_Grind_Linarith_Poly_denote_x27_go___redArg(v_inst_594_, v_ctx_595_, v___x_607_, v_p_603_);
return v___x_608_;
}
else
{
lean_object* v___x_609_; lean_object* v___x_610_; 
lean_dec(v_k_601_);
v___x_609_ = l_Lean_RArray_getImpl___redArg(v_ctx_595_, v_v_602_);
lean_dec(v_v_602_);
v___x_610_ = l_Lean_Grind_Linarith_Poly_denote_x27_go___redArg(v_inst_594_, v_ctx_595_, v___x_609_, v_p_603_);
return v___x_610_;
}
}
else
{
lean_object* v_toZero_599_; 
lean_dec_ref(v_inst_594_);
v_toZero_599_ = lean_ctor_get(v_toAddCommMonoid_598_, 0);
lean_inc(v_toZero_599_);
lean_dec_ref(v_toAddCommMonoid_598_);
return v_toZero_599_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denote_x27___redArg___boxed(lean_object* v_inst_611_, lean_object* v_ctx_612_, lean_object* v_p_613_){
_start:
{
lean_object* v_res_614_; 
v_res_614_ = l_Lean_Grind_Linarith_Poly_denote_x27___redArg(v_inst_611_, v_ctx_612_, v_p_613_);
lean_dec_ref(v_ctx_612_);
return v_res_614_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denote_x27(lean_object* v_00_u03b1_615_, lean_object* v_inst_616_, lean_object* v_ctx_617_, lean_object* v_p_618_){
_start:
{
lean_object* v___x_619_; lean_object* v_toAddCommMonoid_620_; 
v___x_619_ = l_Lean_Grind_IntModule_toNatModule___redArg(v_inst_616_);
v_toAddCommMonoid_620_ = lean_ctor_get(v___x_619_, 0);
lean_inc_ref(v_toAddCommMonoid_620_);
lean_dec_ref(v___x_619_);
if (!lean_is_scalar(v_p_618_))
{
lean_object* v_zsmul_622_; lean_object* v_k_623_; lean_object* v_v_624_; lean_object* v_p_625_; lean_object* v___x_626_; uint8_t v___x_627_; 
lean_dec_ref(v_toAddCommMonoid_620_);
v_zsmul_622_ = lean_ctor_get(v_inst_616_, 2);
v_k_623_ = lean_ctor_get(v_p_618_, 0);
lean_inc(v_k_623_);
v_v_624_ = lean_ctor_get(v_p_618_, 1);
lean_inc(v_v_624_);
v_p_625_ = lean_ctor_get(v_p_618_, 2);
lean_inc(v_p_625_);
lean_dec_ref_known(v_p_618_, 3);
v___x_626_ = lean_obj_once(&l_Lean_Grind_Linarith_instReprExpr_repr___closed__3, &l_Lean_Grind_Linarith_instReprExpr_repr___closed__3_once, _init_l_Lean_Grind_Linarith_instReprExpr_repr___closed__3);
v___x_627_ = lean_int_dec_eq(v_k_623_, v___x_626_);
if (v___x_627_ == 0)
{
lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; 
v___x_628_ = l_Lean_RArray_getImpl___redArg(v_ctx_617_, v_v_624_);
lean_dec(v_v_624_);
lean_inc(v_zsmul_622_);
v___x_629_ = lean_apply_2(v_zsmul_622_, v_k_623_, v___x_628_);
v___x_630_ = l_Lean_Grind_Linarith_Poly_denote_x27_go___redArg(v_inst_616_, v_ctx_617_, v___x_629_, v_p_625_);
return v___x_630_;
}
else
{
lean_object* v___x_631_; lean_object* v___x_632_; 
lean_dec(v_k_623_);
v___x_631_ = l_Lean_RArray_getImpl___redArg(v_ctx_617_, v_v_624_);
lean_dec(v_v_624_);
v___x_632_ = l_Lean_Grind_Linarith_Poly_denote_x27_go___redArg(v_inst_616_, v_ctx_617_, v___x_631_, v_p_625_);
return v___x_632_;
}
}
else
{
lean_object* v_toZero_621_; 
lean_dec_ref(v_inst_616_);
v_toZero_621_ = lean_ctor_get(v_toAddCommMonoid_620_, 0);
lean_inc(v_toZero_621_);
lean_dec_ref(v_toAddCommMonoid_620_);
return v_toZero_621_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denote_x27___boxed(lean_object* v_00_u03b1_633_, lean_object* v_inst_634_, lean_object* v_ctx_635_, lean_object* v_p_636_){
_start:
{
lean_object* v_res_637_; 
v_res_637_ = l_Lean_Grind_Linarith_Poly_denote_x27(v_00_u03b1_633_, v_inst_634_, v_ctx_635_, v_p_636_);
lean_dec_ref(v_ctx_635_);
return v_res_637_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_coeff(lean_object* v_p_638_, lean_object* v_x_639_){
_start:
{
if (!lean_is_scalar(v_p_638_))
{
lean_object* v_k_641_; lean_object* v_v_642_; lean_object* v_p_643_; uint8_t v___x_644_; 
v_k_641_ = lean_ctor_get(v_p_638_, 0);
v_v_642_ = lean_ctor_get(v_p_638_, 1);
v_p_643_ = lean_ctor_get(v_p_638_, 2);
v___x_644_ = lean_nat_dec_eq(v_x_639_, v_v_642_);
if (v___x_644_ == 0)
{
v_p_638_ = v_p_643_;
goto _start;
}
else
{
lean_inc(v_k_641_);
return v_k_641_;
}
}
else
{
lean_object* v___x_640_; 
v___x_640_ = lean_obj_once(&l_Lean_Grind_Linarith_instReprExpr_repr___closed__22, &l_Lean_Grind_Linarith_instReprExpr_repr___closed__22_once, _init_l_Lean_Grind_Linarith_instReprExpr_repr___closed__22);
return v___x_640_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_coeff___boxed(lean_object* v_p_646_, lean_object* v_x_647_){
_start:
{
lean_object* v_res_648_; 
v_res_648_ = l_Lean_Grind_Linarith_Poly_coeff(v_p_646_, v_x_647_);
lean_dec(v_x_647_);
lean_dec(v_p_646_);
return v_res_648_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_insert(lean_object* v_k_649_, lean_object* v_v_650_, lean_object* v_p_651_){
_start:
{
if (!lean_is_scalar(v_p_651_))
{
lean_object* v_k_653_; lean_object* v_v_654_; lean_object* v_p_655_; uint8_t v___x_656_; 
v_k_653_ = lean_ctor_get(v_p_651_, 0);
v_v_654_ = lean_ctor_get(v_p_651_, 1);
v_p_655_ = lean_ctor_get(v_p_651_, 2);
v___x_656_ = lean_nat_dec_lt(v_v_654_, v_v_650_);
if (v___x_656_ == 0)
{
lean_object* v___x_658_; uint8_t v_isShared_659_; uint8_t v_isSharedCheck_671_; 
lean_inc(v_p_655_);
lean_inc(v_v_654_);
lean_inc(v_k_653_);
v_isSharedCheck_671_ = !lean_is_exclusive(v_p_651_);
if (v_isSharedCheck_671_ == 0)
{
lean_object* v_unused_672_; lean_object* v_unused_673_; lean_object* v_unused_674_; 
v_unused_672_ = lean_ctor_get(v_p_651_, 2);
lean_dec(v_unused_672_);
v_unused_673_ = lean_ctor_get(v_p_651_, 1);
lean_dec(v_unused_673_);
v_unused_674_ = lean_ctor_get(v_p_651_, 0);
lean_dec(v_unused_674_);
v___x_658_ = v_p_651_;
v_isShared_659_ = v_isSharedCheck_671_;
goto v_resetjp_657_;
}
else
{
lean_dec(v_p_651_);
v___x_658_ = lean_box(0);
v_isShared_659_ = v_isSharedCheck_671_;
goto v_resetjp_657_;
}
v_resetjp_657_:
{
uint8_t v___x_660_; 
v___x_660_ = lean_nat_dec_eq(v_v_650_, v_v_654_);
if (v___x_660_ == 0)
{
lean_object* v___x_661_; lean_object* v___x_663_; 
v___x_661_ = l_Lean_Grind_Linarith_Poly_insert(v_k_649_, v_v_650_, v_p_655_);
if (v_isShared_659_ == 0)
{
lean_ctor_set(v___x_658_, 2, v___x_661_);
v___x_663_ = v___x_658_;
goto v_reusejp_662_;
}
else
{
lean_object* v_reuseFailAlloc_664_; 
v_reuseFailAlloc_664_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_664_, 0, v_k_653_);
lean_ctor_set(v_reuseFailAlloc_664_, 1, v_v_654_);
lean_ctor_set(v_reuseFailAlloc_664_, 2, v___x_661_);
v___x_663_ = v_reuseFailAlloc_664_;
goto v_reusejp_662_;
}
v_reusejp_662_:
{
return v___x_663_;
}
}
else
{
lean_object* v___x_665_; lean_object* v___x_666_; uint8_t v___x_667_; 
lean_dec(v_v_650_);
v___x_665_ = lean_int_add(v_k_649_, v_k_653_);
lean_dec(v_k_653_);
lean_dec(v_k_649_);
v___x_666_ = lean_obj_once(&l_Lean_Grind_Linarith_instReprExpr_repr___closed__22, &l_Lean_Grind_Linarith_instReprExpr_repr___closed__22_once, _init_l_Lean_Grind_Linarith_instReprExpr_repr___closed__22);
v___x_667_ = lean_int_dec_eq(v___x_665_, v___x_666_);
if (v___x_667_ == 0)
{
lean_object* v___x_669_; 
if (v_isShared_659_ == 0)
{
lean_ctor_set(v___x_658_, 0, v___x_665_);
v___x_669_ = v___x_658_;
goto v_reusejp_668_;
}
else
{
lean_object* v_reuseFailAlloc_670_; 
v_reuseFailAlloc_670_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_670_, 0, v___x_665_);
lean_ctor_set(v_reuseFailAlloc_670_, 1, v_v_654_);
lean_ctor_set(v_reuseFailAlloc_670_, 2, v_p_655_);
v___x_669_ = v_reuseFailAlloc_670_;
goto v_reusejp_668_;
}
v_reusejp_668_:
{
return v___x_669_;
}
}
else
{
lean_dec(v___x_665_);
lean_del_object(v___x_658_);
lean_dec(v_v_654_);
return v_p_655_;
}
}
}
}
else
{
lean_object* v___x_675_; 
v___x_675_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_675_, 0, v_k_649_);
lean_ctor_set(v___x_675_, 1, v_v_650_);
lean_ctor_set(v___x_675_, 2, v_p_651_);
return v___x_675_;
}
}
else
{
lean_object* v___x_652_; 
v___x_652_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_652_, 0, v_k_649_);
lean_ctor_set(v___x_652_, 1, v_v_650_);
lean_ctor_set(v___x_652_, 2, v_p_651_);
return v___x_652_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_norm(lean_object* v_p_676_){
_start:
{
if (!lean_is_scalar(v_p_676_))
{
lean_object* v_k_677_; lean_object* v_v_678_; lean_object* v_p_679_; lean_object* v___x_680_; lean_object* v___x_681_; 
v_k_677_ = lean_ctor_get(v_p_676_, 0);
lean_inc(v_k_677_);
v_v_678_ = lean_ctor_get(v_p_676_, 1);
lean_inc(v_v_678_);
v_p_679_ = lean_ctor_get(v_p_676_, 2);
lean_inc(v_p_679_);
lean_dec_ref_known(v_p_676_, 3);
v___x_680_ = l_Lean_Grind_Linarith_Poly_norm(v_p_679_);
v___x_681_ = l_Lean_Grind_Linarith_Poly_insert(v_k_677_, v_v_678_, v___x_680_);
return v___x_681_;
}
else
{
return v_p_676_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_append(lean_object* v_p_u2081_682_, lean_object* v_p_u2082_683_){
_start:
{
if (!lean_is_scalar(v_p_u2081_682_))
{
lean_object* v_k_684_; lean_object* v_v_685_; lean_object* v_p_686_; lean_object* v___x_688_; uint8_t v_isShared_689_; uint8_t v_isSharedCheck_694_; 
v_k_684_ = lean_ctor_get(v_p_u2081_682_, 0);
v_v_685_ = lean_ctor_get(v_p_u2081_682_, 1);
v_p_686_ = lean_ctor_get(v_p_u2081_682_, 2);
v_isSharedCheck_694_ = !lean_is_exclusive(v_p_u2081_682_);
if (v_isSharedCheck_694_ == 0)
{
v___x_688_ = v_p_u2081_682_;
v_isShared_689_ = v_isSharedCheck_694_;
goto v_resetjp_687_;
}
else
{
lean_inc(v_p_686_);
lean_inc(v_v_685_);
lean_inc(v_k_684_);
lean_dec(v_p_u2081_682_);
v___x_688_ = lean_box(0);
v_isShared_689_ = v_isSharedCheck_694_;
goto v_resetjp_687_;
}
v_resetjp_687_:
{
lean_object* v___x_690_; lean_object* v___x_692_; 
v___x_690_ = l_Lean_Grind_Linarith_Poly_append(v_p_686_, v_p_u2082_683_);
if (v_isShared_689_ == 0)
{
lean_ctor_set(v___x_688_, 2, v___x_690_);
v___x_692_ = v___x_688_;
goto v_reusejp_691_;
}
else
{
lean_object* v_reuseFailAlloc_693_; 
v_reuseFailAlloc_693_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_693_, 0, v_k_684_);
lean_ctor_set(v_reuseFailAlloc_693_, 1, v_v_685_);
lean_ctor_set(v_reuseFailAlloc_693_, 2, v___x_690_);
v___x_692_ = v_reuseFailAlloc_693_;
goto v_reusejp_691_;
}
v_reusejp_691_:
{
return v___x_692_;
}
}
}
else
{
lean_inc(v_p_u2082_683_);
return v_p_u2082_683_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_append___boxed(lean_object* v_p_u2081_695_, lean_object* v_p_u2082_696_){
_start:
{
lean_object* v_res_697_; 
v_res_697_ = l_Lean_Grind_Linarith_Poly_append(v_p_u2081_695_, v_p_u2082_696_);
lean_dec(v_p_u2082_696_);
return v_res_697_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_combine(lean_object* v_p_u2081_698_, lean_object* v_p_u2082_699_){
_start:
{
if (!lean_is_scalar(v_p_u2081_698_))
{
if (!lean_is_scalar(v_p_u2082_699_))
{
lean_object* v_k_700_; lean_object* v_v_701_; lean_object* v_p_702_; lean_object* v_k_703_; lean_object* v_v_704_; lean_object* v_p_705_; uint8_t v___x_706_; 
v_k_700_ = lean_ctor_get(v_p_u2081_698_, 0);
v_v_701_ = lean_ctor_get(v_p_u2081_698_, 1);
v_p_702_ = lean_ctor_get(v_p_u2081_698_, 2);
v_k_703_ = lean_ctor_get(v_p_u2082_699_, 0);
v_v_704_ = lean_ctor_get(v_p_u2082_699_, 1);
v_p_705_ = lean_ctor_get(v_p_u2082_699_, 2);
v___x_706_ = lean_nat_dec_eq(v_v_701_, v_v_704_);
if (v___x_706_ == 0)
{
uint8_t v___x_707_; 
v___x_707_ = lean_nat_dec_lt(v_v_704_, v_v_701_);
if (v___x_707_ == 0)
{
lean_object* v___x_709_; uint8_t v_isShared_710_; uint8_t v_isSharedCheck_715_; 
lean_inc(v_p_705_);
lean_inc(v_v_704_);
lean_inc(v_k_703_);
v_isSharedCheck_715_ = !lean_is_exclusive(v_p_u2082_699_);
if (v_isSharedCheck_715_ == 0)
{
lean_object* v_unused_716_; lean_object* v_unused_717_; lean_object* v_unused_718_; 
v_unused_716_ = lean_ctor_get(v_p_u2082_699_, 2);
lean_dec(v_unused_716_);
v_unused_717_ = lean_ctor_get(v_p_u2082_699_, 1);
lean_dec(v_unused_717_);
v_unused_718_ = lean_ctor_get(v_p_u2082_699_, 0);
lean_dec(v_unused_718_);
v___x_709_ = v_p_u2082_699_;
v_isShared_710_ = v_isSharedCheck_715_;
goto v_resetjp_708_;
}
else
{
lean_dec(v_p_u2082_699_);
v___x_709_ = lean_box(0);
v_isShared_710_ = v_isSharedCheck_715_;
goto v_resetjp_708_;
}
v_resetjp_708_:
{
lean_object* v___x_711_; lean_object* v___x_713_; 
v___x_711_ = l_Lean_Grind_Linarith_Poly_combine(v_p_u2081_698_, v_p_705_);
if (v_isShared_710_ == 0)
{
lean_ctor_set(v___x_709_, 2, v___x_711_);
v___x_713_ = v___x_709_;
goto v_reusejp_712_;
}
else
{
lean_object* v_reuseFailAlloc_714_; 
v_reuseFailAlloc_714_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_714_, 0, v_k_703_);
lean_ctor_set(v_reuseFailAlloc_714_, 1, v_v_704_);
lean_ctor_set(v_reuseFailAlloc_714_, 2, v___x_711_);
v___x_713_ = v_reuseFailAlloc_714_;
goto v_reusejp_712_;
}
v_reusejp_712_:
{
return v___x_713_;
}
}
}
else
{
lean_object* v___x_720_; uint8_t v_isShared_721_; uint8_t v_isSharedCheck_726_; 
lean_inc(v_p_702_);
lean_inc(v_v_701_);
lean_inc(v_k_700_);
v_isSharedCheck_726_ = !lean_is_exclusive(v_p_u2081_698_);
if (v_isSharedCheck_726_ == 0)
{
lean_object* v_unused_727_; lean_object* v_unused_728_; lean_object* v_unused_729_; 
v_unused_727_ = lean_ctor_get(v_p_u2081_698_, 2);
lean_dec(v_unused_727_);
v_unused_728_ = lean_ctor_get(v_p_u2081_698_, 1);
lean_dec(v_unused_728_);
v_unused_729_ = lean_ctor_get(v_p_u2081_698_, 0);
lean_dec(v_unused_729_);
v___x_720_ = v_p_u2081_698_;
v_isShared_721_ = v_isSharedCheck_726_;
goto v_resetjp_719_;
}
else
{
lean_dec(v_p_u2081_698_);
v___x_720_ = lean_box(0);
v_isShared_721_ = v_isSharedCheck_726_;
goto v_resetjp_719_;
}
v_resetjp_719_:
{
lean_object* v___x_722_; lean_object* v___x_724_; 
v___x_722_ = l_Lean_Grind_Linarith_Poly_combine(v_p_702_, v_p_u2082_699_);
if (v_isShared_721_ == 0)
{
lean_ctor_set(v___x_720_, 2, v___x_722_);
v___x_724_ = v___x_720_;
goto v_reusejp_723_;
}
else
{
lean_object* v_reuseFailAlloc_725_; 
v_reuseFailAlloc_725_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_725_, 0, v_k_700_);
lean_ctor_set(v_reuseFailAlloc_725_, 1, v_v_701_);
lean_ctor_set(v_reuseFailAlloc_725_, 2, v___x_722_);
v___x_724_ = v_reuseFailAlloc_725_;
goto v_reusejp_723_;
}
v_reusejp_723_:
{
return v___x_724_;
}
}
}
}
else
{
lean_object* v___x_731_; uint8_t v_isShared_732_; uint8_t v_isSharedCheck_741_; 
lean_inc(v_p_705_);
lean_inc(v_k_703_);
lean_inc(v_p_702_);
lean_inc(v_v_701_);
lean_inc(v_k_700_);
lean_dec_ref_known(v_p_u2081_698_, 3);
v_isSharedCheck_741_ = !lean_is_exclusive(v_p_u2082_699_);
if (v_isSharedCheck_741_ == 0)
{
lean_object* v_unused_742_; lean_object* v_unused_743_; lean_object* v_unused_744_; 
v_unused_742_ = lean_ctor_get(v_p_u2082_699_, 2);
lean_dec(v_unused_742_);
v_unused_743_ = lean_ctor_get(v_p_u2082_699_, 1);
lean_dec(v_unused_743_);
v_unused_744_ = lean_ctor_get(v_p_u2082_699_, 0);
lean_dec(v_unused_744_);
v___x_731_ = v_p_u2082_699_;
v_isShared_732_ = v_isSharedCheck_741_;
goto v_resetjp_730_;
}
else
{
lean_dec(v_p_u2082_699_);
v___x_731_ = lean_box(0);
v_isShared_732_ = v_isSharedCheck_741_;
goto v_resetjp_730_;
}
v_resetjp_730_:
{
lean_object* v_a_733_; lean_object* v___x_734_; uint8_t v___x_735_; 
v_a_733_ = lean_int_add(v_k_700_, v_k_703_);
lean_dec(v_k_703_);
lean_dec(v_k_700_);
v___x_734_ = lean_obj_once(&l_Lean_Grind_Linarith_instReprExpr_repr___closed__22, &l_Lean_Grind_Linarith_instReprExpr_repr___closed__22_once, _init_l_Lean_Grind_Linarith_instReprExpr_repr___closed__22);
v___x_735_ = lean_int_dec_eq(v_a_733_, v___x_734_);
if (v___x_735_ == 0)
{
lean_object* v___x_736_; lean_object* v___x_738_; 
v___x_736_ = l_Lean_Grind_Linarith_Poly_combine(v_p_702_, v_p_705_);
if (v_isShared_732_ == 0)
{
lean_ctor_set(v___x_731_, 2, v___x_736_);
lean_ctor_set(v___x_731_, 1, v_v_701_);
lean_ctor_set(v___x_731_, 0, v_a_733_);
v___x_738_ = v___x_731_;
goto v_reusejp_737_;
}
else
{
lean_object* v_reuseFailAlloc_739_; 
v_reuseFailAlloc_739_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_739_, 0, v_a_733_);
lean_ctor_set(v_reuseFailAlloc_739_, 1, v_v_701_);
lean_ctor_set(v_reuseFailAlloc_739_, 2, v___x_736_);
v___x_738_ = v_reuseFailAlloc_739_;
goto v_reusejp_737_;
}
v_reusejp_737_:
{
return v___x_738_;
}
}
else
{
lean_dec(v_a_733_);
lean_del_object(v___x_731_);
lean_dec(v_v_701_);
v_p_u2081_698_ = v_p_702_;
v_p_u2082_699_ = v_p_705_;
goto _start;
}
}
}
}
else
{
return v_p_u2081_698_;
}
}
else
{
return v_p_u2082_699_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Grind_Linarith_Expr_toPoly_x27_go_spec__0(lean_object* v_a_745_){
_start:
{
lean_object* v___x_746_; 
v___x_746_ = lean_nat_to_int(v_a_745_);
return v___x_746_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_toPoly_x27_go(lean_object* v_coeff_747_, lean_object* v_a_748_, lean_object* v_a_749_){
_start:
{
switch(lean_obj_tag(v_a_748_))
{
case 0:
{
lean_dec(v_coeff_747_);
return v_a_749_;
}
case 1:
{
lean_object* v_i_750_; lean_object* v___x_751_; 
v_i_750_ = lean_ctor_get(v_a_748_, 0);
lean_inc(v_i_750_);
lean_dec_ref_known(v_a_748_, 1);
v___x_751_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_751_, 0, v_coeff_747_);
lean_ctor_set(v___x_751_, 1, v_i_750_);
lean_ctor_set(v___x_751_, 2, v_a_749_);
return v___x_751_;
}
case 2:
{
lean_object* v_a_752_; lean_object* v_b_753_; lean_object* v___x_754_; 
v_a_752_ = lean_ctor_get(v_a_748_, 0);
lean_inc(v_a_752_);
v_b_753_ = lean_ctor_get(v_a_748_, 1);
lean_inc(v_b_753_);
lean_dec_ref_known(v_a_748_, 2);
lean_inc(v_coeff_747_);
v___x_754_ = l_Lean_Grind_Linarith_Expr_toPoly_x27_go(v_coeff_747_, v_b_753_, v_a_749_);
v_a_748_ = v_a_752_;
v_a_749_ = v___x_754_;
goto _start;
}
case 3:
{
lean_object* v_a_756_; lean_object* v_b_757_; lean_object* v___x_758_; lean_object* v___x_759_; 
v_a_756_ = lean_ctor_get(v_a_748_, 0);
lean_inc(v_a_756_);
v_b_757_ = lean_ctor_get(v_a_748_, 1);
lean_inc(v_b_757_);
lean_dec_ref_known(v_a_748_, 2);
v___x_758_ = lean_int_neg(v_coeff_747_);
v___x_759_ = l_Lean_Grind_Linarith_Expr_toPoly_x27_go(v___x_758_, v_b_757_, v_a_749_);
v_a_748_ = v_a_756_;
v_a_749_ = v___x_759_;
goto _start;
}
case 4:
{
lean_object* v_a_761_; lean_object* v___x_762_; 
v_a_761_ = lean_ctor_get(v_a_748_, 0);
lean_inc(v_a_761_);
lean_dec_ref_known(v_a_748_, 1);
v___x_762_ = lean_int_neg(v_coeff_747_);
lean_dec(v_coeff_747_);
v_coeff_747_ = v___x_762_;
v_a_748_ = v_a_761_;
goto _start;
}
case 5:
{
lean_object* v_k_764_; lean_object* v_a_765_; lean_object* v___x_766_; uint8_t v___x_767_; 
v_k_764_ = lean_ctor_get(v_a_748_, 0);
lean_inc(v_k_764_);
v_a_765_ = lean_ctor_get(v_a_748_, 1);
lean_inc(v_a_765_);
lean_dec_ref_known(v_a_748_, 2);
v___x_766_ = lean_unsigned_to_nat(0u);
v___x_767_ = lean_nat_dec_eq(v_k_764_, v___x_766_);
if (v___x_767_ == 0)
{
lean_object* v___x_768_; lean_object* v___x_769_; 
v___x_768_ = lean_nat_to_int(v_k_764_);
v___x_769_ = lean_int_mul(v_coeff_747_, v___x_768_);
lean_dec(v___x_768_);
lean_dec(v_coeff_747_);
v_coeff_747_ = v___x_769_;
v_a_748_ = v_a_765_;
goto _start;
}
else
{
lean_dec(v_a_765_);
lean_dec(v_k_764_);
lean_dec(v_coeff_747_);
return v_a_749_;
}
}
case 6:
{
lean_object* v_k_771_; lean_object* v_a_772_; lean_object* v___x_773_; uint8_t v___x_774_; 
v_k_771_ = lean_ctor_get(v_a_748_, 0);
lean_inc(v_k_771_);
v_a_772_ = lean_ctor_get(v_a_748_, 1);
lean_inc(v_a_772_);
lean_dec_ref_known(v_a_748_, 2);
v___x_773_ = lean_obj_once(&l_Lean_Grind_Linarith_instReprExpr_repr___closed__22, &l_Lean_Grind_Linarith_instReprExpr_repr___closed__22_once, _init_l_Lean_Grind_Linarith_instReprExpr_repr___closed__22);
v___x_774_ = lean_int_dec_eq(v_k_771_, v___x_773_);
if (v___x_774_ == 0)
{
lean_object* v___x_775_; 
v___x_775_ = lean_int_mul(v_coeff_747_, v_k_771_);
lean_dec(v_k_771_);
lean_dec(v_coeff_747_);
v_coeff_747_ = v___x_775_;
v_a_748_ = v_a_772_;
goto _start;
}
else
{
lean_dec(v_a_772_);
lean_dec(v_k_771_);
lean_dec(v_coeff_747_);
return v_a_749_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_toPoly_x27(lean_object* v_e_777_){
_start:
{
lean_object* v___x_778_; lean_object* v___x_779_; lean_object* v___x_780_; 
v___x_778_ = lean_obj_once(&l_Lean_Grind_Linarith_instReprExpr_repr___closed__3, &l_Lean_Grind_Linarith_instReprExpr_repr___closed__3_once, _init_l_Lean_Grind_Linarith_instReprExpr_repr___closed__3);
v___x_779_ = lean_box(0);
v___x_780_ = l_Lean_Grind_Linarith_Expr_toPoly_x27_go(v___x_778_, v_e_777_, v___x_779_);
return v___x_780_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_norm(lean_object* v_e_781_){
_start:
{
lean_object* v___x_782_; lean_object* v___x_783_; 
v___x_782_ = l_Lean_Grind_Linarith_Expr_toPoly_x27(v_e_781_);
v___x_783_ = l_Lean_Grind_Linarith_Poly_norm(v___x_782_);
return v___x_783_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_mul_x27(lean_object* v_p_784_, lean_object* v_k_785_){
_start:
{
if (!lean_is_scalar(v_p_784_))
{
lean_object* v_k_786_; lean_object* v_v_787_; lean_object* v_p_788_; lean_object* v___x_790_; uint8_t v_isShared_791_; uint8_t v_isSharedCheck_797_; 
v_k_786_ = lean_ctor_get(v_p_784_, 0);
v_v_787_ = lean_ctor_get(v_p_784_, 1);
v_p_788_ = lean_ctor_get(v_p_784_, 2);
v_isSharedCheck_797_ = !lean_is_exclusive(v_p_784_);
if (v_isSharedCheck_797_ == 0)
{
v___x_790_ = v_p_784_;
v_isShared_791_ = v_isSharedCheck_797_;
goto v_resetjp_789_;
}
else
{
lean_inc(v_p_788_);
lean_inc(v_v_787_);
lean_inc(v_k_786_);
lean_dec(v_p_784_);
v___x_790_ = lean_box(0);
v_isShared_791_ = v_isSharedCheck_797_;
goto v_resetjp_789_;
}
v_resetjp_789_:
{
lean_object* v___x_792_; lean_object* v___x_793_; lean_object* v___x_795_; 
v___x_792_ = lean_int_mul(v_k_785_, v_k_786_);
lean_dec(v_k_786_);
v___x_793_ = l_Lean_Grind_Linarith_Poly_mul_x27(v_p_788_, v_k_785_);
if (v_isShared_791_ == 0)
{
lean_ctor_set(v___x_790_, 2, v___x_793_);
lean_ctor_set(v___x_790_, 0, v___x_792_);
v___x_795_ = v___x_790_;
goto v_reusejp_794_;
}
else
{
lean_object* v_reuseFailAlloc_796_; 
v_reuseFailAlloc_796_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_796_, 0, v___x_792_);
lean_ctor_set(v_reuseFailAlloc_796_, 1, v_v_787_);
lean_ctor_set(v_reuseFailAlloc_796_, 2, v___x_793_);
v___x_795_ = v_reuseFailAlloc_796_;
goto v_reusejp_794_;
}
v_reusejp_794_:
{
return v___x_795_;
}
}
}
else
{
return v_p_784_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_mul_x27___boxed(lean_object* v_p_798_, lean_object* v_k_799_){
_start:
{
lean_object* v_res_800_; 
v_res_800_ = l_Lean_Grind_Linarith_Poly_mul_x27(v_p_798_, v_k_799_);
lean_dec(v_k_799_);
return v_res_800_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_mul(lean_object* v_p_801_, lean_object* v_k_802_){
_start:
{
lean_object* v___x_803_; uint8_t v___x_804_; 
v___x_803_ = lean_obj_once(&l_Lean_Grind_Linarith_instReprExpr_repr___closed__22, &l_Lean_Grind_Linarith_instReprExpr_repr___closed__22_once, _init_l_Lean_Grind_Linarith_instReprExpr_repr___closed__22);
v___x_804_ = lean_int_dec_eq(v_k_802_, v___x_803_);
if (v___x_804_ == 0)
{
lean_object* v___x_805_; 
v___x_805_ = l_Lean_Grind_Linarith_Poly_mul_x27(v_p_801_, v_k_802_);
return v___x_805_;
}
else
{
lean_object* v___x_806_; 
lean_dec(v_p_801_);
v___x_806_ = lean_box(0);
return v___x_806_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_mul___boxed(lean_object* v_p_807_, lean_object* v_k_808_){
_start:
{
lean_object* v_res_809_; 
v_res_809_ = l_Lean_Grind_Linarith_Poly_mul(v_p_807_, v_k_808_);
lean_dec(v_k_808_);
return v_res_809_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_leadCoeff(lean_object* v_p_810_){
_start:
{
if (!lean_is_scalar(v_p_810_))
{
lean_object* v_k_812_; 
v_k_812_ = lean_ctor_get(v_p_810_, 0);
lean_inc(v_k_812_);
return v_k_812_;
}
else
{
lean_object* v___x_811_; 
v___x_811_ = lean_obj_once(&l_Lean_Grind_Linarith_instReprExpr_repr___closed__3, &l_Lean_Grind_Linarith_instReprExpr_repr___closed__3_once, _init_l_Lean_Grind_Linarith_instReprExpr_repr___closed__3);
return v___x_811_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_leadCoeff___boxed(lean_object* v_p_813_){
_start:
{
lean_object* v_res_814_; 
v_res_814_ = l_Lean_Grind_Linarith_Poly_leadCoeff(v_p_813_);
lean_dec(v_p_813_);
return v_res_814_;
}
}
lean_object* runtime_initialize_Init_Grind_Ordered_Ring(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Ring_Field(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Int_Kernel(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Ord_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_AC(uint8_t builtin);
lean_object* runtime_initialize_Init_LawfulBEqTactics(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Bool(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_RArray(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Int_DivMod_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Ordered_Order(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
lean_object* runtime_initialize_Init_WFTactics(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Int_Repr(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Grind_Ordered_Linarith(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Grind_Ordered_Ring(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Ring_Field(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Int_Kernel(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Ord_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_AC(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_LawfulBEqTactics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Bool(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_RArray(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Int_DivMod_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Ordered_Order(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_WFTactics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Int_Repr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Grind_Linarith_instInhabitedExpr_default = _init_l_Lean_Grind_Linarith_instInhabitedExpr_default();
lean_mark_persistent(l_Lean_Grind_Linarith_instInhabitedExpr_default);
l_Lean_Grind_Linarith_instInhabitedExpr = _init_l_Lean_Grind_Linarith_instInhabitedExpr();
lean_mark_persistent(l_Lean_Grind_Linarith_instInhabitedExpr);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Grind_Ordered_Linarith(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Grind_Ordered_Ring(uint8_t builtin);
lean_object* initialize_Init_Grind_Ring_Field(uint8_t builtin);
lean_object* initialize_Init_Data_Int_Kernel(uint8_t builtin);
lean_object* initialize_Init_Data_Ord_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_AC(uint8_t builtin);
lean_object* initialize_Init_LawfulBEqTactics(uint8_t builtin);
lean_object* initialize_Init_Data_Bool(uint8_t builtin);
lean_object* initialize_Init_Data_RArray(uint8_t builtin);
lean_object* initialize_Init_Data_Int_DivMod_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Grind_Ordered_Order(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
lean_object* initialize_Init_WFTactics(uint8_t builtin);
lean_object* initialize_Init_Data_Int_Repr(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Grind_Ordered_Linarith(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Grind_Ordered_Ring(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Ring_Field(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Int_Kernel(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Ord_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_AC(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_LawfulBEqTactics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Bool(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_RArray(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Int_DivMod_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Ordered_Order(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_WFTactics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Int_Repr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Ordered_Linarith(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Grind_Ordered_Linarith(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Grind_Ordered_Linarith(builtin);
}
#ifdef __cplusplus
}
#endif
