// Lean compiler output
// Module: Init.Grind.Ring.CommSolver
// Imports: public import Init.Data.Ord.Basic public import Init.Grind.Ring.Field public import Init.Grind.Ordered.Ring public import Init.GrindInstances.Ring.Int import all Init.Data.Ord.Basic import Init.LawfulBEqTactics public import Init.Classical public import Init.Data.Bool public import Init.Data.Int.DivMod.Lemmas public import Init.Data.Int.Kernel public import Init.Data.RArray public import Init.Ext public import Init.Data.Hashable import Init.Data.Int.LemmasAux import Init.Data.Nat.Internal.Linear import Init.Grind.Ordered.Order import Init.Omega import Init.WFTactics import Init.Data.Int.Repr public import Init.Data.Nat.Gcd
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
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
uint8_t lean_int_dec_eq(lean_object*, lean_object*);
lean_object* lean_int_add(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t l_Nat_blt(lean_object*, lean_object*);
lean_object* l_Lean_Grind_Ring_toIntModule___redArg(lean_object*);
lean_object* l_Lean_RArray_getImpl___redArg(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_length(lean_object*);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_abs(lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
lean_object* l_Int_repr(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_int_mul(lean_object*, lean_object*);
lean_object* lean_nat_gcd(lean_object*, lean_object*);
lean_object* lean_int_emod(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* lean_int_neg(lean_object*);
lean_object* l_Int_pow(lean_object*, lean_object*);
lean_object* lean_int_ediv(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_num_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_num_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_natCast_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_natCast_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_intCast_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_intCast_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_var_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_var_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_neg_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_neg_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_add_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_add_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_sub_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_sub_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_mul_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_mul_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_pow_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_pow_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0;
static lean_once_cell_t l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__1;
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instInhabitedExpr_default;
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instInhabitedExpr;
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_instBEqExpr_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instBEqExpr_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Grind_CommRing_instBEqExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Grind_CommRing_instBEqExpr_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Grind_CommRing_instBEqExpr___closed__0 = (const lean_object*)&l_Lean_Grind_CommRing_instBEqExpr___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Grind_CommRing_instBEqExpr = (const lean_object*)&l_Lean_Grind_CommRing_instBEqExpr___closed__0_value;
LEAN_EXPORT uint64_t l_Lean_Grind_CommRing_instHashableExpr_hash(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instHashableExpr_hash___boxed(lean_object*);
static const lean_closure_object l_Lean_Grind_CommRing_instHashableExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Grind_CommRing_instHashableExpr_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Grind_CommRing_instHashableExpr___closed__0 = (const lean_object*)&l_Lean_Grind_CommRing_instHashableExpr___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Grind_CommRing_instHashableExpr = (const lean_object*)&l_Lean_Grind_CommRing_instHashableExpr___closed__0_value;
static const lean_string_object l_Lean_Grind_CommRing_instReprExpr_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Lean.Grind.CommRing.Expr.num"};
static const lean_object* l_Lean_Grind_CommRing_instReprExpr_repr___closed__0 = (const lean_object*)&l_Lean_Grind_CommRing_instReprExpr_repr___closed__0_value;
static const lean_ctor_object l_Lean_Grind_CommRing_instReprExpr_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Grind_CommRing_instReprExpr_repr___closed__0_value)}};
static const lean_object* l_Lean_Grind_CommRing_instReprExpr_repr___closed__1 = (const lean_object*)&l_Lean_Grind_CommRing_instReprExpr_repr___closed__1_value;
static const lean_ctor_object l_Lean_Grind_CommRing_instReprExpr_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Grind_CommRing_instReprExpr_repr___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Grind_CommRing_instReprExpr_repr___closed__2 = (const lean_object*)&l_Lean_Grind_CommRing_instReprExpr_repr___closed__2_value;
static lean_once_cell_t l_Lean_Grind_CommRing_instReprExpr_repr___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Grind_CommRing_instReprExpr_repr___closed__3;
static lean_once_cell_t l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Grind_CommRing_instReprExpr_repr___closed__4;
static const lean_string_object l_Lean_Grind_CommRing_instReprExpr_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "Lean.Grind.CommRing.Expr.natCast"};
static const lean_object* l_Lean_Grind_CommRing_instReprExpr_repr___closed__5 = (const lean_object*)&l_Lean_Grind_CommRing_instReprExpr_repr___closed__5_value;
static const lean_ctor_object l_Lean_Grind_CommRing_instReprExpr_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Grind_CommRing_instReprExpr_repr___closed__5_value)}};
static const lean_object* l_Lean_Grind_CommRing_instReprExpr_repr___closed__6 = (const lean_object*)&l_Lean_Grind_CommRing_instReprExpr_repr___closed__6_value;
static const lean_ctor_object l_Lean_Grind_CommRing_instReprExpr_repr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Grind_CommRing_instReprExpr_repr___closed__6_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Grind_CommRing_instReprExpr_repr___closed__7 = (const lean_object*)&l_Lean_Grind_CommRing_instReprExpr_repr___closed__7_value;
static const lean_string_object l_Lean_Grind_CommRing_instReprExpr_repr___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "Lean.Grind.CommRing.Expr.intCast"};
static const lean_object* l_Lean_Grind_CommRing_instReprExpr_repr___closed__8 = (const lean_object*)&l_Lean_Grind_CommRing_instReprExpr_repr___closed__8_value;
static const lean_ctor_object l_Lean_Grind_CommRing_instReprExpr_repr___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Grind_CommRing_instReprExpr_repr___closed__8_value)}};
static const lean_object* l_Lean_Grind_CommRing_instReprExpr_repr___closed__9 = (const lean_object*)&l_Lean_Grind_CommRing_instReprExpr_repr___closed__9_value;
static const lean_ctor_object l_Lean_Grind_CommRing_instReprExpr_repr___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Grind_CommRing_instReprExpr_repr___closed__9_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Grind_CommRing_instReprExpr_repr___closed__10 = (const lean_object*)&l_Lean_Grind_CommRing_instReprExpr_repr___closed__10_value;
static const lean_string_object l_Lean_Grind_CommRing_instReprExpr_repr___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Lean.Grind.CommRing.Expr.var"};
static const lean_object* l_Lean_Grind_CommRing_instReprExpr_repr___closed__11 = (const lean_object*)&l_Lean_Grind_CommRing_instReprExpr_repr___closed__11_value;
static const lean_ctor_object l_Lean_Grind_CommRing_instReprExpr_repr___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Grind_CommRing_instReprExpr_repr___closed__11_value)}};
static const lean_object* l_Lean_Grind_CommRing_instReprExpr_repr___closed__12 = (const lean_object*)&l_Lean_Grind_CommRing_instReprExpr_repr___closed__12_value;
static const lean_ctor_object l_Lean_Grind_CommRing_instReprExpr_repr___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Grind_CommRing_instReprExpr_repr___closed__12_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Grind_CommRing_instReprExpr_repr___closed__13 = (const lean_object*)&l_Lean_Grind_CommRing_instReprExpr_repr___closed__13_value;
static const lean_string_object l_Lean_Grind_CommRing_instReprExpr_repr___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Lean.Grind.CommRing.Expr.neg"};
static const lean_object* l_Lean_Grind_CommRing_instReprExpr_repr___closed__14 = (const lean_object*)&l_Lean_Grind_CommRing_instReprExpr_repr___closed__14_value;
static const lean_ctor_object l_Lean_Grind_CommRing_instReprExpr_repr___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Grind_CommRing_instReprExpr_repr___closed__14_value)}};
static const lean_object* l_Lean_Grind_CommRing_instReprExpr_repr___closed__15 = (const lean_object*)&l_Lean_Grind_CommRing_instReprExpr_repr___closed__15_value;
static const lean_ctor_object l_Lean_Grind_CommRing_instReprExpr_repr___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Grind_CommRing_instReprExpr_repr___closed__15_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Grind_CommRing_instReprExpr_repr___closed__16 = (const lean_object*)&l_Lean_Grind_CommRing_instReprExpr_repr___closed__16_value;
static const lean_string_object l_Lean_Grind_CommRing_instReprExpr_repr___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Lean.Grind.CommRing.Expr.add"};
static const lean_object* l_Lean_Grind_CommRing_instReprExpr_repr___closed__17 = (const lean_object*)&l_Lean_Grind_CommRing_instReprExpr_repr___closed__17_value;
static const lean_ctor_object l_Lean_Grind_CommRing_instReprExpr_repr___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Grind_CommRing_instReprExpr_repr___closed__17_value)}};
static const lean_object* l_Lean_Grind_CommRing_instReprExpr_repr___closed__18 = (const lean_object*)&l_Lean_Grind_CommRing_instReprExpr_repr___closed__18_value;
static const lean_ctor_object l_Lean_Grind_CommRing_instReprExpr_repr___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Grind_CommRing_instReprExpr_repr___closed__18_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Grind_CommRing_instReprExpr_repr___closed__19 = (const lean_object*)&l_Lean_Grind_CommRing_instReprExpr_repr___closed__19_value;
static const lean_string_object l_Lean_Grind_CommRing_instReprExpr_repr___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Lean.Grind.CommRing.Expr.sub"};
static const lean_object* l_Lean_Grind_CommRing_instReprExpr_repr___closed__20 = (const lean_object*)&l_Lean_Grind_CommRing_instReprExpr_repr___closed__20_value;
static const lean_ctor_object l_Lean_Grind_CommRing_instReprExpr_repr___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Grind_CommRing_instReprExpr_repr___closed__20_value)}};
static const lean_object* l_Lean_Grind_CommRing_instReprExpr_repr___closed__21 = (const lean_object*)&l_Lean_Grind_CommRing_instReprExpr_repr___closed__21_value;
static const lean_ctor_object l_Lean_Grind_CommRing_instReprExpr_repr___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Grind_CommRing_instReprExpr_repr___closed__21_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Grind_CommRing_instReprExpr_repr___closed__22 = (const lean_object*)&l_Lean_Grind_CommRing_instReprExpr_repr___closed__22_value;
static const lean_string_object l_Lean_Grind_CommRing_instReprExpr_repr___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Lean.Grind.CommRing.Expr.mul"};
static const lean_object* l_Lean_Grind_CommRing_instReprExpr_repr___closed__23 = (const lean_object*)&l_Lean_Grind_CommRing_instReprExpr_repr___closed__23_value;
static const lean_ctor_object l_Lean_Grind_CommRing_instReprExpr_repr___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Grind_CommRing_instReprExpr_repr___closed__23_value)}};
static const lean_object* l_Lean_Grind_CommRing_instReprExpr_repr___closed__24 = (const lean_object*)&l_Lean_Grind_CommRing_instReprExpr_repr___closed__24_value;
static const lean_ctor_object l_Lean_Grind_CommRing_instReprExpr_repr___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Grind_CommRing_instReprExpr_repr___closed__24_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Grind_CommRing_instReprExpr_repr___closed__25 = (const lean_object*)&l_Lean_Grind_CommRing_instReprExpr_repr___closed__25_value;
static const lean_string_object l_Lean_Grind_CommRing_instReprExpr_repr___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Lean.Grind.CommRing.Expr.pow"};
static const lean_object* l_Lean_Grind_CommRing_instReprExpr_repr___closed__26 = (const lean_object*)&l_Lean_Grind_CommRing_instReprExpr_repr___closed__26_value;
static const lean_ctor_object l_Lean_Grind_CommRing_instReprExpr_repr___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Grind_CommRing_instReprExpr_repr___closed__26_value)}};
static const lean_object* l_Lean_Grind_CommRing_instReprExpr_repr___closed__27 = (const lean_object*)&l_Lean_Grind_CommRing_instReprExpr_repr___closed__27_value;
static const lean_ctor_object l_Lean_Grind_CommRing_instReprExpr_repr___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Grind_CommRing_instReprExpr_repr___closed__27_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Grind_CommRing_instReprExpr_repr___closed__28 = (const lean_object*)&l_Lean_Grind_CommRing_instReprExpr_repr___closed__28_value;
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instReprExpr_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instReprExpr_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Grind_CommRing_instReprExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Grind_CommRing_instReprExpr_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Grind_CommRing_instReprExpr___closed__0 = (const lean_object*)&l_Lean_Grind_CommRing_instReprExpr___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Grind_CommRing_instReprExpr = (const lean_object*)&l_Lean_Grind_CommRing_instReprExpr___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Var_denote___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Var_denote___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Var_denote(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Var_denote___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_instBEqPower_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instBEqPower_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Grind_CommRing_instBEqPower___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Grind_CommRing_instBEqPower_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Grind_CommRing_instBEqPower___closed__0 = (const lean_object*)&l_Lean_Grind_CommRing_instBEqPower___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Grind_CommRing_instBEqPower = (const lean_object*)&l_Lean_Grind_CommRing_instBEqPower___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_instBEqPower_beq_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_instBEqPower_beq_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_instBEqPower_beq_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Grind_CommRing_instReprPower_repr_spec__0(lean_object*);
static const lean_string_object l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "{ "};
static const lean_object* l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__0 = (const lean_object*)&l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__0_value;
static const lean_string_object l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "x"};
static const lean_object* l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__1 = (const lean_object*)&l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__1_value)}};
static const lean_object* l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__2 = (const lean_object*)&l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__2_value)}};
static const lean_object* l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__3 = (const lean_object*)&l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__3_value;
static const lean_string_object l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__4 = (const lean_object*)&l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__4_value;
static const lean_ctor_object l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__4_value)}};
static const lean_object* l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__5 = (const lean_object*)&l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__5_value;
static const lean_ctor_object l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__3_value),((lean_object*)&l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__5_value)}};
static const lean_object* l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__6 = (const lean_object*)&l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__6_value;
static lean_once_cell_t l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__7;
static const lean_string_object l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__8 = (const lean_object*)&l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__8_value;
static const lean_ctor_object l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__8_value)}};
static const lean_object* l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__9 = (const lean_object*)&l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__9_value;
static const lean_string_object l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "k"};
static const lean_object* l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__10 = (const lean_object*)&l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__10_value;
static const lean_ctor_object l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__10_value)}};
static const lean_object* l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__11 = (const lean_object*)&l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__11_value;
static const lean_string_object l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " }"};
static const lean_object* l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__12 = (const lean_object*)&l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__12_value;
static lean_once_cell_t l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__13;
static lean_once_cell_t l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__14;
static const lean_ctor_object l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__0_value)}};
static const lean_object* l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__15 = (const lean_object*)&l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__15_value;
static const lean_ctor_object l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__12_value)}};
static const lean_object* l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__16 = (const lean_object*)&l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__16_value;
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instReprPower_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instReprPower_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instReprPower_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Grind_CommRing_instReprPower___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Grind_CommRing_instReprPower_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Grind_CommRing_instReprPower___closed__0 = (const lean_object*)&l_Lean_Grind_CommRing_instReprPower___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Grind_CommRing_instReprPower = (const lean_object*)&l_Lean_Grind_CommRing_instReprPower___closed__0_value;
static const lean_ctor_object l_Lean_Grind_CommRing_instInhabitedPower_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Grind_CommRing_instInhabitedPower_default___closed__0 = (const lean_object*)&l_Lean_Grind_CommRing_instInhabitedPower_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Grind_CommRing_instInhabitedPower_default = (const lean_object*)&l_Lean_Grind_CommRing_instInhabitedPower_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Grind_CommRing_instInhabitedPower = (const lean_object*)&l_Lean_Grind_CommRing_instInhabitedPower_default___closed__0_value;
LEAN_EXPORT uint64_t l_Lean_Grind_CommRing_instHashablePower_hash(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instHashablePower_hash___boxed(lean_object*);
static const lean_closure_object l_Lean_Grind_CommRing_instHashablePower___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Grind_CommRing_instHashablePower_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Grind_CommRing_instHashablePower___closed__0 = (const lean_object*)&l_Lean_Grind_CommRing_instHashablePower___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Grind_CommRing_instHashablePower = (const lean_object*)&l_Lean_Grind_CommRing_instHashablePower___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Power_varLt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Power_varLt___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Power_denote___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Power_denote___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Power_denote(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Power_denote___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_unit_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_unit_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_mult_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_mult_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_instBEqMon_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instBEqMon_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Grind_CommRing_instBEqMon___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Grind_CommRing_instBEqMon_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Grind_CommRing_instBEqMon___closed__0 = (const lean_object*)&l_Lean_Grind_CommRing_instBEqMon___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Grind_CommRing_instBEqMon = (const lean_object*)&l_Lean_Grind_CommRing_instBEqMon___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_instBEqMon_beq_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_instBEqMon_beq_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Grind_CommRing_instReprMon_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Lean.Grind.CommRing.Mon.unit"};
static const lean_object* l_Lean_Grind_CommRing_instReprMon_repr___closed__0 = (const lean_object*)&l_Lean_Grind_CommRing_instReprMon_repr___closed__0_value;
static const lean_ctor_object l_Lean_Grind_CommRing_instReprMon_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Grind_CommRing_instReprMon_repr___closed__0_value)}};
static const lean_object* l_Lean_Grind_CommRing_instReprMon_repr___closed__1 = (const lean_object*)&l_Lean_Grind_CommRing_instReprMon_repr___closed__1_value;
static const lean_string_object l_Lean_Grind_CommRing_instReprMon_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Lean.Grind.CommRing.Mon.mult"};
static const lean_object* l_Lean_Grind_CommRing_instReprMon_repr___closed__2 = (const lean_object*)&l_Lean_Grind_CommRing_instReprMon_repr___closed__2_value;
static const lean_ctor_object l_Lean_Grind_CommRing_instReprMon_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Grind_CommRing_instReprMon_repr___closed__2_value)}};
static const lean_object* l_Lean_Grind_CommRing_instReprMon_repr___closed__3 = (const lean_object*)&l_Lean_Grind_CommRing_instReprMon_repr___closed__3_value;
static const lean_ctor_object l_Lean_Grind_CommRing_instReprMon_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Grind_CommRing_instReprMon_repr___closed__3_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Grind_CommRing_instReprMon_repr___closed__4 = (const lean_object*)&l_Lean_Grind_CommRing_instReprMon_repr___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instReprMon_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instReprMon_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Grind_CommRing_instReprMon___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Grind_CommRing_instReprMon_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Grind_CommRing_instReprMon___closed__0 = (const lean_object*)&l_Lean_Grind_CommRing_instReprMon___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Grind_CommRing_instReprMon = (const lean_object*)&l_Lean_Grind_CommRing_instReprMon___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instInhabitedMon_default;
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instInhabitedMon;
LEAN_EXPORT uint64_t l_Lean_Grind_CommRing_instHashableMon_hash(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instHashableMon_hash___boxed(lean_object*);
static const lean_closure_object l_Lean_Grind_CommRing_instHashableMon___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Grind_CommRing_instHashableMon_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Grind_CommRing_instHashableMon___closed__0 = (const lean_object*)&l_Lean_Grind_CommRing_instHashableMon___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Grind_CommRing_instHashableMon = (const lean_object*)&l_Lean_Grind_CommRing_instHashableMon___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denote___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denote___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denote(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denote___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denote_x27_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denote_x27_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denote_x27___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denote_x27___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denote_x27(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denote_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_ofVar(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_concat(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_concat___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_mulPow(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_mulPow__nc(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_length(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_length___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_mul_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_mul_go___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_mul(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_mul__nc(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_degree(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_degree___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Var_revlex(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Var_revlex___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_powerRevlex(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_powerRevlex___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Power_revlex(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Power_revlex___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Mon_revlexWF(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_revlexWF___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Mon_revlexWF_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Mon_revlexWF_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Mon_revlexFuel(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_revlexFuel___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Mon_revlex(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_revlex___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Mon_grevlex(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_grevlex___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_num_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_num_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_add_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_add_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_instBEqPoly_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instBEqPoly_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Grind_CommRing_instBEqPoly___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Grind_CommRing_instBEqPoly_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Grind_CommRing_instBEqPoly___closed__0 = (const lean_object*)&l_Lean_Grind_CommRing_instBEqPoly___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Grind_CommRing_instBEqPoly = (const lean_object*)&l_Lean_Grind_CommRing_instBEqPoly___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_instBEqPoly_beq_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_instBEqPoly_beq_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Grind_CommRing_instReprPoly_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Lean.Grind.CommRing.Poly.num"};
static const lean_object* l_Lean_Grind_CommRing_instReprPoly_repr___closed__0 = (const lean_object*)&l_Lean_Grind_CommRing_instReprPoly_repr___closed__0_value;
static const lean_ctor_object l_Lean_Grind_CommRing_instReprPoly_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Grind_CommRing_instReprPoly_repr___closed__0_value)}};
static const lean_object* l_Lean_Grind_CommRing_instReprPoly_repr___closed__1 = (const lean_object*)&l_Lean_Grind_CommRing_instReprPoly_repr___closed__1_value;
static const lean_ctor_object l_Lean_Grind_CommRing_instReprPoly_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Grind_CommRing_instReprPoly_repr___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Grind_CommRing_instReprPoly_repr___closed__2 = (const lean_object*)&l_Lean_Grind_CommRing_instReprPoly_repr___closed__2_value;
static const lean_string_object l_Lean_Grind_CommRing_instReprPoly_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Lean.Grind.CommRing.Poly.add"};
static const lean_object* l_Lean_Grind_CommRing_instReprPoly_repr___closed__3 = (const lean_object*)&l_Lean_Grind_CommRing_instReprPoly_repr___closed__3_value;
static const lean_ctor_object l_Lean_Grind_CommRing_instReprPoly_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Grind_CommRing_instReprPoly_repr___closed__3_value)}};
static const lean_object* l_Lean_Grind_CommRing_instReprPoly_repr___closed__4 = (const lean_object*)&l_Lean_Grind_CommRing_instReprPoly_repr___closed__4_value;
static const lean_ctor_object l_Lean_Grind_CommRing_instReprPoly_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Grind_CommRing_instReprPoly_repr___closed__4_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Grind_CommRing_instReprPoly_repr___closed__5 = (const lean_object*)&l_Lean_Grind_CommRing_instReprPoly_repr___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instReprPoly_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instReprPoly_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Grind_CommRing_instReprPoly___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Grind_CommRing_instReprPoly_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Grind_CommRing_instReprPoly___closed__0 = (const lean_object*)&l_Lean_Grind_CommRing_instReprPoly___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Grind_CommRing_instReprPoly = (const lean_object*)&l_Lean_Grind_CommRing_instReprPoly___closed__0_value;
static lean_once_cell_t l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instInhabitedPoly_default;
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instInhabitedPoly;
LEAN_EXPORT uint64_t l_Lean_Grind_CommRing_instHashablePoly_hash(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instHashablePoly_hash___boxed(lean_object*);
static const lean_closure_object l_Lean_Grind_CommRing_instHashablePoly___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Grind_CommRing_instHashablePoly_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Grind_CommRing_instHashablePoly___closed__0 = (const lean_object*)&l_Lean_Grind_CommRing_instHashablePoly___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Grind_CommRing_instHashablePoly = (const lean_object*)&l_Lean_Grind_CommRing_instHashablePoly___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_denoteTerm___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_denoteTerm___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_denoteTerm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_denoteTerm___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote_x27_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote_x27_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote_x27___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote_x27___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote_x27(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_ofMon(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_ofVar(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Poly_isSorted(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_isSorted___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_addConst_go(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_addConst_go___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_addConst(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_addConst___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_insert_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_insert(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_concat(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulConst_go(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulConst_go___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulConst(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulConst___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMon_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMon_go___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMon(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMon___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMon__nc_go(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMon__nc_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMon__nc(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMon__nc___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_length(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_length___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_combine_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_combine(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mul_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mul(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mul__nc_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mul__nc(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Grind_CommRing_Poly_pow___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Grind_CommRing_Poly_pow___closed__0;
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_pow(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_pow___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_pow__nc(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_pow__nc___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Grind_CommRing_Expr_toPoly___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Grind_CommRing_Expr_toPoly___closed__0;
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_toPoly(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_degreeOf(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_degreeOf___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_cancelVar(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_cancelVar___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_cancelVar_x27(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_cancelVar_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_cancelVar(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_cancelVar___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_gcdCoeffs_go(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_gcdCoeffs_go___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_gcdCoeffs(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_gcdCoeffs___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_divConst(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_divConst___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_maxDegreeOf_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_maxDegreeOf_go___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_maxDegreeOf(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_maxDegreeOf___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_toPoly__nc(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_normEq0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_addConstC(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_addConstC___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_insertC_go(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_insertC(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_insertC___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulConstC_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulConstC_go___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulConstC(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulConstC___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMonC_go(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMonC_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMonC(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMonC___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMonC__nc_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMonC__nc_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMonC__nc(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMonC__nc___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_combineC(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_combine_go_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_combine_go_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_insert_go_match__1_splitter___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_insert_go_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_insert_go_match__1_splitter(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_insert_go_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulC_go(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulC(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulC__nc_go(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulC__nc(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_powC(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_powC___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_powC__nc(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_powC__nc___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_toPolyC_go(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_toPolyC(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_toPolyC__nc_go(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_toPolyC__nc(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Power_toExpr(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_toExpr_go(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Grind_CommRing_Mon_toExpr___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Grind_CommRing_Mon_toExpr___closed__0;
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_toExpr(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_toExpr_goTerm(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_toExpr_go(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_toExpr(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteList___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteList___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteList(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteList___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denoteAsIntModule_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denoteAsIntModule_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denoteAsIntModule_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denoteAsIntModule_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denoteAsIntModule___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denoteAsIntModule___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denoteAsIntModule(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denoteAsIntModule___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteAsIntModule___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteAsIntModule___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteAsIntModule(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteAsIntModule___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_eq__gcd__cert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_eq__gcd__cert___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_ctorIdx___impl(lean_object* v_x_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_tag_nat(v_x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_ctorIdx___impl___boxed(lean_object* v_x_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Lean_Grind_CommRing_Expr_ctorIdx___impl(v_x_3_);
lean_dec_ref(v_x_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_ctorElim___redArg(lean_object* v_t_5_, lean_object* v_k_6_){
_start:
{
switch(lean_obj_tag(v_t_5_))
{
case 4:
{
lean_object* v_a_7_; lean_object* v___x_8_; 
v_a_7_ = lean_ctor_get(v_t_5_, 0);
lean_inc_ref(v_a_7_);
lean_dec_ref_known(v_t_5_, 1);
v___x_8_ = lean_apply_1(v_k_6_, v_a_7_);
return v___x_8_;
}
case 5:
{
lean_object* v_a_9_; lean_object* v_b_10_; lean_object* v___x_11_; 
v_a_9_ = lean_ctor_get(v_t_5_, 0);
lean_inc_ref(v_a_9_);
v_b_10_ = lean_ctor_get(v_t_5_, 1);
lean_inc_ref(v_b_10_);
lean_dec_ref_known(v_t_5_, 2);
v___x_11_ = lean_apply_2(v_k_6_, v_a_9_, v_b_10_);
return v___x_11_;
}
case 6:
{
lean_object* v_a_12_; lean_object* v_b_13_; lean_object* v___x_14_; 
v_a_12_ = lean_ctor_get(v_t_5_, 0);
lean_inc_ref(v_a_12_);
v_b_13_ = lean_ctor_get(v_t_5_, 1);
lean_inc_ref(v_b_13_);
lean_dec_ref_known(v_t_5_, 2);
v___x_14_ = lean_apply_2(v_k_6_, v_a_12_, v_b_13_);
return v___x_14_;
}
case 7:
{
lean_object* v_a_15_; lean_object* v_b_16_; lean_object* v___x_17_; 
v_a_15_ = lean_ctor_get(v_t_5_, 0);
lean_inc_ref(v_a_15_);
v_b_16_ = lean_ctor_get(v_t_5_, 1);
lean_inc_ref(v_b_16_);
lean_dec_ref_known(v_t_5_, 2);
v___x_17_ = lean_apply_2(v_k_6_, v_a_15_, v_b_16_);
return v___x_17_;
}
case 8:
{
lean_object* v_a_18_; lean_object* v_k_19_; lean_object* v___x_20_; 
v_a_18_ = lean_ctor_get(v_t_5_, 0);
lean_inc_ref(v_a_18_);
v_k_19_ = lean_ctor_get(v_t_5_, 1);
lean_inc(v_k_19_);
lean_dec_ref_known(v_t_5_, 2);
v___x_20_ = lean_apply_2(v_k_6_, v_a_18_, v_k_19_);
return v___x_20_;
}
default: 
{
lean_object* v_k_21_; lean_object* v___x_22_; 
v_k_21_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_k_21_);
lean_dec_ref(v_t_5_);
v___x_22_ = lean_apply_1(v_k_6_, v_k_21_);
return v___x_22_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_ctorElim(lean_object* v_motive_23_, lean_object* v_ctorIdx_24_, lean_object* v_t_25_, lean_object* v_h_26_, lean_object* v_k_27_){
_start:
{
lean_object* v___x_28_; 
v___x_28_ = l_Lean_Grind_CommRing_Expr_ctorElim___redArg(v_t_25_, v_k_27_);
return v___x_28_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_ctorElim___boxed(lean_object* v_motive_29_, lean_object* v_ctorIdx_30_, lean_object* v_t_31_, lean_object* v_h_32_, lean_object* v_k_33_){
_start:
{
lean_object* v_res_34_; 
v_res_34_ = l_Lean_Grind_CommRing_Expr_ctorElim(v_motive_29_, v_ctorIdx_30_, v_t_31_, v_h_32_, v_k_33_);
lean_dec(v_ctorIdx_30_);
return v_res_34_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_num_elim___redArg(lean_object* v_t_35_, lean_object* v_num_36_){
_start:
{
lean_object* v___x_37_; 
v___x_37_ = l_Lean_Grind_CommRing_Expr_ctorElim___redArg(v_t_35_, v_num_36_);
return v___x_37_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_num_elim(lean_object* v_motive_38_, lean_object* v_t_39_, lean_object* v_h_40_, lean_object* v_num_41_){
_start:
{
lean_object* v___x_42_; 
v___x_42_ = l_Lean_Grind_CommRing_Expr_ctorElim___redArg(v_t_39_, v_num_41_);
return v___x_42_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_natCast_elim___redArg(lean_object* v_t_43_, lean_object* v_natCast_44_){
_start:
{
lean_object* v___x_45_; 
v___x_45_ = l_Lean_Grind_CommRing_Expr_ctorElim___redArg(v_t_43_, v_natCast_44_);
return v___x_45_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_natCast_elim(lean_object* v_motive_46_, lean_object* v_t_47_, lean_object* v_h_48_, lean_object* v_natCast_49_){
_start:
{
lean_object* v___x_50_; 
v___x_50_ = l_Lean_Grind_CommRing_Expr_ctorElim___redArg(v_t_47_, v_natCast_49_);
return v___x_50_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_intCast_elim___redArg(lean_object* v_t_51_, lean_object* v_intCast_52_){
_start:
{
lean_object* v___x_53_; 
v___x_53_ = l_Lean_Grind_CommRing_Expr_ctorElim___redArg(v_t_51_, v_intCast_52_);
return v___x_53_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_intCast_elim(lean_object* v_motive_54_, lean_object* v_t_55_, lean_object* v_h_56_, lean_object* v_intCast_57_){
_start:
{
lean_object* v___x_58_; 
v___x_58_ = l_Lean_Grind_CommRing_Expr_ctorElim___redArg(v_t_55_, v_intCast_57_);
return v___x_58_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_var_elim___redArg(lean_object* v_t_59_, lean_object* v_var_60_){
_start:
{
lean_object* v___x_61_; 
v___x_61_ = l_Lean_Grind_CommRing_Expr_ctorElim___redArg(v_t_59_, v_var_60_);
return v___x_61_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_var_elim(lean_object* v_motive_62_, lean_object* v_t_63_, lean_object* v_h_64_, lean_object* v_var_65_){
_start:
{
lean_object* v___x_66_; 
v___x_66_ = l_Lean_Grind_CommRing_Expr_ctorElim___redArg(v_t_63_, v_var_65_);
return v___x_66_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_neg_elim___redArg(lean_object* v_t_67_, lean_object* v_neg_68_){
_start:
{
lean_object* v___x_69_; 
v___x_69_ = l_Lean_Grind_CommRing_Expr_ctorElim___redArg(v_t_67_, v_neg_68_);
return v___x_69_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_neg_elim(lean_object* v_motive_70_, lean_object* v_t_71_, lean_object* v_h_72_, lean_object* v_neg_73_){
_start:
{
lean_object* v___x_74_; 
v___x_74_ = l_Lean_Grind_CommRing_Expr_ctorElim___redArg(v_t_71_, v_neg_73_);
return v___x_74_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_add_elim___redArg(lean_object* v_t_75_, lean_object* v_add_76_){
_start:
{
lean_object* v___x_77_; 
v___x_77_ = l_Lean_Grind_CommRing_Expr_ctorElim___redArg(v_t_75_, v_add_76_);
return v___x_77_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_add_elim(lean_object* v_motive_78_, lean_object* v_t_79_, lean_object* v_h_80_, lean_object* v_add_81_){
_start:
{
lean_object* v___x_82_; 
v___x_82_ = l_Lean_Grind_CommRing_Expr_ctorElim___redArg(v_t_79_, v_add_81_);
return v___x_82_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_sub_elim___redArg(lean_object* v_t_83_, lean_object* v_sub_84_){
_start:
{
lean_object* v___x_85_; 
v___x_85_ = l_Lean_Grind_CommRing_Expr_ctorElim___redArg(v_t_83_, v_sub_84_);
return v___x_85_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_sub_elim(lean_object* v_motive_86_, lean_object* v_t_87_, lean_object* v_h_88_, lean_object* v_sub_89_){
_start:
{
lean_object* v___x_90_; 
v___x_90_ = l_Lean_Grind_CommRing_Expr_ctorElim___redArg(v_t_87_, v_sub_89_);
return v___x_90_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_mul_elim___redArg(lean_object* v_t_91_, lean_object* v_mul_92_){
_start:
{
lean_object* v___x_93_; 
v___x_93_ = l_Lean_Grind_CommRing_Expr_ctorElim___redArg(v_t_91_, v_mul_92_);
return v___x_93_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_mul_elim(lean_object* v_motive_94_, lean_object* v_t_95_, lean_object* v_h_96_, lean_object* v_mul_97_){
_start:
{
lean_object* v___x_98_; 
v___x_98_ = l_Lean_Grind_CommRing_Expr_ctorElim___redArg(v_t_95_, v_mul_97_);
return v___x_98_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_pow_elim___redArg(lean_object* v_t_99_, lean_object* v_pow_100_){
_start:
{
lean_object* v___x_101_; 
v___x_101_ = l_Lean_Grind_CommRing_Expr_ctorElim___redArg(v_t_99_, v_pow_100_);
return v___x_101_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_pow_elim(lean_object* v_motive_102_, lean_object* v_t_103_, lean_object* v_h_104_, lean_object* v_pow_105_){
_start:
{
lean_object* v___x_106_; 
v___x_106_ = l_Lean_Grind_CommRing_Expr_ctorElim___redArg(v_t_103_, v_pow_105_);
return v___x_106_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0(void){
_start:
{
lean_object* v___x_107_; lean_object* v___x_108_; 
v___x_107_ = lean_unsigned_to_nat(0u);
v___x_108_ = lean_nat_to_int(v___x_107_);
return v___x_108_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__1(void){
_start:
{
lean_object* v___x_109_; lean_object* v___x_110_; 
v___x_109_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_110_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_110_, 0, v___x_109_);
return v___x_110_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_instInhabitedExpr_default(void){
_start:
{
lean_object* v___x_111_; 
v___x_111_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__1, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__1_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__1);
return v___x_111_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_instInhabitedExpr(void){
_start:
{
lean_object* v___x_112_; 
v___x_112_ = l_Lean_Grind_CommRing_instInhabitedExpr_default;
return v___x_112_;
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_instBEqExpr_beq(lean_object* v_x_113_, lean_object* v_x_114_){
_start:
{
lean_object* v_a_116_; lean_object* v_a_117_; lean_object* v_b_118_; lean_object* v_b_119_; 
switch(lean_obj_tag(v_x_113_))
{
case 0:
{
if (lean_obj_tag(v_x_114_) == 0)
{
lean_object* v_k_122_; lean_object* v_k_123_; uint8_t v___x_124_; 
v_k_122_ = lean_ctor_get(v_x_113_, 0);
v_k_123_ = lean_ctor_get(v_x_114_, 0);
v___x_124_ = lean_int_dec_eq(v_k_122_, v_k_123_);
return v___x_124_;
}
else
{
uint8_t v___x_125_; 
v___x_125_ = 0;
return v___x_125_;
}
}
case 1:
{
if (lean_obj_tag(v_x_114_) == 1)
{
lean_object* v_k_126_; lean_object* v_k_127_; uint8_t v___x_128_; 
v_k_126_ = lean_ctor_get(v_x_113_, 0);
v_k_127_ = lean_ctor_get(v_x_114_, 0);
v___x_128_ = lean_nat_dec_eq(v_k_126_, v_k_127_);
return v___x_128_;
}
else
{
uint8_t v___x_129_; 
v___x_129_ = 0;
return v___x_129_;
}
}
case 2:
{
if (lean_obj_tag(v_x_114_) == 2)
{
lean_object* v_k_130_; lean_object* v_k_131_; uint8_t v___x_132_; 
v_k_130_ = lean_ctor_get(v_x_113_, 0);
v_k_131_ = lean_ctor_get(v_x_114_, 0);
v___x_132_ = lean_int_dec_eq(v_k_130_, v_k_131_);
return v___x_132_;
}
else
{
uint8_t v___x_133_; 
v___x_133_ = 0;
return v___x_133_;
}
}
case 3:
{
if (lean_obj_tag(v_x_114_) == 3)
{
lean_object* v_i_134_; lean_object* v_i_135_; uint8_t v___x_136_; 
v_i_134_ = lean_ctor_get(v_x_113_, 0);
v_i_135_ = lean_ctor_get(v_x_114_, 0);
v___x_136_ = lean_nat_dec_eq(v_i_134_, v_i_135_);
return v___x_136_;
}
else
{
uint8_t v___x_137_; 
v___x_137_ = 0;
return v___x_137_;
}
}
case 4:
{
if (lean_obj_tag(v_x_114_) == 4)
{
lean_object* v_a_138_; lean_object* v_a_139_; 
v_a_138_ = lean_ctor_get(v_x_113_, 0);
v_a_139_ = lean_ctor_get(v_x_114_, 0);
v_x_113_ = v_a_138_;
v_x_114_ = v_a_139_;
goto _start;
}
else
{
uint8_t v___x_141_; 
v___x_141_ = 0;
return v___x_141_;
}
}
case 5:
{
if (lean_obj_tag(v_x_114_) == 5)
{
lean_object* v_a_142_; lean_object* v_b_143_; lean_object* v_a_144_; lean_object* v_b_145_; 
v_a_142_ = lean_ctor_get(v_x_113_, 0);
v_b_143_ = lean_ctor_get(v_x_113_, 1);
v_a_144_ = lean_ctor_get(v_x_114_, 0);
v_b_145_ = lean_ctor_get(v_x_114_, 1);
v_a_116_ = v_a_142_;
v_a_117_ = v_b_143_;
v_b_118_ = v_a_144_;
v_b_119_ = v_b_145_;
goto v___jp_115_;
}
else
{
uint8_t v___x_146_; 
v___x_146_ = 0;
return v___x_146_;
}
}
case 6:
{
if (lean_obj_tag(v_x_114_) == 6)
{
lean_object* v_a_147_; lean_object* v_b_148_; lean_object* v_a_149_; lean_object* v_b_150_; 
v_a_147_ = lean_ctor_get(v_x_113_, 0);
v_b_148_ = lean_ctor_get(v_x_113_, 1);
v_a_149_ = lean_ctor_get(v_x_114_, 0);
v_b_150_ = lean_ctor_get(v_x_114_, 1);
v_a_116_ = v_a_147_;
v_a_117_ = v_b_148_;
v_b_118_ = v_a_149_;
v_b_119_ = v_b_150_;
goto v___jp_115_;
}
else
{
uint8_t v___x_151_; 
v___x_151_ = 0;
return v___x_151_;
}
}
case 7:
{
if (lean_obj_tag(v_x_114_) == 7)
{
lean_object* v_a_152_; lean_object* v_b_153_; lean_object* v_a_154_; lean_object* v_b_155_; 
v_a_152_ = lean_ctor_get(v_x_113_, 0);
v_b_153_ = lean_ctor_get(v_x_113_, 1);
v_a_154_ = lean_ctor_get(v_x_114_, 0);
v_b_155_ = lean_ctor_get(v_x_114_, 1);
v_a_116_ = v_a_152_;
v_a_117_ = v_b_153_;
v_b_118_ = v_a_154_;
v_b_119_ = v_b_155_;
goto v___jp_115_;
}
else
{
uint8_t v___x_156_; 
v___x_156_ = 0;
return v___x_156_;
}
}
default: 
{
if (lean_obj_tag(v_x_114_) == 8)
{
lean_object* v_a_157_; lean_object* v_k_158_; lean_object* v_a_159_; lean_object* v_k_160_; uint8_t v___x_161_; 
v_a_157_ = lean_ctor_get(v_x_113_, 0);
v_k_158_ = lean_ctor_get(v_x_113_, 1);
v_a_159_ = lean_ctor_get(v_x_114_, 0);
v_k_160_ = lean_ctor_get(v_x_114_, 1);
v___x_161_ = l_Lean_Grind_CommRing_instBEqExpr_beq(v_a_157_, v_a_159_);
if (v___x_161_ == 0)
{
return v___x_161_;
}
else
{
uint8_t v___x_162_; 
v___x_162_ = lean_nat_dec_eq(v_k_158_, v_k_160_);
return v___x_162_;
}
}
else
{
uint8_t v___x_163_; 
v___x_163_ = 0;
return v___x_163_;
}
}
}
v___jp_115_:
{
uint8_t v___x_120_; 
v___x_120_ = l_Lean_Grind_CommRing_instBEqExpr_beq(v_a_116_, v_b_118_);
if (v___x_120_ == 0)
{
return v___x_120_;
}
else
{
v_x_113_ = v_a_117_;
v_x_114_ = v_b_119_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instBEqExpr_beq___boxed(lean_object* v_x_164_, lean_object* v_x_165_){
_start:
{
uint8_t v_res_166_; lean_object* v_r_167_; 
v_res_166_ = l_Lean_Grind_CommRing_instBEqExpr_beq(v_x_164_, v_x_165_);
lean_dec_ref(v_x_165_);
lean_dec_ref(v_x_164_);
v_r_167_ = lean_box(v_res_166_);
return v_r_167_;
}
}
LEAN_EXPORT uint64_t l_Lean_Grind_CommRing_instHashableExpr_hash(lean_object* v_t_170_){
_start:
{
switch(lean_obj_tag(v_t_170_))
{
case 0:
{
lean_object* v_k_171_; uint64_t v___x_172_; lean_object* v_intZero_173_; uint8_t v_isNeg_174_; 
v_k_171_ = lean_ctor_get(v_t_170_, 0);
v___x_172_ = 0ULL;
v_intZero_173_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v_isNeg_174_ = lean_int_dec_lt(v_k_171_, v_intZero_173_);
if (v_isNeg_174_ == 0)
{
lean_object* v_a_175_; lean_object* v___x_176_; lean_object* v___x_177_; uint64_t v___x_178_; uint64_t v___x_179_; 
v_a_175_ = lean_nat_abs(v_k_171_);
v___x_176_ = lean_unsigned_to_nat(2u);
v___x_177_ = lean_nat_mul(v___x_176_, v_a_175_);
lean_dec(v_a_175_);
v___x_178_ = lean_uint64_of_nat(v___x_177_);
lean_dec(v___x_177_);
v___x_179_ = lean_uint64_mix_hash(v___x_172_, v___x_178_);
return v___x_179_;
}
else
{
lean_object* v_abs_180_; lean_object* v_one_181_; lean_object* v_a_182_; lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v___x_185_; uint64_t v___x_186_; uint64_t v___x_187_; 
v_abs_180_ = lean_nat_abs(v_k_171_);
v_one_181_ = lean_unsigned_to_nat(1u);
v_a_182_ = lean_nat_sub(v_abs_180_, v_one_181_);
lean_dec(v_abs_180_);
v___x_183_ = lean_unsigned_to_nat(2u);
v___x_184_ = lean_nat_mul(v___x_183_, v_a_182_);
lean_dec(v_a_182_);
v___x_185_ = lean_nat_add(v___x_184_, v_one_181_);
lean_dec(v___x_184_);
v___x_186_ = lean_uint64_of_nat(v___x_185_);
lean_dec(v___x_185_);
v___x_187_ = lean_uint64_mix_hash(v___x_172_, v___x_186_);
return v___x_187_;
}
}
case 1:
{
lean_object* v_k_188_; uint64_t v___x_189_; uint64_t v___x_190_; uint64_t v___x_191_; 
v_k_188_ = lean_ctor_get(v_t_170_, 0);
v___x_189_ = 1ULL;
v___x_190_ = lean_uint64_of_nat(v_k_188_);
v___x_191_ = lean_uint64_mix_hash(v___x_189_, v___x_190_);
return v___x_191_;
}
case 2:
{
lean_object* v_k_192_; uint64_t v___x_193_; lean_object* v_intZero_194_; uint8_t v_isNeg_195_; 
v_k_192_ = lean_ctor_get(v_t_170_, 0);
v___x_193_ = 2ULL;
v_intZero_194_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v_isNeg_195_ = lean_int_dec_lt(v_k_192_, v_intZero_194_);
if (v_isNeg_195_ == 0)
{
lean_object* v_a_196_; lean_object* v___x_197_; lean_object* v___x_198_; uint64_t v___x_199_; uint64_t v___x_200_; 
v_a_196_ = lean_nat_abs(v_k_192_);
v___x_197_ = lean_unsigned_to_nat(2u);
v___x_198_ = lean_nat_mul(v___x_197_, v_a_196_);
lean_dec(v_a_196_);
v___x_199_ = lean_uint64_of_nat(v___x_198_);
lean_dec(v___x_198_);
v___x_200_ = lean_uint64_mix_hash(v___x_193_, v___x_199_);
return v___x_200_;
}
else
{
lean_object* v_abs_201_; lean_object* v_one_202_; lean_object* v_a_203_; lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___x_206_; uint64_t v___x_207_; uint64_t v___x_208_; 
v_abs_201_ = lean_nat_abs(v_k_192_);
v_one_202_ = lean_unsigned_to_nat(1u);
v_a_203_ = lean_nat_sub(v_abs_201_, v_one_202_);
lean_dec(v_abs_201_);
v___x_204_ = lean_unsigned_to_nat(2u);
v___x_205_ = lean_nat_mul(v___x_204_, v_a_203_);
lean_dec(v_a_203_);
v___x_206_ = lean_nat_add(v___x_205_, v_one_202_);
lean_dec(v___x_205_);
v___x_207_ = lean_uint64_of_nat(v___x_206_);
lean_dec(v___x_206_);
v___x_208_ = lean_uint64_mix_hash(v___x_193_, v___x_207_);
return v___x_208_;
}
}
case 3:
{
lean_object* v_i_209_; uint64_t v___x_210_; uint64_t v___x_211_; uint64_t v___x_212_; 
v_i_209_ = lean_ctor_get(v_t_170_, 0);
v___x_210_ = 3ULL;
v___x_211_ = lean_uint64_of_nat(v_i_209_);
v___x_212_ = lean_uint64_mix_hash(v___x_210_, v___x_211_);
return v___x_212_;
}
case 4:
{
lean_object* v_a_213_; uint64_t v___x_214_; uint64_t v___x_215_; uint64_t v___x_216_; 
v_a_213_ = lean_ctor_get(v_t_170_, 0);
v___x_214_ = 4ULL;
v___x_215_ = l_Lean_Grind_CommRing_instHashableExpr_hash(v_a_213_);
v___x_216_ = lean_uint64_mix_hash(v___x_214_, v___x_215_);
return v___x_216_;
}
case 5:
{
lean_object* v_a_217_; lean_object* v_b_218_; uint64_t v___x_219_; uint64_t v___x_220_; uint64_t v___x_221_; uint64_t v___x_222_; uint64_t v___x_223_; 
v_a_217_ = lean_ctor_get(v_t_170_, 0);
v_b_218_ = lean_ctor_get(v_t_170_, 1);
v___x_219_ = 5ULL;
v___x_220_ = l_Lean_Grind_CommRing_instHashableExpr_hash(v_a_217_);
v___x_221_ = lean_uint64_mix_hash(v___x_219_, v___x_220_);
v___x_222_ = l_Lean_Grind_CommRing_instHashableExpr_hash(v_b_218_);
v___x_223_ = lean_uint64_mix_hash(v___x_221_, v___x_222_);
return v___x_223_;
}
case 6:
{
lean_object* v_a_224_; lean_object* v_b_225_; uint64_t v___x_226_; uint64_t v___x_227_; uint64_t v___x_228_; uint64_t v___x_229_; uint64_t v___x_230_; 
v_a_224_ = lean_ctor_get(v_t_170_, 0);
v_b_225_ = lean_ctor_get(v_t_170_, 1);
v___x_226_ = 6ULL;
v___x_227_ = l_Lean_Grind_CommRing_instHashableExpr_hash(v_a_224_);
v___x_228_ = lean_uint64_mix_hash(v___x_226_, v___x_227_);
v___x_229_ = l_Lean_Grind_CommRing_instHashableExpr_hash(v_b_225_);
v___x_230_ = lean_uint64_mix_hash(v___x_228_, v___x_229_);
return v___x_230_;
}
case 7:
{
lean_object* v_a_231_; lean_object* v_b_232_; uint64_t v___x_233_; uint64_t v___x_234_; uint64_t v___x_235_; uint64_t v___x_236_; uint64_t v___x_237_; 
v_a_231_ = lean_ctor_get(v_t_170_, 0);
v_b_232_ = lean_ctor_get(v_t_170_, 1);
v___x_233_ = 7ULL;
v___x_234_ = l_Lean_Grind_CommRing_instHashableExpr_hash(v_a_231_);
v___x_235_ = lean_uint64_mix_hash(v___x_233_, v___x_234_);
v___x_236_ = l_Lean_Grind_CommRing_instHashableExpr_hash(v_b_232_);
v___x_237_ = lean_uint64_mix_hash(v___x_235_, v___x_236_);
return v___x_237_;
}
default: 
{
lean_object* v_a_238_; lean_object* v_k_239_; uint64_t v___x_240_; uint64_t v___x_241_; uint64_t v___x_242_; uint64_t v___x_243_; uint64_t v___x_244_; 
v_a_238_ = lean_ctor_get(v_t_170_, 0);
v_k_239_ = lean_ctor_get(v_t_170_, 1);
v___x_240_ = 8ULL;
v___x_241_ = l_Lean_Grind_CommRing_instHashableExpr_hash(v_a_238_);
v___x_242_ = lean_uint64_mix_hash(v___x_240_, v___x_241_);
v___x_243_ = lean_uint64_of_nat(v_k_239_);
v___x_244_ = lean_uint64_mix_hash(v___x_242_, v___x_243_);
return v___x_244_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instHashableExpr_hash___boxed(lean_object* v_t_245_){
_start:
{
uint64_t v_res_246_; lean_object* v_r_247_; 
v_res_246_ = l_Lean_Grind_CommRing_instHashableExpr_hash(v_t_245_);
lean_dec_ref(v_t_245_);
v_r_247_ = lean_box_uint64(v_res_246_);
return v_r_247_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__3(void){
_start:
{
lean_object* v___x_256_; lean_object* v___x_257_; 
v___x_256_ = lean_unsigned_to_nat(2u);
v___x_257_ = lean_nat_to_int(v___x_256_);
return v___x_257_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4(void){
_start:
{
lean_object* v___x_258_; lean_object* v___x_259_; 
v___x_258_ = lean_unsigned_to_nat(1u);
v___x_259_ = lean_nat_to_int(v___x_258_);
return v___x_259_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instReprExpr_repr(lean_object* v_x_308_, lean_object* v_prec_309_){
_start:
{
lean_object* v___y_311_; lean_object* v___y_312_; lean_object* v___y_313_; lean_object* v___y_320_; lean_object* v___y_321_; lean_object* v___y_322_; 
switch(lean_obj_tag(v_x_308_))
{
case 0:
{
lean_object* v_k_328_; lean_object* v___x_330_; uint8_t v_isShared_331_; uint8_t v_isSharedCheck_351_; 
v_k_328_ = lean_ctor_get(v_x_308_, 0);
v_isSharedCheck_351_ = !lean_is_exclusive(v_x_308_);
if (v_isSharedCheck_351_ == 0)
{
v___x_330_ = v_x_308_;
v_isShared_331_ = v_isSharedCheck_351_;
goto v_resetjp_329_;
}
else
{
lean_inc(v_k_328_);
lean_dec(v_x_308_);
v___x_330_ = lean_box(0);
v_isShared_331_ = v_isSharedCheck_351_;
goto v_resetjp_329_;
}
v_resetjp_329_:
{
lean_object* v___y_333_; lean_object* v___x_347_; uint8_t v___x_348_; 
v___x_347_ = lean_unsigned_to_nat(1024u);
v___x_348_ = lean_nat_dec_le(v___x_347_, v_prec_309_);
if (v___x_348_ == 0)
{
lean_object* v___x_349_; 
v___x_349_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__3, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__3_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__3);
v___y_333_ = v___x_349_;
goto v___jp_332_;
}
else
{
lean_object* v___x_350_; 
v___x_350_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___y_333_ = v___x_350_;
goto v___jp_332_;
}
v___jp_332_:
{
lean_object* v___x_334_; lean_object* v___x_335_; uint8_t v___x_336_; 
v___x_334_ = ((lean_object*)(l_Lean_Grind_CommRing_instReprExpr_repr___closed__2));
v___x_335_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_336_ = lean_int_dec_lt(v_k_328_, v___x_335_);
if (v___x_336_ == 0)
{
lean_object* v___x_337_; lean_object* v___x_339_; 
v___x_337_ = l_Int_repr(v_k_328_);
lean_dec(v_k_328_);
if (v_isShared_331_ == 0)
{
lean_ctor_set_tag(v___x_330_, 3);
lean_ctor_set(v___x_330_, 0, v___x_337_);
v___x_339_ = v___x_330_;
goto v_reusejp_338_;
}
else
{
lean_object* v_reuseFailAlloc_340_; 
v_reuseFailAlloc_340_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_340_, 0, v___x_337_);
v___x_339_ = v_reuseFailAlloc_340_;
goto v_reusejp_338_;
}
v_reusejp_338_:
{
v___y_320_ = v___y_333_;
v___y_321_ = v___x_334_;
v___y_322_ = v___x_339_;
goto v___jp_319_;
}
}
else
{
lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_344_; 
v___x_341_ = lean_unsigned_to_nat(1024u);
v___x_342_ = l_Int_repr(v_k_328_);
lean_dec(v_k_328_);
if (v_isShared_331_ == 0)
{
lean_ctor_set_tag(v___x_330_, 3);
lean_ctor_set(v___x_330_, 0, v___x_342_);
v___x_344_ = v___x_330_;
goto v_reusejp_343_;
}
else
{
lean_object* v_reuseFailAlloc_346_; 
v_reuseFailAlloc_346_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_346_, 0, v___x_342_);
v___x_344_ = v_reuseFailAlloc_346_;
goto v_reusejp_343_;
}
v_reusejp_343_:
{
lean_object* v___x_345_; 
v___x_345_ = l_Repr_addAppParen(v___x_344_, v___x_341_);
v___y_320_ = v___y_333_;
v___y_321_ = v___x_334_;
v___y_322_ = v___x_345_;
goto v___jp_319_;
}
}
}
}
}
case 1:
{
lean_object* v_k_352_; lean_object* v___x_354_; uint8_t v_isShared_355_; uint8_t v_isSharedCheck_372_; 
v_k_352_ = lean_ctor_get(v_x_308_, 0);
v_isSharedCheck_372_ = !lean_is_exclusive(v_x_308_);
if (v_isSharedCheck_372_ == 0)
{
v___x_354_ = v_x_308_;
v_isShared_355_ = v_isSharedCheck_372_;
goto v_resetjp_353_;
}
else
{
lean_inc(v_k_352_);
lean_dec(v_x_308_);
v___x_354_ = lean_box(0);
v_isShared_355_ = v_isSharedCheck_372_;
goto v_resetjp_353_;
}
v_resetjp_353_:
{
lean_object* v___y_357_; lean_object* v___x_368_; uint8_t v___x_369_; 
v___x_368_ = lean_unsigned_to_nat(1024u);
v___x_369_ = lean_nat_dec_le(v___x_368_, v_prec_309_);
if (v___x_369_ == 0)
{
lean_object* v___x_370_; 
v___x_370_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__3, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__3_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__3);
v___y_357_ = v___x_370_;
goto v___jp_356_;
}
else
{
lean_object* v___x_371_; 
v___x_371_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___y_357_ = v___x_371_;
goto v___jp_356_;
}
v___jp_356_:
{
lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_361_; 
v___x_358_ = ((lean_object*)(l_Lean_Grind_CommRing_instReprExpr_repr___closed__7));
v___x_359_ = l_Nat_reprFast(v_k_352_);
lean_dec(v_k_352_);
if (v_isShared_355_ == 0)
{
lean_ctor_set_tag(v___x_354_, 3);
lean_ctor_set(v___x_354_, 0, v___x_359_);
v___x_361_ = v___x_354_;
goto v_reusejp_360_;
}
else
{
lean_object* v_reuseFailAlloc_367_; 
v_reuseFailAlloc_367_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_367_, 0, v___x_359_);
v___x_361_ = v_reuseFailAlloc_367_;
goto v_reusejp_360_;
}
v_reusejp_360_:
{
lean_object* v___x_362_; lean_object* v___x_363_; uint8_t v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; 
v___x_362_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_362_, 0, v___x_358_);
lean_ctor_set(v___x_362_, 1, v___x_361_);
lean_inc(v___y_357_);
v___x_363_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_363_, 0, v___y_357_);
lean_ctor_set(v___x_363_, 1, v___x_362_);
v___x_364_ = 0;
v___x_365_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_365_, 0, v___x_363_);
lean_ctor_set_uint8(v___x_365_, sizeof(void*)*1, v___x_364_);
v___x_366_ = l_Repr_addAppParen(v___x_365_, v_prec_309_);
return v___x_366_;
}
}
}
}
case 2:
{
lean_object* v_k_373_; lean_object* v___x_375_; uint8_t v_isShared_376_; uint8_t v_isSharedCheck_396_; 
v_k_373_ = lean_ctor_get(v_x_308_, 0);
v_isSharedCheck_396_ = !lean_is_exclusive(v_x_308_);
if (v_isSharedCheck_396_ == 0)
{
v___x_375_ = v_x_308_;
v_isShared_376_ = v_isSharedCheck_396_;
goto v_resetjp_374_;
}
else
{
lean_inc(v_k_373_);
lean_dec(v_x_308_);
v___x_375_ = lean_box(0);
v_isShared_376_ = v_isSharedCheck_396_;
goto v_resetjp_374_;
}
v_resetjp_374_:
{
lean_object* v___y_378_; lean_object* v___x_392_; uint8_t v___x_393_; 
v___x_392_ = lean_unsigned_to_nat(1024u);
v___x_393_ = lean_nat_dec_le(v___x_392_, v_prec_309_);
if (v___x_393_ == 0)
{
lean_object* v___x_394_; 
v___x_394_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__3, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__3_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__3);
v___y_378_ = v___x_394_;
goto v___jp_377_;
}
else
{
lean_object* v___x_395_; 
v___x_395_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___y_378_ = v___x_395_;
goto v___jp_377_;
}
v___jp_377_:
{
lean_object* v___x_379_; lean_object* v___x_380_; uint8_t v___x_381_; 
v___x_379_ = ((lean_object*)(l_Lean_Grind_CommRing_instReprExpr_repr___closed__10));
v___x_380_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_381_ = lean_int_dec_lt(v_k_373_, v___x_380_);
if (v___x_381_ == 0)
{
lean_object* v___x_382_; lean_object* v___x_384_; 
v___x_382_ = l_Int_repr(v_k_373_);
lean_dec(v_k_373_);
if (v_isShared_376_ == 0)
{
lean_ctor_set_tag(v___x_375_, 3);
lean_ctor_set(v___x_375_, 0, v___x_382_);
v___x_384_ = v___x_375_;
goto v_reusejp_383_;
}
else
{
lean_object* v_reuseFailAlloc_385_; 
v_reuseFailAlloc_385_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_385_, 0, v___x_382_);
v___x_384_ = v_reuseFailAlloc_385_;
goto v_reusejp_383_;
}
v_reusejp_383_:
{
v___y_311_ = v___y_378_;
v___y_312_ = v___x_379_;
v___y_313_ = v___x_384_;
goto v___jp_310_;
}
}
else
{
lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_389_; 
v___x_386_ = lean_unsigned_to_nat(1024u);
v___x_387_ = l_Int_repr(v_k_373_);
lean_dec(v_k_373_);
if (v_isShared_376_ == 0)
{
lean_ctor_set_tag(v___x_375_, 3);
lean_ctor_set(v___x_375_, 0, v___x_387_);
v___x_389_ = v___x_375_;
goto v_reusejp_388_;
}
else
{
lean_object* v_reuseFailAlloc_391_; 
v_reuseFailAlloc_391_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_391_, 0, v___x_387_);
v___x_389_ = v_reuseFailAlloc_391_;
goto v_reusejp_388_;
}
v_reusejp_388_:
{
lean_object* v___x_390_; 
v___x_390_ = l_Repr_addAppParen(v___x_389_, v___x_386_);
v___y_311_ = v___y_378_;
v___y_312_ = v___x_379_;
v___y_313_ = v___x_390_;
goto v___jp_310_;
}
}
}
}
}
case 3:
{
lean_object* v_i_397_; lean_object* v___x_399_; uint8_t v_isShared_400_; uint8_t v_isSharedCheck_417_; 
v_i_397_ = lean_ctor_get(v_x_308_, 0);
v_isSharedCheck_417_ = !lean_is_exclusive(v_x_308_);
if (v_isSharedCheck_417_ == 0)
{
v___x_399_ = v_x_308_;
v_isShared_400_ = v_isSharedCheck_417_;
goto v_resetjp_398_;
}
else
{
lean_inc(v_i_397_);
lean_dec(v_x_308_);
v___x_399_ = lean_box(0);
v_isShared_400_ = v_isSharedCheck_417_;
goto v_resetjp_398_;
}
v_resetjp_398_:
{
lean_object* v___y_402_; lean_object* v___x_413_; uint8_t v___x_414_; 
v___x_413_ = lean_unsigned_to_nat(1024u);
v___x_414_ = lean_nat_dec_le(v___x_413_, v_prec_309_);
if (v___x_414_ == 0)
{
lean_object* v___x_415_; 
v___x_415_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__3, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__3_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__3);
v___y_402_ = v___x_415_;
goto v___jp_401_;
}
else
{
lean_object* v___x_416_; 
v___x_416_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___y_402_ = v___x_416_;
goto v___jp_401_;
}
v___jp_401_:
{
lean_object* v___x_403_; lean_object* v___x_404_; lean_object* v___x_406_; 
v___x_403_ = ((lean_object*)(l_Lean_Grind_CommRing_instReprExpr_repr___closed__13));
v___x_404_ = l_Nat_reprFast(v_i_397_);
lean_dec(v_i_397_);
if (v_isShared_400_ == 0)
{
lean_ctor_set(v___x_399_, 0, v___x_404_);
v___x_406_ = v___x_399_;
goto v_reusejp_405_;
}
else
{
lean_object* v_reuseFailAlloc_412_; 
v_reuseFailAlloc_412_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_412_, 0, v___x_404_);
v___x_406_ = v_reuseFailAlloc_412_;
goto v_reusejp_405_;
}
v_reusejp_405_:
{
lean_object* v___x_407_; lean_object* v___x_408_; uint8_t v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; 
v___x_407_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_407_, 0, v___x_403_);
lean_ctor_set(v___x_407_, 1, v___x_406_);
lean_inc(v___y_402_);
v___x_408_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_408_, 0, v___y_402_);
lean_ctor_set(v___x_408_, 1, v___x_407_);
v___x_409_ = 0;
v___x_410_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_410_, 0, v___x_408_);
lean_ctor_set_uint8(v___x_410_, sizeof(void*)*1, v___x_409_);
v___x_411_ = l_Repr_addAppParen(v___x_410_, v_prec_309_);
return v___x_411_;
}
}
}
}
case 4:
{
lean_object* v_a_418_; lean_object* v___x_419_; lean_object* v___y_421_; uint8_t v___x_429_; 
v_a_418_ = lean_ctor_get(v_x_308_, 0);
lean_inc_ref(v_a_418_);
lean_dec_ref_known(v_x_308_, 1);
v___x_419_ = lean_unsigned_to_nat(1024u);
v___x_429_ = lean_nat_dec_le(v___x_419_, v_prec_309_);
if (v___x_429_ == 0)
{
lean_object* v___x_430_; 
v___x_430_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__3, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__3_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__3);
v___y_421_ = v___x_430_;
goto v___jp_420_;
}
else
{
lean_object* v___x_431_; 
v___x_431_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___y_421_ = v___x_431_;
goto v___jp_420_;
}
v___jp_420_:
{
lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___x_425_; uint8_t v___x_426_; lean_object* v___x_427_; lean_object* v___x_428_; 
v___x_422_ = ((lean_object*)(l_Lean_Grind_CommRing_instReprExpr_repr___closed__16));
v___x_423_ = l_Lean_Grind_CommRing_instReprExpr_repr(v_a_418_, v___x_419_);
v___x_424_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_424_, 0, v___x_422_);
lean_ctor_set(v___x_424_, 1, v___x_423_);
lean_inc(v___y_421_);
v___x_425_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_425_, 0, v___y_421_);
lean_ctor_set(v___x_425_, 1, v___x_424_);
v___x_426_ = 0;
v___x_427_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_427_, 0, v___x_425_);
lean_ctor_set_uint8(v___x_427_, sizeof(void*)*1, v___x_426_);
v___x_428_ = l_Repr_addAppParen(v___x_427_, v_prec_309_);
return v___x_428_;
}
}
case 5:
{
lean_object* v_a_432_; lean_object* v_b_433_; lean_object* v___x_435_; uint8_t v_isShared_436_; uint8_t v_isSharedCheck_456_; 
v_a_432_ = lean_ctor_get(v_x_308_, 0);
v_b_433_ = lean_ctor_get(v_x_308_, 1);
v_isSharedCheck_456_ = !lean_is_exclusive(v_x_308_);
if (v_isSharedCheck_456_ == 0)
{
v___x_435_ = v_x_308_;
v_isShared_436_ = v_isSharedCheck_456_;
goto v_resetjp_434_;
}
else
{
lean_inc(v_b_433_);
lean_inc(v_a_432_);
lean_dec(v_x_308_);
v___x_435_ = lean_box(0);
v_isShared_436_ = v_isSharedCheck_456_;
goto v_resetjp_434_;
}
v_resetjp_434_:
{
lean_object* v___x_437_; lean_object* v___y_439_; uint8_t v___x_453_; 
v___x_437_ = lean_unsigned_to_nat(1024u);
v___x_453_ = lean_nat_dec_le(v___x_437_, v_prec_309_);
if (v___x_453_ == 0)
{
lean_object* v___x_454_; 
v___x_454_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__3, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__3_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__3);
v___y_439_ = v___x_454_;
goto v___jp_438_;
}
else
{
lean_object* v___x_455_; 
v___x_455_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___y_439_ = v___x_455_;
goto v___jp_438_;
}
v___jp_438_:
{
lean_object* v___x_440_; lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___x_444_; 
v___x_440_ = lean_box(1);
v___x_441_ = ((lean_object*)(l_Lean_Grind_CommRing_instReprExpr_repr___closed__19));
v___x_442_ = l_Lean_Grind_CommRing_instReprExpr_repr(v_a_432_, v___x_437_);
if (v_isShared_436_ == 0)
{
lean_ctor_set(v___x_435_, 1, v___x_442_);
lean_ctor_set(v___x_435_, 0, v___x_441_);
v___x_444_ = v___x_435_;
goto v_reusejp_443_;
}
else
{
lean_object* v_reuseFailAlloc_452_; 
v_reuseFailAlloc_452_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_452_, 0, v___x_441_);
lean_ctor_set(v_reuseFailAlloc_452_, 1, v___x_442_);
v___x_444_ = v_reuseFailAlloc_452_;
goto v_reusejp_443_;
}
v_reusejp_443_:
{
lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; uint8_t v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; 
v___x_445_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_445_, 0, v___x_444_);
lean_ctor_set(v___x_445_, 1, v___x_440_);
v___x_446_ = l_Lean_Grind_CommRing_instReprExpr_repr(v_b_433_, v___x_437_);
v___x_447_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_447_, 0, v___x_445_);
lean_ctor_set(v___x_447_, 1, v___x_446_);
lean_inc(v___y_439_);
v___x_448_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_448_, 0, v___y_439_);
lean_ctor_set(v___x_448_, 1, v___x_447_);
v___x_449_ = 0;
v___x_450_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_450_, 0, v___x_448_);
lean_ctor_set_uint8(v___x_450_, sizeof(void*)*1, v___x_449_);
v___x_451_ = l_Repr_addAppParen(v___x_450_, v_prec_309_);
return v___x_451_;
}
}
}
}
case 6:
{
lean_object* v_a_457_; lean_object* v_b_458_; lean_object* v___x_460_; uint8_t v_isShared_461_; uint8_t v_isSharedCheck_481_; 
v_a_457_ = lean_ctor_get(v_x_308_, 0);
v_b_458_ = lean_ctor_get(v_x_308_, 1);
v_isSharedCheck_481_ = !lean_is_exclusive(v_x_308_);
if (v_isSharedCheck_481_ == 0)
{
v___x_460_ = v_x_308_;
v_isShared_461_ = v_isSharedCheck_481_;
goto v_resetjp_459_;
}
else
{
lean_inc(v_b_458_);
lean_inc(v_a_457_);
lean_dec(v_x_308_);
v___x_460_ = lean_box(0);
v_isShared_461_ = v_isSharedCheck_481_;
goto v_resetjp_459_;
}
v_resetjp_459_:
{
lean_object* v___x_462_; lean_object* v___y_464_; uint8_t v___x_478_; 
v___x_462_ = lean_unsigned_to_nat(1024u);
v___x_478_ = lean_nat_dec_le(v___x_462_, v_prec_309_);
if (v___x_478_ == 0)
{
lean_object* v___x_479_; 
v___x_479_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__3, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__3_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__3);
v___y_464_ = v___x_479_;
goto v___jp_463_;
}
else
{
lean_object* v___x_480_; 
v___x_480_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___y_464_ = v___x_480_;
goto v___jp_463_;
}
v___jp_463_:
{
lean_object* v___x_465_; lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v___x_469_; 
v___x_465_ = lean_box(1);
v___x_466_ = ((lean_object*)(l_Lean_Grind_CommRing_instReprExpr_repr___closed__22));
v___x_467_ = l_Lean_Grind_CommRing_instReprExpr_repr(v_a_457_, v___x_462_);
if (v_isShared_461_ == 0)
{
lean_ctor_set_tag(v___x_460_, 5);
lean_ctor_set(v___x_460_, 1, v___x_467_);
lean_ctor_set(v___x_460_, 0, v___x_466_);
v___x_469_ = v___x_460_;
goto v_reusejp_468_;
}
else
{
lean_object* v_reuseFailAlloc_477_; 
v_reuseFailAlloc_477_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_477_, 0, v___x_466_);
lean_ctor_set(v_reuseFailAlloc_477_, 1, v___x_467_);
v___x_469_ = v_reuseFailAlloc_477_;
goto v_reusejp_468_;
}
v_reusejp_468_:
{
lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; uint8_t v___x_474_; lean_object* v___x_475_; lean_object* v___x_476_; 
v___x_470_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_470_, 0, v___x_469_);
lean_ctor_set(v___x_470_, 1, v___x_465_);
v___x_471_ = l_Lean_Grind_CommRing_instReprExpr_repr(v_b_458_, v___x_462_);
v___x_472_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_472_, 0, v___x_470_);
lean_ctor_set(v___x_472_, 1, v___x_471_);
lean_inc(v___y_464_);
v___x_473_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_473_, 0, v___y_464_);
lean_ctor_set(v___x_473_, 1, v___x_472_);
v___x_474_ = 0;
v___x_475_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_475_, 0, v___x_473_);
lean_ctor_set_uint8(v___x_475_, sizeof(void*)*1, v___x_474_);
v___x_476_ = l_Repr_addAppParen(v___x_475_, v_prec_309_);
return v___x_476_;
}
}
}
}
case 7:
{
lean_object* v_a_482_; lean_object* v_b_483_; lean_object* v___x_485_; uint8_t v_isShared_486_; uint8_t v_isSharedCheck_506_; 
v_a_482_ = lean_ctor_get(v_x_308_, 0);
v_b_483_ = lean_ctor_get(v_x_308_, 1);
v_isSharedCheck_506_ = !lean_is_exclusive(v_x_308_);
if (v_isSharedCheck_506_ == 0)
{
v___x_485_ = v_x_308_;
v_isShared_486_ = v_isSharedCheck_506_;
goto v_resetjp_484_;
}
else
{
lean_inc(v_b_483_);
lean_inc(v_a_482_);
lean_dec(v_x_308_);
v___x_485_ = lean_box(0);
v_isShared_486_ = v_isSharedCheck_506_;
goto v_resetjp_484_;
}
v_resetjp_484_:
{
lean_object* v___x_487_; lean_object* v___y_489_; uint8_t v___x_503_; 
v___x_487_ = lean_unsigned_to_nat(1024u);
v___x_503_ = lean_nat_dec_le(v___x_487_, v_prec_309_);
if (v___x_503_ == 0)
{
lean_object* v___x_504_; 
v___x_504_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__3, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__3_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__3);
v___y_489_ = v___x_504_;
goto v___jp_488_;
}
else
{
lean_object* v___x_505_; 
v___x_505_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___y_489_ = v___x_505_;
goto v___jp_488_;
}
v___jp_488_:
{
lean_object* v___x_490_; lean_object* v___x_491_; lean_object* v___x_492_; lean_object* v___x_494_; 
v___x_490_ = lean_box(1);
v___x_491_ = ((lean_object*)(l_Lean_Grind_CommRing_instReprExpr_repr___closed__25));
v___x_492_ = l_Lean_Grind_CommRing_instReprExpr_repr(v_a_482_, v___x_487_);
if (v_isShared_486_ == 0)
{
lean_ctor_set_tag(v___x_485_, 5);
lean_ctor_set(v___x_485_, 1, v___x_492_);
lean_ctor_set(v___x_485_, 0, v___x_491_);
v___x_494_ = v___x_485_;
goto v_reusejp_493_;
}
else
{
lean_object* v_reuseFailAlloc_502_; 
v_reuseFailAlloc_502_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_502_, 0, v___x_491_);
lean_ctor_set(v_reuseFailAlloc_502_, 1, v___x_492_);
v___x_494_ = v_reuseFailAlloc_502_;
goto v_reusejp_493_;
}
v_reusejp_493_:
{
lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_498_; uint8_t v___x_499_; lean_object* v___x_500_; lean_object* v___x_501_; 
v___x_495_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_495_, 0, v___x_494_);
lean_ctor_set(v___x_495_, 1, v___x_490_);
v___x_496_ = l_Lean_Grind_CommRing_instReprExpr_repr(v_b_483_, v___x_487_);
v___x_497_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_497_, 0, v___x_495_);
lean_ctor_set(v___x_497_, 1, v___x_496_);
lean_inc(v___y_489_);
v___x_498_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_498_, 0, v___y_489_);
lean_ctor_set(v___x_498_, 1, v___x_497_);
v___x_499_ = 0;
v___x_500_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_500_, 0, v___x_498_);
lean_ctor_set_uint8(v___x_500_, sizeof(void*)*1, v___x_499_);
v___x_501_ = l_Repr_addAppParen(v___x_500_, v_prec_309_);
return v___x_501_;
}
}
}
}
default: 
{
lean_object* v_a_507_; lean_object* v_k_508_; lean_object* v___x_510_; uint8_t v_isShared_511_; uint8_t v_isSharedCheck_532_; 
v_a_507_ = lean_ctor_get(v_x_308_, 0);
v_k_508_ = lean_ctor_get(v_x_308_, 1);
v_isSharedCheck_532_ = !lean_is_exclusive(v_x_308_);
if (v_isSharedCheck_532_ == 0)
{
v___x_510_ = v_x_308_;
v_isShared_511_ = v_isSharedCheck_532_;
goto v_resetjp_509_;
}
else
{
lean_inc(v_k_508_);
lean_inc(v_a_507_);
lean_dec(v_x_308_);
v___x_510_ = lean_box(0);
v_isShared_511_ = v_isSharedCheck_532_;
goto v_resetjp_509_;
}
v_resetjp_509_:
{
lean_object* v___x_512_; lean_object* v___y_514_; uint8_t v___x_529_; 
v___x_512_ = lean_unsigned_to_nat(1024u);
v___x_529_ = lean_nat_dec_le(v___x_512_, v_prec_309_);
if (v___x_529_ == 0)
{
lean_object* v___x_530_; 
v___x_530_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__3, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__3_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__3);
v___y_514_ = v___x_530_;
goto v___jp_513_;
}
else
{
lean_object* v___x_531_; 
v___x_531_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___y_514_ = v___x_531_;
goto v___jp_513_;
}
v___jp_513_:
{
lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v___x_517_; lean_object* v___x_519_; 
v___x_515_ = lean_box(1);
v___x_516_ = ((lean_object*)(l_Lean_Grind_CommRing_instReprExpr_repr___closed__28));
v___x_517_ = l_Lean_Grind_CommRing_instReprExpr_repr(v_a_507_, v___x_512_);
if (v_isShared_511_ == 0)
{
lean_ctor_set_tag(v___x_510_, 5);
lean_ctor_set(v___x_510_, 1, v___x_517_);
lean_ctor_set(v___x_510_, 0, v___x_516_);
v___x_519_ = v___x_510_;
goto v_reusejp_518_;
}
else
{
lean_object* v_reuseFailAlloc_528_; 
v_reuseFailAlloc_528_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_528_, 0, v___x_516_);
lean_ctor_set(v_reuseFailAlloc_528_, 1, v___x_517_);
v___x_519_ = v_reuseFailAlloc_528_;
goto v_reusejp_518_;
}
v_reusejp_518_:
{
lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; uint8_t v___x_525_; lean_object* v___x_526_; lean_object* v___x_527_; 
v___x_520_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_520_, 0, v___x_519_);
lean_ctor_set(v___x_520_, 1, v___x_515_);
v___x_521_ = l_Nat_reprFast(v_k_508_);
lean_dec(v_k_508_);
v___x_522_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_522_, 0, v___x_521_);
v___x_523_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_523_, 0, v___x_520_);
lean_ctor_set(v___x_523_, 1, v___x_522_);
lean_inc(v___y_514_);
v___x_524_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_524_, 0, v___y_514_);
lean_ctor_set(v___x_524_, 1, v___x_523_);
v___x_525_ = 0;
v___x_526_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_526_, 0, v___x_524_);
lean_ctor_set_uint8(v___x_526_, sizeof(void*)*1, v___x_525_);
v___x_527_ = l_Repr_addAppParen(v___x_526_, v_prec_309_);
return v___x_527_;
}
}
}
}
}
v___jp_310_:
{
lean_object* v___x_314_; lean_object* v___x_315_; uint8_t v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; 
lean_inc(v___y_312_);
v___x_314_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_314_, 0, v___y_312_);
lean_ctor_set(v___x_314_, 1, v___y_313_);
lean_inc(v___y_311_);
v___x_315_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_315_, 0, v___y_311_);
lean_ctor_set(v___x_315_, 1, v___x_314_);
v___x_316_ = 0;
v___x_317_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_317_, 0, v___x_315_);
lean_ctor_set_uint8(v___x_317_, sizeof(void*)*1, v___x_316_);
v___x_318_ = l_Repr_addAppParen(v___x_317_, v_prec_309_);
return v___x_318_;
}
v___jp_319_:
{
lean_object* v___x_323_; lean_object* v___x_324_; uint8_t v___x_325_; lean_object* v___x_326_; lean_object* v___x_327_; 
lean_inc(v___y_321_);
v___x_323_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_323_, 0, v___y_321_);
lean_ctor_set(v___x_323_, 1, v___y_322_);
lean_inc(v___y_320_);
v___x_324_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_324_, 0, v___y_320_);
lean_ctor_set(v___x_324_, 1, v___x_323_);
v___x_325_ = 0;
v___x_326_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_326_, 0, v___x_324_);
lean_ctor_set_uint8(v___x_326_, sizeof(void*)*1, v___x_325_);
v___x_327_ = l_Repr_addAppParen(v___x_326_, v_prec_309_);
return v___x_327_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instReprExpr_repr___boxed(lean_object* v_x_533_, lean_object* v_prec_534_){
_start:
{
lean_object* v_res_535_; 
v_res_535_ = l_Lean_Grind_CommRing_instReprExpr_repr(v_x_533_, v_prec_534_);
lean_dec(v_prec_534_);
return v_res_535_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Var_denote___redArg(lean_object* v_ctx_538_, lean_object* v_v_539_){
_start:
{
lean_object* v___x_540_; 
v___x_540_ = l_Lean_RArray_getImpl___redArg(v_ctx_538_, v_v_539_);
return v___x_540_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Var_denote___redArg___boxed(lean_object* v_ctx_541_, lean_object* v_v_542_){
_start:
{
lean_object* v_res_543_; 
v_res_543_ = l_Lean_Grind_CommRing_Var_denote___redArg(v_ctx_541_, v_v_542_);
lean_dec(v_v_542_);
lean_dec_ref(v_ctx_541_);
return v_res_543_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Var_denote(lean_object* v_00_u03b1_544_, lean_object* v_ctx_545_, lean_object* v_v_546_){
_start:
{
lean_object* v___x_547_; 
v___x_547_ = l_Lean_RArray_getImpl___redArg(v_ctx_545_, v_v_546_);
return v___x_547_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Var_denote___boxed(lean_object* v_00_u03b1_548_, lean_object* v_ctx_549_, lean_object* v_v_550_){
_start:
{
lean_object* v_res_551_; 
v_res_551_ = l_Lean_Grind_CommRing_Var_denote(v_00_u03b1_548_, v_ctx_549_, v_v_550_);
lean_dec(v_v_550_);
lean_dec_ref(v_ctx_549_);
return v_res_551_;
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_instBEqPower_beq(lean_object* v_x_552_, lean_object* v_x_553_){
_start:
{
lean_object* v_x_554_; lean_object* v_k_555_; lean_object* v_x_556_; lean_object* v_k_557_; uint8_t v___x_558_; 
v_x_554_ = lean_ctor_get(v_x_552_, 0);
v_k_555_ = lean_ctor_get(v_x_552_, 1);
v_x_556_ = lean_ctor_get(v_x_553_, 0);
v_k_557_ = lean_ctor_get(v_x_553_, 1);
v___x_558_ = lean_nat_dec_eq(v_x_554_, v_x_556_);
if (v___x_558_ == 0)
{
return v___x_558_;
}
else
{
uint8_t v___x_559_; 
v___x_559_ = lean_nat_dec_eq(v_k_555_, v_k_557_);
return v___x_559_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instBEqPower_beq___boxed(lean_object* v_x_560_, lean_object* v_x_561_){
_start:
{
uint8_t v_res_562_; lean_object* v_r_563_; 
v_res_562_ = l_Lean_Grind_CommRing_instBEqPower_beq(v_x_560_, v_x_561_);
lean_dec_ref(v_x_561_);
lean_dec_ref(v_x_560_);
v_r_563_ = lean_box(v_res_562_);
return v_r_563_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_instBEqPower_beq_match__1_splitter___redArg(lean_object* v_x_566_, lean_object* v_x_567_, lean_object* v_h__1_568_){
_start:
{
lean_object* v_x_569_; lean_object* v_k_570_; lean_object* v_x_571_; lean_object* v_k_572_; lean_object* v___x_573_; 
v_x_569_ = lean_ctor_get(v_x_566_, 0);
lean_inc(v_x_569_);
v_k_570_ = lean_ctor_get(v_x_566_, 1);
lean_inc(v_k_570_);
lean_dec_ref(v_x_566_);
v_x_571_ = lean_ctor_get(v_x_567_, 0);
lean_inc(v_x_571_);
v_k_572_ = lean_ctor_get(v_x_567_, 1);
lean_inc(v_k_572_);
lean_dec_ref(v_x_567_);
v___x_573_ = lean_apply_4(v_h__1_568_, v_x_569_, v_k_570_, v_x_571_, v_k_572_);
return v___x_573_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_instBEqPower_beq_match__1_splitter(lean_object* v_motive_574_, lean_object* v_x_575_, lean_object* v_x_576_, lean_object* v_h__1_577_, lean_object* v_h__2_578_){
_start:
{
lean_object* v_x_579_; lean_object* v_k_580_; lean_object* v_x_581_; lean_object* v_k_582_; lean_object* v___x_583_; 
v_x_579_ = lean_ctor_get(v_x_575_, 0);
lean_inc(v_x_579_);
v_k_580_ = lean_ctor_get(v_x_575_, 1);
lean_inc(v_k_580_);
lean_dec_ref(v_x_575_);
v_x_581_ = lean_ctor_get(v_x_576_, 0);
lean_inc(v_x_581_);
v_k_582_ = lean_ctor_get(v_x_576_, 1);
lean_inc(v_k_582_);
lean_dec_ref(v_x_576_);
v___x_583_ = lean_apply_4(v_h__1_577_, v_x_579_, v_k_580_, v_x_581_, v_k_582_);
return v___x_583_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_instBEqPower_beq_match__1_splitter___boxed(lean_object* v_motive_584_, lean_object* v_x_585_, lean_object* v_x_586_, lean_object* v_h__1_587_, lean_object* v_h__2_588_){
_start:
{
lean_object* v_res_589_; 
v_res_589_ = l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_instBEqPower_beq_match__1_splitter(v_motive_584_, v_x_585_, v_x_586_, v_h__1_587_, v_h__2_588_);
lean_dec(v_h__2_588_);
return v_res_589_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Grind_CommRing_instReprPower_repr_spec__0(lean_object* v_a_590_){
_start:
{
lean_object* v___x_591_; 
v___x_591_ = lean_nat_to_int(v_a_590_);
return v___x_591_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_605_; lean_object* v___x_606_; 
v___x_605_ = lean_unsigned_to_nat(5u);
v___x_606_ = lean_nat_to_int(v___x_605_);
return v___x_606_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__13(void){
_start:
{
lean_object* v___x_614_; lean_object* v___x_615_; 
v___x_614_ = ((lean_object*)(l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__0));
v___x_615_ = lean_string_length(v___x_614_);
return v___x_615_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__14(void){
_start:
{
lean_object* v___x_616_; lean_object* v___x_617_; 
v___x_616_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__13, &l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__13_once, _init_l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__13);
v___x_617_ = lean_nat_to_int(v___x_616_);
return v___x_617_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instReprPower_repr___redArg(lean_object* v_x_622_){
_start:
{
lean_object* v_x_623_; lean_object* v_k_624_; lean_object* v___x_626_; uint8_t v_isShared_627_; uint8_t v_isSharedCheck_658_; 
v_x_623_ = lean_ctor_get(v_x_622_, 0);
v_k_624_ = lean_ctor_get(v_x_622_, 1);
v_isSharedCheck_658_ = !lean_is_exclusive(v_x_622_);
if (v_isSharedCheck_658_ == 0)
{
v___x_626_ = v_x_622_;
v_isShared_627_ = v_isSharedCheck_658_;
goto v_resetjp_625_;
}
else
{
lean_inc(v_k_624_);
lean_inc(v_x_623_);
lean_dec(v_x_622_);
v___x_626_ = lean_box(0);
v_isShared_627_ = v_isSharedCheck_658_;
goto v_resetjp_625_;
}
v_resetjp_625_:
{
lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v___x_634_; 
v___x_628_ = ((lean_object*)(l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__5));
v___x_629_ = ((lean_object*)(l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__6));
v___x_630_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__7, &l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__7_once, _init_l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__7);
v___x_631_ = l_Nat_reprFast(v_x_623_);
lean_dec(v_x_623_);
v___x_632_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_632_, 0, v___x_631_);
if (v_isShared_627_ == 0)
{
lean_ctor_set_tag(v___x_626_, 4);
lean_ctor_set(v___x_626_, 1, v___x_632_);
lean_ctor_set(v___x_626_, 0, v___x_630_);
v___x_634_ = v___x_626_;
goto v_reusejp_633_;
}
else
{
lean_object* v_reuseFailAlloc_657_; 
v_reuseFailAlloc_657_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_657_, 0, v___x_630_);
lean_ctor_set(v_reuseFailAlloc_657_, 1, v___x_632_);
v___x_634_ = v_reuseFailAlloc_657_;
goto v_reusejp_633_;
}
v_reusejp_633_:
{
uint8_t v___x_635_; lean_object* v___x_636_; lean_object* v___x_637_; lean_object* v___x_638_; lean_object* v___x_639_; lean_object* v___x_640_; lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v___x_644_; lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; lean_object* v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; lean_object* v___x_652_; lean_object* v___x_653_; lean_object* v___x_654_; lean_object* v___x_655_; lean_object* v___x_656_; 
v___x_635_ = 0;
v___x_636_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_636_, 0, v___x_634_);
lean_ctor_set_uint8(v___x_636_, sizeof(void*)*1, v___x_635_);
v___x_637_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_637_, 0, v___x_629_);
lean_ctor_set(v___x_637_, 1, v___x_636_);
v___x_638_ = ((lean_object*)(l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__9));
v___x_639_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_639_, 0, v___x_637_);
lean_ctor_set(v___x_639_, 1, v___x_638_);
v___x_640_ = lean_box(1);
v___x_641_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_641_, 0, v___x_639_);
lean_ctor_set(v___x_641_, 1, v___x_640_);
v___x_642_ = ((lean_object*)(l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__11));
v___x_643_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_643_, 0, v___x_641_);
lean_ctor_set(v___x_643_, 1, v___x_642_);
v___x_644_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_644_, 0, v___x_643_);
lean_ctor_set(v___x_644_, 1, v___x_628_);
v___x_645_ = l_Nat_reprFast(v_k_624_);
lean_dec(v_k_624_);
v___x_646_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_646_, 0, v___x_645_);
v___x_647_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_647_, 0, v___x_630_);
lean_ctor_set(v___x_647_, 1, v___x_646_);
v___x_648_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_648_, 0, v___x_647_);
lean_ctor_set_uint8(v___x_648_, sizeof(void*)*1, v___x_635_);
v___x_649_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_649_, 0, v___x_644_);
lean_ctor_set(v___x_649_, 1, v___x_648_);
v___x_650_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__14, &l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__14_once, _init_l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__14);
v___x_651_ = ((lean_object*)(l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__15));
v___x_652_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_652_, 0, v___x_651_);
lean_ctor_set(v___x_652_, 1, v___x_649_);
v___x_653_ = ((lean_object*)(l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__16));
v___x_654_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_654_, 0, v___x_652_);
lean_ctor_set(v___x_654_, 1, v___x_653_);
v___x_655_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_655_, 0, v___x_650_);
lean_ctor_set(v___x_655_, 1, v___x_654_);
v___x_656_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_656_, 0, v___x_655_);
lean_ctor_set_uint8(v___x_656_, sizeof(void*)*1, v___x_635_);
return v___x_656_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instReprPower_repr(lean_object* v_x_659_, lean_object* v_prec_660_){
_start:
{
lean_object* v___x_661_; 
v___x_661_ = l_Lean_Grind_CommRing_instReprPower_repr___redArg(v_x_659_);
return v___x_661_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instReprPower_repr___boxed(lean_object* v_x_662_, lean_object* v_prec_663_){
_start:
{
lean_object* v_res_664_; 
v_res_664_ = l_Lean_Grind_CommRing_instReprPower_repr(v_x_662_, v_prec_663_);
lean_dec(v_prec_663_);
return v_res_664_;
}
}
LEAN_EXPORT uint64_t l_Lean_Grind_CommRing_instHashablePower_hash(lean_object* v_t_671_){
_start:
{
lean_object* v_x_672_; lean_object* v_k_673_; uint64_t v___x_674_; uint64_t v___x_675_; uint64_t v___x_676_; 
v_x_672_ = lean_ctor_get(v_t_671_, 0);
v_k_673_ = lean_ctor_get(v_t_671_, 1);
v___x_674_ = lean_uint64_of_nat(v_x_672_);
v___x_675_ = lean_uint64_of_nat(v_k_673_);
v___x_676_ = lean_uint64_mix_hash(v___x_674_, v___x_675_);
return v___x_676_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instHashablePower_hash___boxed(lean_object* v_t_677_){
_start:
{
uint64_t v_res_678_; lean_object* v_r_679_; 
v_res_678_ = l_Lean_Grind_CommRing_instHashablePower_hash(v_t_677_);
lean_dec_ref(v_t_677_);
v_r_679_ = lean_box_uint64(v_res_678_);
return v_r_679_;
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Power_varLt(lean_object* v_p_u2081_682_, lean_object* v_p_u2082_683_){
_start:
{
lean_object* v_x_684_; lean_object* v_x_685_; uint8_t v___x_686_; 
v_x_684_ = lean_ctor_get(v_p_u2081_682_, 0);
v_x_685_ = lean_ctor_get(v_p_u2082_683_, 0);
v___x_686_ = l_Nat_blt(v_x_684_, v_x_685_);
return v___x_686_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Power_varLt___boxed(lean_object* v_p_u2081_687_, lean_object* v_p_u2082_688_){
_start:
{
uint8_t v_res_689_; lean_object* v_r_690_; 
v_res_689_ = l_Lean_Grind_CommRing_Power_varLt(v_p_u2081_687_, v_p_u2082_688_);
lean_dec_ref(v_p_u2082_688_);
lean_dec_ref(v_p_u2081_687_);
v_r_690_ = lean_box(v_res_689_);
return v_r_690_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Power_denote___redArg(lean_object* v_inst_691_, lean_object* v_ctx_692_, lean_object* v_x_693_){
_start:
{
lean_object* v_ofNat_694_; lean_object* v_npow_695_; lean_object* v_x_696_; lean_object* v_k_697_; lean_object* v___x_698_; uint8_t v___x_699_; 
v_ofNat_694_ = lean_ctor_get(v_inst_691_, 3);
lean_inc(v_ofNat_694_);
v_npow_695_ = lean_ctor_get(v_inst_691_, 5);
lean_inc(v_npow_695_);
lean_dec_ref(v_inst_691_);
v_x_696_ = lean_ctor_get(v_x_693_, 0);
lean_inc(v_x_696_);
v_k_697_ = lean_ctor_get(v_x_693_, 1);
lean_inc(v_k_697_);
lean_dec_ref(v_x_693_);
v___x_698_ = lean_unsigned_to_nat(0u);
v___x_699_ = lean_nat_dec_eq(v_k_697_, v___x_698_);
if (v___x_699_ == 0)
{
lean_object* v___x_700_; uint8_t v___x_701_; 
lean_dec(v_ofNat_694_);
v___x_700_ = lean_unsigned_to_nat(1u);
v___x_701_ = lean_nat_dec_eq(v_k_697_, v___x_700_);
if (v___x_701_ == 0)
{
lean_object* v___x_702_; lean_object* v___x_703_; 
v___x_702_ = l_Lean_RArray_getImpl___redArg(v_ctx_692_, v_x_696_);
lean_dec(v_x_696_);
v___x_703_ = lean_apply_2(v_npow_695_, v___x_702_, v_k_697_);
return v___x_703_;
}
else
{
lean_object* v___x_704_; 
lean_dec(v_k_697_);
lean_dec(v_npow_695_);
v___x_704_ = l_Lean_RArray_getImpl___redArg(v_ctx_692_, v_x_696_);
lean_dec(v_x_696_);
return v___x_704_;
}
}
else
{
lean_object* v___x_705_; lean_object* v___x_706_; 
lean_dec(v_k_697_);
lean_dec(v_x_696_);
lean_dec(v_npow_695_);
v___x_705_ = lean_unsigned_to_nat(1u);
v___x_706_ = lean_apply_1(v_ofNat_694_, v___x_705_);
return v___x_706_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Power_denote___redArg___boxed(lean_object* v_inst_707_, lean_object* v_ctx_708_, lean_object* v_x_709_){
_start:
{
lean_object* v_res_710_; 
v_res_710_ = l_Lean_Grind_CommRing_Power_denote___redArg(v_inst_707_, v_ctx_708_, v_x_709_);
lean_dec_ref(v_ctx_708_);
return v_res_710_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Power_denote(lean_object* v_00_u03b1_711_, lean_object* v_inst_712_, lean_object* v_ctx_713_, lean_object* v_x_714_){
_start:
{
lean_object* v_ofNat_715_; lean_object* v_npow_716_; lean_object* v_x_717_; lean_object* v_k_718_; lean_object* v___x_719_; uint8_t v___x_720_; 
v_ofNat_715_ = lean_ctor_get(v_inst_712_, 3);
lean_inc(v_ofNat_715_);
v_npow_716_ = lean_ctor_get(v_inst_712_, 5);
lean_inc(v_npow_716_);
lean_dec_ref(v_inst_712_);
v_x_717_ = lean_ctor_get(v_x_714_, 0);
lean_inc(v_x_717_);
v_k_718_ = lean_ctor_get(v_x_714_, 1);
lean_inc(v_k_718_);
lean_dec_ref(v_x_714_);
v___x_719_ = lean_unsigned_to_nat(0u);
v___x_720_ = lean_nat_dec_eq(v_k_718_, v___x_719_);
if (v___x_720_ == 0)
{
lean_object* v___x_721_; uint8_t v___x_722_; 
lean_dec(v_ofNat_715_);
v___x_721_ = lean_unsigned_to_nat(1u);
v___x_722_ = lean_nat_dec_eq(v_k_718_, v___x_721_);
if (v___x_722_ == 0)
{
lean_object* v___x_723_; lean_object* v___x_724_; 
v___x_723_ = l_Lean_RArray_getImpl___redArg(v_ctx_713_, v_x_717_);
lean_dec(v_x_717_);
v___x_724_ = lean_apply_2(v_npow_716_, v___x_723_, v_k_718_);
return v___x_724_;
}
else
{
lean_object* v___x_725_; 
lean_dec(v_k_718_);
lean_dec(v_npow_716_);
v___x_725_ = l_Lean_RArray_getImpl___redArg(v_ctx_713_, v_x_717_);
lean_dec(v_x_717_);
return v___x_725_;
}
}
else
{
lean_object* v___x_726_; lean_object* v___x_727_; 
lean_dec(v_k_718_);
lean_dec(v_x_717_);
lean_dec(v_npow_716_);
v___x_726_ = lean_unsigned_to_nat(1u);
v___x_727_ = lean_apply_1(v_ofNat_715_, v___x_726_);
return v___x_727_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Power_denote___boxed(lean_object* v_00_u03b1_728_, lean_object* v_inst_729_, lean_object* v_ctx_730_, lean_object* v_x_731_){
_start:
{
lean_object* v_res_732_; 
v_res_732_ = l_Lean_Grind_CommRing_Power_denote(v_00_u03b1_728_, v_inst_729_, v_ctx_730_, v_x_731_);
lean_dec_ref(v_ctx_730_);
return v_res_732_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_ctorIdx___impl(lean_object* v_x_733_){
_start:
{
lean_object* v___x_734_; 
v___x_734_ = lean_obj_tag_nat(v_x_733_);
return v___x_734_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_ctorIdx___impl___boxed(lean_object* v_x_735_){
_start:
{
lean_object* v_res_736_; 
v_res_736_ = l_Lean_Grind_CommRing_Mon_ctorIdx___impl(v_x_735_);
lean_dec(v_x_735_);
return v_res_736_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_ctorElim___redArg(lean_object* v_t_737_, lean_object* v_k_738_){
_start:
{
if (lean_obj_tag(v_t_737_) == 0)
{
return v_k_738_;
}
else
{
lean_object* v_p_739_; lean_object* v_m_740_; lean_object* v___x_741_; 
v_p_739_ = lean_ctor_get(v_t_737_, 0);
lean_inc_ref(v_p_739_);
v_m_740_ = lean_ctor_get(v_t_737_, 1);
lean_inc(v_m_740_);
lean_dec_ref_known(v_t_737_, 2);
v___x_741_ = lean_apply_2(v_k_738_, v_p_739_, v_m_740_);
return v___x_741_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_ctorElim(lean_object* v_motive_742_, lean_object* v_ctorIdx_743_, lean_object* v_t_744_, lean_object* v_h_745_, lean_object* v_k_746_){
_start:
{
lean_object* v___x_747_; 
v___x_747_ = l_Lean_Grind_CommRing_Mon_ctorElim___redArg(v_t_744_, v_k_746_);
return v___x_747_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_ctorElim___boxed(lean_object* v_motive_748_, lean_object* v_ctorIdx_749_, lean_object* v_t_750_, lean_object* v_h_751_, lean_object* v_k_752_){
_start:
{
lean_object* v_res_753_; 
v_res_753_ = l_Lean_Grind_CommRing_Mon_ctorElim(v_motive_748_, v_ctorIdx_749_, v_t_750_, v_h_751_, v_k_752_);
lean_dec(v_ctorIdx_749_);
return v_res_753_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_unit_elim___redArg(lean_object* v_t_754_, lean_object* v_unit_755_){
_start:
{
lean_object* v___x_756_; 
v___x_756_ = l_Lean_Grind_CommRing_Mon_ctorElim___redArg(v_t_754_, v_unit_755_);
return v___x_756_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_unit_elim(lean_object* v_motive_757_, lean_object* v_t_758_, lean_object* v_h_759_, lean_object* v_unit_760_){
_start:
{
lean_object* v___x_761_; 
v___x_761_ = l_Lean_Grind_CommRing_Mon_ctorElim___redArg(v_t_758_, v_unit_760_);
return v___x_761_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_mult_elim___redArg(lean_object* v_t_762_, lean_object* v_mult_763_){
_start:
{
lean_object* v___x_764_; 
v___x_764_ = l_Lean_Grind_CommRing_Mon_ctorElim___redArg(v_t_762_, v_mult_763_);
return v___x_764_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_mult_elim(lean_object* v_motive_765_, lean_object* v_t_766_, lean_object* v_h_767_, lean_object* v_mult_768_){
_start:
{
lean_object* v___x_769_; 
v___x_769_ = l_Lean_Grind_CommRing_Mon_ctorElim___redArg(v_t_766_, v_mult_768_);
return v___x_769_;
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_instBEqMon_beq(lean_object* v_x_770_, lean_object* v_x_771_){
_start:
{
if (lean_obj_tag(v_x_770_) == 0)
{
if (lean_obj_tag(v_x_771_) == 0)
{
uint8_t v___x_772_; 
v___x_772_ = 1;
return v___x_772_;
}
else
{
uint8_t v___x_773_; 
v___x_773_ = 0;
return v___x_773_;
}
}
else
{
if (lean_obj_tag(v_x_771_) == 0)
{
uint8_t v___x_774_; 
v___x_774_ = 0;
return v___x_774_;
}
else
{
lean_object* v_p_775_; lean_object* v_m_776_; lean_object* v_p_777_; lean_object* v_m_778_; uint8_t v___x_779_; 
v_p_775_ = lean_ctor_get(v_x_770_, 0);
v_m_776_ = lean_ctor_get(v_x_770_, 1);
v_p_777_ = lean_ctor_get(v_x_771_, 0);
v_m_778_ = lean_ctor_get(v_x_771_, 1);
v___x_779_ = l_Lean_Grind_CommRing_instBEqPower_beq(v_p_775_, v_p_777_);
if (v___x_779_ == 0)
{
return v___x_779_;
}
else
{
v_x_770_ = v_m_776_;
v_x_771_ = v_m_778_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instBEqMon_beq___boxed(lean_object* v_x_781_, lean_object* v_x_782_){
_start:
{
uint8_t v_res_783_; lean_object* v_r_784_; 
v_res_783_ = l_Lean_Grind_CommRing_instBEqMon_beq(v_x_781_, v_x_782_);
lean_dec(v_x_782_);
lean_dec(v_x_781_);
v_r_784_ = lean_box(v_res_783_);
return v_r_784_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_instBEqMon_beq_match__1_splitter___redArg(lean_object* v_x_787_, lean_object* v_x_788_, lean_object* v_h__1_789_, lean_object* v_h__2_790_, lean_object* v_h__3_791_){
_start:
{
if (lean_obj_tag(v_x_787_) == 0)
{
lean_dec(v_h__2_790_);
if (lean_obj_tag(v_x_788_) == 0)
{
lean_object* v___x_792_; lean_object* v___x_793_; 
lean_dec(v_h__3_791_);
v___x_792_ = lean_box(0);
v___x_793_ = lean_apply_1(v_h__1_789_, v___x_792_);
return v___x_793_;
}
else
{
lean_object* v___x_794_; 
lean_dec(v_h__1_789_);
v___x_794_ = lean_apply_4(v_h__3_791_, v_x_787_, v_x_788_, lean_box(0), lean_box(0));
return v___x_794_;
}
}
else
{
lean_dec(v_h__1_789_);
if (lean_obj_tag(v_x_788_) == 0)
{
lean_object* v___x_795_; 
lean_dec(v_h__2_790_);
v___x_795_ = lean_apply_4(v_h__3_791_, v_x_787_, v_x_788_, lean_box(0), lean_box(0));
return v___x_795_;
}
else
{
lean_object* v_p_796_; lean_object* v_m_797_; lean_object* v_p_798_; lean_object* v_m_799_; lean_object* v___x_800_; 
lean_dec(v_h__3_791_);
v_p_796_ = lean_ctor_get(v_x_787_, 0);
lean_inc_ref(v_p_796_);
v_m_797_ = lean_ctor_get(v_x_787_, 1);
lean_inc(v_m_797_);
lean_dec_ref_known(v_x_787_, 2);
v_p_798_ = lean_ctor_get(v_x_788_, 0);
lean_inc_ref(v_p_798_);
v_m_799_ = lean_ctor_get(v_x_788_, 1);
lean_inc(v_m_799_);
lean_dec_ref_known(v_x_788_, 2);
v___x_800_ = lean_apply_4(v_h__2_790_, v_p_796_, v_m_797_, v_p_798_, v_m_799_);
return v___x_800_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_instBEqMon_beq_match__1_splitter(lean_object* v_motive_801_, lean_object* v_x_802_, lean_object* v_x_803_, lean_object* v_h__1_804_, lean_object* v_h__2_805_, lean_object* v_h__3_806_){
_start:
{
if (lean_obj_tag(v_x_802_) == 0)
{
lean_dec(v_h__2_805_);
if (lean_obj_tag(v_x_803_) == 0)
{
lean_object* v___x_807_; lean_object* v___x_808_; 
lean_dec(v_h__3_806_);
v___x_807_ = lean_box(0);
v___x_808_ = lean_apply_1(v_h__1_804_, v___x_807_);
return v___x_808_;
}
else
{
lean_object* v___x_809_; 
lean_dec(v_h__1_804_);
v___x_809_ = lean_apply_4(v_h__3_806_, v_x_802_, v_x_803_, lean_box(0), lean_box(0));
return v___x_809_;
}
}
else
{
lean_dec(v_h__1_804_);
if (lean_obj_tag(v_x_803_) == 0)
{
lean_object* v___x_810_; 
lean_dec(v_h__2_805_);
v___x_810_ = lean_apply_4(v_h__3_806_, v_x_802_, v_x_803_, lean_box(0), lean_box(0));
return v___x_810_;
}
else
{
lean_object* v_p_811_; lean_object* v_m_812_; lean_object* v_p_813_; lean_object* v_m_814_; lean_object* v___x_815_; 
lean_dec(v_h__3_806_);
v_p_811_ = lean_ctor_get(v_x_802_, 0);
lean_inc_ref(v_p_811_);
v_m_812_ = lean_ctor_get(v_x_802_, 1);
lean_inc(v_m_812_);
lean_dec_ref_known(v_x_802_, 2);
v_p_813_ = lean_ctor_get(v_x_803_, 0);
lean_inc_ref(v_p_813_);
v_m_814_ = lean_ctor_get(v_x_803_, 1);
lean_inc(v_m_814_);
lean_dec_ref_known(v_x_803_, 2);
v___x_815_ = lean_apply_4(v_h__2_805_, v_p_811_, v_m_812_, v_p_813_, v_m_814_);
return v___x_815_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instReprMon_repr(lean_object* v_x_825_, lean_object* v_prec_826_){
_start:
{
lean_object* v___y_828_; 
if (lean_obj_tag(v_x_825_) == 0)
{
lean_object* v___x_834_; uint8_t v___x_835_; 
v___x_834_ = lean_unsigned_to_nat(1024u);
v___x_835_ = lean_nat_dec_le(v___x_834_, v_prec_826_);
if (v___x_835_ == 0)
{
lean_object* v___x_836_; 
v___x_836_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__3, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__3_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__3);
v___y_828_ = v___x_836_;
goto v___jp_827_;
}
else
{
lean_object* v___x_837_; 
v___x_837_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___y_828_ = v___x_837_;
goto v___jp_827_;
}
}
else
{
lean_object* v_p_838_; lean_object* v_m_839_; lean_object* v___x_841_; uint8_t v_isShared_842_; uint8_t v_isSharedCheck_862_; 
v_p_838_ = lean_ctor_get(v_x_825_, 0);
v_m_839_ = lean_ctor_get(v_x_825_, 1);
v_isSharedCheck_862_ = !lean_is_exclusive(v_x_825_);
if (v_isSharedCheck_862_ == 0)
{
v___x_841_ = v_x_825_;
v_isShared_842_ = v_isSharedCheck_862_;
goto v_resetjp_840_;
}
else
{
lean_inc(v_m_839_);
lean_inc(v_p_838_);
lean_dec(v_x_825_);
v___x_841_ = lean_box(0);
v_isShared_842_ = v_isSharedCheck_862_;
goto v_resetjp_840_;
}
v_resetjp_840_:
{
lean_object* v___x_843_; lean_object* v___y_845_; uint8_t v___x_859_; 
v___x_843_ = lean_unsigned_to_nat(1024u);
v___x_859_ = lean_nat_dec_le(v___x_843_, v_prec_826_);
if (v___x_859_ == 0)
{
lean_object* v___x_860_; 
v___x_860_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__3, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__3_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__3);
v___y_845_ = v___x_860_;
goto v___jp_844_;
}
else
{
lean_object* v___x_861_; 
v___x_861_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___y_845_ = v___x_861_;
goto v___jp_844_;
}
v___jp_844_:
{
lean_object* v___x_846_; lean_object* v___x_847_; lean_object* v___x_848_; lean_object* v___x_850_; 
v___x_846_ = lean_box(1);
v___x_847_ = ((lean_object*)(l_Lean_Grind_CommRing_instReprMon_repr___closed__4));
v___x_848_ = l_Lean_Grind_CommRing_instReprPower_repr___redArg(v_p_838_);
if (v_isShared_842_ == 0)
{
lean_ctor_set_tag(v___x_841_, 5);
lean_ctor_set(v___x_841_, 1, v___x_848_);
lean_ctor_set(v___x_841_, 0, v___x_847_);
v___x_850_ = v___x_841_;
goto v_reusejp_849_;
}
else
{
lean_object* v_reuseFailAlloc_858_; 
v_reuseFailAlloc_858_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_858_, 0, v___x_847_);
lean_ctor_set(v_reuseFailAlloc_858_, 1, v___x_848_);
v___x_850_ = v_reuseFailAlloc_858_;
goto v_reusejp_849_;
}
v_reusejp_849_:
{
lean_object* v___x_851_; lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___x_854_; uint8_t v___x_855_; lean_object* v___x_856_; lean_object* v___x_857_; 
v___x_851_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_851_, 0, v___x_850_);
lean_ctor_set(v___x_851_, 1, v___x_846_);
v___x_852_ = l_Lean_Grind_CommRing_instReprMon_repr(v_m_839_, v___x_843_);
v___x_853_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_853_, 0, v___x_851_);
lean_ctor_set(v___x_853_, 1, v___x_852_);
lean_inc(v___y_845_);
v___x_854_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_854_, 0, v___y_845_);
lean_ctor_set(v___x_854_, 1, v___x_853_);
v___x_855_ = 0;
v___x_856_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_856_, 0, v___x_854_);
lean_ctor_set_uint8(v___x_856_, sizeof(void*)*1, v___x_855_);
v___x_857_ = l_Repr_addAppParen(v___x_856_, v_prec_826_);
return v___x_857_;
}
}
}
}
v___jp_827_:
{
lean_object* v___x_829_; lean_object* v___x_830_; uint8_t v___x_831_; lean_object* v___x_832_; lean_object* v___x_833_; 
v___x_829_ = ((lean_object*)(l_Lean_Grind_CommRing_instReprMon_repr___closed__1));
lean_inc(v___y_828_);
v___x_830_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_830_, 0, v___y_828_);
lean_ctor_set(v___x_830_, 1, v___x_829_);
v___x_831_ = 0;
v___x_832_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_832_, 0, v___x_830_);
lean_ctor_set_uint8(v___x_832_, sizeof(void*)*1, v___x_831_);
v___x_833_ = l_Repr_addAppParen(v___x_832_, v_prec_826_);
return v___x_833_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instReprMon_repr___boxed(lean_object* v_x_863_, lean_object* v_prec_864_){
_start:
{
lean_object* v_res_865_; 
v_res_865_ = l_Lean_Grind_CommRing_instReprMon_repr(v_x_863_, v_prec_864_);
lean_dec(v_prec_864_);
return v_res_865_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_instInhabitedMon_default(void){
_start:
{
lean_object* v___x_868_; 
v___x_868_ = lean_box(0);
return v___x_868_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_instInhabitedMon(void){
_start:
{
lean_object* v___x_869_; 
v___x_869_ = lean_box(0);
return v___x_869_;
}
}
LEAN_EXPORT uint64_t l_Lean_Grind_CommRing_instHashableMon_hash(lean_object* v_t_870_){
_start:
{
if (lean_obj_tag(v_t_870_) == 0)
{
uint64_t v___x_871_; 
v___x_871_ = 0ULL;
return v___x_871_;
}
else
{
lean_object* v_p_872_; lean_object* v_m_873_; uint64_t v___x_874_; uint64_t v___x_875_; uint64_t v___x_876_; uint64_t v___x_877_; uint64_t v___x_878_; 
v_p_872_ = lean_ctor_get(v_t_870_, 0);
v_m_873_ = lean_ctor_get(v_t_870_, 1);
v___x_874_ = 1ULL;
v___x_875_ = l_Lean_Grind_CommRing_instHashablePower_hash(v_p_872_);
v___x_876_ = lean_uint64_mix_hash(v___x_874_, v___x_875_);
v___x_877_ = l_Lean_Grind_CommRing_instHashableMon_hash(v_m_873_);
v___x_878_ = lean_uint64_mix_hash(v___x_876_, v___x_877_);
return v___x_878_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instHashableMon_hash___boxed(lean_object* v_t_879_){
_start:
{
uint64_t v_res_880_; lean_object* v_r_881_; 
v_res_880_ = l_Lean_Grind_CommRing_instHashableMon_hash(v_t_879_);
lean_dec(v_t_879_);
v_r_881_ = lean_box_uint64(v_res_880_);
return v_r_881_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denote___redArg(lean_object* v_inst_884_, lean_object* v_ctx_885_, lean_object* v_x_886_){
_start:
{
if (lean_obj_tag(v_x_886_) == 0)
{
lean_object* v_ofNat_887_; lean_object* v___x_888_; lean_object* v___x_889_; 
v_ofNat_887_ = lean_ctor_get(v_inst_884_, 3);
lean_inc(v_ofNat_887_);
lean_dec_ref(v_inst_884_);
v___x_888_ = lean_unsigned_to_nat(1u);
v___x_889_ = lean_apply_1(v_ofNat_887_, v___x_888_);
return v___x_889_;
}
else
{
lean_object* v_toMul_890_; lean_object* v_ofNat_891_; lean_object* v_npow_892_; lean_object* v_p_893_; lean_object* v_m_894_; lean_object* v___y_896_; lean_object* v_x_899_; lean_object* v_k_900_; lean_object* v___x_901_; uint8_t v___x_902_; 
v_toMul_890_ = lean_ctor_get(v_inst_884_, 1);
lean_inc(v_toMul_890_);
v_ofNat_891_ = lean_ctor_get(v_inst_884_, 3);
v_npow_892_ = lean_ctor_get(v_inst_884_, 5);
v_p_893_ = lean_ctor_get(v_x_886_, 0);
lean_inc_ref(v_p_893_);
v_m_894_ = lean_ctor_get(v_x_886_, 1);
lean_inc(v_m_894_);
lean_dec_ref_known(v_x_886_, 2);
v_x_899_ = lean_ctor_get(v_p_893_, 0);
lean_inc(v_x_899_);
v_k_900_ = lean_ctor_get(v_p_893_, 1);
lean_inc(v_k_900_);
lean_dec_ref(v_p_893_);
v___x_901_ = lean_unsigned_to_nat(0u);
v___x_902_ = lean_nat_dec_eq(v_k_900_, v___x_901_);
if (v___x_902_ == 0)
{
lean_object* v___x_903_; uint8_t v___x_904_; 
v___x_903_ = lean_unsigned_to_nat(1u);
v___x_904_ = lean_nat_dec_eq(v_k_900_, v___x_903_);
if (v___x_904_ == 0)
{
lean_object* v___x_905_; lean_object* v___x_906_; 
v___x_905_ = l_Lean_RArray_getImpl___redArg(v_ctx_885_, v_x_899_);
lean_dec(v_x_899_);
lean_inc(v_npow_892_);
v___x_906_ = lean_apply_2(v_npow_892_, v___x_905_, v_k_900_);
v___y_896_ = v___x_906_;
goto v___jp_895_;
}
else
{
lean_object* v___x_907_; 
lean_dec(v_k_900_);
v___x_907_ = l_Lean_RArray_getImpl___redArg(v_ctx_885_, v_x_899_);
lean_dec(v_x_899_);
v___y_896_ = v___x_907_;
goto v___jp_895_;
}
}
else
{
lean_object* v___x_908_; lean_object* v___x_909_; 
lean_dec(v_k_900_);
lean_dec(v_x_899_);
v___x_908_ = lean_unsigned_to_nat(1u);
lean_inc(v_ofNat_891_);
v___x_909_ = lean_apply_1(v_ofNat_891_, v___x_908_);
v___y_896_ = v___x_909_;
goto v___jp_895_;
}
v___jp_895_:
{
lean_object* v___x_897_; lean_object* v___x_898_; 
v___x_897_ = l_Lean_Grind_CommRing_Mon_denote___redArg(v_inst_884_, v_ctx_885_, v_m_894_);
v___x_898_ = lean_apply_2(v_toMul_890_, v___y_896_, v___x_897_);
return v___x_898_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denote___redArg___boxed(lean_object* v_inst_910_, lean_object* v_ctx_911_, lean_object* v_x_912_){
_start:
{
lean_object* v_res_913_; 
v_res_913_ = l_Lean_Grind_CommRing_Mon_denote___redArg(v_inst_910_, v_ctx_911_, v_x_912_);
lean_dec_ref(v_ctx_911_);
return v_res_913_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denote(lean_object* v_00_u03b1_914_, lean_object* v_inst_915_, lean_object* v_ctx_916_, lean_object* v_x_917_){
_start:
{
lean_object* v___x_918_; 
v___x_918_ = l_Lean_Grind_CommRing_Mon_denote___redArg(v_inst_915_, v_ctx_916_, v_x_917_);
return v___x_918_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denote___boxed(lean_object* v_00_u03b1_919_, lean_object* v_inst_920_, lean_object* v_ctx_921_, lean_object* v_x_922_){
_start:
{
lean_object* v_res_923_; 
v_res_923_ = l_Lean_Grind_CommRing_Mon_denote(v_00_u03b1_919_, v_inst_920_, v_ctx_921_, v_x_922_);
lean_dec_ref(v_ctx_921_);
return v_res_923_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(lean_object* v_inst_924_, lean_object* v_ctx_925_, lean_object* v_m_926_, lean_object* v_acc_927_){
_start:
{
if (lean_obj_tag(v_m_926_) == 0)
{
lean_dec_ref(v_inst_924_);
return v_acc_927_;
}
else
{
lean_object* v_toMul_928_; lean_object* v_ofNat_929_; lean_object* v_npow_930_; lean_object* v_p_931_; lean_object* v_m_932_; lean_object* v___y_934_; lean_object* v_x_937_; lean_object* v_k_938_; lean_object* v___x_939_; uint8_t v___x_940_; 
v_toMul_928_ = lean_ctor_get(v_inst_924_, 1);
v_ofNat_929_ = lean_ctor_get(v_inst_924_, 3);
v_npow_930_ = lean_ctor_get(v_inst_924_, 5);
v_p_931_ = lean_ctor_get(v_m_926_, 0);
lean_inc_ref(v_p_931_);
v_m_932_ = lean_ctor_get(v_m_926_, 1);
lean_inc(v_m_932_);
lean_dec_ref_known(v_m_926_, 2);
v_x_937_ = lean_ctor_get(v_p_931_, 0);
lean_inc(v_x_937_);
v_k_938_ = lean_ctor_get(v_p_931_, 1);
lean_inc(v_k_938_);
lean_dec_ref(v_p_931_);
v___x_939_ = lean_unsigned_to_nat(0u);
v___x_940_ = lean_nat_dec_eq(v_k_938_, v___x_939_);
if (v___x_940_ == 0)
{
lean_object* v___x_941_; uint8_t v___x_942_; 
v___x_941_ = lean_unsigned_to_nat(1u);
v___x_942_ = lean_nat_dec_eq(v_k_938_, v___x_941_);
if (v___x_942_ == 0)
{
lean_object* v___x_943_; lean_object* v___x_944_; 
v___x_943_ = l_Lean_RArray_getImpl___redArg(v_ctx_925_, v_x_937_);
lean_dec(v_x_937_);
lean_inc(v_npow_930_);
v___x_944_ = lean_apply_2(v_npow_930_, v___x_943_, v_k_938_);
v___y_934_ = v___x_944_;
goto v___jp_933_;
}
else
{
lean_object* v___x_945_; 
lean_dec(v_k_938_);
v___x_945_ = l_Lean_RArray_getImpl___redArg(v_ctx_925_, v_x_937_);
lean_dec(v_x_937_);
v___y_934_ = v___x_945_;
goto v___jp_933_;
}
}
else
{
lean_object* v___x_946_; lean_object* v___x_947_; 
lean_dec(v_k_938_);
lean_dec(v_x_937_);
v___x_946_ = lean_unsigned_to_nat(1u);
lean_inc(v_ofNat_929_);
v___x_947_ = lean_apply_1(v_ofNat_929_, v___x_946_);
v___y_934_ = v___x_947_;
goto v___jp_933_;
}
v___jp_933_:
{
lean_object* v___x_935_; 
lean_inc(v_toMul_928_);
v___x_935_ = lean_apply_2(v_toMul_928_, v_acc_927_, v___y_934_);
v_m_926_ = v_m_932_;
v_acc_927_ = v___x_935_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg___boxed(lean_object* v_inst_948_, lean_object* v_ctx_949_, lean_object* v_m_950_, lean_object* v_acc_951_){
_start:
{
lean_object* v_res_952_; 
v_res_952_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_inst_948_, v_ctx_949_, v_m_950_, v_acc_951_);
lean_dec_ref(v_ctx_949_);
return v_res_952_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denote_x27_go(lean_object* v_00_u03b1_953_, lean_object* v_inst_954_, lean_object* v_ctx_955_, lean_object* v_m_956_, lean_object* v_acc_957_){
_start:
{
lean_object* v___x_958_; 
v___x_958_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_inst_954_, v_ctx_955_, v_m_956_, v_acc_957_);
return v___x_958_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denote_x27_go___boxed(lean_object* v_00_u03b1_959_, lean_object* v_inst_960_, lean_object* v_ctx_961_, lean_object* v_m_962_, lean_object* v_acc_963_){
_start:
{
lean_object* v_res_964_; 
v_res_964_ = l_Lean_Grind_CommRing_Mon_denote_x27_go(v_00_u03b1_959_, v_inst_960_, v_ctx_961_, v_m_962_, v_acc_963_);
lean_dec_ref(v_ctx_961_);
return v_res_964_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denote_x27___redArg(lean_object* v_inst_965_, lean_object* v_ctx_966_, lean_object* v_m_967_){
_start:
{
if (lean_obj_tag(v_m_967_) == 0)
{
lean_object* v_ofNat_968_; lean_object* v___x_969_; lean_object* v___x_970_; 
v_ofNat_968_ = lean_ctor_get(v_inst_965_, 3);
lean_inc(v_ofNat_968_);
lean_dec_ref(v_inst_965_);
v___x_969_ = lean_unsigned_to_nat(1u);
v___x_970_ = lean_apply_1(v_ofNat_968_, v___x_969_);
return v___x_970_;
}
else
{
lean_object* v_p_971_; lean_object* v_m_972_; lean_object* v_ofNat_973_; lean_object* v_npow_974_; lean_object* v_x_975_; lean_object* v_k_976_; lean_object* v___x_977_; uint8_t v___x_978_; 
v_p_971_ = lean_ctor_get(v_m_967_, 0);
lean_inc_ref(v_p_971_);
v_m_972_ = lean_ctor_get(v_m_967_, 1);
lean_inc(v_m_972_);
lean_dec_ref_known(v_m_967_, 2);
v_ofNat_973_ = lean_ctor_get(v_inst_965_, 3);
v_npow_974_ = lean_ctor_get(v_inst_965_, 5);
v_x_975_ = lean_ctor_get(v_p_971_, 0);
lean_inc(v_x_975_);
v_k_976_ = lean_ctor_get(v_p_971_, 1);
lean_inc(v_k_976_);
lean_dec_ref(v_p_971_);
v___x_977_ = lean_unsigned_to_nat(0u);
v___x_978_ = lean_nat_dec_eq(v_k_976_, v___x_977_);
if (v___x_978_ == 0)
{
lean_object* v___x_979_; uint8_t v___x_980_; 
v___x_979_ = lean_unsigned_to_nat(1u);
v___x_980_ = lean_nat_dec_eq(v_k_976_, v___x_979_);
if (v___x_980_ == 0)
{
lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; 
v___x_981_ = l_Lean_RArray_getImpl___redArg(v_ctx_966_, v_x_975_);
lean_dec(v_x_975_);
lean_inc(v_npow_974_);
v___x_982_ = lean_apply_2(v_npow_974_, v___x_981_, v_k_976_);
v___x_983_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_inst_965_, v_ctx_966_, v_m_972_, v___x_982_);
return v___x_983_;
}
else
{
lean_object* v___x_984_; lean_object* v___x_985_; 
lean_dec(v_k_976_);
v___x_984_ = l_Lean_RArray_getImpl___redArg(v_ctx_966_, v_x_975_);
lean_dec(v_x_975_);
v___x_985_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_inst_965_, v_ctx_966_, v_m_972_, v___x_984_);
return v___x_985_;
}
}
else
{
lean_object* v___x_986_; lean_object* v___x_987_; lean_object* v___x_988_; 
lean_dec(v_k_976_);
lean_dec(v_x_975_);
v___x_986_ = lean_unsigned_to_nat(1u);
lean_inc(v_ofNat_973_);
v___x_987_ = lean_apply_1(v_ofNat_973_, v___x_986_);
v___x_988_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_inst_965_, v_ctx_966_, v_m_972_, v___x_987_);
return v___x_988_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denote_x27___redArg___boxed(lean_object* v_inst_989_, lean_object* v_ctx_990_, lean_object* v_m_991_){
_start:
{
lean_object* v_res_992_; 
v_res_992_ = l_Lean_Grind_CommRing_Mon_denote_x27___redArg(v_inst_989_, v_ctx_990_, v_m_991_);
lean_dec_ref(v_ctx_990_);
return v_res_992_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denote_x27(lean_object* v_00_u03b1_993_, lean_object* v_inst_994_, lean_object* v_ctx_995_, lean_object* v_m_996_){
_start:
{
if (lean_obj_tag(v_m_996_) == 0)
{
lean_object* v_ofNat_997_; lean_object* v___x_998_; lean_object* v___x_999_; 
v_ofNat_997_ = lean_ctor_get(v_inst_994_, 3);
lean_inc(v_ofNat_997_);
lean_dec_ref(v_inst_994_);
v___x_998_ = lean_unsigned_to_nat(1u);
v___x_999_ = lean_apply_1(v_ofNat_997_, v___x_998_);
return v___x_999_;
}
else
{
lean_object* v_p_1000_; lean_object* v_m_1001_; lean_object* v_ofNat_1002_; lean_object* v_npow_1003_; lean_object* v_x_1004_; lean_object* v_k_1005_; lean_object* v___x_1006_; uint8_t v___x_1007_; 
v_p_1000_ = lean_ctor_get(v_m_996_, 0);
lean_inc_ref(v_p_1000_);
v_m_1001_ = lean_ctor_get(v_m_996_, 1);
lean_inc(v_m_1001_);
lean_dec_ref_known(v_m_996_, 2);
v_ofNat_1002_ = lean_ctor_get(v_inst_994_, 3);
v_npow_1003_ = lean_ctor_get(v_inst_994_, 5);
v_x_1004_ = lean_ctor_get(v_p_1000_, 0);
lean_inc(v_x_1004_);
v_k_1005_ = lean_ctor_get(v_p_1000_, 1);
lean_inc(v_k_1005_);
lean_dec_ref(v_p_1000_);
v___x_1006_ = lean_unsigned_to_nat(0u);
v___x_1007_ = lean_nat_dec_eq(v_k_1005_, v___x_1006_);
if (v___x_1007_ == 0)
{
lean_object* v___x_1008_; uint8_t v___x_1009_; 
v___x_1008_ = lean_unsigned_to_nat(1u);
v___x_1009_ = lean_nat_dec_eq(v_k_1005_, v___x_1008_);
if (v___x_1009_ == 0)
{
lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1012_; 
v___x_1010_ = l_Lean_RArray_getImpl___redArg(v_ctx_995_, v_x_1004_);
lean_dec(v_x_1004_);
lean_inc(v_npow_1003_);
v___x_1011_ = lean_apply_2(v_npow_1003_, v___x_1010_, v_k_1005_);
v___x_1012_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_inst_994_, v_ctx_995_, v_m_1001_, v___x_1011_);
return v___x_1012_;
}
else
{
lean_object* v___x_1013_; lean_object* v___x_1014_; 
lean_dec(v_k_1005_);
v___x_1013_ = l_Lean_RArray_getImpl___redArg(v_ctx_995_, v_x_1004_);
lean_dec(v_x_1004_);
v___x_1014_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_inst_994_, v_ctx_995_, v_m_1001_, v___x_1013_);
return v___x_1014_;
}
}
else
{
lean_object* v___x_1015_; lean_object* v___x_1016_; lean_object* v___x_1017_; 
lean_dec(v_k_1005_);
lean_dec(v_x_1004_);
v___x_1015_ = lean_unsigned_to_nat(1u);
lean_inc(v_ofNat_1002_);
v___x_1016_ = lean_apply_1(v_ofNat_1002_, v___x_1015_);
v___x_1017_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_inst_994_, v_ctx_995_, v_m_1001_, v___x_1016_);
return v___x_1017_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denote_x27___boxed(lean_object* v_00_u03b1_1018_, lean_object* v_inst_1019_, lean_object* v_ctx_1020_, lean_object* v_m_1021_){
_start:
{
lean_object* v_res_1022_; 
v_res_1022_ = l_Lean_Grind_CommRing_Mon_denote_x27(v_00_u03b1_1018_, v_inst_1019_, v_ctx_1020_, v_m_1021_);
lean_dec_ref(v_ctx_1020_);
return v_res_1022_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_ofVar(lean_object* v_x_1023_){
_start:
{
lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; 
v___x_1024_ = lean_unsigned_to_nat(1u);
v___x_1025_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1025_, 0, v_x_1023_);
lean_ctor_set(v___x_1025_, 1, v___x_1024_);
v___x_1026_ = lean_box(0);
v___x_1027_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1027_, 0, v___x_1025_);
lean_ctor_set(v___x_1027_, 1, v___x_1026_);
return v___x_1027_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_concat(lean_object* v_m_u2081_1028_, lean_object* v_m_u2082_1029_){
_start:
{
if (lean_obj_tag(v_m_u2081_1028_) == 0)
{
lean_inc(v_m_u2082_1029_);
return v_m_u2082_1029_;
}
else
{
lean_object* v_p_1030_; lean_object* v_m_1031_; lean_object* v___x_1033_; uint8_t v_isShared_1034_; uint8_t v_isSharedCheck_1039_; 
v_p_1030_ = lean_ctor_get(v_m_u2081_1028_, 0);
v_m_1031_ = lean_ctor_get(v_m_u2081_1028_, 1);
v_isSharedCheck_1039_ = !lean_is_exclusive(v_m_u2081_1028_);
if (v_isSharedCheck_1039_ == 0)
{
v___x_1033_ = v_m_u2081_1028_;
v_isShared_1034_ = v_isSharedCheck_1039_;
goto v_resetjp_1032_;
}
else
{
lean_inc(v_m_1031_);
lean_inc(v_p_1030_);
lean_dec(v_m_u2081_1028_);
v___x_1033_ = lean_box(0);
v_isShared_1034_ = v_isSharedCheck_1039_;
goto v_resetjp_1032_;
}
v_resetjp_1032_:
{
lean_object* v___x_1035_; lean_object* v___x_1037_; 
v___x_1035_ = l_Lean_Grind_CommRing_Mon_concat(v_m_1031_, v_m_u2082_1029_);
if (v_isShared_1034_ == 0)
{
lean_ctor_set(v___x_1033_, 1, v___x_1035_);
v___x_1037_ = v___x_1033_;
goto v_reusejp_1036_;
}
else
{
lean_object* v_reuseFailAlloc_1038_; 
v_reuseFailAlloc_1038_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1038_, 0, v_p_1030_);
lean_ctor_set(v_reuseFailAlloc_1038_, 1, v___x_1035_);
v___x_1037_ = v_reuseFailAlloc_1038_;
goto v_reusejp_1036_;
}
v_reusejp_1036_:
{
return v___x_1037_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_concat___boxed(lean_object* v_m_u2081_1040_, lean_object* v_m_u2082_1041_){
_start:
{
lean_object* v_res_1042_; 
v_res_1042_ = l_Lean_Grind_CommRing_Mon_concat(v_m_u2081_1040_, v_m_u2082_1041_);
lean_dec(v_m_u2082_1041_);
return v_res_1042_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_mulPow(lean_object* v_pw_1043_, lean_object* v_m_1044_){
_start:
{
if (lean_obj_tag(v_m_1044_) == 0)
{
lean_object* v___x_1045_; 
v___x_1045_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1045_, 0, v_pw_1043_);
lean_ctor_set(v___x_1045_, 1, v_m_1044_);
return v___x_1045_;
}
else
{
lean_object* v_p_1046_; lean_object* v_m_1047_; uint8_t v___x_1048_; 
v_p_1046_ = lean_ctor_get(v_m_1044_, 0);
lean_inc_ref(v_p_1046_);
v_m_1047_ = lean_ctor_get(v_m_1044_, 1);
v___x_1048_ = l_Lean_Grind_CommRing_Power_varLt(v_pw_1043_, v_p_1046_);
if (v___x_1048_ == 0)
{
lean_object* v___x_1050_; uint8_t v_isShared_1051_; uint8_t v_isSharedCheck_1072_; 
lean_inc(v_m_1047_);
v_isSharedCheck_1072_ = !lean_is_exclusive(v_m_1044_);
if (v_isSharedCheck_1072_ == 0)
{
lean_object* v_unused_1073_; lean_object* v_unused_1074_; 
v_unused_1073_ = lean_ctor_get(v_m_1044_, 1);
lean_dec(v_unused_1073_);
v_unused_1074_ = lean_ctor_get(v_m_1044_, 0);
lean_dec(v_unused_1074_);
v___x_1050_ = v_m_1044_;
v_isShared_1051_ = v_isSharedCheck_1072_;
goto v_resetjp_1049_;
}
else
{
lean_dec(v_m_1044_);
v___x_1050_ = lean_box(0);
v_isShared_1051_ = v_isSharedCheck_1072_;
goto v_resetjp_1049_;
}
v_resetjp_1049_:
{
uint8_t v___x_1052_; 
v___x_1052_ = l_Lean_Grind_CommRing_Power_varLt(v_p_1046_, v_pw_1043_);
if (v___x_1052_ == 0)
{
lean_object* v_x_1053_; lean_object* v_k_1054_; lean_object* v_k_1055_; lean_object* v___x_1057_; uint8_t v_isShared_1058_; uint8_t v_isSharedCheck_1066_; 
v_x_1053_ = lean_ctor_get(v_pw_1043_, 0);
lean_inc(v_x_1053_);
v_k_1054_ = lean_ctor_get(v_pw_1043_, 1);
lean_inc(v_k_1054_);
lean_dec_ref(v_pw_1043_);
v_k_1055_ = lean_ctor_get(v_p_1046_, 1);
v_isSharedCheck_1066_ = !lean_is_exclusive(v_p_1046_);
if (v_isSharedCheck_1066_ == 0)
{
lean_object* v_unused_1067_; 
v_unused_1067_ = lean_ctor_get(v_p_1046_, 0);
lean_dec(v_unused_1067_);
v___x_1057_ = v_p_1046_;
v_isShared_1058_ = v_isSharedCheck_1066_;
goto v_resetjp_1056_;
}
else
{
lean_inc(v_k_1055_);
lean_dec(v_p_1046_);
v___x_1057_ = lean_box(0);
v_isShared_1058_ = v_isSharedCheck_1066_;
goto v_resetjp_1056_;
}
v_resetjp_1056_:
{
lean_object* v___x_1059_; lean_object* v___x_1061_; 
v___x_1059_ = lean_nat_add(v_k_1054_, v_k_1055_);
lean_dec(v_k_1055_);
lean_dec(v_k_1054_);
if (v_isShared_1058_ == 0)
{
lean_ctor_set(v___x_1057_, 1, v___x_1059_);
lean_ctor_set(v___x_1057_, 0, v_x_1053_);
v___x_1061_ = v___x_1057_;
goto v_reusejp_1060_;
}
else
{
lean_object* v_reuseFailAlloc_1065_; 
v_reuseFailAlloc_1065_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1065_, 0, v_x_1053_);
lean_ctor_set(v_reuseFailAlloc_1065_, 1, v___x_1059_);
v___x_1061_ = v_reuseFailAlloc_1065_;
goto v_reusejp_1060_;
}
v_reusejp_1060_:
{
lean_object* v___x_1063_; 
if (v_isShared_1051_ == 0)
{
lean_ctor_set(v___x_1050_, 0, v___x_1061_);
v___x_1063_ = v___x_1050_;
goto v_reusejp_1062_;
}
else
{
lean_object* v_reuseFailAlloc_1064_; 
v_reuseFailAlloc_1064_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1064_, 0, v___x_1061_);
lean_ctor_set(v_reuseFailAlloc_1064_, 1, v_m_1047_);
v___x_1063_ = v_reuseFailAlloc_1064_;
goto v_reusejp_1062_;
}
v_reusejp_1062_:
{
return v___x_1063_;
}
}
}
}
else
{
lean_object* v___x_1068_; lean_object* v___x_1070_; 
v___x_1068_ = l_Lean_Grind_CommRing_Mon_mulPow(v_pw_1043_, v_m_1047_);
if (v_isShared_1051_ == 0)
{
lean_ctor_set(v___x_1050_, 1, v___x_1068_);
v___x_1070_ = v___x_1050_;
goto v_reusejp_1069_;
}
else
{
lean_object* v_reuseFailAlloc_1071_; 
v_reuseFailAlloc_1071_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1071_, 0, v_p_1046_);
lean_ctor_set(v_reuseFailAlloc_1071_, 1, v___x_1068_);
v___x_1070_ = v_reuseFailAlloc_1071_;
goto v_reusejp_1069_;
}
v_reusejp_1069_:
{
return v___x_1070_;
}
}
}
}
else
{
lean_object* v___x_1075_; 
lean_dec_ref(v_p_1046_);
v___x_1075_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1075_, 0, v_pw_1043_);
lean_ctor_set(v___x_1075_, 1, v_m_1044_);
return v___x_1075_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_mulPow__nc(lean_object* v_pw_1076_, lean_object* v_m_1077_){
_start:
{
if (lean_obj_tag(v_m_1077_) == 0)
{
lean_object* v___x_1078_; 
v___x_1078_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1078_, 0, v_pw_1076_);
lean_ctor_set(v___x_1078_, 1, v_m_1077_);
return v___x_1078_;
}
else
{
lean_object* v_p_1079_; lean_object* v_m_1080_; lean_object* v_x_1081_; lean_object* v_k_1082_; lean_object* v_x_1083_; lean_object* v_k_1084_; lean_object* v___x_1086_; uint8_t v_isShared_1087_; uint8_t v_isSharedCheck_1103_; 
v_p_1079_ = lean_ctor_get(v_m_1077_, 0);
lean_inc_ref(v_p_1079_);
v_m_1080_ = lean_ctor_get(v_m_1077_, 1);
v_x_1081_ = lean_ctor_get(v_pw_1076_, 0);
v_k_1082_ = lean_ctor_get(v_pw_1076_, 1);
v_x_1083_ = lean_ctor_get(v_p_1079_, 0);
v_k_1084_ = lean_ctor_get(v_p_1079_, 1);
v_isSharedCheck_1103_ = !lean_is_exclusive(v_p_1079_);
if (v_isSharedCheck_1103_ == 0)
{
v___x_1086_ = v_p_1079_;
v_isShared_1087_ = v_isSharedCheck_1103_;
goto v_resetjp_1085_;
}
else
{
lean_inc(v_k_1084_);
lean_inc(v_x_1083_);
lean_dec(v_p_1079_);
v___x_1086_ = lean_box(0);
v_isShared_1087_ = v_isSharedCheck_1103_;
goto v_resetjp_1085_;
}
v_resetjp_1085_:
{
uint8_t v___x_1088_; 
v___x_1088_ = lean_nat_dec_eq(v_x_1081_, v_x_1083_);
lean_dec(v_x_1083_);
if (v___x_1088_ == 0)
{
lean_object* v___x_1089_; 
lean_del_object(v___x_1086_);
lean_dec(v_k_1084_);
v___x_1089_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1089_, 0, v_pw_1076_);
lean_ctor_set(v___x_1089_, 1, v_m_1077_);
return v___x_1089_;
}
else
{
lean_object* v___x_1091_; uint8_t v_isShared_1092_; uint8_t v_isSharedCheck_1100_; 
lean_inc(v_k_1082_);
lean_inc(v_x_1081_);
lean_inc(v_m_1080_);
lean_dec_ref(v_pw_1076_);
v_isSharedCheck_1100_ = !lean_is_exclusive(v_m_1077_);
if (v_isSharedCheck_1100_ == 0)
{
lean_object* v_unused_1101_; lean_object* v_unused_1102_; 
v_unused_1101_ = lean_ctor_get(v_m_1077_, 1);
lean_dec(v_unused_1101_);
v_unused_1102_ = lean_ctor_get(v_m_1077_, 0);
lean_dec(v_unused_1102_);
v___x_1091_ = v_m_1077_;
v_isShared_1092_ = v_isSharedCheck_1100_;
goto v_resetjp_1090_;
}
else
{
lean_dec(v_m_1077_);
v___x_1091_ = lean_box(0);
v_isShared_1092_ = v_isSharedCheck_1100_;
goto v_resetjp_1090_;
}
v_resetjp_1090_:
{
lean_object* v___x_1093_; lean_object* v___x_1095_; 
v___x_1093_ = lean_nat_add(v_k_1082_, v_k_1084_);
lean_dec(v_k_1084_);
lean_dec(v_k_1082_);
if (v_isShared_1087_ == 0)
{
lean_ctor_set(v___x_1086_, 1, v___x_1093_);
lean_ctor_set(v___x_1086_, 0, v_x_1081_);
v___x_1095_ = v___x_1086_;
goto v_reusejp_1094_;
}
else
{
lean_object* v_reuseFailAlloc_1099_; 
v_reuseFailAlloc_1099_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1099_, 0, v_x_1081_);
lean_ctor_set(v_reuseFailAlloc_1099_, 1, v___x_1093_);
v___x_1095_ = v_reuseFailAlloc_1099_;
goto v_reusejp_1094_;
}
v_reusejp_1094_:
{
lean_object* v___x_1097_; 
if (v_isShared_1092_ == 0)
{
lean_ctor_set(v___x_1091_, 0, v___x_1095_);
v___x_1097_ = v___x_1091_;
goto v_reusejp_1096_;
}
else
{
lean_object* v_reuseFailAlloc_1098_; 
v_reuseFailAlloc_1098_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1098_, 0, v___x_1095_);
lean_ctor_set(v_reuseFailAlloc_1098_, 1, v_m_1080_);
v___x_1097_ = v_reuseFailAlloc_1098_;
goto v_reusejp_1096_;
}
v_reusejp_1096_:
{
return v___x_1097_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_length(lean_object* v_x_1104_){
_start:
{
if (lean_obj_tag(v_x_1104_) == 0)
{
lean_object* v___x_1105_; 
v___x_1105_ = lean_unsigned_to_nat(0u);
return v___x_1105_;
}
else
{
lean_object* v_m_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; 
v_m_1106_ = lean_ctor_get(v_x_1104_, 1);
v___x_1107_ = lean_unsigned_to_nat(1u);
v___x_1108_ = l_Lean_Grind_CommRing_Mon_length(v_m_1106_);
v___x_1109_ = lean_nat_add(v___x_1107_, v___x_1108_);
lean_dec(v___x_1108_);
return v___x_1109_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_length___boxed(lean_object* v_x_1110_){
_start:
{
lean_object* v_res_1111_; 
v_res_1111_ = l_Lean_Grind_CommRing_Mon_length(v_x_1110_);
lean_dec(v_x_1110_);
return v_res_1111_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_mul_go(lean_object* v_fuel_1112_, lean_object* v_m_u2081_1113_, lean_object* v_m_u2082_1114_){
_start:
{
lean_object* v_zero_1115_; uint8_t v_isZero_1116_; 
v_zero_1115_ = lean_unsigned_to_nat(0u);
v_isZero_1116_ = lean_nat_dec_eq(v_fuel_1112_, v_zero_1115_);
if (v_isZero_1116_ == 1)
{
lean_object* v___x_1117_; 
v___x_1117_ = l_Lean_Grind_CommRing_Mon_concat(v_m_u2081_1113_, v_m_u2082_1114_);
lean_dec(v_m_u2082_1114_);
return v___x_1117_;
}
else
{
if (lean_obj_tag(v_m_u2082_1114_) == 0)
{
return v_m_u2081_1113_;
}
else
{
if (lean_obj_tag(v_m_u2081_1113_) == 0)
{
return v_m_u2082_1114_;
}
else
{
lean_object* v_p_1118_; lean_object* v_m_1119_; lean_object* v_p_1120_; lean_object* v_m_1121_; lean_object* v_one_1122_; lean_object* v_n_1123_; uint8_t v___x_1124_; 
v_p_1118_ = lean_ctor_get(v_m_u2082_1114_, 0);
lean_inc_ref(v_p_1118_);
v_m_1119_ = lean_ctor_get(v_m_u2082_1114_, 1);
v_p_1120_ = lean_ctor_get(v_m_u2081_1113_, 0);
v_m_1121_ = lean_ctor_get(v_m_u2081_1113_, 1);
v_one_1122_ = lean_unsigned_to_nat(1u);
v_n_1123_ = lean_nat_sub(v_fuel_1112_, v_one_1122_);
v___x_1124_ = l_Lean_Grind_CommRing_Power_varLt(v_p_1120_, v_p_1118_);
if (v___x_1124_ == 0)
{
lean_object* v___x_1126_; uint8_t v_isShared_1127_; uint8_t v_isSharedCheck_1155_; 
lean_inc(v_m_1119_);
v_isSharedCheck_1155_ = !lean_is_exclusive(v_m_u2082_1114_);
if (v_isSharedCheck_1155_ == 0)
{
lean_object* v_unused_1156_; lean_object* v_unused_1157_; 
v_unused_1156_ = lean_ctor_get(v_m_u2082_1114_, 1);
lean_dec(v_unused_1156_);
v_unused_1157_ = lean_ctor_get(v_m_u2082_1114_, 0);
lean_dec(v_unused_1157_);
v___x_1126_ = v_m_u2082_1114_;
v_isShared_1127_ = v_isSharedCheck_1155_;
goto v_resetjp_1125_;
}
else
{
lean_dec(v_m_u2082_1114_);
v___x_1126_ = lean_box(0);
v_isShared_1127_ = v_isSharedCheck_1155_;
goto v_resetjp_1125_;
}
v_resetjp_1125_:
{
uint8_t v___x_1128_; 
v___x_1128_ = l_Lean_Grind_CommRing_Power_varLt(v_p_1118_, v_p_1120_);
if (v___x_1128_ == 0)
{
lean_object* v___x_1130_; uint8_t v_isShared_1131_; uint8_t v_isSharedCheck_1148_; 
lean_inc(v_m_1121_);
lean_inc_ref(v_p_1120_);
lean_del_object(v___x_1126_);
v_isSharedCheck_1148_ = !lean_is_exclusive(v_m_u2081_1113_);
if (v_isSharedCheck_1148_ == 0)
{
lean_object* v_unused_1149_; lean_object* v_unused_1150_; 
v_unused_1149_ = lean_ctor_get(v_m_u2081_1113_, 1);
lean_dec(v_unused_1149_);
v_unused_1150_ = lean_ctor_get(v_m_u2081_1113_, 0);
lean_dec(v_unused_1150_);
v___x_1130_ = v_m_u2081_1113_;
v_isShared_1131_ = v_isSharedCheck_1148_;
goto v_resetjp_1129_;
}
else
{
lean_dec(v_m_u2081_1113_);
v___x_1130_ = lean_box(0);
v_isShared_1131_ = v_isSharedCheck_1148_;
goto v_resetjp_1129_;
}
v_resetjp_1129_:
{
lean_object* v_x_1132_; lean_object* v_k_1133_; lean_object* v_k_1134_; lean_object* v___x_1136_; uint8_t v_isShared_1137_; uint8_t v_isSharedCheck_1146_; 
v_x_1132_ = lean_ctor_get(v_p_1120_, 0);
lean_inc(v_x_1132_);
v_k_1133_ = lean_ctor_get(v_p_1120_, 1);
lean_inc(v_k_1133_);
lean_dec_ref(v_p_1120_);
v_k_1134_ = lean_ctor_get(v_p_1118_, 1);
v_isSharedCheck_1146_ = !lean_is_exclusive(v_p_1118_);
if (v_isSharedCheck_1146_ == 0)
{
lean_object* v_unused_1147_; 
v_unused_1147_ = lean_ctor_get(v_p_1118_, 0);
lean_dec(v_unused_1147_);
v___x_1136_ = v_p_1118_;
v_isShared_1137_ = v_isSharedCheck_1146_;
goto v_resetjp_1135_;
}
else
{
lean_inc(v_k_1134_);
lean_dec(v_p_1118_);
v___x_1136_ = lean_box(0);
v_isShared_1137_ = v_isSharedCheck_1146_;
goto v_resetjp_1135_;
}
v_resetjp_1135_:
{
lean_object* v___x_1138_; lean_object* v___x_1140_; 
v___x_1138_ = lean_nat_add(v_k_1133_, v_k_1134_);
lean_dec(v_k_1134_);
lean_dec(v_k_1133_);
if (v_isShared_1137_ == 0)
{
lean_ctor_set(v___x_1136_, 1, v___x_1138_);
lean_ctor_set(v___x_1136_, 0, v_x_1132_);
v___x_1140_ = v___x_1136_;
goto v_reusejp_1139_;
}
else
{
lean_object* v_reuseFailAlloc_1145_; 
v_reuseFailAlloc_1145_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1145_, 0, v_x_1132_);
lean_ctor_set(v_reuseFailAlloc_1145_, 1, v___x_1138_);
v___x_1140_ = v_reuseFailAlloc_1145_;
goto v_reusejp_1139_;
}
v_reusejp_1139_:
{
lean_object* v___x_1141_; lean_object* v___x_1143_; 
v___x_1141_ = l_Lean_Grind_CommRing_Mon_mul_go(v_n_1123_, v_m_1121_, v_m_1119_);
lean_dec(v_n_1123_);
if (v_isShared_1131_ == 0)
{
lean_ctor_set(v___x_1130_, 1, v___x_1141_);
lean_ctor_set(v___x_1130_, 0, v___x_1140_);
v___x_1143_ = v___x_1130_;
goto v_reusejp_1142_;
}
else
{
lean_object* v_reuseFailAlloc_1144_; 
v_reuseFailAlloc_1144_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1144_, 0, v___x_1140_);
lean_ctor_set(v_reuseFailAlloc_1144_, 1, v___x_1141_);
v___x_1143_ = v_reuseFailAlloc_1144_;
goto v_reusejp_1142_;
}
v_reusejp_1142_:
{
return v___x_1143_;
}
}
}
}
}
else
{
lean_object* v___x_1151_; lean_object* v___x_1153_; 
v___x_1151_ = l_Lean_Grind_CommRing_Mon_mul_go(v_n_1123_, v_m_u2081_1113_, v_m_1119_);
lean_dec(v_n_1123_);
if (v_isShared_1127_ == 0)
{
lean_ctor_set(v___x_1126_, 1, v___x_1151_);
v___x_1153_ = v___x_1126_;
goto v_reusejp_1152_;
}
else
{
lean_object* v_reuseFailAlloc_1154_; 
v_reuseFailAlloc_1154_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1154_, 0, v_p_1118_);
lean_ctor_set(v_reuseFailAlloc_1154_, 1, v___x_1151_);
v___x_1153_ = v_reuseFailAlloc_1154_;
goto v_reusejp_1152_;
}
v_reusejp_1152_:
{
return v___x_1153_;
}
}
}
}
else
{
lean_object* v___x_1159_; uint8_t v_isShared_1160_; uint8_t v_isSharedCheck_1165_; 
lean_inc(v_m_1121_);
lean_inc_ref(v_p_1120_);
lean_dec_ref(v_p_1118_);
v_isSharedCheck_1165_ = !lean_is_exclusive(v_m_u2081_1113_);
if (v_isSharedCheck_1165_ == 0)
{
lean_object* v_unused_1166_; lean_object* v_unused_1167_; 
v_unused_1166_ = lean_ctor_get(v_m_u2081_1113_, 1);
lean_dec(v_unused_1166_);
v_unused_1167_ = lean_ctor_get(v_m_u2081_1113_, 0);
lean_dec(v_unused_1167_);
v___x_1159_ = v_m_u2081_1113_;
v_isShared_1160_ = v_isSharedCheck_1165_;
goto v_resetjp_1158_;
}
else
{
lean_dec(v_m_u2081_1113_);
v___x_1159_ = lean_box(0);
v_isShared_1160_ = v_isSharedCheck_1165_;
goto v_resetjp_1158_;
}
v_resetjp_1158_:
{
lean_object* v___x_1161_; lean_object* v___x_1163_; 
v___x_1161_ = l_Lean_Grind_CommRing_Mon_mul_go(v_n_1123_, v_m_1121_, v_m_u2082_1114_);
lean_dec(v_n_1123_);
if (v_isShared_1160_ == 0)
{
lean_ctor_set(v___x_1159_, 1, v___x_1161_);
v___x_1163_ = v___x_1159_;
goto v_reusejp_1162_;
}
else
{
lean_object* v_reuseFailAlloc_1164_; 
v_reuseFailAlloc_1164_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1164_, 0, v_p_1120_);
lean_ctor_set(v_reuseFailAlloc_1164_, 1, v___x_1161_);
v___x_1163_ = v_reuseFailAlloc_1164_;
goto v_reusejp_1162_;
}
v_reusejp_1162_:
{
return v___x_1163_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_mul_go___boxed(lean_object* v_fuel_1168_, lean_object* v_m_u2081_1169_, lean_object* v_m_u2082_1170_){
_start:
{
lean_object* v_res_1171_; 
v_res_1171_ = l_Lean_Grind_CommRing_Mon_mul_go(v_fuel_1168_, v_m_u2081_1169_, v_m_u2082_1170_);
lean_dec(v_fuel_1168_);
return v_res_1171_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_mul(lean_object* v_m_u2081_1172_, lean_object* v_m_u2082_1173_){
_start:
{
lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; lean_object* v___x_1178_; lean_object* v___x_1179_; 
v___x_1174_ = l_Lean_Grind_CommRing_Mon_length(v_m_u2081_1172_);
v___x_1175_ = l_Lean_Grind_CommRing_Mon_length(v_m_u2082_1173_);
v___x_1176_ = lean_nat_add(v___x_1174_, v___x_1175_);
lean_dec(v___x_1175_);
lean_dec(v___x_1174_);
v___x_1177_ = lean_unsigned_to_nat(1u);
v___x_1178_ = lean_nat_add(v___x_1176_, v___x_1177_);
lean_dec(v___x_1176_);
v___x_1179_ = l_Lean_Grind_CommRing_Mon_mul_go(v___x_1178_, v_m_u2081_1172_, v_m_u2082_1173_);
lean_dec(v___x_1178_);
return v___x_1179_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_mul__nc(lean_object* v_m_u2081_1180_, lean_object* v_m_u2082_1181_){
_start:
{
if (lean_obj_tag(v_m_u2081_1180_) == 0)
{
return v_m_u2082_1181_;
}
else
{
lean_object* v_m_1182_; 
v_m_1182_ = lean_ctor_get(v_m_u2081_1180_, 1);
if (lean_obj_tag(v_m_1182_) == 0)
{
lean_object* v_p_1183_; lean_object* v___x_1184_; 
v_p_1183_ = lean_ctor_get(v_m_u2081_1180_, 0);
lean_inc_ref(v_p_1183_);
lean_dec_ref_known(v_m_u2081_1180_, 2);
v___x_1184_ = l_Lean_Grind_CommRing_Mon_mulPow__nc(v_p_1183_, v_m_u2082_1181_);
return v___x_1184_;
}
else
{
lean_object* v_p_1185_; lean_object* v___x_1187_; uint8_t v_isShared_1188_; uint8_t v_isSharedCheck_1193_; 
lean_inc_ref(v_m_1182_);
v_p_1185_ = lean_ctor_get(v_m_u2081_1180_, 0);
v_isSharedCheck_1193_ = !lean_is_exclusive(v_m_u2081_1180_);
if (v_isSharedCheck_1193_ == 0)
{
lean_object* v_unused_1194_; 
v_unused_1194_ = lean_ctor_get(v_m_u2081_1180_, 1);
lean_dec(v_unused_1194_);
v___x_1187_ = v_m_u2081_1180_;
v_isShared_1188_ = v_isSharedCheck_1193_;
goto v_resetjp_1186_;
}
else
{
lean_inc(v_p_1185_);
lean_dec(v_m_u2081_1180_);
v___x_1187_ = lean_box(0);
v_isShared_1188_ = v_isSharedCheck_1193_;
goto v_resetjp_1186_;
}
v_resetjp_1186_:
{
lean_object* v___x_1189_; lean_object* v___x_1191_; 
v___x_1189_ = l_Lean_Grind_CommRing_Mon_mul__nc(v_m_1182_, v_m_u2082_1181_);
if (v_isShared_1188_ == 0)
{
lean_ctor_set(v___x_1187_, 1, v___x_1189_);
v___x_1191_ = v___x_1187_;
goto v_reusejp_1190_;
}
else
{
lean_object* v_reuseFailAlloc_1192_; 
v_reuseFailAlloc_1192_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1192_, 0, v_p_1185_);
lean_ctor_set(v_reuseFailAlloc_1192_, 1, v___x_1189_);
v___x_1191_ = v_reuseFailAlloc_1192_;
goto v_reusejp_1190_;
}
v_reusejp_1190_:
{
return v___x_1191_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_degree(lean_object* v_x_1195_){
_start:
{
if (lean_obj_tag(v_x_1195_) == 0)
{
lean_object* v___x_1196_; 
v___x_1196_ = lean_unsigned_to_nat(0u);
return v___x_1196_;
}
else
{
lean_object* v_p_1197_; lean_object* v_m_1198_; lean_object* v_k_1199_; lean_object* v___x_1200_; lean_object* v___x_1201_; 
v_p_1197_ = lean_ctor_get(v_x_1195_, 0);
v_m_1198_ = lean_ctor_get(v_x_1195_, 1);
v_k_1199_ = lean_ctor_get(v_p_1197_, 1);
v___x_1200_ = l_Lean_Grind_CommRing_Mon_degree(v_m_1198_);
v___x_1201_ = lean_nat_add(v_k_1199_, v___x_1200_);
lean_dec(v___x_1200_);
return v___x_1201_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_degree___boxed(lean_object* v_x_1202_){
_start:
{
lean_object* v_res_1203_; 
v_res_1203_ = l_Lean_Grind_CommRing_Mon_degree(v_x_1202_);
lean_dec(v_x_1202_);
return v_res_1203_;
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Var_revlex(lean_object* v_x_1204_, lean_object* v_y_1205_){
_start:
{
uint8_t v___x_1206_; 
v___x_1206_ = l_Nat_blt(v_x_1204_, v_y_1205_);
if (v___x_1206_ == 0)
{
uint8_t v___x_1207_; 
v___x_1207_ = l_Nat_blt(v_y_1205_, v_x_1204_);
if (v___x_1207_ == 0)
{
uint8_t v___x_1208_; 
v___x_1208_ = 1;
return v___x_1208_;
}
else
{
uint8_t v___x_1209_; 
v___x_1209_ = 0;
return v___x_1209_;
}
}
else
{
uint8_t v___x_1210_; 
v___x_1210_ = 2;
return v___x_1210_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Var_revlex___boxed(lean_object* v_x_1211_, lean_object* v_y_1212_){
_start:
{
uint8_t v_res_1213_; lean_object* v_r_1214_; 
v_res_1213_ = l_Lean_Grind_CommRing_Var_revlex(v_x_1211_, v_y_1212_);
lean_dec(v_y_1212_);
lean_dec(v_x_1211_);
v_r_1214_ = lean_box(v_res_1213_);
return v_r_1214_;
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_powerRevlex(lean_object* v_k_u2081_1215_, lean_object* v_k_u2082_1216_){
_start:
{
uint8_t v___x_1217_; 
v___x_1217_ = l_Nat_blt(v_k_u2081_1215_, v_k_u2082_1216_);
if (v___x_1217_ == 0)
{
uint8_t v___x_1218_; 
v___x_1218_ = l_Nat_blt(v_k_u2082_1216_, v_k_u2081_1215_);
if (v___x_1218_ == 0)
{
uint8_t v___x_1219_; 
v___x_1219_ = 1;
return v___x_1219_;
}
else
{
uint8_t v___x_1220_; 
v___x_1220_ = 0;
return v___x_1220_;
}
}
else
{
uint8_t v___x_1221_; 
v___x_1221_ = 2;
return v___x_1221_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_powerRevlex___boxed(lean_object* v_k_u2081_1222_, lean_object* v_k_u2082_1223_){
_start:
{
uint8_t v_res_1224_; lean_object* v_r_1225_; 
v_res_1224_ = l_Lean_Grind_CommRing_powerRevlex(v_k_u2081_1222_, v_k_u2082_1223_);
lean_dec(v_k_u2082_1223_);
lean_dec(v_k_u2081_1222_);
v_r_1225_ = lean_box(v_res_1224_);
return v_r_1225_;
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Power_revlex(lean_object* v_p_u2081_1226_, lean_object* v_p_u2082_1227_){
_start:
{
lean_object* v_x_1228_; lean_object* v_k_1229_; lean_object* v_x_1230_; lean_object* v_k_1231_; uint8_t v___x_1232_; 
v_x_1228_ = lean_ctor_get(v_p_u2081_1226_, 0);
v_k_1229_ = lean_ctor_get(v_p_u2081_1226_, 1);
v_x_1230_ = lean_ctor_get(v_p_u2082_1227_, 0);
v_k_1231_ = lean_ctor_get(v_p_u2082_1227_, 1);
v___x_1232_ = l_Lean_Grind_CommRing_Var_revlex(v_x_1228_, v_x_1230_);
if (v___x_1232_ == 1)
{
uint8_t v___x_1233_; 
v___x_1233_ = l_Lean_Grind_CommRing_powerRevlex(v_k_1229_, v_k_1231_);
return v___x_1233_;
}
else
{
return v___x_1232_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Power_revlex___boxed(lean_object* v_p_u2081_1234_, lean_object* v_p_u2082_1235_){
_start:
{
uint8_t v_res_1236_; lean_object* v_r_1237_; 
v_res_1236_ = l_Lean_Grind_CommRing_Power_revlex(v_p_u2081_1234_, v_p_u2082_1235_);
lean_dec_ref(v_p_u2082_1235_);
lean_dec_ref(v_p_u2081_1234_);
v_r_1237_ = lean_box(v_res_1236_);
return v_r_1237_;
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Mon_revlexWF(lean_object* v_m_u2081_1238_, lean_object* v_m_u2082_1239_){
_start:
{
if (lean_obj_tag(v_m_u2081_1238_) == 0)
{
if (lean_obj_tag(v_m_u2082_1239_) == 0)
{
uint8_t v___x_1240_; 
v___x_1240_ = 1;
return v___x_1240_;
}
else
{
uint8_t v___x_1241_; 
v___x_1241_ = 2;
return v___x_1241_;
}
}
else
{
if (lean_obj_tag(v_m_u2082_1239_) == 0)
{
uint8_t v___x_1242_; 
v___x_1242_ = 0;
return v___x_1242_;
}
else
{
lean_object* v_p_1243_; lean_object* v_p_1244_; lean_object* v_m_1245_; lean_object* v_m_1246_; lean_object* v_x_1247_; lean_object* v_k_1248_; lean_object* v_x_1249_; lean_object* v_k_1250_; uint8_t v___x_1251_; 
v_p_1243_ = lean_ctor_get(v_m_u2081_1238_, 0);
v_p_1244_ = lean_ctor_get(v_m_u2082_1239_, 0);
v_m_1245_ = lean_ctor_get(v_m_u2081_1238_, 1);
v_m_1246_ = lean_ctor_get(v_m_u2082_1239_, 1);
v_x_1247_ = lean_ctor_get(v_p_1243_, 0);
v_k_1248_ = lean_ctor_get(v_p_1243_, 1);
v_x_1249_ = lean_ctor_get(v_p_1244_, 0);
v_k_1250_ = lean_ctor_get(v_p_1244_, 1);
v___x_1251_ = lean_nat_dec_eq(v_x_1247_, v_x_1249_);
if (v___x_1251_ == 0)
{
uint8_t v___x_1252_; 
v___x_1252_ = l_Nat_blt(v_x_1247_, v_x_1249_);
if (v___x_1252_ == 0)
{
uint8_t v___x_1253_; 
v___x_1253_ = l_Lean_Grind_CommRing_Mon_revlexWF(v_m_u2081_1238_, v_m_1246_);
if (v___x_1253_ == 1)
{
uint8_t v___x_1254_; 
v___x_1254_ = 2;
return v___x_1254_;
}
else
{
return v___x_1253_;
}
}
else
{
uint8_t v___x_1255_; 
v___x_1255_ = l_Lean_Grind_CommRing_Mon_revlexWF(v_m_1245_, v_m_u2082_1239_);
if (v___x_1255_ == 1)
{
uint8_t v___x_1256_; 
v___x_1256_ = 0;
return v___x_1256_;
}
else
{
return v___x_1255_;
}
}
}
else
{
uint8_t v___x_1257_; 
v___x_1257_ = l_Lean_Grind_CommRing_Mon_revlexWF(v_m_1245_, v_m_1246_);
if (v___x_1257_ == 1)
{
uint8_t v___x_1258_; 
v___x_1258_ = l_Lean_Grind_CommRing_powerRevlex(v_k_1248_, v_k_1250_);
return v___x_1258_;
}
else
{
return v___x_1257_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_revlexWF___boxed(lean_object* v_m_u2081_1259_, lean_object* v_m_u2082_1260_){
_start:
{
uint8_t v_res_1261_; lean_object* v_r_1262_; 
v_res_1261_ = l_Lean_Grind_CommRing_Mon_revlexWF(v_m_u2081_1259_, v_m_u2082_1260_);
lean_dec(v_m_u2082_1260_);
lean_dec(v_m_u2081_1259_);
v_r_1262_ = lean_box(v_res_1261_);
return v_r_1262_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Mon_revlexWF_match__1_splitter___redArg(lean_object* v_m_u2081_1263_, lean_object* v_m_u2082_1264_, lean_object* v_h__1_1265_, lean_object* v_h__2_1266_, lean_object* v_h__3_1267_, lean_object* v_h__4_1268_){
_start:
{
if (lean_obj_tag(v_m_u2081_1263_) == 0)
{
lean_dec(v_h__4_1268_);
lean_dec(v_h__3_1267_);
if (lean_obj_tag(v_m_u2082_1264_) == 0)
{
lean_object* v___x_1269_; lean_object* v___x_1270_; 
lean_dec(v_h__2_1266_);
v___x_1269_ = lean_box(0);
v___x_1270_ = lean_apply_1(v_h__1_1265_, v___x_1269_);
return v___x_1270_;
}
else
{
lean_object* v_p_1271_; lean_object* v_m_1272_; lean_object* v___x_1273_; 
lean_dec(v_h__1_1265_);
v_p_1271_ = lean_ctor_get(v_m_u2082_1264_, 0);
lean_inc_ref(v_p_1271_);
v_m_1272_ = lean_ctor_get(v_m_u2082_1264_, 1);
lean_inc(v_m_1272_);
lean_dec_ref_known(v_m_u2082_1264_, 2);
v___x_1273_ = lean_apply_2(v_h__2_1266_, v_p_1271_, v_m_1272_);
return v___x_1273_;
}
}
else
{
lean_dec(v_h__2_1266_);
lean_dec(v_h__1_1265_);
if (lean_obj_tag(v_m_u2082_1264_) == 0)
{
lean_object* v_p_1274_; lean_object* v_m_1275_; lean_object* v___x_1276_; 
lean_dec(v_h__4_1268_);
v_p_1274_ = lean_ctor_get(v_m_u2081_1263_, 0);
lean_inc_ref(v_p_1274_);
v_m_1275_ = lean_ctor_get(v_m_u2081_1263_, 1);
lean_inc(v_m_1275_);
lean_dec_ref_known(v_m_u2081_1263_, 2);
v___x_1276_ = lean_apply_2(v_h__3_1267_, v_p_1274_, v_m_1275_);
return v___x_1276_;
}
else
{
lean_object* v_p_1277_; lean_object* v_m_1278_; lean_object* v_p_1279_; lean_object* v_m_1280_; lean_object* v___x_1281_; 
lean_dec(v_h__3_1267_);
v_p_1277_ = lean_ctor_get(v_m_u2081_1263_, 0);
lean_inc_ref(v_p_1277_);
v_m_1278_ = lean_ctor_get(v_m_u2081_1263_, 1);
lean_inc(v_m_1278_);
lean_dec_ref_known(v_m_u2081_1263_, 2);
v_p_1279_ = lean_ctor_get(v_m_u2082_1264_, 0);
lean_inc_ref(v_p_1279_);
v_m_1280_ = lean_ctor_get(v_m_u2082_1264_, 1);
lean_inc(v_m_1280_);
lean_dec_ref_known(v_m_u2082_1264_, 2);
v___x_1281_ = lean_apply_4(v_h__4_1268_, v_p_1277_, v_m_1278_, v_p_1279_, v_m_1280_);
return v___x_1281_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Mon_revlexWF_match__1_splitter(lean_object* v_motive_1282_, lean_object* v_m_u2081_1283_, lean_object* v_m_u2082_1284_, lean_object* v_h__1_1285_, lean_object* v_h__2_1286_, lean_object* v_h__3_1287_, lean_object* v_h__4_1288_){
_start:
{
if (lean_obj_tag(v_m_u2081_1283_) == 0)
{
lean_dec(v_h__4_1288_);
lean_dec(v_h__3_1287_);
if (lean_obj_tag(v_m_u2082_1284_) == 0)
{
lean_object* v___x_1289_; lean_object* v___x_1290_; 
lean_dec(v_h__2_1286_);
v___x_1289_ = lean_box(0);
v___x_1290_ = lean_apply_1(v_h__1_1285_, v___x_1289_);
return v___x_1290_;
}
else
{
lean_object* v_p_1291_; lean_object* v_m_1292_; lean_object* v___x_1293_; 
lean_dec(v_h__1_1285_);
v_p_1291_ = lean_ctor_get(v_m_u2082_1284_, 0);
lean_inc_ref(v_p_1291_);
v_m_1292_ = lean_ctor_get(v_m_u2082_1284_, 1);
lean_inc(v_m_1292_);
lean_dec_ref_known(v_m_u2082_1284_, 2);
v___x_1293_ = lean_apply_2(v_h__2_1286_, v_p_1291_, v_m_1292_);
return v___x_1293_;
}
}
else
{
lean_dec(v_h__2_1286_);
lean_dec(v_h__1_1285_);
if (lean_obj_tag(v_m_u2082_1284_) == 0)
{
lean_object* v_p_1294_; lean_object* v_m_1295_; lean_object* v___x_1296_; 
lean_dec(v_h__4_1288_);
v_p_1294_ = lean_ctor_get(v_m_u2081_1283_, 0);
lean_inc_ref(v_p_1294_);
v_m_1295_ = lean_ctor_get(v_m_u2081_1283_, 1);
lean_inc(v_m_1295_);
lean_dec_ref_known(v_m_u2081_1283_, 2);
v___x_1296_ = lean_apply_2(v_h__3_1287_, v_p_1294_, v_m_1295_);
return v___x_1296_;
}
else
{
lean_object* v_p_1297_; lean_object* v_m_1298_; lean_object* v_p_1299_; lean_object* v_m_1300_; lean_object* v___x_1301_; 
lean_dec(v_h__3_1287_);
v_p_1297_ = lean_ctor_get(v_m_u2081_1283_, 0);
lean_inc_ref(v_p_1297_);
v_m_1298_ = lean_ctor_get(v_m_u2081_1283_, 1);
lean_inc(v_m_1298_);
lean_dec_ref_known(v_m_u2081_1283_, 2);
v_p_1299_ = lean_ctor_get(v_m_u2082_1284_, 0);
lean_inc_ref(v_p_1299_);
v_m_1300_ = lean_ctor_get(v_m_u2082_1284_, 1);
lean_inc(v_m_1300_);
lean_dec_ref_known(v_m_u2082_1284_, 2);
v___x_1301_ = lean_apply_4(v_h__4_1288_, v_p_1297_, v_m_1298_, v_p_1299_, v_m_1300_);
return v___x_1301_;
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Mon_revlexFuel(lean_object* v_fuel_1302_, lean_object* v_m_u2081_1303_, lean_object* v_m_u2082_1304_){
_start:
{
lean_object* v_zero_1305_; uint8_t v_isZero_1306_; 
v_zero_1305_ = lean_unsigned_to_nat(0u);
v_isZero_1306_ = lean_nat_dec_eq(v_fuel_1302_, v_zero_1305_);
if (v_isZero_1306_ == 1)
{
uint8_t v___x_1307_; 
v___x_1307_ = l_Lean_Grind_CommRing_Mon_revlexWF(v_m_u2081_1303_, v_m_u2082_1304_);
return v___x_1307_;
}
else
{
if (lean_obj_tag(v_m_u2081_1303_) == 0)
{
if (lean_obj_tag(v_m_u2082_1304_) == 0)
{
uint8_t v___x_1308_; 
v___x_1308_ = 1;
return v___x_1308_;
}
else
{
uint8_t v___x_1309_; 
v___x_1309_ = 2;
return v___x_1309_;
}
}
else
{
if (lean_obj_tag(v_m_u2082_1304_) == 0)
{
uint8_t v___x_1310_; 
v___x_1310_ = 0;
return v___x_1310_;
}
else
{
lean_object* v_p_1311_; lean_object* v_p_1312_; lean_object* v_m_1313_; lean_object* v_m_1314_; lean_object* v_x_1315_; lean_object* v_k_1316_; lean_object* v_x_1317_; lean_object* v_k_1318_; lean_object* v_one_1319_; lean_object* v_n_1320_; uint8_t v___x_1321_; 
v_p_1311_ = lean_ctor_get(v_m_u2081_1303_, 0);
v_p_1312_ = lean_ctor_get(v_m_u2082_1304_, 0);
v_m_1313_ = lean_ctor_get(v_m_u2081_1303_, 1);
v_m_1314_ = lean_ctor_get(v_m_u2082_1304_, 1);
v_x_1315_ = lean_ctor_get(v_p_1311_, 0);
v_k_1316_ = lean_ctor_get(v_p_1311_, 1);
v_x_1317_ = lean_ctor_get(v_p_1312_, 0);
v_k_1318_ = lean_ctor_get(v_p_1312_, 1);
v_one_1319_ = lean_unsigned_to_nat(1u);
v_n_1320_ = lean_nat_sub(v_fuel_1302_, v_one_1319_);
v___x_1321_ = lean_nat_dec_eq(v_x_1315_, v_x_1317_);
if (v___x_1321_ == 0)
{
uint8_t v___x_1322_; 
v___x_1322_ = l_Nat_blt(v_x_1315_, v_x_1317_);
if (v___x_1322_ == 0)
{
uint8_t v___x_1323_; 
v___x_1323_ = l_Lean_Grind_CommRing_Mon_revlexFuel(v_n_1320_, v_m_u2081_1303_, v_m_1314_);
lean_dec(v_n_1320_);
if (v___x_1323_ == 1)
{
uint8_t v___x_1324_; 
v___x_1324_ = 2;
return v___x_1324_;
}
else
{
return v___x_1323_;
}
}
else
{
uint8_t v___x_1325_; 
v___x_1325_ = l_Lean_Grind_CommRing_Mon_revlexFuel(v_n_1320_, v_m_1313_, v_m_u2082_1304_);
lean_dec(v_n_1320_);
if (v___x_1325_ == 1)
{
uint8_t v___x_1326_; 
v___x_1326_ = 0;
return v___x_1326_;
}
else
{
return v___x_1325_;
}
}
}
else
{
uint8_t v___x_1327_; 
v___x_1327_ = l_Lean_Grind_CommRing_Mon_revlexFuel(v_n_1320_, v_m_1313_, v_m_1314_);
lean_dec(v_n_1320_);
if (v___x_1327_ == 1)
{
uint8_t v___x_1328_; 
v___x_1328_ = l_Lean_Grind_CommRing_powerRevlex(v_k_1316_, v_k_1318_);
return v___x_1328_;
}
else
{
return v___x_1327_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_revlexFuel___boxed(lean_object* v_fuel_1329_, lean_object* v_m_u2081_1330_, lean_object* v_m_u2082_1331_){
_start:
{
uint8_t v_res_1332_; lean_object* v_r_1333_; 
v_res_1332_ = l_Lean_Grind_CommRing_Mon_revlexFuel(v_fuel_1329_, v_m_u2081_1330_, v_m_u2082_1331_);
lean_dec(v_m_u2082_1331_);
lean_dec(v_m_u2081_1330_);
lean_dec(v_fuel_1329_);
v_r_1333_ = lean_box(v_res_1332_);
return v_r_1333_;
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Mon_revlex(lean_object* v_m_u2081_1334_, lean_object* v_m_u2082_1335_){
_start:
{
lean_object* v___x_1336_; lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; uint8_t v___x_1341_; 
v___x_1336_ = l_Lean_Grind_CommRing_Mon_length(v_m_u2081_1334_);
v___x_1337_ = l_Lean_Grind_CommRing_Mon_length(v_m_u2082_1335_);
v___x_1338_ = lean_nat_add(v___x_1336_, v___x_1337_);
lean_dec(v___x_1337_);
lean_dec(v___x_1336_);
v___x_1339_ = lean_unsigned_to_nat(1u);
v___x_1340_ = lean_nat_add(v___x_1338_, v___x_1339_);
lean_dec(v___x_1338_);
v___x_1341_ = l_Lean_Grind_CommRing_Mon_revlexFuel(v___x_1340_, v_m_u2081_1334_, v_m_u2082_1335_);
lean_dec(v___x_1340_);
return v___x_1341_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_revlex___boxed(lean_object* v_m_u2081_1342_, lean_object* v_m_u2082_1343_){
_start:
{
uint8_t v_res_1344_; lean_object* v_r_1345_; 
v_res_1344_ = l_Lean_Grind_CommRing_Mon_revlex(v_m_u2081_1342_, v_m_u2082_1343_);
lean_dec(v_m_u2082_1343_);
lean_dec(v_m_u2081_1342_);
v_r_1345_ = lean_box(v_res_1344_);
return v_r_1345_;
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Mon_grevlex(lean_object* v_m_u2081_1346_, lean_object* v_m_u2082_1347_){
_start:
{
lean_object* v___x_1348_; lean_object* v___x_1349_; uint8_t v___x_1350_; 
v___x_1348_ = l_Lean_Grind_CommRing_Mon_degree(v_m_u2081_1346_);
v___x_1349_ = l_Lean_Grind_CommRing_Mon_degree(v_m_u2082_1347_);
v___x_1350_ = lean_nat_dec_lt(v___x_1348_, v___x_1349_);
if (v___x_1350_ == 0)
{
uint8_t v___x_1351_; 
v___x_1351_ = lean_nat_dec_eq(v___x_1348_, v___x_1349_);
lean_dec(v___x_1349_);
lean_dec(v___x_1348_);
if (v___x_1351_ == 0)
{
uint8_t v___x_1352_; 
v___x_1352_ = 2;
return v___x_1352_;
}
else
{
uint8_t v___x_1353_; 
v___x_1353_ = l_Lean_Grind_CommRing_Mon_revlex(v_m_u2081_1346_, v_m_u2082_1347_);
return v___x_1353_;
}
}
else
{
uint8_t v___x_1354_; 
lean_dec(v___x_1349_);
lean_dec(v___x_1348_);
v___x_1354_ = 0;
return v___x_1354_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_grevlex___boxed(lean_object* v_m_u2081_1355_, lean_object* v_m_u2082_1356_){
_start:
{
uint8_t v_res_1357_; lean_object* v_r_1358_; 
v_res_1357_ = l_Lean_Grind_CommRing_Mon_grevlex(v_m_u2081_1355_, v_m_u2082_1356_);
lean_dec(v_m_u2082_1356_);
lean_dec(v_m_u2081_1355_);
v_r_1358_ = lean_box(v_res_1357_);
return v_r_1358_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_ctorIdx___impl(lean_object* v_x_1359_){
_start:
{
lean_object* v___x_1360_; 
v___x_1360_ = lean_obj_tag_nat(v_x_1359_);
return v___x_1360_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_ctorIdx___impl___boxed(lean_object* v_x_1361_){
_start:
{
lean_object* v_res_1362_; 
v_res_1362_ = l_Lean_Grind_CommRing_Poly_ctorIdx___impl(v_x_1361_);
lean_dec_ref(v_x_1361_);
return v_res_1362_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_ctorElim___redArg(lean_object* v_t_1363_, lean_object* v_k_1364_){
_start:
{
if (lean_obj_tag(v_t_1363_) == 0)
{
lean_object* v_k_1365_; lean_object* v___x_1366_; 
v_k_1365_ = lean_ctor_get(v_t_1363_, 0);
lean_inc(v_k_1365_);
lean_dec_ref_known(v_t_1363_, 1);
v___x_1366_ = lean_apply_1(v_k_1364_, v_k_1365_);
return v___x_1366_;
}
else
{
lean_object* v_k_1367_; lean_object* v_v_1368_; lean_object* v_p_1369_; lean_object* v___x_1370_; 
v_k_1367_ = lean_ctor_get(v_t_1363_, 0);
lean_inc(v_k_1367_);
v_v_1368_ = lean_ctor_get(v_t_1363_, 1);
lean_inc(v_v_1368_);
v_p_1369_ = lean_ctor_get(v_t_1363_, 2);
lean_inc_ref(v_p_1369_);
lean_dec_ref_known(v_t_1363_, 3);
v___x_1370_ = lean_apply_3(v_k_1364_, v_k_1367_, v_v_1368_, v_p_1369_);
return v___x_1370_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_ctorElim(lean_object* v_motive_1371_, lean_object* v_ctorIdx_1372_, lean_object* v_t_1373_, lean_object* v_h_1374_, lean_object* v_k_1375_){
_start:
{
lean_object* v___x_1376_; 
v___x_1376_ = l_Lean_Grind_CommRing_Poly_ctorElim___redArg(v_t_1373_, v_k_1375_);
return v___x_1376_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_ctorElim___boxed(lean_object* v_motive_1377_, lean_object* v_ctorIdx_1378_, lean_object* v_t_1379_, lean_object* v_h_1380_, lean_object* v_k_1381_){
_start:
{
lean_object* v_res_1382_; 
v_res_1382_ = l_Lean_Grind_CommRing_Poly_ctorElim(v_motive_1377_, v_ctorIdx_1378_, v_t_1379_, v_h_1380_, v_k_1381_);
lean_dec(v_ctorIdx_1378_);
return v_res_1382_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_num_elim___redArg(lean_object* v_t_1383_, lean_object* v_num_1384_){
_start:
{
lean_object* v___x_1385_; 
v___x_1385_ = l_Lean_Grind_CommRing_Poly_ctorElim___redArg(v_t_1383_, v_num_1384_);
return v___x_1385_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_num_elim(lean_object* v_motive_1386_, lean_object* v_t_1387_, lean_object* v_h_1388_, lean_object* v_num_1389_){
_start:
{
lean_object* v___x_1390_; 
v___x_1390_ = l_Lean_Grind_CommRing_Poly_ctorElim___redArg(v_t_1387_, v_num_1389_);
return v___x_1390_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_add_elim___redArg(lean_object* v_t_1391_, lean_object* v_add_1392_){
_start:
{
lean_object* v___x_1393_; 
v___x_1393_ = l_Lean_Grind_CommRing_Poly_ctorElim___redArg(v_t_1391_, v_add_1392_);
return v___x_1393_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_add_elim(lean_object* v_motive_1394_, lean_object* v_t_1395_, lean_object* v_h_1396_, lean_object* v_add_1397_){
_start:
{
lean_object* v___x_1398_; 
v___x_1398_ = l_Lean_Grind_CommRing_Poly_ctorElim___redArg(v_t_1395_, v_add_1397_);
return v___x_1398_;
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_instBEqPoly_beq(lean_object* v_x_1399_, lean_object* v_x_1400_){
_start:
{
if (lean_obj_tag(v_x_1399_) == 0)
{
if (lean_obj_tag(v_x_1400_) == 0)
{
lean_object* v_k_1401_; lean_object* v_k_1402_; uint8_t v___x_1403_; 
v_k_1401_ = lean_ctor_get(v_x_1399_, 0);
v_k_1402_ = lean_ctor_get(v_x_1400_, 0);
v___x_1403_ = lean_int_dec_eq(v_k_1401_, v_k_1402_);
return v___x_1403_;
}
else
{
uint8_t v___x_1404_; 
v___x_1404_ = 0;
return v___x_1404_;
}
}
else
{
if (lean_obj_tag(v_x_1400_) == 0)
{
uint8_t v___x_1405_; 
v___x_1405_ = 0;
return v___x_1405_;
}
else
{
lean_object* v_k_1406_; lean_object* v_v_1407_; lean_object* v_p_1408_; lean_object* v_k_1409_; lean_object* v_v_1410_; lean_object* v_p_1411_; uint8_t v___x_1412_; 
v_k_1406_ = lean_ctor_get(v_x_1399_, 0);
v_v_1407_ = lean_ctor_get(v_x_1399_, 1);
v_p_1408_ = lean_ctor_get(v_x_1399_, 2);
v_k_1409_ = lean_ctor_get(v_x_1400_, 0);
v_v_1410_ = lean_ctor_get(v_x_1400_, 1);
v_p_1411_ = lean_ctor_get(v_x_1400_, 2);
v___x_1412_ = lean_int_dec_eq(v_k_1406_, v_k_1409_);
if (v___x_1412_ == 0)
{
return v___x_1412_;
}
else
{
uint8_t v___x_1413_; 
v___x_1413_ = l_Lean_Grind_CommRing_instBEqMon_beq(v_v_1407_, v_v_1410_);
if (v___x_1413_ == 0)
{
return v___x_1413_;
}
else
{
v_x_1399_ = v_p_1408_;
v_x_1400_ = v_p_1411_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instBEqPoly_beq___boxed(lean_object* v_x_1415_, lean_object* v_x_1416_){
_start:
{
uint8_t v_res_1417_; lean_object* v_r_1418_; 
v_res_1417_ = l_Lean_Grind_CommRing_instBEqPoly_beq(v_x_1415_, v_x_1416_);
lean_dec_ref(v_x_1416_);
lean_dec_ref(v_x_1415_);
v_r_1418_ = lean_box(v_res_1417_);
return v_r_1418_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_instBEqPoly_beq_match__1_splitter___redArg(lean_object* v_x_1421_, lean_object* v_x_1422_, lean_object* v_h__1_1423_, lean_object* v_h__2_1424_, lean_object* v_h__3_1425_){
_start:
{
if (lean_obj_tag(v_x_1421_) == 0)
{
lean_dec(v_h__2_1424_);
if (lean_obj_tag(v_x_1422_) == 0)
{
lean_object* v_k_1426_; lean_object* v_k_1427_; lean_object* v___x_1428_; 
lean_dec(v_h__3_1425_);
v_k_1426_ = lean_ctor_get(v_x_1421_, 0);
lean_inc(v_k_1426_);
lean_dec_ref_known(v_x_1421_, 1);
v_k_1427_ = lean_ctor_get(v_x_1422_, 0);
lean_inc(v_k_1427_);
lean_dec_ref_known(v_x_1422_, 1);
v___x_1428_ = lean_apply_2(v_h__1_1423_, v_k_1426_, v_k_1427_);
return v___x_1428_;
}
else
{
lean_object* v___x_1429_; 
lean_dec(v_h__1_1423_);
v___x_1429_ = lean_apply_4(v_h__3_1425_, v_x_1421_, v_x_1422_, lean_box(0), lean_box(0));
return v___x_1429_;
}
}
else
{
lean_dec(v_h__1_1423_);
if (lean_obj_tag(v_x_1422_) == 0)
{
lean_object* v___x_1430_; 
lean_dec(v_h__2_1424_);
v___x_1430_ = lean_apply_4(v_h__3_1425_, v_x_1421_, v_x_1422_, lean_box(0), lean_box(0));
return v___x_1430_;
}
else
{
lean_object* v_k_1431_; lean_object* v_v_1432_; lean_object* v_p_1433_; lean_object* v_k_1434_; lean_object* v_v_1435_; lean_object* v_p_1436_; lean_object* v___x_1437_; 
lean_dec(v_h__3_1425_);
v_k_1431_ = lean_ctor_get(v_x_1421_, 0);
lean_inc(v_k_1431_);
v_v_1432_ = lean_ctor_get(v_x_1421_, 1);
lean_inc(v_v_1432_);
v_p_1433_ = lean_ctor_get(v_x_1421_, 2);
lean_inc_ref(v_p_1433_);
lean_dec_ref_known(v_x_1421_, 3);
v_k_1434_ = lean_ctor_get(v_x_1422_, 0);
lean_inc(v_k_1434_);
v_v_1435_ = lean_ctor_get(v_x_1422_, 1);
lean_inc(v_v_1435_);
v_p_1436_ = lean_ctor_get(v_x_1422_, 2);
lean_inc_ref(v_p_1436_);
lean_dec_ref_known(v_x_1422_, 3);
v___x_1437_ = lean_apply_6(v_h__2_1424_, v_k_1431_, v_v_1432_, v_p_1433_, v_k_1434_, v_v_1435_, v_p_1436_);
return v___x_1437_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_instBEqPoly_beq_match__1_splitter(lean_object* v_motive_1438_, lean_object* v_x_1439_, lean_object* v_x_1440_, lean_object* v_h__1_1441_, lean_object* v_h__2_1442_, lean_object* v_h__3_1443_){
_start:
{
if (lean_obj_tag(v_x_1439_) == 0)
{
lean_dec(v_h__2_1442_);
if (lean_obj_tag(v_x_1440_) == 0)
{
lean_object* v_k_1444_; lean_object* v_k_1445_; lean_object* v___x_1446_; 
lean_dec(v_h__3_1443_);
v_k_1444_ = lean_ctor_get(v_x_1439_, 0);
lean_inc(v_k_1444_);
lean_dec_ref_known(v_x_1439_, 1);
v_k_1445_ = lean_ctor_get(v_x_1440_, 0);
lean_inc(v_k_1445_);
lean_dec_ref_known(v_x_1440_, 1);
v___x_1446_ = lean_apply_2(v_h__1_1441_, v_k_1444_, v_k_1445_);
return v___x_1446_;
}
else
{
lean_object* v___x_1447_; 
lean_dec(v_h__1_1441_);
v___x_1447_ = lean_apply_4(v_h__3_1443_, v_x_1439_, v_x_1440_, lean_box(0), lean_box(0));
return v___x_1447_;
}
}
else
{
lean_dec(v_h__1_1441_);
if (lean_obj_tag(v_x_1440_) == 0)
{
lean_object* v___x_1448_; 
lean_dec(v_h__2_1442_);
v___x_1448_ = lean_apply_4(v_h__3_1443_, v_x_1439_, v_x_1440_, lean_box(0), lean_box(0));
return v___x_1448_;
}
else
{
lean_object* v_k_1449_; lean_object* v_v_1450_; lean_object* v_p_1451_; lean_object* v_k_1452_; lean_object* v_v_1453_; lean_object* v_p_1454_; lean_object* v___x_1455_; 
lean_dec(v_h__3_1443_);
v_k_1449_ = lean_ctor_get(v_x_1439_, 0);
lean_inc(v_k_1449_);
v_v_1450_ = lean_ctor_get(v_x_1439_, 1);
lean_inc(v_v_1450_);
v_p_1451_ = lean_ctor_get(v_x_1439_, 2);
lean_inc_ref(v_p_1451_);
lean_dec_ref_known(v_x_1439_, 3);
v_k_1452_ = lean_ctor_get(v_x_1440_, 0);
lean_inc(v_k_1452_);
v_v_1453_ = lean_ctor_get(v_x_1440_, 1);
lean_inc(v_v_1453_);
v_p_1454_ = lean_ctor_get(v_x_1440_, 2);
lean_inc_ref(v_p_1454_);
lean_dec_ref_known(v_x_1440_, 3);
v___x_1455_ = lean_apply_6(v_h__2_1442_, v_k_1449_, v_v_1450_, v_p_1451_, v_k_1452_, v_v_1453_, v_p_1454_);
return v___x_1455_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instReprPoly_repr(lean_object* v_x_1468_, lean_object* v_prec_1469_){
_start:
{
lean_object* v___y_1471_; lean_object* v___y_1472_; lean_object* v___y_1473_; 
if (lean_obj_tag(v_x_1468_) == 0)
{
lean_object* v_k_1479_; lean_object* v___x_1481_; uint8_t v_isShared_1482_; uint8_t v_isSharedCheck_1502_; 
v_k_1479_ = lean_ctor_get(v_x_1468_, 0);
v_isSharedCheck_1502_ = !lean_is_exclusive(v_x_1468_);
if (v_isSharedCheck_1502_ == 0)
{
v___x_1481_ = v_x_1468_;
v_isShared_1482_ = v_isSharedCheck_1502_;
goto v_resetjp_1480_;
}
else
{
lean_inc(v_k_1479_);
lean_dec(v_x_1468_);
v___x_1481_ = lean_box(0);
v_isShared_1482_ = v_isSharedCheck_1502_;
goto v_resetjp_1480_;
}
v_resetjp_1480_:
{
lean_object* v___y_1484_; lean_object* v___x_1498_; uint8_t v___x_1499_; 
v___x_1498_ = lean_unsigned_to_nat(1024u);
v___x_1499_ = lean_nat_dec_le(v___x_1498_, v_prec_1469_);
if (v___x_1499_ == 0)
{
lean_object* v___x_1500_; 
v___x_1500_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__3, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__3_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__3);
v___y_1484_ = v___x_1500_;
goto v___jp_1483_;
}
else
{
lean_object* v___x_1501_; 
v___x_1501_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___y_1484_ = v___x_1501_;
goto v___jp_1483_;
}
v___jp_1483_:
{
lean_object* v___x_1485_; lean_object* v___x_1486_; uint8_t v___x_1487_; 
v___x_1485_ = ((lean_object*)(l_Lean_Grind_CommRing_instReprPoly_repr___closed__2));
v___x_1486_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_1487_ = lean_int_dec_lt(v_k_1479_, v___x_1486_);
if (v___x_1487_ == 0)
{
lean_object* v___x_1488_; lean_object* v___x_1490_; 
v___x_1488_ = l_Int_repr(v_k_1479_);
lean_dec(v_k_1479_);
if (v_isShared_1482_ == 0)
{
lean_ctor_set_tag(v___x_1481_, 3);
lean_ctor_set(v___x_1481_, 0, v___x_1488_);
v___x_1490_ = v___x_1481_;
goto v_reusejp_1489_;
}
else
{
lean_object* v_reuseFailAlloc_1491_; 
v_reuseFailAlloc_1491_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1491_, 0, v___x_1488_);
v___x_1490_ = v_reuseFailAlloc_1491_;
goto v_reusejp_1489_;
}
v_reusejp_1489_:
{
v___y_1471_ = v___x_1485_;
v___y_1472_ = v___y_1484_;
v___y_1473_ = v___x_1490_;
goto v___jp_1470_;
}
}
else
{
lean_object* v___x_1492_; lean_object* v___x_1493_; lean_object* v___x_1495_; 
v___x_1492_ = lean_unsigned_to_nat(1024u);
v___x_1493_ = l_Int_repr(v_k_1479_);
lean_dec(v_k_1479_);
if (v_isShared_1482_ == 0)
{
lean_ctor_set_tag(v___x_1481_, 3);
lean_ctor_set(v___x_1481_, 0, v___x_1493_);
v___x_1495_ = v___x_1481_;
goto v_reusejp_1494_;
}
else
{
lean_object* v_reuseFailAlloc_1497_; 
v_reuseFailAlloc_1497_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1497_, 0, v___x_1493_);
v___x_1495_ = v_reuseFailAlloc_1497_;
goto v_reusejp_1494_;
}
v_reusejp_1494_:
{
lean_object* v___x_1496_; 
v___x_1496_ = l_Repr_addAppParen(v___x_1495_, v___x_1492_);
v___y_1471_ = v___x_1485_;
v___y_1472_ = v___y_1484_;
v___y_1473_ = v___x_1496_;
goto v___jp_1470_;
}
}
}
}
}
else
{
lean_object* v_k_1503_; lean_object* v_v_1504_; lean_object* v_p_1505_; lean_object* v___x_1506_; lean_object* v___y_1508_; lean_object* v___y_1509_; lean_object* v___y_1510_; lean_object* v___y_1511_; lean_object* v___y_1524_; uint8_t v___x_1534_; 
v_k_1503_ = lean_ctor_get(v_x_1468_, 0);
lean_inc(v_k_1503_);
v_v_1504_ = lean_ctor_get(v_x_1468_, 1);
lean_inc(v_v_1504_);
v_p_1505_ = lean_ctor_get(v_x_1468_, 2);
lean_inc_ref(v_p_1505_);
lean_dec_ref_known(v_x_1468_, 3);
v___x_1506_ = lean_unsigned_to_nat(1024u);
v___x_1534_ = lean_nat_dec_le(v___x_1506_, v_prec_1469_);
if (v___x_1534_ == 0)
{
lean_object* v___x_1535_; 
v___x_1535_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__3, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__3_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__3);
v___y_1524_ = v___x_1535_;
goto v___jp_1523_;
}
else
{
lean_object* v___x_1536_; 
v___x_1536_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___y_1524_ = v___x_1536_;
goto v___jp_1523_;
}
v___jp_1507_:
{
lean_object* v___x_1512_; lean_object* v___x_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; lean_object* v___x_1516_; lean_object* v___x_1517_; lean_object* v___x_1518_; lean_object* v___x_1519_; uint8_t v___x_1520_; lean_object* v___x_1521_; lean_object* v___x_1522_; 
lean_inc(v___y_1508_);
v___x_1512_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1512_, 0, v___y_1508_);
lean_ctor_set(v___x_1512_, 1, v___y_1511_);
lean_inc_n(v___y_1510_, 2);
v___x_1513_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1513_, 0, v___x_1512_);
lean_ctor_set(v___x_1513_, 1, v___y_1510_);
v___x_1514_ = l_Lean_Grind_CommRing_instReprMon_repr(v_v_1504_, v___x_1506_);
v___x_1515_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1515_, 0, v___x_1513_);
lean_ctor_set(v___x_1515_, 1, v___x_1514_);
v___x_1516_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1516_, 0, v___x_1515_);
lean_ctor_set(v___x_1516_, 1, v___y_1510_);
v___x_1517_ = l_Lean_Grind_CommRing_instReprPoly_repr(v_p_1505_, v___x_1506_);
v___x_1518_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1518_, 0, v___x_1516_);
lean_ctor_set(v___x_1518_, 1, v___x_1517_);
lean_inc(v___y_1509_);
v___x_1519_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1519_, 0, v___y_1509_);
lean_ctor_set(v___x_1519_, 1, v___x_1518_);
v___x_1520_ = 0;
v___x_1521_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1521_, 0, v___x_1519_);
lean_ctor_set_uint8(v___x_1521_, sizeof(void*)*1, v___x_1520_);
v___x_1522_ = l_Repr_addAppParen(v___x_1521_, v_prec_1469_);
return v___x_1522_;
}
v___jp_1523_:
{
lean_object* v___x_1525_; lean_object* v___x_1526_; lean_object* v___x_1527_; uint8_t v___x_1528_; 
v___x_1525_ = lean_box(1);
v___x_1526_ = ((lean_object*)(l_Lean_Grind_CommRing_instReprPoly_repr___closed__5));
v___x_1527_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_1528_ = lean_int_dec_lt(v_k_1503_, v___x_1527_);
if (v___x_1528_ == 0)
{
lean_object* v___x_1529_; lean_object* v___x_1530_; 
v___x_1529_ = l_Int_repr(v_k_1503_);
lean_dec(v_k_1503_);
v___x_1530_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1530_, 0, v___x_1529_);
v___y_1508_ = v___x_1526_;
v___y_1509_ = v___y_1524_;
v___y_1510_ = v___x_1525_;
v___y_1511_ = v___x_1530_;
goto v___jp_1507_;
}
else
{
lean_object* v___x_1531_; lean_object* v___x_1532_; lean_object* v___x_1533_; 
v___x_1531_ = l_Int_repr(v_k_1503_);
lean_dec(v_k_1503_);
v___x_1532_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1532_, 0, v___x_1531_);
v___x_1533_ = l_Repr_addAppParen(v___x_1532_, v___x_1506_);
v___y_1508_ = v___x_1526_;
v___y_1509_ = v___y_1524_;
v___y_1510_ = v___x_1525_;
v___y_1511_ = v___x_1533_;
goto v___jp_1507_;
}
}
}
v___jp_1470_:
{
lean_object* v___x_1474_; lean_object* v___x_1475_; uint8_t v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; 
lean_inc(v___y_1471_);
v___x_1474_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1474_, 0, v___y_1471_);
lean_ctor_set(v___x_1474_, 1, v___y_1473_);
lean_inc(v___y_1472_);
v___x_1475_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1475_, 0, v___y_1472_);
lean_ctor_set(v___x_1475_, 1, v___x_1474_);
v___x_1476_ = 0;
v___x_1477_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1477_, 0, v___x_1475_);
lean_ctor_set_uint8(v___x_1477_, sizeof(void*)*1, v___x_1476_);
v___x_1478_ = l_Repr_addAppParen(v___x_1477_, v_prec_1469_);
return v___x_1478_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instReprPoly_repr___boxed(lean_object* v_x_1537_, lean_object* v_prec_1538_){
_start:
{
lean_object* v_res_1539_; 
v_res_1539_ = l_Lean_Grind_CommRing_instReprPoly_repr(v_x_1537_, v_prec_1538_);
lean_dec(v_prec_1538_);
return v_res_1539_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0(void){
_start:
{
lean_object* v___x_1542_; lean_object* v___x_1543_; 
v___x_1542_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_1543_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1543_, 0, v___x_1542_);
return v___x_1543_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_instInhabitedPoly_default(void){
_start:
{
lean_object* v___x_1544_; 
v___x_1544_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
return v___x_1544_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_instInhabitedPoly(void){
_start:
{
lean_object* v___x_1545_; 
v___x_1545_ = l_Lean_Grind_CommRing_instInhabitedPoly_default;
return v___x_1545_;
}
}
LEAN_EXPORT uint64_t l_Lean_Grind_CommRing_instHashablePoly_hash(lean_object* v_t_1546_){
_start:
{
if (lean_obj_tag(v_t_1546_) == 0)
{
lean_object* v_k_1547_; uint64_t v___x_1548_; lean_object* v_intZero_1549_; uint8_t v_isNeg_1550_; 
v_k_1547_ = lean_ctor_get(v_t_1546_, 0);
v___x_1548_ = 0ULL;
v_intZero_1549_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v_isNeg_1550_ = lean_int_dec_lt(v_k_1547_, v_intZero_1549_);
if (v_isNeg_1550_ == 0)
{
lean_object* v_a_1551_; lean_object* v___x_1552_; lean_object* v___x_1553_; uint64_t v___x_1554_; uint64_t v___x_1555_; 
v_a_1551_ = lean_nat_abs(v_k_1547_);
v___x_1552_ = lean_unsigned_to_nat(2u);
v___x_1553_ = lean_nat_mul(v___x_1552_, v_a_1551_);
lean_dec(v_a_1551_);
v___x_1554_ = lean_uint64_of_nat(v___x_1553_);
lean_dec(v___x_1553_);
v___x_1555_ = lean_uint64_mix_hash(v___x_1548_, v___x_1554_);
return v___x_1555_;
}
else
{
lean_object* v_abs_1556_; lean_object* v_one_1557_; lean_object* v_a_1558_; lean_object* v___x_1559_; lean_object* v___x_1560_; lean_object* v___x_1561_; uint64_t v___x_1562_; uint64_t v___x_1563_; 
v_abs_1556_ = lean_nat_abs(v_k_1547_);
v_one_1557_ = lean_unsigned_to_nat(1u);
v_a_1558_ = lean_nat_sub(v_abs_1556_, v_one_1557_);
lean_dec(v_abs_1556_);
v___x_1559_ = lean_unsigned_to_nat(2u);
v___x_1560_ = lean_nat_mul(v___x_1559_, v_a_1558_);
lean_dec(v_a_1558_);
v___x_1561_ = lean_nat_add(v___x_1560_, v_one_1557_);
lean_dec(v___x_1560_);
v___x_1562_ = lean_uint64_of_nat(v___x_1561_);
lean_dec(v___x_1561_);
v___x_1563_ = lean_uint64_mix_hash(v___x_1548_, v___x_1562_);
return v___x_1563_;
}
}
else
{
lean_object* v_k_1564_; lean_object* v_v_1565_; lean_object* v_p_1566_; uint64_t v___x_1567_; uint64_t v___y_1569_; lean_object* v_intZero_1575_; uint8_t v_isNeg_1576_; 
v_k_1564_ = lean_ctor_get(v_t_1546_, 0);
v_v_1565_ = lean_ctor_get(v_t_1546_, 1);
v_p_1566_ = lean_ctor_get(v_t_1546_, 2);
v___x_1567_ = 1ULL;
v_intZero_1575_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v_isNeg_1576_ = lean_int_dec_lt(v_k_1564_, v_intZero_1575_);
if (v_isNeg_1576_ == 0)
{
lean_object* v_a_1577_; lean_object* v___x_1578_; lean_object* v___x_1579_; uint64_t v___x_1580_; 
v_a_1577_ = lean_nat_abs(v_k_1564_);
v___x_1578_ = lean_unsigned_to_nat(2u);
v___x_1579_ = lean_nat_mul(v___x_1578_, v_a_1577_);
lean_dec(v_a_1577_);
v___x_1580_ = lean_uint64_of_nat(v___x_1579_);
lean_dec(v___x_1579_);
v___y_1569_ = v___x_1580_;
goto v___jp_1568_;
}
else
{
lean_object* v_abs_1581_; lean_object* v_one_1582_; lean_object* v_a_1583_; lean_object* v___x_1584_; lean_object* v___x_1585_; lean_object* v___x_1586_; uint64_t v___x_1587_; 
v_abs_1581_ = lean_nat_abs(v_k_1564_);
v_one_1582_ = lean_unsigned_to_nat(1u);
v_a_1583_ = lean_nat_sub(v_abs_1581_, v_one_1582_);
lean_dec(v_abs_1581_);
v___x_1584_ = lean_unsigned_to_nat(2u);
v___x_1585_ = lean_nat_mul(v___x_1584_, v_a_1583_);
lean_dec(v_a_1583_);
v___x_1586_ = lean_nat_add(v___x_1585_, v_one_1582_);
lean_dec(v___x_1585_);
v___x_1587_ = lean_uint64_of_nat(v___x_1586_);
lean_dec(v___x_1586_);
v___y_1569_ = v___x_1587_;
goto v___jp_1568_;
}
v___jp_1568_:
{
uint64_t v___x_1570_; uint64_t v___x_1571_; uint64_t v___x_1572_; uint64_t v___x_1573_; uint64_t v___x_1574_; 
v___x_1570_ = lean_uint64_mix_hash(v___x_1567_, v___y_1569_);
v___x_1571_ = l_Lean_Grind_CommRing_instHashableMon_hash(v_v_1565_);
v___x_1572_ = lean_uint64_mix_hash(v___x_1570_, v___x_1571_);
v___x_1573_ = l_Lean_Grind_CommRing_instHashablePoly_hash(v_p_1566_);
v___x_1574_ = lean_uint64_mix_hash(v___x_1572_, v___x_1573_);
return v___x_1574_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instHashablePoly_hash___boxed(lean_object* v_t_1588_){
_start:
{
uint64_t v_res_1589_; lean_object* v_r_1590_; 
v_res_1589_ = l_Lean_Grind_CommRing_instHashablePoly_hash(v_t_1588_);
lean_dec_ref(v_t_1588_);
v_r_1590_ = lean_box_uint64(v_res_1589_);
return v_r_1590_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote___redArg(lean_object* v_inst_1593_, lean_object* v_ctx_1594_, lean_object* v_p_1595_){
_start:
{
lean_object* v_toSemiring_1596_; lean_object* v_intCast_1597_; lean_object* v_toAdd_1598_; lean_object* v___x_1599_; 
v_toSemiring_1596_ = lean_ctor_get(v_inst_1593_, 0);
v_intCast_1597_ = lean_ctor_get(v_inst_1593_, 3);
v_toAdd_1598_ = lean_ctor_get(v_toSemiring_1596_, 0);
lean_inc(v_toAdd_1598_);
lean_inc_ref(v_inst_1593_);
v___x_1599_ = l_Lean_Grind_Ring_toIntModule___redArg(v_inst_1593_);
if (lean_obj_tag(v_p_1595_) == 0)
{
lean_object* v_k_1600_; lean_object* v___x_1601_; 
lean_inc(v_intCast_1597_);
lean_dec_ref(v___x_1599_);
lean_dec(v_toAdd_1598_);
lean_dec_ref(v_inst_1593_);
v_k_1600_ = lean_ctor_get(v_p_1595_, 0);
lean_inc(v_k_1600_);
lean_dec_ref_known(v_p_1595_, 1);
v___x_1601_ = lean_apply_1(v_intCast_1597_, v_k_1600_);
return v___x_1601_;
}
else
{
lean_object* v_zsmul_1602_; lean_object* v_k_1603_; lean_object* v_v_1604_; lean_object* v_p_1605_; lean_object* v___x_1606_; lean_object* v___x_1607_; lean_object* v___x_1608_; lean_object* v___x_1609_; 
v_zsmul_1602_ = lean_ctor_get(v___x_1599_, 2);
lean_inc(v_zsmul_1602_);
lean_dec_ref(v___x_1599_);
v_k_1603_ = lean_ctor_get(v_p_1595_, 0);
lean_inc(v_k_1603_);
v_v_1604_ = lean_ctor_get(v_p_1595_, 1);
lean_inc(v_v_1604_);
v_p_1605_ = lean_ctor_get(v_p_1595_, 2);
lean_inc_ref(v_p_1605_);
lean_dec_ref_known(v_p_1595_, 3);
lean_inc_ref(v_toSemiring_1596_);
v___x_1606_ = l_Lean_Grind_CommRing_Mon_denote___redArg(v_toSemiring_1596_, v_ctx_1594_, v_v_1604_);
v___x_1607_ = lean_apply_2(v_zsmul_1602_, v_k_1603_, v___x_1606_);
v___x_1608_ = l_Lean_Grind_CommRing_Poly_denote___redArg(v_inst_1593_, v_ctx_1594_, v_p_1605_);
v___x_1609_ = lean_apply_2(v_toAdd_1598_, v___x_1607_, v___x_1608_);
return v___x_1609_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote___redArg___boxed(lean_object* v_inst_1610_, lean_object* v_ctx_1611_, lean_object* v_p_1612_){
_start:
{
lean_object* v_res_1613_; 
v_res_1613_ = l_Lean_Grind_CommRing_Poly_denote___redArg(v_inst_1610_, v_ctx_1611_, v_p_1612_);
lean_dec_ref(v_ctx_1611_);
return v_res_1613_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote(lean_object* v_00_u03b1_1614_, lean_object* v_inst_1615_, lean_object* v_ctx_1616_, lean_object* v_p_1617_){
_start:
{
lean_object* v___x_1618_; 
v___x_1618_ = l_Lean_Grind_CommRing_Poly_denote___redArg(v_inst_1615_, v_ctx_1616_, v_p_1617_);
return v___x_1618_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote___boxed(lean_object* v_00_u03b1_1619_, lean_object* v_inst_1620_, lean_object* v_ctx_1621_, lean_object* v_p_1622_){
_start:
{
lean_object* v_res_1623_; 
v_res_1623_ = l_Lean_Grind_CommRing_Poly_denote(v_00_u03b1_1619_, v_inst_1620_, v_ctx_1621_, v_p_1622_);
lean_dec_ref(v_ctx_1621_);
return v_res_1623_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_denoteTerm___redArg(lean_object* v_inst_1624_, lean_object* v_ctx_1625_, lean_object* v_k_1626_, lean_object* v_m_1627_){
_start:
{
lean_object* v_toSemiring_1628_; lean_object* v___x_1629_; lean_object* v_zsmul_1630_; lean_object* v___x_1631_; lean_object* v___x_1632_; uint8_t v___x_1633_; 
v_toSemiring_1628_ = lean_ctor_get(v_inst_1624_, 0);
lean_inc_ref(v_toSemiring_1628_);
v___x_1629_ = l_Lean_Grind_Ring_toIntModule___redArg(v_inst_1624_);
v_zsmul_1630_ = lean_ctor_get(v___x_1629_, 2);
lean_inc(v_zsmul_1630_);
lean_dec_ref(v___x_1629_);
v___x_1631_ = lean_unsigned_to_nat(1u);
v___x_1632_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___x_1633_ = lean_int_dec_eq(v_k_1626_, v___x_1632_);
if (v___x_1633_ == 0)
{
if (lean_obj_tag(v_m_1627_) == 0)
{
lean_object* v_ofNat_1634_; lean_object* v___x_1635_; lean_object* v___x_1636_; 
v_ofNat_1634_ = lean_ctor_get(v_toSemiring_1628_, 3);
lean_inc(v_ofNat_1634_);
lean_dec_ref(v_toSemiring_1628_);
v___x_1635_ = lean_apply_1(v_ofNat_1634_, v___x_1631_);
v___x_1636_ = lean_apply_2(v_zsmul_1630_, v_k_1626_, v___x_1635_);
return v___x_1636_;
}
else
{
lean_object* v_p_1637_; lean_object* v_m_1638_; lean_object* v_ofNat_1639_; lean_object* v_npow_1640_; lean_object* v_x_1641_; lean_object* v_k_1642_; lean_object* v___x_1643_; uint8_t v___x_1644_; 
v_p_1637_ = lean_ctor_get(v_m_1627_, 0);
lean_inc_ref(v_p_1637_);
v_m_1638_ = lean_ctor_get(v_m_1627_, 1);
lean_inc(v_m_1638_);
lean_dec_ref_known(v_m_1627_, 2);
v_ofNat_1639_ = lean_ctor_get(v_toSemiring_1628_, 3);
v_npow_1640_ = lean_ctor_get(v_toSemiring_1628_, 5);
v_x_1641_ = lean_ctor_get(v_p_1637_, 0);
lean_inc(v_x_1641_);
v_k_1642_ = lean_ctor_get(v_p_1637_, 1);
lean_inc(v_k_1642_);
lean_dec_ref(v_p_1637_);
v___x_1643_ = lean_unsigned_to_nat(0u);
v___x_1644_ = lean_nat_dec_eq(v_k_1642_, v___x_1643_);
if (v___x_1644_ == 0)
{
uint8_t v___x_1645_; 
v___x_1645_ = lean_nat_dec_eq(v_k_1642_, v___x_1631_);
if (v___x_1645_ == 0)
{
lean_object* v___x_1646_; lean_object* v___x_1647_; lean_object* v___x_1648_; lean_object* v___x_1649_; 
v___x_1646_ = l_Lean_RArray_getImpl___redArg(v_ctx_1625_, v_x_1641_);
lean_dec(v_x_1641_);
lean_inc(v_npow_1640_);
v___x_1647_ = lean_apply_2(v_npow_1640_, v___x_1646_, v_k_1642_);
v___x_1648_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1628_, v_ctx_1625_, v_m_1638_, v___x_1647_);
v___x_1649_ = lean_apply_2(v_zsmul_1630_, v_k_1626_, v___x_1648_);
return v___x_1649_;
}
else
{
lean_object* v___x_1650_; lean_object* v___x_1651_; lean_object* v___x_1652_; 
lean_dec(v_k_1642_);
v___x_1650_ = l_Lean_RArray_getImpl___redArg(v_ctx_1625_, v_x_1641_);
lean_dec(v_x_1641_);
v___x_1651_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1628_, v_ctx_1625_, v_m_1638_, v___x_1650_);
v___x_1652_ = lean_apply_2(v_zsmul_1630_, v_k_1626_, v___x_1651_);
return v___x_1652_;
}
}
else
{
lean_object* v___x_1653_; lean_object* v___x_1654_; lean_object* v___x_1655_; 
lean_dec(v_k_1642_);
lean_dec(v_x_1641_);
lean_inc(v_ofNat_1639_);
v___x_1653_ = lean_apply_1(v_ofNat_1639_, v___x_1631_);
v___x_1654_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1628_, v_ctx_1625_, v_m_1638_, v___x_1653_);
v___x_1655_ = lean_apply_2(v_zsmul_1630_, v_k_1626_, v___x_1654_);
return v___x_1655_;
}
}
}
else
{
lean_dec(v_zsmul_1630_);
lean_dec(v_k_1626_);
if (lean_obj_tag(v_m_1627_) == 0)
{
lean_object* v_ofNat_1656_; lean_object* v___x_1657_; 
v_ofNat_1656_ = lean_ctor_get(v_toSemiring_1628_, 3);
lean_inc(v_ofNat_1656_);
lean_dec_ref(v_toSemiring_1628_);
v___x_1657_ = lean_apply_1(v_ofNat_1656_, v___x_1631_);
return v___x_1657_;
}
else
{
lean_object* v_p_1658_; lean_object* v_m_1659_; lean_object* v_ofNat_1660_; lean_object* v_npow_1661_; lean_object* v_x_1662_; lean_object* v_k_1663_; lean_object* v___x_1664_; uint8_t v___x_1665_; 
v_p_1658_ = lean_ctor_get(v_m_1627_, 0);
lean_inc_ref(v_p_1658_);
v_m_1659_ = lean_ctor_get(v_m_1627_, 1);
lean_inc(v_m_1659_);
lean_dec_ref_known(v_m_1627_, 2);
v_ofNat_1660_ = lean_ctor_get(v_toSemiring_1628_, 3);
v_npow_1661_ = lean_ctor_get(v_toSemiring_1628_, 5);
v_x_1662_ = lean_ctor_get(v_p_1658_, 0);
lean_inc(v_x_1662_);
v_k_1663_ = lean_ctor_get(v_p_1658_, 1);
lean_inc(v_k_1663_);
lean_dec_ref(v_p_1658_);
v___x_1664_ = lean_unsigned_to_nat(0u);
v___x_1665_ = lean_nat_dec_eq(v_k_1663_, v___x_1664_);
if (v___x_1665_ == 0)
{
uint8_t v___x_1666_; 
v___x_1666_ = lean_nat_dec_eq(v_k_1663_, v___x_1631_);
if (v___x_1666_ == 0)
{
lean_object* v___x_1667_; lean_object* v___x_1668_; lean_object* v___x_1669_; 
v___x_1667_ = l_Lean_RArray_getImpl___redArg(v_ctx_1625_, v_x_1662_);
lean_dec(v_x_1662_);
lean_inc(v_npow_1661_);
v___x_1668_ = lean_apply_2(v_npow_1661_, v___x_1667_, v_k_1663_);
v___x_1669_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1628_, v_ctx_1625_, v_m_1659_, v___x_1668_);
return v___x_1669_;
}
else
{
lean_object* v___x_1670_; lean_object* v___x_1671_; 
lean_dec(v_k_1663_);
v___x_1670_ = l_Lean_RArray_getImpl___redArg(v_ctx_1625_, v_x_1662_);
lean_dec(v_x_1662_);
v___x_1671_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1628_, v_ctx_1625_, v_m_1659_, v___x_1670_);
return v___x_1671_;
}
}
else
{
lean_object* v___x_1672_; lean_object* v___x_1673_; 
lean_dec(v_k_1663_);
lean_dec(v_x_1662_);
lean_inc(v_ofNat_1660_);
v___x_1672_ = lean_apply_1(v_ofNat_1660_, v___x_1631_);
v___x_1673_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1628_, v_ctx_1625_, v_m_1659_, v___x_1672_);
return v___x_1673_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_denoteTerm___redArg___boxed(lean_object* v_inst_1674_, lean_object* v_ctx_1675_, lean_object* v_k_1676_, lean_object* v_m_1677_){
_start:
{
lean_object* v_res_1678_; 
v_res_1678_ = l_Lean_Grind_CommRing_denoteTerm___redArg(v_inst_1674_, v_ctx_1675_, v_k_1676_, v_m_1677_);
lean_dec_ref(v_ctx_1675_);
return v_res_1678_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_denoteTerm(lean_object* v_00_u03b1_1679_, lean_object* v_inst_1680_, lean_object* v_ctx_1681_, lean_object* v_k_1682_, lean_object* v_m_1683_){
_start:
{
lean_object* v_toSemiring_1684_; lean_object* v___x_1685_; lean_object* v_zsmul_1686_; lean_object* v___x_1687_; lean_object* v___x_1688_; uint8_t v___x_1689_; 
v_toSemiring_1684_ = lean_ctor_get(v_inst_1680_, 0);
lean_inc_ref(v_toSemiring_1684_);
v___x_1685_ = l_Lean_Grind_Ring_toIntModule___redArg(v_inst_1680_);
v_zsmul_1686_ = lean_ctor_get(v___x_1685_, 2);
lean_inc(v_zsmul_1686_);
lean_dec_ref(v___x_1685_);
v___x_1687_ = lean_unsigned_to_nat(1u);
v___x_1688_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___x_1689_ = lean_int_dec_eq(v_k_1682_, v___x_1688_);
if (v___x_1689_ == 0)
{
if (lean_obj_tag(v_m_1683_) == 0)
{
lean_object* v_ofNat_1690_; lean_object* v___x_1691_; lean_object* v___x_1692_; 
v_ofNat_1690_ = lean_ctor_get(v_toSemiring_1684_, 3);
lean_inc(v_ofNat_1690_);
lean_dec_ref(v_toSemiring_1684_);
v___x_1691_ = lean_apply_1(v_ofNat_1690_, v___x_1687_);
v___x_1692_ = lean_apply_2(v_zsmul_1686_, v_k_1682_, v___x_1691_);
return v___x_1692_;
}
else
{
lean_object* v_p_1693_; lean_object* v_m_1694_; lean_object* v_ofNat_1695_; lean_object* v_npow_1696_; lean_object* v_x_1697_; lean_object* v_k_1698_; lean_object* v___x_1699_; uint8_t v___x_1700_; 
v_p_1693_ = lean_ctor_get(v_m_1683_, 0);
lean_inc_ref(v_p_1693_);
v_m_1694_ = lean_ctor_get(v_m_1683_, 1);
lean_inc(v_m_1694_);
lean_dec_ref_known(v_m_1683_, 2);
v_ofNat_1695_ = lean_ctor_get(v_toSemiring_1684_, 3);
v_npow_1696_ = lean_ctor_get(v_toSemiring_1684_, 5);
v_x_1697_ = lean_ctor_get(v_p_1693_, 0);
lean_inc(v_x_1697_);
v_k_1698_ = lean_ctor_get(v_p_1693_, 1);
lean_inc(v_k_1698_);
lean_dec_ref(v_p_1693_);
v___x_1699_ = lean_unsigned_to_nat(0u);
v___x_1700_ = lean_nat_dec_eq(v_k_1698_, v___x_1699_);
if (v___x_1700_ == 0)
{
uint8_t v___x_1701_; 
v___x_1701_ = lean_nat_dec_eq(v_k_1698_, v___x_1687_);
if (v___x_1701_ == 0)
{
lean_object* v___x_1702_; lean_object* v___x_1703_; lean_object* v___x_1704_; lean_object* v___x_1705_; 
v___x_1702_ = l_Lean_RArray_getImpl___redArg(v_ctx_1681_, v_x_1697_);
lean_dec(v_x_1697_);
lean_inc(v_npow_1696_);
v___x_1703_ = lean_apply_2(v_npow_1696_, v___x_1702_, v_k_1698_);
v___x_1704_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1684_, v_ctx_1681_, v_m_1694_, v___x_1703_);
v___x_1705_ = lean_apply_2(v_zsmul_1686_, v_k_1682_, v___x_1704_);
return v___x_1705_;
}
else
{
lean_object* v___x_1706_; lean_object* v___x_1707_; lean_object* v___x_1708_; 
lean_dec(v_k_1698_);
v___x_1706_ = l_Lean_RArray_getImpl___redArg(v_ctx_1681_, v_x_1697_);
lean_dec(v_x_1697_);
v___x_1707_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1684_, v_ctx_1681_, v_m_1694_, v___x_1706_);
v___x_1708_ = lean_apply_2(v_zsmul_1686_, v_k_1682_, v___x_1707_);
return v___x_1708_;
}
}
else
{
lean_object* v___x_1709_; lean_object* v___x_1710_; lean_object* v___x_1711_; 
lean_dec(v_k_1698_);
lean_dec(v_x_1697_);
lean_inc(v_ofNat_1695_);
v___x_1709_ = lean_apply_1(v_ofNat_1695_, v___x_1687_);
v___x_1710_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1684_, v_ctx_1681_, v_m_1694_, v___x_1709_);
v___x_1711_ = lean_apply_2(v_zsmul_1686_, v_k_1682_, v___x_1710_);
return v___x_1711_;
}
}
}
else
{
lean_dec(v_zsmul_1686_);
lean_dec(v_k_1682_);
if (lean_obj_tag(v_m_1683_) == 0)
{
lean_object* v_ofNat_1712_; lean_object* v___x_1713_; 
v_ofNat_1712_ = lean_ctor_get(v_toSemiring_1684_, 3);
lean_inc(v_ofNat_1712_);
lean_dec_ref(v_toSemiring_1684_);
v___x_1713_ = lean_apply_1(v_ofNat_1712_, v___x_1687_);
return v___x_1713_;
}
else
{
lean_object* v_p_1714_; lean_object* v_m_1715_; lean_object* v_ofNat_1716_; lean_object* v_npow_1717_; lean_object* v_x_1718_; lean_object* v_k_1719_; lean_object* v___x_1720_; uint8_t v___x_1721_; 
v_p_1714_ = lean_ctor_get(v_m_1683_, 0);
lean_inc_ref(v_p_1714_);
v_m_1715_ = lean_ctor_get(v_m_1683_, 1);
lean_inc(v_m_1715_);
lean_dec_ref_known(v_m_1683_, 2);
v_ofNat_1716_ = lean_ctor_get(v_toSemiring_1684_, 3);
v_npow_1717_ = lean_ctor_get(v_toSemiring_1684_, 5);
v_x_1718_ = lean_ctor_get(v_p_1714_, 0);
lean_inc(v_x_1718_);
v_k_1719_ = lean_ctor_get(v_p_1714_, 1);
lean_inc(v_k_1719_);
lean_dec_ref(v_p_1714_);
v___x_1720_ = lean_unsigned_to_nat(0u);
v___x_1721_ = lean_nat_dec_eq(v_k_1719_, v___x_1720_);
if (v___x_1721_ == 0)
{
uint8_t v___x_1722_; 
v___x_1722_ = lean_nat_dec_eq(v_k_1719_, v___x_1687_);
if (v___x_1722_ == 0)
{
lean_object* v___x_1723_; lean_object* v___x_1724_; lean_object* v___x_1725_; 
v___x_1723_ = l_Lean_RArray_getImpl___redArg(v_ctx_1681_, v_x_1718_);
lean_dec(v_x_1718_);
lean_inc(v_npow_1717_);
v___x_1724_ = lean_apply_2(v_npow_1717_, v___x_1723_, v_k_1719_);
v___x_1725_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1684_, v_ctx_1681_, v_m_1715_, v___x_1724_);
return v___x_1725_;
}
else
{
lean_object* v___x_1726_; lean_object* v___x_1727_; 
lean_dec(v_k_1719_);
v___x_1726_ = l_Lean_RArray_getImpl___redArg(v_ctx_1681_, v_x_1718_);
lean_dec(v_x_1718_);
v___x_1727_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1684_, v_ctx_1681_, v_m_1715_, v___x_1726_);
return v___x_1727_;
}
}
else
{
lean_object* v___x_1728_; lean_object* v___x_1729_; 
lean_dec(v_k_1719_);
lean_dec(v_x_1718_);
lean_inc(v_ofNat_1716_);
v___x_1728_ = lean_apply_1(v_ofNat_1716_, v___x_1687_);
v___x_1729_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1684_, v_ctx_1681_, v_m_1715_, v___x_1728_);
return v___x_1729_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_denoteTerm___boxed(lean_object* v_00_u03b1_1730_, lean_object* v_inst_1731_, lean_object* v_ctx_1732_, lean_object* v_k_1733_, lean_object* v_m_1734_){
_start:
{
lean_object* v_res_1735_; 
v_res_1735_ = l_Lean_Grind_CommRing_denoteTerm(v_00_u03b1_1730_, v_inst_1731_, v_ctx_1732_, v_k_1733_, v_m_1734_);
lean_dec_ref(v_ctx_1732_);
return v_res_1735_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(lean_object* v_inst_1736_, lean_object* v_ctx_1737_, lean_object* v_p_1738_, lean_object* v_acc_1739_){
_start:
{
if (lean_obj_tag(v_p_1738_) == 0)
{
lean_object* v_toSemiring_1740_; lean_object* v_intCast_1741_; lean_object* v_toAdd_1742_; lean_object* v_k_1743_; lean_object* v___x_1744_; uint8_t v___x_1745_; 
v_toSemiring_1740_ = lean_ctor_get(v_inst_1736_, 0);
lean_inc_ref(v_toSemiring_1740_);
v_intCast_1741_ = lean_ctor_get(v_inst_1736_, 3);
lean_inc(v_intCast_1741_);
lean_dec_ref(v_inst_1736_);
v_toAdd_1742_ = lean_ctor_get(v_toSemiring_1740_, 0);
lean_inc(v_toAdd_1742_);
lean_dec_ref(v_toSemiring_1740_);
v_k_1743_ = lean_ctor_get(v_p_1738_, 0);
lean_inc(v_k_1743_);
lean_dec_ref_known(v_p_1738_, 1);
v___x_1744_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_1745_ = lean_int_dec_eq(v_k_1743_, v___x_1744_);
if (v___x_1745_ == 0)
{
lean_object* v___x_1746_; lean_object* v___x_1747_; 
v___x_1746_ = lean_apply_1(v_intCast_1741_, v_k_1743_);
v___x_1747_ = lean_apply_2(v_toAdd_1742_, v_acc_1739_, v___x_1746_);
return v___x_1747_;
}
else
{
lean_dec(v_k_1743_);
lean_dec(v_toAdd_1742_);
lean_dec(v_intCast_1741_);
return v_acc_1739_;
}
}
else
{
lean_object* v_toSemiring_1748_; lean_object* v_toAdd_1749_; lean_object* v_ofNat_1750_; lean_object* v_npow_1751_; lean_object* v_k_1752_; lean_object* v_v_1753_; lean_object* v_p_1754_; lean_object* v___y_1756_; lean_object* v___x_1759_; lean_object* v_zsmul_1760_; lean_object* v___x_1761_; lean_object* v___x_1762_; uint8_t v___x_1763_; 
v_toSemiring_1748_ = lean_ctor_get(v_inst_1736_, 0);
v_toAdd_1749_ = lean_ctor_get(v_toSemiring_1748_, 0);
v_ofNat_1750_ = lean_ctor_get(v_toSemiring_1748_, 3);
v_npow_1751_ = lean_ctor_get(v_toSemiring_1748_, 5);
v_k_1752_ = lean_ctor_get(v_p_1738_, 0);
lean_inc(v_k_1752_);
v_v_1753_ = lean_ctor_get(v_p_1738_, 1);
lean_inc(v_v_1753_);
v_p_1754_ = lean_ctor_get(v_p_1738_, 2);
lean_inc_ref(v_p_1754_);
lean_dec_ref_known(v_p_1738_, 3);
lean_inc_ref(v_inst_1736_);
v___x_1759_ = l_Lean_Grind_Ring_toIntModule___redArg(v_inst_1736_);
v_zsmul_1760_ = lean_ctor_get(v___x_1759_, 2);
lean_inc(v_zsmul_1760_);
lean_dec_ref(v___x_1759_);
v___x_1761_ = lean_unsigned_to_nat(1u);
v___x_1762_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___x_1763_ = lean_int_dec_eq(v_k_1752_, v___x_1762_);
if (v___x_1763_ == 0)
{
if (lean_obj_tag(v_v_1753_) == 0)
{
lean_object* v___x_1764_; lean_object* v___x_1765_; 
lean_inc(v_ofNat_1750_);
v___x_1764_ = lean_apply_1(v_ofNat_1750_, v___x_1761_);
v___x_1765_ = lean_apply_2(v_zsmul_1760_, v_k_1752_, v___x_1764_);
v___y_1756_ = v___x_1765_;
goto v___jp_1755_;
}
else
{
lean_object* v_p_1766_; lean_object* v_m_1767_; lean_object* v_x_1768_; lean_object* v_k_1769_; lean_object* v___x_1770_; uint8_t v___x_1771_; 
v_p_1766_ = lean_ctor_get(v_v_1753_, 0);
lean_inc_ref(v_p_1766_);
v_m_1767_ = lean_ctor_get(v_v_1753_, 1);
lean_inc(v_m_1767_);
lean_dec_ref_known(v_v_1753_, 2);
v_x_1768_ = lean_ctor_get(v_p_1766_, 0);
lean_inc(v_x_1768_);
v_k_1769_ = lean_ctor_get(v_p_1766_, 1);
lean_inc(v_k_1769_);
lean_dec_ref(v_p_1766_);
v___x_1770_ = lean_unsigned_to_nat(0u);
v___x_1771_ = lean_nat_dec_eq(v_k_1769_, v___x_1770_);
if (v___x_1771_ == 0)
{
uint8_t v___x_1772_; 
v___x_1772_ = lean_nat_dec_eq(v_k_1769_, v___x_1761_);
if (v___x_1772_ == 0)
{
lean_object* v___x_1773_; lean_object* v___x_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; 
v___x_1773_ = l_Lean_RArray_getImpl___redArg(v_ctx_1737_, v_x_1768_);
lean_dec(v_x_1768_);
lean_inc(v_npow_1751_);
v___x_1774_ = lean_apply_2(v_npow_1751_, v___x_1773_, v_k_1769_);
lean_inc_ref(v_toSemiring_1748_);
v___x_1775_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1748_, v_ctx_1737_, v_m_1767_, v___x_1774_);
v___x_1776_ = lean_apply_2(v_zsmul_1760_, v_k_1752_, v___x_1775_);
v___y_1756_ = v___x_1776_;
goto v___jp_1755_;
}
else
{
lean_object* v___x_1777_; lean_object* v___x_1778_; lean_object* v___x_1779_; 
lean_dec(v_k_1769_);
v___x_1777_ = l_Lean_RArray_getImpl___redArg(v_ctx_1737_, v_x_1768_);
lean_dec(v_x_1768_);
lean_inc_ref(v_toSemiring_1748_);
v___x_1778_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1748_, v_ctx_1737_, v_m_1767_, v___x_1777_);
v___x_1779_ = lean_apply_2(v_zsmul_1760_, v_k_1752_, v___x_1778_);
v___y_1756_ = v___x_1779_;
goto v___jp_1755_;
}
}
else
{
lean_object* v___x_1780_; lean_object* v___x_1781_; lean_object* v___x_1782_; 
lean_dec(v_k_1769_);
lean_dec(v_x_1768_);
lean_inc(v_ofNat_1750_);
v___x_1780_ = lean_apply_1(v_ofNat_1750_, v___x_1761_);
lean_inc_ref(v_toSemiring_1748_);
v___x_1781_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1748_, v_ctx_1737_, v_m_1767_, v___x_1780_);
v___x_1782_ = lean_apply_2(v_zsmul_1760_, v_k_1752_, v___x_1781_);
v___y_1756_ = v___x_1782_;
goto v___jp_1755_;
}
}
}
else
{
lean_dec(v_zsmul_1760_);
lean_dec(v_k_1752_);
if (lean_obj_tag(v_v_1753_) == 0)
{
lean_object* v___x_1783_; 
lean_inc(v_ofNat_1750_);
v___x_1783_ = lean_apply_1(v_ofNat_1750_, v___x_1761_);
v___y_1756_ = v___x_1783_;
goto v___jp_1755_;
}
else
{
lean_object* v_p_1784_; lean_object* v_m_1785_; lean_object* v_x_1786_; lean_object* v_k_1787_; lean_object* v___x_1788_; uint8_t v___x_1789_; 
v_p_1784_ = lean_ctor_get(v_v_1753_, 0);
lean_inc_ref(v_p_1784_);
v_m_1785_ = lean_ctor_get(v_v_1753_, 1);
lean_inc(v_m_1785_);
lean_dec_ref_known(v_v_1753_, 2);
v_x_1786_ = lean_ctor_get(v_p_1784_, 0);
lean_inc(v_x_1786_);
v_k_1787_ = lean_ctor_get(v_p_1784_, 1);
lean_inc(v_k_1787_);
lean_dec_ref(v_p_1784_);
v___x_1788_ = lean_unsigned_to_nat(0u);
v___x_1789_ = lean_nat_dec_eq(v_k_1787_, v___x_1788_);
if (v___x_1789_ == 0)
{
uint8_t v___x_1790_; 
v___x_1790_ = lean_nat_dec_eq(v_k_1787_, v___x_1761_);
if (v___x_1790_ == 0)
{
lean_object* v___x_1791_; lean_object* v___x_1792_; lean_object* v___x_1793_; 
v___x_1791_ = l_Lean_RArray_getImpl___redArg(v_ctx_1737_, v_x_1786_);
lean_dec(v_x_1786_);
lean_inc(v_npow_1751_);
v___x_1792_ = lean_apply_2(v_npow_1751_, v___x_1791_, v_k_1787_);
lean_inc_ref(v_toSemiring_1748_);
v___x_1793_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1748_, v_ctx_1737_, v_m_1785_, v___x_1792_);
v___y_1756_ = v___x_1793_;
goto v___jp_1755_;
}
else
{
lean_object* v___x_1794_; lean_object* v___x_1795_; 
lean_dec(v_k_1787_);
v___x_1794_ = l_Lean_RArray_getImpl___redArg(v_ctx_1737_, v_x_1786_);
lean_dec(v_x_1786_);
lean_inc_ref(v_toSemiring_1748_);
v___x_1795_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1748_, v_ctx_1737_, v_m_1785_, v___x_1794_);
v___y_1756_ = v___x_1795_;
goto v___jp_1755_;
}
}
else
{
lean_object* v___x_1796_; lean_object* v___x_1797_; 
lean_dec(v_k_1787_);
lean_dec(v_x_1786_);
lean_inc(v_ofNat_1750_);
v___x_1796_ = lean_apply_1(v_ofNat_1750_, v___x_1761_);
lean_inc_ref(v_toSemiring_1748_);
v___x_1797_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1748_, v_ctx_1737_, v_m_1785_, v___x_1796_);
v___y_1756_ = v___x_1797_;
goto v___jp_1755_;
}
}
}
v___jp_1755_:
{
lean_object* v___x_1757_; 
lean_inc(v_toAdd_1749_);
v___x_1757_ = lean_apply_2(v_toAdd_1749_, v_acc_1739_, v___y_1756_);
v_p_1738_ = v_p_1754_;
v_acc_1739_ = v___x_1757_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg___boxed(lean_object* v_inst_1798_, lean_object* v_ctx_1799_, lean_object* v_p_1800_, lean_object* v_acc_1801_){
_start:
{
lean_object* v_res_1802_; 
v_res_1802_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1798_, v_ctx_1799_, v_p_1800_, v_acc_1801_);
lean_dec_ref(v_ctx_1799_);
return v_res_1802_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote_x27_go(lean_object* v_00_u03b1_1803_, lean_object* v_inst_1804_, lean_object* v_ctx_1805_, lean_object* v_p_1806_, lean_object* v_acc_1807_){
_start:
{
lean_object* v___x_1808_; 
v___x_1808_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1804_, v_ctx_1805_, v_p_1806_, v_acc_1807_);
return v___x_1808_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote_x27_go___boxed(lean_object* v_00_u03b1_1809_, lean_object* v_inst_1810_, lean_object* v_ctx_1811_, lean_object* v_p_1812_, lean_object* v_acc_1813_){
_start:
{
lean_object* v_res_1814_; 
v_res_1814_ = l_Lean_Grind_CommRing_Poly_denote_x27_go(v_00_u03b1_1809_, v_inst_1810_, v_ctx_1811_, v_p_1812_, v_acc_1813_);
lean_dec_ref(v_ctx_1811_);
return v_res_1814_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote_x27___redArg(lean_object* v_inst_1815_, lean_object* v_ctx_1816_, lean_object* v_p_1817_){
_start:
{
if (lean_obj_tag(v_p_1817_) == 0)
{
lean_object* v_intCast_1818_; lean_object* v_k_1819_; lean_object* v___x_1820_; 
v_intCast_1818_ = lean_ctor_get(v_inst_1815_, 3);
lean_inc(v_intCast_1818_);
lean_dec_ref(v_inst_1815_);
v_k_1819_ = lean_ctor_get(v_p_1817_, 0);
lean_inc(v_k_1819_);
lean_dec_ref_known(v_p_1817_, 1);
v___x_1820_ = lean_apply_1(v_intCast_1818_, v_k_1819_);
return v___x_1820_;
}
else
{
lean_object* v_toSemiring_1821_; lean_object* v_k_1822_; lean_object* v_v_1823_; lean_object* v_p_1824_; lean_object* v___x_1825_; lean_object* v_zsmul_1826_; lean_object* v___x_1827_; lean_object* v___x_1828_; uint8_t v___x_1829_; 
v_toSemiring_1821_ = lean_ctor_get(v_inst_1815_, 0);
v_k_1822_ = lean_ctor_get(v_p_1817_, 0);
lean_inc(v_k_1822_);
v_v_1823_ = lean_ctor_get(v_p_1817_, 1);
lean_inc(v_v_1823_);
v_p_1824_ = lean_ctor_get(v_p_1817_, 2);
lean_inc_ref(v_p_1824_);
lean_dec_ref_known(v_p_1817_, 3);
lean_inc_ref(v_inst_1815_);
v___x_1825_ = l_Lean_Grind_Ring_toIntModule___redArg(v_inst_1815_);
v_zsmul_1826_ = lean_ctor_get(v___x_1825_, 2);
lean_inc(v_zsmul_1826_);
lean_dec_ref(v___x_1825_);
v___x_1827_ = lean_unsigned_to_nat(1u);
v___x_1828_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___x_1829_ = lean_int_dec_eq(v_k_1822_, v___x_1828_);
if (v___x_1829_ == 0)
{
if (lean_obj_tag(v_v_1823_) == 0)
{
lean_object* v_ofNat_1830_; lean_object* v___x_1831_; lean_object* v___x_1832_; lean_object* v___x_1833_; 
v_ofNat_1830_ = lean_ctor_get(v_toSemiring_1821_, 3);
lean_inc(v_ofNat_1830_);
v___x_1831_ = lean_apply_1(v_ofNat_1830_, v___x_1827_);
v___x_1832_ = lean_apply_2(v_zsmul_1826_, v_k_1822_, v___x_1831_);
v___x_1833_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1815_, v_ctx_1816_, v_p_1824_, v___x_1832_);
return v___x_1833_;
}
else
{
lean_object* v_p_1834_; lean_object* v_m_1835_; lean_object* v_ofNat_1836_; lean_object* v_npow_1837_; lean_object* v_x_1838_; lean_object* v_k_1839_; lean_object* v___x_1840_; uint8_t v___x_1841_; 
v_p_1834_ = lean_ctor_get(v_v_1823_, 0);
lean_inc_ref(v_p_1834_);
v_m_1835_ = lean_ctor_get(v_v_1823_, 1);
lean_inc(v_m_1835_);
lean_dec_ref_known(v_v_1823_, 2);
v_ofNat_1836_ = lean_ctor_get(v_toSemiring_1821_, 3);
v_npow_1837_ = lean_ctor_get(v_toSemiring_1821_, 5);
v_x_1838_ = lean_ctor_get(v_p_1834_, 0);
lean_inc(v_x_1838_);
v_k_1839_ = lean_ctor_get(v_p_1834_, 1);
lean_inc(v_k_1839_);
lean_dec_ref(v_p_1834_);
v___x_1840_ = lean_unsigned_to_nat(0u);
v___x_1841_ = lean_nat_dec_eq(v_k_1839_, v___x_1840_);
if (v___x_1841_ == 0)
{
uint8_t v___x_1842_; 
v___x_1842_ = lean_nat_dec_eq(v_k_1839_, v___x_1827_);
if (v___x_1842_ == 0)
{
lean_object* v___x_1843_; lean_object* v___x_1844_; lean_object* v___x_1845_; lean_object* v___x_1846_; lean_object* v___x_1847_; 
v___x_1843_ = l_Lean_RArray_getImpl___redArg(v_ctx_1816_, v_x_1838_);
lean_dec(v_x_1838_);
lean_inc(v_npow_1837_);
v___x_1844_ = lean_apply_2(v_npow_1837_, v___x_1843_, v_k_1839_);
lean_inc_ref(v_toSemiring_1821_);
v___x_1845_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1821_, v_ctx_1816_, v_m_1835_, v___x_1844_);
v___x_1846_ = lean_apply_2(v_zsmul_1826_, v_k_1822_, v___x_1845_);
v___x_1847_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1815_, v_ctx_1816_, v_p_1824_, v___x_1846_);
return v___x_1847_;
}
else
{
lean_object* v___x_1848_; lean_object* v___x_1849_; lean_object* v___x_1850_; lean_object* v___x_1851_; 
lean_dec(v_k_1839_);
v___x_1848_ = l_Lean_RArray_getImpl___redArg(v_ctx_1816_, v_x_1838_);
lean_dec(v_x_1838_);
lean_inc_ref(v_toSemiring_1821_);
v___x_1849_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1821_, v_ctx_1816_, v_m_1835_, v___x_1848_);
v___x_1850_ = lean_apply_2(v_zsmul_1826_, v_k_1822_, v___x_1849_);
v___x_1851_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1815_, v_ctx_1816_, v_p_1824_, v___x_1850_);
return v___x_1851_;
}
}
else
{
lean_object* v___x_1852_; lean_object* v___x_1853_; lean_object* v___x_1854_; lean_object* v___x_1855_; 
lean_dec(v_k_1839_);
lean_dec(v_x_1838_);
lean_inc(v_ofNat_1836_);
v___x_1852_ = lean_apply_1(v_ofNat_1836_, v___x_1827_);
lean_inc_ref(v_toSemiring_1821_);
v___x_1853_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1821_, v_ctx_1816_, v_m_1835_, v___x_1852_);
v___x_1854_ = lean_apply_2(v_zsmul_1826_, v_k_1822_, v___x_1853_);
v___x_1855_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1815_, v_ctx_1816_, v_p_1824_, v___x_1854_);
return v___x_1855_;
}
}
}
else
{
lean_dec(v_zsmul_1826_);
lean_dec(v_k_1822_);
if (lean_obj_tag(v_v_1823_) == 0)
{
lean_object* v_ofNat_1856_; lean_object* v___x_1857_; lean_object* v___x_1858_; 
v_ofNat_1856_ = lean_ctor_get(v_toSemiring_1821_, 3);
lean_inc(v_ofNat_1856_);
v___x_1857_ = lean_apply_1(v_ofNat_1856_, v___x_1827_);
v___x_1858_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1815_, v_ctx_1816_, v_p_1824_, v___x_1857_);
return v___x_1858_;
}
else
{
lean_object* v_p_1859_; lean_object* v_m_1860_; lean_object* v_ofNat_1861_; lean_object* v_npow_1862_; lean_object* v_x_1863_; lean_object* v_k_1864_; lean_object* v___x_1865_; uint8_t v___x_1866_; 
v_p_1859_ = lean_ctor_get(v_v_1823_, 0);
lean_inc_ref(v_p_1859_);
v_m_1860_ = lean_ctor_get(v_v_1823_, 1);
lean_inc(v_m_1860_);
lean_dec_ref_known(v_v_1823_, 2);
v_ofNat_1861_ = lean_ctor_get(v_toSemiring_1821_, 3);
v_npow_1862_ = lean_ctor_get(v_toSemiring_1821_, 5);
v_x_1863_ = lean_ctor_get(v_p_1859_, 0);
lean_inc(v_x_1863_);
v_k_1864_ = lean_ctor_get(v_p_1859_, 1);
lean_inc(v_k_1864_);
lean_dec_ref(v_p_1859_);
v___x_1865_ = lean_unsigned_to_nat(0u);
v___x_1866_ = lean_nat_dec_eq(v_k_1864_, v___x_1865_);
if (v___x_1866_ == 0)
{
uint8_t v___x_1867_; 
v___x_1867_ = lean_nat_dec_eq(v_k_1864_, v___x_1827_);
if (v___x_1867_ == 0)
{
lean_object* v___x_1868_; lean_object* v___x_1869_; lean_object* v___x_1870_; lean_object* v___x_1871_; 
v___x_1868_ = l_Lean_RArray_getImpl___redArg(v_ctx_1816_, v_x_1863_);
lean_dec(v_x_1863_);
lean_inc(v_npow_1862_);
v___x_1869_ = lean_apply_2(v_npow_1862_, v___x_1868_, v_k_1864_);
lean_inc_ref(v_toSemiring_1821_);
v___x_1870_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1821_, v_ctx_1816_, v_m_1860_, v___x_1869_);
v___x_1871_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1815_, v_ctx_1816_, v_p_1824_, v___x_1870_);
return v___x_1871_;
}
else
{
lean_object* v___x_1872_; lean_object* v___x_1873_; lean_object* v___x_1874_; 
lean_dec(v_k_1864_);
v___x_1872_ = l_Lean_RArray_getImpl___redArg(v_ctx_1816_, v_x_1863_);
lean_dec(v_x_1863_);
lean_inc_ref(v_toSemiring_1821_);
v___x_1873_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1821_, v_ctx_1816_, v_m_1860_, v___x_1872_);
v___x_1874_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1815_, v_ctx_1816_, v_p_1824_, v___x_1873_);
return v___x_1874_;
}
}
else
{
lean_object* v___x_1875_; lean_object* v___x_1876_; lean_object* v___x_1877_; 
lean_dec(v_k_1864_);
lean_dec(v_x_1863_);
lean_inc(v_ofNat_1861_);
v___x_1875_ = lean_apply_1(v_ofNat_1861_, v___x_1827_);
lean_inc_ref(v_toSemiring_1821_);
v___x_1876_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1821_, v_ctx_1816_, v_m_1860_, v___x_1875_);
v___x_1877_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1815_, v_ctx_1816_, v_p_1824_, v___x_1876_);
return v___x_1877_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote_x27___redArg___boxed(lean_object* v_inst_1878_, lean_object* v_ctx_1879_, lean_object* v_p_1880_){
_start:
{
lean_object* v_res_1881_; 
v_res_1881_ = l_Lean_Grind_CommRing_Poly_denote_x27___redArg(v_inst_1878_, v_ctx_1879_, v_p_1880_);
lean_dec_ref(v_ctx_1879_);
return v_res_1881_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote_x27(lean_object* v_00_u03b1_1882_, lean_object* v_inst_1883_, lean_object* v_ctx_1884_, lean_object* v_p_1885_){
_start:
{
if (lean_obj_tag(v_p_1885_) == 0)
{
lean_object* v_intCast_1886_; lean_object* v_k_1887_; lean_object* v___x_1888_; 
v_intCast_1886_ = lean_ctor_get(v_inst_1883_, 3);
lean_inc(v_intCast_1886_);
lean_dec_ref(v_inst_1883_);
v_k_1887_ = lean_ctor_get(v_p_1885_, 0);
lean_inc(v_k_1887_);
lean_dec_ref_known(v_p_1885_, 1);
v___x_1888_ = lean_apply_1(v_intCast_1886_, v_k_1887_);
return v___x_1888_;
}
else
{
lean_object* v_toSemiring_1889_; lean_object* v_k_1890_; lean_object* v_v_1891_; lean_object* v_p_1892_; lean_object* v___x_1893_; lean_object* v_zsmul_1894_; lean_object* v___x_1895_; lean_object* v___x_1896_; uint8_t v___x_1897_; 
v_toSemiring_1889_ = lean_ctor_get(v_inst_1883_, 0);
v_k_1890_ = lean_ctor_get(v_p_1885_, 0);
lean_inc(v_k_1890_);
v_v_1891_ = lean_ctor_get(v_p_1885_, 1);
lean_inc(v_v_1891_);
v_p_1892_ = lean_ctor_get(v_p_1885_, 2);
lean_inc_ref(v_p_1892_);
lean_dec_ref_known(v_p_1885_, 3);
lean_inc_ref(v_inst_1883_);
v___x_1893_ = l_Lean_Grind_Ring_toIntModule___redArg(v_inst_1883_);
v_zsmul_1894_ = lean_ctor_get(v___x_1893_, 2);
lean_inc(v_zsmul_1894_);
lean_dec_ref(v___x_1893_);
v___x_1895_ = lean_unsigned_to_nat(1u);
v___x_1896_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___x_1897_ = lean_int_dec_eq(v_k_1890_, v___x_1896_);
if (v___x_1897_ == 0)
{
if (lean_obj_tag(v_v_1891_) == 0)
{
lean_object* v_ofNat_1898_; lean_object* v___x_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; 
v_ofNat_1898_ = lean_ctor_get(v_toSemiring_1889_, 3);
lean_inc(v_ofNat_1898_);
v___x_1899_ = lean_apply_1(v_ofNat_1898_, v___x_1895_);
v___x_1900_ = lean_apply_2(v_zsmul_1894_, v_k_1890_, v___x_1899_);
v___x_1901_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1883_, v_ctx_1884_, v_p_1892_, v___x_1900_);
return v___x_1901_;
}
else
{
lean_object* v_p_1902_; lean_object* v_m_1903_; lean_object* v_ofNat_1904_; lean_object* v_npow_1905_; lean_object* v_x_1906_; lean_object* v_k_1907_; lean_object* v___x_1908_; uint8_t v___x_1909_; 
v_p_1902_ = lean_ctor_get(v_v_1891_, 0);
lean_inc_ref(v_p_1902_);
v_m_1903_ = lean_ctor_get(v_v_1891_, 1);
lean_inc(v_m_1903_);
lean_dec_ref_known(v_v_1891_, 2);
v_ofNat_1904_ = lean_ctor_get(v_toSemiring_1889_, 3);
v_npow_1905_ = lean_ctor_get(v_toSemiring_1889_, 5);
v_x_1906_ = lean_ctor_get(v_p_1902_, 0);
lean_inc(v_x_1906_);
v_k_1907_ = lean_ctor_get(v_p_1902_, 1);
lean_inc(v_k_1907_);
lean_dec_ref(v_p_1902_);
v___x_1908_ = lean_unsigned_to_nat(0u);
v___x_1909_ = lean_nat_dec_eq(v_k_1907_, v___x_1908_);
if (v___x_1909_ == 0)
{
uint8_t v___x_1910_; 
v___x_1910_ = lean_nat_dec_eq(v_k_1907_, v___x_1895_);
if (v___x_1910_ == 0)
{
lean_object* v___x_1911_; lean_object* v___x_1912_; lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; 
v___x_1911_ = l_Lean_RArray_getImpl___redArg(v_ctx_1884_, v_x_1906_);
lean_dec(v_x_1906_);
lean_inc(v_npow_1905_);
v___x_1912_ = lean_apply_2(v_npow_1905_, v___x_1911_, v_k_1907_);
lean_inc_ref(v_toSemiring_1889_);
v___x_1913_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1889_, v_ctx_1884_, v_m_1903_, v___x_1912_);
v___x_1914_ = lean_apply_2(v_zsmul_1894_, v_k_1890_, v___x_1913_);
v___x_1915_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1883_, v_ctx_1884_, v_p_1892_, v___x_1914_);
return v___x_1915_;
}
else
{
lean_object* v___x_1916_; lean_object* v___x_1917_; lean_object* v___x_1918_; lean_object* v___x_1919_; 
lean_dec(v_k_1907_);
v___x_1916_ = l_Lean_RArray_getImpl___redArg(v_ctx_1884_, v_x_1906_);
lean_dec(v_x_1906_);
lean_inc_ref(v_toSemiring_1889_);
v___x_1917_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1889_, v_ctx_1884_, v_m_1903_, v___x_1916_);
v___x_1918_ = lean_apply_2(v_zsmul_1894_, v_k_1890_, v___x_1917_);
v___x_1919_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1883_, v_ctx_1884_, v_p_1892_, v___x_1918_);
return v___x_1919_;
}
}
else
{
lean_object* v___x_1920_; lean_object* v___x_1921_; lean_object* v___x_1922_; lean_object* v___x_1923_; 
lean_dec(v_k_1907_);
lean_dec(v_x_1906_);
lean_inc(v_ofNat_1904_);
v___x_1920_ = lean_apply_1(v_ofNat_1904_, v___x_1895_);
lean_inc_ref(v_toSemiring_1889_);
v___x_1921_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1889_, v_ctx_1884_, v_m_1903_, v___x_1920_);
v___x_1922_ = lean_apply_2(v_zsmul_1894_, v_k_1890_, v___x_1921_);
v___x_1923_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1883_, v_ctx_1884_, v_p_1892_, v___x_1922_);
return v___x_1923_;
}
}
}
else
{
lean_dec(v_zsmul_1894_);
lean_dec(v_k_1890_);
if (lean_obj_tag(v_v_1891_) == 0)
{
lean_object* v_ofNat_1924_; lean_object* v___x_1925_; lean_object* v___x_1926_; 
v_ofNat_1924_ = lean_ctor_get(v_toSemiring_1889_, 3);
lean_inc(v_ofNat_1924_);
v___x_1925_ = lean_apply_1(v_ofNat_1924_, v___x_1895_);
v___x_1926_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1883_, v_ctx_1884_, v_p_1892_, v___x_1925_);
return v___x_1926_;
}
else
{
lean_object* v_p_1927_; lean_object* v_m_1928_; lean_object* v_ofNat_1929_; lean_object* v_npow_1930_; lean_object* v_x_1931_; lean_object* v_k_1932_; lean_object* v___x_1933_; uint8_t v___x_1934_; 
v_p_1927_ = lean_ctor_get(v_v_1891_, 0);
lean_inc_ref(v_p_1927_);
v_m_1928_ = lean_ctor_get(v_v_1891_, 1);
lean_inc(v_m_1928_);
lean_dec_ref_known(v_v_1891_, 2);
v_ofNat_1929_ = lean_ctor_get(v_toSemiring_1889_, 3);
v_npow_1930_ = lean_ctor_get(v_toSemiring_1889_, 5);
v_x_1931_ = lean_ctor_get(v_p_1927_, 0);
lean_inc(v_x_1931_);
v_k_1932_ = lean_ctor_get(v_p_1927_, 1);
lean_inc(v_k_1932_);
lean_dec_ref(v_p_1927_);
v___x_1933_ = lean_unsigned_to_nat(0u);
v___x_1934_ = lean_nat_dec_eq(v_k_1932_, v___x_1933_);
if (v___x_1934_ == 0)
{
uint8_t v___x_1935_; 
v___x_1935_ = lean_nat_dec_eq(v_k_1932_, v___x_1895_);
if (v___x_1935_ == 0)
{
lean_object* v___x_1936_; lean_object* v___x_1937_; lean_object* v___x_1938_; lean_object* v___x_1939_; 
v___x_1936_ = l_Lean_RArray_getImpl___redArg(v_ctx_1884_, v_x_1931_);
lean_dec(v_x_1931_);
lean_inc(v_npow_1930_);
v___x_1937_ = lean_apply_2(v_npow_1930_, v___x_1936_, v_k_1932_);
lean_inc_ref(v_toSemiring_1889_);
v___x_1938_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1889_, v_ctx_1884_, v_m_1928_, v___x_1937_);
v___x_1939_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1883_, v_ctx_1884_, v_p_1892_, v___x_1938_);
return v___x_1939_;
}
else
{
lean_object* v___x_1940_; lean_object* v___x_1941_; lean_object* v___x_1942_; 
lean_dec(v_k_1932_);
v___x_1940_ = l_Lean_RArray_getImpl___redArg(v_ctx_1884_, v_x_1931_);
lean_dec(v_x_1931_);
lean_inc_ref(v_toSemiring_1889_);
v___x_1941_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1889_, v_ctx_1884_, v_m_1928_, v___x_1940_);
v___x_1942_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1883_, v_ctx_1884_, v_p_1892_, v___x_1941_);
return v___x_1942_;
}
}
else
{
lean_object* v___x_1943_; lean_object* v___x_1944_; lean_object* v___x_1945_; 
lean_dec(v_k_1932_);
lean_dec(v_x_1931_);
lean_inc(v_ofNat_1929_);
v___x_1943_ = lean_apply_1(v_ofNat_1929_, v___x_1895_);
lean_inc_ref(v_toSemiring_1889_);
v___x_1944_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1889_, v_ctx_1884_, v_m_1928_, v___x_1943_);
v___x_1945_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1883_, v_ctx_1884_, v_p_1892_, v___x_1944_);
return v___x_1945_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote_x27___boxed(lean_object* v_00_u03b1_1946_, lean_object* v_inst_1947_, lean_object* v_ctx_1948_, lean_object* v_p_1949_){
_start:
{
lean_object* v_res_1950_; 
v_res_1950_ = l_Lean_Grind_CommRing_Poly_denote_x27(v_00_u03b1_1946_, v_inst_1947_, v_ctx_1948_, v_p_1949_);
lean_dec_ref(v_ctx_1948_);
return v_res_1950_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_ofMon(lean_object* v_m_1951_){
_start:
{
lean_object* v___x_1952_; lean_object* v___x_1953_; lean_object* v___x_1954_; 
v___x_1952_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___x_1953_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
v___x_1954_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1954_, 0, v___x_1952_);
lean_ctor_set(v___x_1954_, 1, v_m_1951_);
lean_ctor_set(v___x_1954_, 2, v___x_1953_);
return v___x_1954_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_ofVar(lean_object* v_x_1955_){
_start:
{
lean_object* v___x_1956_; lean_object* v___x_1957_; 
v___x_1956_ = l_Lean_Grind_CommRing_Mon_ofVar(v_x_1955_);
v___x_1957_ = l_Lean_Grind_CommRing_Poly_ofMon(v___x_1956_);
return v___x_1957_;
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Poly_isSorted(lean_object* v_x_1958_){
_start:
{
if (lean_obj_tag(v_x_1958_) == 0)
{
uint8_t v___x_1959_; 
v___x_1959_ = 1;
return v___x_1959_;
}
else
{
lean_object* v_p_1960_; 
v_p_1960_ = lean_ctor_get(v_x_1958_, 2);
if (lean_obj_tag(v_p_1960_) == 0)
{
uint8_t v___x_1961_; 
v___x_1961_ = 1;
return v___x_1961_;
}
else
{
lean_object* v_v_1962_; lean_object* v_v_1963_; uint8_t v___x_1964_; lean_object* v___x_1965_; lean_object* v___x_1966_; lean_object* v___x_1967_; uint8_t v___x_1968_; 
v_v_1962_ = lean_ctor_get(v_x_1958_, 1);
v_v_1963_ = lean_ctor_get(v_p_1960_, 1);
v___x_1964_ = l_Lean_Grind_CommRing_Mon_grevlex(v_v_1962_, v_v_1963_);
v___x_1965_ = lean_box(v___x_1964_);
v___x_1966_ = lean_obj_tag_nat(v___x_1965_);
lean_dec(v___x_1965_);
v___x_1967_ = lean_unsigned_to_nat(2u);
v___x_1968_ = lean_nat_dec_eq(v___x_1966_, v___x_1967_);
if (v___x_1968_ == 0)
{
return v___x_1968_;
}
else
{
v_x_1958_ = v_p_1960_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_isSorted___boxed(lean_object* v_x_1970_){
_start:
{
uint8_t v_res_1971_; lean_object* v_r_1972_; 
v_res_1971_ = l_Lean_Grind_CommRing_Poly_isSorted(v_x_1970_);
lean_dec_ref(v_x_1970_);
v_r_1972_ = lean_box(v_res_1971_);
return v_r_1972_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_addConst_go(lean_object* v_k_1973_, lean_object* v_a_1974_){
_start:
{
if (lean_obj_tag(v_a_1974_) == 0)
{
lean_object* v_k_1975_; lean_object* v___x_1977_; uint8_t v_isShared_1978_; uint8_t v_isSharedCheck_1983_; 
v_k_1975_ = lean_ctor_get(v_a_1974_, 0);
v_isSharedCheck_1983_ = !lean_is_exclusive(v_a_1974_);
if (v_isSharedCheck_1983_ == 0)
{
v___x_1977_ = v_a_1974_;
v_isShared_1978_ = v_isSharedCheck_1983_;
goto v_resetjp_1976_;
}
else
{
lean_inc(v_k_1975_);
lean_dec(v_a_1974_);
v___x_1977_ = lean_box(0);
v_isShared_1978_ = v_isSharedCheck_1983_;
goto v_resetjp_1976_;
}
v_resetjp_1976_:
{
lean_object* v___x_1979_; lean_object* v___x_1981_; 
v___x_1979_ = lean_int_add(v_k_1975_, v_k_1973_);
lean_dec(v_k_1975_);
if (v_isShared_1978_ == 0)
{
lean_ctor_set(v___x_1977_, 0, v___x_1979_);
v___x_1981_ = v___x_1977_;
goto v_reusejp_1980_;
}
else
{
lean_object* v_reuseFailAlloc_1982_; 
v_reuseFailAlloc_1982_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1982_, 0, v___x_1979_);
v___x_1981_ = v_reuseFailAlloc_1982_;
goto v_reusejp_1980_;
}
v_reusejp_1980_:
{
return v___x_1981_;
}
}
}
else
{
lean_object* v_k_1984_; lean_object* v_v_1985_; lean_object* v_p_1986_; lean_object* v___x_1988_; uint8_t v_isShared_1989_; uint8_t v_isSharedCheck_1994_; 
v_k_1984_ = lean_ctor_get(v_a_1974_, 0);
v_v_1985_ = lean_ctor_get(v_a_1974_, 1);
v_p_1986_ = lean_ctor_get(v_a_1974_, 2);
v_isSharedCheck_1994_ = !lean_is_exclusive(v_a_1974_);
if (v_isSharedCheck_1994_ == 0)
{
v___x_1988_ = v_a_1974_;
v_isShared_1989_ = v_isSharedCheck_1994_;
goto v_resetjp_1987_;
}
else
{
lean_inc(v_p_1986_);
lean_inc(v_v_1985_);
lean_inc(v_k_1984_);
lean_dec(v_a_1974_);
v___x_1988_ = lean_box(0);
v_isShared_1989_ = v_isSharedCheck_1994_;
goto v_resetjp_1987_;
}
v_resetjp_1987_:
{
lean_object* v___x_1990_; lean_object* v___x_1992_; 
v___x_1990_ = l_Lean_Grind_CommRing_Poly_addConst_go(v_k_1973_, v_p_1986_);
if (v_isShared_1989_ == 0)
{
lean_ctor_set(v___x_1988_, 2, v___x_1990_);
v___x_1992_ = v___x_1988_;
goto v_reusejp_1991_;
}
else
{
lean_object* v_reuseFailAlloc_1993_; 
v_reuseFailAlloc_1993_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1993_, 0, v_k_1984_);
lean_ctor_set(v_reuseFailAlloc_1993_, 1, v_v_1985_);
lean_ctor_set(v_reuseFailAlloc_1993_, 2, v___x_1990_);
v___x_1992_ = v_reuseFailAlloc_1993_;
goto v_reusejp_1991_;
}
v_reusejp_1991_:
{
return v___x_1992_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_addConst_go___boxed(lean_object* v_k_1995_, lean_object* v_a_1996_){
_start:
{
lean_object* v_res_1997_; 
v_res_1997_ = l_Lean_Grind_CommRing_Poly_addConst_go(v_k_1995_, v_a_1996_);
lean_dec(v_k_1995_);
return v_res_1997_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_addConst(lean_object* v_p_1998_, lean_object* v_k_1999_){
_start:
{
lean_object* v___x_2000_; uint8_t v___x_2001_; 
v___x_2000_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_2001_ = lean_int_dec_eq(v_k_1999_, v___x_2000_);
if (v___x_2001_ == 0)
{
lean_object* v___x_2002_; 
v___x_2002_ = l_Lean_Grind_CommRing_Poly_addConst_go(v_k_1999_, v_p_1998_);
return v___x_2002_;
}
else
{
return v_p_1998_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_addConst___boxed(lean_object* v_p_2003_, lean_object* v_k_2004_){
_start:
{
lean_object* v_res_2005_; 
v_res_2005_ = l_Lean_Grind_CommRing_Poly_addConst(v_p_2003_, v_k_2004_);
lean_dec(v_k_2004_);
return v_res_2005_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_insert_go(lean_object* v_k_2006_, lean_object* v_m_2007_, lean_object* v_a_2008_){
_start:
{
if (lean_obj_tag(v_a_2008_) == 0)
{
lean_object* v___x_2009_; 
v___x_2009_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2009_, 0, v_k_2006_);
lean_ctor_set(v___x_2009_, 1, v_m_2007_);
lean_ctor_set(v___x_2009_, 2, v_a_2008_);
return v___x_2009_;
}
else
{
lean_object* v_k_2010_; lean_object* v_v_2011_; lean_object* v_p_2012_; uint8_t v___x_2013_; 
v_k_2010_ = lean_ctor_get(v_a_2008_, 0);
v_v_2011_ = lean_ctor_get(v_a_2008_, 1);
v_p_2012_ = lean_ctor_get(v_a_2008_, 2);
v___x_2013_ = l_Lean_Grind_CommRing_Mon_grevlex(v_m_2007_, v_v_2011_);
switch(v___x_2013_)
{
case 0:
{
lean_object* v___x_2015_; uint8_t v_isShared_2016_; uint8_t v_isSharedCheck_2021_; 
lean_inc_ref(v_p_2012_);
lean_inc(v_v_2011_);
lean_inc(v_k_2010_);
v_isSharedCheck_2021_ = !lean_is_exclusive(v_a_2008_);
if (v_isSharedCheck_2021_ == 0)
{
lean_object* v_unused_2022_; lean_object* v_unused_2023_; lean_object* v_unused_2024_; 
v_unused_2022_ = lean_ctor_get(v_a_2008_, 2);
lean_dec(v_unused_2022_);
v_unused_2023_ = lean_ctor_get(v_a_2008_, 1);
lean_dec(v_unused_2023_);
v_unused_2024_ = lean_ctor_get(v_a_2008_, 0);
lean_dec(v_unused_2024_);
v___x_2015_ = v_a_2008_;
v_isShared_2016_ = v_isSharedCheck_2021_;
goto v_resetjp_2014_;
}
else
{
lean_dec(v_a_2008_);
v___x_2015_ = lean_box(0);
v_isShared_2016_ = v_isSharedCheck_2021_;
goto v_resetjp_2014_;
}
v_resetjp_2014_:
{
lean_object* v___x_2017_; lean_object* v___x_2019_; 
v___x_2017_ = l_Lean_Grind_CommRing_Poly_insert_go(v_k_2006_, v_m_2007_, v_p_2012_);
if (v_isShared_2016_ == 0)
{
lean_ctor_set(v___x_2015_, 2, v___x_2017_);
v___x_2019_ = v___x_2015_;
goto v_reusejp_2018_;
}
else
{
lean_object* v_reuseFailAlloc_2020_; 
v_reuseFailAlloc_2020_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2020_, 0, v_k_2010_);
lean_ctor_set(v_reuseFailAlloc_2020_, 1, v_v_2011_);
lean_ctor_set(v_reuseFailAlloc_2020_, 2, v___x_2017_);
v___x_2019_ = v_reuseFailAlloc_2020_;
goto v_reusejp_2018_;
}
v_reusejp_2018_:
{
return v___x_2019_;
}
}
}
case 1:
{
lean_object* v___x_2026_; uint8_t v_isShared_2027_; uint8_t v_isSharedCheck_2034_; 
lean_inc_ref(v_p_2012_);
lean_inc(v_k_2010_);
v_isSharedCheck_2034_ = !lean_is_exclusive(v_a_2008_);
if (v_isSharedCheck_2034_ == 0)
{
lean_object* v_unused_2035_; lean_object* v_unused_2036_; lean_object* v_unused_2037_; 
v_unused_2035_ = lean_ctor_get(v_a_2008_, 2);
lean_dec(v_unused_2035_);
v_unused_2036_ = lean_ctor_get(v_a_2008_, 1);
lean_dec(v_unused_2036_);
v_unused_2037_ = lean_ctor_get(v_a_2008_, 0);
lean_dec(v_unused_2037_);
v___x_2026_ = v_a_2008_;
v_isShared_2027_ = v_isSharedCheck_2034_;
goto v_resetjp_2025_;
}
else
{
lean_dec(v_a_2008_);
v___x_2026_ = lean_box(0);
v_isShared_2027_ = v_isSharedCheck_2034_;
goto v_resetjp_2025_;
}
v_resetjp_2025_:
{
lean_object* v_k_2028_; lean_object* v___x_2029_; uint8_t v___x_2030_; 
v_k_2028_ = lean_int_add(v_k_2006_, v_k_2010_);
lean_dec(v_k_2010_);
lean_dec(v_k_2006_);
v___x_2029_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_2030_ = lean_int_dec_eq(v_k_2028_, v___x_2029_);
if (v___x_2030_ == 0)
{
lean_object* v___x_2032_; 
if (v_isShared_2027_ == 0)
{
lean_ctor_set(v___x_2026_, 1, v_m_2007_);
lean_ctor_set(v___x_2026_, 0, v_k_2028_);
v___x_2032_ = v___x_2026_;
goto v_reusejp_2031_;
}
else
{
lean_object* v_reuseFailAlloc_2033_; 
v_reuseFailAlloc_2033_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2033_, 0, v_k_2028_);
lean_ctor_set(v_reuseFailAlloc_2033_, 1, v_m_2007_);
lean_ctor_set(v_reuseFailAlloc_2033_, 2, v_p_2012_);
v___x_2032_ = v_reuseFailAlloc_2033_;
goto v_reusejp_2031_;
}
v_reusejp_2031_:
{
return v___x_2032_;
}
}
else
{
lean_dec(v_k_2028_);
lean_del_object(v___x_2026_);
lean_dec(v_m_2007_);
return v_p_2012_;
}
}
}
default: 
{
lean_object* v___x_2038_; 
v___x_2038_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2038_, 0, v_k_2006_);
lean_ctor_set(v___x_2038_, 1, v_m_2007_);
lean_ctor_set(v___x_2038_, 2, v_a_2008_);
return v___x_2038_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_insert(lean_object* v_k_2039_, lean_object* v_m_2040_, lean_object* v_p_2041_){
_start:
{
lean_object* v___x_2042_; uint8_t v___x_2043_; 
v___x_2042_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_2043_ = lean_int_dec_eq(v_k_2039_, v___x_2042_);
if (v___x_2043_ == 0)
{
lean_object* v___x_2044_; uint8_t v___x_2045_; 
v___x_2044_ = lean_box(0);
v___x_2045_ = l_Lean_Grind_CommRing_instBEqMon_beq(v_m_2040_, v___x_2044_);
if (v___x_2045_ == 0)
{
lean_object* v___x_2046_; 
v___x_2046_ = l_Lean_Grind_CommRing_Poly_insert_go(v_k_2039_, v_m_2040_, v_p_2041_);
return v___x_2046_;
}
else
{
lean_object* v___x_2047_; 
lean_dec(v_m_2040_);
v___x_2047_ = l_Lean_Grind_CommRing_Poly_addConst(v_p_2041_, v_k_2039_);
lean_dec(v_k_2039_);
return v___x_2047_;
}
}
else
{
lean_dec(v_m_2040_);
lean_dec(v_k_2039_);
return v_p_2041_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_concat(lean_object* v_p_u2081_2048_, lean_object* v_p_u2082_2049_){
_start:
{
if (lean_obj_tag(v_p_u2081_2048_) == 0)
{
lean_object* v_k_2050_; lean_object* v___x_2051_; 
v_k_2050_ = lean_ctor_get(v_p_u2081_2048_, 0);
lean_inc(v_k_2050_);
lean_dec_ref_known(v_p_u2081_2048_, 1);
v___x_2051_ = l_Lean_Grind_CommRing_Poly_addConst(v_p_u2082_2049_, v_k_2050_);
lean_dec(v_k_2050_);
return v___x_2051_;
}
else
{
lean_object* v_k_2052_; lean_object* v_v_2053_; lean_object* v_p_2054_; lean_object* v___x_2056_; uint8_t v_isShared_2057_; uint8_t v_isSharedCheck_2062_; 
v_k_2052_ = lean_ctor_get(v_p_u2081_2048_, 0);
v_v_2053_ = lean_ctor_get(v_p_u2081_2048_, 1);
v_p_2054_ = lean_ctor_get(v_p_u2081_2048_, 2);
v_isSharedCheck_2062_ = !lean_is_exclusive(v_p_u2081_2048_);
if (v_isSharedCheck_2062_ == 0)
{
v___x_2056_ = v_p_u2081_2048_;
v_isShared_2057_ = v_isSharedCheck_2062_;
goto v_resetjp_2055_;
}
else
{
lean_inc(v_p_2054_);
lean_inc(v_v_2053_);
lean_inc(v_k_2052_);
lean_dec(v_p_u2081_2048_);
v___x_2056_ = lean_box(0);
v_isShared_2057_ = v_isSharedCheck_2062_;
goto v_resetjp_2055_;
}
v_resetjp_2055_:
{
lean_object* v___x_2058_; lean_object* v___x_2060_; 
v___x_2058_ = l_Lean_Grind_CommRing_Poly_concat(v_p_2054_, v_p_u2082_2049_);
if (v_isShared_2057_ == 0)
{
lean_ctor_set(v___x_2056_, 2, v___x_2058_);
v___x_2060_ = v___x_2056_;
goto v_reusejp_2059_;
}
else
{
lean_object* v_reuseFailAlloc_2061_; 
v_reuseFailAlloc_2061_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2061_, 0, v_k_2052_);
lean_ctor_set(v_reuseFailAlloc_2061_, 1, v_v_2053_);
lean_ctor_set(v_reuseFailAlloc_2061_, 2, v___x_2058_);
v___x_2060_ = v_reuseFailAlloc_2061_;
goto v_reusejp_2059_;
}
v_reusejp_2059_:
{
return v___x_2060_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulConst_go(lean_object* v_k_2063_, lean_object* v_a_2064_){
_start:
{
if (lean_obj_tag(v_a_2064_) == 0)
{
lean_object* v_k_2065_; lean_object* v___x_2067_; uint8_t v_isShared_2068_; uint8_t v_isSharedCheck_2073_; 
v_k_2065_ = lean_ctor_get(v_a_2064_, 0);
v_isSharedCheck_2073_ = !lean_is_exclusive(v_a_2064_);
if (v_isSharedCheck_2073_ == 0)
{
v___x_2067_ = v_a_2064_;
v_isShared_2068_ = v_isSharedCheck_2073_;
goto v_resetjp_2066_;
}
else
{
lean_inc(v_k_2065_);
lean_dec(v_a_2064_);
v___x_2067_ = lean_box(0);
v_isShared_2068_ = v_isSharedCheck_2073_;
goto v_resetjp_2066_;
}
v_resetjp_2066_:
{
lean_object* v___x_2069_; lean_object* v___x_2071_; 
v___x_2069_ = lean_int_mul(v_k_2063_, v_k_2065_);
lean_dec(v_k_2065_);
if (v_isShared_2068_ == 0)
{
lean_ctor_set(v___x_2067_, 0, v___x_2069_);
v___x_2071_ = v___x_2067_;
goto v_reusejp_2070_;
}
else
{
lean_object* v_reuseFailAlloc_2072_; 
v_reuseFailAlloc_2072_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2072_, 0, v___x_2069_);
v___x_2071_ = v_reuseFailAlloc_2072_;
goto v_reusejp_2070_;
}
v_reusejp_2070_:
{
return v___x_2071_;
}
}
}
else
{
lean_object* v_k_2074_; lean_object* v_v_2075_; lean_object* v_p_2076_; lean_object* v___x_2078_; uint8_t v_isShared_2079_; uint8_t v_isSharedCheck_2085_; 
v_k_2074_ = lean_ctor_get(v_a_2064_, 0);
v_v_2075_ = lean_ctor_get(v_a_2064_, 1);
v_p_2076_ = lean_ctor_get(v_a_2064_, 2);
v_isSharedCheck_2085_ = !lean_is_exclusive(v_a_2064_);
if (v_isSharedCheck_2085_ == 0)
{
v___x_2078_ = v_a_2064_;
v_isShared_2079_ = v_isSharedCheck_2085_;
goto v_resetjp_2077_;
}
else
{
lean_inc(v_p_2076_);
lean_inc(v_v_2075_);
lean_inc(v_k_2074_);
lean_dec(v_a_2064_);
v___x_2078_ = lean_box(0);
v_isShared_2079_ = v_isSharedCheck_2085_;
goto v_resetjp_2077_;
}
v_resetjp_2077_:
{
lean_object* v___x_2080_; lean_object* v___x_2081_; lean_object* v___x_2083_; 
v___x_2080_ = lean_int_mul(v_k_2063_, v_k_2074_);
lean_dec(v_k_2074_);
v___x_2081_ = l_Lean_Grind_CommRing_Poly_mulConst_go(v_k_2063_, v_p_2076_);
if (v_isShared_2079_ == 0)
{
lean_ctor_set(v___x_2078_, 2, v___x_2081_);
lean_ctor_set(v___x_2078_, 0, v___x_2080_);
v___x_2083_ = v___x_2078_;
goto v_reusejp_2082_;
}
else
{
lean_object* v_reuseFailAlloc_2084_; 
v_reuseFailAlloc_2084_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2084_, 0, v___x_2080_);
lean_ctor_set(v_reuseFailAlloc_2084_, 1, v_v_2075_);
lean_ctor_set(v_reuseFailAlloc_2084_, 2, v___x_2081_);
v___x_2083_ = v_reuseFailAlloc_2084_;
goto v_reusejp_2082_;
}
v_reusejp_2082_:
{
return v___x_2083_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulConst_go___boxed(lean_object* v_k_2086_, lean_object* v_a_2087_){
_start:
{
lean_object* v_res_2088_; 
v_res_2088_ = l_Lean_Grind_CommRing_Poly_mulConst_go(v_k_2086_, v_a_2087_);
lean_dec(v_k_2086_);
return v_res_2088_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulConst(lean_object* v_k_2089_, lean_object* v_p_2090_){
_start:
{
lean_object* v___x_2091_; uint8_t v___x_2092_; 
v___x_2091_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_2092_ = lean_int_dec_eq(v_k_2089_, v___x_2091_);
if (v___x_2092_ == 0)
{
lean_object* v___x_2093_; uint8_t v___x_2094_; 
v___x_2093_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___x_2094_ = lean_int_dec_eq(v_k_2089_, v___x_2093_);
if (v___x_2094_ == 0)
{
lean_object* v___x_2095_; 
v___x_2095_ = l_Lean_Grind_CommRing_Poly_mulConst_go(v_k_2089_, v_p_2090_);
return v___x_2095_;
}
else
{
return v_p_2090_;
}
}
else
{
lean_object* v___x_2096_; 
lean_dec_ref(v_p_2090_);
v___x_2096_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
return v___x_2096_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulConst___boxed(lean_object* v_k_2097_, lean_object* v_p_2098_){
_start:
{
lean_object* v_res_2099_; 
v_res_2099_ = l_Lean_Grind_CommRing_Poly_mulConst(v_k_2097_, v_p_2098_);
lean_dec(v_k_2097_);
return v_res_2099_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMon_go(lean_object* v_k_2100_, lean_object* v_m_2101_, lean_object* v_a_2102_){
_start:
{
if (lean_obj_tag(v_a_2102_) == 0)
{
lean_object* v_k_2103_; lean_object* v___x_2104_; uint8_t v___x_2105_; 
v_k_2103_ = lean_ctor_get(v_a_2102_, 0);
lean_inc(v_k_2103_);
lean_dec_ref_known(v_a_2102_, 1);
v___x_2104_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_2105_ = lean_int_dec_eq(v_k_2103_, v___x_2104_);
if (v___x_2105_ == 0)
{
lean_object* v___x_2106_; lean_object* v___x_2107_; lean_object* v___x_2108_; 
v___x_2106_ = lean_int_mul(v_k_2100_, v_k_2103_);
lean_dec(v_k_2103_);
v___x_2107_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
v___x_2108_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2108_, 0, v___x_2106_);
lean_ctor_set(v___x_2108_, 1, v_m_2101_);
lean_ctor_set(v___x_2108_, 2, v___x_2107_);
return v___x_2108_;
}
else
{
lean_object* v___x_2109_; 
lean_dec(v_k_2103_);
lean_dec(v_m_2101_);
v___x_2109_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
return v___x_2109_;
}
}
else
{
lean_object* v_k_2110_; lean_object* v_v_2111_; lean_object* v_p_2112_; lean_object* v___x_2114_; uint8_t v_isShared_2115_; uint8_t v_isSharedCheck_2122_; 
v_k_2110_ = lean_ctor_get(v_a_2102_, 0);
v_v_2111_ = lean_ctor_get(v_a_2102_, 1);
v_p_2112_ = lean_ctor_get(v_a_2102_, 2);
v_isSharedCheck_2122_ = !lean_is_exclusive(v_a_2102_);
if (v_isSharedCheck_2122_ == 0)
{
v___x_2114_ = v_a_2102_;
v_isShared_2115_ = v_isSharedCheck_2122_;
goto v_resetjp_2113_;
}
else
{
lean_inc(v_p_2112_);
lean_inc(v_v_2111_);
lean_inc(v_k_2110_);
lean_dec(v_a_2102_);
v___x_2114_ = lean_box(0);
v_isShared_2115_ = v_isSharedCheck_2122_;
goto v_resetjp_2113_;
}
v_resetjp_2113_:
{
lean_object* v___x_2116_; lean_object* v___x_2117_; lean_object* v___x_2118_; lean_object* v___x_2120_; 
v___x_2116_ = lean_int_mul(v_k_2100_, v_k_2110_);
lean_dec(v_k_2110_);
lean_inc(v_m_2101_);
v___x_2117_ = l_Lean_Grind_CommRing_Mon_mul(v_m_2101_, v_v_2111_);
v___x_2118_ = l_Lean_Grind_CommRing_Poly_mulMon_go(v_k_2100_, v_m_2101_, v_p_2112_);
if (v_isShared_2115_ == 0)
{
lean_ctor_set(v___x_2114_, 2, v___x_2118_);
lean_ctor_set(v___x_2114_, 1, v___x_2117_);
lean_ctor_set(v___x_2114_, 0, v___x_2116_);
v___x_2120_ = v___x_2114_;
goto v_reusejp_2119_;
}
else
{
lean_object* v_reuseFailAlloc_2121_; 
v_reuseFailAlloc_2121_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2121_, 0, v___x_2116_);
lean_ctor_set(v_reuseFailAlloc_2121_, 1, v___x_2117_);
lean_ctor_set(v_reuseFailAlloc_2121_, 2, v___x_2118_);
v___x_2120_ = v_reuseFailAlloc_2121_;
goto v_reusejp_2119_;
}
v_reusejp_2119_:
{
return v___x_2120_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMon_go___boxed(lean_object* v_k_2123_, lean_object* v_m_2124_, lean_object* v_a_2125_){
_start:
{
lean_object* v_res_2126_; 
v_res_2126_ = l_Lean_Grind_CommRing_Poly_mulMon_go(v_k_2123_, v_m_2124_, v_a_2125_);
lean_dec(v_k_2123_);
return v_res_2126_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMon(lean_object* v_k_2127_, lean_object* v_m_2128_, lean_object* v_p_2129_){
_start:
{
lean_object* v___x_2130_; uint8_t v___x_2131_; 
v___x_2130_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_2131_ = lean_int_dec_eq(v_k_2127_, v___x_2130_);
if (v___x_2131_ == 0)
{
lean_object* v___x_2132_; uint8_t v___x_2133_; 
v___x_2132_ = lean_box(0);
v___x_2133_ = l_Lean_Grind_CommRing_instBEqMon_beq(v_m_2128_, v___x_2132_);
if (v___x_2133_ == 0)
{
lean_object* v___x_2134_; 
v___x_2134_ = l_Lean_Grind_CommRing_Poly_mulMon_go(v_k_2127_, v_m_2128_, v_p_2129_);
return v___x_2134_;
}
else
{
lean_object* v___x_2135_; 
lean_dec(v_m_2128_);
v___x_2135_ = l_Lean_Grind_CommRing_Poly_mulConst(v_k_2127_, v_p_2129_);
return v___x_2135_;
}
}
else
{
lean_object* v___x_2136_; 
lean_dec_ref(v_p_2129_);
lean_dec(v_m_2128_);
v___x_2136_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
return v___x_2136_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMon___boxed(lean_object* v_k_2137_, lean_object* v_m_2138_, lean_object* v_p_2139_){
_start:
{
lean_object* v_res_2140_; 
v_res_2140_ = l_Lean_Grind_CommRing_Poly_mulMon(v_k_2137_, v_m_2138_, v_p_2139_);
lean_dec(v_k_2137_);
return v_res_2140_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMon__nc_go(lean_object* v_k_2141_, lean_object* v_m_2142_, lean_object* v_p_2143_, lean_object* v_acc_2144_){
_start:
{
if (lean_obj_tag(v_p_2143_) == 0)
{
lean_object* v_k_2145_; lean_object* v___x_2146_; lean_object* v___x_2147_; 
v_k_2145_ = lean_ctor_get(v_p_2143_, 0);
lean_inc(v_k_2145_);
lean_dec_ref_known(v_p_2143_, 1);
v___x_2146_ = lean_int_mul(v_k_2141_, v_k_2145_);
lean_dec(v_k_2145_);
v___x_2147_ = l_Lean_Grind_CommRing_Poly_insert(v___x_2146_, v_m_2142_, v_acc_2144_);
return v___x_2147_;
}
else
{
lean_object* v_k_2148_; lean_object* v_v_2149_; lean_object* v_p_2150_; lean_object* v___x_2151_; lean_object* v___x_2152_; lean_object* v___x_2153_; 
v_k_2148_ = lean_ctor_get(v_p_2143_, 0);
lean_inc(v_k_2148_);
v_v_2149_ = lean_ctor_get(v_p_2143_, 1);
lean_inc(v_v_2149_);
v_p_2150_ = lean_ctor_get(v_p_2143_, 2);
lean_inc_ref(v_p_2150_);
lean_dec_ref_known(v_p_2143_, 3);
v___x_2151_ = lean_int_mul(v_k_2141_, v_k_2148_);
lean_dec(v_k_2148_);
lean_inc(v_m_2142_);
v___x_2152_ = l_Lean_Grind_CommRing_Mon_mul__nc(v_m_2142_, v_v_2149_);
v___x_2153_ = l_Lean_Grind_CommRing_Poly_insert(v___x_2151_, v___x_2152_, v_acc_2144_);
v_p_2143_ = v_p_2150_;
v_acc_2144_ = v___x_2153_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMon__nc_go___boxed(lean_object* v_k_2155_, lean_object* v_m_2156_, lean_object* v_p_2157_, lean_object* v_acc_2158_){
_start:
{
lean_object* v_res_2159_; 
v_res_2159_ = l_Lean_Grind_CommRing_Poly_mulMon__nc_go(v_k_2155_, v_m_2156_, v_p_2157_, v_acc_2158_);
lean_dec(v_k_2155_);
return v_res_2159_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMon__nc(lean_object* v_k_2160_, lean_object* v_m_2161_, lean_object* v_p_2162_){
_start:
{
lean_object* v___x_2163_; uint8_t v___x_2164_; 
v___x_2163_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_2164_ = lean_int_dec_eq(v_k_2160_, v___x_2163_);
if (v___x_2164_ == 0)
{
lean_object* v___x_2165_; uint8_t v___x_2166_; 
v___x_2165_ = lean_box(0);
v___x_2166_ = l_Lean_Grind_CommRing_instBEqMon_beq(v_m_2161_, v___x_2165_);
if (v___x_2166_ == 0)
{
lean_object* v___x_2167_; lean_object* v___x_2168_; 
v___x_2167_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
v___x_2168_ = l_Lean_Grind_CommRing_Poly_mulMon__nc_go(v_k_2160_, v_m_2161_, v_p_2162_, v___x_2167_);
return v___x_2168_;
}
else
{
lean_object* v___x_2169_; 
lean_dec(v_m_2161_);
v___x_2169_ = l_Lean_Grind_CommRing_Poly_mulConst(v_k_2160_, v_p_2162_);
return v___x_2169_;
}
}
else
{
lean_object* v___x_2170_; 
lean_dec_ref(v_p_2162_);
lean_dec(v_m_2161_);
v___x_2170_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
return v___x_2170_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMon__nc___boxed(lean_object* v_k_2171_, lean_object* v_m_2172_, lean_object* v_p_2173_){
_start:
{
lean_object* v_res_2174_; 
v_res_2174_ = l_Lean_Grind_CommRing_Poly_mulMon__nc(v_k_2171_, v_m_2172_, v_p_2173_);
lean_dec(v_k_2171_);
return v_res_2174_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_length(lean_object* v_x_2175_){
_start:
{
if (lean_obj_tag(v_x_2175_) == 0)
{
lean_object* v___x_2176_; 
v___x_2176_ = lean_unsigned_to_nat(0u);
return v___x_2176_;
}
else
{
lean_object* v_p_2177_; lean_object* v___x_2178_; lean_object* v___x_2179_; lean_object* v___x_2180_; 
v_p_2177_ = lean_ctor_get(v_x_2175_, 2);
v___x_2178_ = lean_unsigned_to_nat(1u);
v___x_2179_ = l_Lean_Grind_CommRing_Poly_length(v_p_2177_);
v___x_2180_ = lean_nat_add(v___x_2178_, v___x_2179_);
lean_dec(v___x_2179_);
return v___x_2180_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_length___boxed(lean_object* v_x_2181_){
_start:
{
lean_object* v_res_2182_; 
v_res_2182_ = l_Lean_Grind_CommRing_Poly_length(v_x_2181_);
lean_dec_ref(v_x_2181_);
return v_res_2182_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_combine_go(lean_object* v_fuel_2183_, lean_object* v_p_u2081_2184_, lean_object* v_p_u2082_2185_){
_start:
{
lean_object* v_zero_2186_; uint8_t v_isZero_2187_; 
v_zero_2186_ = lean_unsigned_to_nat(0u);
v_isZero_2187_ = lean_nat_dec_eq(v_fuel_2183_, v_zero_2186_);
if (v_isZero_2187_ == 1)
{
lean_object* v___x_2188_; 
lean_dec(v_fuel_2183_);
v___x_2188_ = l_Lean_Grind_CommRing_Poly_concat(v_p_u2081_2184_, v_p_u2082_2185_);
return v___x_2188_;
}
else
{
if (lean_obj_tag(v_p_u2081_2184_) == 0)
{
lean_dec(v_fuel_2183_);
if (lean_obj_tag(v_p_u2082_2185_) == 0)
{
lean_object* v_k_2189_; lean_object* v_k_2190_; lean_object* v___x_2192_; uint8_t v_isShared_2193_; uint8_t v_isSharedCheck_2198_; 
v_k_2189_ = lean_ctor_get(v_p_u2081_2184_, 0);
lean_inc(v_k_2189_);
lean_dec_ref_known(v_p_u2081_2184_, 1);
v_k_2190_ = lean_ctor_get(v_p_u2082_2185_, 0);
v_isSharedCheck_2198_ = !lean_is_exclusive(v_p_u2082_2185_);
if (v_isSharedCheck_2198_ == 0)
{
v___x_2192_ = v_p_u2082_2185_;
v_isShared_2193_ = v_isSharedCheck_2198_;
goto v_resetjp_2191_;
}
else
{
lean_inc(v_k_2190_);
lean_dec(v_p_u2082_2185_);
v___x_2192_ = lean_box(0);
v_isShared_2193_ = v_isSharedCheck_2198_;
goto v_resetjp_2191_;
}
v_resetjp_2191_:
{
lean_object* v___x_2194_; lean_object* v___x_2196_; 
v___x_2194_ = lean_int_add(v_k_2189_, v_k_2190_);
lean_dec(v_k_2190_);
lean_dec(v_k_2189_);
if (v_isShared_2193_ == 0)
{
lean_ctor_set(v___x_2192_, 0, v___x_2194_);
v___x_2196_ = v___x_2192_;
goto v_reusejp_2195_;
}
else
{
lean_object* v_reuseFailAlloc_2197_; 
v_reuseFailAlloc_2197_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2197_, 0, v___x_2194_);
v___x_2196_ = v_reuseFailAlloc_2197_;
goto v_reusejp_2195_;
}
v_reusejp_2195_:
{
return v___x_2196_;
}
}
}
else
{
lean_object* v_k_2199_; lean_object* v___x_2200_; 
v_k_2199_ = lean_ctor_get(v_p_u2081_2184_, 0);
lean_inc(v_k_2199_);
lean_dec_ref_known(v_p_u2081_2184_, 1);
v___x_2200_ = l_Lean_Grind_CommRing_Poly_addConst(v_p_u2082_2185_, v_k_2199_);
lean_dec(v_k_2199_);
return v___x_2200_;
}
}
else
{
if (lean_obj_tag(v_p_u2082_2185_) == 0)
{
lean_object* v_k_2201_; lean_object* v___x_2202_; 
lean_dec(v_fuel_2183_);
v_k_2201_ = lean_ctor_get(v_p_u2082_2185_, 0);
lean_inc(v_k_2201_);
lean_dec_ref_known(v_p_u2082_2185_, 1);
v___x_2202_ = l_Lean_Grind_CommRing_Poly_addConst(v_p_u2081_2184_, v_k_2201_);
lean_dec(v_k_2201_);
return v___x_2202_;
}
else
{
lean_object* v_k_2203_; lean_object* v_v_2204_; lean_object* v_p_2205_; lean_object* v_k_2206_; lean_object* v_v_2207_; lean_object* v_p_2208_; lean_object* v_one_2209_; lean_object* v_n_2210_; uint8_t v___x_2211_; 
v_k_2203_ = lean_ctor_get(v_p_u2081_2184_, 0);
v_v_2204_ = lean_ctor_get(v_p_u2081_2184_, 1);
v_p_2205_ = lean_ctor_get(v_p_u2081_2184_, 2);
v_k_2206_ = lean_ctor_get(v_p_u2082_2185_, 0);
v_v_2207_ = lean_ctor_get(v_p_u2082_2185_, 1);
v_p_2208_ = lean_ctor_get(v_p_u2082_2185_, 2);
v_one_2209_ = lean_unsigned_to_nat(1u);
v_n_2210_ = lean_nat_sub(v_fuel_2183_, v_one_2209_);
lean_dec(v_fuel_2183_);
v___x_2211_ = l_Lean_Grind_CommRing_Mon_grevlex(v_v_2204_, v_v_2207_);
switch(v___x_2211_)
{
case 0:
{
lean_object* v___x_2213_; uint8_t v_isShared_2214_; uint8_t v_isSharedCheck_2219_; 
lean_inc_ref(v_p_2208_);
lean_inc(v_v_2207_);
lean_inc(v_k_2206_);
v_isSharedCheck_2219_ = !lean_is_exclusive(v_p_u2082_2185_);
if (v_isSharedCheck_2219_ == 0)
{
lean_object* v_unused_2220_; lean_object* v_unused_2221_; lean_object* v_unused_2222_; 
v_unused_2220_ = lean_ctor_get(v_p_u2082_2185_, 2);
lean_dec(v_unused_2220_);
v_unused_2221_ = lean_ctor_get(v_p_u2082_2185_, 1);
lean_dec(v_unused_2221_);
v_unused_2222_ = lean_ctor_get(v_p_u2082_2185_, 0);
lean_dec(v_unused_2222_);
v___x_2213_ = v_p_u2082_2185_;
v_isShared_2214_ = v_isSharedCheck_2219_;
goto v_resetjp_2212_;
}
else
{
lean_dec(v_p_u2082_2185_);
v___x_2213_ = lean_box(0);
v_isShared_2214_ = v_isSharedCheck_2219_;
goto v_resetjp_2212_;
}
v_resetjp_2212_:
{
lean_object* v___x_2215_; lean_object* v___x_2217_; 
v___x_2215_ = l_Lean_Grind_CommRing_Poly_combine_go(v_n_2210_, v_p_u2081_2184_, v_p_2208_);
if (v_isShared_2214_ == 0)
{
lean_ctor_set(v___x_2213_, 2, v___x_2215_);
v___x_2217_ = v___x_2213_;
goto v_reusejp_2216_;
}
else
{
lean_object* v_reuseFailAlloc_2218_; 
v_reuseFailAlloc_2218_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2218_, 0, v_k_2206_);
lean_ctor_set(v_reuseFailAlloc_2218_, 1, v_v_2207_);
lean_ctor_set(v_reuseFailAlloc_2218_, 2, v___x_2215_);
v___x_2217_ = v_reuseFailAlloc_2218_;
goto v_reusejp_2216_;
}
v_reusejp_2216_:
{
return v___x_2217_;
}
}
}
case 1:
{
lean_object* v___x_2224_; uint8_t v_isShared_2225_; uint8_t v_isSharedCheck_2234_; 
lean_inc_ref(v_p_2208_);
lean_inc(v_k_2206_);
lean_inc_ref(v_p_2205_);
lean_inc(v_v_2204_);
lean_inc(v_k_2203_);
lean_dec_ref_known(v_p_u2081_2184_, 3);
v_isSharedCheck_2234_ = !lean_is_exclusive(v_p_u2082_2185_);
if (v_isSharedCheck_2234_ == 0)
{
lean_object* v_unused_2235_; lean_object* v_unused_2236_; lean_object* v_unused_2237_; 
v_unused_2235_ = lean_ctor_get(v_p_u2082_2185_, 2);
lean_dec(v_unused_2235_);
v_unused_2236_ = lean_ctor_get(v_p_u2082_2185_, 1);
lean_dec(v_unused_2236_);
v_unused_2237_ = lean_ctor_get(v_p_u2082_2185_, 0);
lean_dec(v_unused_2237_);
v___x_2224_ = v_p_u2082_2185_;
v_isShared_2225_ = v_isSharedCheck_2234_;
goto v_resetjp_2223_;
}
else
{
lean_dec(v_p_u2082_2185_);
v___x_2224_ = lean_box(0);
v_isShared_2225_ = v_isSharedCheck_2234_;
goto v_resetjp_2223_;
}
v_resetjp_2223_:
{
lean_object* v_k_2226_; lean_object* v___x_2227_; uint8_t v___x_2228_; 
v_k_2226_ = lean_int_add(v_k_2203_, v_k_2206_);
lean_dec(v_k_2206_);
lean_dec(v_k_2203_);
v___x_2227_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_2228_ = lean_int_dec_eq(v_k_2226_, v___x_2227_);
if (v___x_2228_ == 0)
{
lean_object* v___x_2229_; lean_object* v___x_2231_; 
v___x_2229_ = l_Lean_Grind_CommRing_Poly_combine_go(v_n_2210_, v_p_2205_, v_p_2208_);
if (v_isShared_2225_ == 0)
{
lean_ctor_set(v___x_2224_, 2, v___x_2229_);
lean_ctor_set(v___x_2224_, 1, v_v_2204_);
lean_ctor_set(v___x_2224_, 0, v_k_2226_);
v___x_2231_ = v___x_2224_;
goto v_reusejp_2230_;
}
else
{
lean_object* v_reuseFailAlloc_2232_; 
v_reuseFailAlloc_2232_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2232_, 0, v_k_2226_);
lean_ctor_set(v_reuseFailAlloc_2232_, 1, v_v_2204_);
lean_ctor_set(v_reuseFailAlloc_2232_, 2, v___x_2229_);
v___x_2231_ = v_reuseFailAlloc_2232_;
goto v_reusejp_2230_;
}
v_reusejp_2230_:
{
return v___x_2231_;
}
}
else
{
lean_dec(v_k_2226_);
lean_del_object(v___x_2224_);
lean_dec(v_v_2204_);
v_fuel_2183_ = v_n_2210_;
v_p_u2081_2184_ = v_p_2205_;
v_p_u2082_2185_ = v_p_2208_;
goto _start;
}
}
}
default: 
{
lean_object* v___x_2239_; uint8_t v_isShared_2240_; uint8_t v_isSharedCheck_2245_; 
lean_inc_ref(v_p_2205_);
lean_inc(v_v_2204_);
lean_inc(v_k_2203_);
v_isSharedCheck_2245_ = !lean_is_exclusive(v_p_u2081_2184_);
if (v_isSharedCheck_2245_ == 0)
{
lean_object* v_unused_2246_; lean_object* v_unused_2247_; lean_object* v_unused_2248_; 
v_unused_2246_ = lean_ctor_get(v_p_u2081_2184_, 2);
lean_dec(v_unused_2246_);
v_unused_2247_ = lean_ctor_get(v_p_u2081_2184_, 1);
lean_dec(v_unused_2247_);
v_unused_2248_ = lean_ctor_get(v_p_u2081_2184_, 0);
lean_dec(v_unused_2248_);
v___x_2239_ = v_p_u2081_2184_;
v_isShared_2240_ = v_isSharedCheck_2245_;
goto v_resetjp_2238_;
}
else
{
lean_dec(v_p_u2081_2184_);
v___x_2239_ = lean_box(0);
v_isShared_2240_ = v_isSharedCheck_2245_;
goto v_resetjp_2238_;
}
v_resetjp_2238_:
{
lean_object* v___x_2241_; lean_object* v___x_2243_; 
v___x_2241_ = l_Lean_Grind_CommRing_Poly_combine_go(v_n_2210_, v_p_2205_, v_p_u2082_2185_);
if (v_isShared_2240_ == 0)
{
lean_ctor_set(v___x_2239_, 2, v___x_2241_);
v___x_2243_ = v___x_2239_;
goto v_reusejp_2242_;
}
else
{
lean_object* v_reuseFailAlloc_2244_; 
v_reuseFailAlloc_2244_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2244_, 0, v_k_2203_);
lean_ctor_set(v_reuseFailAlloc_2244_, 1, v_v_2204_);
lean_ctor_set(v_reuseFailAlloc_2244_, 2, v___x_2241_);
v___x_2243_ = v_reuseFailAlloc_2244_;
goto v_reusejp_2242_;
}
v_reusejp_2242_:
{
return v___x_2243_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_combine(lean_object* v_p_u2081_2249_, lean_object* v_p_u2082_2250_){
_start:
{
lean_object* v___x_2251_; lean_object* v___x_2252_; lean_object* v___x_2253_; lean_object* v___x_2254_; lean_object* v___x_2255_; lean_object* v___x_2256_; 
v___x_2251_ = l_Lean_Grind_CommRing_Poly_length(v_p_u2081_2249_);
v___x_2252_ = l_Lean_Grind_CommRing_Poly_length(v_p_u2082_2250_);
v___x_2253_ = lean_nat_add(v___x_2251_, v___x_2252_);
lean_dec(v___x_2252_);
lean_dec(v___x_2251_);
v___x_2254_ = lean_unsigned_to_nat(1u);
v___x_2255_ = lean_nat_add(v___x_2253_, v___x_2254_);
lean_dec(v___x_2253_);
v___x_2256_ = l_Lean_Grind_CommRing_Poly_combine_go(v___x_2255_, v_p_u2081_2249_, v_p_u2082_2250_);
return v___x_2256_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mul_go(lean_object* v_p_u2082_2257_, lean_object* v_p_u2081_2258_, lean_object* v_acc_2259_){
_start:
{
if (lean_obj_tag(v_p_u2081_2258_) == 0)
{
lean_object* v_k_2260_; lean_object* v___x_2261_; lean_object* v___x_2262_; 
v_k_2260_ = lean_ctor_get(v_p_u2081_2258_, 0);
lean_inc(v_k_2260_);
lean_dec_ref_known(v_p_u2081_2258_, 1);
v___x_2261_ = l_Lean_Grind_CommRing_Poly_mulConst(v_k_2260_, v_p_u2082_2257_);
lean_dec(v_k_2260_);
v___x_2262_ = l_Lean_Grind_CommRing_Poly_combine(v_acc_2259_, v___x_2261_);
return v___x_2262_;
}
else
{
lean_object* v_k_2263_; lean_object* v_v_2264_; lean_object* v_p_2265_; lean_object* v___x_2266_; lean_object* v___x_2267_; 
v_k_2263_ = lean_ctor_get(v_p_u2081_2258_, 0);
lean_inc(v_k_2263_);
v_v_2264_ = lean_ctor_get(v_p_u2081_2258_, 1);
lean_inc(v_v_2264_);
v_p_2265_ = lean_ctor_get(v_p_u2081_2258_, 2);
lean_inc_ref(v_p_2265_);
lean_dec_ref_known(v_p_u2081_2258_, 3);
lean_inc_ref(v_p_u2082_2257_);
v___x_2266_ = l_Lean_Grind_CommRing_Poly_mulMon(v_k_2263_, v_v_2264_, v_p_u2082_2257_);
lean_dec(v_k_2263_);
v___x_2267_ = l_Lean_Grind_CommRing_Poly_combine(v_acc_2259_, v___x_2266_);
v_p_u2081_2258_ = v_p_2265_;
v_acc_2259_ = v___x_2267_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mul(lean_object* v_p_u2081_2269_, lean_object* v_p_u2082_2270_){
_start:
{
lean_object* v___x_2271_; lean_object* v___x_2272_; 
v___x_2271_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
v___x_2272_ = l_Lean_Grind_CommRing_Poly_mul_go(v_p_u2082_2270_, v_p_u2081_2269_, v___x_2271_);
return v___x_2272_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mul__nc_go(lean_object* v_p_u2082_2273_, lean_object* v_p_u2081_2274_, lean_object* v_acc_2275_){
_start:
{
if (lean_obj_tag(v_p_u2081_2274_) == 0)
{
lean_object* v_k_2276_; lean_object* v___x_2277_; lean_object* v___x_2278_; 
v_k_2276_ = lean_ctor_get(v_p_u2081_2274_, 0);
lean_inc(v_k_2276_);
lean_dec_ref_known(v_p_u2081_2274_, 1);
v___x_2277_ = l_Lean_Grind_CommRing_Poly_mulConst(v_k_2276_, v_p_u2082_2273_);
lean_dec(v_k_2276_);
v___x_2278_ = l_Lean_Grind_CommRing_Poly_combine(v_acc_2275_, v___x_2277_);
return v___x_2278_;
}
else
{
lean_object* v_k_2279_; lean_object* v_v_2280_; lean_object* v_p_2281_; lean_object* v___x_2282_; lean_object* v___x_2283_; 
v_k_2279_ = lean_ctor_get(v_p_u2081_2274_, 0);
lean_inc(v_k_2279_);
v_v_2280_ = lean_ctor_get(v_p_u2081_2274_, 1);
lean_inc(v_v_2280_);
v_p_2281_ = lean_ctor_get(v_p_u2081_2274_, 2);
lean_inc_ref(v_p_2281_);
lean_dec_ref_known(v_p_u2081_2274_, 3);
lean_inc_ref(v_p_u2082_2273_);
v___x_2282_ = l_Lean_Grind_CommRing_Poly_mulMon__nc(v_k_2279_, v_v_2280_, v_p_u2082_2273_);
lean_dec(v_k_2279_);
v___x_2283_ = l_Lean_Grind_CommRing_Poly_combine(v_acc_2275_, v___x_2282_);
v_p_u2081_2274_ = v_p_2281_;
v_acc_2275_ = v___x_2283_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mul__nc(lean_object* v_p_u2081_2285_, lean_object* v_p_u2082_2286_){
_start:
{
lean_object* v___x_2287_; lean_object* v___x_2288_; 
v___x_2287_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
v___x_2288_ = l_Lean_Grind_CommRing_Poly_mul__nc_go(v_p_u2082_2286_, v_p_u2081_2285_, v___x_2287_);
return v___x_2288_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_Poly_pow___closed__0(void){
_start:
{
lean_object* v___x_2289_; lean_object* v___x_2290_; 
v___x_2289_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___x_2290_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2290_, 0, v___x_2289_);
return v___x_2290_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_pow(lean_object* v_p_2291_, lean_object* v_k_2292_){
_start:
{
lean_object* v_zero_2293_; uint8_t v_isZero_2294_; 
v_zero_2293_ = lean_unsigned_to_nat(0u);
v_isZero_2294_ = lean_nat_dec_eq(v_k_2292_, v_zero_2293_);
if (v_isZero_2294_ == 1)
{
lean_object* v___x_2295_; 
lean_dec_ref(v_p_2291_);
v___x_2295_ = lean_obj_once(&l_Lean_Grind_CommRing_Poly_pow___closed__0, &l_Lean_Grind_CommRing_Poly_pow___closed__0_once, _init_l_Lean_Grind_CommRing_Poly_pow___closed__0);
return v___x_2295_;
}
else
{
lean_object* v_one_2296_; lean_object* v_n_2297_; uint8_t v___x_2298_; 
v_one_2296_ = lean_unsigned_to_nat(1u);
v_n_2297_ = lean_nat_sub(v_k_2292_, v_one_2296_);
v___x_2298_ = lean_nat_dec_eq(v_n_2297_, v_zero_2293_);
if (v___x_2298_ == 0)
{
lean_object* v___x_2299_; lean_object* v___x_2300_; 
lean_inc_ref(v_p_2291_);
v___x_2299_ = l_Lean_Grind_CommRing_Poly_pow(v_p_2291_, v_n_2297_);
lean_dec(v_n_2297_);
v___x_2300_ = l_Lean_Grind_CommRing_Poly_mul(v_p_2291_, v___x_2299_);
return v___x_2300_;
}
else
{
lean_dec(v_n_2297_);
return v_p_2291_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_pow___boxed(lean_object* v_p_2301_, lean_object* v_k_2302_){
_start:
{
lean_object* v_res_2303_; 
v_res_2303_ = l_Lean_Grind_CommRing_Poly_pow(v_p_2301_, v_k_2302_);
lean_dec(v_k_2302_);
return v_res_2303_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_pow__nc(lean_object* v_p_2304_, lean_object* v_k_2305_){
_start:
{
lean_object* v_zero_2306_; uint8_t v_isZero_2307_; 
v_zero_2306_ = lean_unsigned_to_nat(0u);
v_isZero_2307_ = lean_nat_dec_eq(v_k_2305_, v_zero_2306_);
if (v_isZero_2307_ == 1)
{
lean_object* v___x_2308_; 
lean_dec_ref(v_p_2304_);
v___x_2308_ = lean_obj_once(&l_Lean_Grind_CommRing_Poly_pow___closed__0, &l_Lean_Grind_CommRing_Poly_pow___closed__0_once, _init_l_Lean_Grind_CommRing_Poly_pow___closed__0);
return v___x_2308_;
}
else
{
lean_object* v_one_2309_; lean_object* v_n_2310_; uint8_t v___x_2311_; 
v_one_2309_ = lean_unsigned_to_nat(1u);
v_n_2310_ = lean_nat_sub(v_k_2305_, v_one_2309_);
v___x_2311_ = lean_nat_dec_eq(v_n_2310_, v_zero_2306_);
if (v___x_2311_ == 0)
{
lean_object* v___x_2312_; lean_object* v___x_2313_; 
lean_inc_ref(v_p_2304_);
v___x_2312_ = l_Lean_Grind_CommRing_Poly_pow__nc(v_p_2304_, v_n_2310_);
lean_dec(v_n_2310_);
v___x_2313_ = l_Lean_Grind_CommRing_Poly_mul__nc(v___x_2312_, v_p_2304_);
return v___x_2313_;
}
else
{
lean_dec(v_n_2310_);
return v_p_2304_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_pow__nc___boxed(lean_object* v_p_2314_, lean_object* v_k_2315_){
_start:
{
lean_object* v_res_2316_; 
v_res_2316_ = l_Lean_Grind_CommRing_Poly_pow__nc(v_p_2314_, v_k_2315_);
lean_dec(v_k_2315_);
return v_res_2316_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_Expr_toPoly___closed__0(void){
_start:
{
lean_object* v___x_2317_; lean_object* v___x_2318_; 
v___x_2317_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___x_2318_ = lean_int_neg(v___x_2317_);
return v___x_2318_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_toPoly(lean_object* v_x_2319_){
_start:
{
switch(lean_obj_tag(v_x_2319_))
{
case 0:
{
lean_object* v_k_2320_; lean_object* v___x_2322_; uint8_t v_isShared_2323_; uint8_t v_isSharedCheck_2327_; 
v_k_2320_ = lean_ctor_get(v_x_2319_, 0);
v_isSharedCheck_2327_ = !lean_is_exclusive(v_x_2319_);
if (v_isSharedCheck_2327_ == 0)
{
v___x_2322_ = v_x_2319_;
v_isShared_2323_ = v_isSharedCheck_2327_;
goto v_resetjp_2321_;
}
else
{
lean_inc(v_k_2320_);
lean_dec(v_x_2319_);
v___x_2322_ = lean_box(0);
v_isShared_2323_ = v_isSharedCheck_2327_;
goto v_resetjp_2321_;
}
v_resetjp_2321_:
{
lean_object* v___x_2325_; 
if (v_isShared_2323_ == 0)
{
v___x_2325_ = v___x_2322_;
goto v_reusejp_2324_;
}
else
{
lean_object* v_reuseFailAlloc_2326_; 
v_reuseFailAlloc_2326_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2326_, 0, v_k_2320_);
v___x_2325_ = v_reuseFailAlloc_2326_;
goto v_reusejp_2324_;
}
v_reusejp_2324_:
{
return v___x_2325_;
}
}
}
case 1:
{
lean_object* v_k_2328_; lean_object* v___x_2330_; uint8_t v_isShared_2331_; uint8_t v_isSharedCheck_2336_; 
v_k_2328_ = lean_ctor_get(v_x_2319_, 0);
v_isSharedCheck_2336_ = !lean_is_exclusive(v_x_2319_);
if (v_isSharedCheck_2336_ == 0)
{
v___x_2330_ = v_x_2319_;
v_isShared_2331_ = v_isSharedCheck_2336_;
goto v_resetjp_2329_;
}
else
{
lean_inc(v_k_2328_);
lean_dec(v_x_2319_);
v___x_2330_ = lean_box(0);
v_isShared_2331_ = v_isSharedCheck_2336_;
goto v_resetjp_2329_;
}
v_resetjp_2329_:
{
lean_object* v___x_2332_; lean_object* v___x_2334_; 
v___x_2332_ = lean_nat_to_int(v_k_2328_);
if (v_isShared_2331_ == 0)
{
lean_ctor_set_tag(v___x_2330_, 0);
lean_ctor_set(v___x_2330_, 0, v___x_2332_);
v___x_2334_ = v___x_2330_;
goto v_reusejp_2333_;
}
else
{
lean_object* v_reuseFailAlloc_2335_; 
v_reuseFailAlloc_2335_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2335_, 0, v___x_2332_);
v___x_2334_ = v_reuseFailAlloc_2335_;
goto v_reusejp_2333_;
}
v_reusejp_2333_:
{
return v___x_2334_;
}
}
}
case 2:
{
lean_object* v_k_2337_; lean_object* v___x_2339_; uint8_t v_isShared_2340_; uint8_t v_isSharedCheck_2344_; 
v_k_2337_ = lean_ctor_get(v_x_2319_, 0);
v_isSharedCheck_2344_ = !lean_is_exclusive(v_x_2319_);
if (v_isSharedCheck_2344_ == 0)
{
v___x_2339_ = v_x_2319_;
v_isShared_2340_ = v_isSharedCheck_2344_;
goto v_resetjp_2338_;
}
else
{
lean_inc(v_k_2337_);
lean_dec(v_x_2319_);
v___x_2339_ = lean_box(0);
v_isShared_2340_ = v_isSharedCheck_2344_;
goto v_resetjp_2338_;
}
v_resetjp_2338_:
{
lean_object* v___x_2342_; 
if (v_isShared_2340_ == 0)
{
lean_ctor_set_tag(v___x_2339_, 0);
v___x_2342_ = v___x_2339_;
goto v_reusejp_2341_;
}
else
{
lean_object* v_reuseFailAlloc_2343_; 
v_reuseFailAlloc_2343_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2343_, 0, v_k_2337_);
v___x_2342_ = v_reuseFailAlloc_2343_;
goto v_reusejp_2341_;
}
v_reusejp_2341_:
{
return v___x_2342_;
}
}
}
case 3:
{
lean_object* v_i_2345_; lean_object* v___x_2346_; 
v_i_2345_ = lean_ctor_get(v_x_2319_, 0);
lean_inc(v_i_2345_);
lean_dec_ref_known(v_x_2319_, 1);
v___x_2346_ = l_Lean_Grind_CommRing_Poly_ofVar(v_i_2345_);
return v___x_2346_;
}
case 4:
{
lean_object* v_a_2347_; lean_object* v___x_2348_; lean_object* v___x_2349_; lean_object* v___x_2350_; 
v_a_2347_ = lean_ctor_get(v_x_2319_, 0);
lean_inc_ref(v_a_2347_);
lean_dec_ref_known(v_x_2319_, 1);
v___x_2348_ = lean_obj_once(&l_Lean_Grind_CommRing_Expr_toPoly___closed__0, &l_Lean_Grind_CommRing_Expr_toPoly___closed__0_once, _init_l_Lean_Grind_CommRing_Expr_toPoly___closed__0);
v___x_2349_ = l_Lean_Grind_CommRing_Expr_toPoly(v_a_2347_);
v___x_2350_ = l_Lean_Grind_CommRing_Poly_mulConst(v___x_2348_, v___x_2349_);
return v___x_2350_;
}
case 5:
{
lean_object* v_a_2351_; lean_object* v_b_2352_; lean_object* v___x_2353_; lean_object* v___x_2354_; lean_object* v___x_2355_; 
v_a_2351_ = lean_ctor_get(v_x_2319_, 0);
lean_inc_ref(v_a_2351_);
v_b_2352_ = lean_ctor_get(v_x_2319_, 1);
lean_inc_ref(v_b_2352_);
lean_dec_ref_known(v_x_2319_, 2);
v___x_2353_ = l_Lean_Grind_CommRing_Expr_toPoly(v_a_2351_);
v___x_2354_ = l_Lean_Grind_CommRing_Expr_toPoly(v_b_2352_);
v___x_2355_ = l_Lean_Grind_CommRing_Poly_combine(v___x_2353_, v___x_2354_);
return v___x_2355_;
}
case 6:
{
lean_object* v_a_2356_; lean_object* v_b_2357_; lean_object* v___x_2358_; lean_object* v___x_2359_; lean_object* v___x_2360_; lean_object* v___x_2361_; lean_object* v___x_2362_; 
v_a_2356_ = lean_ctor_get(v_x_2319_, 0);
lean_inc_ref(v_a_2356_);
v_b_2357_ = lean_ctor_get(v_x_2319_, 1);
lean_inc_ref(v_b_2357_);
lean_dec_ref_known(v_x_2319_, 2);
v___x_2358_ = l_Lean_Grind_CommRing_Expr_toPoly(v_a_2356_);
v___x_2359_ = lean_obj_once(&l_Lean_Grind_CommRing_Expr_toPoly___closed__0, &l_Lean_Grind_CommRing_Expr_toPoly___closed__0_once, _init_l_Lean_Grind_CommRing_Expr_toPoly___closed__0);
v___x_2360_ = l_Lean_Grind_CommRing_Expr_toPoly(v_b_2357_);
v___x_2361_ = l_Lean_Grind_CommRing_Poly_mulConst(v___x_2359_, v___x_2360_);
v___x_2362_ = l_Lean_Grind_CommRing_Poly_combine(v___x_2358_, v___x_2361_);
return v___x_2362_;
}
case 7:
{
lean_object* v_a_2363_; lean_object* v_b_2364_; lean_object* v___x_2365_; lean_object* v___x_2366_; lean_object* v___x_2367_; 
v_a_2363_ = lean_ctor_get(v_x_2319_, 0);
lean_inc_ref(v_a_2363_);
v_b_2364_ = lean_ctor_get(v_x_2319_, 1);
lean_inc_ref(v_b_2364_);
lean_dec_ref_known(v_x_2319_, 2);
v___x_2365_ = l_Lean_Grind_CommRing_Expr_toPoly(v_a_2363_);
v___x_2366_ = l_Lean_Grind_CommRing_Expr_toPoly(v_b_2364_);
v___x_2367_ = l_Lean_Grind_CommRing_Poly_mul(v___x_2365_, v___x_2366_);
return v___x_2367_;
}
default: 
{
lean_object* v_a_2368_; lean_object* v_k_2369_; lean_object* v___x_2371_; uint8_t v_isShared_2372_; uint8_t v_isSharedCheck_2401_; 
v_a_2368_ = lean_ctor_get(v_x_2319_, 0);
v_k_2369_ = lean_ctor_get(v_x_2319_, 1);
v_isSharedCheck_2401_ = !lean_is_exclusive(v_x_2319_);
if (v_isSharedCheck_2401_ == 0)
{
v___x_2371_ = v_x_2319_;
v_isShared_2372_ = v_isSharedCheck_2401_;
goto v_resetjp_2370_;
}
else
{
lean_inc(v_k_2369_);
lean_inc(v_a_2368_);
lean_dec(v_x_2319_);
v___x_2371_ = lean_box(0);
v_isShared_2372_ = v_isSharedCheck_2401_;
goto v_resetjp_2370_;
}
v_resetjp_2370_:
{
lean_object* v_n_2374_; lean_object* v___x_2377_; uint8_t v___x_2378_; 
v___x_2377_ = lean_unsigned_to_nat(0u);
v___x_2378_ = lean_nat_dec_eq(v_k_2369_, v___x_2377_);
if (v___x_2378_ == 0)
{
switch(lean_obj_tag(v_a_2368_))
{
case 0:
{
lean_object* v_k_2379_; 
lean_del_object(v___x_2371_);
v_k_2379_ = lean_ctor_get(v_a_2368_, 0);
lean_inc(v_k_2379_);
lean_dec_ref_known(v_a_2368_, 1);
v_n_2374_ = v_k_2379_;
goto v___jp_2373_;
}
case 1:
{
lean_object* v_k_2380_; lean_object* v___x_2382_; uint8_t v_isShared_2383_; uint8_t v_isSharedCheck_2389_; 
lean_del_object(v___x_2371_);
v_k_2380_ = lean_ctor_get(v_a_2368_, 0);
v_isSharedCheck_2389_ = !lean_is_exclusive(v_a_2368_);
if (v_isSharedCheck_2389_ == 0)
{
v___x_2382_ = v_a_2368_;
v_isShared_2383_ = v_isSharedCheck_2389_;
goto v_resetjp_2381_;
}
else
{
lean_inc(v_k_2380_);
lean_dec(v_a_2368_);
v___x_2382_ = lean_box(0);
v_isShared_2383_ = v_isSharedCheck_2389_;
goto v_resetjp_2381_;
}
v_resetjp_2381_:
{
lean_object* v___x_2384_; lean_object* v___x_2385_; lean_object* v___x_2387_; 
v___x_2384_ = lean_nat_to_int(v_k_2380_);
v___x_2385_ = l_Int_pow(v___x_2384_, v_k_2369_);
lean_dec(v_k_2369_);
lean_dec(v___x_2384_);
if (v_isShared_2383_ == 0)
{
lean_ctor_set_tag(v___x_2382_, 0);
lean_ctor_set(v___x_2382_, 0, v___x_2385_);
v___x_2387_ = v___x_2382_;
goto v_reusejp_2386_;
}
else
{
lean_object* v_reuseFailAlloc_2388_; 
v_reuseFailAlloc_2388_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2388_, 0, v___x_2385_);
v___x_2387_ = v_reuseFailAlloc_2388_;
goto v_reusejp_2386_;
}
v_reusejp_2386_:
{
return v___x_2387_;
}
}
}
case 2:
{
lean_object* v_k_2390_; 
lean_del_object(v___x_2371_);
v_k_2390_ = lean_ctor_get(v_a_2368_, 0);
lean_inc(v_k_2390_);
lean_dec_ref_known(v_a_2368_, 1);
v_n_2374_ = v_k_2390_;
goto v___jp_2373_;
}
case 3:
{
lean_object* v_i_2391_; lean_object* v___x_2393_; 
v_i_2391_ = lean_ctor_get(v_a_2368_, 0);
lean_inc(v_i_2391_);
lean_dec_ref_known(v_a_2368_, 1);
if (v_isShared_2372_ == 0)
{
lean_ctor_set_tag(v___x_2371_, 0);
lean_ctor_set(v___x_2371_, 0, v_i_2391_);
v___x_2393_ = v___x_2371_;
goto v_reusejp_2392_;
}
else
{
lean_object* v_reuseFailAlloc_2397_; 
v_reuseFailAlloc_2397_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2397_, 0, v_i_2391_);
lean_ctor_set(v_reuseFailAlloc_2397_, 1, v_k_2369_);
v___x_2393_ = v_reuseFailAlloc_2397_;
goto v_reusejp_2392_;
}
v_reusejp_2392_:
{
lean_object* v___x_2394_; lean_object* v___x_2395_; lean_object* v___x_2396_; 
v___x_2394_ = lean_box(0);
v___x_2395_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2395_, 0, v___x_2393_);
lean_ctor_set(v___x_2395_, 1, v___x_2394_);
v___x_2396_ = l_Lean_Grind_CommRing_Poly_ofMon(v___x_2395_);
return v___x_2396_;
}
}
default: 
{
lean_object* v___x_2398_; lean_object* v___x_2399_; 
lean_del_object(v___x_2371_);
v___x_2398_ = l_Lean_Grind_CommRing_Expr_toPoly(v_a_2368_);
v___x_2399_ = l_Lean_Grind_CommRing_Poly_pow(v___x_2398_, v_k_2369_);
lean_dec(v_k_2369_);
return v___x_2399_;
}
}
}
else
{
lean_object* v___x_2400_; 
lean_del_object(v___x_2371_);
lean_dec(v_k_2369_);
lean_dec_ref(v_a_2368_);
v___x_2400_ = lean_obj_once(&l_Lean_Grind_CommRing_Poly_pow___closed__0, &l_Lean_Grind_CommRing_Poly_pow___closed__0_once, _init_l_Lean_Grind_CommRing_Poly_pow___closed__0);
return v___x_2400_;
}
v___jp_2373_:
{
lean_object* v___x_2375_; lean_object* v___x_2376_; 
v___x_2375_ = l_Int_pow(v_n_2374_, v_k_2369_);
lean_dec(v_k_2369_);
lean_dec(v_n_2374_);
v___x_2376_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2376_, 0, v___x_2375_);
return v___x_2376_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_degreeOf(lean_object* v_m_2402_, lean_object* v_x_2403_){
_start:
{
if (lean_obj_tag(v_m_2402_) == 0)
{
lean_object* v___x_2404_; 
v___x_2404_ = lean_unsigned_to_nat(0u);
return v___x_2404_;
}
else
{
lean_object* v_p_2405_; lean_object* v_m_2406_; lean_object* v_x_2407_; lean_object* v_k_2408_; uint8_t v___x_2409_; 
v_p_2405_ = lean_ctor_get(v_m_2402_, 0);
v_m_2406_ = lean_ctor_get(v_m_2402_, 1);
v_x_2407_ = lean_ctor_get(v_p_2405_, 0);
v_k_2408_ = lean_ctor_get(v_p_2405_, 1);
v___x_2409_ = lean_nat_dec_eq(v_x_2407_, v_x_2403_);
if (v___x_2409_ == 0)
{
v_m_2402_ = v_m_2406_;
goto _start;
}
else
{
lean_inc(v_k_2408_);
return v_k_2408_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_degreeOf___boxed(lean_object* v_m_2411_, lean_object* v_x_2412_){
_start:
{
lean_object* v_res_2413_; 
v_res_2413_ = l_Lean_Grind_CommRing_Mon_degreeOf(v_m_2411_, v_x_2412_);
lean_dec(v_x_2412_);
lean_dec(v_m_2411_);
return v_res_2413_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_cancelVar(lean_object* v_m_2414_, lean_object* v_x_2415_){
_start:
{
if (lean_obj_tag(v_m_2414_) == 0)
{
return v_m_2414_;
}
else
{
lean_object* v_p_2416_; lean_object* v_m_2417_; lean_object* v___x_2419_; uint8_t v_isShared_2420_; uint8_t v_isSharedCheck_2427_; 
v_p_2416_ = lean_ctor_get(v_m_2414_, 0);
v_m_2417_ = lean_ctor_get(v_m_2414_, 1);
v_isSharedCheck_2427_ = !lean_is_exclusive(v_m_2414_);
if (v_isSharedCheck_2427_ == 0)
{
v___x_2419_ = v_m_2414_;
v_isShared_2420_ = v_isSharedCheck_2427_;
goto v_resetjp_2418_;
}
else
{
lean_inc(v_m_2417_);
lean_inc(v_p_2416_);
lean_dec(v_m_2414_);
v___x_2419_ = lean_box(0);
v_isShared_2420_ = v_isSharedCheck_2427_;
goto v_resetjp_2418_;
}
v_resetjp_2418_:
{
lean_object* v_x_2421_; uint8_t v___x_2422_; 
v_x_2421_ = lean_ctor_get(v_p_2416_, 0);
v___x_2422_ = lean_nat_dec_eq(v_x_2421_, v_x_2415_);
if (v___x_2422_ == 0)
{
lean_object* v___x_2423_; lean_object* v___x_2425_; 
v___x_2423_ = l_Lean_Grind_CommRing_Mon_cancelVar(v_m_2417_, v_x_2415_);
if (v_isShared_2420_ == 0)
{
lean_ctor_set(v___x_2419_, 1, v___x_2423_);
v___x_2425_ = v___x_2419_;
goto v_reusejp_2424_;
}
else
{
lean_object* v_reuseFailAlloc_2426_; 
v_reuseFailAlloc_2426_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2426_, 0, v_p_2416_);
lean_ctor_set(v_reuseFailAlloc_2426_, 1, v___x_2423_);
v___x_2425_ = v_reuseFailAlloc_2426_;
goto v_reusejp_2424_;
}
v_reusejp_2424_:
{
return v___x_2425_;
}
}
else
{
lean_del_object(v___x_2419_);
lean_dec_ref(v_p_2416_);
return v_m_2417_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_cancelVar___boxed(lean_object* v_m_2428_, lean_object* v_x_2429_){
_start:
{
lean_object* v_res_2430_; 
v_res_2430_ = l_Lean_Grind_CommRing_Mon_cancelVar(v_m_2428_, v_x_2429_);
lean_dec(v_x_2429_);
return v_res_2430_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_cancelVar_x27(lean_object* v_c_2431_, lean_object* v_x_2432_, lean_object* v_p_2433_, lean_object* v_acc_2434_){
_start:
{
if (lean_obj_tag(v_p_2433_) == 0)
{
lean_object* v_k_2435_; lean_object* v___x_2436_; 
v_k_2435_ = lean_ctor_get(v_p_2433_, 0);
lean_inc(v_k_2435_);
lean_dec_ref_known(v_p_2433_, 1);
v___x_2436_ = l_Lean_Grind_CommRing_Poly_addConst(v_acc_2434_, v_k_2435_);
lean_dec(v_k_2435_);
return v___x_2436_;
}
else
{
lean_object* v_k_2437_; lean_object* v_v_2438_; lean_object* v_p_2439_; lean_object* v_n_2443_; lean_object* v___x_2444_; uint8_t v___x_2445_; 
v_k_2437_ = lean_ctor_get(v_p_2433_, 0);
lean_inc(v_k_2437_);
v_v_2438_ = lean_ctor_get(v_p_2433_, 1);
lean_inc(v_v_2438_);
v_p_2439_ = lean_ctor_get(v_p_2433_, 2);
lean_inc_ref(v_p_2439_);
lean_dec_ref_known(v_p_2433_, 3);
v_n_2443_ = l_Lean_Grind_CommRing_Mon_degreeOf(v_v_2438_, v_x_2432_);
v___x_2444_ = lean_unsigned_to_nat(0u);
v___x_2445_ = lean_nat_dec_lt(v___x_2444_, v_n_2443_);
if (v___x_2445_ == 0)
{
lean_dec(v_n_2443_);
goto v___jp_2440_;
}
else
{
lean_object* v___x_2446_; lean_object* v___x_2447_; lean_object* v___x_2448_; uint8_t v___x_2449_; 
v___x_2446_ = l_Int_pow(v_c_2431_, v_n_2443_);
lean_dec(v_n_2443_);
v___x_2447_ = lean_int_emod(v_k_2437_, v___x_2446_);
v___x_2448_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_2449_ = lean_int_dec_eq(v___x_2447_, v___x_2448_);
lean_dec(v___x_2447_);
if (v___x_2449_ == 0)
{
lean_dec(v___x_2446_);
goto v___jp_2440_;
}
else
{
lean_object* v___x_2450_; lean_object* v___x_2451_; lean_object* v___x_2452_; 
v___x_2450_ = lean_int_ediv(v_k_2437_, v___x_2446_);
lean_dec(v___x_2446_);
lean_dec(v_k_2437_);
v___x_2451_ = l_Lean_Grind_CommRing_Mon_cancelVar(v_v_2438_, v_x_2432_);
v___x_2452_ = l_Lean_Grind_CommRing_Poly_insert(v___x_2450_, v___x_2451_, v_acc_2434_);
v_p_2433_ = v_p_2439_;
v_acc_2434_ = v___x_2452_;
goto _start;
}
}
v___jp_2440_:
{
lean_object* v___x_2441_; 
v___x_2441_ = l_Lean_Grind_CommRing_Poly_insert(v_k_2437_, v_v_2438_, v_acc_2434_);
v_p_2433_ = v_p_2439_;
v_acc_2434_ = v___x_2441_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_cancelVar_x27___boxed(lean_object* v_c_2454_, lean_object* v_x_2455_, lean_object* v_p_2456_, lean_object* v_acc_2457_){
_start:
{
lean_object* v_res_2458_; 
v_res_2458_ = l_Lean_Grind_CommRing_Poly_cancelVar_x27(v_c_2454_, v_x_2455_, v_p_2456_, v_acc_2457_);
lean_dec(v_x_2455_);
lean_dec(v_c_2454_);
return v_res_2458_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_cancelVar(lean_object* v_c_2459_, lean_object* v_x_2460_, lean_object* v_p_2461_){
_start:
{
lean_object* v___x_2462_; lean_object* v___x_2463_; 
v___x_2462_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
v___x_2463_ = l_Lean_Grind_CommRing_Poly_cancelVar_x27(v_c_2459_, v_x_2460_, v_p_2461_, v___x_2462_);
return v___x_2463_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_cancelVar___boxed(lean_object* v_c_2464_, lean_object* v_x_2465_, lean_object* v_p_2466_){
_start:
{
lean_object* v_res_2467_; 
v_res_2467_ = l_Lean_Grind_CommRing_Poly_cancelVar(v_c_2464_, v_x_2465_, v_p_2466_);
lean_dec(v_x_2465_);
lean_dec(v_c_2464_);
return v_res_2467_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_gcdCoeffs_go(lean_object* v_p_2468_, lean_object* v_acc_2469_){
_start:
{
lean_object* v___x_2470_; uint8_t v___x_2471_; 
v___x_2470_ = lean_unsigned_to_nat(1u);
v___x_2471_ = lean_nat_dec_eq(v_acc_2469_, v___x_2470_);
if (v___x_2471_ == 0)
{
if (lean_obj_tag(v_p_2468_) == 0)
{
lean_object* v_k_2472_; lean_object* v___x_2473_; lean_object* v___x_2474_; 
v_k_2472_ = lean_ctor_get(v_p_2468_, 0);
v___x_2473_ = lean_nat_abs(v_k_2472_);
v___x_2474_ = lean_nat_gcd(v_acc_2469_, v___x_2473_);
lean_dec(v___x_2473_);
lean_dec(v_acc_2469_);
return v___x_2474_;
}
else
{
lean_object* v_k_2475_; lean_object* v_p_2476_; lean_object* v___x_2477_; lean_object* v___x_2478_; 
v_k_2475_ = lean_ctor_get(v_p_2468_, 0);
v_p_2476_ = lean_ctor_get(v_p_2468_, 2);
v___x_2477_ = lean_nat_abs(v_k_2475_);
v___x_2478_ = lean_nat_gcd(v_acc_2469_, v___x_2477_);
lean_dec(v___x_2477_);
lean_dec(v_acc_2469_);
v_p_2468_ = v_p_2476_;
v_acc_2469_ = v___x_2478_;
goto _start;
}
}
else
{
return v_acc_2469_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_gcdCoeffs_go___boxed(lean_object* v_p_2480_, lean_object* v_acc_2481_){
_start:
{
lean_object* v_res_2482_; 
v_res_2482_ = l_Lean_Grind_CommRing_Poly_gcdCoeffs_go(v_p_2480_, v_acc_2481_);
lean_dec_ref(v_p_2480_);
return v_res_2482_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_gcdCoeffs(lean_object* v_x_2483_){
_start:
{
if (lean_obj_tag(v_x_2483_) == 0)
{
lean_object* v_k_2484_; lean_object* v___x_2485_; 
v_k_2484_ = lean_ctor_get(v_x_2483_, 0);
v___x_2485_ = lean_nat_abs(v_k_2484_);
return v___x_2485_;
}
else
{
lean_object* v_k_2486_; lean_object* v_p_2487_; lean_object* v___x_2488_; lean_object* v___x_2489_; 
v_k_2486_ = lean_ctor_get(v_x_2483_, 0);
v_p_2487_ = lean_ctor_get(v_x_2483_, 2);
v___x_2488_ = lean_nat_abs(v_k_2486_);
v___x_2489_ = l_Lean_Grind_CommRing_Poly_gcdCoeffs_go(v_p_2487_, v___x_2488_);
return v___x_2489_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_gcdCoeffs___boxed(lean_object* v_x_2490_){
_start:
{
lean_object* v_res_2491_; 
v_res_2491_ = l_Lean_Grind_CommRing_Poly_gcdCoeffs(v_x_2490_);
lean_dec_ref(v_x_2490_);
return v_res_2491_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_divConst(lean_object* v_p_2492_, lean_object* v_a_2493_){
_start:
{
if (lean_obj_tag(v_p_2492_) == 0)
{
lean_object* v_k_2494_; lean_object* v___x_2496_; uint8_t v_isShared_2497_; uint8_t v_isSharedCheck_2502_; 
v_k_2494_ = lean_ctor_get(v_p_2492_, 0);
v_isSharedCheck_2502_ = !lean_is_exclusive(v_p_2492_);
if (v_isSharedCheck_2502_ == 0)
{
v___x_2496_ = v_p_2492_;
v_isShared_2497_ = v_isSharedCheck_2502_;
goto v_resetjp_2495_;
}
else
{
lean_inc(v_k_2494_);
lean_dec(v_p_2492_);
v___x_2496_ = lean_box(0);
v_isShared_2497_ = v_isSharedCheck_2502_;
goto v_resetjp_2495_;
}
v_resetjp_2495_:
{
lean_object* v___x_2498_; lean_object* v___x_2500_; 
v___x_2498_ = lean_int_ediv(v_k_2494_, v_a_2493_);
lean_dec(v_k_2494_);
if (v_isShared_2497_ == 0)
{
lean_ctor_set(v___x_2496_, 0, v___x_2498_);
v___x_2500_ = v___x_2496_;
goto v_reusejp_2499_;
}
else
{
lean_object* v_reuseFailAlloc_2501_; 
v_reuseFailAlloc_2501_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2501_, 0, v___x_2498_);
v___x_2500_ = v_reuseFailAlloc_2501_;
goto v_reusejp_2499_;
}
v_reusejp_2499_:
{
return v___x_2500_;
}
}
}
else
{
lean_object* v_k_2503_; lean_object* v_v_2504_; lean_object* v_p_2505_; lean_object* v___x_2507_; uint8_t v_isShared_2508_; uint8_t v_isSharedCheck_2514_; 
v_k_2503_ = lean_ctor_get(v_p_2492_, 0);
v_v_2504_ = lean_ctor_get(v_p_2492_, 1);
v_p_2505_ = lean_ctor_get(v_p_2492_, 2);
v_isSharedCheck_2514_ = !lean_is_exclusive(v_p_2492_);
if (v_isSharedCheck_2514_ == 0)
{
v___x_2507_ = v_p_2492_;
v_isShared_2508_ = v_isSharedCheck_2514_;
goto v_resetjp_2506_;
}
else
{
lean_inc(v_p_2505_);
lean_inc(v_v_2504_);
lean_inc(v_k_2503_);
lean_dec(v_p_2492_);
v___x_2507_ = lean_box(0);
v_isShared_2508_ = v_isSharedCheck_2514_;
goto v_resetjp_2506_;
}
v_resetjp_2506_:
{
lean_object* v___x_2509_; lean_object* v___x_2510_; lean_object* v___x_2512_; 
v___x_2509_ = lean_int_ediv(v_k_2503_, v_a_2493_);
lean_dec(v_k_2503_);
v___x_2510_ = l_Lean_Grind_CommRing_Poly_divConst(v_p_2505_, v_a_2493_);
if (v_isShared_2508_ == 0)
{
lean_ctor_set(v___x_2507_, 2, v___x_2510_);
lean_ctor_set(v___x_2507_, 0, v___x_2509_);
v___x_2512_ = v___x_2507_;
goto v_reusejp_2511_;
}
else
{
lean_object* v_reuseFailAlloc_2513_; 
v_reuseFailAlloc_2513_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2513_, 0, v___x_2509_);
lean_ctor_set(v_reuseFailAlloc_2513_, 1, v_v_2504_);
lean_ctor_set(v_reuseFailAlloc_2513_, 2, v___x_2510_);
v___x_2512_ = v_reuseFailAlloc_2513_;
goto v_reusejp_2511_;
}
v_reusejp_2511_:
{
return v___x_2512_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_divConst___boxed(lean_object* v_p_2515_, lean_object* v_a_2516_){
_start:
{
lean_object* v_res_2517_; 
v_res_2517_ = l_Lean_Grind_CommRing_Poly_divConst(v_p_2515_, v_a_2516_);
lean_dec(v_a_2516_);
return v_res_2517_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_maxDegreeOf_go(lean_object* v_x_2518_, lean_object* v_p_2519_, lean_object* v_max_2520_){
_start:
{
if (lean_obj_tag(v_p_2519_) == 0)
{
return v_max_2520_;
}
else
{
lean_object* v_v_2521_; lean_object* v_p_2522_; lean_object* v___x_2523_; uint8_t v___x_2524_; 
v_v_2521_ = lean_ctor_get(v_p_2519_, 1);
v_p_2522_ = lean_ctor_get(v_p_2519_, 2);
v___x_2523_ = l_Lean_Grind_CommRing_Mon_degreeOf(v_v_2521_, v_x_2518_);
v___x_2524_ = lean_nat_dec_le(v_max_2520_, v___x_2523_);
if (v___x_2524_ == 0)
{
lean_dec(v___x_2523_);
v_p_2519_ = v_p_2522_;
goto _start;
}
else
{
lean_dec(v_max_2520_);
v_p_2519_ = v_p_2522_;
v_max_2520_ = v___x_2523_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_maxDegreeOf_go___boxed(lean_object* v_x_2527_, lean_object* v_p_2528_, lean_object* v_max_2529_){
_start:
{
lean_object* v_res_2530_; 
v_res_2530_ = l_Lean_Grind_CommRing_Poly_maxDegreeOf_go(v_x_2527_, v_p_2528_, v_max_2529_);
lean_dec_ref(v_p_2528_);
lean_dec(v_x_2527_);
return v_res_2530_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_maxDegreeOf(lean_object* v_p_2531_, lean_object* v_x_2532_){
_start:
{
lean_object* v___x_2533_; lean_object* v___x_2534_; 
v___x_2533_ = lean_unsigned_to_nat(0u);
v___x_2534_ = l_Lean_Grind_CommRing_Poly_maxDegreeOf_go(v_x_2532_, v_p_2531_, v___x_2533_);
return v___x_2534_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_maxDegreeOf___boxed(lean_object* v_p_2535_, lean_object* v_x_2536_){
_start:
{
lean_object* v_res_2537_; 
v_res_2537_ = l_Lean_Grind_CommRing_Poly_maxDegreeOf(v_p_2535_, v_x_2536_);
lean_dec(v_x_2536_);
lean_dec_ref(v_p_2535_);
return v_res_2537_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_toPoly__nc(lean_object* v_x_2538_){
_start:
{
switch(lean_obj_tag(v_x_2538_))
{
case 0:
{
lean_object* v_k_2539_; lean_object* v___x_2541_; uint8_t v_isShared_2542_; uint8_t v_isSharedCheck_2546_; 
v_k_2539_ = lean_ctor_get(v_x_2538_, 0);
v_isSharedCheck_2546_ = !lean_is_exclusive(v_x_2538_);
if (v_isSharedCheck_2546_ == 0)
{
v___x_2541_ = v_x_2538_;
v_isShared_2542_ = v_isSharedCheck_2546_;
goto v_resetjp_2540_;
}
else
{
lean_inc(v_k_2539_);
lean_dec(v_x_2538_);
v___x_2541_ = lean_box(0);
v_isShared_2542_ = v_isSharedCheck_2546_;
goto v_resetjp_2540_;
}
v_resetjp_2540_:
{
lean_object* v___x_2544_; 
if (v_isShared_2542_ == 0)
{
v___x_2544_ = v___x_2541_;
goto v_reusejp_2543_;
}
else
{
lean_object* v_reuseFailAlloc_2545_; 
v_reuseFailAlloc_2545_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2545_, 0, v_k_2539_);
v___x_2544_ = v_reuseFailAlloc_2545_;
goto v_reusejp_2543_;
}
v_reusejp_2543_:
{
return v___x_2544_;
}
}
}
case 1:
{
lean_object* v_k_2547_; lean_object* v___x_2549_; uint8_t v_isShared_2550_; uint8_t v_isSharedCheck_2555_; 
v_k_2547_ = lean_ctor_get(v_x_2538_, 0);
v_isSharedCheck_2555_ = !lean_is_exclusive(v_x_2538_);
if (v_isSharedCheck_2555_ == 0)
{
v___x_2549_ = v_x_2538_;
v_isShared_2550_ = v_isSharedCheck_2555_;
goto v_resetjp_2548_;
}
else
{
lean_inc(v_k_2547_);
lean_dec(v_x_2538_);
v___x_2549_ = lean_box(0);
v_isShared_2550_ = v_isSharedCheck_2555_;
goto v_resetjp_2548_;
}
v_resetjp_2548_:
{
lean_object* v___x_2551_; lean_object* v___x_2553_; 
v___x_2551_ = lean_nat_to_int(v_k_2547_);
if (v_isShared_2550_ == 0)
{
lean_ctor_set_tag(v___x_2549_, 0);
lean_ctor_set(v___x_2549_, 0, v___x_2551_);
v___x_2553_ = v___x_2549_;
goto v_reusejp_2552_;
}
else
{
lean_object* v_reuseFailAlloc_2554_; 
v_reuseFailAlloc_2554_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2554_, 0, v___x_2551_);
v___x_2553_ = v_reuseFailAlloc_2554_;
goto v_reusejp_2552_;
}
v_reusejp_2552_:
{
return v___x_2553_;
}
}
}
case 2:
{
lean_object* v_k_2556_; lean_object* v___x_2558_; uint8_t v_isShared_2559_; uint8_t v_isSharedCheck_2563_; 
v_k_2556_ = lean_ctor_get(v_x_2538_, 0);
v_isSharedCheck_2563_ = !lean_is_exclusive(v_x_2538_);
if (v_isSharedCheck_2563_ == 0)
{
v___x_2558_ = v_x_2538_;
v_isShared_2559_ = v_isSharedCheck_2563_;
goto v_resetjp_2557_;
}
else
{
lean_inc(v_k_2556_);
lean_dec(v_x_2538_);
v___x_2558_ = lean_box(0);
v_isShared_2559_ = v_isSharedCheck_2563_;
goto v_resetjp_2557_;
}
v_resetjp_2557_:
{
lean_object* v___x_2561_; 
if (v_isShared_2559_ == 0)
{
lean_ctor_set_tag(v___x_2558_, 0);
v___x_2561_ = v___x_2558_;
goto v_reusejp_2560_;
}
else
{
lean_object* v_reuseFailAlloc_2562_; 
v_reuseFailAlloc_2562_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2562_, 0, v_k_2556_);
v___x_2561_ = v_reuseFailAlloc_2562_;
goto v_reusejp_2560_;
}
v_reusejp_2560_:
{
return v___x_2561_;
}
}
}
case 3:
{
lean_object* v_i_2564_; lean_object* v___x_2565_; 
v_i_2564_ = lean_ctor_get(v_x_2538_, 0);
lean_inc(v_i_2564_);
lean_dec_ref_known(v_x_2538_, 1);
v___x_2565_ = l_Lean_Grind_CommRing_Poly_ofVar(v_i_2564_);
return v___x_2565_;
}
case 4:
{
lean_object* v_a_2566_; lean_object* v___x_2567_; lean_object* v___x_2568_; lean_object* v___x_2569_; 
v_a_2566_ = lean_ctor_get(v_x_2538_, 0);
lean_inc_ref(v_a_2566_);
lean_dec_ref_known(v_x_2538_, 1);
v___x_2567_ = lean_obj_once(&l_Lean_Grind_CommRing_Expr_toPoly___closed__0, &l_Lean_Grind_CommRing_Expr_toPoly___closed__0_once, _init_l_Lean_Grind_CommRing_Expr_toPoly___closed__0);
v___x_2568_ = l_Lean_Grind_CommRing_Expr_toPoly__nc(v_a_2566_);
v___x_2569_ = l_Lean_Grind_CommRing_Poly_mulConst(v___x_2567_, v___x_2568_);
return v___x_2569_;
}
case 5:
{
lean_object* v_a_2570_; lean_object* v_b_2571_; lean_object* v___x_2572_; lean_object* v___x_2573_; lean_object* v___x_2574_; 
v_a_2570_ = lean_ctor_get(v_x_2538_, 0);
lean_inc_ref(v_a_2570_);
v_b_2571_ = lean_ctor_get(v_x_2538_, 1);
lean_inc_ref(v_b_2571_);
lean_dec_ref_known(v_x_2538_, 2);
v___x_2572_ = l_Lean_Grind_CommRing_Expr_toPoly__nc(v_a_2570_);
v___x_2573_ = l_Lean_Grind_CommRing_Expr_toPoly__nc(v_b_2571_);
v___x_2574_ = l_Lean_Grind_CommRing_Poly_combine(v___x_2572_, v___x_2573_);
return v___x_2574_;
}
case 6:
{
lean_object* v_a_2575_; lean_object* v_b_2576_; lean_object* v___x_2577_; lean_object* v___x_2578_; lean_object* v___x_2579_; lean_object* v___x_2580_; lean_object* v___x_2581_; 
v_a_2575_ = lean_ctor_get(v_x_2538_, 0);
lean_inc_ref(v_a_2575_);
v_b_2576_ = lean_ctor_get(v_x_2538_, 1);
lean_inc_ref(v_b_2576_);
lean_dec_ref_known(v_x_2538_, 2);
v___x_2577_ = l_Lean_Grind_CommRing_Expr_toPoly__nc(v_a_2575_);
v___x_2578_ = lean_obj_once(&l_Lean_Grind_CommRing_Expr_toPoly___closed__0, &l_Lean_Grind_CommRing_Expr_toPoly___closed__0_once, _init_l_Lean_Grind_CommRing_Expr_toPoly___closed__0);
v___x_2579_ = l_Lean_Grind_CommRing_Expr_toPoly__nc(v_b_2576_);
v___x_2580_ = l_Lean_Grind_CommRing_Poly_mulConst(v___x_2578_, v___x_2579_);
v___x_2581_ = l_Lean_Grind_CommRing_Poly_combine(v___x_2577_, v___x_2580_);
return v___x_2581_;
}
case 7:
{
lean_object* v_a_2582_; lean_object* v_b_2583_; lean_object* v___x_2584_; lean_object* v___x_2585_; lean_object* v___x_2586_; 
v_a_2582_ = lean_ctor_get(v_x_2538_, 0);
lean_inc_ref(v_a_2582_);
v_b_2583_ = lean_ctor_get(v_x_2538_, 1);
lean_inc_ref(v_b_2583_);
lean_dec_ref_known(v_x_2538_, 2);
v___x_2584_ = l_Lean_Grind_CommRing_Expr_toPoly__nc(v_a_2582_);
v___x_2585_ = l_Lean_Grind_CommRing_Expr_toPoly__nc(v_b_2583_);
v___x_2586_ = l_Lean_Grind_CommRing_Poly_mul__nc(v___x_2584_, v___x_2585_);
return v___x_2586_;
}
default: 
{
lean_object* v_a_2587_; lean_object* v_k_2588_; lean_object* v___x_2590_; uint8_t v_isShared_2591_; uint8_t v_isSharedCheck_2620_; 
v_a_2587_ = lean_ctor_get(v_x_2538_, 0);
v_k_2588_ = lean_ctor_get(v_x_2538_, 1);
v_isSharedCheck_2620_ = !lean_is_exclusive(v_x_2538_);
if (v_isSharedCheck_2620_ == 0)
{
v___x_2590_ = v_x_2538_;
v_isShared_2591_ = v_isSharedCheck_2620_;
goto v_resetjp_2589_;
}
else
{
lean_inc(v_k_2588_);
lean_inc(v_a_2587_);
lean_dec(v_x_2538_);
v___x_2590_ = lean_box(0);
v_isShared_2591_ = v_isSharedCheck_2620_;
goto v_resetjp_2589_;
}
v_resetjp_2589_:
{
lean_object* v_n_2593_; lean_object* v___x_2596_; uint8_t v___x_2597_; 
v___x_2596_ = lean_unsigned_to_nat(0u);
v___x_2597_ = lean_nat_dec_eq(v_k_2588_, v___x_2596_);
if (v___x_2597_ == 0)
{
switch(lean_obj_tag(v_a_2587_))
{
case 0:
{
lean_object* v_k_2598_; 
lean_del_object(v___x_2590_);
v_k_2598_ = lean_ctor_get(v_a_2587_, 0);
lean_inc(v_k_2598_);
lean_dec_ref_known(v_a_2587_, 1);
v_n_2593_ = v_k_2598_;
goto v___jp_2592_;
}
case 1:
{
lean_object* v_k_2599_; lean_object* v___x_2601_; uint8_t v_isShared_2602_; uint8_t v_isSharedCheck_2608_; 
lean_del_object(v___x_2590_);
v_k_2599_ = lean_ctor_get(v_a_2587_, 0);
v_isSharedCheck_2608_ = !lean_is_exclusive(v_a_2587_);
if (v_isSharedCheck_2608_ == 0)
{
v___x_2601_ = v_a_2587_;
v_isShared_2602_ = v_isSharedCheck_2608_;
goto v_resetjp_2600_;
}
else
{
lean_inc(v_k_2599_);
lean_dec(v_a_2587_);
v___x_2601_ = lean_box(0);
v_isShared_2602_ = v_isSharedCheck_2608_;
goto v_resetjp_2600_;
}
v_resetjp_2600_:
{
lean_object* v___x_2603_; lean_object* v___x_2604_; lean_object* v___x_2606_; 
v___x_2603_ = lean_nat_to_int(v_k_2599_);
v___x_2604_ = l_Int_pow(v___x_2603_, v_k_2588_);
lean_dec(v_k_2588_);
lean_dec(v___x_2603_);
if (v_isShared_2602_ == 0)
{
lean_ctor_set_tag(v___x_2601_, 0);
lean_ctor_set(v___x_2601_, 0, v___x_2604_);
v___x_2606_ = v___x_2601_;
goto v_reusejp_2605_;
}
else
{
lean_object* v_reuseFailAlloc_2607_; 
v_reuseFailAlloc_2607_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2607_, 0, v___x_2604_);
v___x_2606_ = v_reuseFailAlloc_2607_;
goto v_reusejp_2605_;
}
v_reusejp_2605_:
{
return v___x_2606_;
}
}
}
case 2:
{
lean_object* v_k_2609_; 
lean_del_object(v___x_2590_);
v_k_2609_ = lean_ctor_get(v_a_2587_, 0);
lean_inc(v_k_2609_);
lean_dec_ref_known(v_a_2587_, 1);
v_n_2593_ = v_k_2609_;
goto v___jp_2592_;
}
case 3:
{
lean_object* v_i_2610_; lean_object* v___x_2612_; 
v_i_2610_ = lean_ctor_get(v_a_2587_, 0);
lean_inc(v_i_2610_);
lean_dec_ref_known(v_a_2587_, 1);
if (v_isShared_2591_ == 0)
{
lean_ctor_set_tag(v___x_2590_, 0);
lean_ctor_set(v___x_2590_, 0, v_i_2610_);
v___x_2612_ = v___x_2590_;
goto v_reusejp_2611_;
}
else
{
lean_object* v_reuseFailAlloc_2616_; 
v_reuseFailAlloc_2616_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2616_, 0, v_i_2610_);
lean_ctor_set(v_reuseFailAlloc_2616_, 1, v_k_2588_);
v___x_2612_ = v_reuseFailAlloc_2616_;
goto v_reusejp_2611_;
}
v_reusejp_2611_:
{
lean_object* v___x_2613_; lean_object* v___x_2614_; lean_object* v___x_2615_; 
v___x_2613_ = lean_box(0);
v___x_2614_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2614_, 0, v___x_2612_);
lean_ctor_set(v___x_2614_, 1, v___x_2613_);
v___x_2615_ = l_Lean_Grind_CommRing_Poly_ofMon(v___x_2614_);
return v___x_2615_;
}
}
default: 
{
lean_object* v___x_2617_; lean_object* v___x_2618_; 
lean_del_object(v___x_2590_);
v___x_2617_ = l_Lean_Grind_CommRing_Expr_toPoly__nc(v_a_2587_);
v___x_2618_ = l_Lean_Grind_CommRing_Poly_pow__nc(v___x_2617_, v_k_2588_);
lean_dec(v_k_2588_);
return v___x_2618_;
}
}
}
else
{
lean_object* v___x_2619_; 
lean_del_object(v___x_2590_);
lean_dec(v_k_2588_);
lean_dec_ref(v_a_2587_);
v___x_2619_ = lean_obj_once(&l_Lean_Grind_CommRing_Poly_pow___closed__0, &l_Lean_Grind_CommRing_Poly_pow___closed__0_once, _init_l_Lean_Grind_CommRing_Poly_pow___closed__0);
return v___x_2619_;
}
v___jp_2592_:
{
lean_object* v___x_2594_; lean_object* v___x_2595_; 
v___x_2594_ = l_Int_pow(v_n_2593_, v_k_2588_);
lean_dec(v_k_2588_);
lean_dec(v_n_2593_);
v___x_2595_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2595_, 0, v___x_2594_);
return v___x_2595_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_normEq0(lean_object* v_p_2621_, lean_object* v_c_2622_){
_start:
{
if (lean_obj_tag(v_p_2621_) == 0)
{
lean_object* v_k_2623_; lean_object* v___x_2624_; lean_object* v___x_2625_; lean_object* v___x_2626_; uint8_t v___x_2627_; 
v_k_2623_ = lean_ctor_get(v_p_2621_, 0);
v___x_2624_ = lean_nat_to_int(v_c_2622_);
v___x_2625_ = lean_int_emod(v_k_2623_, v___x_2624_);
lean_dec(v___x_2624_);
v___x_2626_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_2627_ = lean_int_dec_eq(v___x_2625_, v___x_2626_);
lean_dec(v___x_2625_);
if (v___x_2627_ == 0)
{
return v_p_2621_;
}
else
{
lean_object* v___x_2628_; 
lean_dec_ref_known(v_p_2621_, 1);
v___x_2628_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
return v___x_2628_;
}
}
else
{
lean_object* v_k_2629_; lean_object* v_v_2630_; lean_object* v_p_2631_; lean_object* v___x_2633_; uint8_t v_isShared_2634_; uint8_t v_isSharedCheck_2644_; 
v_k_2629_ = lean_ctor_get(v_p_2621_, 0);
v_v_2630_ = lean_ctor_get(v_p_2621_, 1);
v_p_2631_ = lean_ctor_get(v_p_2621_, 2);
v_isSharedCheck_2644_ = !lean_is_exclusive(v_p_2621_);
if (v_isSharedCheck_2644_ == 0)
{
v___x_2633_ = v_p_2621_;
v_isShared_2634_ = v_isSharedCheck_2644_;
goto v_resetjp_2632_;
}
else
{
lean_inc(v_p_2631_);
lean_inc(v_v_2630_);
lean_inc(v_k_2629_);
lean_dec(v_p_2621_);
v___x_2633_ = lean_box(0);
v_isShared_2634_ = v_isSharedCheck_2644_;
goto v_resetjp_2632_;
}
v_resetjp_2632_:
{
lean_object* v___x_2635_; lean_object* v___x_2636_; lean_object* v___x_2637_; uint8_t v___x_2638_; 
lean_inc(v_c_2622_);
v___x_2635_ = lean_nat_to_int(v_c_2622_);
v___x_2636_ = lean_int_emod(v_k_2629_, v___x_2635_);
lean_dec(v___x_2635_);
v___x_2637_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_2638_ = lean_int_dec_eq(v___x_2636_, v___x_2637_);
lean_dec(v___x_2636_);
if (v___x_2638_ == 0)
{
lean_object* v___x_2639_; lean_object* v___x_2641_; 
v___x_2639_ = l_Lean_Grind_CommRing_Poly_normEq0(v_p_2631_, v_c_2622_);
if (v_isShared_2634_ == 0)
{
lean_ctor_set(v___x_2633_, 2, v___x_2639_);
v___x_2641_ = v___x_2633_;
goto v_reusejp_2640_;
}
else
{
lean_object* v_reuseFailAlloc_2642_; 
v_reuseFailAlloc_2642_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2642_, 0, v_k_2629_);
lean_ctor_set(v_reuseFailAlloc_2642_, 1, v_v_2630_);
lean_ctor_set(v_reuseFailAlloc_2642_, 2, v___x_2639_);
v___x_2641_ = v_reuseFailAlloc_2642_;
goto v_reusejp_2640_;
}
v_reusejp_2640_:
{
return v___x_2641_;
}
}
else
{
lean_del_object(v___x_2633_);
lean_dec(v_v_2630_);
lean_dec(v_k_2629_);
v_p_2621_ = v_p_2631_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_addConstC(lean_object* v_p_2645_, lean_object* v_k_2646_, lean_object* v_c_2647_){
_start:
{
if (lean_obj_tag(v_p_2645_) == 0)
{
lean_object* v_k_2648_; lean_object* v___x_2650_; uint8_t v_isShared_2651_; uint8_t v_isSharedCheck_2658_; 
v_k_2648_ = lean_ctor_get(v_p_2645_, 0);
v_isSharedCheck_2658_ = !lean_is_exclusive(v_p_2645_);
if (v_isSharedCheck_2658_ == 0)
{
v___x_2650_ = v_p_2645_;
v_isShared_2651_ = v_isSharedCheck_2658_;
goto v_resetjp_2649_;
}
else
{
lean_inc(v_k_2648_);
lean_dec(v_p_2645_);
v___x_2650_ = lean_box(0);
v_isShared_2651_ = v_isSharedCheck_2658_;
goto v_resetjp_2649_;
}
v_resetjp_2649_:
{
lean_object* v___x_2652_; lean_object* v___x_2653_; lean_object* v___x_2654_; lean_object* v___x_2656_; 
v___x_2652_ = lean_int_add(v_k_2648_, v_k_2646_);
lean_dec(v_k_2648_);
v___x_2653_ = lean_nat_to_int(v_c_2647_);
v___x_2654_ = lean_int_emod(v___x_2652_, v___x_2653_);
lean_dec(v___x_2653_);
lean_dec(v___x_2652_);
if (v_isShared_2651_ == 0)
{
lean_ctor_set(v___x_2650_, 0, v___x_2654_);
v___x_2656_ = v___x_2650_;
goto v_reusejp_2655_;
}
else
{
lean_object* v_reuseFailAlloc_2657_; 
v_reuseFailAlloc_2657_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2657_, 0, v___x_2654_);
v___x_2656_ = v_reuseFailAlloc_2657_;
goto v_reusejp_2655_;
}
v_reusejp_2655_:
{
return v___x_2656_;
}
}
}
else
{
lean_object* v_k_2659_; lean_object* v_v_2660_; lean_object* v_p_2661_; lean_object* v___x_2663_; uint8_t v_isShared_2664_; uint8_t v_isSharedCheck_2669_; 
v_k_2659_ = lean_ctor_get(v_p_2645_, 0);
v_v_2660_ = lean_ctor_get(v_p_2645_, 1);
v_p_2661_ = lean_ctor_get(v_p_2645_, 2);
v_isSharedCheck_2669_ = !lean_is_exclusive(v_p_2645_);
if (v_isSharedCheck_2669_ == 0)
{
v___x_2663_ = v_p_2645_;
v_isShared_2664_ = v_isSharedCheck_2669_;
goto v_resetjp_2662_;
}
else
{
lean_inc(v_p_2661_);
lean_inc(v_v_2660_);
lean_inc(v_k_2659_);
lean_dec(v_p_2645_);
v___x_2663_ = lean_box(0);
v_isShared_2664_ = v_isSharedCheck_2669_;
goto v_resetjp_2662_;
}
v_resetjp_2662_:
{
lean_object* v___x_2665_; lean_object* v___x_2667_; 
v___x_2665_ = l_Lean_Grind_CommRing_Poly_addConstC(v_p_2661_, v_k_2646_, v_c_2647_);
if (v_isShared_2664_ == 0)
{
lean_ctor_set(v___x_2663_, 2, v___x_2665_);
v___x_2667_ = v___x_2663_;
goto v_reusejp_2666_;
}
else
{
lean_object* v_reuseFailAlloc_2668_; 
v_reuseFailAlloc_2668_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2668_, 0, v_k_2659_);
lean_ctor_set(v_reuseFailAlloc_2668_, 1, v_v_2660_);
lean_ctor_set(v_reuseFailAlloc_2668_, 2, v___x_2665_);
v___x_2667_ = v_reuseFailAlloc_2668_;
goto v_reusejp_2666_;
}
v_reusejp_2666_:
{
return v___x_2667_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_addConstC___boxed(lean_object* v_p_2670_, lean_object* v_k_2671_, lean_object* v_c_2672_){
_start:
{
lean_object* v_res_2673_; 
v_res_2673_ = l_Lean_Grind_CommRing_Poly_addConstC(v_p_2670_, v_k_2671_, v_c_2672_);
lean_dec(v_k_2671_);
return v_res_2673_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_insertC_go(lean_object* v_m_2674_, lean_object* v_c_2675_, lean_object* v_k_2676_, lean_object* v_a_2677_){
_start:
{
if (lean_obj_tag(v_a_2677_) == 0)
{
lean_object* v___x_2678_; 
lean_dec(v_c_2675_);
v___x_2678_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2678_, 0, v_k_2676_);
lean_ctor_set(v___x_2678_, 1, v_m_2674_);
lean_ctor_set(v___x_2678_, 2, v_a_2677_);
return v___x_2678_;
}
else
{
lean_object* v_k_2679_; lean_object* v_v_2680_; lean_object* v_p_2681_; uint8_t v___x_2682_; 
v_k_2679_ = lean_ctor_get(v_a_2677_, 0);
v_v_2680_ = lean_ctor_get(v_a_2677_, 1);
v_p_2681_ = lean_ctor_get(v_a_2677_, 2);
v___x_2682_ = l_Lean_Grind_CommRing_Mon_grevlex(v_m_2674_, v_v_2680_);
switch(v___x_2682_)
{
case 0:
{
lean_object* v___x_2684_; uint8_t v_isShared_2685_; uint8_t v_isSharedCheck_2690_; 
lean_inc_ref(v_p_2681_);
lean_inc(v_v_2680_);
lean_inc(v_k_2679_);
v_isSharedCheck_2690_ = !lean_is_exclusive(v_a_2677_);
if (v_isSharedCheck_2690_ == 0)
{
lean_object* v_unused_2691_; lean_object* v_unused_2692_; lean_object* v_unused_2693_; 
v_unused_2691_ = lean_ctor_get(v_a_2677_, 2);
lean_dec(v_unused_2691_);
v_unused_2692_ = lean_ctor_get(v_a_2677_, 1);
lean_dec(v_unused_2692_);
v_unused_2693_ = lean_ctor_get(v_a_2677_, 0);
lean_dec(v_unused_2693_);
v___x_2684_ = v_a_2677_;
v_isShared_2685_ = v_isSharedCheck_2690_;
goto v_resetjp_2683_;
}
else
{
lean_dec(v_a_2677_);
v___x_2684_ = lean_box(0);
v_isShared_2685_ = v_isSharedCheck_2690_;
goto v_resetjp_2683_;
}
v_resetjp_2683_:
{
lean_object* v___x_2686_; lean_object* v___x_2688_; 
v___x_2686_ = l_Lean_Grind_CommRing_Poly_insertC_go(v_m_2674_, v_c_2675_, v_k_2676_, v_p_2681_);
if (v_isShared_2685_ == 0)
{
lean_ctor_set(v___x_2684_, 2, v___x_2686_);
v___x_2688_ = v___x_2684_;
goto v_reusejp_2687_;
}
else
{
lean_object* v_reuseFailAlloc_2689_; 
v_reuseFailAlloc_2689_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2689_, 0, v_k_2679_);
lean_ctor_set(v_reuseFailAlloc_2689_, 1, v_v_2680_);
lean_ctor_set(v_reuseFailAlloc_2689_, 2, v___x_2686_);
v___x_2688_ = v_reuseFailAlloc_2689_;
goto v_reusejp_2687_;
}
v_reusejp_2687_:
{
return v___x_2688_;
}
}
}
case 1:
{
lean_object* v___x_2695_; uint8_t v_isShared_2696_; uint8_t v_isSharedCheck_2705_; 
lean_inc_ref(v_p_2681_);
lean_inc(v_k_2679_);
v_isSharedCheck_2705_ = !lean_is_exclusive(v_a_2677_);
if (v_isSharedCheck_2705_ == 0)
{
lean_object* v_unused_2706_; lean_object* v_unused_2707_; lean_object* v_unused_2708_; 
v_unused_2706_ = lean_ctor_get(v_a_2677_, 2);
lean_dec(v_unused_2706_);
v_unused_2707_ = lean_ctor_get(v_a_2677_, 1);
lean_dec(v_unused_2707_);
v_unused_2708_ = lean_ctor_get(v_a_2677_, 0);
lean_dec(v_unused_2708_);
v___x_2695_ = v_a_2677_;
v_isShared_2696_ = v_isSharedCheck_2705_;
goto v_resetjp_2694_;
}
else
{
lean_dec(v_a_2677_);
v___x_2695_ = lean_box(0);
v_isShared_2696_ = v_isSharedCheck_2705_;
goto v_resetjp_2694_;
}
v_resetjp_2694_:
{
lean_object* v___x_2697_; lean_object* v___x_2698_; lean_object* v_k_x27_x27_2699_; lean_object* v___x_2700_; uint8_t v___x_2701_; 
v___x_2697_ = lean_int_add(v_k_2676_, v_k_2679_);
lean_dec(v_k_2679_);
lean_dec(v_k_2676_);
v___x_2698_ = lean_nat_to_int(v_c_2675_);
v_k_x27_x27_2699_ = lean_int_emod(v___x_2697_, v___x_2698_);
lean_dec(v___x_2698_);
lean_dec(v___x_2697_);
v___x_2700_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_2701_ = lean_int_dec_eq(v_k_x27_x27_2699_, v___x_2700_);
if (v___x_2701_ == 0)
{
lean_object* v___x_2703_; 
if (v_isShared_2696_ == 0)
{
lean_ctor_set(v___x_2695_, 1, v_m_2674_);
lean_ctor_set(v___x_2695_, 0, v_k_x27_x27_2699_);
v___x_2703_ = v___x_2695_;
goto v_reusejp_2702_;
}
else
{
lean_object* v_reuseFailAlloc_2704_; 
v_reuseFailAlloc_2704_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2704_, 0, v_k_x27_x27_2699_);
lean_ctor_set(v_reuseFailAlloc_2704_, 1, v_m_2674_);
lean_ctor_set(v_reuseFailAlloc_2704_, 2, v_p_2681_);
v___x_2703_ = v_reuseFailAlloc_2704_;
goto v_reusejp_2702_;
}
v_reusejp_2702_:
{
return v___x_2703_;
}
}
else
{
lean_dec(v_k_x27_x27_2699_);
lean_del_object(v___x_2695_);
lean_dec(v_m_2674_);
return v_p_2681_;
}
}
}
default: 
{
lean_object* v___x_2709_; 
lean_dec(v_c_2675_);
v___x_2709_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2709_, 0, v_k_2676_);
lean_ctor_set(v___x_2709_, 1, v_m_2674_);
lean_ctor_set(v___x_2709_, 2, v_a_2677_);
return v___x_2709_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_insertC(lean_object* v_k_2710_, lean_object* v_m_2711_, lean_object* v_p_2712_, lean_object* v_c_2713_){
_start:
{
lean_object* v___x_2714_; lean_object* v_k_2715_; lean_object* v___x_2716_; uint8_t v___x_2717_; 
lean_inc(v_c_2713_);
v___x_2714_ = lean_nat_to_int(v_c_2713_);
v_k_2715_ = lean_int_emod(v_k_2710_, v___x_2714_);
lean_dec(v___x_2714_);
v___x_2716_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_2717_ = lean_int_dec_eq(v_k_2715_, v___x_2716_);
if (v___x_2717_ == 0)
{
lean_object* v___x_2718_; 
v___x_2718_ = l_Lean_Grind_CommRing_Poly_insertC_go(v_m_2711_, v_c_2713_, v_k_2715_, v_p_2712_);
return v___x_2718_;
}
else
{
lean_dec(v_k_2715_);
lean_dec(v_c_2713_);
lean_dec(v_m_2711_);
return v_p_2712_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_insertC___boxed(lean_object* v_k_2719_, lean_object* v_m_2720_, lean_object* v_p_2721_, lean_object* v_c_2722_){
_start:
{
lean_object* v_res_2723_; 
v_res_2723_ = l_Lean_Grind_CommRing_Poly_insertC(v_k_2719_, v_m_2720_, v_p_2721_, v_c_2722_);
lean_dec(v_k_2719_);
return v_res_2723_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulConstC_go(lean_object* v_k_2724_, lean_object* v_c_2725_, lean_object* v_a_2726_){
_start:
{
if (lean_obj_tag(v_a_2726_) == 0)
{
lean_object* v_k_2727_; lean_object* v___x_2729_; uint8_t v_isShared_2730_; uint8_t v_isSharedCheck_2737_; 
v_k_2727_ = lean_ctor_get(v_a_2726_, 0);
v_isSharedCheck_2737_ = !lean_is_exclusive(v_a_2726_);
if (v_isSharedCheck_2737_ == 0)
{
v___x_2729_ = v_a_2726_;
v_isShared_2730_ = v_isSharedCheck_2737_;
goto v_resetjp_2728_;
}
else
{
lean_inc(v_k_2727_);
lean_dec(v_a_2726_);
v___x_2729_ = lean_box(0);
v_isShared_2730_ = v_isSharedCheck_2737_;
goto v_resetjp_2728_;
}
v_resetjp_2728_:
{
lean_object* v___x_2731_; lean_object* v___x_2732_; lean_object* v___x_2733_; lean_object* v___x_2735_; 
v___x_2731_ = lean_int_mul(v_k_2724_, v_k_2727_);
lean_dec(v_k_2727_);
v___x_2732_ = lean_nat_to_int(v_c_2725_);
v___x_2733_ = lean_int_emod(v___x_2731_, v___x_2732_);
lean_dec(v___x_2732_);
lean_dec(v___x_2731_);
if (v_isShared_2730_ == 0)
{
lean_ctor_set(v___x_2729_, 0, v___x_2733_);
v___x_2735_ = v___x_2729_;
goto v_reusejp_2734_;
}
else
{
lean_object* v_reuseFailAlloc_2736_; 
v_reuseFailAlloc_2736_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2736_, 0, v___x_2733_);
v___x_2735_ = v_reuseFailAlloc_2736_;
goto v_reusejp_2734_;
}
v_reusejp_2734_:
{
return v___x_2735_;
}
}
}
else
{
lean_object* v_k_2738_; lean_object* v_v_2739_; lean_object* v_p_2740_; lean_object* v___x_2742_; uint8_t v_isShared_2743_; uint8_t v_isSharedCheck_2754_; 
v_k_2738_ = lean_ctor_get(v_a_2726_, 0);
v_v_2739_ = lean_ctor_get(v_a_2726_, 1);
v_p_2740_ = lean_ctor_get(v_a_2726_, 2);
v_isSharedCheck_2754_ = !lean_is_exclusive(v_a_2726_);
if (v_isSharedCheck_2754_ == 0)
{
v___x_2742_ = v_a_2726_;
v_isShared_2743_ = v_isSharedCheck_2754_;
goto v_resetjp_2741_;
}
else
{
lean_inc(v_p_2740_);
lean_inc(v_v_2739_);
lean_inc(v_k_2738_);
lean_dec(v_a_2726_);
v___x_2742_ = lean_box(0);
v_isShared_2743_ = v_isSharedCheck_2754_;
goto v_resetjp_2741_;
}
v_resetjp_2741_:
{
lean_object* v___x_2744_; lean_object* v___x_2745_; lean_object* v_k_2746_; lean_object* v___x_2747_; uint8_t v___x_2748_; 
v___x_2744_ = lean_int_mul(v_k_2724_, v_k_2738_);
lean_dec(v_k_2738_);
lean_inc(v_c_2725_);
v___x_2745_ = lean_nat_to_int(v_c_2725_);
v_k_2746_ = lean_int_emod(v___x_2744_, v___x_2745_);
lean_dec(v___x_2745_);
lean_dec(v___x_2744_);
v___x_2747_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_2748_ = lean_int_dec_eq(v_k_2746_, v___x_2747_);
if (v___x_2748_ == 0)
{
lean_object* v___x_2749_; lean_object* v___x_2751_; 
v___x_2749_ = l_Lean_Grind_CommRing_Poly_mulConstC_go(v_k_2724_, v_c_2725_, v_p_2740_);
if (v_isShared_2743_ == 0)
{
lean_ctor_set(v___x_2742_, 2, v___x_2749_);
lean_ctor_set(v___x_2742_, 0, v_k_2746_);
v___x_2751_ = v___x_2742_;
goto v_reusejp_2750_;
}
else
{
lean_object* v_reuseFailAlloc_2752_; 
v_reuseFailAlloc_2752_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2752_, 0, v_k_2746_);
lean_ctor_set(v_reuseFailAlloc_2752_, 1, v_v_2739_);
lean_ctor_set(v_reuseFailAlloc_2752_, 2, v___x_2749_);
v___x_2751_ = v_reuseFailAlloc_2752_;
goto v_reusejp_2750_;
}
v_reusejp_2750_:
{
return v___x_2751_;
}
}
else
{
lean_dec(v_k_2746_);
lean_del_object(v___x_2742_);
lean_dec(v_v_2739_);
v_a_2726_ = v_p_2740_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulConstC_go___boxed(lean_object* v_k_2755_, lean_object* v_c_2756_, lean_object* v_a_2757_){
_start:
{
lean_object* v_res_2758_; 
v_res_2758_ = l_Lean_Grind_CommRing_Poly_mulConstC_go(v_k_2755_, v_c_2756_, v_a_2757_);
lean_dec(v_k_2755_);
return v_res_2758_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulConstC(lean_object* v_k_2759_, lean_object* v_p_2760_, lean_object* v_c_2761_){
_start:
{
lean_object* v___x_2762_; lean_object* v_k_2763_; lean_object* v___x_2764_; uint8_t v___x_2765_; 
lean_inc(v_c_2761_);
v___x_2762_ = lean_nat_to_int(v_c_2761_);
v_k_2763_ = lean_int_emod(v_k_2759_, v___x_2762_);
lean_dec(v___x_2762_);
v___x_2764_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_2765_ = lean_int_dec_eq(v_k_2763_, v___x_2764_);
if (v___x_2765_ == 0)
{
lean_object* v___x_2766_; uint8_t v___x_2767_; 
v___x_2766_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___x_2767_ = lean_int_dec_eq(v_k_2763_, v___x_2766_);
lean_dec(v_k_2763_);
if (v___x_2767_ == 0)
{
lean_object* v___x_2768_; 
v___x_2768_ = l_Lean_Grind_CommRing_Poly_mulConstC_go(v_k_2759_, v_c_2761_, v_p_2760_);
return v___x_2768_;
}
else
{
lean_dec(v_c_2761_);
return v_p_2760_;
}
}
else
{
lean_object* v___x_2769_; 
lean_dec(v_k_2763_);
lean_dec(v_c_2761_);
lean_dec_ref(v_p_2760_);
v___x_2769_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
return v___x_2769_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulConstC___boxed(lean_object* v_k_2770_, lean_object* v_p_2771_, lean_object* v_c_2772_){
_start:
{
lean_object* v_res_2773_; 
v_res_2773_ = l_Lean_Grind_CommRing_Poly_mulConstC(v_k_2770_, v_p_2771_, v_c_2772_);
lean_dec(v_k_2770_);
return v_res_2773_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMonC_go(lean_object* v_k_2774_, lean_object* v_m_2775_, lean_object* v_c_2776_, lean_object* v_a_2777_){
_start:
{
if (lean_obj_tag(v_a_2777_) == 0)
{
lean_object* v_k_2778_; lean_object* v___x_2779_; lean_object* v___x_2780_; lean_object* v_k_2781_; lean_object* v___x_2782_; uint8_t v___x_2783_; 
v_k_2778_ = lean_ctor_get(v_a_2777_, 0);
lean_inc(v_k_2778_);
lean_dec_ref_known(v_a_2777_, 1);
v___x_2779_ = lean_int_mul(v_k_2774_, v_k_2778_);
lean_dec(v_k_2778_);
v___x_2780_ = lean_nat_to_int(v_c_2776_);
v_k_2781_ = lean_int_emod(v___x_2779_, v___x_2780_);
lean_dec(v___x_2780_);
lean_dec(v___x_2779_);
v___x_2782_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_2783_ = lean_int_dec_eq(v_k_2781_, v___x_2782_);
if (v___x_2783_ == 0)
{
lean_object* v___x_2784_; lean_object* v___x_2785_; 
v___x_2784_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
v___x_2785_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2785_, 0, v_k_2781_);
lean_ctor_set(v___x_2785_, 1, v_m_2775_);
lean_ctor_set(v___x_2785_, 2, v___x_2784_);
return v___x_2785_;
}
else
{
lean_object* v___x_2786_; 
lean_dec(v_k_2781_);
lean_dec(v_m_2775_);
v___x_2786_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
return v___x_2786_;
}
}
else
{
lean_object* v_k_2787_; lean_object* v_v_2788_; lean_object* v_p_2789_; lean_object* v___x_2791_; uint8_t v_isShared_2792_; uint8_t v_isSharedCheck_2804_; 
v_k_2787_ = lean_ctor_get(v_a_2777_, 0);
v_v_2788_ = lean_ctor_get(v_a_2777_, 1);
v_p_2789_ = lean_ctor_get(v_a_2777_, 2);
v_isSharedCheck_2804_ = !lean_is_exclusive(v_a_2777_);
if (v_isSharedCheck_2804_ == 0)
{
v___x_2791_ = v_a_2777_;
v_isShared_2792_ = v_isSharedCheck_2804_;
goto v_resetjp_2790_;
}
else
{
lean_inc(v_p_2789_);
lean_inc(v_v_2788_);
lean_inc(v_k_2787_);
lean_dec(v_a_2777_);
v___x_2791_ = lean_box(0);
v_isShared_2792_ = v_isSharedCheck_2804_;
goto v_resetjp_2790_;
}
v_resetjp_2790_:
{
lean_object* v___x_2793_; lean_object* v___x_2794_; lean_object* v_k_2795_; lean_object* v___x_2796_; uint8_t v___x_2797_; 
v___x_2793_ = lean_int_mul(v_k_2774_, v_k_2787_);
lean_dec(v_k_2787_);
lean_inc(v_c_2776_);
v___x_2794_ = lean_nat_to_int(v_c_2776_);
v_k_2795_ = lean_int_emod(v___x_2793_, v___x_2794_);
lean_dec(v___x_2794_);
lean_dec(v___x_2793_);
v___x_2796_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_2797_ = lean_int_dec_eq(v_k_2795_, v___x_2796_);
if (v___x_2797_ == 0)
{
lean_object* v___x_2798_; lean_object* v___x_2799_; lean_object* v___x_2801_; 
lean_inc(v_m_2775_);
v___x_2798_ = l_Lean_Grind_CommRing_Mon_mul(v_m_2775_, v_v_2788_);
v___x_2799_ = l_Lean_Grind_CommRing_Poly_mulMonC_go(v_k_2774_, v_m_2775_, v_c_2776_, v_p_2789_);
if (v_isShared_2792_ == 0)
{
lean_ctor_set(v___x_2791_, 2, v___x_2799_);
lean_ctor_set(v___x_2791_, 1, v___x_2798_);
lean_ctor_set(v___x_2791_, 0, v_k_2795_);
v___x_2801_ = v___x_2791_;
goto v_reusejp_2800_;
}
else
{
lean_object* v_reuseFailAlloc_2802_; 
v_reuseFailAlloc_2802_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2802_, 0, v_k_2795_);
lean_ctor_set(v_reuseFailAlloc_2802_, 1, v___x_2798_);
lean_ctor_set(v_reuseFailAlloc_2802_, 2, v___x_2799_);
v___x_2801_ = v_reuseFailAlloc_2802_;
goto v_reusejp_2800_;
}
v_reusejp_2800_:
{
return v___x_2801_;
}
}
else
{
lean_dec(v_k_2795_);
lean_del_object(v___x_2791_);
lean_dec(v_v_2788_);
v_a_2777_ = v_p_2789_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMonC_go___boxed(lean_object* v_k_2805_, lean_object* v_m_2806_, lean_object* v_c_2807_, lean_object* v_a_2808_){
_start:
{
lean_object* v_res_2809_; 
v_res_2809_ = l_Lean_Grind_CommRing_Poly_mulMonC_go(v_k_2805_, v_m_2806_, v_c_2807_, v_a_2808_);
lean_dec(v_k_2805_);
return v_res_2809_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMonC(lean_object* v_k_2810_, lean_object* v_m_2811_, lean_object* v_p_2812_, lean_object* v_c_2813_){
_start:
{
lean_object* v___x_2814_; lean_object* v_k_2815_; lean_object* v___x_2816_; uint8_t v___x_2817_; 
lean_inc(v_c_2813_);
v___x_2814_ = lean_nat_to_int(v_c_2813_);
v_k_2815_ = lean_int_emod(v_k_2810_, v___x_2814_);
lean_dec(v___x_2814_);
v___x_2816_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_2817_ = lean_int_dec_eq(v_k_2815_, v___x_2816_);
if (v___x_2817_ == 0)
{
lean_object* v___x_2818_; uint8_t v___x_2819_; 
v___x_2818_ = lean_box(0);
v___x_2819_ = l_Lean_Grind_CommRing_instBEqMon_beq(v_m_2811_, v___x_2818_);
if (v___x_2819_ == 0)
{
lean_object* v___x_2820_; 
lean_dec(v_k_2815_);
v___x_2820_ = l_Lean_Grind_CommRing_Poly_mulMonC_go(v_k_2810_, v_m_2811_, v_c_2813_, v_p_2812_);
return v___x_2820_;
}
else
{
lean_object* v___x_2821_; 
lean_dec(v_m_2811_);
v___x_2821_ = l_Lean_Grind_CommRing_Poly_mulConstC(v_k_2815_, v_p_2812_, v_c_2813_);
lean_dec(v_k_2815_);
return v___x_2821_;
}
}
else
{
lean_object* v___x_2822_; 
lean_dec(v_k_2815_);
lean_dec(v_c_2813_);
lean_dec_ref(v_p_2812_);
lean_dec(v_m_2811_);
v___x_2822_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
return v___x_2822_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMonC___boxed(lean_object* v_k_2823_, lean_object* v_m_2824_, lean_object* v_p_2825_, lean_object* v_c_2826_){
_start:
{
lean_object* v_res_2827_; 
v_res_2827_ = l_Lean_Grind_CommRing_Poly_mulMonC(v_k_2823_, v_m_2824_, v_p_2825_, v_c_2826_);
lean_dec(v_k_2823_);
return v_res_2827_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMonC__nc_go(lean_object* v_k_2828_, lean_object* v_m_2829_, lean_object* v_c_2830_, lean_object* v_p_2831_, lean_object* v_acc_2832_){
_start:
{
if (lean_obj_tag(v_p_2831_) == 0)
{
lean_object* v_k_2833_; lean_object* v___x_2834_; lean_object* v___x_2835_; lean_object* v___x_2836_; lean_object* v___x_2837_; 
v_k_2833_ = lean_ctor_get(v_p_2831_, 0);
lean_inc(v_k_2833_);
lean_dec_ref_known(v_p_2831_, 1);
v___x_2834_ = lean_int_mul(v_k_2828_, v_k_2833_);
lean_dec(v_k_2833_);
v___x_2835_ = lean_nat_to_int(v_c_2830_);
v___x_2836_ = lean_int_emod(v___x_2834_, v___x_2835_);
lean_dec(v___x_2835_);
lean_dec(v___x_2834_);
v___x_2837_ = l_Lean_Grind_CommRing_Poly_insert(v___x_2836_, v_m_2829_, v_acc_2832_);
return v___x_2837_;
}
else
{
lean_object* v_k_2838_; lean_object* v_v_2839_; lean_object* v_p_2840_; lean_object* v___x_2841_; lean_object* v___x_2842_; lean_object* v___x_2843_; lean_object* v___x_2844_; lean_object* v___x_2845_; 
v_k_2838_ = lean_ctor_get(v_p_2831_, 0);
lean_inc(v_k_2838_);
v_v_2839_ = lean_ctor_get(v_p_2831_, 1);
lean_inc(v_v_2839_);
v_p_2840_ = lean_ctor_get(v_p_2831_, 2);
lean_inc_ref(v_p_2840_);
lean_dec_ref_known(v_p_2831_, 3);
v___x_2841_ = lean_int_mul(v_k_2828_, v_k_2838_);
lean_dec(v_k_2838_);
lean_inc(v_c_2830_);
v___x_2842_ = lean_nat_to_int(v_c_2830_);
v___x_2843_ = lean_int_emod(v___x_2841_, v___x_2842_);
lean_dec(v___x_2842_);
lean_dec(v___x_2841_);
lean_inc(v_m_2829_);
v___x_2844_ = l_Lean_Grind_CommRing_Mon_mul__nc(v_m_2829_, v_v_2839_);
v___x_2845_ = l_Lean_Grind_CommRing_Poly_insert(v___x_2843_, v___x_2844_, v_acc_2832_);
v_p_2831_ = v_p_2840_;
v_acc_2832_ = v___x_2845_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMonC__nc_go___boxed(lean_object* v_k_2847_, lean_object* v_m_2848_, lean_object* v_c_2849_, lean_object* v_p_2850_, lean_object* v_acc_2851_){
_start:
{
lean_object* v_res_2852_; 
v_res_2852_ = l_Lean_Grind_CommRing_Poly_mulMonC__nc_go(v_k_2847_, v_m_2848_, v_c_2849_, v_p_2850_, v_acc_2851_);
lean_dec(v_k_2847_);
return v_res_2852_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMonC__nc(lean_object* v_k_2853_, lean_object* v_m_2854_, lean_object* v_p_2855_, lean_object* v_c_2856_){
_start:
{
lean_object* v___x_2857_; lean_object* v_k_2858_; lean_object* v___x_2859_; uint8_t v___x_2860_; 
lean_inc(v_c_2856_);
v___x_2857_ = lean_nat_to_int(v_c_2856_);
v_k_2858_ = lean_int_emod(v_k_2853_, v___x_2857_);
lean_dec(v___x_2857_);
v___x_2859_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_2860_ = lean_int_dec_eq(v_k_2858_, v___x_2859_);
if (v___x_2860_ == 0)
{
lean_object* v___x_2861_; uint8_t v___x_2862_; 
v___x_2861_ = lean_box(0);
v___x_2862_ = l_Lean_Grind_CommRing_instBEqMon_beq(v_m_2854_, v___x_2861_);
if (v___x_2862_ == 0)
{
lean_object* v___x_2863_; lean_object* v___x_2864_; 
lean_dec(v_k_2858_);
v___x_2863_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
v___x_2864_ = l_Lean_Grind_CommRing_Poly_mulMonC__nc_go(v_k_2853_, v_m_2854_, v_c_2856_, v_p_2855_, v___x_2863_);
return v___x_2864_;
}
else
{
lean_object* v___x_2865_; 
lean_dec(v_m_2854_);
v___x_2865_ = l_Lean_Grind_CommRing_Poly_mulConstC(v_k_2858_, v_p_2855_, v_c_2856_);
lean_dec(v_k_2858_);
return v___x_2865_;
}
}
else
{
lean_object* v___x_2866_; 
lean_dec(v_k_2858_);
lean_dec(v_c_2856_);
lean_dec_ref(v_p_2855_);
lean_dec(v_m_2854_);
v___x_2866_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
return v___x_2866_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMonC__nc___boxed(lean_object* v_k_2867_, lean_object* v_m_2868_, lean_object* v_p_2869_, lean_object* v_c_2870_){
_start:
{
lean_object* v_res_2871_; 
v_res_2871_ = l_Lean_Grind_CommRing_Poly_mulMonC__nc(v_k_2867_, v_m_2868_, v_p_2869_, v_c_2870_);
lean_dec(v_k_2867_);
return v_res_2871_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_combineC(lean_object* v_p_u2081_2872_, lean_object* v_p_u2082_2873_, lean_object* v_c_2874_){
_start:
{
if (lean_obj_tag(v_p_u2081_2872_) == 0)
{
if (lean_obj_tag(v_p_u2082_2873_) == 0)
{
lean_object* v_k_2875_; lean_object* v_k_2876_; lean_object* v___x_2878_; uint8_t v_isShared_2879_; uint8_t v_isSharedCheck_2886_; 
v_k_2875_ = lean_ctor_get(v_p_u2081_2872_, 0);
lean_inc(v_k_2875_);
lean_dec_ref_known(v_p_u2081_2872_, 1);
v_k_2876_ = lean_ctor_get(v_p_u2082_2873_, 0);
v_isSharedCheck_2886_ = !lean_is_exclusive(v_p_u2082_2873_);
if (v_isSharedCheck_2886_ == 0)
{
v___x_2878_ = v_p_u2082_2873_;
v_isShared_2879_ = v_isSharedCheck_2886_;
goto v_resetjp_2877_;
}
else
{
lean_inc(v_k_2876_);
lean_dec(v_p_u2082_2873_);
v___x_2878_ = lean_box(0);
v_isShared_2879_ = v_isSharedCheck_2886_;
goto v_resetjp_2877_;
}
v_resetjp_2877_:
{
lean_object* v___x_2880_; lean_object* v___x_2881_; lean_object* v___x_2882_; lean_object* v___x_2884_; 
v___x_2880_ = lean_int_add(v_k_2875_, v_k_2876_);
lean_dec(v_k_2876_);
lean_dec(v_k_2875_);
v___x_2881_ = lean_nat_to_int(v_c_2874_);
v___x_2882_ = lean_int_emod(v___x_2880_, v___x_2881_);
lean_dec(v___x_2881_);
lean_dec(v___x_2880_);
if (v_isShared_2879_ == 0)
{
lean_ctor_set(v___x_2878_, 0, v___x_2882_);
v___x_2884_ = v___x_2878_;
goto v_reusejp_2883_;
}
else
{
lean_object* v_reuseFailAlloc_2885_; 
v_reuseFailAlloc_2885_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2885_, 0, v___x_2882_);
v___x_2884_ = v_reuseFailAlloc_2885_;
goto v_reusejp_2883_;
}
v_reusejp_2883_:
{
return v___x_2884_;
}
}
}
else
{
lean_object* v_k_2887_; lean_object* v___x_2888_; 
v_k_2887_ = lean_ctor_get(v_p_u2081_2872_, 0);
lean_inc(v_k_2887_);
lean_dec_ref_known(v_p_u2081_2872_, 1);
v___x_2888_ = l_Lean_Grind_CommRing_Poly_addConstC(v_p_u2082_2873_, v_k_2887_, v_c_2874_);
lean_dec(v_k_2887_);
return v___x_2888_;
}
}
else
{
if (lean_obj_tag(v_p_u2082_2873_) == 0)
{
lean_object* v_k_2889_; lean_object* v___x_2890_; 
v_k_2889_ = lean_ctor_get(v_p_u2082_2873_, 0);
lean_inc(v_k_2889_);
lean_dec_ref_known(v_p_u2082_2873_, 1);
v___x_2890_ = l_Lean_Grind_CommRing_Poly_addConstC(v_p_u2081_2872_, v_k_2889_, v_c_2874_);
lean_dec(v_k_2889_);
return v___x_2890_;
}
else
{
lean_object* v_k_2891_; lean_object* v_v_2892_; lean_object* v_p_2893_; lean_object* v_k_2894_; lean_object* v_v_2895_; lean_object* v_p_2896_; uint8_t v___x_2897_; 
v_k_2891_ = lean_ctor_get(v_p_u2081_2872_, 0);
v_v_2892_ = lean_ctor_get(v_p_u2081_2872_, 1);
v_p_2893_ = lean_ctor_get(v_p_u2081_2872_, 2);
v_k_2894_ = lean_ctor_get(v_p_u2082_2873_, 0);
v_v_2895_ = lean_ctor_get(v_p_u2082_2873_, 1);
v_p_2896_ = lean_ctor_get(v_p_u2082_2873_, 2);
v___x_2897_ = l_Lean_Grind_CommRing_Mon_grevlex(v_v_2892_, v_v_2895_);
switch(v___x_2897_)
{
case 0:
{
lean_object* v___x_2899_; uint8_t v_isShared_2900_; uint8_t v_isSharedCheck_2905_; 
lean_inc_ref(v_p_2896_);
lean_inc(v_v_2895_);
lean_inc(v_k_2894_);
v_isSharedCheck_2905_ = !lean_is_exclusive(v_p_u2082_2873_);
if (v_isSharedCheck_2905_ == 0)
{
lean_object* v_unused_2906_; lean_object* v_unused_2907_; lean_object* v_unused_2908_; 
v_unused_2906_ = lean_ctor_get(v_p_u2082_2873_, 2);
lean_dec(v_unused_2906_);
v_unused_2907_ = lean_ctor_get(v_p_u2082_2873_, 1);
lean_dec(v_unused_2907_);
v_unused_2908_ = lean_ctor_get(v_p_u2082_2873_, 0);
lean_dec(v_unused_2908_);
v___x_2899_ = v_p_u2082_2873_;
v_isShared_2900_ = v_isSharedCheck_2905_;
goto v_resetjp_2898_;
}
else
{
lean_dec(v_p_u2082_2873_);
v___x_2899_ = lean_box(0);
v_isShared_2900_ = v_isSharedCheck_2905_;
goto v_resetjp_2898_;
}
v_resetjp_2898_:
{
lean_object* v___x_2901_; lean_object* v___x_2903_; 
v___x_2901_ = l_Lean_Grind_CommRing_Poly_combineC(v_p_u2081_2872_, v_p_2896_, v_c_2874_);
if (v_isShared_2900_ == 0)
{
lean_ctor_set(v___x_2899_, 2, v___x_2901_);
v___x_2903_ = v___x_2899_;
goto v_reusejp_2902_;
}
else
{
lean_object* v_reuseFailAlloc_2904_; 
v_reuseFailAlloc_2904_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2904_, 0, v_k_2894_);
lean_ctor_set(v_reuseFailAlloc_2904_, 1, v_v_2895_);
lean_ctor_set(v_reuseFailAlloc_2904_, 2, v___x_2901_);
v___x_2903_ = v_reuseFailAlloc_2904_;
goto v_reusejp_2902_;
}
v_reusejp_2902_:
{
return v___x_2903_;
}
}
}
case 1:
{
lean_object* v___x_2910_; uint8_t v_isShared_2911_; uint8_t v_isSharedCheck_2922_; 
lean_inc_ref(v_p_2896_);
lean_inc(v_k_2894_);
lean_inc_ref(v_p_2893_);
lean_inc(v_v_2892_);
lean_inc(v_k_2891_);
lean_dec_ref_known(v_p_u2081_2872_, 3);
v_isSharedCheck_2922_ = !lean_is_exclusive(v_p_u2082_2873_);
if (v_isSharedCheck_2922_ == 0)
{
lean_object* v_unused_2923_; lean_object* v_unused_2924_; lean_object* v_unused_2925_; 
v_unused_2923_ = lean_ctor_get(v_p_u2082_2873_, 2);
lean_dec(v_unused_2923_);
v_unused_2924_ = lean_ctor_get(v_p_u2082_2873_, 1);
lean_dec(v_unused_2924_);
v_unused_2925_ = lean_ctor_get(v_p_u2082_2873_, 0);
lean_dec(v_unused_2925_);
v___x_2910_ = v_p_u2082_2873_;
v_isShared_2911_ = v_isSharedCheck_2922_;
goto v_resetjp_2909_;
}
else
{
lean_dec(v_p_u2082_2873_);
v___x_2910_ = lean_box(0);
v_isShared_2911_ = v_isSharedCheck_2922_;
goto v_resetjp_2909_;
}
v_resetjp_2909_:
{
lean_object* v___x_2912_; lean_object* v___x_2913_; lean_object* v_k_2914_; lean_object* v___x_2915_; uint8_t v___x_2916_; 
v___x_2912_ = lean_int_add(v_k_2891_, v_k_2894_);
lean_dec(v_k_2894_);
lean_dec(v_k_2891_);
lean_inc(v_c_2874_);
v___x_2913_ = lean_nat_to_int(v_c_2874_);
v_k_2914_ = lean_int_emod(v___x_2912_, v___x_2913_);
lean_dec(v___x_2913_);
lean_dec(v___x_2912_);
v___x_2915_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_2916_ = lean_int_dec_eq(v_k_2914_, v___x_2915_);
if (v___x_2916_ == 0)
{
lean_object* v___x_2917_; lean_object* v___x_2919_; 
v___x_2917_ = l_Lean_Grind_CommRing_Poly_combineC(v_p_2893_, v_p_2896_, v_c_2874_);
if (v_isShared_2911_ == 0)
{
lean_ctor_set(v___x_2910_, 2, v___x_2917_);
lean_ctor_set(v___x_2910_, 1, v_v_2892_);
lean_ctor_set(v___x_2910_, 0, v_k_2914_);
v___x_2919_ = v___x_2910_;
goto v_reusejp_2918_;
}
else
{
lean_object* v_reuseFailAlloc_2920_; 
v_reuseFailAlloc_2920_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2920_, 0, v_k_2914_);
lean_ctor_set(v_reuseFailAlloc_2920_, 1, v_v_2892_);
lean_ctor_set(v_reuseFailAlloc_2920_, 2, v___x_2917_);
v___x_2919_ = v_reuseFailAlloc_2920_;
goto v_reusejp_2918_;
}
v_reusejp_2918_:
{
return v___x_2919_;
}
}
else
{
lean_dec(v_k_2914_);
lean_del_object(v___x_2910_);
lean_dec(v_v_2892_);
v_p_u2081_2872_ = v_p_2893_;
v_p_u2082_2873_ = v_p_2896_;
goto _start;
}
}
}
default: 
{
lean_object* v___x_2927_; uint8_t v_isShared_2928_; uint8_t v_isSharedCheck_2933_; 
lean_inc_ref(v_p_2893_);
lean_inc(v_v_2892_);
lean_inc(v_k_2891_);
v_isSharedCheck_2933_ = !lean_is_exclusive(v_p_u2081_2872_);
if (v_isSharedCheck_2933_ == 0)
{
lean_object* v_unused_2934_; lean_object* v_unused_2935_; lean_object* v_unused_2936_; 
v_unused_2934_ = lean_ctor_get(v_p_u2081_2872_, 2);
lean_dec(v_unused_2934_);
v_unused_2935_ = lean_ctor_get(v_p_u2081_2872_, 1);
lean_dec(v_unused_2935_);
v_unused_2936_ = lean_ctor_get(v_p_u2081_2872_, 0);
lean_dec(v_unused_2936_);
v___x_2927_ = v_p_u2081_2872_;
v_isShared_2928_ = v_isSharedCheck_2933_;
goto v_resetjp_2926_;
}
else
{
lean_dec(v_p_u2081_2872_);
v___x_2927_ = lean_box(0);
v_isShared_2928_ = v_isSharedCheck_2933_;
goto v_resetjp_2926_;
}
v_resetjp_2926_:
{
lean_object* v___x_2929_; lean_object* v___x_2931_; 
v___x_2929_ = l_Lean_Grind_CommRing_Poly_combineC(v_p_2893_, v_p_u2082_2873_, v_c_2874_);
if (v_isShared_2928_ == 0)
{
lean_ctor_set(v___x_2927_, 2, v___x_2929_);
v___x_2931_ = v___x_2927_;
goto v_reusejp_2930_;
}
else
{
lean_object* v_reuseFailAlloc_2932_; 
v_reuseFailAlloc_2932_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2932_, 0, v_k_2891_);
lean_ctor_set(v_reuseFailAlloc_2932_, 1, v_v_2892_);
lean_ctor_set(v_reuseFailAlloc_2932_, 2, v___x_2929_);
v___x_2931_ = v_reuseFailAlloc_2932_;
goto v_reusejp_2930_;
}
v_reusejp_2930_:
{
return v___x_2931_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_combine_go_match__1_splitter___redArg(lean_object* v_p_u2081_2937_, lean_object* v_p_u2082_2938_, lean_object* v_h__1_2939_, lean_object* v_h__2_2940_, lean_object* v_h__3_2941_, lean_object* v_h__4_2942_){
_start:
{
if (lean_obj_tag(v_p_u2081_2937_) == 0)
{
lean_dec(v_h__4_2942_);
lean_dec(v_h__3_2941_);
if (lean_obj_tag(v_p_u2082_2938_) == 0)
{
lean_object* v_k_2943_; lean_object* v_k_2944_; lean_object* v___x_2945_; 
lean_dec(v_h__2_2940_);
v_k_2943_ = lean_ctor_get(v_p_u2081_2937_, 0);
lean_inc(v_k_2943_);
lean_dec_ref_known(v_p_u2081_2937_, 1);
v_k_2944_ = lean_ctor_get(v_p_u2082_2938_, 0);
lean_inc(v_k_2944_);
lean_dec_ref_known(v_p_u2082_2938_, 1);
v___x_2945_ = lean_apply_2(v_h__1_2939_, v_k_2943_, v_k_2944_);
return v___x_2945_;
}
else
{
lean_object* v_k_2946_; lean_object* v_k_2947_; lean_object* v_v_2948_; lean_object* v_p_2949_; lean_object* v___x_2950_; 
lean_dec(v_h__1_2939_);
v_k_2946_ = lean_ctor_get(v_p_u2081_2937_, 0);
lean_inc(v_k_2946_);
lean_dec_ref_known(v_p_u2081_2937_, 1);
v_k_2947_ = lean_ctor_get(v_p_u2082_2938_, 0);
lean_inc(v_k_2947_);
v_v_2948_ = lean_ctor_get(v_p_u2082_2938_, 1);
lean_inc(v_v_2948_);
v_p_2949_ = lean_ctor_get(v_p_u2082_2938_, 2);
lean_inc_ref(v_p_2949_);
lean_dec_ref_known(v_p_u2082_2938_, 3);
v___x_2950_ = lean_apply_4(v_h__2_2940_, v_k_2946_, v_k_2947_, v_v_2948_, v_p_2949_);
return v___x_2950_;
}
}
else
{
lean_dec(v_h__2_2940_);
lean_dec(v_h__1_2939_);
if (lean_obj_tag(v_p_u2082_2938_) == 0)
{
lean_object* v_k_2951_; lean_object* v_v_2952_; lean_object* v_p_2953_; lean_object* v_k_2954_; lean_object* v___x_2955_; 
lean_dec(v_h__4_2942_);
v_k_2951_ = lean_ctor_get(v_p_u2081_2937_, 0);
lean_inc(v_k_2951_);
v_v_2952_ = lean_ctor_get(v_p_u2081_2937_, 1);
lean_inc(v_v_2952_);
v_p_2953_ = lean_ctor_get(v_p_u2081_2937_, 2);
lean_inc_ref(v_p_2953_);
lean_dec_ref_known(v_p_u2081_2937_, 3);
v_k_2954_ = lean_ctor_get(v_p_u2082_2938_, 0);
lean_inc(v_k_2954_);
lean_dec_ref_known(v_p_u2082_2938_, 1);
v___x_2955_ = lean_apply_4(v_h__3_2941_, v_k_2951_, v_v_2952_, v_p_2953_, v_k_2954_);
return v___x_2955_;
}
else
{
lean_object* v_k_2956_; lean_object* v_v_2957_; lean_object* v_p_2958_; lean_object* v_k_2959_; lean_object* v_v_2960_; lean_object* v_p_2961_; lean_object* v___x_2962_; 
lean_dec(v_h__3_2941_);
v_k_2956_ = lean_ctor_get(v_p_u2081_2937_, 0);
lean_inc(v_k_2956_);
v_v_2957_ = lean_ctor_get(v_p_u2081_2937_, 1);
lean_inc(v_v_2957_);
v_p_2958_ = lean_ctor_get(v_p_u2081_2937_, 2);
lean_inc_ref(v_p_2958_);
lean_dec_ref_known(v_p_u2081_2937_, 3);
v_k_2959_ = lean_ctor_get(v_p_u2082_2938_, 0);
lean_inc(v_k_2959_);
v_v_2960_ = lean_ctor_get(v_p_u2082_2938_, 1);
lean_inc(v_v_2960_);
v_p_2961_ = lean_ctor_get(v_p_u2082_2938_, 2);
lean_inc_ref(v_p_2961_);
lean_dec_ref_known(v_p_u2082_2938_, 3);
v___x_2962_ = lean_apply_6(v_h__4_2942_, v_k_2956_, v_v_2957_, v_p_2958_, v_k_2959_, v_v_2960_, v_p_2961_);
return v___x_2962_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_combine_go_match__1_splitter(lean_object* v_motive_2963_, lean_object* v_p_u2081_2964_, lean_object* v_p_u2082_2965_, lean_object* v_h__1_2966_, lean_object* v_h__2_2967_, lean_object* v_h__3_2968_, lean_object* v_h__4_2969_){
_start:
{
if (lean_obj_tag(v_p_u2081_2964_) == 0)
{
lean_dec(v_h__4_2969_);
lean_dec(v_h__3_2968_);
if (lean_obj_tag(v_p_u2082_2965_) == 0)
{
lean_object* v_k_2970_; lean_object* v_k_2971_; lean_object* v___x_2972_; 
lean_dec(v_h__2_2967_);
v_k_2970_ = lean_ctor_get(v_p_u2081_2964_, 0);
lean_inc(v_k_2970_);
lean_dec_ref_known(v_p_u2081_2964_, 1);
v_k_2971_ = lean_ctor_get(v_p_u2082_2965_, 0);
lean_inc(v_k_2971_);
lean_dec_ref_known(v_p_u2082_2965_, 1);
v___x_2972_ = lean_apply_2(v_h__1_2966_, v_k_2970_, v_k_2971_);
return v___x_2972_;
}
else
{
lean_object* v_k_2973_; lean_object* v_k_2974_; lean_object* v_v_2975_; lean_object* v_p_2976_; lean_object* v___x_2977_; 
lean_dec(v_h__1_2966_);
v_k_2973_ = lean_ctor_get(v_p_u2081_2964_, 0);
lean_inc(v_k_2973_);
lean_dec_ref_known(v_p_u2081_2964_, 1);
v_k_2974_ = lean_ctor_get(v_p_u2082_2965_, 0);
lean_inc(v_k_2974_);
v_v_2975_ = lean_ctor_get(v_p_u2082_2965_, 1);
lean_inc(v_v_2975_);
v_p_2976_ = lean_ctor_get(v_p_u2082_2965_, 2);
lean_inc_ref(v_p_2976_);
lean_dec_ref_known(v_p_u2082_2965_, 3);
v___x_2977_ = lean_apply_4(v_h__2_2967_, v_k_2973_, v_k_2974_, v_v_2975_, v_p_2976_);
return v___x_2977_;
}
}
else
{
lean_dec(v_h__2_2967_);
lean_dec(v_h__1_2966_);
if (lean_obj_tag(v_p_u2082_2965_) == 0)
{
lean_object* v_k_2978_; lean_object* v_v_2979_; lean_object* v_p_2980_; lean_object* v_k_2981_; lean_object* v___x_2982_; 
lean_dec(v_h__4_2969_);
v_k_2978_ = lean_ctor_get(v_p_u2081_2964_, 0);
lean_inc(v_k_2978_);
v_v_2979_ = lean_ctor_get(v_p_u2081_2964_, 1);
lean_inc(v_v_2979_);
v_p_2980_ = lean_ctor_get(v_p_u2081_2964_, 2);
lean_inc_ref(v_p_2980_);
lean_dec_ref_known(v_p_u2081_2964_, 3);
v_k_2981_ = lean_ctor_get(v_p_u2082_2965_, 0);
lean_inc(v_k_2981_);
lean_dec_ref_known(v_p_u2082_2965_, 1);
v___x_2982_ = lean_apply_4(v_h__3_2968_, v_k_2978_, v_v_2979_, v_p_2980_, v_k_2981_);
return v___x_2982_;
}
else
{
lean_object* v_k_2983_; lean_object* v_v_2984_; lean_object* v_p_2985_; lean_object* v_k_2986_; lean_object* v_v_2987_; lean_object* v_p_2988_; lean_object* v___x_2989_; 
lean_dec(v_h__3_2968_);
v_k_2983_ = lean_ctor_get(v_p_u2081_2964_, 0);
lean_inc(v_k_2983_);
v_v_2984_ = lean_ctor_get(v_p_u2081_2964_, 1);
lean_inc(v_v_2984_);
v_p_2985_ = lean_ctor_get(v_p_u2081_2964_, 2);
lean_inc_ref(v_p_2985_);
lean_dec_ref_known(v_p_u2081_2964_, 3);
v_k_2986_ = lean_ctor_get(v_p_u2082_2965_, 0);
lean_inc(v_k_2986_);
v_v_2987_ = lean_ctor_get(v_p_u2082_2965_, 1);
lean_inc(v_v_2987_);
v_p_2988_ = lean_ctor_get(v_p_u2082_2965_, 2);
lean_inc_ref(v_p_2988_);
lean_dec_ref_known(v_p_u2082_2965_, 3);
v___x_2989_ = lean_apply_6(v_h__4_2969_, v_k_2983_, v_v_2984_, v_p_2985_, v_k_2986_, v_v_2987_, v_p_2988_);
return v___x_2989_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_insert_go_match__1_splitter___redArg(uint8_t v_x_2990_, lean_object* v_h__1_2991_, lean_object* v_h__2_2992_, lean_object* v_h__3_2993_){
_start:
{
switch(v_x_2990_)
{
case 0:
{
lean_object* v___x_2994_; lean_object* v___x_2995_; 
lean_dec(v_h__2_2992_);
lean_dec(v_h__1_2991_);
v___x_2994_ = lean_box(0);
v___x_2995_ = lean_apply_1(v_h__3_2993_, v___x_2994_);
return v___x_2995_;
}
case 1:
{
lean_object* v___x_2996_; lean_object* v___x_2997_; 
lean_dec(v_h__3_2993_);
lean_dec(v_h__2_2992_);
v___x_2996_ = lean_box(0);
v___x_2997_ = lean_apply_1(v_h__1_2991_, v___x_2996_);
return v___x_2997_;
}
default: 
{
lean_object* v___x_2998_; lean_object* v___x_2999_; 
lean_dec(v_h__3_2993_);
lean_dec(v_h__1_2991_);
v___x_2998_ = lean_box(0);
v___x_2999_ = lean_apply_1(v_h__2_2992_, v___x_2998_);
return v___x_2999_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_insert_go_match__1_splitter___redArg___boxed(lean_object* v_x_3000_, lean_object* v_h__1_3001_, lean_object* v_h__2_3002_, lean_object* v_h__3_3003_){
_start:
{
uint8_t v_x_33__boxed_3004_; lean_object* v_res_3005_; 
v_x_33__boxed_3004_ = lean_unbox(v_x_3000_);
v_res_3005_ = l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_insert_go_match__1_splitter___redArg(v_x_33__boxed_3004_, v_h__1_3001_, v_h__2_3002_, v_h__3_3003_);
return v_res_3005_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_insert_go_match__1_splitter(lean_object* v_motive_3006_, uint8_t v_x_3007_, lean_object* v_h__1_3008_, lean_object* v_h__2_3009_, lean_object* v_h__3_3010_){
_start:
{
switch(v_x_3007_)
{
case 0:
{
lean_object* v___x_3011_; lean_object* v___x_3012_; 
lean_dec(v_h__2_3009_);
lean_dec(v_h__1_3008_);
v___x_3011_ = lean_box(0);
v___x_3012_ = lean_apply_1(v_h__3_3010_, v___x_3011_);
return v___x_3012_;
}
case 1:
{
lean_object* v___x_3013_; lean_object* v___x_3014_; 
lean_dec(v_h__3_3010_);
lean_dec(v_h__2_3009_);
v___x_3013_ = lean_box(0);
v___x_3014_ = lean_apply_1(v_h__1_3008_, v___x_3013_);
return v___x_3014_;
}
default: 
{
lean_object* v___x_3015_; lean_object* v___x_3016_; 
lean_dec(v_h__3_3010_);
lean_dec(v_h__1_3008_);
v___x_3015_ = lean_box(0);
v___x_3016_ = lean_apply_1(v_h__2_3009_, v___x_3015_);
return v___x_3016_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_insert_go_match__1_splitter___boxed(lean_object* v_motive_3017_, lean_object* v_x_3018_, lean_object* v_h__1_3019_, lean_object* v_h__2_3020_, lean_object* v_h__3_3021_){
_start:
{
uint8_t v_x_48__boxed_3022_; lean_object* v_res_3023_; 
v_x_48__boxed_3022_ = lean_unbox(v_x_3018_);
v_res_3023_ = l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_insert_go_match__1_splitter(v_motive_3017_, v_x_48__boxed_3022_, v_h__1_3019_, v_h__2_3020_, v_h__3_3021_);
return v_res_3023_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulC_go(lean_object* v_p_u2082_3024_, lean_object* v_c_3025_, lean_object* v_p_u2081_3026_, lean_object* v_acc_3027_){
_start:
{
if (lean_obj_tag(v_p_u2081_3026_) == 0)
{
lean_object* v_k_3028_; lean_object* v___x_3029_; lean_object* v___x_3030_; 
v_k_3028_ = lean_ctor_get(v_p_u2081_3026_, 0);
lean_inc(v_k_3028_);
lean_dec_ref_known(v_p_u2081_3026_, 1);
lean_inc(v_c_3025_);
v___x_3029_ = l_Lean_Grind_CommRing_Poly_mulConstC(v_k_3028_, v_p_u2082_3024_, v_c_3025_);
lean_dec(v_k_3028_);
v___x_3030_ = l_Lean_Grind_CommRing_Poly_combineC(v_acc_3027_, v___x_3029_, v_c_3025_);
return v___x_3030_;
}
else
{
lean_object* v_k_3031_; lean_object* v_v_3032_; lean_object* v_p_3033_; lean_object* v___x_3034_; lean_object* v___x_3035_; 
v_k_3031_ = lean_ctor_get(v_p_u2081_3026_, 0);
lean_inc(v_k_3031_);
v_v_3032_ = lean_ctor_get(v_p_u2081_3026_, 1);
lean_inc(v_v_3032_);
v_p_3033_ = lean_ctor_get(v_p_u2081_3026_, 2);
lean_inc_ref(v_p_3033_);
lean_dec_ref_known(v_p_u2081_3026_, 3);
lean_inc_n(v_c_3025_, 2);
lean_inc_ref(v_p_u2082_3024_);
v___x_3034_ = l_Lean_Grind_CommRing_Poly_mulMonC(v_k_3031_, v_v_3032_, v_p_u2082_3024_, v_c_3025_);
lean_dec(v_k_3031_);
v___x_3035_ = l_Lean_Grind_CommRing_Poly_combineC(v_acc_3027_, v___x_3034_, v_c_3025_);
v_p_u2081_3026_ = v_p_3033_;
v_acc_3027_ = v___x_3035_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulC(lean_object* v_p_u2081_3037_, lean_object* v_p_u2082_3038_, lean_object* v_c_3039_){
_start:
{
lean_object* v___x_3040_; lean_object* v___x_3041_; 
v___x_3040_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
v___x_3041_ = l_Lean_Grind_CommRing_Poly_mulC_go(v_p_u2082_3038_, v_c_3039_, v_p_u2081_3037_, v___x_3040_);
return v___x_3041_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulC__nc_go(lean_object* v_p_u2082_3042_, lean_object* v_c_3043_, lean_object* v_p_u2081_3044_, lean_object* v_acc_3045_){
_start:
{
if (lean_obj_tag(v_p_u2081_3044_) == 0)
{
lean_object* v_k_3046_; lean_object* v___x_3047_; lean_object* v___x_3048_; 
v_k_3046_ = lean_ctor_get(v_p_u2081_3044_, 0);
lean_inc(v_k_3046_);
lean_dec_ref_known(v_p_u2081_3044_, 1);
lean_inc(v_c_3043_);
v___x_3047_ = l_Lean_Grind_CommRing_Poly_mulConstC(v_k_3046_, v_p_u2082_3042_, v_c_3043_);
lean_dec(v_k_3046_);
v___x_3048_ = l_Lean_Grind_CommRing_Poly_combineC(v_acc_3045_, v___x_3047_, v_c_3043_);
return v___x_3048_;
}
else
{
lean_object* v_k_3049_; lean_object* v_v_3050_; lean_object* v_p_3051_; lean_object* v___x_3052_; lean_object* v___x_3053_; 
v_k_3049_ = lean_ctor_get(v_p_u2081_3044_, 0);
lean_inc(v_k_3049_);
v_v_3050_ = lean_ctor_get(v_p_u2081_3044_, 1);
lean_inc(v_v_3050_);
v_p_3051_ = lean_ctor_get(v_p_u2081_3044_, 2);
lean_inc_ref(v_p_3051_);
lean_dec_ref_known(v_p_u2081_3044_, 3);
lean_inc_n(v_c_3043_, 2);
lean_inc_ref(v_p_u2082_3042_);
v___x_3052_ = l_Lean_Grind_CommRing_Poly_mulMonC__nc(v_k_3049_, v_v_3050_, v_p_u2082_3042_, v_c_3043_);
lean_dec(v_k_3049_);
v___x_3053_ = l_Lean_Grind_CommRing_Poly_combineC(v_acc_3045_, v___x_3052_, v_c_3043_);
v_p_u2081_3044_ = v_p_3051_;
v_acc_3045_ = v___x_3053_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulC__nc(lean_object* v_p_u2081_3055_, lean_object* v_p_u2082_3056_, lean_object* v_c_3057_){
_start:
{
lean_object* v___x_3058_; lean_object* v___x_3059_; 
v___x_3058_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
v___x_3059_ = l_Lean_Grind_CommRing_Poly_mulC__nc_go(v_p_u2082_3056_, v_c_3057_, v_p_u2081_3055_, v___x_3058_);
return v___x_3059_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_powC(lean_object* v_p_3060_, lean_object* v_k_3061_, lean_object* v_c_3062_){
_start:
{
lean_object* v_zero_3063_; uint8_t v_isZero_3064_; 
v_zero_3063_ = lean_unsigned_to_nat(0u);
v_isZero_3064_ = lean_nat_dec_eq(v_k_3061_, v_zero_3063_);
if (v_isZero_3064_ == 1)
{
lean_object* v___x_3065_; 
lean_dec(v_c_3062_);
lean_dec_ref(v_p_3060_);
v___x_3065_ = lean_obj_once(&l_Lean_Grind_CommRing_Poly_pow___closed__0, &l_Lean_Grind_CommRing_Poly_pow___closed__0_once, _init_l_Lean_Grind_CommRing_Poly_pow___closed__0);
return v___x_3065_;
}
else
{
lean_object* v_one_3066_; lean_object* v_n_3067_; uint8_t v___x_3068_; 
v_one_3066_ = lean_unsigned_to_nat(1u);
v_n_3067_ = lean_nat_sub(v_k_3061_, v_one_3066_);
v___x_3068_ = lean_nat_dec_eq(v_n_3067_, v_zero_3063_);
if (v___x_3068_ == 0)
{
lean_object* v___x_3069_; lean_object* v___x_3070_; 
lean_inc(v_c_3062_);
lean_inc_ref(v_p_3060_);
v___x_3069_ = l_Lean_Grind_CommRing_Poly_powC(v_p_3060_, v_n_3067_, v_c_3062_);
lean_dec(v_n_3067_);
v___x_3070_ = l_Lean_Grind_CommRing_Poly_mulC(v_p_3060_, v___x_3069_, v_c_3062_);
return v___x_3070_;
}
else
{
lean_dec(v_n_3067_);
lean_dec(v_c_3062_);
return v_p_3060_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_powC___boxed(lean_object* v_p_3071_, lean_object* v_k_3072_, lean_object* v_c_3073_){
_start:
{
lean_object* v_res_3074_; 
v_res_3074_ = l_Lean_Grind_CommRing_Poly_powC(v_p_3071_, v_k_3072_, v_c_3073_);
lean_dec(v_k_3072_);
return v_res_3074_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_powC__nc(lean_object* v_p_3075_, lean_object* v_k_3076_, lean_object* v_c_3077_){
_start:
{
lean_object* v_zero_3078_; uint8_t v_isZero_3079_; 
v_zero_3078_ = lean_unsigned_to_nat(0u);
v_isZero_3079_ = lean_nat_dec_eq(v_k_3076_, v_zero_3078_);
if (v_isZero_3079_ == 1)
{
lean_object* v___x_3080_; 
lean_dec(v_c_3077_);
lean_dec_ref(v_p_3075_);
v___x_3080_ = lean_obj_once(&l_Lean_Grind_CommRing_Poly_pow___closed__0, &l_Lean_Grind_CommRing_Poly_pow___closed__0_once, _init_l_Lean_Grind_CommRing_Poly_pow___closed__0);
return v___x_3080_;
}
else
{
lean_object* v_one_3081_; lean_object* v_n_3082_; uint8_t v___x_3083_; 
v_one_3081_ = lean_unsigned_to_nat(1u);
v_n_3082_ = lean_nat_sub(v_k_3076_, v_one_3081_);
v___x_3083_ = lean_nat_dec_eq(v_n_3082_, v_zero_3078_);
if (v___x_3083_ == 0)
{
lean_object* v___x_3084_; lean_object* v___x_3085_; 
lean_inc(v_c_3077_);
lean_inc_ref(v_p_3075_);
v___x_3084_ = l_Lean_Grind_CommRing_Poly_powC__nc(v_p_3075_, v_n_3082_, v_c_3077_);
lean_dec(v_n_3082_);
v___x_3085_ = l_Lean_Grind_CommRing_Poly_mulC__nc(v___x_3084_, v_p_3075_, v_c_3077_);
return v___x_3085_;
}
else
{
lean_dec(v_n_3082_);
lean_dec(v_c_3077_);
return v_p_3075_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_powC__nc___boxed(lean_object* v_p_3086_, lean_object* v_k_3087_, lean_object* v_c_3088_){
_start:
{
lean_object* v_res_3089_; 
v_res_3089_ = l_Lean_Grind_CommRing_Poly_powC__nc(v_p_3086_, v_k_3087_, v_c_3088_);
lean_dec(v_k_3087_);
return v_res_3089_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_toPolyC_go(lean_object* v_c_3090_, lean_object* v_a_3091_){
_start:
{
lean_object* v_k_3093_; 
switch(lean_obj_tag(v_a_3091_))
{
case 1:
{
lean_object* v_k_3097_; lean_object* v___x_3099_; uint8_t v_isShared_3100_; uint8_t v_isSharedCheck_3107_; 
v_k_3097_ = lean_ctor_get(v_a_3091_, 0);
v_isSharedCheck_3107_ = !lean_is_exclusive(v_a_3091_);
if (v_isSharedCheck_3107_ == 0)
{
v___x_3099_ = v_a_3091_;
v_isShared_3100_ = v_isSharedCheck_3107_;
goto v_resetjp_3098_;
}
else
{
lean_inc(v_k_3097_);
lean_dec(v_a_3091_);
v___x_3099_ = lean_box(0);
v_isShared_3100_ = v_isSharedCheck_3107_;
goto v_resetjp_3098_;
}
v_resetjp_3098_:
{
lean_object* v___x_3101_; lean_object* v___x_3102_; lean_object* v___x_3103_; lean_object* v___x_3105_; 
v___x_3101_ = lean_nat_to_int(v_k_3097_);
v___x_3102_ = lean_nat_to_int(v_c_3090_);
v___x_3103_ = lean_int_emod(v___x_3101_, v___x_3102_);
lean_dec(v___x_3102_);
lean_dec(v___x_3101_);
if (v_isShared_3100_ == 0)
{
lean_ctor_set_tag(v___x_3099_, 0);
lean_ctor_set(v___x_3099_, 0, v___x_3103_);
v___x_3105_ = v___x_3099_;
goto v_reusejp_3104_;
}
else
{
lean_object* v_reuseFailAlloc_3106_; 
v_reuseFailAlloc_3106_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3106_, 0, v___x_3103_);
v___x_3105_ = v_reuseFailAlloc_3106_;
goto v_reusejp_3104_;
}
v_reusejp_3104_:
{
return v___x_3105_;
}
}
}
case 3:
{
lean_object* v_i_3108_; lean_object* v___x_3109_; 
lean_dec(v_c_3090_);
v_i_3108_ = lean_ctor_get(v_a_3091_, 0);
lean_inc(v_i_3108_);
lean_dec_ref_known(v_a_3091_, 1);
v___x_3109_ = l_Lean_Grind_CommRing_Poly_ofVar(v_i_3108_);
return v___x_3109_;
}
case 4:
{
lean_object* v_a_3110_; lean_object* v___x_3111_; lean_object* v___x_3112_; lean_object* v___x_3113_; 
v_a_3110_ = lean_ctor_get(v_a_3091_, 0);
lean_inc_ref(v_a_3110_);
lean_dec_ref_known(v_a_3091_, 1);
v___x_3111_ = lean_obj_once(&l_Lean_Grind_CommRing_Expr_toPoly___closed__0, &l_Lean_Grind_CommRing_Expr_toPoly___closed__0_once, _init_l_Lean_Grind_CommRing_Expr_toPoly___closed__0);
lean_inc(v_c_3090_);
v___x_3112_ = l_Lean_Grind_CommRing_Expr_toPolyC_go(v_c_3090_, v_a_3110_);
v___x_3113_ = l_Lean_Grind_CommRing_Poly_mulConstC(v___x_3111_, v___x_3112_, v_c_3090_);
return v___x_3113_;
}
case 5:
{
lean_object* v_a_3114_; lean_object* v_b_3115_; lean_object* v___x_3116_; lean_object* v___x_3117_; lean_object* v___x_3118_; 
v_a_3114_ = lean_ctor_get(v_a_3091_, 0);
lean_inc_ref(v_a_3114_);
v_b_3115_ = lean_ctor_get(v_a_3091_, 1);
lean_inc_ref(v_b_3115_);
lean_dec_ref_known(v_a_3091_, 2);
lean_inc_n(v_c_3090_, 2);
v___x_3116_ = l_Lean_Grind_CommRing_Expr_toPolyC_go(v_c_3090_, v_a_3114_);
v___x_3117_ = l_Lean_Grind_CommRing_Expr_toPolyC_go(v_c_3090_, v_b_3115_);
v___x_3118_ = l_Lean_Grind_CommRing_Poly_combineC(v___x_3116_, v___x_3117_, v_c_3090_);
return v___x_3118_;
}
case 6:
{
lean_object* v_a_3119_; lean_object* v_b_3120_; lean_object* v___x_3121_; lean_object* v___x_3122_; lean_object* v___x_3123_; lean_object* v___x_3124_; lean_object* v___x_3125_; 
v_a_3119_ = lean_ctor_get(v_a_3091_, 0);
lean_inc_ref(v_a_3119_);
v_b_3120_ = lean_ctor_get(v_a_3091_, 1);
lean_inc_ref(v_b_3120_);
lean_dec_ref_known(v_a_3091_, 2);
lean_inc_n(v_c_3090_, 3);
v___x_3121_ = l_Lean_Grind_CommRing_Expr_toPolyC_go(v_c_3090_, v_a_3119_);
v___x_3122_ = lean_obj_once(&l_Lean_Grind_CommRing_Expr_toPoly___closed__0, &l_Lean_Grind_CommRing_Expr_toPoly___closed__0_once, _init_l_Lean_Grind_CommRing_Expr_toPoly___closed__0);
v___x_3123_ = l_Lean_Grind_CommRing_Expr_toPolyC_go(v_c_3090_, v_b_3120_);
v___x_3124_ = l_Lean_Grind_CommRing_Poly_mulConstC(v___x_3122_, v___x_3123_, v_c_3090_);
v___x_3125_ = l_Lean_Grind_CommRing_Poly_combineC(v___x_3121_, v___x_3124_, v_c_3090_);
return v___x_3125_;
}
case 7:
{
lean_object* v_a_3126_; lean_object* v_b_3127_; lean_object* v___x_3128_; lean_object* v___x_3129_; lean_object* v___x_3130_; 
v_a_3126_ = lean_ctor_get(v_a_3091_, 0);
lean_inc_ref(v_a_3126_);
v_b_3127_ = lean_ctor_get(v_a_3091_, 1);
lean_inc_ref(v_b_3127_);
lean_dec_ref_known(v_a_3091_, 2);
lean_inc_n(v_c_3090_, 2);
v___x_3128_ = l_Lean_Grind_CommRing_Expr_toPolyC_go(v_c_3090_, v_a_3126_);
v___x_3129_ = l_Lean_Grind_CommRing_Expr_toPolyC_go(v_c_3090_, v_b_3127_);
v___x_3130_ = l_Lean_Grind_CommRing_Poly_mulC(v___x_3128_, v___x_3129_, v_c_3090_);
return v___x_3130_;
}
case 8:
{
lean_object* v_a_3131_; lean_object* v_k_3132_; lean_object* v___x_3134_; uint8_t v_isShared_3135_; uint8_t v_isSharedCheck_3159_; 
v_a_3131_ = lean_ctor_get(v_a_3091_, 0);
v_k_3132_ = lean_ctor_get(v_a_3091_, 1);
v_isSharedCheck_3159_ = !lean_is_exclusive(v_a_3091_);
if (v_isSharedCheck_3159_ == 0)
{
v___x_3134_ = v_a_3091_;
v_isShared_3135_ = v_isSharedCheck_3159_;
goto v_resetjp_3133_;
}
else
{
lean_inc(v_k_3132_);
lean_inc(v_a_3131_);
lean_dec(v_a_3091_);
v___x_3134_ = lean_box(0);
v_isShared_3135_ = v_isSharedCheck_3159_;
goto v_resetjp_3133_;
}
v_resetjp_3133_:
{
lean_object* v___x_3136_; uint8_t v___x_3137_; 
v___x_3136_ = lean_unsigned_to_nat(0u);
v___x_3137_ = lean_nat_dec_eq(v_k_3132_, v___x_3136_);
if (v___x_3137_ == 0)
{
switch(lean_obj_tag(v_a_3131_))
{
case 0:
{
lean_object* v_k_3138_; lean_object* v___x_3140_; uint8_t v_isShared_3141_; uint8_t v_isSharedCheck_3148_; 
lean_del_object(v___x_3134_);
v_k_3138_ = lean_ctor_get(v_a_3131_, 0);
v_isSharedCheck_3148_ = !lean_is_exclusive(v_a_3131_);
if (v_isSharedCheck_3148_ == 0)
{
v___x_3140_ = v_a_3131_;
v_isShared_3141_ = v_isSharedCheck_3148_;
goto v_resetjp_3139_;
}
else
{
lean_inc(v_k_3138_);
lean_dec(v_a_3131_);
v___x_3140_ = lean_box(0);
v_isShared_3141_ = v_isSharedCheck_3148_;
goto v_resetjp_3139_;
}
v_resetjp_3139_:
{
lean_object* v___x_3142_; lean_object* v___x_3143_; lean_object* v___x_3144_; lean_object* v___x_3146_; 
v___x_3142_ = l_Int_pow(v_k_3138_, v_k_3132_);
lean_dec(v_k_3132_);
lean_dec(v_k_3138_);
v___x_3143_ = lean_nat_to_int(v_c_3090_);
v___x_3144_ = lean_int_emod(v___x_3142_, v___x_3143_);
lean_dec(v___x_3143_);
lean_dec(v___x_3142_);
if (v_isShared_3141_ == 0)
{
lean_ctor_set(v___x_3140_, 0, v___x_3144_);
v___x_3146_ = v___x_3140_;
goto v_reusejp_3145_;
}
else
{
lean_object* v_reuseFailAlloc_3147_; 
v_reuseFailAlloc_3147_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3147_, 0, v___x_3144_);
v___x_3146_ = v_reuseFailAlloc_3147_;
goto v_reusejp_3145_;
}
v_reusejp_3145_:
{
return v___x_3146_;
}
}
}
case 3:
{
lean_object* v_i_3149_; lean_object* v___x_3151_; 
lean_dec(v_c_3090_);
v_i_3149_ = lean_ctor_get(v_a_3131_, 0);
lean_inc(v_i_3149_);
lean_dec_ref_known(v_a_3131_, 1);
if (v_isShared_3135_ == 0)
{
lean_ctor_set_tag(v___x_3134_, 0);
lean_ctor_set(v___x_3134_, 0, v_i_3149_);
v___x_3151_ = v___x_3134_;
goto v_reusejp_3150_;
}
else
{
lean_object* v_reuseFailAlloc_3155_; 
v_reuseFailAlloc_3155_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3155_, 0, v_i_3149_);
lean_ctor_set(v_reuseFailAlloc_3155_, 1, v_k_3132_);
v___x_3151_ = v_reuseFailAlloc_3155_;
goto v_reusejp_3150_;
}
v_reusejp_3150_:
{
lean_object* v___x_3152_; lean_object* v___x_3153_; lean_object* v___x_3154_; 
v___x_3152_ = lean_box(0);
v___x_3153_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3153_, 0, v___x_3151_);
lean_ctor_set(v___x_3153_, 1, v___x_3152_);
v___x_3154_ = l_Lean_Grind_CommRing_Poly_ofMon(v___x_3153_);
return v___x_3154_;
}
}
default: 
{
lean_object* v___x_3156_; lean_object* v___x_3157_; 
lean_del_object(v___x_3134_);
lean_inc(v_c_3090_);
v___x_3156_ = l_Lean_Grind_CommRing_Expr_toPolyC_go(v_c_3090_, v_a_3131_);
v___x_3157_ = l_Lean_Grind_CommRing_Poly_powC(v___x_3156_, v_k_3132_, v_c_3090_);
lean_dec(v_k_3132_);
return v___x_3157_;
}
}
}
else
{
lean_object* v___x_3158_; 
lean_del_object(v___x_3134_);
lean_dec(v_k_3132_);
lean_dec_ref(v_a_3131_);
lean_dec(v_c_3090_);
v___x_3158_ = lean_obj_once(&l_Lean_Grind_CommRing_Poly_pow___closed__0, &l_Lean_Grind_CommRing_Poly_pow___closed__0_once, _init_l_Lean_Grind_CommRing_Poly_pow___closed__0);
return v___x_3158_;
}
}
}
default: 
{
lean_object* v_k_3160_; 
v_k_3160_ = lean_ctor_get(v_a_3091_, 0);
lean_inc(v_k_3160_);
lean_dec_ref(v_a_3091_);
v_k_3093_ = v_k_3160_;
goto v___jp_3092_;
}
}
v___jp_3092_:
{
lean_object* v___x_3094_; lean_object* v___x_3095_; lean_object* v___x_3096_; 
v___x_3094_ = lean_nat_to_int(v_c_3090_);
v___x_3095_ = lean_int_emod(v_k_3093_, v___x_3094_);
lean_dec(v___x_3094_);
lean_dec(v_k_3093_);
v___x_3096_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3096_, 0, v___x_3095_);
return v___x_3096_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_toPolyC(lean_object* v_e_3161_, lean_object* v_c_3162_){
_start:
{
lean_object* v___x_3163_; 
v___x_3163_ = l_Lean_Grind_CommRing_Expr_toPolyC_go(v_c_3162_, v_e_3161_);
return v___x_3163_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_toPolyC__nc_go(lean_object* v_c_3164_, lean_object* v_a_3165_){
_start:
{
lean_object* v_k_3167_; 
switch(lean_obj_tag(v_a_3165_))
{
case 1:
{
lean_object* v_k_3171_; lean_object* v___x_3173_; uint8_t v_isShared_3174_; uint8_t v_isSharedCheck_3181_; 
v_k_3171_ = lean_ctor_get(v_a_3165_, 0);
v_isSharedCheck_3181_ = !lean_is_exclusive(v_a_3165_);
if (v_isSharedCheck_3181_ == 0)
{
v___x_3173_ = v_a_3165_;
v_isShared_3174_ = v_isSharedCheck_3181_;
goto v_resetjp_3172_;
}
else
{
lean_inc(v_k_3171_);
lean_dec(v_a_3165_);
v___x_3173_ = lean_box(0);
v_isShared_3174_ = v_isSharedCheck_3181_;
goto v_resetjp_3172_;
}
v_resetjp_3172_:
{
lean_object* v___x_3175_; lean_object* v___x_3176_; lean_object* v___x_3177_; lean_object* v___x_3179_; 
v___x_3175_ = lean_nat_to_int(v_k_3171_);
v___x_3176_ = lean_nat_to_int(v_c_3164_);
v___x_3177_ = lean_int_emod(v___x_3175_, v___x_3176_);
lean_dec(v___x_3176_);
lean_dec(v___x_3175_);
if (v_isShared_3174_ == 0)
{
lean_ctor_set_tag(v___x_3173_, 0);
lean_ctor_set(v___x_3173_, 0, v___x_3177_);
v___x_3179_ = v___x_3173_;
goto v_reusejp_3178_;
}
else
{
lean_object* v_reuseFailAlloc_3180_; 
v_reuseFailAlloc_3180_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3180_, 0, v___x_3177_);
v___x_3179_ = v_reuseFailAlloc_3180_;
goto v_reusejp_3178_;
}
v_reusejp_3178_:
{
return v___x_3179_;
}
}
}
case 3:
{
lean_object* v_i_3182_; lean_object* v___x_3183_; 
lean_dec(v_c_3164_);
v_i_3182_ = lean_ctor_get(v_a_3165_, 0);
lean_inc(v_i_3182_);
lean_dec_ref_known(v_a_3165_, 1);
v___x_3183_ = l_Lean_Grind_CommRing_Poly_ofVar(v_i_3182_);
return v___x_3183_;
}
case 4:
{
lean_object* v_a_3184_; lean_object* v___x_3185_; lean_object* v___x_3186_; lean_object* v___x_3187_; 
v_a_3184_ = lean_ctor_get(v_a_3165_, 0);
lean_inc_ref(v_a_3184_);
lean_dec_ref_known(v_a_3165_, 1);
v___x_3185_ = lean_obj_once(&l_Lean_Grind_CommRing_Expr_toPoly___closed__0, &l_Lean_Grind_CommRing_Expr_toPoly___closed__0_once, _init_l_Lean_Grind_CommRing_Expr_toPoly___closed__0);
lean_inc(v_c_3164_);
v___x_3186_ = l_Lean_Grind_CommRing_Expr_toPolyC__nc_go(v_c_3164_, v_a_3184_);
v___x_3187_ = l_Lean_Grind_CommRing_Poly_mulConstC(v___x_3185_, v___x_3186_, v_c_3164_);
return v___x_3187_;
}
case 5:
{
lean_object* v_a_3188_; lean_object* v_b_3189_; lean_object* v___x_3190_; lean_object* v___x_3191_; lean_object* v___x_3192_; 
v_a_3188_ = lean_ctor_get(v_a_3165_, 0);
lean_inc_ref(v_a_3188_);
v_b_3189_ = lean_ctor_get(v_a_3165_, 1);
lean_inc_ref(v_b_3189_);
lean_dec_ref_known(v_a_3165_, 2);
lean_inc_n(v_c_3164_, 2);
v___x_3190_ = l_Lean_Grind_CommRing_Expr_toPolyC__nc_go(v_c_3164_, v_a_3188_);
v___x_3191_ = l_Lean_Grind_CommRing_Expr_toPolyC__nc_go(v_c_3164_, v_b_3189_);
v___x_3192_ = l_Lean_Grind_CommRing_Poly_combineC(v___x_3190_, v___x_3191_, v_c_3164_);
return v___x_3192_;
}
case 6:
{
lean_object* v_a_3193_; lean_object* v_b_3194_; lean_object* v___x_3195_; lean_object* v___x_3196_; lean_object* v___x_3197_; lean_object* v___x_3198_; lean_object* v___x_3199_; 
v_a_3193_ = lean_ctor_get(v_a_3165_, 0);
lean_inc_ref(v_a_3193_);
v_b_3194_ = lean_ctor_get(v_a_3165_, 1);
lean_inc_ref(v_b_3194_);
lean_dec_ref_known(v_a_3165_, 2);
lean_inc_n(v_c_3164_, 3);
v___x_3195_ = l_Lean_Grind_CommRing_Expr_toPolyC__nc_go(v_c_3164_, v_a_3193_);
v___x_3196_ = lean_obj_once(&l_Lean_Grind_CommRing_Expr_toPoly___closed__0, &l_Lean_Grind_CommRing_Expr_toPoly___closed__0_once, _init_l_Lean_Grind_CommRing_Expr_toPoly___closed__0);
v___x_3197_ = l_Lean_Grind_CommRing_Expr_toPolyC__nc_go(v_c_3164_, v_b_3194_);
v___x_3198_ = l_Lean_Grind_CommRing_Poly_mulConstC(v___x_3196_, v___x_3197_, v_c_3164_);
v___x_3199_ = l_Lean_Grind_CommRing_Poly_combineC(v___x_3195_, v___x_3198_, v_c_3164_);
return v___x_3199_;
}
case 7:
{
lean_object* v_a_3200_; lean_object* v_b_3201_; lean_object* v___x_3202_; lean_object* v___x_3203_; lean_object* v___x_3204_; 
v_a_3200_ = lean_ctor_get(v_a_3165_, 0);
lean_inc_ref(v_a_3200_);
v_b_3201_ = lean_ctor_get(v_a_3165_, 1);
lean_inc_ref(v_b_3201_);
lean_dec_ref_known(v_a_3165_, 2);
lean_inc_n(v_c_3164_, 2);
v___x_3202_ = l_Lean_Grind_CommRing_Expr_toPolyC__nc_go(v_c_3164_, v_a_3200_);
v___x_3203_ = l_Lean_Grind_CommRing_Expr_toPolyC__nc_go(v_c_3164_, v_b_3201_);
v___x_3204_ = l_Lean_Grind_CommRing_Poly_mulC__nc(v___x_3202_, v___x_3203_, v_c_3164_);
return v___x_3204_;
}
case 8:
{
lean_object* v_a_3205_; lean_object* v_k_3206_; lean_object* v___x_3208_; uint8_t v_isShared_3209_; uint8_t v_isSharedCheck_3233_; 
v_a_3205_ = lean_ctor_get(v_a_3165_, 0);
v_k_3206_ = lean_ctor_get(v_a_3165_, 1);
v_isSharedCheck_3233_ = !lean_is_exclusive(v_a_3165_);
if (v_isSharedCheck_3233_ == 0)
{
v___x_3208_ = v_a_3165_;
v_isShared_3209_ = v_isSharedCheck_3233_;
goto v_resetjp_3207_;
}
else
{
lean_inc(v_k_3206_);
lean_inc(v_a_3205_);
lean_dec(v_a_3165_);
v___x_3208_ = lean_box(0);
v_isShared_3209_ = v_isSharedCheck_3233_;
goto v_resetjp_3207_;
}
v_resetjp_3207_:
{
lean_object* v___x_3210_; uint8_t v___x_3211_; 
v___x_3210_ = lean_unsigned_to_nat(0u);
v___x_3211_ = lean_nat_dec_eq(v_k_3206_, v___x_3210_);
if (v___x_3211_ == 0)
{
switch(lean_obj_tag(v_a_3205_))
{
case 0:
{
lean_object* v_k_3212_; lean_object* v___x_3214_; uint8_t v_isShared_3215_; uint8_t v_isSharedCheck_3222_; 
lean_del_object(v___x_3208_);
v_k_3212_ = lean_ctor_get(v_a_3205_, 0);
v_isSharedCheck_3222_ = !lean_is_exclusive(v_a_3205_);
if (v_isSharedCheck_3222_ == 0)
{
v___x_3214_ = v_a_3205_;
v_isShared_3215_ = v_isSharedCheck_3222_;
goto v_resetjp_3213_;
}
else
{
lean_inc(v_k_3212_);
lean_dec(v_a_3205_);
v___x_3214_ = lean_box(0);
v_isShared_3215_ = v_isSharedCheck_3222_;
goto v_resetjp_3213_;
}
v_resetjp_3213_:
{
lean_object* v___x_3216_; lean_object* v___x_3217_; lean_object* v___x_3218_; lean_object* v___x_3220_; 
v___x_3216_ = l_Int_pow(v_k_3212_, v_k_3206_);
lean_dec(v_k_3206_);
lean_dec(v_k_3212_);
v___x_3217_ = lean_nat_to_int(v_c_3164_);
v___x_3218_ = lean_int_emod(v___x_3216_, v___x_3217_);
lean_dec(v___x_3217_);
lean_dec(v___x_3216_);
if (v_isShared_3215_ == 0)
{
lean_ctor_set(v___x_3214_, 0, v___x_3218_);
v___x_3220_ = v___x_3214_;
goto v_reusejp_3219_;
}
else
{
lean_object* v_reuseFailAlloc_3221_; 
v_reuseFailAlloc_3221_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3221_, 0, v___x_3218_);
v___x_3220_ = v_reuseFailAlloc_3221_;
goto v_reusejp_3219_;
}
v_reusejp_3219_:
{
return v___x_3220_;
}
}
}
case 3:
{
lean_object* v_i_3223_; lean_object* v___x_3225_; 
lean_dec(v_c_3164_);
v_i_3223_ = lean_ctor_get(v_a_3205_, 0);
lean_inc(v_i_3223_);
lean_dec_ref_known(v_a_3205_, 1);
if (v_isShared_3209_ == 0)
{
lean_ctor_set_tag(v___x_3208_, 0);
lean_ctor_set(v___x_3208_, 0, v_i_3223_);
v___x_3225_ = v___x_3208_;
goto v_reusejp_3224_;
}
else
{
lean_object* v_reuseFailAlloc_3229_; 
v_reuseFailAlloc_3229_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3229_, 0, v_i_3223_);
lean_ctor_set(v_reuseFailAlloc_3229_, 1, v_k_3206_);
v___x_3225_ = v_reuseFailAlloc_3229_;
goto v_reusejp_3224_;
}
v_reusejp_3224_:
{
lean_object* v___x_3226_; lean_object* v___x_3227_; lean_object* v___x_3228_; 
v___x_3226_ = lean_box(0);
v___x_3227_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3227_, 0, v___x_3225_);
lean_ctor_set(v___x_3227_, 1, v___x_3226_);
v___x_3228_ = l_Lean_Grind_CommRing_Poly_ofMon(v___x_3227_);
return v___x_3228_;
}
}
default: 
{
lean_object* v___x_3230_; lean_object* v___x_3231_; 
lean_del_object(v___x_3208_);
lean_inc(v_c_3164_);
v___x_3230_ = l_Lean_Grind_CommRing_Expr_toPolyC__nc_go(v_c_3164_, v_a_3205_);
v___x_3231_ = l_Lean_Grind_CommRing_Poly_powC__nc(v___x_3230_, v_k_3206_, v_c_3164_);
lean_dec(v_k_3206_);
return v___x_3231_;
}
}
}
else
{
lean_object* v___x_3232_; 
lean_del_object(v___x_3208_);
lean_dec(v_k_3206_);
lean_dec_ref(v_a_3205_);
lean_dec(v_c_3164_);
v___x_3232_ = lean_obj_once(&l_Lean_Grind_CommRing_Poly_pow___closed__0, &l_Lean_Grind_CommRing_Poly_pow___closed__0_once, _init_l_Lean_Grind_CommRing_Poly_pow___closed__0);
return v___x_3232_;
}
}
}
default: 
{
lean_object* v_k_3234_; 
v_k_3234_ = lean_ctor_get(v_a_3165_, 0);
lean_inc(v_k_3234_);
lean_dec_ref(v_a_3165_);
v_k_3167_ = v_k_3234_;
goto v___jp_3166_;
}
}
v___jp_3166_:
{
lean_object* v___x_3168_; lean_object* v___x_3169_; lean_object* v___x_3170_; 
v___x_3168_ = lean_nat_to_int(v_c_3164_);
v___x_3169_ = lean_int_emod(v_k_3167_, v___x_3168_);
lean_dec(v___x_3168_);
lean_dec(v_k_3167_);
v___x_3170_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3170_, 0, v___x_3169_);
return v___x_3170_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_toPolyC__nc(lean_object* v_e_3235_, lean_object* v_c_3236_){
_start:
{
lean_object* v___x_3237_; 
v___x_3237_ = l_Lean_Grind_CommRing_Expr_toPolyC__nc_go(v_c_3236_, v_e_3235_);
return v___x_3237_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Power_toExpr(lean_object* v_pw_3238_){
_start:
{
lean_object* v_x_3239_; lean_object* v_k_3240_; lean_object* v___x_3242_; uint8_t v_isShared_3243_; uint8_t v_isSharedCheck_3251_; 
v_x_3239_ = lean_ctor_get(v_pw_3238_, 0);
v_k_3240_ = lean_ctor_get(v_pw_3238_, 1);
v_isSharedCheck_3251_ = !lean_is_exclusive(v_pw_3238_);
if (v_isSharedCheck_3251_ == 0)
{
v___x_3242_ = v_pw_3238_;
v_isShared_3243_ = v_isSharedCheck_3251_;
goto v_resetjp_3241_;
}
else
{
lean_inc(v_k_3240_);
lean_inc(v_x_3239_);
lean_dec(v_pw_3238_);
v___x_3242_ = lean_box(0);
v_isShared_3243_ = v_isSharedCheck_3251_;
goto v_resetjp_3241_;
}
v_resetjp_3241_:
{
lean_object* v___x_3244_; uint8_t v___x_3245_; 
v___x_3244_ = lean_unsigned_to_nat(1u);
v___x_3245_ = lean_nat_dec_eq(v_k_3240_, v___x_3244_);
if (v___x_3245_ == 0)
{
lean_object* v___x_3246_; lean_object* v___x_3248_; 
v___x_3246_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3246_, 0, v_x_3239_);
if (v_isShared_3243_ == 0)
{
lean_ctor_set_tag(v___x_3242_, 8);
lean_ctor_set(v___x_3242_, 0, v___x_3246_);
v___x_3248_ = v___x_3242_;
goto v_reusejp_3247_;
}
else
{
lean_object* v_reuseFailAlloc_3249_; 
v_reuseFailAlloc_3249_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3249_, 0, v___x_3246_);
lean_ctor_set(v_reuseFailAlloc_3249_, 1, v_k_3240_);
v___x_3248_ = v_reuseFailAlloc_3249_;
goto v_reusejp_3247_;
}
v_reusejp_3247_:
{
return v___x_3248_;
}
}
else
{
lean_object* v___x_3250_; 
lean_del_object(v___x_3242_);
lean_dec(v_k_3240_);
v___x_3250_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3250_, 0, v_x_3239_);
return v___x_3250_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_toExpr_go(lean_object* v_m_3252_, lean_object* v_acc_3253_){
_start:
{
if (lean_obj_tag(v_m_3252_) == 0)
{
return v_acc_3253_;
}
else
{
lean_object* v_p_3254_; lean_object* v_m_3255_; lean_object* v___x_3257_; uint8_t v_isShared_3258_; uint8_t v_isSharedCheck_3264_; 
v_p_3254_ = lean_ctor_get(v_m_3252_, 0);
v_m_3255_ = lean_ctor_get(v_m_3252_, 1);
v_isSharedCheck_3264_ = !lean_is_exclusive(v_m_3252_);
if (v_isSharedCheck_3264_ == 0)
{
v___x_3257_ = v_m_3252_;
v_isShared_3258_ = v_isSharedCheck_3264_;
goto v_resetjp_3256_;
}
else
{
lean_inc(v_m_3255_);
lean_inc(v_p_3254_);
lean_dec(v_m_3252_);
v___x_3257_ = lean_box(0);
v_isShared_3258_ = v_isSharedCheck_3264_;
goto v_resetjp_3256_;
}
v_resetjp_3256_:
{
lean_object* v___x_3259_; lean_object* v___x_3261_; 
v___x_3259_ = l_Lean_Grind_CommRing_Power_toExpr(v_p_3254_);
if (v_isShared_3258_ == 0)
{
lean_ctor_set_tag(v___x_3257_, 7);
lean_ctor_set(v___x_3257_, 1, v___x_3259_);
lean_ctor_set(v___x_3257_, 0, v_acc_3253_);
v___x_3261_ = v___x_3257_;
goto v_reusejp_3260_;
}
else
{
lean_object* v_reuseFailAlloc_3263_; 
v_reuseFailAlloc_3263_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3263_, 0, v_acc_3253_);
lean_ctor_set(v_reuseFailAlloc_3263_, 1, v___x_3259_);
v___x_3261_ = v_reuseFailAlloc_3263_;
goto v_reusejp_3260_;
}
v_reusejp_3260_:
{
v_m_3252_ = v_m_3255_;
v_acc_3253_ = v___x_3261_;
goto _start;
}
}
}
}
}
static lean_object* _init_l_Lean_Grind_CommRing_Mon_toExpr___closed__0(void){
_start:
{
lean_object* v___x_3265_; lean_object* v___x_3266_; 
v___x_3265_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___x_3266_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3266_, 0, v___x_3265_);
return v___x_3266_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_toExpr(lean_object* v_m_3267_){
_start:
{
if (lean_obj_tag(v_m_3267_) == 0)
{
lean_object* v___x_3268_; 
v___x_3268_ = lean_obj_once(&l_Lean_Grind_CommRing_Mon_toExpr___closed__0, &l_Lean_Grind_CommRing_Mon_toExpr___closed__0_once, _init_l_Lean_Grind_CommRing_Mon_toExpr___closed__0);
return v___x_3268_;
}
else
{
lean_object* v_p_3269_; lean_object* v_m_3270_; lean_object* v___x_3271_; lean_object* v___x_3272_; 
v_p_3269_ = lean_ctor_get(v_m_3267_, 0);
lean_inc_ref(v_p_3269_);
v_m_3270_ = lean_ctor_get(v_m_3267_, 1);
lean_inc(v_m_3270_);
lean_dec_ref_known(v_m_3267_, 2);
v___x_3271_ = l_Lean_Grind_CommRing_Power_toExpr(v_p_3269_);
v___x_3272_ = l_Lean_Grind_CommRing_Mon_toExpr_go(v_m_3270_, v___x_3271_);
return v___x_3272_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_toExpr_goTerm(lean_object* v_k_3273_, lean_object* v_m_3274_){
_start:
{
lean_object* v___x_3275_; uint8_t v___x_3276_; 
v___x_3275_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___x_3276_ = lean_int_dec_eq(v_k_3273_, v___x_3275_);
if (v___x_3276_ == 0)
{
lean_object* v___x_3277_; lean_object* v___x_3278_; lean_object* v___x_3279_; 
v___x_3277_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3277_, 0, v_k_3273_);
v___x_3278_ = l_Lean_Grind_CommRing_Mon_toExpr(v_m_3274_);
v___x_3279_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3279_, 0, v___x_3277_);
lean_ctor_set(v___x_3279_, 1, v___x_3278_);
return v___x_3279_;
}
else
{
lean_object* v___x_3280_; 
lean_dec(v_k_3273_);
v___x_3280_ = l_Lean_Grind_CommRing_Mon_toExpr(v_m_3274_);
return v___x_3280_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_toExpr_go(lean_object* v_p_3281_, lean_object* v_acc_3282_){
_start:
{
if (lean_obj_tag(v_p_3281_) == 0)
{
lean_object* v_k_3283_; lean_object* v___x_3285_; uint8_t v_isShared_3286_; uint8_t v_isSharedCheck_3293_; 
v_k_3283_ = lean_ctor_get(v_p_3281_, 0);
v_isSharedCheck_3293_ = !lean_is_exclusive(v_p_3281_);
if (v_isSharedCheck_3293_ == 0)
{
v___x_3285_ = v_p_3281_;
v_isShared_3286_ = v_isSharedCheck_3293_;
goto v_resetjp_3284_;
}
else
{
lean_inc(v_k_3283_);
lean_dec(v_p_3281_);
v___x_3285_ = lean_box(0);
v_isShared_3286_ = v_isSharedCheck_3293_;
goto v_resetjp_3284_;
}
v_resetjp_3284_:
{
lean_object* v___x_3287_; uint8_t v___x_3288_; 
v___x_3287_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_3288_ = lean_int_dec_eq(v_k_3283_, v___x_3287_);
if (v___x_3288_ == 0)
{
lean_object* v___x_3290_; 
if (v_isShared_3286_ == 0)
{
v___x_3290_ = v___x_3285_;
goto v_reusejp_3289_;
}
else
{
lean_object* v_reuseFailAlloc_3292_; 
v_reuseFailAlloc_3292_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3292_, 0, v_k_3283_);
v___x_3290_ = v_reuseFailAlloc_3292_;
goto v_reusejp_3289_;
}
v_reusejp_3289_:
{
lean_object* v___x_3291_; 
v___x_3291_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3291_, 0, v_acc_3282_);
lean_ctor_set(v___x_3291_, 1, v___x_3290_);
return v___x_3291_;
}
}
else
{
lean_del_object(v___x_3285_);
lean_dec(v_k_3283_);
return v_acc_3282_;
}
}
}
else
{
lean_object* v_k_3294_; lean_object* v_v_3295_; lean_object* v_p_3296_; lean_object* v___x_3297_; lean_object* v___x_3298_; 
v_k_3294_ = lean_ctor_get(v_p_3281_, 0);
lean_inc(v_k_3294_);
v_v_3295_ = lean_ctor_get(v_p_3281_, 1);
lean_inc(v_v_3295_);
v_p_3296_ = lean_ctor_get(v_p_3281_, 2);
lean_inc_ref(v_p_3296_);
lean_dec_ref_known(v_p_3281_, 3);
v___x_3297_ = l_Lean_Grind_CommRing_Poly_toExpr_goTerm(v_k_3294_, v_v_3295_);
v___x_3298_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3298_, 0, v_acc_3282_);
lean_ctor_set(v___x_3298_, 1, v___x_3297_);
v_p_3281_ = v_p_3296_;
v_acc_3282_ = v___x_3298_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_toExpr(lean_object* v_p_3300_){
_start:
{
if (lean_obj_tag(v_p_3300_) == 0)
{
lean_object* v_k_3301_; lean_object* v___x_3303_; uint8_t v_isShared_3304_; uint8_t v_isSharedCheck_3308_; 
v_k_3301_ = lean_ctor_get(v_p_3300_, 0);
v_isSharedCheck_3308_ = !lean_is_exclusive(v_p_3300_);
if (v_isSharedCheck_3308_ == 0)
{
v___x_3303_ = v_p_3300_;
v_isShared_3304_ = v_isSharedCheck_3308_;
goto v_resetjp_3302_;
}
else
{
lean_inc(v_k_3301_);
lean_dec(v_p_3300_);
v___x_3303_ = lean_box(0);
v_isShared_3304_ = v_isSharedCheck_3308_;
goto v_resetjp_3302_;
}
v_resetjp_3302_:
{
lean_object* v___x_3306_; 
if (v_isShared_3304_ == 0)
{
v___x_3306_ = v___x_3303_;
goto v_reusejp_3305_;
}
else
{
lean_object* v_reuseFailAlloc_3307_; 
v_reuseFailAlloc_3307_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3307_, 0, v_k_3301_);
v___x_3306_ = v_reuseFailAlloc_3307_;
goto v_reusejp_3305_;
}
v_reusejp_3305_:
{
return v___x_3306_;
}
}
}
else
{
lean_object* v_k_3309_; lean_object* v_v_3310_; lean_object* v_p_3311_; lean_object* v___x_3312_; lean_object* v___x_3313_; 
v_k_3309_ = lean_ctor_get(v_p_3300_, 0);
lean_inc(v_k_3309_);
v_v_3310_ = lean_ctor_get(v_p_3300_, 1);
lean_inc(v_v_3310_);
v_p_3311_ = lean_ctor_get(v_p_3300_, 2);
lean_inc_ref(v_p_3311_);
lean_dec_ref_known(v_p_3300_, 3);
v___x_3312_ = l_Lean_Grind_CommRing_Poly_toExpr_goTerm(v_k_3309_, v_v_3310_);
v___x_3313_ = l_Lean_Grind_CommRing_Poly_toExpr_go(v_p_3311_, v___x_3312_);
return v___x_3313_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteList___redArg(lean_object* v_inst_3314_, lean_object* v_ctx_3315_, lean_object* v_x_3316_){
_start:
{
if (lean_obj_tag(v_x_3316_) == 0)
{
lean_object* v_toSemiring_3317_; lean_object* v_ofNat_3318_; lean_object* v___x_3319_; lean_object* v___x_3320_; 
v_toSemiring_3317_ = lean_ctor_get(v_inst_3314_, 0);
lean_inc_ref(v_toSemiring_3317_);
lean_dec_ref(v_inst_3314_);
v_ofNat_3318_ = lean_ctor_get(v_toSemiring_3317_, 3);
lean_inc(v_ofNat_3318_);
lean_dec_ref(v_toSemiring_3317_);
v___x_3319_ = lean_unsigned_to_nat(0u);
v___x_3320_ = lean_apply_1(v_ofNat_3318_, v___x_3319_);
return v___x_3320_;
}
else
{
lean_object* v_toSemiring_3321_; lean_object* v_toAdd_3322_; lean_object* v_head_3323_; lean_object* v_tail_3324_; lean_object* v___x_3325_; lean_object* v___x_3326_; lean_object* v___x_3327_; 
v_toSemiring_3321_ = lean_ctor_get(v_inst_3314_, 0);
v_toAdd_3322_ = lean_ctor_get(v_toSemiring_3321_, 0);
lean_inc(v_toAdd_3322_);
v_head_3323_ = lean_ctor_get(v_x_3316_, 0);
lean_inc(v_head_3323_);
v_tail_3324_ = lean_ctor_get(v_x_3316_, 1);
lean_inc(v_tail_3324_);
lean_dec_ref_known(v_x_3316_, 2);
lean_inc_ref(v_inst_3314_);
v___x_3325_ = l_Lean_Grind_CommRing_Poly_denote___redArg(v_inst_3314_, v_ctx_3315_, v_head_3323_);
v___x_3326_ = l_Lean_Grind_CommRing_Poly_denoteList___redArg(v_inst_3314_, v_ctx_3315_, v_tail_3324_);
v___x_3327_ = lean_apply_2(v_toAdd_3322_, v___x_3325_, v___x_3326_);
return v___x_3327_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteList___redArg___boxed(lean_object* v_inst_3328_, lean_object* v_ctx_3329_, lean_object* v_x_3330_){
_start:
{
lean_object* v_res_3331_; 
v_res_3331_ = l_Lean_Grind_CommRing_Poly_denoteList___redArg(v_inst_3328_, v_ctx_3329_, v_x_3330_);
lean_dec_ref(v_ctx_3329_);
return v_res_3331_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteList(lean_object* v_00_u03b1_3332_, lean_object* v_inst_3333_, lean_object* v_ctx_3334_, lean_object* v_x_3335_){
_start:
{
lean_object* v___x_3336_; 
v___x_3336_ = l_Lean_Grind_CommRing_Poly_denoteList___redArg(v_inst_3333_, v_ctx_3334_, v_x_3335_);
return v___x_3336_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteList___boxed(lean_object* v_00_u03b1_3337_, lean_object* v_inst_3338_, lean_object* v_ctx_3339_, lean_object* v_x_3340_){
_start:
{
lean_object* v_res_3341_; 
v_res_3341_ = l_Lean_Grind_CommRing_Poly_denoteList(v_00_u03b1_3337_, v_inst_3338_, v_ctx_3339_, v_x_3340_);
lean_dec_ref(v_ctx_3339_);
return v_res_3341_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denoteAsIntModule_go___redArg(lean_object* v_inst_3342_, lean_object* v_ctx_3343_, lean_object* v_m_3344_, lean_object* v_acc_3345_){
_start:
{
if (lean_obj_tag(v_m_3344_) == 0)
{
lean_dec_ref(v_inst_3342_);
return v_acc_3345_;
}
else
{
lean_object* v_toSemiring_3346_; lean_object* v_toMul_3347_; lean_object* v_ofNat_3348_; lean_object* v_npow_3349_; lean_object* v_p_3350_; lean_object* v_m_3351_; lean_object* v___y_3353_; lean_object* v_x_3356_; lean_object* v_k_3357_; lean_object* v___x_3358_; uint8_t v___x_3359_; 
v_toSemiring_3346_ = lean_ctor_get(v_inst_3342_, 0);
v_toMul_3347_ = lean_ctor_get(v_toSemiring_3346_, 1);
v_ofNat_3348_ = lean_ctor_get(v_toSemiring_3346_, 3);
v_npow_3349_ = lean_ctor_get(v_toSemiring_3346_, 5);
v_p_3350_ = lean_ctor_get(v_m_3344_, 0);
lean_inc_ref(v_p_3350_);
v_m_3351_ = lean_ctor_get(v_m_3344_, 1);
lean_inc(v_m_3351_);
lean_dec_ref_known(v_m_3344_, 2);
v_x_3356_ = lean_ctor_get(v_p_3350_, 0);
lean_inc(v_x_3356_);
v_k_3357_ = lean_ctor_get(v_p_3350_, 1);
lean_inc(v_k_3357_);
lean_dec_ref(v_p_3350_);
v___x_3358_ = lean_unsigned_to_nat(0u);
v___x_3359_ = lean_nat_dec_eq(v_k_3357_, v___x_3358_);
if (v___x_3359_ == 0)
{
lean_object* v___x_3360_; uint8_t v___x_3361_; 
v___x_3360_ = lean_unsigned_to_nat(1u);
v___x_3361_ = lean_nat_dec_eq(v_k_3357_, v___x_3360_);
if (v___x_3361_ == 0)
{
lean_object* v___x_3362_; lean_object* v___x_3363_; 
v___x_3362_ = l_Lean_RArray_getImpl___redArg(v_ctx_3343_, v_x_3356_);
lean_dec(v_x_3356_);
lean_inc(v_npow_3349_);
v___x_3363_ = lean_apply_2(v_npow_3349_, v___x_3362_, v_k_3357_);
v___y_3353_ = v___x_3363_;
goto v___jp_3352_;
}
else
{
lean_object* v___x_3364_; 
lean_dec(v_k_3357_);
v___x_3364_ = l_Lean_RArray_getImpl___redArg(v_ctx_3343_, v_x_3356_);
lean_dec(v_x_3356_);
v___y_3353_ = v___x_3364_;
goto v___jp_3352_;
}
}
else
{
lean_object* v___x_3365_; lean_object* v___x_3366_; 
lean_dec(v_k_3357_);
lean_dec(v_x_3356_);
v___x_3365_ = lean_unsigned_to_nat(1u);
lean_inc(v_ofNat_3348_);
v___x_3366_ = lean_apply_1(v_ofNat_3348_, v___x_3365_);
v___y_3353_ = v___x_3366_;
goto v___jp_3352_;
}
v___jp_3352_:
{
lean_object* v___x_3354_; 
lean_inc(v_toMul_3347_);
v___x_3354_ = lean_apply_2(v_toMul_3347_, v_acc_3345_, v___y_3353_);
v_m_3344_ = v_m_3351_;
v_acc_3345_ = v___x_3354_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denoteAsIntModule_go___redArg___boxed(lean_object* v_inst_3367_, lean_object* v_ctx_3368_, lean_object* v_m_3369_, lean_object* v_acc_3370_){
_start:
{
lean_object* v_res_3371_; 
v_res_3371_ = l_Lean_Grind_CommRing_Mon_denoteAsIntModule_go___redArg(v_inst_3367_, v_ctx_3368_, v_m_3369_, v_acc_3370_);
lean_dec_ref(v_ctx_3368_);
return v_res_3371_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denoteAsIntModule_go(lean_object* v_00_u03b1_3372_, lean_object* v_inst_3373_, lean_object* v_ctx_3374_, lean_object* v_m_3375_, lean_object* v_acc_3376_){
_start:
{
lean_object* v___x_3377_; 
v___x_3377_ = l_Lean_Grind_CommRing_Mon_denoteAsIntModule_go___redArg(v_inst_3373_, v_ctx_3374_, v_m_3375_, v_acc_3376_);
return v___x_3377_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denoteAsIntModule_go___boxed(lean_object* v_00_u03b1_3378_, lean_object* v_inst_3379_, lean_object* v_ctx_3380_, lean_object* v_m_3381_, lean_object* v_acc_3382_){
_start:
{
lean_object* v_res_3383_; 
v_res_3383_ = l_Lean_Grind_CommRing_Mon_denoteAsIntModule_go(v_00_u03b1_3378_, v_inst_3379_, v_ctx_3380_, v_m_3381_, v_acc_3382_);
lean_dec_ref(v_ctx_3380_);
return v_res_3383_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denoteAsIntModule___redArg(lean_object* v_inst_3384_, lean_object* v_ctx_3385_, lean_object* v_m_3386_){
_start:
{
if (lean_obj_tag(v_m_3386_) == 0)
{
lean_object* v_toSemiring_3387_; lean_object* v_ofNat_3388_; lean_object* v___x_3389_; lean_object* v___x_3390_; 
v_toSemiring_3387_ = lean_ctor_get(v_inst_3384_, 0);
lean_inc_ref(v_toSemiring_3387_);
lean_dec_ref(v_inst_3384_);
v_ofNat_3388_ = lean_ctor_get(v_toSemiring_3387_, 3);
lean_inc(v_ofNat_3388_);
lean_dec_ref(v_toSemiring_3387_);
v___x_3389_ = lean_unsigned_to_nat(1u);
v___x_3390_ = lean_apply_1(v_ofNat_3388_, v___x_3389_);
return v___x_3390_;
}
else
{
lean_object* v_toSemiring_3391_; lean_object* v_p_3392_; lean_object* v_m_3393_; lean_object* v_ofNat_3394_; lean_object* v_npow_3395_; lean_object* v_x_3396_; lean_object* v_k_3397_; lean_object* v___x_3398_; uint8_t v___x_3399_; 
v_toSemiring_3391_ = lean_ctor_get(v_inst_3384_, 0);
v_p_3392_ = lean_ctor_get(v_m_3386_, 0);
lean_inc_ref(v_p_3392_);
v_m_3393_ = lean_ctor_get(v_m_3386_, 1);
lean_inc(v_m_3393_);
lean_dec_ref_known(v_m_3386_, 2);
v_ofNat_3394_ = lean_ctor_get(v_toSemiring_3391_, 3);
v_npow_3395_ = lean_ctor_get(v_toSemiring_3391_, 5);
v_x_3396_ = lean_ctor_get(v_p_3392_, 0);
lean_inc(v_x_3396_);
v_k_3397_ = lean_ctor_get(v_p_3392_, 1);
lean_inc(v_k_3397_);
lean_dec_ref(v_p_3392_);
v___x_3398_ = lean_unsigned_to_nat(0u);
v___x_3399_ = lean_nat_dec_eq(v_k_3397_, v___x_3398_);
if (v___x_3399_ == 0)
{
lean_object* v___x_3400_; uint8_t v___x_3401_; 
v___x_3400_ = lean_unsigned_to_nat(1u);
v___x_3401_ = lean_nat_dec_eq(v_k_3397_, v___x_3400_);
if (v___x_3401_ == 0)
{
lean_object* v___x_3402_; lean_object* v___x_3403_; lean_object* v___x_3404_; 
v___x_3402_ = l_Lean_RArray_getImpl___redArg(v_ctx_3385_, v_x_3396_);
lean_dec(v_x_3396_);
lean_inc(v_npow_3395_);
v___x_3403_ = lean_apply_2(v_npow_3395_, v___x_3402_, v_k_3397_);
v___x_3404_ = l_Lean_Grind_CommRing_Mon_denoteAsIntModule_go___redArg(v_inst_3384_, v_ctx_3385_, v_m_3393_, v___x_3403_);
return v___x_3404_;
}
else
{
lean_object* v___x_3405_; lean_object* v___x_3406_; 
lean_dec(v_k_3397_);
v___x_3405_ = l_Lean_RArray_getImpl___redArg(v_ctx_3385_, v_x_3396_);
lean_dec(v_x_3396_);
v___x_3406_ = l_Lean_Grind_CommRing_Mon_denoteAsIntModule_go___redArg(v_inst_3384_, v_ctx_3385_, v_m_3393_, v___x_3405_);
return v___x_3406_;
}
}
else
{
lean_object* v___x_3407_; lean_object* v___x_3408_; lean_object* v___x_3409_; 
lean_dec(v_k_3397_);
lean_dec(v_x_3396_);
v___x_3407_ = lean_unsigned_to_nat(1u);
lean_inc(v_ofNat_3394_);
v___x_3408_ = lean_apply_1(v_ofNat_3394_, v___x_3407_);
v___x_3409_ = l_Lean_Grind_CommRing_Mon_denoteAsIntModule_go___redArg(v_inst_3384_, v_ctx_3385_, v_m_3393_, v___x_3408_);
return v___x_3409_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denoteAsIntModule___redArg___boxed(lean_object* v_inst_3410_, lean_object* v_ctx_3411_, lean_object* v_m_3412_){
_start:
{
lean_object* v_res_3413_; 
v_res_3413_ = l_Lean_Grind_CommRing_Mon_denoteAsIntModule___redArg(v_inst_3410_, v_ctx_3411_, v_m_3412_);
lean_dec_ref(v_ctx_3411_);
return v_res_3413_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denoteAsIntModule(lean_object* v_00_u03b1_3414_, lean_object* v_inst_3415_, lean_object* v_ctx_3416_, lean_object* v_m_3417_){
_start:
{
lean_object* v___x_3418_; 
v___x_3418_ = l_Lean_Grind_CommRing_Mon_denoteAsIntModule___redArg(v_inst_3415_, v_ctx_3416_, v_m_3417_);
return v___x_3418_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denoteAsIntModule___boxed(lean_object* v_00_u03b1_3419_, lean_object* v_inst_3420_, lean_object* v_ctx_3421_, lean_object* v_m_3422_){
_start:
{
lean_object* v_res_3423_; 
v_res_3423_ = l_Lean_Grind_CommRing_Mon_denoteAsIntModule(v_00_u03b1_3419_, v_inst_3420_, v_ctx_3421_, v_m_3422_);
lean_dec_ref(v_ctx_3421_);
return v_res_3423_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteAsIntModule___redArg(lean_object* v_inst_3424_, lean_object* v_ctx_3425_, lean_object* v_p_3426_){
_start:
{
lean_object* v___x_3427_; 
lean_inc_ref(v_inst_3424_);
v___x_3427_ = l_Lean_Grind_Ring_toIntModule___redArg(v_inst_3424_);
if (lean_obj_tag(v_p_3426_) == 0)
{
lean_object* v_toSemiring_3428_; lean_object* v_zsmul_3429_; lean_object* v_ofNat_3430_; lean_object* v_k_3431_; lean_object* v___x_3432_; lean_object* v___x_3433_; lean_object* v___x_3434_; 
v_toSemiring_3428_ = lean_ctor_get(v_inst_3424_, 0);
lean_inc_ref(v_toSemiring_3428_);
lean_dec_ref(v_inst_3424_);
v_zsmul_3429_ = lean_ctor_get(v___x_3427_, 2);
lean_inc(v_zsmul_3429_);
lean_dec_ref(v___x_3427_);
v_ofNat_3430_ = lean_ctor_get(v_toSemiring_3428_, 3);
lean_inc(v_ofNat_3430_);
lean_dec_ref(v_toSemiring_3428_);
v_k_3431_ = lean_ctor_get(v_p_3426_, 0);
lean_inc(v_k_3431_);
lean_dec_ref_known(v_p_3426_, 1);
v___x_3432_ = lean_unsigned_to_nat(1u);
v___x_3433_ = lean_apply_1(v_ofNat_3430_, v___x_3432_);
v___x_3434_ = lean_apply_2(v_zsmul_3429_, v_k_3431_, v___x_3433_);
return v___x_3434_;
}
else
{
lean_object* v_toSemiring_3435_; lean_object* v_zsmul_3436_; lean_object* v_toAdd_3437_; lean_object* v_k_3438_; lean_object* v_v_3439_; lean_object* v_p_3440_; lean_object* v___x_3441_; lean_object* v___x_3442_; lean_object* v___x_3443_; lean_object* v___x_3444_; 
v_toSemiring_3435_ = lean_ctor_get(v_inst_3424_, 0);
v_zsmul_3436_ = lean_ctor_get(v___x_3427_, 2);
lean_inc(v_zsmul_3436_);
lean_dec_ref(v___x_3427_);
v_toAdd_3437_ = lean_ctor_get(v_toSemiring_3435_, 0);
lean_inc(v_toAdd_3437_);
v_k_3438_ = lean_ctor_get(v_p_3426_, 0);
lean_inc(v_k_3438_);
v_v_3439_ = lean_ctor_get(v_p_3426_, 1);
lean_inc(v_v_3439_);
v_p_3440_ = lean_ctor_get(v_p_3426_, 2);
lean_inc_ref(v_p_3440_);
lean_dec_ref_known(v_p_3426_, 3);
lean_inc_ref(v_inst_3424_);
v___x_3441_ = l_Lean_Grind_CommRing_Mon_denoteAsIntModule___redArg(v_inst_3424_, v_ctx_3425_, v_v_3439_);
v___x_3442_ = lean_apply_2(v_zsmul_3436_, v_k_3438_, v___x_3441_);
v___x_3443_ = l_Lean_Grind_CommRing_Poly_denoteAsIntModule___redArg(v_inst_3424_, v_ctx_3425_, v_p_3440_);
v___x_3444_ = lean_apply_2(v_toAdd_3437_, v___x_3442_, v___x_3443_);
return v___x_3444_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteAsIntModule___redArg___boxed(lean_object* v_inst_3445_, lean_object* v_ctx_3446_, lean_object* v_p_3447_){
_start:
{
lean_object* v_res_3448_; 
v_res_3448_ = l_Lean_Grind_CommRing_Poly_denoteAsIntModule___redArg(v_inst_3445_, v_ctx_3446_, v_p_3447_);
lean_dec_ref(v_ctx_3446_);
return v_res_3448_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteAsIntModule(lean_object* v_00_u03b1_3449_, lean_object* v_inst_3450_, lean_object* v_ctx_3451_, lean_object* v_p_3452_){
_start:
{
lean_object* v___x_3453_; 
v___x_3453_ = l_Lean_Grind_CommRing_Poly_denoteAsIntModule___redArg(v_inst_3450_, v_ctx_3451_, v_p_3452_);
return v___x_3453_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteAsIntModule___boxed(lean_object* v_00_u03b1_3454_, lean_object* v_inst_3455_, lean_object* v_ctx_3456_, lean_object* v_p_3457_){
_start:
{
lean_object* v_res_3458_; 
v_res_3458_ = l_Lean_Grind_CommRing_Poly_denoteAsIntModule(v_00_u03b1_3454_, v_inst_3455_, v_ctx_3456_, v_p_3457_);
lean_dec_ref(v_ctx_3456_);
return v_res_3458_;
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_eq__gcd__cert(lean_object* v_a_3459_, lean_object* v_b_3460_, lean_object* v_p_u2081_3461_, lean_object* v_p_u2082_3462_, lean_object* v_p_3463_){
_start:
{
if (lean_obj_tag(v_p_u2081_3461_) == 0)
{
if (lean_obj_tag(v_p_u2082_3462_) == 0)
{
if (lean_obj_tag(v_p_3463_) == 0)
{
lean_object* v_k_3464_; lean_object* v_k_3465_; lean_object* v_k_3466_; lean_object* v___x_3467_; lean_object* v___x_3468_; lean_object* v___x_3469_; uint8_t v___x_3470_; 
v_k_3464_ = lean_ctor_get(v_p_u2081_3461_, 0);
v_k_3465_ = lean_ctor_get(v_p_u2082_3462_, 0);
v_k_3466_ = lean_ctor_get(v_p_3463_, 0);
v___x_3467_ = lean_int_mul(v_a_3459_, v_k_3464_);
v___x_3468_ = lean_int_mul(v_b_3460_, v_k_3465_);
v___x_3469_ = lean_int_add(v___x_3467_, v___x_3468_);
lean_dec(v___x_3468_);
lean_dec(v___x_3467_);
v___x_3470_ = lean_int_dec_eq(v_k_3466_, v___x_3469_);
lean_dec(v___x_3469_);
return v___x_3470_;
}
else
{
uint8_t v___x_3471_; 
v___x_3471_ = 0;
return v___x_3471_;
}
}
else
{
uint8_t v___x_3472_; 
v___x_3472_ = 0;
return v___x_3472_;
}
}
else
{
uint8_t v___x_3473_; 
v___x_3473_ = 0;
return v___x_3473_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_eq__gcd__cert___boxed(lean_object* v_a_3474_, lean_object* v_b_3475_, lean_object* v_p_u2081_3476_, lean_object* v_p_u2082_3477_, lean_object* v_p_3478_){
_start:
{
uint8_t v_res_3479_; lean_object* v_r_3480_; 
v_res_3479_ = l_Lean_Grind_CommRing_eq__gcd__cert(v_a_3474_, v_b_3475_, v_p_u2081_3476_, v_p_u2082_3477_, v_p_3478_);
lean_dec_ref(v_p_3478_);
lean_dec_ref(v_p_u2082_3477_);
lean_dec_ref(v_p_u2081_3476_);
lean_dec(v_b_3475_);
lean_dec(v_a_3474_);
v_r_3480_ = lean_box(v_res_3479_);
return v_r_3480_;
}
}
lean_object* runtime_initialize_Init_Data_Ord_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Ring_Field(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Ordered_Ring(uint8_t builtin);
lean_object* runtime_initialize_Init_GrindInstances_Ring_Int(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Ord_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_LawfulBEqTactics(uint8_t builtin);
lean_object* runtime_initialize_Init_Classical(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Bool(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Int_DivMod_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Int_Kernel(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_RArray(uint8_t builtin);
lean_object* runtime_initialize_Init_Ext(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Hashable(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Int_LemmasAux(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Internal_Linear(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Ordered_Order(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
lean_object* runtime_initialize_Init_WFTactics(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Int_Repr(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Gcd(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Grind_Ring_CommSolver(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Ord_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Ring_Field(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Ordered_Ring(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_GrindInstances_Ring_Int(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Ord_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_LawfulBEqTactics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Classical(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Bool(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Int_DivMod_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Int_Kernel(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_RArray(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Ext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Hashable(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Int_LemmasAux(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Internal_Linear(builtin);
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
res = runtime_initialize_Init_Data_Nat_Gcd(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Grind_CommRing_instInhabitedExpr_default = _init_l_Lean_Grind_CommRing_instInhabitedExpr_default();
lean_mark_persistent(l_Lean_Grind_CommRing_instInhabitedExpr_default);
l_Lean_Grind_CommRing_instInhabitedExpr = _init_l_Lean_Grind_CommRing_instInhabitedExpr();
lean_mark_persistent(l_Lean_Grind_CommRing_instInhabitedExpr);
l_Lean_Grind_CommRing_instInhabitedMon_default = _init_l_Lean_Grind_CommRing_instInhabitedMon_default();
lean_mark_persistent(l_Lean_Grind_CommRing_instInhabitedMon_default);
l_Lean_Grind_CommRing_instInhabitedMon = _init_l_Lean_Grind_CommRing_instInhabitedMon();
lean_mark_persistent(l_Lean_Grind_CommRing_instInhabitedMon);
l_Lean_Grind_CommRing_instInhabitedPoly_default = _init_l_Lean_Grind_CommRing_instInhabitedPoly_default();
lean_mark_persistent(l_Lean_Grind_CommRing_instInhabitedPoly_default);
l_Lean_Grind_CommRing_instInhabitedPoly = _init_l_Lean_Grind_CommRing_instInhabitedPoly();
lean_mark_persistent(l_Lean_Grind_CommRing_instInhabitedPoly);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Grind_Ring_CommSolver(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Ord_Basic(uint8_t builtin);
lean_object* initialize_Init_Grind_Ring_Field(uint8_t builtin);
lean_object* initialize_Init_Grind_Ordered_Ring(uint8_t builtin);
lean_object* initialize_Init_GrindInstances_Ring_Int(uint8_t builtin);
lean_object* initialize_Init_Data_Ord_Basic(uint8_t builtin);
lean_object* initialize_Init_LawfulBEqTactics(uint8_t builtin);
lean_object* initialize_Init_Classical(uint8_t builtin);
lean_object* initialize_Init_Data_Bool(uint8_t builtin);
lean_object* initialize_Init_Data_Int_DivMod_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_Int_Kernel(uint8_t builtin);
lean_object* initialize_Init_Data_RArray(uint8_t builtin);
lean_object* initialize_Init_Ext(uint8_t builtin);
lean_object* initialize_Init_Data_Hashable(uint8_t builtin);
lean_object* initialize_Init_Data_Int_LemmasAux(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Internal_Linear(uint8_t builtin);
lean_object* initialize_Init_Grind_Ordered_Order(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
lean_object* initialize_Init_WFTactics(uint8_t builtin);
lean_object* initialize_Init_Data_Int_Repr(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Gcd(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Grind_Ring_CommSolver(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Ord_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Ring_Field(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Ordered_Ring(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_GrindInstances_Ring_Int(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Ord_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_LawfulBEqTactics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Classical(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Bool(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Int_DivMod_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Int_Kernel(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_RArray(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Ext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Hashable(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Int_LemmasAux(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Internal_Linear(builtin);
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
res = initialize_Init_Data_Nat_Gcd(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Ring_CommSolver(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Grind_Ring_CommSolver(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Grind_Ring_CommSolver(builtin);
}
#ifdef __cplusplus
}
#endif
