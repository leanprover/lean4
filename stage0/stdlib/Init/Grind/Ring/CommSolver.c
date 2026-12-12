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
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Mon_denote_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Mon_denote_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Mon_mul_go_match__3_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Mon_mul_go_match__3_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Mon_mul_go_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Mon_mul_go_match__3_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Mon_mul_go_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Mon_mul_go_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_mul__nc(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_degree(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_degree___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Var_revlex(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Var_revlex___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_powerRevlex(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_powerRevlex___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__cond_match__1_splitter___redArg(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__cond_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__cond_match__1_splitter(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__cond_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_denote_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_denote_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_combine_go_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_combine_go_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_insert_go_match__1_splitter___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_insert_go_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_insert_go_match__1_splitter(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_insert_go_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mul_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mul(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mul__nc_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mul__nc(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Grind_CommRing_Poly_pow___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Grind_CommRing_Poly_pow___closed__0;
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_pow(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_pow___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Nat_beq_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Nat_beq_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Nat_beq_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Nat_beq_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Expr_toPoly_match__3_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Expr_toPoly_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Expr_toPoly_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Expr_toPoly_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Expr_toPolyC_go_match__3_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Expr_toPolyC_go_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Expr_toPolyC_go_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Expr_toPolyC_go_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Power_denote_match__3_splitter___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Power_denote_match__3_splitter(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Power_denote_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Power_denote_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Mon_mul__nc_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Mon_mul__nc_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_denote_x27_go_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_denote_x27_go_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_pow_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_pow_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_pow_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_pow_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_denoteList_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_denoteList_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_eq__gcd__cert_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_eq__gcd__cert_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Mon_denote_match__1_splitter___redArg(lean_object* v_x_1180_, lean_object* v_h__1_1181_, lean_object* v_h__2_1182_){
_start:
{
if (lean_obj_tag(v_x_1180_) == 0)
{
lean_object* v___x_1183_; lean_object* v___x_1184_; 
lean_dec(v_h__2_1182_);
v___x_1183_ = lean_box(0);
v___x_1184_ = lean_apply_1(v_h__1_1181_, v___x_1183_);
return v___x_1184_;
}
else
{
lean_object* v_p_1185_; lean_object* v_m_1186_; lean_object* v___x_1187_; 
lean_dec(v_h__1_1181_);
v_p_1185_ = lean_ctor_get(v_x_1180_, 0);
lean_inc_ref(v_p_1185_);
v_m_1186_ = lean_ctor_get(v_x_1180_, 1);
lean_inc(v_m_1186_);
lean_dec_ref_known(v_x_1180_, 2);
v___x_1187_ = lean_apply_2(v_h__2_1182_, v_p_1185_, v_m_1186_);
return v___x_1187_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Mon_denote_match__1_splitter(lean_object* v_motive_1188_, lean_object* v_x_1189_, lean_object* v_h__1_1190_, lean_object* v_h__2_1191_){
_start:
{
if (lean_obj_tag(v_x_1189_) == 0)
{
lean_object* v___x_1192_; lean_object* v___x_1193_; 
lean_dec(v_h__2_1191_);
v___x_1192_ = lean_box(0);
v___x_1193_ = lean_apply_1(v_h__1_1190_, v___x_1192_);
return v___x_1193_;
}
else
{
lean_object* v_p_1194_; lean_object* v_m_1195_; lean_object* v___x_1196_; 
lean_dec(v_h__1_1190_);
v_p_1194_ = lean_ctor_get(v_x_1189_, 0);
lean_inc_ref(v_p_1194_);
v_m_1195_ = lean_ctor_get(v_x_1189_, 1);
lean_inc(v_m_1195_);
lean_dec_ref_known(v_x_1189_, 2);
v___x_1196_ = lean_apply_2(v_h__2_1191_, v_p_1194_, v_m_1195_);
return v___x_1196_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Mon_mul_go_match__3_splitter___redArg(lean_object* v_fuel_1197_, lean_object* v_h__1_1198_, lean_object* v_h__2_1199_){
_start:
{
lean_object* v_zero_1200_; uint8_t v_isZero_1201_; 
v_zero_1200_ = lean_unsigned_to_nat(0u);
v_isZero_1201_ = lean_nat_dec_eq(v_fuel_1197_, v_zero_1200_);
if (v_isZero_1201_ == 1)
{
lean_object* v___x_1202_; lean_object* v___x_1203_; 
lean_dec(v_h__2_1199_);
v___x_1202_ = lean_box(0);
v___x_1203_ = lean_apply_1(v_h__1_1198_, v___x_1202_);
return v___x_1203_;
}
else
{
lean_object* v_one_1204_; lean_object* v_n_1205_; lean_object* v___x_1206_; 
lean_dec(v_h__1_1198_);
v_one_1204_ = lean_unsigned_to_nat(1u);
v_n_1205_ = lean_nat_sub(v_fuel_1197_, v_one_1204_);
v___x_1206_ = lean_apply_1(v_h__2_1199_, v_n_1205_);
return v___x_1206_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Mon_mul_go_match__3_splitter___redArg___boxed(lean_object* v_fuel_1207_, lean_object* v_h__1_1208_, lean_object* v_h__2_1209_){
_start:
{
lean_object* v_res_1210_; 
v_res_1210_ = l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Mon_mul_go_match__3_splitter___redArg(v_fuel_1207_, v_h__1_1208_, v_h__2_1209_);
lean_dec(v_fuel_1207_);
return v_res_1210_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Mon_mul_go_match__3_splitter(lean_object* v_motive_1211_, lean_object* v_fuel_1212_, lean_object* v_h__1_1213_, lean_object* v_h__2_1214_){
_start:
{
lean_object* v_zero_1215_; uint8_t v_isZero_1216_; 
v_zero_1215_ = lean_unsigned_to_nat(0u);
v_isZero_1216_ = lean_nat_dec_eq(v_fuel_1212_, v_zero_1215_);
if (v_isZero_1216_ == 1)
{
lean_object* v___x_1217_; lean_object* v___x_1218_; 
lean_dec(v_h__2_1214_);
v___x_1217_ = lean_box(0);
v___x_1218_ = lean_apply_1(v_h__1_1213_, v___x_1217_);
return v___x_1218_;
}
else
{
lean_object* v_one_1219_; lean_object* v_n_1220_; lean_object* v___x_1221_; 
lean_dec(v_h__1_1213_);
v_one_1219_ = lean_unsigned_to_nat(1u);
v_n_1220_ = lean_nat_sub(v_fuel_1212_, v_one_1219_);
v___x_1221_ = lean_apply_1(v_h__2_1214_, v_n_1220_);
return v___x_1221_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Mon_mul_go_match__3_splitter___boxed(lean_object* v_motive_1222_, lean_object* v_fuel_1223_, lean_object* v_h__1_1224_, lean_object* v_h__2_1225_){
_start:
{
lean_object* v_res_1226_; 
v_res_1226_ = l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Mon_mul_go_match__3_splitter(v_motive_1222_, v_fuel_1223_, v_h__1_1224_, v_h__2_1225_);
lean_dec(v_fuel_1223_);
return v_res_1226_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Mon_mul_go_match__1_splitter___redArg(lean_object* v_m_u2081_1227_, lean_object* v_m_u2082_1228_, lean_object* v_h__1_1229_, lean_object* v_h__2_1230_, lean_object* v_h__3_1231_){
_start:
{
if (lean_obj_tag(v_m_u2082_1228_) == 0)
{
lean_object* v___x_1232_; 
lean_dec(v_h__3_1231_);
lean_dec(v_h__2_1230_);
v___x_1232_ = lean_apply_1(v_h__1_1229_, v_m_u2081_1227_);
return v___x_1232_;
}
else
{
lean_dec(v_h__1_1229_);
if (lean_obj_tag(v_m_u2081_1227_) == 0)
{
lean_object* v___x_1233_; 
lean_dec(v_h__3_1231_);
v___x_1233_ = lean_apply_2(v_h__2_1230_, v_m_u2082_1228_, lean_box(0));
return v___x_1233_;
}
else
{
lean_object* v_p_1234_; lean_object* v_m_1235_; lean_object* v_p_1236_; lean_object* v_m_1237_; lean_object* v___x_1238_; 
lean_dec(v_h__2_1230_);
v_p_1234_ = lean_ctor_get(v_m_u2082_1228_, 0);
lean_inc_ref(v_p_1234_);
v_m_1235_ = lean_ctor_get(v_m_u2082_1228_, 1);
lean_inc(v_m_1235_);
lean_dec_ref_known(v_m_u2082_1228_, 2);
v_p_1236_ = lean_ctor_get(v_m_u2081_1227_, 0);
lean_inc_ref(v_p_1236_);
v_m_1237_ = lean_ctor_get(v_m_u2081_1227_, 1);
lean_inc(v_m_1237_);
lean_dec_ref_known(v_m_u2081_1227_, 2);
v___x_1238_ = lean_apply_4(v_h__3_1231_, v_p_1236_, v_m_1237_, v_p_1234_, v_m_1235_);
return v___x_1238_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Mon_mul_go_match__1_splitter(lean_object* v_motive_1239_, lean_object* v_m_u2081_1240_, lean_object* v_m_u2082_1241_, lean_object* v_h__1_1242_, lean_object* v_h__2_1243_, lean_object* v_h__3_1244_){
_start:
{
if (lean_obj_tag(v_m_u2082_1241_) == 0)
{
lean_object* v___x_1245_; 
lean_dec(v_h__3_1244_);
lean_dec(v_h__2_1243_);
v___x_1245_ = lean_apply_1(v_h__1_1242_, v_m_u2081_1240_);
return v___x_1245_;
}
else
{
lean_dec(v_h__1_1242_);
if (lean_obj_tag(v_m_u2081_1240_) == 0)
{
lean_object* v___x_1246_; 
lean_dec(v_h__3_1244_);
v___x_1246_ = lean_apply_2(v_h__2_1243_, v_m_u2082_1241_, lean_box(0));
return v___x_1246_;
}
else
{
lean_object* v_p_1247_; lean_object* v_m_1248_; lean_object* v_p_1249_; lean_object* v_m_1250_; lean_object* v___x_1251_; 
lean_dec(v_h__2_1243_);
v_p_1247_ = lean_ctor_get(v_m_u2082_1241_, 0);
lean_inc_ref(v_p_1247_);
v_m_1248_ = lean_ctor_get(v_m_u2082_1241_, 1);
lean_inc(v_m_1248_);
lean_dec_ref_known(v_m_u2082_1241_, 2);
v_p_1249_ = lean_ctor_get(v_m_u2081_1240_, 0);
lean_inc_ref(v_p_1249_);
v_m_1250_ = lean_ctor_get(v_m_u2081_1240_, 1);
lean_inc(v_m_1250_);
lean_dec_ref_known(v_m_u2081_1240_, 2);
v___x_1251_ = lean_apply_4(v_h__3_1244_, v_p_1249_, v_m_1250_, v_p_1247_, v_m_1248_);
return v___x_1251_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_mul__nc(lean_object* v_m_u2081_1252_, lean_object* v_m_u2082_1253_){
_start:
{
if (lean_obj_tag(v_m_u2081_1252_) == 0)
{
return v_m_u2082_1253_;
}
else
{
lean_object* v_m_1254_; 
v_m_1254_ = lean_ctor_get(v_m_u2081_1252_, 1);
if (lean_obj_tag(v_m_1254_) == 0)
{
lean_object* v_p_1255_; lean_object* v___x_1256_; 
v_p_1255_ = lean_ctor_get(v_m_u2081_1252_, 0);
lean_inc_ref(v_p_1255_);
lean_dec_ref_known(v_m_u2081_1252_, 2);
v___x_1256_ = l_Lean_Grind_CommRing_Mon_mulPow__nc(v_p_1255_, v_m_u2082_1253_);
return v___x_1256_;
}
else
{
lean_object* v_p_1257_; lean_object* v___x_1259_; uint8_t v_isShared_1260_; uint8_t v_isSharedCheck_1265_; 
lean_inc_ref(v_m_1254_);
v_p_1257_ = lean_ctor_get(v_m_u2081_1252_, 0);
v_isSharedCheck_1265_ = !lean_is_exclusive(v_m_u2081_1252_);
if (v_isSharedCheck_1265_ == 0)
{
lean_object* v_unused_1266_; 
v_unused_1266_ = lean_ctor_get(v_m_u2081_1252_, 1);
lean_dec(v_unused_1266_);
v___x_1259_ = v_m_u2081_1252_;
v_isShared_1260_ = v_isSharedCheck_1265_;
goto v_resetjp_1258_;
}
else
{
lean_inc(v_p_1257_);
lean_dec(v_m_u2081_1252_);
v___x_1259_ = lean_box(0);
v_isShared_1260_ = v_isSharedCheck_1265_;
goto v_resetjp_1258_;
}
v_resetjp_1258_:
{
lean_object* v___x_1261_; lean_object* v___x_1263_; 
v___x_1261_ = l_Lean_Grind_CommRing_Mon_mul__nc(v_m_1254_, v_m_u2082_1253_);
if (v_isShared_1260_ == 0)
{
lean_ctor_set(v___x_1259_, 1, v___x_1261_);
v___x_1263_ = v___x_1259_;
goto v_reusejp_1262_;
}
else
{
lean_object* v_reuseFailAlloc_1264_; 
v_reuseFailAlloc_1264_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1264_, 0, v_p_1257_);
lean_ctor_set(v_reuseFailAlloc_1264_, 1, v___x_1261_);
v___x_1263_ = v_reuseFailAlloc_1264_;
goto v_reusejp_1262_;
}
v_reusejp_1262_:
{
return v___x_1263_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_degree(lean_object* v_x_1267_){
_start:
{
if (lean_obj_tag(v_x_1267_) == 0)
{
lean_object* v___x_1268_; 
v___x_1268_ = lean_unsigned_to_nat(0u);
return v___x_1268_;
}
else
{
lean_object* v_p_1269_; lean_object* v_m_1270_; lean_object* v_k_1271_; lean_object* v___x_1272_; lean_object* v___x_1273_; 
v_p_1269_ = lean_ctor_get(v_x_1267_, 0);
v_m_1270_ = lean_ctor_get(v_x_1267_, 1);
v_k_1271_ = lean_ctor_get(v_p_1269_, 1);
v___x_1272_ = l_Lean_Grind_CommRing_Mon_degree(v_m_1270_);
v___x_1273_ = lean_nat_add(v_k_1271_, v___x_1272_);
lean_dec(v___x_1272_);
return v___x_1273_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_degree___boxed(lean_object* v_x_1274_){
_start:
{
lean_object* v_res_1275_; 
v_res_1275_ = l_Lean_Grind_CommRing_Mon_degree(v_x_1274_);
lean_dec(v_x_1274_);
return v_res_1275_;
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Var_revlex(lean_object* v_x_1276_, lean_object* v_y_1277_){
_start:
{
uint8_t v___x_1278_; 
v___x_1278_ = l_Nat_blt(v_x_1276_, v_y_1277_);
if (v___x_1278_ == 0)
{
uint8_t v___x_1279_; 
v___x_1279_ = l_Nat_blt(v_y_1277_, v_x_1276_);
if (v___x_1279_ == 0)
{
uint8_t v___x_1280_; 
v___x_1280_ = 1;
return v___x_1280_;
}
else
{
uint8_t v___x_1281_; 
v___x_1281_ = 0;
return v___x_1281_;
}
}
else
{
uint8_t v___x_1282_; 
v___x_1282_ = 2;
return v___x_1282_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Var_revlex___boxed(lean_object* v_x_1283_, lean_object* v_y_1284_){
_start:
{
uint8_t v_res_1285_; lean_object* v_r_1286_; 
v_res_1285_ = l_Lean_Grind_CommRing_Var_revlex(v_x_1283_, v_y_1284_);
lean_dec(v_y_1284_);
lean_dec(v_x_1283_);
v_r_1286_ = lean_box(v_res_1285_);
return v_r_1286_;
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_powerRevlex(lean_object* v_k_u2081_1287_, lean_object* v_k_u2082_1288_){
_start:
{
uint8_t v___x_1289_; 
v___x_1289_ = l_Nat_blt(v_k_u2081_1287_, v_k_u2082_1288_);
if (v___x_1289_ == 0)
{
uint8_t v___x_1290_; 
v___x_1290_ = l_Nat_blt(v_k_u2082_1288_, v_k_u2081_1287_);
if (v___x_1290_ == 0)
{
uint8_t v___x_1291_; 
v___x_1291_ = 1;
return v___x_1291_;
}
else
{
uint8_t v___x_1292_; 
v___x_1292_ = 0;
return v___x_1292_;
}
}
else
{
uint8_t v___x_1293_; 
v___x_1293_ = 2;
return v___x_1293_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_powerRevlex___boxed(lean_object* v_k_u2081_1294_, lean_object* v_k_u2082_1295_){
_start:
{
uint8_t v_res_1296_; lean_object* v_r_1297_; 
v_res_1296_ = l_Lean_Grind_CommRing_powerRevlex(v_k_u2081_1294_, v_k_u2082_1295_);
lean_dec(v_k_u2082_1295_);
lean_dec(v_k_u2081_1294_);
v_r_1297_ = lean_box(v_res_1296_);
return v_r_1297_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__cond_match__1_splitter___redArg(uint8_t v_c_1298_, lean_object* v_h__1_1299_, lean_object* v_h__2_1300_){
_start:
{
if (v_c_1298_ == 0)
{
lean_object* v___x_1301_; lean_object* v___x_1302_; 
lean_dec(v_h__1_1299_);
v___x_1301_ = lean_box(0);
v___x_1302_ = lean_apply_1(v_h__2_1300_, v___x_1301_);
return v___x_1302_;
}
else
{
lean_object* v___x_1303_; lean_object* v___x_1304_; 
lean_dec(v_h__2_1300_);
v___x_1303_ = lean_box(0);
v___x_1304_ = lean_apply_1(v_h__1_1299_, v___x_1303_);
return v___x_1304_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__cond_match__1_splitter___redArg___boxed(lean_object* v_c_1305_, lean_object* v_h__1_1306_, lean_object* v_h__2_1307_){
_start:
{
uint8_t v_c_24__boxed_1308_; lean_object* v_res_1309_; 
v_c_24__boxed_1308_ = lean_unbox(v_c_1305_);
v_res_1309_ = l___private_Init_Grind_Ring_CommSolver_0__cond_match__1_splitter___redArg(v_c_24__boxed_1308_, v_h__1_1306_, v_h__2_1307_);
return v_res_1309_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__cond_match__1_splitter(lean_object* v_motive_1310_, uint8_t v_c_1311_, lean_object* v_h__1_1312_, lean_object* v_h__2_1313_){
_start:
{
if (v_c_1311_ == 0)
{
lean_object* v___x_1314_; lean_object* v___x_1315_; 
lean_dec(v_h__1_1312_);
v___x_1314_ = lean_box(0);
v___x_1315_ = lean_apply_1(v_h__2_1313_, v___x_1314_);
return v___x_1315_;
}
else
{
lean_object* v___x_1316_; lean_object* v___x_1317_; 
lean_dec(v_h__2_1313_);
v___x_1316_ = lean_box(0);
v___x_1317_ = lean_apply_1(v_h__1_1312_, v___x_1316_);
return v___x_1317_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__cond_match__1_splitter___boxed(lean_object* v_motive_1318_, lean_object* v_c_1319_, lean_object* v_h__1_1320_, lean_object* v_h__2_1321_){
_start:
{
uint8_t v_c_35__boxed_1322_; lean_object* v_res_1323_; 
v_c_35__boxed_1322_ = lean_unbox(v_c_1319_);
v_res_1323_ = l___private_Init_Grind_Ring_CommSolver_0__cond_match__1_splitter(v_motive_1318_, v_c_35__boxed_1322_, v_h__1_1320_, v_h__2_1321_);
return v_res_1323_;
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Power_revlex(lean_object* v_p_u2081_1324_, lean_object* v_p_u2082_1325_){
_start:
{
lean_object* v_x_1326_; lean_object* v_k_1327_; lean_object* v_x_1328_; lean_object* v_k_1329_; uint8_t v___x_1330_; 
v_x_1326_ = lean_ctor_get(v_p_u2081_1324_, 0);
v_k_1327_ = lean_ctor_get(v_p_u2081_1324_, 1);
v_x_1328_ = lean_ctor_get(v_p_u2082_1325_, 0);
v_k_1329_ = lean_ctor_get(v_p_u2082_1325_, 1);
v___x_1330_ = l_Lean_Grind_CommRing_Var_revlex(v_x_1326_, v_x_1328_);
if (v___x_1330_ == 1)
{
uint8_t v___x_1331_; 
v___x_1331_ = l_Lean_Grind_CommRing_powerRevlex(v_k_1327_, v_k_1329_);
return v___x_1331_;
}
else
{
return v___x_1330_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Power_revlex___boxed(lean_object* v_p_u2081_1332_, lean_object* v_p_u2082_1333_){
_start:
{
uint8_t v_res_1334_; lean_object* v_r_1335_; 
v_res_1334_ = l_Lean_Grind_CommRing_Power_revlex(v_p_u2081_1332_, v_p_u2082_1333_);
lean_dec_ref(v_p_u2082_1333_);
lean_dec_ref(v_p_u2081_1332_);
v_r_1335_ = lean_box(v_res_1334_);
return v_r_1335_;
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Mon_revlexWF(lean_object* v_m_u2081_1336_, lean_object* v_m_u2082_1337_){
_start:
{
if (lean_obj_tag(v_m_u2081_1336_) == 0)
{
if (lean_obj_tag(v_m_u2082_1337_) == 0)
{
uint8_t v___x_1338_; 
v___x_1338_ = 1;
return v___x_1338_;
}
else
{
uint8_t v___x_1339_; 
v___x_1339_ = 2;
return v___x_1339_;
}
}
else
{
if (lean_obj_tag(v_m_u2082_1337_) == 0)
{
uint8_t v___x_1340_; 
v___x_1340_ = 0;
return v___x_1340_;
}
else
{
lean_object* v_p_1341_; lean_object* v_p_1342_; lean_object* v_m_1343_; lean_object* v_m_1344_; lean_object* v_x_1345_; lean_object* v_k_1346_; lean_object* v_x_1347_; lean_object* v_k_1348_; uint8_t v___x_1349_; 
v_p_1341_ = lean_ctor_get(v_m_u2081_1336_, 0);
v_p_1342_ = lean_ctor_get(v_m_u2082_1337_, 0);
v_m_1343_ = lean_ctor_get(v_m_u2081_1336_, 1);
v_m_1344_ = lean_ctor_get(v_m_u2082_1337_, 1);
v_x_1345_ = lean_ctor_get(v_p_1341_, 0);
v_k_1346_ = lean_ctor_get(v_p_1341_, 1);
v_x_1347_ = lean_ctor_get(v_p_1342_, 0);
v_k_1348_ = lean_ctor_get(v_p_1342_, 1);
v___x_1349_ = lean_nat_dec_eq(v_x_1345_, v_x_1347_);
if (v___x_1349_ == 0)
{
uint8_t v___x_1350_; 
v___x_1350_ = l_Nat_blt(v_x_1345_, v_x_1347_);
if (v___x_1350_ == 0)
{
uint8_t v___x_1351_; 
v___x_1351_ = l_Lean_Grind_CommRing_Mon_revlexWF(v_m_u2081_1336_, v_m_1344_);
if (v___x_1351_ == 1)
{
uint8_t v___x_1352_; 
v___x_1352_ = 2;
return v___x_1352_;
}
else
{
return v___x_1351_;
}
}
else
{
uint8_t v___x_1353_; 
v___x_1353_ = l_Lean_Grind_CommRing_Mon_revlexWF(v_m_1343_, v_m_u2082_1337_);
if (v___x_1353_ == 1)
{
uint8_t v___x_1354_; 
v___x_1354_ = 0;
return v___x_1354_;
}
else
{
return v___x_1353_;
}
}
}
else
{
uint8_t v___x_1355_; 
v___x_1355_ = l_Lean_Grind_CommRing_Mon_revlexWF(v_m_1343_, v_m_1344_);
if (v___x_1355_ == 1)
{
uint8_t v___x_1356_; 
v___x_1356_ = l_Lean_Grind_CommRing_powerRevlex(v_k_1346_, v_k_1348_);
return v___x_1356_;
}
else
{
return v___x_1355_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_revlexWF___boxed(lean_object* v_m_u2081_1357_, lean_object* v_m_u2082_1358_){
_start:
{
uint8_t v_res_1359_; lean_object* v_r_1360_; 
v_res_1359_ = l_Lean_Grind_CommRing_Mon_revlexWF(v_m_u2081_1357_, v_m_u2082_1358_);
lean_dec(v_m_u2082_1358_);
lean_dec(v_m_u2081_1357_);
v_r_1360_ = lean_box(v_res_1359_);
return v_r_1360_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Mon_revlexWF_match__1_splitter___redArg(lean_object* v_m_u2081_1361_, lean_object* v_m_u2082_1362_, lean_object* v_h__1_1363_, lean_object* v_h__2_1364_, lean_object* v_h__3_1365_, lean_object* v_h__4_1366_){
_start:
{
if (lean_obj_tag(v_m_u2081_1361_) == 0)
{
lean_dec(v_h__4_1366_);
lean_dec(v_h__3_1365_);
if (lean_obj_tag(v_m_u2082_1362_) == 0)
{
lean_object* v___x_1367_; lean_object* v___x_1368_; 
lean_dec(v_h__2_1364_);
v___x_1367_ = lean_box(0);
v___x_1368_ = lean_apply_1(v_h__1_1363_, v___x_1367_);
return v___x_1368_;
}
else
{
lean_object* v_p_1369_; lean_object* v_m_1370_; lean_object* v___x_1371_; 
lean_dec(v_h__1_1363_);
v_p_1369_ = lean_ctor_get(v_m_u2082_1362_, 0);
lean_inc_ref(v_p_1369_);
v_m_1370_ = lean_ctor_get(v_m_u2082_1362_, 1);
lean_inc(v_m_1370_);
lean_dec_ref_known(v_m_u2082_1362_, 2);
v___x_1371_ = lean_apply_2(v_h__2_1364_, v_p_1369_, v_m_1370_);
return v___x_1371_;
}
}
else
{
lean_dec(v_h__2_1364_);
lean_dec(v_h__1_1363_);
if (lean_obj_tag(v_m_u2082_1362_) == 0)
{
lean_object* v_p_1372_; lean_object* v_m_1373_; lean_object* v___x_1374_; 
lean_dec(v_h__4_1366_);
v_p_1372_ = lean_ctor_get(v_m_u2081_1361_, 0);
lean_inc_ref(v_p_1372_);
v_m_1373_ = lean_ctor_get(v_m_u2081_1361_, 1);
lean_inc(v_m_1373_);
lean_dec_ref_known(v_m_u2081_1361_, 2);
v___x_1374_ = lean_apply_2(v_h__3_1365_, v_p_1372_, v_m_1373_);
return v___x_1374_;
}
else
{
lean_object* v_p_1375_; lean_object* v_m_1376_; lean_object* v_p_1377_; lean_object* v_m_1378_; lean_object* v___x_1379_; 
lean_dec(v_h__3_1365_);
v_p_1375_ = lean_ctor_get(v_m_u2081_1361_, 0);
lean_inc_ref(v_p_1375_);
v_m_1376_ = lean_ctor_get(v_m_u2081_1361_, 1);
lean_inc(v_m_1376_);
lean_dec_ref_known(v_m_u2081_1361_, 2);
v_p_1377_ = lean_ctor_get(v_m_u2082_1362_, 0);
lean_inc_ref(v_p_1377_);
v_m_1378_ = lean_ctor_get(v_m_u2082_1362_, 1);
lean_inc(v_m_1378_);
lean_dec_ref_known(v_m_u2082_1362_, 2);
v___x_1379_ = lean_apply_4(v_h__4_1366_, v_p_1375_, v_m_1376_, v_p_1377_, v_m_1378_);
return v___x_1379_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Mon_revlexWF_match__1_splitter(lean_object* v_motive_1380_, lean_object* v_m_u2081_1381_, lean_object* v_m_u2082_1382_, lean_object* v_h__1_1383_, lean_object* v_h__2_1384_, lean_object* v_h__3_1385_, lean_object* v_h__4_1386_){
_start:
{
if (lean_obj_tag(v_m_u2081_1381_) == 0)
{
lean_dec(v_h__4_1386_);
lean_dec(v_h__3_1385_);
if (lean_obj_tag(v_m_u2082_1382_) == 0)
{
lean_object* v___x_1387_; lean_object* v___x_1388_; 
lean_dec(v_h__2_1384_);
v___x_1387_ = lean_box(0);
v___x_1388_ = lean_apply_1(v_h__1_1383_, v___x_1387_);
return v___x_1388_;
}
else
{
lean_object* v_p_1389_; lean_object* v_m_1390_; lean_object* v___x_1391_; 
lean_dec(v_h__1_1383_);
v_p_1389_ = lean_ctor_get(v_m_u2082_1382_, 0);
lean_inc_ref(v_p_1389_);
v_m_1390_ = lean_ctor_get(v_m_u2082_1382_, 1);
lean_inc(v_m_1390_);
lean_dec_ref_known(v_m_u2082_1382_, 2);
v___x_1391_ = lean_apply_2(v_h__2_1384_, v_p_1389_, v_m_1390_);
return v___x_1391_;
}
}
else
{
lean_dec(v_h__2_1384_);
lean_dec(v_h__1_1383_);
if (lean_obj_tag(v_m_u2082_1382_) == 0)
{
lean_object* v_p_1392_; lean_object* v_m_1393_; lean_object* v___x_1394_; 
lean_dec(v_h__4_1386_);
v_p_1392_ = lean_ctor_get(v_m_u2081_1381_, 0);
lean_inc_ref(v_p_1392_);
v_m_1393_ = lean_ctor_get(v_m_u2081_1381_, 1);
lean_inc(v_m_1393_);
lean_dec_ref_known(v_m_u2081_1381_, 2);
v___x_1394_ = lean_apply_2(v_h__3_1385_, v_p_1392_, v_m_1393_);
return v___x_1394_;
}
else
{
lean_object* v_p_1395_; lean_object* v_m_1396_; lean_object* v_p_1397_; lean_object* v_m_1398_; lean_object* v___x_1399_; 
lean_dec(v_h__3_1385_);
v_p_1395_ = lean_ctor_get(v_m_u2081_1381_, 0);
lean_inc_ref(v_p_1395_);
v_m_1396_ = lean_ctor_get(v_m_u2081_1381_, 1);
lean_inc(v_m_1396_);
lean_dec_ref_known(v_m_u2081_1381_, 2);
v_p_1397_ = lean_ctor_get(v_m_u2082_1382_, 0);
lean_inc_ref(v_p_1397_);
v_m_1398_ = lean_ctor_get(v_m_u2082_1382_, 1);
lean_inc(v_m_1398_);
lean_dec_ref_known(v_m_u2082_1382_, 2);
v___x_1399_ = lean_apply_4(v_h__4_1386_, v_p_1395_, v_m_1396_, v_p_1397_, v_m_1398_);
return v___x_1399_;
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Mon_revlexFuel(lean_object* v_fuel_1400_, lean_object* v_m_u2081_1401_, lean_object* v_m_u2082_1402_){
_start:
{
lean_object* v_zero_1403_; uint8_t v_isZero_1404_; 
v_zero_1403_ = lean_unsigned_to_nat(0u);
v_isZero_1404_ = lean_nat_dec_eq(v_fuel_1400_, v_zero_1403_);
if (v_isZero_1404_ == 1)
{
uint8_t v___x_1405_; 
v___x_1405_ = l_Lean_Grind_CommRing_Mon_revlexWF(v_m_u2081_1401_, v_m_u2082_1402_);
return v___x_1405_;
}
else
{
if (lean_obj_tag(v_m_u2081_1401_) == 0)
{
if (lean_obj_tag(v_m_u2082_1402_) == 0)
{
uint8_t v___x_1406_; 
v___x_1406_ = 1;
return v___x_1406_;
}
else
{
uint8_t v___x_1407_; 
v___x_1407_ = 2;
return v___x_1407_;
}
}
else
{
if (lean_obj_tag(v_m_u2082_1402_) == 0)
{
uint8_t v___x_1408_; 
v___x_1408_ = 0;
return v___x_1408_;
}
else
{
lean_object* v_p_1409_; lean_object* v_p_1410_; lean_object* v_m_1411_; lean_object* v_m_1412_; lean_object* v_x_1413_; lean_object* v_k_1414_; lean_object* v_x_1415_; lean_object* v_k_1416_; lean_object* v_one_1417_; lean_object* v_n_1418_; uint8_t v___x_1419_; 
v_p_1409_ = lean_ctor_get(v_m_u2081_1401_, 0);
v_p_1410_ = lean_ctor_get(v_m_u2082_1402_, 0);
v_m_1411_ = lean_ctor_get(v_m_u2081_1401_, 1);
v_m_1412_ = lean_ctor_get(v_m_u2082_1402_, 1);
v_x_1413_ = lean_ctor_get(v_p_1409_, 0);
v_k_1414_ = lean_ctor_get(v_p_1409_, 1);
v_x_1415_ = lean_ctor_get(v_p_1410_, 0);
v_k_1416_ = lean_ctor_get(v_p_1410_, 1);
v_one_1417_ = lean_unsigned_to_nat(1u);
v_n_1418_ = lean_nat_sub(v_fuel_1400_, v_one_1417_);
v___x_1419_ = lean_nat_dec_eq(v_x_1413_, v_x_1415_);
if (v___x_1419_ == 0)
{
uint8_t v___x_1420_; 
v___x_1420_ = l_Nat_blt(v_x_1413_, v_x_1415_);
if (v___x_1420_ == 0)
{
uint8_t v___x_1421_; 
v___x_1421_ = l_Lean_Grind_CommRing_Mon_revlexFuel(v_n_1418_, v_m_u2081_1401_, v_m_1412_);
lean_dec(v_n_1418_);
if (v___x_1421_ == 1)
{
uint8_t v___x_1422_; 
v___x_1422_ = 2;
return v___x_1422_;
}
else
{
return v___x_1421_;
}
}
else
{
uint8_t v___x_1423_; 
v___x_1423_ = l_Lean_Grind_CommRing_Mon_revlexFuel(v_n_1418_, v_m_1411_, v_m_u2082_1402_);
lean_dec(v_n_1418_);
if (v___x_1423_ == 1)
{
uint8_t v___x_1424_; 
v___x_1424_ = 0;
return v___x_1424_;
}
else
{
return v___x_1423_;
}
}
}
else
{
uint8_t v___x_1425_; 
v___x_1425_ = l_Lean_Grind_CommRing_Mon_revlexFuel(v_n_1418_, v_m_1411_, v_m_1412_);
lean_dec(v_n_1418_);
if (v___x_1425_ == 1)
{
uint8_t v___x_1426_; 
v___x_1426_ = l_Lean_Grind_CommRing_powerRevlex(v_k_1414_, v_k_1416_);
return v___x_1426_;
}
else
{
return v___x_1425_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_revlexFuel___boxed(lean_object* v_fuel_1427_, lean_object* v_m_u2081_1428_, lean_object* v_m_u2082_1429_){
_start:
{
uint8_t v_res_1430_; lean_object* v_r_1431_; 
v_res_1430_ = l_Lean_Grind_CommRing_Mon_revlexFuel(v_fuel_1427_, v_m_u2081_1428_, v_m_u2082_1429_);
lean_dec(v_m_u2082_1429_);
lean_dec(v_m_u2081_1428_);
lean_dec(v_fuel_1427_);
v_r_1431_ = lean_box(v_res_1430_);
return v_r_1431_;
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Mon_revlex(lean_object* v_m_u2081_1432_, lean_object* v_m_u2082_1433_){
_start:
{
lean_object* v___x_1434_; lean_object* v___x_1435_; lean_object* v___x_1436_; lean_object* v___x_1437_; lean_object* v___x_1438_; uint8_t v___x_1439_; 
v___x_1434_ = l_Lean_Grind_CommRing_Mon_length(v_m_u2081_1432_);
v___x_1435_ = l_Lean_Grind_CommRing_Mon_length(v_m_u2082_1433_);
v___x_1436_ = lean_nat_add(v___x_1434_, v___x_1435_);
lean_dec(v___x_1435_);
lean_dec(v___x_1434_);
v___x_1437_ = lean_unsigned_to_nat(1u);
v___x_1438_ = lean_nat_add(v___x_1436_, v___x_1437_);
lean_dec(v___x_1436_);
v___x_1439_ = l_Lean_Grind_CommRing_Mon_revlexFuel(v___x_1438_, v_m_u2081_1432_, v_m_u2082_1433_);
lean_dec(v___x_1438_);
return v___x_1439_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_revlex___boxed(lean_object* v_m_u2081_1440_, lean_object* v_m_u2082_1441_){
_start:
{
uint8_t v_res_1442_; lean_object* v_r_1443_; 
v_res_1442_ = l_Lean_Grind_CommRing_Mon_revlex(v_m_u2081_1440_, v_m_u2082_1441_);
lean_dec(v_m_u2082_1441_);
lean_dec(v_m_u2081_1440_);
v_r_1443_ = lean_box(v_res_1442_);
return v_r_1443_;
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Mon_grevlex(lean_object* v_m_u2081_1444_, lean_object* v_m_u2082_1445_){
_start:
{
lean_object* v___x_1446_; lean_object* v___x_1447_; uint8_t v___x_1448_; 
v___x_1446_ = l_Lean_Grind_CommRing_Mon_degree(v_m_u2081_1444_);
v___x_1447_ = l_Lean_Grind_CommRing_Mon_degree(v_m_u2082_1445_);
v___x_1448_ = lean_nat_dec_lt(v___x_1446_, v___x_1447_);
if (v___x_1448_ == 0)
{
uint8_t v___x_1449_; 
v___x_1449_ = lean_nat_dec_eq(v___x_1446_, v___x_1447_);
lean_dec(v___x_1447_);
lean_dec(v___x_1446_);
if (v___x_1449_ == 0)
{
uint8_t v___x_1450_; 
v___x_1450_ = 2;
return v___x_1450_;
}
else
{
uint8_t v___x_1451_; 
v___x_1451_ = l_Lean_Grind_CommRing_Mon_revlex(v_m_u2081_1444_, v_m_u2082_1445_);
return v___x_1451_;
}
}
else
{
uint8_t v___x_1452_; 
lean_dec(v___x_1447_);
lean_dec(v___x_1446_);
v___x_1452_ = 0;
return v___x_1452_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_grevlex___boxed(lean_object* v_m_u2081_1453_, lean_object* v_m_u2082_1454_){
_start:
{
uint8_t v_res_1455_; lean_object* v_r_1456_; 
v_res_1455_ = l_Lean_Grind_CommRing_Mon_grevlex(v_m_u2081_1453_, v_m_u2082_1454_);
lean_dec(v_m_u2082_1454_);
lean_dec(v_m_u2081_1453_);
v_r_1456_ = lean_box(v_res_1455_);
return v_r_1456_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_ctorIdx___impl(lean_object* v_x_1457_){
_start:
{
lean_object* v___x_1458_; 
v___x_1458_ = lean_obj_tag_nat(v_x_1457_);
return v___x_1458_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_ctorIdx___impl___boxed(lean_object* v_x_1459_){
_start:
{
lean_object* v_res_1460_; 
v_res_1460_ = l_Lean_Grind_CommRing_Poly_ctorIdx___impl(v_x_1459_);
lean_dec_ref(v_x_1459_);
return v_res_1460_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_ctorElim___redArg(lean_object* v_t_1461_, lean_object* v_k_1462_){
_start:
{
if (lean_obj_tag(v_t_1461_) == 0)
{
lean_object* v_k_1463_; lean_object* v___x_1464_; 
v_k_1463_ = lean_ctor_get(v_t_1461_, 0);
lean_inc(v_k_1463_);
lean_dec_ref_known(v_t_1461_, 1);
v___x_1464_ = lean_apply_1(v_k_1462_, v_k_1463_);
return v___x_1464_;
}
else
{
lean_object* v_k_1465_; lean_object* v_v_1466_; lean_object* v_p_1467_; lean_object* v___x_1468_; 
v_k_1465_ = lean_ctor_get(v_t_1461_, 0);
lean_inc(v_k_1465_);
v_v_1466_ = lean_ctor_get(v_t_1461_, 1);
lean_inc(v_v_1466_);
v_p_1467_ = lean_ctor_get(v_t_1461_, 2);
lean_inc_ref(v_p_1467_);
lean_dec_ref_known(v_t_1461_, 3);
v___x_1468_ = lean_apply_3(v_k_1462_, v_k_1465_, v_v_1466_, v_p_1467_);
return v___x_1468_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_ctorElim(lean_object* v_motive_1469_, lean_object* v_ctorIdx_1470_, lean_object* v_t_1471_, lean_object* v_h_1472_, lean_object* v_k_1473_){
_start:
{
lean_object* v___x_1474_; 
v___x_1474_ = l_Lean_Grind_CommRing_Poly_ctorElim___redArg(v_t_1471_, v_k_1473_);
return v___x_1474_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_ctorElim___boxed(lean_object* v_motive_1475_, lean_object* v_ctorIdx_1476_, lean_object* v_t_1477_, lean_object* v_h_1478_, lean_object* v_k_1479_){
_start:
{
lean_object* v_res_1480_; 
v_res_1480_ = l_Lean_Grind_CommRing_Poly_ctorElim(v_motive_1475_, v_ctorIdx_1476_, v_t_1477_, v_h_1478_, v_k_1479_);
lean_dec(v_ctorIdx_1476_);
return v_res_1480_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_num_elim___redArg(lean_object* v_t_1481_, lean_object* v_num_1482_){
_start:
{
lean_object* v___x_1483_; 
v___x_1483_ = l_Lean_Grind_CommRing_Poly_ctorElim___redArg(v_t_1481_, v_num_1482_);
return v___x_1483_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_num_elim(lean_object* v_motive_1484_, lean_object* v_t_1485_, lean_object* v_h_1486_, lean_object* v_num_1487_){
_start:
{
lean_object* v___x_1488_; 
v___x_1488_ = l_Lean_Grind_CommRing_Poly_ctorElim___redArg(v_t_1485_, v_num_1487_);
return v___x_1488_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_add_elim___redArg(lean_object* v_t_1489_, lean_object* v_add_1490_){
_start:
{
lean_object* v___x_1491_; 
v___x_1491_ = l_Lean_Grind_CommRing_Poly_ctorElim___redArg(v_t_1489_, v_add_1490_);
return v___x_1491_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_add_elim(lean_object* v_motive_1492_, lean_object* v_t_1493_, lean_object* v_h_1494_, lean_object* v_add_1495_){
_start:
{
lean_object* v___x_1496_; 
v___x_1496_ = l_Lean_Grind_CommRing_Poly_ctorElim___redArg(v_t_1493_, v_add_1495_);
return v___x_1496_;
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_instBEqPoly_beq(lean_object* v_x_1497_, lean_object* v_x_1498_){
_start:
{
if (lean_obj_tag(v_x_1497_) == 0)
{
if (lean_obj_tag(v_x_1498_) == 0)
{
lean_object* v_k_1499_; lean_object* v_k_1500_; uint8_t v___x_1501_; 
v_k_1499_ = lean_ctor_get(v_x_1497_, 0);
v_k_1500_ = lean_ctor_get(v_x_1498_, 0);
v___x_1501_ = lean_int_dec_eq(v_k_1499_, v_k_1500_);
return v___x_1501_;
}
else
{
uint8_t v___x_1502_; 
v___x_1502_ = 0;
return v___x_1502_;
}
}
else
{
if (lean_obj_tag(v_x_1498_) == 0)
{
uint8_t v___x_1503_; 
v___x_1503_ = 0;
return v___x_1503_;
}
else
{
lean_object* v_k_1504_; lean_object* v_v_1505_; lean_object* v_p_1506_; lean_object* v_k_1507_; lean_object* v_v_1508_; lean_object* v_p_1509_; uint8_t v___x_1510_; 
v_k_1504_ = lean_ctor_get(v_x_1497_, 0);
v_v_1505_ = lean_ctor_get(v_x_1497_, 1);
v_p_1506_ = lean_ctor_get(v_x_1497_, 2);
v_k_1507_ = lean_ctor_get(v_x_1498_, 0);
v_v_1508_ = lean_ctor_get(v_x_1498_, 1);
v_p_1509_ = lean_ctor_get(v_x_1498_, 2);
v___x_1510_ = lean_int_dec_eq(v_k_1504_, v_k_1507_);
if (v___x_1510_ == 0)
{
return v___x_1510_;
}
else
{
uint8_t v___x_1511_; 
v___x_1511_ = l_Lean_Grind_CommRing_instBEqMon_beq(v_v_1505_, v_v_1508_);
if (v___x_1511_ == 0)
{
return v___x_1511_;
}
else
{
v_x_1497_ = v_p_1506_;
v_x_1498_ = v_p_1509_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instBEqPoly_beq___boxed(lean_object* v_x_1513_, lean_object* v_x_1514_){
_start:
{
uint8_t v_res_1515_; lean_object* v_r_1516_; 
v_res_1515_ = l_Lean_Grind_CommRing_instBEqPoly_beq(v_x_1513_, v_x_1514_);
lean_dec_ref(v_x_1514_);
lean_dec_ref(v_x_1513_);
v_r_1516_ = lean_box(v_res_1515_);
return v_r_1516_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_instBEqPoly_beq_match__1_splitter___redArg(lean_object* v_x_1519_, lean_object* v_x_1520_, lean_object* v_h__1_1521_, lean_object* v_h__2_1522_, lean_object* v_h__3_1523_){
_start:
{
if (lean_obj_tag(v_x_1519_) == 0)
{
lean_dec(v_h__2_1522_);
if (lean_obj_tag(v_x_1520_) == 0)
{
lean_object* v_k_1524_; lean_object* v_k_1525_; lean_object* v___x_1526_; 
lean_dec(v_h__3_1523_);
v_k_1524_ = lean_ctor_get(v_x_1519_, 0);
lean_inc(v_k_1524_);
lean_dec_ref_known(v_x_1519_, 1);
v_k_1525_ = lean_ctor_get(v_x_1520_, 0);
lean_inc(v_k_1525_);
lean_dec_ref_known(v_x_1520_, 1);
v___x_1526_ = lean_apply_2(v_h__1_1521_, v_k_1524_, v_k_1525_);
return v___x_1526_;
}
else
{
lean_object* v___x_1527_; 
lean_dec(v_h__1_1521_);
v___x_1527_ = lean_apply_4(v_h__3_1523_, v_x_1519_, v_x_1520_, lean_box(0), lean_box(0));
return v___x_1527_;
}
}
else
{
lean_dec(v_h__1_1521_);
if (lean_obj_tag(v_x_1520_) == 0)
{
lean_object* v___x_1528_; 
lean_dec(v_h__2_1522_);
v___x_1528_ = lean_apply_4(v_h__3_1523_, v_x_1519_, v_x_1520_, lean_box(0), lean_box(0));
return v___x_1528_;
}
else
{
lean_object* v_k_1529_; lean_object* v_v_1530_; lean_object* v_p_1531_; lean_object* v_k_1532_; lean_object* v_v_1533_; lean_object* v_p_1534_; lean_object* v___x_1535_; 
lean_dec(v_h__3_1523_);
v_k_1529_ = lean_ctor_get(v_x_1519_, 0);
lean_inc(v_k_1529_);
v_v_1530_ = lean_ctor_get(v_x_1519_, 1);
lean_inc(v_v_1530_);
v_p_1531_ = lean_ctor_get(v_x_1519_, 2);
lean_inc_ref(v_p_1531_);
lean_dec_ref_known(v_x_1519_, 3);
v_k_1532_ = lean_ctor_get(v_x_1520_, 0);
lean_inc(v_k_1532_);
v_v_1533_ = lean_ctor_get(v_x_1520_, 1);
lean_inc(v_v_1533_);
v_p_1534_ = lean_ctor_get(v_x_1520_, 2);
lean_inc_ref(v_p_1534_);
lean_dec_ref_known(v_x_1520_, 3);
v___x_1535_ = lean_apply_6(v_h__2_1522_, v_k_1529_, v_v_1530_, v_p_1531_, v_k_1532_, v_v_1533_, v_p_1534_);
return v___x_1535_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_instBEqPoly_beq_match__1_splitter(lean_object* v_motive_1536_, lean_object* v_x_1537_, lean_object* v_x_1538_, lean_object* v_h__1_1539_, lean_object* v_h__2_1540_, lean_object* v_h__3_1541_){
_start:
{
if (lean_obj_tag(v_x_1537_) == 0)
{
lean_dec(v_h__2_1540_);
if (lean_obj_tag(v_x_1538_) == 0)
{
lean_object* v_k_1542_; lean_object* v_k_1543_; lean_object* v___x_1544_; 
lean_dec(v_h__3_1541_);
v_k_1542_ = lean_ctor_get(v_x_1537_, 0);
lean_inc(v_k_1542_);
lean_dec_ref_known(v_x_1537_, 1);
v_k_1543_ = lean_ctor_get(v_x_1538_, 0);
lean_inc(v_k_1543_);
lean_dec_ref_known(v_x_1538_, 1);
v___x_1544_ = lean_apply_2(v_h__1_1539_, v_k_1542_, v_k_1543_);
return v___x_1544_;
}
else
{
lean_object* v___x_1545_; 
lean_dec(v_h__1_1539_);
v___x_1545_ = lean_apply_4(v_h__3_1541_, v_x_1537_, v_x_1538_, lean_box(0), lean_box(0));
return v___x_1545_;
}
}
else
{
lean_dec(v_h__1_1539_);
if (lean_obj_tag(v_x_1538_) == 0)
{
lean_object* v___x_1546_; 
lean_dec(v_h__2_1540_);
v___x_1546_ = lean_apply_4(v_h__3_1541_, v_x_1537_, v_x_1538_, lean_box(0), lean_box(0));
return v___x_1546_;
}
else
{
lean_object* v_k_1547_; lean_object* v_v_1548_; lean_object* v_p_1549_; lean_object* v_k_1550_; lean_object* v_v_1551_; lean_object* v_p_1552_; lean_object* v___x_1553_; 
lean_dec(v_h__3_1541_);
v_k_1547_ = lean_ctor_get(v_x_1537_, 0);
lean_inc(v_k_1547_);
v_v_1548_ = lean_ctor_get(v_x_1537_, 1);
lean_inc(v_v_1548_);
v_p_1549_ = lean_ctor_get(v_x_1537_, 2);
lean_inc_ref(v_p_1549_);
lean_dec_ref_known(v_x_1537_, 3);
v_k_1550_ = lean_ctor_get(v_x_1538_, 0);
lean_inc(v_k_1550_);
v_v_1551_ = lean_ctor_get(v_x_1538_, 1);
lean_inc(v_v_1551_);
v_p_1552_ = lean_ctor_get(v_x_1538_, 2);
lean_inc_ref(v_p_1552_);
lean_dec_ref_known(v_x_1538_, 3);
v___x_1553_ = lean_apply_6(v_h__2_1540_, v_k_1547_, v_v_1548_, v_p_1549_, v_k_1550_, v_v_1551_, v_p_1552_);
return v___x_1553_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instReprPoly_repr(lean_object* v_x_1566_, lean_object* v_prec_1567_){
_start:
{
lean_object* v___y_1569_; lean_object* v___y_1570_; lean_object* v___y_1571_; 
if (lean_obj_tag(v_x_1566_) == 0)
{
lean_object* v_k_1577_; lean_object* v___x_1579_; uint8_t v_isShared_1580_; uint8_t v_isSharedCheck_1600_; 
v_k_1577_ = lean_ctor_get(v_x_1566_, 0);
v_isSharedCheck_1600_ = !lean_is_exclusive(v_x_1566_);
if (v_isSharedCheck_1600_ == 0)
{
v___x_1579_ = v_x_1566_;
v_isShared_1580_ = v_isSharedCheck_1600_;
goto v_resetjp_1578_;
}
else
{
lean_inc(v_k_1577_);
lean_dec(v_x_1566_);
v___x_1579_ = lean_box(0);
v_isShared_1580_ = v_isSharedCheck_1600_;
goto v_resetjp_1578_;
}
v_resetjp_1578_:
{
lean_object* v___y_1582_; lean_object* v___x_1596_; uint8_t v___x_1597_; 
v___x_1596_ = lean_unsigned_to_nat(1024u);
v___x_1597_ = lean_nat_dec_le(v___x_1596_, v_prec_1567_);
if (v___x_1597_ == 0)
{
lean_object* v___x_1598_; 
v___x_1598_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__3, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__3_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__3);
v___y_1582_ = v___x_1598_;
goto v___jp_1581_;
}
else
{
lean_object* v___x_1599_; 
v___x_1599_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___y_1582_ = v___x_1599_;
goto v___jp_1581_;
}
v___jp_1581_:
{
lean_object* v___x_1583_; lean_object* v___x_1584_; uint8_t v___x_1585_; 
v___x_1583_ = ((lean_object*)(l_Lean_Grind_CommRing_instReprPoly_repr___closed__2));
v___x_1584_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_1585_ = lean_int_dec_lt(v_k_1577_, v___x_1584_);
if (v___x_1585_ == 0)
{
lean_object* v___x_1586_; lean_object* v___x_1588_; 
v___x_1586_ = l_Int_repr(v_k_1577_);
lean_dec(v_k_1577_);
if (v_isShared_1580_ == 0)
{
lean_ctor_set_tag(v___x_1579_, 3);
lean_ctor_set(v___x_1579_, 0, v___x_1586_);
v___x_1588_ = v___x_1579_;
goto v_reusejp_1587_;
}
else
{
lean_object* v_reuseFailAlloc_1589_; 
v_reuseFailAlloc_1589_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1589_, 0, v___x_1586_);
v___x_1588_ = v_reuseFailAlloc_1589_;
goto v_reusejp_1587_;
}
v_reusejp_1587_:
{
v___y_1569_ = v___x_1583_;
v___y_1570_ = v___y_1582_;
v___y_1571_ = v___x_1588_;
goto v___jp_1568_;
}
}
else
{
lean_object* v___x_1590_; lean_object* v___x_1591_; lean_object* v___x_1593_; 
v___x_1590_ = lean_unsigned_to_nat(1024u);
v___x_1591_ = l_Int_repr(v_k_1577_);
lean_dec(v_k_1577_);
if (v_isShared_1580_ == 0)
{
lean_ctor_set_tag(v___x_1579_, 3);
lean_ctor_set(v___x_1579_, 0, v___x_1591_);
v___x_1593_ = v___x_1579_;
goto v_reusejp_1592_;
}
else
{
lean_object* v_reuseFailAlloc_1595_; 
v_reuseFailAlloc_1595_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1595_, 0, v___x_1591_);
v___x_1593_ = v_reuseFailAlloc_1595_;
goto v_reusejp_1592_;
}
v_reusejp_1592_:
{
lean_object* v___x_1594_; 
v___x_1594_ = l_Repr_addAppParen(v___x_1593_, v___x_1590_);
v___y_1569_ = v___x_1583_;
v___y_1570_ = v___y_1582_;
v___y_1571_ = v___x_1594_;
goto v___jp_1568_;
}
}
}
}
}
else
{
lean_object* v_k_1601_; lean_object* v_v_1602_; lean_object* v_p_1603_; lean_object* v___x_1604_; lean_object* v___y_1606_; lean_object* v___y_1607_; lean_object* v___y_1608_; lean_object* v___y_1609_; lean_object* v___y_1622_; uint8_t v___x_1632_; 
v_k_1601_ = lean_ctor_get(v_x_1566_, 0);
lean_inc(v_k_1601_);
v_v_1602_ = lean_ctor_get(v_x_1566_, 1);
lean_inc(v_v_1602_);
v_p_1603_ = lean_ctor_get(v_x_1566_, 2);
lean_inc_ref(v_p_1603_);
lean_dec_ref_known(v_x_1566_, 3);
v___x_1604_ = lean_unsigned_to_nat(1024u);
v___x_1632_ = lean_nat_dec_le(v___x_1604_, v_prec_1567_);
if (v___x_1632_ == 0)
{
lean_object* v___x_1633_; 
v___x_1633_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__3, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__3_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__3);
v___y_1622_ = v___x_1633_;
goto v___jp_1621_;
}
else
{
lean_object* v___x_1634_; 
v___x_1634_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___y_1622_ = v___x_1634_;
goto v___jp_1621_;
}
v___jp_1605_:
{
lean_object* v___x_1610_; lean_object* v___x_1611_; lean_object* v___x_1612_; lean_object* v___x_1613_; lean_object* v___x_1614_; lean_object* v___x_1615_; lean_object* v___x_1616_; lean_object* v___x_1617_; uint8_t v___x_1618_; lean_object* v___x_1619_; lean_object* v___x_1620_; 
lean_inc(v___y_1606_);
v___x_1610_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1610_, 0, v___y_1606_);
lean_ctor_set(v___x_1610_, 1, v___y_1609_);
lean_inc_n(v___y_1608_, 2);
v___x_1611_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1611_, 0, v___x_1610_);
lean_ctor_set(v___x_1611_, 1, v___y_1608_);
v___x_1612_ = l_Lean_Grind_CommRing_instReprMon_repr(v_v_1602_, v___x_1604_);
v___x_1613_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1613_, 0, v___x_1611_);
lean_ctor_set(v___x_1613_, 1, v___x_1612_);
v___x_1614_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1614_, 0, v___x_1613_);
lean_ctor_set(v___x_1614_, 1, v___y_1608_);
v___x_1615_ = l_Lean_Grind_CommRing_instReprPoly_repr(v_p_1603_, v___x_1604_);
v___x_1616_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1616_, 0, v___x_1614_);
lean_ctor_set(v___x_1616_, 1, v___x_1615_);
lean_inc(v___y_1607_);
v___x_1617_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1617_, 0, v___y_1607_);
lean_ctor_set(v___x_1617_, 1, v___x_1616_);
v___x_1618_ = 0;
v___x_1619_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1619_, 0, v___x_1617_);
lean_ctor_set_uint8(v___x_1619_, sizeof(void*)*1, v___x_1618_);
v___x_1620_ = l_Repr_addAppParen(v___x_1619_, v_prec_1567_);
return v___x_1620_;
}
v___jp_1621_:
{
lean_object* v___x_1623_; lean_object* v___x_1624_; lean_object* v___x_1625_; uint8_t v___x_1626_; 
v___x_1623_ = lean_box(1);
v___x_1624_ = ((lean_object*)(l_Lean_Grind_CommRing_instReprPoly_repr___closed__5));
v___x_1625_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_1626_ = lean_int_dec_lt(v_k_1601_, v___x_1625_);
if (v___x_1626_ == 0)
{
lean_object* v___x_1627_; lean_object* v___x_1628_; 
v___x_1627_ = l_Int_repr(v_k_1601_);
lean_dec(v_k_1601_);
v___x_1628_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1628_, 0, v___x_1627_);
v___y_1606_ = v___x_1624_;
v___y_1607_ = v___y_1622_;
v___y_1608_ = v___x_1623_;
v___y_1609_ = v___x_1628_;
goto v___jp_1605_;
}
else
{
lean_object* v___x_1629_; lean_object* v___x_1630_; lean_object* v___x_1631_; 
v___x_1629_ = l_Int_repr(v_k_1601_);
lean_dec(v_k_1601_);
v___x_1630_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1630_, 0, v___x_1629_);
v___x_1631_ = l_Repr_addAppParen(v___x_1630_, v___x_1604_);
v___y_1606_ = v___x_1624_;
v___y_1607_ = v___y_1622_;
v___y_1608_ = v___x_1623_;
v___y_1609_ = v___x_1631_;
goto v___jp_1605_;
}
}
}
v___jp_1568_:
{
lean_object* v___x_1572_; lean_object* v___x_1573_; uint8_t v___x_1574_; lean_object* v___x_1575_; lean_object* v___x_1576_; 
lean_inc(v___y_1569_);
v___x_1572_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1572_, 0, v___y_1569_);
lean_ctor_set(v___x_1572_, 1, v___y_1571_);
lean_inc(v___y_1570_);
v___x_1573_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1573_, 0, v___y_1570_);
lean_ctor_set(v___x_1573_, 1, v___x_1572_);
v___x_1574_ = 0;
v___x_1575_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1575_, 0, v___x_1573_);
lean_ctor_set_uint8(v___x_1575_, sizeof(void*)*1, v___x_1574_);
v___x_1576_ = l_Repr_addAppParen(v___x_1575_, v_prec_1567_);
return v___x_1576_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instReprPoly_repr___boxed(lean_object* v_x_1635_, lean_object* v_prec_1636_){
_start:
{
lean_object* v_res_1637_; 
v_res_1637_ = l_Lean_Grind_CommRing_instReprPoly_repr(v_x_1635_, v_prec_1636_);
lean_dec(v_prec_1636_);
return v_res_1637_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0(void){
_start:
{
lean_object* v___x_1640_; lean_object* v___x_1641_; 
v___x_1640_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_1641_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1641_, 0, v___x_1640_);
return v___x_1641_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_instInhabitedPoly_default(void){
_start:
{
lean_object* v___x_1642_; 
v___x_1642_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
return v___x_1642_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_instInhabitedPoly(void){
_start:
{
lean_object* v___x_1643_; 
v___x_1643_ = l_Lean_Grind_CommRing_instInhabitedPoly_default;
return v___x_1643_;
}
}
LEAN_EXPORT uint64_t l_Lean_Grind_CommRing_instHashablePoly_hash(lean_object* v_t_1644_){
_start:
{
if (lean_obj_tag(v_t_1644_) == 0)
{
lean_object* v_k_1645_; uint64_t v___x_1646_; lean_object* v_intZero_1647_; uint8_t v_isNeg_1648_; 
v_k_1645_ = lean_ctor_get(v_t_1644_, 0);
v___x_1646_ = 0ULL;
v_intZero_1647_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v_isNeg_1648_ = lean_int_dec_lt(v_k_1645_, v_intZero_1647_);
if (v_isNeg_1648_ == 0)
{
lean_object* v_a_1649_; lean_object* v___x_1650_; lean_object* v___x_1651_; uint64_t v___x_1652_; uint64_t v___x_1653_; 
v_a_1649_ = lean_nat_abs(v_k_1645_);
v___x_1650_ = lean_unsigned_to_nat(2u);
v___x_1651_ = lean_nat_mul(v___x_1650_, v_a_1649_);
lean_dec(v_a_1649_);
v___x_1652_ = lean_uint64_of_nat(v___x_1651_);
lean_dec(v___x_1651_);
v___x_1653_ = lean_uint64_mix_hash(v___x_1646_, v___x_1652_);
return v___x_1653_;
}
else
{
lean_object* v_abs_1654_; lean_object* v_one_1655_; lean_object* v_a_1656_; lean_object* v___x_1657_; lean_object* v___x_1658_; lean_object* v___x_1659_; uint64_t v___x_1660_; uint64_t v___x_1661_; 
v_abs_1654_ = lean_nat_abs(v_k_1645_);
v_one_1655_ = lean_unsigned_to_nat(1u);
v_a_1656_ = lean_nat_sub(v_abs_1654_, v_one_1655_);
lean_dec(v_abs_1654_);
v___x_1657_ = lean_unsigned_to_nat(2u);
v___x_1658_ = lean_nat_mul(v___x_1657_, v_a_1656_);
lean_dec(v_a_1656_);
v___x_1659_ = lean_nat_add(v___x_1658_, v_one_1655_);
lean_dec(v___x_1658_);
v___x_1660_ = lean_uint64_of_nat(v___x_1659_);
lean_dec(v___x_1659_);
v___x_1661_ = lean_uint64_mix_hash(v___x_1646_, v___x_1660_);
return v___x_1661_;
}
}
else
{
lean_object* v_k_1662_; lean_object* v_v_1663_; lean_object* v_p_1664_; uint64_t v___x_1665_; uint64_t v___y_1667_; lean_object* v_intZero_1673_; uint8_t v_isNeg_1674_; 
v_k_1662_ = lean_ctor_get(v_t_1644_, 0);
v_v_1663_ = lean_ctor_get(v_t_1644_, 1);
v_p_1664_ = lean_ctor_get(v_t_1644_, 2);
v___x_1665_ = 1ULL;
v_intZero_1673_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v_isNeg_1674_ = lean_int_dec_lt(v_k_1662_, v_intZero_1673_);
if (v_isNeg_1674_ == 0)
{
lean_object* v_a_1675_; lean_object* v___x_1676_; lean_object* v___x_1677_; uint64_t v___x_1678_; 
v_a_1675_ = lean_nat_abs(v_k_1662_);
v___x_1676_ = lean_unsigned_to_nat(2u);
v___x_1677_ = lean_nat_mul(v___x_1676_, v_a_1675_);
lean_dec(v_a_1675_);
v___x_1678_ = lean_uint64_of_nat(v___x_1677_);
lean_dec(v___x_1677_);
v___y_1667_ = v___x_1678_;
goto v___jp_1666_;
}
else
{
lean_object* v_abs_1679_; lean_object* v_one_1680_; lean_object* v_a_1681_; lean_object* v___x_1682_; lean_object* v___x_1683_; lean_object* v___x_1684_; uint64_t v___x_1685_; 
v_abs_1679_ = lean_nat_abs(v_k_1662_);
v_one_1680_ = lean_unsigned_to_nat(1u);
v_a_1681_ = lean_nat_sub(v_abs_1679_, v_one_1680_);
lean_dec(v_abs_1679_);
v___x_1682_ = lean_unsigned_to_nat(2u);
v___x_1683_ = lean_nat_mul(v___x_1682_, v_a_1681_);
lean_dec(v_a_1681_);
v___x_1684_ = lean_nat_add(v___x_1683_, v_one_1680_);
lean_dec(v___x_1683_);
v___x_1685_ = lean_uint64_of_nat(v___x_1684_);
lean_dec(v___x_1684_);
v___y_1667_ = v___x_1685_;
goto v___jp_1666_;
}
v___jp_1666_:
{
uint64_t v___x_1668_; uint64_t v___x_1669_; uint64_t v___x_1670_; uint64_t v___x_1671_; uint64_t v___x_1672_; 
v___x_1668_ = lean_uint64_mix_hash(v___x_1665_, v___y_1667_);
v___x_1669_ = l_Lean_Grind_CommRing_instHashableMon_hash(v_v_1663_);
v___x_1670_ = lean_uint64_mix_hash(v___x_1668_, v___x_1669_);
v___x_1671_ = l_Lean_Grind_CommRing_instHashablePoly_hash(v_p_1664_);
v___x_1672_ = lean_uint64_mix_hash(v___x_1670_, v___x_1671_);
return v___x_1672_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instHashablePoly_hash___boxed(lean_object* v_t_1686_){
_start:
{
uint64_t v_res_1687_; lean_object* v_r_1688_; 
v_res_1687_ = l_Lean_Grind_CommRing_instHashablePoly_hash(v_t_1686_);
lean_dec_ref(v_t_1686_);
v_r_1688_ = lean_box_uint64(v_res_1687_);
return v_r_1688_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote___redArg(lean_object* v_inst_1691_, lean_object* v_ctx_1692_, lean_object* v_p_1693_){
_start:
{
lean_object* v_toSemiring_1694_; lean_object* v_intCast_1695_; lean_object* v_toAdd_1696_; lean_object* v___x_1697_; 
v_toSemiring_1694_ = lean_ctor_get(v_inst_1691_, 0);
v_intCast_1695_ = lean_ctor_get(v_inst_1691_, 3);
v_toAdd_1696_ = lean_ctor_get(v_toSemiring_1694_, 0);
lean_inc(v_toAdd_1696_);
lean_inc_ref(v_inst_1691_);
v___x_1697_ = l_Lean_Grind_Ring_toIntModule___redArg(v_inst_1691_);
if (lean_obj_tag(v_p_1693_) == 0)
{
lean_object* v_k_1698_; lean_object* v___x_1699_; 
lean_inc(v_intCast_1695_);
lean_dec_ref(v___x_1697_);
lean_dec(v_toAdd_1696_);
lean_dec_ref(v_inst_1691_);
v_k_1698_ = lean_ctor_get(v_p_1693_, 0);
lean_inc(v_k_1698_);
lean_dec_ref_known(v_p_1693_, 1);
v___x_1699_ = lean_apply_1(v_intCast_1695_, v_k_1698_);
return v___x_1699_;
}
else
{
lean_object* v_zsmul_1700_; lean_object* v_k_1701_; lean_object* v_v_1702_; lean_object* v_p_1703_; lean_object* v___x_1704_; lean_object* v___x_1705_; lean_object* v___x_1706_; lean_object* v___x_1707_; 
v_zsmul_1700_ = lean_ctor_get(v___x_1697_, 2);
lean_inc(v_zsmul_1700_);
lean_dec_ref(v___x_1697_);
v_k_1701_ = lean_ctor_get(v_p_1693_, 0);
lean_inc(v_k_1701_);
v_v_1702_ = lean_ctor_get(v_p_1693_, 1);
lean_inc(v_v_1702_);
v_p_1703_ = lean_ctor_get(v_p_1693_, 2);
lean_inc_ref(v_p_1703_);
lean_dec_ref_known(v_p_1693_, 3);
lean_inc_ref(v_toSemiring_1694_);
v___x_1704_ = l_Lean_Grind_CommRing_Mon_denote___redArg(v_toSemiring_1694_, v_ctx_1692_, v_v_1702_);
v___x_1705_ = lean_apply_2(v_zsmul_1700_, v_k_1701_, v___x_1704_);
v___x_1706_ = l_Lean_Grind_CommRing_Poly_denote___redArg(v_inst_1691_, v_ctx_1692_, v_p_1703_);
v___x_1707_ = lean_apply_2(v_toAdd_1696_, v___x_1705_, v___x_1706_);
return v___x_1707_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote___redArg___boxed(lean_object* v_inst_1708_, lean_object* v_ctx_1709_, lean_object* v_p_1710_){
_start:
{
lean_object* v_res_1711_; 
v_res_1711_ = l_Lean_Grind_CommRing_Poly_denote___redArg(v_inst_1708_, v_ctx_1709_, v_p_1710_);
lean_dec_ref(v_ctx_1709_);
return v_res_1711_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote(lean_object* v_00_u03b1_1712_, lean_object* v_inst_1713_, lean_object* v_ctx_1714_, lean_object* v_p_1715_){
_start:
{
lean_object* v___x_1716_; 
v___x_1716_ = l_Lean_Grind_CommRing_Poly_denote___redArg(v_inst_1713_, v_ctx_1714_, v_p_1715_);
return v___x_1716_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote___boxed(lean_object* v_00_u03b1_1717_, lean_object* v_inst_1718_, lean_object* v_ctx_1719_, lean_object* v_p_1720_){
_start:
{
lean_object* v_res_1721_; 
v_res_1721_ = l_Lean_Grind_CommRing_Poly_denote(v_00_u03b1_1717_, v_inst_1718_, v_ctx_1719_, v_p_1720_);
lean_dec_ref(v_ctx_1719_);
return v_res_1721_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_denoteTerm___redArg(lean_object* v_inst_1722_, lean_object* v_ctx_1723_, lean_object* v_k_1724_, lean_object* v_m_1725_){
_start:
{
lean_object* v_toSemiring_1726_; lean_object* v___x_1727_; lean_object* v_zsmul_1728_; lean_object* v___x_1729_; lean_object* v___x_1730_; uint8_t v___x_1731_; 
v_toSemiring_1726_ = lean_ctor_get(v_inst_1722_, 0);
lean_inc_ref(v_toSemiring_1726_);
v___x_1727_ = l_Lean_Grind_Ring_toIntModule___redArg(v_inst_1722_);
v_zsmul_1728_ = lean_ctor_get(v___x_1727_, 2);
lean_inc(v_zsmul_1728_);
lean_dec_ref(v___x_1727_);
v___x_1729_ = lean_unsigned_to_nat(1u);
v___x_1730_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___x_1731_ = lean_int_dec_eq(v_k_1724_, v___x_1730_);
if (v___x_1731_ == 0)
{
if (lean_obj_tag(v_m_1725_) == 0)
{
lean_object* v_ofNat_1732_; lean_object* v___x_1733_; lean_object* v___x_1734_; 
v_ofNat_1732_ = lean_ctor_get(v_toSemiring_1726_, 3);
lean_inc(v_ofNat_1732_);
lean_dec_ref(v_toSemiring_1726_);
v___x_1733_ = lean_apply_1(v_ofNat_1732_, v___x_1729_);
v___x_1734_ = lean_apply_2(v_zsmul_1728_, v_k_1724_, v___x_1733_);
return v___x_1734_;
}
else
{
lean_object* v_p_1735_; lean_object* v_m_1736_; lean_object* v_ofNat_1737_; lean_object* v_npow_1738_; lean_object* v_x_1739_; lean_object* v_k_1740_; lean_object* v___x_1741_; uint8_t v___x_1742_; 
v_p_1735_ = lean_ctor_get(v_m_1725_, 0);
lean_inc_ref(v_p_1735_);
v_m_1736_ = lean_ctor_get(v_m_1725_, 1);
lean_inc(v_m_1736_);
lean_dec_ref_known(v_m_1725_, 2);
v_ofNat_1737_ = lean_ctor_get(v_toSemiring_1726_, 3);
v_npow_1738_ = lean_ctor_get(v_toSemiring_1726_, 5);
v_x_1739_ = lean_ctor_get(v_p_1735_, 0);
lean_inc(v_x_1739_);
v_k_1740_ = lean_ctor_get(v_p_1735_, 1);
lean_inc(v_k_1740_);
lean_dec_ref(v_p_1735_);
v___x_1741_ = lean_unsigned_to_nat(0u);
v___x_1742_ = lean_nat_dec_eq(v_k_1740_, v___x_1741_);
if (v___x_1742_ == 0)
{
uint8_t v___x_1743_; 
v___x_1743_ = lean_nat_dec_eq(v_k_1740_, v___x_1729_);
if (v___x_1743_ == 0)
{
lean_object* v___x_1744_; lean_object* v___x_1745_; lean_object* v___x_1746_; lean_object* v___x_1747_; 
v___x_1744_ = l_Lean_RArray_getImpl___redArg(v_ctx_1723_, v_x_1739_);
lean_dec(v_x_1739_);
lean_inc(v_npow_1738_);
v___x_1745_ = lean_apply_2(v_npow_1738_, v___x_1744_, v_k_1740_);
v___x_1746_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1726_, v_ctx_1723_, v_m_1736_, v___x_1745_);
v___x_1747_ = lean_apply_2(v_zsmul_1728_, v_k_1724_, v___x_1746_);
return v___x_1747_;
}
else
{
lean_object* v___x_1748_; lean_object* v___x_1749_; lean_object* v___x_1750_; 
lean_dec(v_k_1740_);
v___x_1748_ = l_Lean_RArray_getImpl___redArg(v_ctx_1723_, v_x_1739_);
lean_dec(v_x_1739_);
v___x_1749_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1726_, v_ctx_1723_, v_m_1736_, v___x_1748_);
v___x_1750_ = lean_apply_2(v_zsmul_1728_, v_k_1724_, v___x_1749_);
return v___x_1750_;
}
}
else
{
lean_object* v___x_1751_; lean_object* v___x_1752_; lean_object* v___x_1753_; 
lean_dec(v_k_1740_);
lean_dec(v_x_1739_);
lean_inc(v_ofNat_1737_);
v___x_1751_ = lean_apply_1(v_ofNat_1737_, v___x_1729_);
v___x_1752_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1726_, v_ctx_1723_, v_m_1736_, v___x_1751_);
v___x_1753_ = lean_apply_2(v_zsmul_1728_, v_k_1724_, v___x_1752_);
return v___x_1753_;
}
}
}
else
{
lean_dec(v_zsmul_1728_);
lean_dec(v_k_1724_);
if (lean_obj_tag(v_m_1725_) == 0)
{
lean_object* v_ofNat_1754_; lean_object* v___x_1755_; 
v_ofNat_1754_ = lean_ctor_get(v_toSemiring_1726_, 3);
lean_inc(v_ofNat_1754_);
lean_dec_ref(v_toSemiring_1726_);
v___x_1755_ = lean_apply_1(v_ofNat_1754_, v___x_1729_);
return v___x_1755_;
}
else
{
lean_object* v_p_1756_; lean_object* v_m_1757_; lean_object* v_ofNat_1758_; lean_object* v_npow_1759_; lean_object* v_x_1760_; lean_object* v_k_1761_; lean_object* v___x_1762_; uint8_t v___x_1763_; 
v_p_1756_ = lean_ctor_get(v_m_1725_, 0);
lean_inc_ref(v_p_1756_);
v_m_1757_ = lean_ctor_get(v_m_1725_, 1);
lean_inc(v_m_1757_);
lean_dec_ref_known(v_m_1725_, 2);
v_ofNat_1758_ = lean_ctor_get(v_toSemiring_1726_, 3);
v_npow_1759_ = lean_ctor_get(v_toSemiring_1726_, 5);
v_x_1760_ = lean_ctor_get(v_p_1756_, 0);
lean_inc(v_x_1760_);
v_k_1761_ = lean_ctor_get(v_p_1756_, 1);
lean_inc(v_k_1761_);
lean_dec_ref(v_p_1756_);
v___x_1762_ = lean_unsigned_to_nat(0u);
v___x_1763_ = lean_nat_dec_eq(v_k_1761_, v___x_1762_);
if (v___x_1763_ == 0)
{
uint8_t v___x_1764_; 
v___x_1764_ = lean_nat_dec_eq(v_k_1761_, v___x_1729_);
if (v___x_1764_ == 0)
{
lean_object* v___x_1765_; lean_object* v___x_1766_; lean_object* v___x_1767_; 
v___x_1765_ = l_Lean_RArray_getImpl___redArg(v_ctx_1723_, v_x_1760_);
lean_dec(v_x_1760_);
lean_inc(v_npow_1759_);
v___x_1766_ = lean_apply_2(v_npow_1759_, v___x_1765_, v_k_1761_);
v___x_1767_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1726_, v_ctx_1723_, v_m_1757_, v___x_1766_);
return v___x_1767_;
}
else
{
lean_object* v___x_1768_; lean_object* v___x_1769_; 
lean_dec(v_k_1761_);
v___x_1768_ = l_Lean_RArray_getImpl___redArg(v_ctx_1723_, v_x_1760_);
lean_dec(v_x_1760_);
v___x_1769_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1726_, v_ctx_1723_, v_m_1757_, v___x_1768_);
return v___x_1769_;
}
}
else
{
lean_object* v___x_1770_; lean_object* v___x_1771_; 
lean_dec(v_k_1761_);
lean_dec(v_x_1760_);
lean_inc(v_ofNat_1758_);
v___x_1770_ = lean_apply_1(v_ofNat_1758_, v___x_1729_);
v___x_1771_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1726_, v_ctx_1723_, v_m_1757_, v___x_1770_);
return v___x_1771_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_denoteTerm___redArg___boxed(lean_object* v_inst_1772_, lean_object* v_ctx_1773_, lean_object* v_k_1774_, lean_object* v_m_1775_){
_start:
{
lean_object* v_res_1776_; 
v_res_1776_ = l_Lean_Grind_CommRing_denoteTerm___redArg(v_inst_1772_, v_ctx_1773_, v_k_1774_, v_m_1775_);
lean_dec_ref(v_ctx_1773_);
return v_res_1776_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_denoteTerm(lean_object* v_00_u03b1_1777_, lean_object* v_inst_1778_, lean_object* v_ctx_1779_, lean_object* v_k_1780_, lean_object* v_m_1781_){
_start:
{
lean_object* v_toSemiring_1782_; lean_object* v___x_1783_; lean_object* v_zsmul_1784_; lean_object* v___x_1785_; lean_object* v___x_1786_; uint8_t v___x_1787_; 
v_toSemiring_1782_ = lean_ctor_get(v_inst_1778_, 0);
lean_inc_ref(v_toSemiring_1782_);
v___x_1783_ = l_Lean_Grind_Ring_toIntModule___redArg(v_inst_1778_);
v_zsmul_1784_ = lean_ctor_get(v___x_1783_, 2);
lean_inc(v_zsmul_1784_);
lean_dec_ref(v___x_1783_);
v___x_1785_ = lean_unsigned_to_nat(1u);
v___x_1786_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___x_1787_ = lean_int_dec_eq(v_k_1780_, v___x_1786_);
if (v___x_1787_ == 0)
{
if (lean_obj_tag(v_m_1781_) == 0)
{
lean_object* v_ofNat_1788_; lean_object* v___x_1789_; lean_object* v___x_1790_; 
v_ofNat_1788_ = lean_ctor_get(v_toSemiring_1782_, 3);
lean_inc(v_ofNat_1788_);
lean_dec_ref(v_toSemiring_1782_);
v___x_1789_ = lean_apply_1(v_ofNat_1788_, v___x_1785_);
v___x_1790_ = lean_apply_2(v_zsmul_1784_, v_k_1780_, v___x_1789_);
return v___x_1790_;
}
else
{
lean_object* v_p_1791_; lean_object* v_m_1792_; lean_object* v_ofNat_1793_; lean_object* v_npow_1794_; lean_object* v_x_1795_; lean_object* v_k_1796_; lean_object* v___x_1797_; uint8_t v___x_1798_; 
v_p_1791_ = lean_ctor_get(v_m_1781_, 0);
lean_inc_ref(v_p_1791_);
v_m_1792_ = lean_ctor_get(v_m_1781_, 1);
lean_inc(v_m_1792_);
lean_dec_ref_known(v_m_1781_, 2);
v_ofNat_1793_ = lean_ctor_get(v_toSemiring_1782_, 3);
v_npow_1794_ = lean_ctor_get(v_toSemiring_1782_, 5);
v_x_1795_ = lean_ctor_get(v_p_1791_, 0);
lean_inc(v_x_1795_);
v_k_1796_ = lean_ctor_get(v_p_1791_, 1);
lean_inc(v_k_1796_);
lean_dec_ref(v_p_1791_);
v___x_1797_ = lean_unsigned_to_nat(0u);
v___x_1798_ = lean_nat_dec_eq(v_k_1796_, v___x_1797_);
if (v___x_1798_ == 0)
{
uint8_t v___x_1799_; 
v___x_1799_ = lean_nat_dec_eq(v_k_1796_, v___x_1785_);
if (v___x_1799_ == 0)
{
lean_object* v___x_1800_; lean_object* v___x_1801_; lean_object* v___x_1802_; lean_object* v___x_1803_; 
v___x_1800_ = l_Lean_RArray_getImpl___redArg(v_ctx_1779_, v_x_1795_);
lean_dec(v_x_1795_);
lean_inc(v_npow_1794_);
v___x_1801_ = lean_apply_2(v_npow_1794_, v___x_1800_, v_k_1796_);
v___x_1802_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1782_, v_ctx_1779_, v_m_1792_, v___x_1801_);
v___x_1803_ = lean_apply_2(v_zsmul_1784_, v_k_1780_, v___x_1802_);
return v___x_1803_;
}
else
{
lean_object* v___x_1804_; lean_object* v___x_1805_; lean_object* v___x_1806_; 
lean_dec(v_k_1796_);
v___x_1804_ = l_Lean_RArray_getImpl___redArg(v_ctx_1779_, v_x_1795_);
lean_dec(v_x_1795_);
v___x_1805_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1782_, v_ctx_1779_, v_m_1792_, v___x_1804_);
v___x_1806_ = lean_apply_2(v_zsmul_1784_, v_k_1780_, v___x_1805_);
return v___x_1806_;
}
}
else
{
lean_object* v___x_1807_; lean_object* v___x_1808_; lean_object* v___x_1809_; 
lean_dec(v_k_1796_);
lean_dec(v_x_1795_);
lean_inc(v_ofNat_1793_);
v___x_1807_ = lean_apply_1(v_ofNat_1793_, v___x_1785_);
v___x_1808_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1782_, v_ctx_1779_, v_m_1792_, v___x_1807_);
v___x_1809_ = lean_apply_2(v_zsmul_1784_, v_k_1780_, v___x_1808_);
return v___x_1809_;
}
}
}
else
{
lean_dec(v_zsmul_1784_);
lean_dec(v_k_1780_);
if (lean_obj_tag(v_m_1781_) == 0)
{
lean_object* v_ofNat_1810_; lean_object* v___x_1811_; 
v_ofNat_1810_ = lean_ctor_get(v_toSemiring_1782_, 3);
lean_inc(v_ofNat_1810_);
lean_dec_ref(v_toSemiring_1782_);
v___x_1811_ = lean_apply_1(v_ofNat_1810_, v___x_1785_);
return v___x_1811_;
}
else
{
lean_object* v_p_1812_; lean_object* v_m_1813_; lean_object* v_ofNat_1814_; lean_object* v_npow_1815_; lean_object* v_x_1816_; lean_object* v_k_1817_; lean_object* v___x_1818_; uint8_t v___x_1819_; 
v_p_1812_ = lean_ctor_get(v_m_1781_, 0);
lean_inc_ref(v_p_1812_);
v_m_1813_ = lean_ctor_get(v_m_1781_, 1);
lean_inc(v_m_1813_);
lean_dec_ref_known(v_m_1781_, 2);
v_ofNat_1814_ = lean_ctor_get(v_toSemiring_1782_, 3);
v_npow_1815_ = lean_ctor_get(v_toSemiring_1782_, 5);
v_x_1816_ = lean_ctor_get(v_p_1812_, 0);
lean_inc(v_x_1816_);
v_k_1817_ = lean_ctor_get(v_p_1812_, 1);
lean_inc(v_k_1817_);
lean_dec_ref(v_p_1812_);
v___x_1818_ = lean_unsigned_to_nat(0u);
v___x_1819_ = lean_nat_dec_eq(v_k_1817_, v___x_1818_);
if (v___x_1819_ == 0)
{
uint8_t v___x_1820_; 
v___x_1820_ = lean_nat_dec_eq(v_k_1817_, v___x_1785_);
if (v___x_1820_ == 0)
{
lean_object* v___x_1821_; lean_object* v___x_1822_; lean_object* v___x_1823_; 
v___x_1821_ = l_Lean_RArray_getImpl___redArg(v_ctx_1779_, v_x_1816_);
lean_dec(v_x_1816_);
lean_inc(v_npow_1815_);
v___x_1822_ = lean_apply_2(v_npow_1815_, v___x_1821_, v_k_1817_);
v___x_1823_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1782_, v_ctx_1779_, v_m_1813_, v___x_1822_);
return v___x_1823_;
}
else
{
lean_object* v___x_1824_; lean_object* v___x_1825_; 
lean_dec(v_k_1817_);
v___x_1824_ = l_Lean_RArray_getImpl___redArg(v_ctx_1779_, v_x_1816_);
lean_dec(v_x_1816_);
v___x_1825_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1782_, v_ctx_1779_, v_m_1813_, v___x_1824_);
return v___x_1825_;
}
}
else
{
lean_object* v___x_1826_; lean_object* v___x_1827_; 
lean_dec(v_k_1817_);
lean_dec(v_x_1816_);
lean_inc(v_ofNat_1814_);
v___x_1826_ = lean_apply_1(v_ofNat_1814_, v___x_1785_);
v___x_1827_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1782_, v_ctx_1779_, v_m_1813_, v___x_1826_);
return v___x_1827_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_denoteTerm___boxed(lean_object* v_00_u03b1_1828_, lean_object* v_inst_1829_, lean_object* v_ctx_1830_, lean_object* v_k_1831_, lean_object* v_m_1832_){
_start:
{
lean_object* v_res_1833_; 
v_res_1833_ = l_Lean_Grind_CommRing_denoteTerm(v_00_u03b1_1828_, v_inst_1829_, v_ctx_1830_, v_k_1831_, v_m_1832_);
lean_dec_ref(v_ctx_1830_);
return v_res_1833_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(lean_object* v_inst_1834_, lean_object* v_ctx_1835_, lean_object* v_p_1836_, lean_object* v_acc_1837_){
_start:
{
if (lean_obj_tag(v_p_1836_) == 0)
{
lean_object* v_toSemiring_1838_; lean_object* v_intCast_1839_; lean_object* v_toAdd_1840_; lean_object* v_k_1841_; lean_object* v___x_1842_; uint8_t v___x_1843_; 
v_toSemiring_1838_ = lean_ctor_get(v_inst_1834_, 0);
lean_inc_ref(v_toSemiring_1838_);
v_intCast_1839_ = lean_ctor_get(v_inst_1834_, 3);
lean_inc(v_intCast_1839_);
lean_dec_ref(v_inst_1834_);
v_toAdd_1840_ = lean_ctor_get(v_toSemiring_1838_, 0);
lean_inc(v_toAdd_1840_);
lean_dec_ref(v_toSemiring_1838_);
v_k_1841_ = lean_ctor_get(v_p_1836_, 0);
lean_inc(v_k_1841_);
lean_dec_ref_known(v_p_1836_, 1);
v___x_1842_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_1843_ = lean_int_dec_eq(v_k_1841_, v___x_1842_);
if (v___x_1843_ == 0)
{
lean_object* v___x_1844_; lean_object* v___x_1845_; 
v___x_1844_ = lean_apply_1(v_intCast_1839_, v_k_1841_);
v___x_1845_ = lean_apply_2(v_toAdd_1840_, v_acc_1837_, v___x_1844_);
return v___x_1845_;
}
else
{
lean_dec(v_k_1841_);
lean_dec(v_toAdd_1840_);
lean_dec(v_intCast_1839_);
return v_acc_1837_;
}
}
else
{
lean_object* v_toSemiring_1846_; lean_object* v_toAdd_1847_; lean_object* v_ofNat_1848_; lean_object* v_npow_1849_; lean_object* v_k_1850_; lean_object* v_v_1851_; lean_object* v_p_1852_; lean_object* v___y_1854_; lean_object* v___x_1857_; lean_object* v_zsmul_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; uint8_t v___x_1861_; 
v_toSemiring_1846_ = lean_ctor_get(v_inst_1834_, 0);
v_toAdd_1847_ = lean_ctor_get(v_toSemiring_1846_, 0);
v_ofNat_1848_ = lean_ctor_get(v_toSemiring_1846_, 3);
v_npow_1849_ = lean_ctor_get(v_toSemiring_1846_, 5);
v_k_1850_ = lean_ctor_get(v_p_1836_, 0);
lean_inc(v_k_1850_);
v_v_1851_ = lean_ctor_get(v_p_1836_, 1);
lean_inc(v_v_1851_);
v_p_1852_ = lean_ctor_get(v_p_1836_, 2);
lean_inc_ref(v_p_1852_);
lean_dec_ref_known(v_p_1836_, 3);
lean_inc_ref(v_inst_1834_);
v___x_1857_ = l_Lean_Grind_Ring_toIntModule___redArg(v_inst_1834_);
v_zsmul_1858_ = lean_ctor_get(v___x_1857_, 2);
lean_inc(v_zsmul_1858_);
lean_dec_ref(v___x_1857_);
v___x_1859_ = lean_unsigned_to_nat(1u);
v___x_1860_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___x_1861_ = lean_int_dec_eq(v_k_1850_, v___x_1860_);
if (v___x_1861_ == 0)
{
if (lean_obj_tag(v_v_1851_) == 0)
{
lean_object* v___x_1862_; lean_object* v___x_1863_; 
lean_inc(v_ofNat_1848_);
v___x_1862_ = lean_apply_1(v_ofNat_1848_, v___x_1859_);
v___x_1863_ = lean_apply_2(v_zsmul_1858_, v_k_1850_, v___x_1862_);
v___y_1854_ = v___x_1863_;
goto v___jp_1853_;
}
else
{
lean_object* v_p_1864_; lean_object* v_m_1865_; lean_object* v_x_1866_; lean_object* v_k_1867_; lean_object* v___x_1868_; uint8_t v___x_1869_; 
v_p_1864_ = lean_ctor_get(v_v_1851_, 0);
lean_inc_ref(v_p_1864_);
v_m_1865_ = lean_ctor_get(v_v_1851_, 1);
lean_inc(v_m_1865_);
lean_dec_ref_known(v_v_1851_, 2);
v_x_1866_ = lean_ctor_get(v_p_1864_, 0);
lean_inc(v_x_1866_);
v_k_1867_ = lean_ctor_get(v_p_1864_, 1);
lean_inc(v_k_1867_);
lean_dec_ref(v_p_1864_);
v___x_1868_ = lean_unsigned_to_nat(0u);
v___x_1869_ = lean_nat_dec_eq(v_k_1867_, v___x_1868_);
if (v___x_1869_ == 0)
{
uint8_t v___x_1870_; 
v___x_1870_ = lean_nat_dec_eq(v_k_1867_, v___x_1859_);
if (v___x_1870_ == 0)
{
lean_object* v___x_1871_; lean_object* v___x_1872_; lean_object* v___x_1873_; lean_object* v___x_1874_; 
v___x_1871_ = l_Lean_RArray_getImpl___redArg(v_ctx_1835_, v_x_1866_);
lean_dec(v_x_1866_);
lean_inc(v_npow_1849_);
v___x_1872_ = lean_apply_2(v_npow_1849_, v___x_1871_, v_k_1867_);
lean_inc_ref(v_toSemiring_1846_);
v___x_1873_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1846_, v_ctx_1835_, v_m_1865_, v___x_1872_);
v___x_1874_ = lean_apply_2(v_zsmul_1858_, v_k_1850_, v___x_1873_);
v___y_1854_ = v___x_1874_;
goto v___jp_1853_;
}
else
{
lean_object* v___x_1875_; lean_object* v___x_1876_; lean_object* v___x_1877_; 
lean_dec(v_k_1867_);
v___x_1875_ = l_Lean_RArray_getImpl___redArg(v_ctx_1835_, v_x_1866_);
lean_dec(v_x_1866_);
lean_inc_ref(v_toSemiring_1846_);
v___x_1876_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1846_, v_ctx_1835_, v_m_1865_, v___x_1875_);
v___x_1877_ = lean_apply_2(v_zsmul_1858_, v_k_1850_, v___x_1876_);
v___y_1854_ = v___x_1877_;
goto v___jp_1853_;
}
}
else
{
lean_object* v___x_1878_; lean_object* v___x_1879_; lean_object* v___x_1880_; 
lean_dec(v_k_1867_);
lean_dec(v_x_1866_);
lean_inc(v_ofNat_1848_);
v___x_1878_ = lean_apply_1(v_ofNat_1848_, v___x_1859_);
lean_inc_ref(v_toSemiring_1846_);
v___x_1879_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1846_, v_ctx_1835_, v_m_1865_, v___x_1878_);
v___x_1880_ = lean_apply_2(v_zsmul_1858_, v_k_1850_, v___x_1879_);
v___y_1854_ = v___x_1880_;
goto v___jp_1853_;
}
}
}
else
{
lean_dec(v_zsmul_1858_);
lean_dec(v_k_1850_);
if (lean_obj_tag(v_v_1851_) == 0)
{
lean_object* v___x_1881_; 
lean_inc(v_ofNat_1848_);
v___x_1881_ = lean_apply_1(v_ofNat_1848_, v___x_1859_);
v___y_1854_ = v___x_1881_;
goto v___jp_1853_;
}
else
{
lean_object* v_p_1882_; lean_object* v_m_1883_; lean_object* v_x_1884_; lean_object* v_k_1885_; lean_object* v___x_1886_; uint8_t v___x_1887_; 
v_p_1882_ = lean_ctor_get(v_v_1851_, 0);
lean_inc_ref(v_p_1882_);
v_m_1883_ = lean_ctor_get(v_v_1851_, 1);
lean_inc(v_m_1883_);
lean_dec_ref_known(v_v_1851_, 2);
v_x_1884_ = lean_ctor_get(v_p_1882_, 0);
lean_inc(v_x_1884_);
v_k_1885_ = lean_ctor_get(v_p_1882_, 1);
lean_inc(v_k_1885_);
lean_dec_ref(v_p_1882_);
v___x_1886_ = lean_unsigned_to_nat(0u);
v___x_1887_ = lean_nat_dec_eq(v_k_1885_, v___x_1886_);
if (v___x_1887_ == 0)
{
uint8_t v___x_1888_; 
v___x_1888_ = lean_nat_dec_eq(v_k_1885_, v___x_1859_);
if (v___x_1888_ == 0)
{
lean_object* v___x_1889_; lean_object* v___x_1890_; lean_object* v___x_1891_; 
v___x_1889_ = l_Lean_RArray_getImpl___redArg(v_ctx_1835_, v_x_1884_);
lean_dec(v_x_1884_);
lean_inc(v_npow_1849_);
v___x_1890_ = lean_apply_2(v_npow_1849_, v___x_1889_, v_k_1885_);
lean_inc_ref(v_toSemiring_1846_);
v___x_1891_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1846_, v_ctx_1835_, v_m_1883_, v___x_1890_);
v___y_1854_ = v___x_1891_;
goto v___jp_1853_;
}
else
{
lean_object* v___x_1892_; lean_object* v___x_1893_; 
lean_dec(v_k_1885_);
v___x_1892_ = l_Lean_RArray_getImpl___redArg(v_ctx_1835_, v_x_1884_);
lean_dec(v_x_1884_);
lean_inc_ref(v_toSemiring_1846_);
v___x_1893_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1846_, v_ctx_1835_, v_m_1883_, v___x_1892_);
v___y_1854_ = v___x_1893_;
goto v___jp_1853_;
}
}
else
{
lean_object* v___x_1894_; lean_object* v___x_1895_; 
lean_dec(v_k_1885_);
lean_dec(v_x_1884_);
lean_inc(v_ofNat_1848_);
v___x_1894_ = lean_apply_1(v_ofNat_1848_, v___x_1859_);
lean_inc_ref(v_toSemiring_1846_);
v___x_1895_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1846_, v_ctx_1835_, v_m_1883_, v___x_1894_);
v___y_1854_ = v___x_1895_;
goto v___jp_1853_;
}
}
}
v___jp_1853_:
{
lean_object* v___x_1855_; 
lean_inc(v_toAdd_1847_);
v___x_1855_ = lean_apply_2(v_toAdd_1847_, v_acc_1837_, v___y_1854_);
v_p_1836_ = v_p_1852_;
v_acc_1837_ = v___x_1855_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg___boxed(lean_object* v_inst_1896_, lean_object* v_ctx_1897_, lean_object* v_p_1898_, lean_object* v_acc_1899_){
_start:
{
lean_object* v_res_1900_; 
v_res_1900_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1896_, v_ctx_1897_, v_p_1898_, v_acc_1899_);
lean_dec_ref(v_ctx_1897_);
return v_res_1900_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote_x27_go(lean_object* v_00_u03b1_1901_, lean_object* v_inst_1902_, lean_object* v_ctx_1903_, lean_object* v_p_1904_, lean_object* v_acc_1905_){
_start:
{
lean_object* v___x_1906_; 
v___x_1906_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1902_, v_ctx_1903_, v_p_1904_, v_acc_1905_);
return v___x_1906_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote_x27_go___boxed(lean_object* v_00_u03b1_1907_, lean_object* v_inst_1908_, lean_object* v_ctx_1909_, lean_object* v_p_1910_, lean_object* v_acc_1911_){
_start:
{
lean_object* v_res_1912_; 
v_res_1912_ = l_Lean_Grind_CommRing_Poly_denote_x27_go(v_00_u03b1_1907_, v_inst_1908_, v_ctx_1909_, v_p_1910_, v_acc_1911_);
lean_dec_ref(v_ctx_1909_);
return v_res_1912_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote_x27___redArg(lean_object* v_inst_1913_, lean_object* v_ctx_1914_, lean_object* v_p_1915_){
_start:
{
if (lean_obj_tag(v_p_1915_) == 0)
{
lean_object* v_intCast_1916_; lean_object* v_k_1917_; lean_object* v___x_1918_; 
v_intCast_1916_ = lean_ctor_get(v_inst_1913_, 3);
lean_inc(v_intCast_1916_);
lean_dec_ref(v_inst_1913_);
v_k_1917_ = lean_ctor_get(v_p_1915_, 0);
lean_inc(v_k_1917_);
lean_dec_ref_known(v_p_1915_, 1);
v___x_1918_ = lean_apply_1(v_intCast_1916_, v_k_1917_);
return v___x_1918_;
}
else
{
lean_object* v_toSemiring_1919_; lean_object* v_k_1920_; lean_object* v_v_1921_; lean_object* v_p_1922_; lean_object* v___x_1923_; lean_object* v_zsmul_1924_; lean_object* v___x_1925_; lean_object* v___x_1926_; uint8_t v___x_1927_; 
v_toSemiring_1919_ = lean_ctor_get(v_inst_1913_, 0);
v_k_1920_ = lean_ctor_get(v_p_1915_, 0);
lean_inc(v_k_1920_);
v_v_1921_ = lean_ctor_get(v_p_1915_, 1);
lean_inc(v_v_1921_);
v_p_1922_ = lean_ctor_get(v_p_1915_, 2);
lean_inc_ref(v_p_1922_);
lean_dec_ref_known(v_p_1915_, 3);
lean_inc_ref(v_inst_1913_);
v___x_1923_ = l_Lean_Grind_Ring_toIntModule___redArg(v_inst_1913_);
v_zsmul_1924_ = lean_ctor_get(v___x_1923_, 2);
lean_inc(v_zsmul_1924_);
lean_dec_ref(v___x_1923_);
v___x_1925_ = lean_unsigned_to_nat(1u);
v___x_1926_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___x_1927_ = lean_int_dec_eq(v_k_1920_, v___x_1926_);
if (v___x_1927_ == 0)
{
if (lean_obj_tag(v_v_1921_) == 0)
{
lean_object* v_ofNat_1928_; lean_object* v___x_1929_; lean_object* v___x_1930_; lean_object* v___x_1931_; 
v_ofNat_1928_ = lean_ctor_get(v_toSemiring_1919_, 3);
lean_inc(v_ofNat_1928_);
v___x_1929_ = lean_apply_1(v_ofNat_1928_, v___x_1925_);
v___x_1930_ = lean_apply_2(v_zsmul_1924_, v_k_1920_, v___x_1929_);
v___x_1931_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1913_, v_ctx_1914_, v_p_1922_, v___x_1930_);
return v___x_1931_;
}
else
{
lean_object* v_p_1932_; lean_object* v_m_1933_; lean_object* v_ofNat_1934_; lean_object* v_npow_1935_; lean_object* v_x_1936_; lean_object* v_k_1937_; lean_object* v___x_1938_; uint8_t v___x_1939_; 
v_p_1932_ = lean_ctor_get(v_v_1921_, 0);
lean_inc_ref(v_p_1932_);
v_m_1933_ = lean_ctor_get(v_v_1921_, 1);
lean_inc(v_m_1933_);
lean_dec_ref_known(v_v_1921_, 2);
v_ofNat_1934_ = lean_ctor_get(v_toSemiring_1919_, 3);
v_npow_1935_ = lean_ctor_get(v_toSemiring_1919_, 5);
v_x_1936_ = lean_ctor_get(v_p_1932_, 0);
lean_inc(v_x_1936_);
v_k_1937_ = lean_ctor_get(v_p_1932_, 1);
lean_inc(v_k_1937_);
lean_dec_ref(v_p_1932_);
v___x_1938_ = lean_unsigned_to_nat(0u);
v___x_1939_ = lean_nat_dec_eq(v_k_1937_, v___x_1938_);
if (v___x_1939_ == 0)
{
uint8_t v___x_1940_; 
v___x_1940_ = lean_nat_dec_eq(v_k_1937_, v___x_1925_);
if (v___x_1940_ == 0)
{
lean_object* v___x_1941_; lean_object* v___x_1942_; lean_object* v___x_1943_; lean_object* v___x_1944_; lean_object* v___x_1945_; 
v___x_1941_ = l_Lean_RArray_getImpl___redArg(v_ctx_1914_, v_x_1936_);
lean_dec(v_x_1936_);
lean_inc(v_npow_1935_);
v___x_1942_ = lean_apply_2(v_npow_1935_, v___x_1941_, v_k_1937_);
lean_inc_ref(v_toSemiring_1919_);
v___x_1943_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1919_, v_ctx_1914_, v_m_1933_, v___x_1942_);
v___x_1944_ = lean_apply_2(v_zsmul_1924_, v_k_1920_, v___x_1943_);
v___x_1945_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1913_, v_ctx_1914_, v_p_1922_, v___x_1944_);
return v___x_1945_;
}
else
{
lean_object* v___x_1946_; lean_object* v___x_1947_; lean_object* v___x_1948_; lean_object* v___x_1949_; 
lean_dec(v_k_1937_);
v___x_1946_ = l_Lean_RArray_getImpl___redArg(v_ctx_1914_, v_x_1936_);
lean_dec(v_x_1936_);
lean_inc_ref(v_toSemiring_1919_);
v___x_1947_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1919_, v_ctx_1914_, v_m_1933_, v___x_1946_);
v___x_1948_ = lean_apply_2(v_zsmul_1924_, v_k_1920_, v___x_1947_);
v___x_1949_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1913_, v_ctx_1914_, v_p_1922_, v___x_1948_);
return v___x_1949_;
}
}
else
{
lean_object* v___x_1950_; lean_object* v___x_1951_; lean_object* v___x_1952_; lean_object* v___x_1953_; 
lean_dec(v_k_1937_);
lean_dec(v_x_1936_);
lean_inc(v_ofNat_1934_);
v___x_1950_ = lean_apply_1(v_ofNat_1934_, v___x_1925_);
lean_inc_ref(v_toSemiring_1919_);
v___x_1951_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1919_, v_ctx_1914_, v_m_1933_, v___x_1950_);
v___x_1952_ = lean_apply_2(v_zsmul_1924_, v_k_1920_, v___x_1951_);
v___x_1953_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1913_, v_ctx_1914_, v_p_1922_, v___x_1952_);
return v___x_1953_;
}
}
}
else
{
lean_dec(v_zsmul_1924_);
lean_dec(v_k_1920_);
if (lean_obj_tag(v_v_1921_) == 0)
{
lean_object* v_ofNat_1954_; lean_object* v___x_1955_; lean_object* v___x_1956_; 
v_ofNat_1954_ = lean_ctor_get(v_toSemiring_1919_, 3);
lean_inc(v_ofNat_1954_);
v___x_1955_ = lean_apply_1(v_ofNat_1954_, v___x_1925_);
v___x_1956_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1913_, v_ctx_1914_, v_p_1922_, v___x_1955_);
return v___x_1956_;
}
else
{
lean_object* v_p_1957_; lean_object* v_m_1958_; lean_object* v_ofNat_1959_; lean_object* v_npow_1960_; lean_object* v_x_1961_; lean_object* v_k_1962_; lean_object* v___x_1963_; uint8_t v___x_1964_; 
v_p_1957_ = lean_ctor_get(v_v_1921_, 0);
lean_inc_ref(v_p_1957_);
v_m_1958_ = lean_ctor_get(v_v_1921_, 1);
lean_inc(v_m_1958_);
lean_dec_ref_known(v_v_1921_, 2);
v_ofNat_1959_ = lean_ctor_get(v_toSemiring_1919_, 3);
v_npow_1960_ = lean_ctor_get(v_toSemiring_1919_, 5);
v_x_1961_ = lean_ctor_get(v_p_1957_, 0);
lean_inc(v_x_1961_);
v_k_1962_ = lean_ctor_get(v_p_1957_, 1);
lean_inc(v_k_1962_);
lean_dec_ref(v_p_1957_);
v___x_1963_ = lean_unsigned_to_nat(0u);
v___x_1964_ = lean_nat_dec_eq(v_k_1962_, v___x_1963_);
if (v___x_1964_ == 0)
{
uint8_t v___x_1965_; 
v___x_1965_ = lean_nat_dec_eq(v_k_1962_, v___x_1925_);
if (v___x_1965_ == 0)
{
lean_object* v___x_1966_; lean_object* v___x_1967_; lean_object* v___x_1968_; lean_object* v___x_1969_; 
v___x_1966_ = l_Lean_RArray_getImpl___redArg(v_ctx_1914_, v_x_1961_);
lean_dec(v_x_1961_);
lean_inc(v_npow_1960_);
v___x_1967_ = lean_apply_2(v_npow_1960_, v___x_1966_, v_k_1962_);
lean_inc_ref(v_toSemiring_1919_);
v___x_1968_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1919_, v_ctx_1914_, v_m_1958_, v___x_1967_);
v___x_1969_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1913_, v_ctx_1914_, v_p_1922_, v___x_1968_);
return v___x_1969_;
}
else
{
lean_object* v___x_1970_; lean_object* v___x_1971_; lean_object* v___x_1972_; 
lean_dec(v_k_1962_);
v___x_1970_ = l_Lean_RArray_getImpl___redArg(v_ctx_1914_, v_x_1961_);
lean_dec(v_x_1961_);
lean_inc_ref(v_toSemiring_1919_);
v___x_1971_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1919_, v_ctx_1914_, v_m_1958_, v___x_1970_);
v___x_1972_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1913_, v_ctx_1914_, v_p_1922_, v___x_1971_);
return v___x_1972_;
}
}
else
{
lean_object* v___x_1973_; lean_object* v___x_1974_; lean_object* v___x_1975_; 
lean_dec(v_k_1962_);
lean_dec(v_x_1961_);
lean_inc(v_ofNat_1959_);
v___x_1973_ = lean_apply_1(v_ofNat_1959_, v___x_1925_);
lean_inc_ref(v_toSemiring_1919_);
v___x_1974_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1919_, v_ctx_1914_, v_m_1958_, v___x_1973_);
v___x_1975_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1913_, v_ctx_1914_, v_p_1922_, v___x_1974_);
return v___x_1975_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote_x27___redArg___boxed(lean_object* v_inst_1976_, lean_object* v_ctx_1977_, lean_object* v_p_1978_){
_start:
{
lean_object* v_res_1979_; 
v_res_1979_ = l_Lean_Grind_CommRing_Poly_denote_x27___redArg(v_inst_1976_, v_ctx_1977_, v_p_1978_);
lean_dec_ref(v_ctx_1977_);
return v_res_1979_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote_x27(lean_object* v_00_u03b1_1980_, lean_object* v_inst_1981_, lean_object* v_ctx_1982_, lean_object* v_p_1983_){
_start:
{
if (lean_obj_tag(v_p_1983_) == 0)
{
lean_object* v_intCast_1984_; lean_object* v_k_1985_; lean_object* v___x_1986_; 
v_intCast_1984_ = lean_ctor_get(v_inst_1981_, 3);
lean_inc(v_intCast_1984_);
lean_dec_ref(v_inst_1981_);
v_k_1985_ = lean_ctor_get(v_p_1983_, 0);
lean_inc(v_k_1985_);
lean_dec_ref_known(v_p_1983_, 1);
v___x_1986_ = lean_apply_1(v_intCast_1984_, v_k_1985_);
return v___x_1986_;
}
else
{
lean_object* v_toSemiring_1987_; lean_object* v_k_1988_; lean_object* v_v_1989_; lean_object* v_p_1990_; lean_object* v___x_1991_; lean_object* v_zsmul_1992_; lean_object* v___x_1993_; lean_object* v___x_1994_; uint8_t v___x_1995_; 
v_toSemiring_1987_ = lean_ctor_get(v_inst_1981_, 0);
v_k_1988_ = lean_ctor_get(v_p_1983_, 0);
lean_inc(v_k_1988_);
v_v_1989_ = lean_ctor_get(v_p_1983_, 1);
lean_inc(v_v_1989_);
v_p_1990_ = lean_ctor_get(v_p_1983_, 2);
lean_inc_ref(v_p_1990_);
lean_dec_ref_known(v_p_1983_, 3);
lean_inc_ref(v_inst_1981_);
v___x_1991_ = l_Lean_Grind_Ring_toIntModule___redArg(v_inst_1981_);
v_zsmul_1992_ = lean_ctor_get(v___x_1991_, 2);
lean_inc(v_zsmul_1992_);
lean_dec_ref(v___x_1991_);
v___x_1993_ = lean_unsigned_to_nat(1u);
v___x_1994_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___x_1995_ = lean_int_dec_eq(v_k_1988_, v___x_1994_);
if (v___x_1995_ == 0)
{
if (lean_obj_tag(v_v_1989_) == 0)
{
lean_object* v_ofNat_1996_; lean_object* v___x_1997_; lean_object* v___x_1998_; lean_object* v___x_1999_; 
v_ofNat_1996_ = lean_ctor_get(v_toSemiring_1987_, 3);
lean_inc(v_ofNat_1996_);
v___x_1997_ = lean_apply_1(v_ofNat_1996_, v___x_1993_);
v___x_1998_ = lean_apply_2(v_zsmul_1992_, v_k_1988_, v___x_1997_);
v___x_1999_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1981_, v_ctx_1982_, v_p_1990_, v___x_1998_);
return v___x_1999_;
}
else
{
lean_object* v_p_2000_; lean_object* v_m_2001_; lean_object* v_ofNat_2002_; lean_object* v_npow_2003_; lean_object* v_x_2004_; lean_object* v_k_2005_; lean_object* v___x_2006_; uint8_t v___x_2007_; 
v_p_2000_ = lean_ctor_get(v_v_1989_, 0);
lean_inc_ref(v_p_2000_);
v_m_2001_ = lean_ctor_get(v_v_1989_, 1);
lean_inc(v_m_2001_);
lean_dec_ref_known(v_v_1989_, 2);
v_ofNat_2002_ = lean_ctor_get(v_toSemiring_1987_, 3);
v_npow_2003_ = lean_ctor_get(v_toSemiring_1987_, 5);
v_x_2004_ = lean_ctor_get(v_p_2000_, 0);
lean_inc(v_x_2004_);
v_k_2005_ = lean_ctor_get(v_p_2000_, 1);
lean_inc(v_k_2005_);
lean_dec_ref(v_p_2000_);
v___x_2006_ = lean_unsigned_to_nat(0u);
v___x_2007_ = lean_nat_dec_eq(v_k_2005_, v___x_2006_);
if (v___x_2007_ == 0)
{
uint8_t v___x_2008_; 
v___x_2008_ = lean_nat_dec_eq(v_k_2005_, v___x_1993_);
if (v___x_2008_ == 0)
{
lean_object* v___x_2009_; lean_object* v___x_2010_; lean_object* v___x_2011_; lean_object* v___x_2012_; lean_object* v___x_2013_; 
v___x_2009_ = l_Lean_RArray_getImpl___redArg(v_ctx_1982_, v_x_2004_);
lean_dec(v_x_2004_);
lean_inc(v_npow_2003_);
v___x_2010_ = lean_apply_2(v_npow_2003_, v___x_2009_, v_k_2005_);
lean_inc_ref(v_toSemiring_1987_);
v___x_2011_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1987_, v_ctx_1982_, v_m_2001_, v___x_2010_);
v___x_2012_ = lean_apply_2(v_zsmul_1992_, v_k_1988_, v___x_2011_);
v___x_2013_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1981_, v_ctx_1982_, v_p_1990_, v___x_2012_);
return v___x_2013_;
}
else
{
lean_object* v___x_2014_; lean_object* v___x_2015_; lean_object* v___x_2016_; lean_object* v___x_2017_; 
lean_dec(v_k_2005_);
v___x_2014_ = l_Lean_RArray_getImpl___redArg(v_ctx_1982_, v_x_2004_);
lean_dec(v_x_2004_);
lean_inc_ref(v_toSemiring_1987_);
v___x_2015_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1987_, v_ctx_1982_, v_m_2001_, v___x_2014_);
v___x_2016_ = lean_apply_2(v_zsmul_1992_, v_k_1988_, v___x_2015_);
v___x_2017_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1981_, v_ctx_1982_, v_p_1990_, v___x_2016_);
return v___x_2017_;
}
}
else
{
lean_object* v___x_2018_; lean_object* v___x_2019_; lean_object* v___x_2020_; lean_object* v___x_2021_; 
lean_dec(v_k_2005_);
lean_dec(v_x_2004_);
lean_inc(v_ofNat_2002_);
v___x_2018_ = lean_apply_1(v_ofNat_2002_, v___x_1993_);
lean_inc_ref(v_toSemiring_1987_);
v___x_2019_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1987_, v_ctx_1982_, v_m_2001_, v___x_2018_);
v___x_2020_ = lean_apply_2(v_zsmul_1992_, v_k_1988_, v___x_2019_);
v___x_2021_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1981_, v_ctx_1982_, v_p_1990_, v___x_2020_);
return v___x_2021_;
}
}
}
else
{
lean_dec(v_zsmul_1992_);
lean_dec(v_k_1988_);
if (lean_obj_tag(v_v_1989_) == 0)
{
lean_object* v_ofNat_2022_; lean_object* v___x_2023_; lean_object* v___x_2024_; 
v_ofNat_2022_ = lean_ctor_get(v_toSemiring_1987_, 3);
lean_inc(v_ofNat_2022_);
v___x_2023_ = lean_apply_1(v_ofNat_2022_, v___x_1993_);
v___x_2024_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1981_, v_ctx_1982_, v_p_1990_, v___x_2023_);
return v___x_2024_;
}
else
{
lean_object* v_p_2025_; lean_object* v_m_2026_; lean_object* v_ofNat_2027_; lean_object* v_npow_2028_; lean_object* v_x_2029_; lean_object* v_k_2030_; lean_object* v___x_2031_; uint8_t v___x_2032_; 
v_p_2025_ = lean_ctor_get(v_v_1989_, 0);
lean_inc_ref(v_p_2025_);
v_m_2026_ = lean_ctor_get(v_v_1989_, 1);
lean_inc(v_m_2026_);
lean_dec_ref_known(v_v_1989_, 2);
v_ofNat_2027_ = lean_ctor_get(v_toSemiring_1987_, 3);
v_npow_2028_ = lean_ctor_get(v_toSemiring_1987_, 5);
v_x_2029_ = lean_ctor_get(v_p_2025_, 0);
lean_inc(v_x_2029_);
v_k_2030_ = lean_ctor_get(v_p_2025_, 1);
lean_inc(v_k_2030_);
lean_dec_ref(v_p_2025_);
v___x_2031_ = lean_unsigned_to_nat(0u);
v___x_2032_ = lean_nat_dec_eq(v_k_2030_, v___x_2031_);
if (v___x_2032_ == 0)
{
uint8_t v___x_2033_; 
v___x_2033_ = lean_nat_dec_eq(v_k_2030_, v___x_1993_);
if (v___x_2033_ == 0)
{
lean_object* v___x_2034_; lean_object* v___x_2035_; lean_object* v___x_2036_; lean_object* v___x_2037_; 
v___x_2034_ = l_Lean_RArray_getImpl___redArg(v_ctx_1982_, v_x_2029_);
lean_dec(v_x_2029_);
lean_inc(v_npow_2028_);
v___x_2035_ = lean_apply_2(v_npow_2028_, v___x_2034_, v_k_2030_);
lean_inc_ref(v_toSemiring_1987_);
v___x_2036_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1987_, v_ctx_1982_, v_m_2026_, v___x_2035_);
v___x_2037_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1981_, v_ctx_1982_, v_p_1990_, v___x_2036_);
return v___x_2037_;
}
else
{
lean_object* v___x_2038_; lean_object* v___x_2039_; lean_object* v___x_2040_; 
lean_dec(v_k_2030_);
v___x_2038_ = l_Lean_RArray_getImpl___redArg(v_ctx_1982_, v_x_2029_);
lean_dec(v_x_2029_);
lean_inc_ref(v_toSemiring_1987_);
v___x_2039_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1987_, v_ctx_1982_, v_m_2026_, v___x_2038_);
v___x_2040_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1981_, v_ctx_1982_, v_p_1990_, v___x_2039_);
return v___x_2040_;
}
}
else
{
lean_object* v___x_2041_; lean_object* v___x_2042_; lean_object* v___x_2043_; 
lean_dec(v_k_2030_);
lean_dec(v_x_2029_);
lean_inc(v_ofNat_2027_);
v___x_2041_ = lean_apply_1(v_ofNat_2027_, v___x_1993_);
lean_inc_ref(v_toSemiring_1987_);
v___x_2042_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1987_, v_ctx_1982_, v_m_2026_, v___x_2041_);
v___x_2043_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1981_, v_ctx_1982_, v_p_1990_, v___x_2042_);
return v___x_2043_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote_x27___boxed(lean_object* v_00_u03b1_2044_, lean_object* v_inst_2045_, lean_object* v_ctx_2046_, lean_object* v_p_2047_){
_start:
{
lean_object* v_res_2048_; 
v_res_2048_ = l_Lean_Grind_CommRing_Poly_denote_x27(v_00_u03b1_2044_, v_inst_2045_, v_ctx_2046_, v_p_2047_);
lean_dec_ref(v_ctx_2046_);
return v_res_2048_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_ofMon(lean_object* v_m_2049_){
_start:
{
lean_object* v___x_2050_; lean_object* v___x_2051_; lean_object* v___x_2052_; 
v___x_2050_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___x_2051_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
v___x_2052_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2052_, 0, v___x_2050_);
lean_ctor_set(v___x_2052_, 1, v_m_2049_);
lean_ctor_set(v___x_2052_, 2, v___x_2051_);
return v___x_2052_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_ofVar(lean_object* v_x_2053_){
_start:
{
lean_object* v___x_2054_; lean_object* v___x_2055_; 
v___x_2054_ = l_Lean_Grind_CommRing_Mon_ofVar(v_x_2053_);
v___x_2055_ = l_Lean_Grind_CommRing_Poly_ofMon(v___x_2054_);
return v___x_2055_;
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Poly_isSorted(lean_object* v_x_2056_){
_start:
{
if (lean_obj_tag(v_x_2056_) == 0)
{
uint8_t v___x_2057_; 
v___x_2057_ = 1;
return v___x_2057_;
}
else
{
lean_object* v_p_2058_; 
v_p_2058_ = lean_ctor_get(v_x_2056_, 2);
if (lean_obj_tag(v_p_2058_) == 0)
{
uint8_t v___x_2059_; 
v___x_2059_ = 1;
return v___x_2059_;
}
else
{
lean_object* v_v_2060_; lean_object* v_v_2061_; uint8_t v___x_2062_; lean_object* v___x_2063_; lean_object* v___x_2064_; lean_object* v___x_2065_; uint8_t v___x_2066_; 
v_v_2060_ = lean_ctor_get(v_x_2056_, 1);
v_v_2061_ = lean_ctor_get(v_p_2058_, 1);
v___x_2062_ = l_Lean_Grind_CommRing_Mon_grevlex(v_v_2060_, v_v_2061_);
v___x_2063_ = lean_box(v___x_2062_);
v___x_2064_ = lean_obj_tag_nat(v___x_2063_);
lean_dec(v___x_2063_);
v___x_2065_ = lean_unsigned_to_nat(2u);
v___x_2066_ = lean_nat_dec_eq(v___x_2064_, v___x_2065_);
if (v___x_2066_ == 0)
{
return v___x_2066_;
}
else
{
v_x_2056_ = v_p_2058_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_isSorted___boxed(lean_object* v_x_2068_){
_start:
{
uint8_t v_res_2069_; lean_object* v_r_2070_; 
v_res_2069_ = l_Lean_Grind_CommRing_Poly_isSorted(v_x_2068_);
lean_dec_ref(v_x_2068_);
v_r_2070_ = lean_box(v_res_2069_);
return v_r_2070_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_addConst_go(lean_object* v_k_2071_, lean_object* v_a_2072_){
_start:
{
if (lean_obj_tag(v_a_2072_) == 0)
{
lean_object* v_k_2073_; lean_object* v___x_2075_; uint8_t v_isShared_2076_; uint8_t v_isSharedCheck_2081_; 
v_k_2073_ = lean_ctor_get(v_a_2072_, 0);
v_isSharedCheck_2081_ = !lean_is_exclusive(v_a_2072_);
if (v_isSharedCheck_2081_ == 0)
{
v___x_2075_ = v_a_2072_;
v_isShared_2076_ = v_isSharedCheck_2081_;
goto v_resetjp_2074_;
}
else
{
lean_inc(v_k_2073_);
lean_dec(v_a_2072_);
v___x_2075_ = lean_box(0);
v_isShared_2076_ = v_isSharedCheck_2081_;
goto v_resetjp_2074_;
}
v_resetjp_2074_:
{
lean_object* v___x_2077_; lean_object* v___x_2079_; 
v___x_2077_ = lean_int_add(v_k_2073_, v_k_2071_);
lean_dec(v_k_2073_);
if (v_isShared_2076_ == 0)
{
lean_ctor_set(v___x_2075_, 0, v___x_2077_);
v___x_2079_ = v___x_2075_;
goto v_reusejp_2078_;
}
else
{
lean_object* v_reuseFailAlloc_2080_; 
v_reuseFailAlloc_2080_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2080_, 0, v___x_2077_);
v___x_2079_ = v_reuseFailAlloc_2080_;
goto v_reusejp_2078_;
}
v_reusejp_2078_:
{
return v___x_2079_;
}
}
}
else
{
lean_object* v_k_2082_; lean_object* v_v_2083_; lean_object* v_p_2084_; lean_object* v___x_2086_; uint8_t v_isShared_2087_; uint8_t v_isSharedCheck_2092_; 
v_k_2082_ = lean_ctor_get(v_a_2072_, 0);
v_v_2083_ = lean_ctor_get(v_a_2072_, 1);
v_p_2084_ = lean_ctor_get(v_a_2072_, 2);
v_isSharedCheck_2092_ = !lean_is_exclusive(v_a_2072_);
if (v_isSharedCheck_2092_ == 0)
{
v___x_2086_ = v_a_2072_;
v_isShared_2087_ = v_isSharedCheck_2092_;
goto v_resetjp_2085_;
}
else
{
lean_inc(v_p_2084_);
lean_inc(v_v_2083_);
lean_inc(v_k_2082_);
lean_dec(v_a_2072_);
v___x_2086_ = lean_box(0);
v_isShared_2087_ = v_isSharedCheck_2092_;
goto v_resetjp_2085_;
}
v_resetjp_2085_:
{
lean_object* v___x_2088_; lean_object* v___x_2090_; 
v___x_2088_ = l_Lean_Grind_CommRing_Poly_addConst_go(v_k_2071_, v_p_2084_);
if (v_isShared_2087_ == 0)
{
lean_ctor_set(v___x_2086_, 2, v___x_2088_);
v___x_2090_ = v___x_2086_;
goto v_reusejp_2089_;
}
else
{
lean_object* v_reuseFailAlloc_2091_; 
v_reuseFailAlloc_2091_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2091_, 0, v_k_2082_);
lean_ctor_set(v_reuseFailAlloc_2091_, 1, v_v_2083_);
lean_ctor_set(v_reuseFailAlloc_2091_, 2, v___x_2088_);
v___x_2090_ = v_reuseFailAlloc_2091_;
goto v_reusejp_2089_;
}
v_reusejp_2089_:
{
return v___x_2090_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_addConst_go___boxed(lean_object* v_k_2093_, lean_object* v_a_2094_){
_start:
{
lean_object* v_res_2095_; 
v_res_2095_ = l_Lean_Grind_CommRing_Poly_addConst_go(v_k_2093_, v_a_2094_);
lean_dec(v_k_2093_);
return v_res_2095_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_addConst(lean_object* v_p_2096_, lean_object* v_k_2097_){
_start:
{
lean_object* v___x_2098_; uint8_t v___x_2099_; 
v___x_2098_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_2099_ = lean_int_dec_eq(v_k_2097_, v___x_2098_);
if (v___x_2099_ == 0)
{
lean_object* v___x_2100_; 
v___x_2100_ = l_Lean_Grind_CommRing_Poly_addConst_go(v_k_2097_, v_p_2096_);
return v___x_2100_;
}
else
{
return v_p_2096_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_addConst___boxed(lean_object* v_p_2101_, lean_object* v_k_2102_){
_start:
{
lean_object* v_res_2103_; 
v_res_2103_ = l_Lean_Grind_CommRing_Poly_addConst(v_p_2101_, v_k_2102_);
lean_dec(v_k_2102_);
return v_res_2103_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_denote_match__1_splitter___redArg(lean_object* v_p_2104_, lean_object* v_h__1_2105_, lean_object* v_h__2_2106_){
_start:
{
if (lean_obj_tag(v_p_2104_) == 0)
{
lean_object* v_k_2107_; lean_object* v___x_2108_; 
lean_dec(v_h__2_2106_);
v_k_2107_ = lean_ctor_get(v_p_2104_, 0);
lean_inc(v_k_2107_);
lean_dec_ref_known(v_p_2104_, 1);
v___x_2108_ = lean_apply_1(v_h__1_2105_, v_k_2107_);
return v___x_2108_;
}
else
{
lean_object* v_k_2109_; lean_object* v_v_2110_; lean_object* v_p_2111_; lean_object* v___x_2112_; 
lean_dec(v_h__1_2105_);
v_k_2109_ = lean_ctor_get(v_p_2104_, 0);
lean_inc(v_k_2109_);
v_v_2110_ = lean_ctor_get(v_p_2104_, 1);
lean_inc(v_v_2110_);
v_p_2111_ = lean_ctor_get(v_p_2104_, 2);
lean_inc_ref(v_p_2111_);
lean_dec_ref_known(v_p_2104_, 3);
v___x_2112_ = lean_apply_3(v_h__2_2106_, v_k_2109_, v_v_2110_, v_p_2111_);
return v___x_2112_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_denote_match__1_splitter(lean_object* v_motive_2113_, lean_object* v_p_2114_, lean_object* v_h__1_2115_, lean_object* v_h__2_2116_){
_start:
{
if (lean_obj_tag(v_p_2114_) == 0)
{
lean_object* v_k_2117_; lean_object* v___x_2118_; 
lean_dec(v_h__2_2116_);
v_k_2117_ = lean_ctor_get(v_p_2114_, 0);
lean_inc(v_k_2117_);
lean_dec_ref_known(v_p_2114_, 1);
v___x_2118_ = lean_apply_1(v_h__1_2115_, v_k_2117_);
return v___x_2118_;
}
else
{
lean_object* v_k_2119_; lean_object* v_v_2120_; lean_object* v_p_2121_; lean_object* v___x_2122_; 
lean_dec(v_h__1_2115_);
v_k_2119_ = lean_ctor_get(v_p_2114_, 0);
lean_inc(v_k_2119_);
v_v_2120_ = lean_ctor_get(v_p_2114_, 1);
lean_inc(v_v_2120_);
v_p_2121_ = lean_ctor_get(v_p_2114_, 2);
lean_inc_ref(v_p_2121_);
lean_dec_ref_known(v_p_2114_, 3);
v___x_2122_ = lean_apply_3(v_h__2_2116_, v_k_2119_, v_v_2120_, v_p_2121_);
return v___x_2122_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_insert_go(lean_object* v_k_2123_, lean_object* v_m_2124_, lean_object* v_a_2125_){
_start:
{
if (lean_obj_tag(v_a_2125_) == 0)
{
lean_object* v___x_2126_; 
v___x_2126_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2126_, 0, v_k_2123_);
lean_ctor_set(v___x_2126_, 1, v_m_2124_);
lean_ctor_set(v___x_2126_, 2, v_a_2125_);
return v___x_2126_;
}
else
{
lean_object* v_k_2127_; lean_object* v_v_2128_; lean_object* v_p_2129_; uint8_t v___x_2130_; 
v_k_2127_ = lean_ctor_get(v_a_2125_, 0);
v_v_2128_ = lean_ctor_get(v_a_2125_, 1);
v_p_2129_ = lean_ctor_get(v_a_2125_, 2);
v___x_2130_ = l_Lean_Grind_CommRing_Mon_grevlex(v_m_2124_, v_v_2128_);
switch(v___x_2130_)
{
case 0:
{
lean_object* v___x_2132_; uint8_t v_isShared_2133_; uint8_t v_isSharedCheck_2138_; 
lean_inc_ref(v_p_2129_);
lean_inc(v_v_2128_);
lean_inc(v_k_2127_);
v_isSharedCheck_2138_ = !lean_is_exclusive(v_a_2125_);
if (v_isSharedCheck_2138_ == 0)
{
lean_object* v_unused_2139_; lean_object* v_unused_2140_; lean_object* v_unused_2141_; 
v_unused_2139_ = lean_ctor_get(v_a_2125_, 2);
lean_dec(v_unused_2139_);
v_unused_2140_ = lean_ctor_get(v_a_2125_, 1);
lean_dec(v_unused_2140_);
v_unused_2141_ = lean_ctor_get(v_a_2125_, 0);
lean_dec(v_unused_2141_);
v___x_2132_ = v_a_2125_;
v_isShared_2133_ = v_isSharedCheck_2138_;
goto v_resetjp_2131_;
}
else
{
lean_dec(v_a_2125_);
v___x_2132_ = lean_box(0);
v_isShared_2133_ = v_isSharedCheck_2138_;
goto v_resetjp_2131_;
}
v_resetjp_2131_:
{
lean_object* v___x_2134_; lean_object* v___x_2136_; 
v___x_2134_ = l_Lean_Grind_CommRing_Poly_insert_go(v_k_2123_, v_m_2124_, v_p_2129_);
if (v_isShared_2133_ == 0)
{
lean_ctor_set(v___x_2132_, 2, v___x_2134_);
v___x_2136_ = v___x_2132_;
goto v_reusejp_2135_;
}
else
{
lean_object* v_reuseFailAlloc_2137_; 
v_reuseFailAlloc_2137_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2137_, 0, v_k_2127_);
lean_ctor_set(v_reuseFailAlloc_2137_, 1, v_v_2128_);
lean_ctor_set(v_reuseFailAlloc_2137_, 2, v___x_2134_);
v___x_2136_ = v_reuseFailAlloc_2137_;
goto v_reusejp_2135_;
}
v_reusejp_2135_:
{
return v___x_2136_;
}
}
}
case 1:
{
lean_object* v___x_2143_; uint8_t v_isShared_2144_; uint8_t v_isSharedCheck_2151_; 
lean_inc_ref(v_p_2129_);
lean_inc(v_k_2127_);
v_isSharedCheck_2151_ = !lean_is_exclusive(v_a_2125_);
if (v_isSharedCheck_2151_ == 0)
{
lean_object* v_unused_2152_; lean_object* v_unused_2153_; lean_object* v_unused_2154_; 
v_unused_2152_ = lean_ctor_get(v_a_2125_, 2);
lean_dec(v_unused_2152_);
v_unused_2153_ = lean_ctor_get(v_a_2125_, 1);
lean_dec(v_unused_2153_);
v_unused_2154_ = lean_ctor_get(v_a_2125_, 0);
lean_dec(v_unused_2154_);
v___x_2143_ = v_a_2125_;
v_isShared_2144_ = v_isSharedCheck_2151_;
goto v_resetjp_2142_;
}
else
{
lean_dec(v_a_2125_);
v___x_2143_ = lean_box(0);
v_isShared_2144_ = v_isSharedCheck_2151_;
goto v_resetjp_2142_;
}
v_resetjp_2142_:
{
lean_object* v_k_2145_; lean_object* v___x_2146_; uint8_t v___x_2147_; 
v_k_2145_ = lean_int_add(v_k_2123_, v_k_2127_);
lean_dec(v_k_2127_);
lean_dec(v_k_2123_);
v___x_2146_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_2147_ = lean_int_dec_eq(v_k_2145_, v___x_2146_);
if (v___x_2147_ == 0)
{
lean_object* v___x_2149_; 
if (v_isShared_2144_ == 0)
{
lean_ctor_set(v___x_2143_, 1, v_m_2124_);
lean_ctor_set(v___x_2143_, 0, v_k_2145_);
v___x_2149_ = v___x_2143_;
goto v_reusejp_2148_;
}
else
{
lean_object* v_reuseFailAlloc_2150_; 
v_reuseFailAlloc_2150_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2150_, 0, v_k_2145_);
lean_ctor_set(v_reuseFailAlloc_2150_, 1, v_m_2124_);
lean_ctor_set(v_reuseFailAlloc_2150_, 2, v_p_2129_);
v___x_2149_ = v_reuseFailAlloc_2150_;
goto v_reusejp_2148_;
}
v_reusejp_2148_:
{
return v___x_2149_;
}
}
else
{
lean_dec(v_k_2145_);
lean_del_object(v___x_2143_);
lean_dec(v_m_2124_);
return v_p_2129_;
}
}
}
default: 
{
lean_object* v___x_2155_; 
v___x_2155_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2155_, 0, v_k_2123_);
lean_ctor_set(v___x_2155_, 1, v_m_2124_);
lean_ctor_set(v___x_2155_, 2, v_a_2125_);
return v___x_2155_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_insert(lean_object* v_k_2156_, lean_object* v_m_2157_, lean_object* v_p_2158_){
_start:
{
lean_object* v___x_2159_; uint8_t v___x_2160_; 
v___x_2159_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_2160_ = lean_int_dec_eq(v_k_2156_, v___x_2159_);
if (v___x_2160_ == 0)
{
lean_object* v___x_2161_; uint8_t v___x_2162_; 
v___x_2161_ = lean_box(0);
v___x_2162_ = l_Lean_Grind_CommRing_instBEqMon_beq(v_m_2157_, v___x_2161_);
if (v___x_2162_ == 0)
{
lean_object* v___x_2163_; 
v___x_2163_ = l_Lean_Grind_CommRing_Poly_insert_go(v_k_2156_, v_m_2157_, v_p_2158_);
return v___x_2163_;
}
else
{
lean_object* v___x_2164_; 
lean_dec(v_m_2157_);
v___x_2164_ = l_Lean_Grind_CommRing_Poly_addConst(v_p_2158_, v_k_2156_);
lean_dec(v_k_2156_);
return v___x_2164_;
}
}
else
{
lean_dec(v_m_2157_);
lean_dec(v_k_2156_);
return v_p_2158_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_concat(lean_object* v_p_u2081_2165_, lean_object* v_p_u2082_2166_){
_start:
{
if (lean_obj_tag(v_p_u2081_2165_) == 0)
{
lean_object* v_k_2167_; lean_object* v___x_2168_; 
v_k_2167_ = lean_ctor_get(v_p_u2081_2165_, 0);
lean_inc(v_k_2167_);
lean_dec_ref_known(v_p_u2081_2165_, 1);
v___x_2168_ = l_Lean_Grind_CommRing_Poly_addConst(v_p_u2082_2166_, v_k_2167_);
lean_dec(v_k_2167_);
return v___x_2168_;
}
else
{
lean_object* v_k_2169_; lean_object* v_v_2170_; lean_object* v_p_2171_; lean_object* v___x_2173_; uint8_t v_isShared_2174_; uint8_t v_isSharedCheck_2179_; 
v_k_2169_ = lean_ctor_get(v_p_u2081_2165_, 0);
v_v_2170_ = lean_ctor_get(v_p_u2081_2165_, 1);
v_p_2171_ = lean_ctor_get(v_p_u2081_2165_, 2);
v_isSharedCheck_2179_ = !lean_is_exclusive(v_p_u2081_2165_);
if (v_isSharedCheck_2179_ == 0)
{
v___x_2173_ = v_p_u2081_2165_;
v_isShared_2174_ = v_isSharedCheck_2179_;
goto v_resetjp_2172_;
}
else
{
lean_inc(v_p_2171_);
lean_inc(v_v_2170_);
lean_inc(v_k_2169_);
lean_dec(v_p_u2081_2165_);
v___x_2173_ = lean_box(0);
v_isShared_2174_ = v_isSharedCheck_2179_;
goto v_resetjp_2172_;
}
v_resetjp_2172_:
{
lean_object* v___x_2175_; lean_object* v___x_2177_; 
v___x_2175_ = l_Lean_Grind_CommRing_Poly_concat(v_p_2171_, v_p_u2082_2166_);
if (v_isShared_2174_ == 0)
{
lean_ctor_set(v___x_2173_, 2, v___x_2175_);
v___x_2177_ = v___x_2173_;
goto v_reusejp_2176_;
}
else
{
lean_object* v_reuseFailAlloc_2178_; 
v_reuseFailAlloc_2178_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2178_, 0, v_k_2169_);
lean_ctor_set(v_reuseFailAlloc_2178_, 1, v_v_2170_);
lean_ctor_set(v_reuseFailAlloc_2178_, 2, v___x_2175_);
v___x_2177_ = v_reuseFailAlloc_2178_;
goto v_reusejp_2176_;
}
v_reusejp_2176_:
{
return v___x_2177_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulConst_go(lean_object* v_k_2180_, lean_object* v_a_2181_){
_start:
{
if (lean_obj_tag(v_a_2181_) == 0)
{
lean_object* v_k_2182_; lean_object* v___x_2184_; uint8_t v_isShared_2185_; uint8_t v_isSharedCheck_2190_; 
v_k_2182_ = lean_ctor_get(v_a_2181_, 0);
v_isSharedCheck_2190_ = !lean_is_exclusive(v_a_2181_);
if (v_isSharedCheck_2190_ == 0)
{
v___x_2184_ = v_a_2181_;
v_isShared_2185_ = v_isSharedCheck_2190_;
goto v_resetjp_2183_;
}
else
{
lean_inc(v_k_2182_);
lean_dec(v_a_2181_);
v___x_2184_ = lean_box(0);
v_isShared_2185_ = v_isSharedCheck_2190_;
goto v_resetjp_2183_;
}
v_resetjp_2183_:
{
lean_object* v___x_2186_; lean_object* v___x_2188_; 
v___x_2186_ = lean_int_mul(v_k_2180_, v_k_2182_);
lean_dec(v_k_2182_);
if (v_isShared_2185_ == 0)
{
lean_ctor_set(v___x_2184_, 0, v___x_2186_);
v___x_2188_ = v___x_2184_;
goto v_reusejp_2187_;
}
else
{
lean_object* v_reuseFailAlloc_2189_; 
v_reuseFailAlloc_2189_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2189_, 0, v___x_2186_);
v___x_2188_ = v_reuseFailAlloc_2189_;
goto v_reusejp_2187_;
}
v_reusejp_2187_:
{
return v___x_2188_;
}
}
}
else
{
lean_object* v_k_2191_; lean_object* v_v_2192_; lean_object* v_p_2193_; lean_object* v___x_2195_; uint8_t v_isShared_2196_; uint8_t v_isSharedCheck_2202_; 
v_k_2191_ = lean_ctor_get(v_a_2181_, 0);
v_v_2192_ = lean_ctor_get(v_a_2181_, 1);
v_p_2193_ = lean_ctor_get(v_a_2181_, 2);
v_isSharedCheck_2202_ = !lean_is_exclusive(v_a_2181_);
if (v_isSharedCheck_2202_ == 0)
{
v___x_2195_ = v_a_2181_;
v_isShared_2196_ = v_isSharedCheck_2202_;
goto v_resetjp_2194_;
}
else
{
lean_inc(v_p_2193_);
lean_inc(v_v_2192_);
lean_inc(v_k_2191_);
lean_dec(v_a_2181_);
v___x_2195_ = lean_box(0);
v_isShared_2196_ = v_isSharedCheck_2202_;
goto v_resetjp_2194_;
}
v_resetjp_2194_:
{
lean_object* v___x_2197_; lean_object* v___x_2198_; lean_object* v___x_2200_; 
v___x_2197_ = lean_int_mul(v_k_2180_, v_k_2191_);
lean_dec(v_k_2191_);
v___x_2198_ = l_Lean_Grind_CommRing_Poly_mulConst_go(v_k_2180_, v_p_2193_);
if (v_isShared_2196_ == 0)
{
lean_ctor_set(v___x_2195_, 2, v___x_2198_);
lean_ctor_set(v___x_2195_, 0, v___x_2197_);
v___x_2200_ = v___x_2195_;
goto v_reusejp_2199_;
}
else
{
lean_object* v_reuseFailAlloc_2201_; 
v_reuseFailAlloc_2201_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2201_, 0, v___x_2197_);
lean_ctor_set(v_reuseFailAlloc_2201_, 1, v_v_2192_);
lean_ctor_set(v_reuseFailAlloc_2201_, 2, v___x_2198_);
v___x_2200_ = v_reuseFailAlloc_2201_;
goto v_reusejp_2199_;
}
v_reusejp_2199_:
{
return v___x_2200_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulConst_go___boxed(lean_object* v_k_2203_, lean_object* v_a_2204_){
_start:
{
lean_object* v_res_2205_; 
v_res_2205_ = l_Lean_Grind_CommRing_Poly_mulConst_go(v_k_2203_, v_a_2204_);
lean_dec(v_k_2203_);
return v_res_2205_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulConst(lean_object* v_k_2206_, lean_object* v_p_2207_){
_start:
{
lean_object* v___x_2208_; uint8_t v___x_2209_; 
v___x_2208_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_2209_ = lean_int_dec_eq(v_k_2206_, v___x_2208_);
if (v___x_2209_ == 0)
{
lean_object* v___x_2210_; uint8_t v___x_2211_; 
v___x_2210_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___x_2211_ = lean_int_dec_eq(v_k_2206_, v___x_2210_);
if (v___x_2211_ == 0)
{
lean_object* v___x_2212_; 
v___x_2212_ = l_Lean_Grind_CommRing_Poly_mulConst_go(v_k_2206_, v_p_2207_);
return v___x_2212_;
}
else
{
return v_p_2207_;
}
}
else
{
lean_object* v___x_2213_; 
lean_dec_ref(v_p_2207_);
v___x_2213_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
return v___x_2213_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulConst___boxed(lean_object* v_k_2214_, lean_object* v_p_2215_){
_start:
{
lean_object* v_res_2216_; 
v_res_2216_ = l_Lean_Grind_CommRing_Poly_mulConst(v_k_2214_, v_p_2215_);
lean_dec(v_k_2214_);
return v_res_2216_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMon_go(lean_object* v_k_2217_, lean_object* v_m_2218_, lean_object* v_a_2219_){
_start:
{
if (lean_obj_tag(v_a_2219_) == 0)
{
lean_object* v_k_2220_; lean_object* v___x_2221_; uint8_t v___x_2222_; 
v_k_2220_ = lean_ctor_get(v_a_2219_, 0);
lean_inc(v_k_2220_);
lean_dec_ref_known(v_a_2219_, 1);
v___x_2221_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_2222_ = lean_int_dec_eq(v_k_2220_, v___x_2221_);
if (v___x_2222_ == 0)
{
lean_object* v___x_2223_; lean_object* v___x_2224_; lean_object* v___x_2225_; 
v___x_2223_ = lean_int_mul(v_k_2217_, v_k_2220_);
lean_dec(v_k_2220_);
v___x_2224_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
v___x_2225_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2225_, 0, v___x_2223_);
lean_ctor_set(v___x_2225_, 1, v_m_2218_);
lean_ctor_set(v___x_2225_, 2, v___x_2224_);
return v___x_2225_;
}
else
{
lean_object* v___x_2226_; 
lean_dec(v_k_2220_);
lean_dec(v_m_2218_);
v___x_2226_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
return v___x_2226_;
}
}
else
{
lean_object* v_k_2227_; lean_object* v_v_2228_; lean_object* v_p_2229_; lean_object* v___x_2231_; uint8_t v_isShared_2232_; uint8_t v_isSharedCheck_2239_; 
v_k_2227_ = lean_ctor_get(v_a_2219_, 0);
v_v_2228_ = lean_ctor_get(v_a_2219_, 1);
v_p_2229_ = lean_ctor_get(v_a_2219_, 2);
v_isSharedCheck_2239_ = !lean_is_exclusive(v_a_2219_);
if (v_isSharedCheck_2239_ == 0)
{
v___x_2231_ = v_a_2219_;
v_isShared_2232_ = v_isSharedCheck_2239_;
goto v_resetjp_2230_;
}
else
{
lean_inc(v_p_2229_);
lean_inc(v_v_2228_);
lean_inc(v_k_2227_);
lean_dec(v_a_2219_);
v___x_2231_ = lean_box(0);
v_isShared_2232_ = v_isSharedCheck_2239_;
goto v_resetjp_2230_;
}
v_resetjp_2230_:
{
lean_object* v___x_2233_; lean_object* v___x_2234_; lean_object* v___x_2235_; lean_object* v___x_2237_; 
v___x_2233_ = lean_int_mul(v_k_2217_, v_k_2227_);
lean_dec(v_k_2227_);
lean_inc(v_m_2218_);
v___x_2234_ = l_Lean_Grind_CommRing_Mon_mul(v_m_2218_, v_v_2228_);
v___x_2235_ = l_Lean_Grind_CommRing_Poly_mulMon_go(v_k_2217_, v_m_2218_, v_p_2229_);
if (v_isShared_2232_ == 0)
{
lean_ctor_set(v___x_2231_, 2, v___x_2235_);
lean_ctor_set(v___x_2231_, 1, v___x_2234_);
lean_ctor_set(v___x_2231_, 0, v___x_2233_);
v___x_2237_ = v___x_2231_;
goto v_reusejp_2236_;
}
else
{
lean_object* v_reuseFailAlloc_2238_; 
v_reuseFailAlloc_2238_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2238_, 0, v___x_2233_);
lean_ctor_set(v_reuseFailAlloc_2238_, 1, v___x_2234_);
lean_ctor_set(v_reuseFailAlloc_2238_, 2, v___x_2235_);
v___x_2237_ = v_reuseFailAlloc_2238_;
goto v_reusejp_2236_;
}
v_reusejp_2236_:
{
return v___x_2237_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMon_go___boxed(lean_object* v_k_2240_, lean_object* v_m_2241_, lean_object* v_a_2242_){
_start:
{
lean_object* v_res_2243_; 
v_res_2243_ = l_Lean_Grind_CommRing_Poly_mulMon_go(v_k_2240_, v_m_2241_, v_a_2242_);
lean_dec(v_k_2240_);
return v_res_2243_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMon(lean_object* v_k_2244_, lean_object* v_m_2245_, lean_object* v_p_2246_){
_start:
{
lean_object* v___x_2247_; uint8_t v___x_2248_; 
v___x_2247_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_2248_ = lean_int_dec_eq(v_k_2244_, v___x_2247_);
if (v___x_2248_ == 0)
{
lean_object* v___x_2249_; uint8_t v___x_2250_; 
v___x_2249_ = lean_box(0);
v___x_2250_ = l_Lean_Grind_CommRing_instBEqMon_beq(v_m_2245_, v___x_2249_);
if (v___x_2250_ == 0)
{
lean_object* v___x_2251_; 
v___x_2251_ = l_Lean_Grind_CommRing_Poly_mulMon_go(v_k_2244_, v_m_2245_, v_p_2246_);
return v___x_2251_;
}
else
{
lean_object* v___x_2252_; 
lean_dec(v_m_2245_);
v___x_2252_ = l_Lean_Grind_CommRing_Poly_mulConst(v_k_2244_, v_p_2246_);
return v___x_2252_;
}
}
else
{
lean_object* v___x_2253_; 
lean_dec_ref(v_p_2246_);
lean_dec(v_m_2245_);
v___x_2253_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
return v___x_2253_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMon___boxed(lean_object* v_k_2254_, lean_object* v_m_2255_, lean_object* v_p_2256_){
_start:
{
lean_object* v_res_2257_; 
v_res_2257_ = l_Lean_Grind_CommRing_Poly_mulMon(v_k_2254_, v_m_2255_, v_p_2256_);
lean_dec(v_k_2254_);
return v_res_2257_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMon__nc_go(lean_object* v_k_2258_, lean_object* v_m_2259_, lean_object* v_p_2260_, lean_object* v_acc_2261_){
_start:
{
if (lean_obj_tag(v_p_2260_) == 0)
{
lean_object* v_k_2262_; lean_object* v___x_2263_; lean_object* v___x_2264_; 
v_k_2262_ = lean_ctor_get(v_p_2260_, 0);
lean_inc(v_k_2262_);
lean_dec_ref_known(v_p_2260_, 1);
v___x_2263_ = lean_int_mul(v_k_2258_, v_k_2262_);
lean_dec(v_k_2262_);
v___x_2264_ = l_Lean_Grind_CommRing_Poly_insert(v___x_2263_, v_m_2259_, v_acc_2261_);
return v___x_2264_;
}
else
{
lean_object* v_k_2265_; lean_object* v_v_2266_; lean_object* v_p_2267_; lean_object* v___x_2268_; lean_object* v___x_2269_; lean_object* v___x_2270_; 
v_k_2265_ = lean_ctor_get(v_p_2260_, 0);
lean_inc(v_k_2265_);
v_v_2266_ = lean_ctor_get(v_p_2260_, 1);
lean_inc(v_v_2266_);
v_p_2267_ = lean_ctor_get(v_p_2260_, 2);
lean_inc_ref(v_p_2267_);
lean_dec_ref_known(v_p_2260_, 3);
v___x_2268_ = lean_int_mul(v_k_2258_, v_k_2265_);
lean_dec(v_k_2265_);
lean_inc(v_m_2259_);
v___x_2269_ = l_Lean_Grind_CommRing_Mon_mul__nc(v_m_2259_, v_v_2266_);
v___x_2270_ = l_Lean_Grind_CommRing_Poly_insert(v___x_2268_, v___x_2269_, v_acc_2261_);
v_p_2260_ = v_p_2267_;
v_acc_2261_ = v___x_2270_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMon__nc_go___boxed(lean_object* v_k_2272_, lean_object* v_m_2273_, lean_object* v_p_2274_, lean_object* v_acc_2275_){
_start:
{
lean_object* v_res_2276_; 
v_res_2276_ = l_Lean_Grind_CommRing_Poly_mulMon__nc_go(v_k_2272_, v_m_2273_, v_p_2274_, v_acc_2275_);
lean_dec(v_k_2272_);
return v_res_2276_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMon__nc(lean_object* v_k_2277_, lean_object* v_m_2278_, lean_object* v_p_2279_){
_start:
{
lean_object* v___x_2280_; uint8_t v___x_2281_; 
v___x_2280_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_2281_ = lean_int_dec_eq(v_k_2277_, v___x_2280_);
if (v___x_2281_ == 0)
{
lean_object* v___x_2282_; uint8_t v___x_2283_; 
v___x_2282_ = lean_box(0);
v___x_2283_ = l_Lean_Grind_CommRing_instBEqMon_beq(v_m_2278_, v___x_2282_);
if (v___x_2283_ == 0)
{
lean_object* v___x_2284_; lean_object* v___x_2285_; 
v___x_2284_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
v___x_2285_ = l_Lean_Grind_CommRing_Poly_mulMon__nc_go(v_k_2277_, v_m_2278_, v_p_2279_, v___x_2284_);
return v___x_2285_;
}
else
{
lean_object* v___x_2286_; 
lean_dec(v_m_2278_);
v___x_2286_ = l_Lean_Grind_CommRing_Poly_mulConst(v_k_2277_, v_p_2279_);
return v___x_2286_;
}
}
else
{
lean_object* v___x_2287_; 
lean_dec_ref(v_p_2279_);
lean_dec(v_m_2278_);
v___x_2287_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
return v___x_2287_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMon__nc___boxed(lean_object* v_k_2288_, lean_object* v_m_2289_, lean_object* v_p_2290_){
_start:
{
lean_object* v_res_2291_; 
v_res_2291_ = l_Lean_Grind_CommRing_Poly_mulMon__nc(v_k_2288_, v_m_2289_, v_p_2290_);
lean_dec(v_k_2288_);
return v_res_2291_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_length(lean_object* v_x_2292_){
_start:
{
if (lean_obj_tag(v_x_2292_) == 0)
{
lean_object* v___x_2293_; 
v___x_2293_ = lean_unsigned_to_nat(0u);
return v___x_2293_;
}
else
{
lean_object* v_p_2294_; lean_object* v___x_2295_; lean_object* v___x_2296_; lean_object* v___x_2297_; 
v_p_2294_ = lean_ctor_get(v_x_2292_, 2);
v___x_2295_ = lean_unsigned_to_nat(1u);
v___x_2296_ = l_Lean_Grind_CommRing_Poly_length(v_p_2294_);
v___x_2297_ = lean_nat_add(v___x_2295_, v___x_2296_);
lean_dec(v___x_2296_);
return v___x_2297_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_length___boxed(lean_object* v_x_2298_){
_start:
{
lean_object* v_res_2299_; 
v_res_2299_ = l_Lean_Grind_CommRing_Poly_length(v_x_2298_);
lean_dec_ref(v_x_2298_);
return v_res_2299_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_combine_go(lean_object* v_fuel_2300_, lean_object* v_p_u2081_2301_, lean_object* v_p_u2082_2302_){
_start:
{
lean_object* v_zero_2303_; uint8_t v_isZero_2304_; 
v_zero_2303_ = lean_unsigned_to_nat(0u);
v_isZero_2304_ = lean_nat_dec_eq(v_fuel_2300_, v_zero_2303_);
if (v_isZero_2304_ == 1)
{
lean_object* v___x_2305_; 
lean_dec(v_fuel_2300_);
v___x_2305_ = l_Lean_Grind_CommRing_Poly_concat(v_p_u2081_2301_, v_p_u2082_2302_);
return v___x_2305_;
}
else
{
if (lean_obj_tag(v_p_u2081_2301_) == 0)
{
lean_dec(v_fuel_2300_);
if (lean_obj_tag(v_p_u2082_2302_) == 0)
{
lean_object* v_k_2306_; lean_object* v_k_2307_; lean_object* v___x_2309_; uint8_t v_isShared_2310_; uint8_t v_isSharedCheck_2315_; 
v_k_2306_ = lean_ctor_get(v_p_u2081_2301_, 0);
lean_inc(v_k_2306_);
lean_dec_ref_known(v_p_u2081_2301_, 1);
v_k_2307_ = lean_ctor_get(v_p_u2082_2302_, 0);
v_isSharedCheck_2315_ = !lean_is_exclusive(v_p_u2082_2302_);
if (v_isSharedCheck_2315_ == 0)
{
v___x_2309_ = v_p_u2082_2302_;
v_isShared_2310_ = v_isSharedCheck_2315_;
goto v_resetjp_2308_;
}
else
{
lean_inc(v_k_2307_);
lean_dec(v_p_u2082_2302_);
v___x_2309_ = lean_box(0);
v_isShared_2310_ = v_isSharedCheck_2315_;
goto v_resetjp_2308_;
}
v_resetjp_2308_:
{
lean_object* v___x_2311_; lean_object* v___x_2313_; 
v___x_2311_ = lean_int_add(v_k_2306_, v_k_2307_);
lean_dec(v_k_2307_);
lean_dec(v_k_2306_);
if (v_isShared_2310_ == 0)
{
lean_ctor_set(v___x_2309_, 0, v___x_2311_);
v___x_2313_ = v___x_2309_;
goto v_reusejp_2312_;
}
else
{
lean_object* v_reuseFailAlloc_2314_; 
v_reuseFailAlloc_2314_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2314_, 0, v___x_2311_);
v___x_2313_ = v_reuseFailAlloc_2314_;
goto v_reusejp_2312_;
}
v_reusejp_2312_:
{
return v___x_2313_;
}
}
}
else
{
lean_object* v_k_2316_; lean_object* v___x_2317_; 
v_k_2316_ = lean_ctor_get(v_p_u2081_2301_, 0);
lean_inc(v_k_2316_);
lean_dec_ref_known(v_p_u2081_2301_, 1);
v___x_2317_ = l_Lean_Grind_CommRing_Poly_addConst(v_p_u2082_2302_, v_k_2316_);
lean_dec(v_k_2316_);
return v___x_2317_;
}
}
else
{
if (lean_obj_tag(v_p_u2082_2302_) == 0)
{
lean_object* v_k_2318_; lean_object* v___x_2319_; 
lean_dec(v_fuel_2300_);
v_k_2318_ = lean_ctor_get(v_p_u2082_2302_, 0);
lean_inc(v_k_2318_);
lean_dec_ref_known(v_p_u2082_2302_, 1);
v___x_2319_ = l_Lean_Grind_CommRing_Poly_addConst(v_p_u2081_2301_, v_k_2318_);
lean_dec(v_k_2318_);
return v___x_2319_;
}
else
{
lean_object* v_k_2320_; lean_object* v_v_2321_; lean_object* v_p_2322_; lean_object* v_k_2323_; lean_object* v_v_2324_; lean_object* v_p_2325_; lean_object* v_one_2326_; lean_object* v_n_2327_; uint8_t v___x_2328_; 
v_k_2320_ = lean_ctor_get(v_p_u2081_2301_, 0);
v_v_2321_ = lean_ctor_get(v_p_u2081_2301_, 1);
v_p_2322_ = lean_ctor_get(v_p_u2081_2301_, 2);
v_k_2323_ = lean_ctor_get(v_p_u2082_2302_, 0);
v_v_2324_ = lean_ctor_get(v_p_u2082_2302_, 1);
v_p_2325_ = lean_ctor_get(v_p_u2082_2302_, 2);
v_one_2326_ = lean_unsigned_to_nat(1u);
v_n_2327_ = lean_nat_sub(v_fuel_2300_, v_one_2326_);
lean_dec(v_fuel_2300_);
v___x_2328_ = l_Lean_Grind_CommRing_Mon_grevlex(v_v_2321_, v_v_2324_);
switch(v___x_2328_)
{
case 0:
{
lean_object* v___x_2330_; uint8_t v_isShared_2331_; uint8_t v_isSharedCheck_2336_; 
lean_inc_ref(v_p_2325_);
lean_inc(v_v_2324_);
lean_inc(v_k_2323_);
v_isSharedCheck_2336_ = !lean_is_exclusive(v_p_u2082_2302_);
if (v_isSharedCheck_2336_ == 0)
{
lean_object* v_unused_2337_; lean_object* v_unused_2338_; lean_object* v_unused_2339_; 
v_unused_2337_ = lean_ctor_get(v_p_u2082_2302_, 2);
lean_dec(v_unused_2337_);
v_unused_2338_ = lean_ctor_get(v_p_u2082_2302_, 1);
lean_dec(v_unused_2338_);
v_unused_2339_ = lean_ctor_get(v_p_u2082_2302_, 0);
lean_dec(v_unused_2339_);
v___x_2330_ = v_p_u2082_2302_;
v_isShared_2331_ = v_isSharedCheck_2336_;
goto v_resetjp_2329_;
}
else
{
lean_dec(v_p_u2082_2302_);
v___x_2330_ = lean_box(0);
v_isShared_2331_ = v_isSharedCheck_2336_;
goto v_resetjp_2329_;
}
v_resetjp_2329_:
{
lean_object* v___x_2332_; lean_object* v___x_2334_; 
v___x_2332_ = l_Lean_Grind_CommRing_Poly_combine_go(v_n_2327_, v_p_u2081_2301_, v_p_2325_);
if (v_isShared_2331_ == 0)
{
lean_ctor_set(v___x_2330_, 2, v___x_2332_);
v___x_2334_ = v___x_2330_;
goto v_reusejp_2333_;
}
else
{
lean_object* v_reuseFailAlloc_2335_; 
v_reuseFailAlloc_2335_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2335_, 0, v_k_2323_);
lean_ctor_set(v_reuseFailAlloc_2335_, 1, v_v_2324_);
lean_ctor_set(v_reuseFailAlloc_2335_, 2, v___x_2332_);
v___x_2334_ = v_reuseFailAlloc_2335_;
goto v_reusejp_2333_;
}
v_reusejp_2333_:
{
return v___x_2334_;
}
}
}
case 1:
{
lean_object* v___x_2341_; uint8_t v_isShared_2342_; uint8_t v_isSharedCheck_2351_; 
lean_inc_ref(v_p_2325_);
lean_inc(v_k_2323_);
lean_inc_ref(v_p_2322_);
lean_inc(v_v_2321_);
lean_inc(v_k_2320_);
lean_dec_ref_known(v_p_u2081_2301_, 3);
v_isSharedCheck_2351_ = !lean_is_exclusive(v_p_u2082_2302_);
if (v_isSharedCheck_2351_ == 0)
{
lean_object* v_unused_2352_; lean_object* v_unused_2353_; lean_object* v_unused_2354_; 
v_unused_2352_ = lean_ctor_get(v_p_u2082_2302_, 2);
lean_dec(v_unused_2352_);
v_unused_2353_ = lean_ctor_get(v_p_u2082_2302_, 1);
lean_dec(v_unused_2353_);
v_unused_2354_ = lean_ctor_get(v_p_u2082_2302_, 0);
lean_dec(v_unused_2354_);
v___x_2341_ = v_p_u2082_2302_;
v_isShared_2342_ = v_isSharedCheck_2351_;
goto v_resetjp_2340_;
}
else
{
lean_dec(v_p_u2082_2302_);
v___x_2341_ = lean_box(0);
v_isShared_2342_ = v_isSharedCheck_2351_;
goto v_resetjp_2340_;
}
v_resetjp_2340_:
{
lean_object* v_k_2343_; lean_object* v___x_2344_; uint8_t v___x_2345_; 
v_k_2343_ = lean_int_add(v_k_2320_, v_k_2323_);
lean_dec(v_k_2323_);
lean_dec(v_k_2320_);
v___x_2344_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_2345_ = lean_int_dec_eq(v_k_2343_, v___x_2344_);
if (v___x_2345_ == 0)
{
lean_object* v___x_2346_; lean_object* v___x_2348_; 
v___x_2346_ = l_Lean_Grind_CommRing_Poly_combine_go(v_n_2327_, v_p_2322_, v_p_2325_);
if (v_isShared_2342_ == 0)
{
lean_ctor_set(v___x_2341_, 2, v___x_2346_);
lean_ctor_set(v___x_2341_, 1, v_v_2321_);
lean_ctor_set(v___x_2341_, 0, v_k_2343_);
v___x_2348_ = v___x_2341_;
goto v_reusejp_2347_;
}
else
{
lean_object* v_reuseFailAlloc_2349_; 
v_reuseFailAlloc_2349_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2349_, 0, v_k_2343_);
lean_ctor_set(v_reuseFailAlloc_2349_, 1, v_v_2321_);
lean_ctor_set(v_reuseFailAlloc_2349_, 2, v___x_2346_);
v___x_2348_ = v_reuseFailAlloc_2349_;
goto v_reusejp_2347_;
}
v_reusejp_2347_:
{
return v___x_2348_;
}
}
else
{
lean_dec(v_k_2343_);
lean_del_object(v___x_2341_);
lean_dec(v_v_2321_);
v_fuel_2300_ = v_n_2327_;
v_p_u2081_2301_ = v_p_2322_;
v_p_u2082_2302_ = v_p_2325_;
goto _start;
}
}
}
default: 
{
lean_object* v___x_2356_; uint8_t v_isShared_2357_; uint8_t v_isSharedCheck_2362_; 
lean_inc_ref(v_p_2322_);
lean_inc(v_v_2321_);
lean_inc(v_k_2320_);
v_isSharedCheck_2362_ = !lean_is_exclusive(v_p_u2081_2301_);
if (v_isSharedCheck_2362_ == 0)
{
lean_object* v_unused_2363_; lean_object* v_unused_2364_; lean_object* v_unused_2365_; 
v_unused_2363_ = lean_ctor_get(v_p_u2081_2301_, 2);
lean_dec(v_unused_2363_);
v_unused_2364_ = lean_ctor_get(v_p_u2081_2301_, 1);
lean_dec(v_unused_2364_);
v_unused_2365_ = lean_ctor_get(v_p_u2081_2301_, 0);
lean_dec(v_unused_2365_);
v___x_2356_ = v_p_u2081_2301_;
v_isShared_2357_ = v_isSharedCheck_2362_;
goto v_resetjp_2355_;
}
else
{
lean_dec(v_p_u2081_2301_);
v___x_2356_ = lean_box(0);
v_isShared_2357_ = v_isSharedCheck_2362_;
goto v_resetjp_2355_;
}
v_resetjp_2355_:
{
lean_object* v___x_2358_; lean_object* v___x_2360_; 
v___x_2358_ = l_Lean_Grind_CommRing_Poly_combine_go(v_n_2327_, v_p_2322_, v_p_u2082_2302_);
if (v_isShared_2357_ == 0)
{
lean_ctor_set(v___x_2356_, 2, v___x_2358_);
v___x_2360_ = v___x_2356_;
goto v_reusejp_2359_;
}
else
{
lean_object* v_reuseFailAlloc_2361_; 
v_reuseFailAlloc_2361_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2361_, 0, v_k_2320_);
lean_ctor_set(v_reuseFailAlloc_2361_, 1, v_v_2321_);
lean_ctor_set(v_reuseFailAlloc_2361_, 2, v___x_2358_);
v___x_2360_ = v_reuseFailAlloc_2361_;
goto v_reusejp_2359_;
}
v_reusejp_2359_:
{
return v___x_2360_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_combine(lean_object* v_p_u2081_2366_, lean_object* v_p_u2082_2367_){
_start:
{
lean_object* v___x_2368_; lean_object* v___x_2369_; lean_object* v___x_2370_; lean_object* v___x_2371_; lean_object* v___x_2372_; lean_object* v___x_2373_; 
v___x_2368_ = l_Lean_Grind_CommRing_Poly_length(v_p_u2081_2366_);
v___x_2369_ = l_Lean_Grind_CommRing_Poly_length(v_p_u2082_2367_);
v___x_2370_ = lean_nat_add(v___x_2368_, v___x_2369_);
lean_dec(v___x_2369_);
lean_dec(v___x_2368_);
v___x_2371_ = lean_unsigned_to_nat(1u);
v___x_2372_ = lean_nat_add(v___x_2370_, v___x_2371_);
lean_dec(v___x_2370_);
v___x_2373_ = l_Lean_Grind_CommRing_Poly_combine_go(v___x_2372_, v_p_u2081_2366_, v_p_u2082_2367_);
return v___x_2373_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_combine_go_match__1_splitter___redArg(lean_object* v_p_u2081_2374_, lean_object* v_p_u2082_2375_, lean_object* v_h__1_2376_, lean_object* v_h__2_2377_, lean_object* v_h__3_2378_, lean_object* v_h__4_2379_){
_start:
{
if (lean_obj_tag(v_p_u2081_2374_) == 0)
{
lean_dec(v_h__4_2379_);
lean_dec(v_h__3_2378_);
if (lean_obj_tag(v_p_u2082_2375_) == 0)
{
lean_object* v_k_2380_; lean_object* v_k_2381_; lean_object* v___x_2382_; 
lean_dec(v_h__2_2377_);
v_k_2380_ = lean_ctor_get(v_p_u2081_2374_, 0);
lean_inc(v_k_2380_);
lean_dec_ref_known(v_p_u2081_2374_, 1);
v_k_2381_ = lean_ctor_get(v_p_u2082_2375_, 0);
lean_inc(v_k_2381_);
lean_dec_ref_known(v_p_u2082_2375_, 1);
v___x_2382_ = lean_apply_2(v_h__1_2376_, v_k_2380_, v_k_2381_);
return v___x_2382_;
}
else
{
lean_object* v_k_2383_; lean_object* v_k_2384_; lean_object* v_v_2385_; lean_object* v_p_2386_; lean_object* v___x_2387_; 
lean_dec(v_h__1_2376_);
v_k_2383_ = lean_ctor_get(v_p_u2081_2374_, 0);
lean_inc(v_k_2383_);
lean_dec_ref_known(v_p_u2081_2374_, 1);
v_k_2384_ = lean_ctor_get(v_p_u2082_2375_, 0);
lean_inc(v_k_2384_);
v_v_2385_ = lean_ctor_get(v_p_u2082_2375_, 1);
lean_inc(v_v_2385_);
v_p_2386_ = lean_ctor_get(v_p_u2082_2375_, 2);
lean_inc_ref(v_p_2386_);
lean_dec_ref_known(v_p_u2082_2375_, 3);
v___x_2387_ = lean_apply_4(v_h__2_2377_, v_k_2383_, v_k_2384_, v_v_2385_, v_p_2386_);
return v___x_2387_;
}
}
else
{
lean_dec(v_h__2_2377_);
lean_dec(v_h__1_2376_);
if (lean_obj_tag(v_p_u2082_2375_) == 0)
{
lean_object* v_k_2388_; lean_object* v_v_2389_; lean_object* v_p_2390_; lean_object* v_k_2391_; lean_object* v___x_2392_; 
lean_dec(v_h__4_2379_);
v_k_2388_ = lean_ctor_get(v_p_u2081_2374_, 0);
lean_inc(v_k_2388_);
v_v_2389_ = lean_ctor_get(v_p_u2081_2374_, 1);
lean_inc(v_v_2389_);
v_p_2390_ = lean_ctor_get(v_p_u2081_2374_, 2);
lean_inc_ref(v_p_2390_);
lean_dec_ref_known(v_p_u2081_2374_, 3);
v_k_2391_ = lean_ctor_get(v_p_u2082_2375_, 0);
lean_inc(v_k_2391_);
lean_dec_ref_known(v_p_u2082_2375_, 1);
v___x_2392_ = lean_apply_4(v_h__3_2378_, v_k_2388_, v_v_2389_, v_p_2390_, v_k_2391_);
return v___x_2392_;
}
else
{
lean_object* v_k_2393_; lean_object* v_v_2394_; lean_object* v_p_2395_; lean_object* v_k_2396_; lean_object* v_v_2397_; lean_object* v_p_2398_; lean_object* v___x_2399_; 
lean_dec(v_h__3_2378_);
v_k_2393_ = lean_ctor_get(v_p_u2081_2374_, 0);
lean_inc(v_k_2393_);
v_v_2394_ = lean_ctor_get(v_p_u2081_2374_, 1);
lean_inc(v_v_2394_);
v_p_2395_ = lean_ctor_get(v_p_u2081_2374_, 2);
lean_inc_ref(v_p_2395_);
lean_dec_ref_known(v_p_u2081_2374_, 3);
v_k_2396_ = lean_ctor_get(v_p_u2082_2375_, 0);
lean_inc(v_k_2396_);
v_v_2397_ = lean_ctor_get(v_p_u2082_2375_, 1);
lean_inc(v_v_2397_);
v_p_2398_ = lean_ctor_get(v_p_u2082_2375_, 2);
lean_inc_ref(v_p_2398_);
lean_dec_ref_known(v_p_u2082_2375_, 3);
v___x_2399_ = lean_apply_6(v_h__4_2379_, v_k_2393_, v_v_2394_, v_p_2395_, v_k_2396_, v_v_2397_, v_p_2398_);
return v___x_2399_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_combine_go_match__1_splitter(lean_object* v_motive_2400_, lean_object* v_p_u2081_2401_, lean_object* v_p_u2082_2402_, lean_object* v_h__1_2403_, lean_object* v_h__2_2404_, lean_object* v_h__3_2405_, lean_object* v_h__4_2406_){
_start:
{
if (lean_obj_tag(v_p_u2081_2401_) == 0)
{
lean_dec(v_h__4_2406_);
lean_dec(v_h__3_2405_);
if (lean_obj_tag(v_p_u2082_2402_) == 0)
{
lean_object* v_k_2407_; lean_object* v_k_2408_; lean_object* v___x_2409_; 
lean_dec(v_h__2_2404_);
v_k_2407_ = lean_ctor_get(v_p_u2081_2401_, 0);
lean_inc(v_k_2407_);
lean_dec_ref_known(v_p_u2081_2401_, 1);
v_k_2408_ = lean_ctor_get(v_p_u2082_2402_, 0);
lean_inc(v_k_2408_);
lean_dec_ref_known(v_p_u2082_2402_, 1);
v___x_2409_ = lean_apply_2(v_h__1_2403_, v_k_2407_, v_k_2408_);
return v___x_2409_;
}
else
{
lean_object* v_k_2410_; lean_object* v_k_2411_; lean_object* v_v_2412_; lean_object* v_p_2413_; lean_object* v___x_2414_; 
lean_dec(v_h__1_2403_);
v_k_2410_ = lean_ctor_get(v_p_u2081_2401_, 0);
lean_inc(v_k_2410_);
lean_dec_ref_known(v_p_u2081_2401_, 1);
v_k_2411_ = lean_ctor_get(v_p_u2082_2402_, 0);
lean_inc(v_k_2411_);
v_v_2412_ = lean_ctor_get(v_p_u2082_2402_, 1);
lean_inc(v_v_2412_);
v_p_2413_ = lean_ctor_get(v_p_u2082_2402_, 2);
lean_inc_ref(v_p_2413_);
lean_dec_ref_known(v_p_u2082_2402_, 3);
v___x_2414_ = lean_apply_4(v_h__2_2404_, v_k_2410_, v_k_2411_, v_v_2412_, v_p_2413_);
return v___x_2414_;
}
}
else
{
lean_dec(v_h__2_2404_);
lean_dec(v_h__1_2403_);
if (lean_obj_tag(v_p_u2082_2402_) == 0)
{
lean_object* v_k_2415_; lean_object* v_v_2416_; lean_object* v_p_2417_; lean_object* v_k_2418_; lean_object* v___x_2419_; 
lean_dec(v_h__4_2406_);
v_k_2415_ = lean_ctor_get(v_p_u2081_2401_, 0);
lean_inc(v_k_2415_);
v_v_2416_ = lean_ctor_get(v_p_u2081_2401_, 1);
lean_inc(v_v_2416_);
v_p_2417_ = lean_ctor_get(v_p_u2081_2401_, 2);
lean_inc_ref(v_p_2417_);
lean_dec_ref_known(v_p_u2081_2401_, 3);
v_k_2418_ = lean_ctor_get(v_p_u2082_2402_, 0);
lean_inc(v_k_2418_);
lean_dec_ref_known(v_p_u2082_2402_, 1);
v___x_2419_ = lean_apply_4(v_h__3_2405_, v_k_2415_, v_v_2416_, v_p_2417_, v_k_2418_);
return v___x_2419_;
}
else
{
lean_object* v_k_2420_; lean_object* v_v_2421_; lean_object* v_p_2422_; lean_object* v_k_2423_; lean_object* v_v_2424_; lean_object* v_p_2425_; lean_object* v___x_2426_; 
lean_dec(v_h__3_2405_);
v_k_2420_ = lean_ctor_get(v_p_u2081_2401_, 0);
lean_inc(v_k_2420_);
v_v_2421_ = lean_ctor_get(v_p_u2081_2401_, 1);
lean_inc(v_v_2421_);
v_p_2422_ = lean_ctor_get(v_p_u2081_2401_, 2);
lean_inc_ref(v_p_2422_);
lean_dec_ref_known(v_p_u2081_2401_, 3);
v_k_2423_ = lean_ctor_get(v_p_u2082_2402_, 0);
lean_inc(v_k_2423_);
v_v_2424_ = lean_ctor_get(v_p_u2082_2402_, 1);
lean_inc(v_v_2424_);
v_p_2425_ = lean_ctor_get(v_p_u2082_2402_, 2);
lean_inc_ref(v_p_2425_);
lean_dec_ref_known(v_p_u2082_2402_, 3);
v___x_2426_ = lean_apply_6(v_h__4_2406_, v_k_2420_, v_v_2421_, v_p_2422_, v_k_2423_, v_v_2424_, v_p_2425_);
return v___x_2426_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_insert_go_match__1_splitter___redArg(uint8_t v_x_2427_, lean_object* v_h__1_2428_, lean_object* v_h__2_2429_, lean_object* v_h__3_2430_){
_start:
{
switch(v_x_2427_)
{
case 0:
{
lean_object* v___x_2431_; lean_object* v___x_2432_; 
lean_dec(v_h__2_2429_);
lean_dec(v_h__1_2428_);
v___x_2431_ = lean_box(0);
v___x_2432_ = lean_apply_1(v_h__3_2430_, v___x_2431_);
return v___x_2432_;
}
case 1:
{
lean_object* v___x_2433_; lean_object* v___x_2434_; 
lean_dec(v_h__3_2430_);
lean_dec(v_h__2_2429_);
v___x_2433_ = lean_box(0);
v___x_2434_ = lean_apply_1(v_h__1_2428_, v___x_2433_);
return v___x_2434_;
}
default: 
{
lean_object* v___x_2435_; lean_object* v___x_2436_; 
lean_dec(v_h__3_2430_);
lean_dec(v_h__1_2428_);
v___x_2435_ = lean_box(0);
v___x_2436_ = lean_apply_1(v_h__2_2429_, v___x_2435_);
return v___x_2436_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_insert_go_match__1_splitter___redArg___boxed(lean_object* v_x_2437_, lean_object* v_h__1_2438_, lean_object* v_h__2_2439_, lean_object* v_h__3_2440_){
_start:
{
uint8_t v_x_33__boxed_2441_; lean_object* v_res_2442_; 
v_x_33__boxed_2441_ = lean_unbox(v_x_2437_);
v_res_2442_ = l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_insert_go_match__1_splitter___redArg(v_x_33__boxed_2441_, v_h__1_2438_, v_h__2_2439_, v_h__3_2440_);
return v_res_2442_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_insert_go_match__1_splitter(lean_object* v_motive_2443_, uint8_t v_x_2444_, lean_object* v_h__1_2445_, lean_object* v_h__2_2446_, lean_object* v_h__3_2447_){
_start:
{
switch(v_x_2444_)
{
case 0:
{
lean_object* v___x_2448_; lean_object* v___x_2449_; 
lean_dec(v_h__2_2446_);
lean_dec(v_h__1_2445_);
v___x_2448_ = lean_box(0);
v___x_2449_ = lean_apply_1(v_h__3_2447_, v___x_2448_);
return v___x_2449_;
}
case 1:
{
lean_object* v___x_2450_; lean_object* v___x_2451_; 
lean_dec(v_h__3_2447_);
lean_dec(v_h__2_2446_);
v___x_2450_ = lean_box(0);
v___x_2451_ = lean_apply_1(v_h__1_2445_, v___x_2450_);
return v___x_2451_;
}
default: 
{
lean_object* v___x_2452_; lean_object* v___x_2453_; 
lean_dec(v_h__3_2447_);
lean_dec(v_h__1_2445_);
v___x_2452_ = lean_box(0);
v___x_2453_ = lean_apply_1(v_h__2_2446_, v___x_2452_);
return v___x_2453_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_insert_go_match__1_splitter___boxed(lean_object* v_motive_2454_, lean_object* v_x_2455_, lean_object* v_h__1_2456_, lean_object* v_h__2_2457_, lean_object* v_h__3_2458_){
_start:
{
uint8_t v_x_48__boxed_2459_; lean_object* v_res_2460_; 
v_x_48__boxed_2459_ = lean_unbox(v_x_2455_);
v_res_2460_ = l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_insert_go_match__1_splitter(v_motive_2454_, v_x_48__boxed_2459_, v_h__1_2456_, v_h__2_2457_, v_h__3_2458_);
return v_res_2460_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mul_go(lean_object* v_p_u2082_2461_, lean_object* v_p_u2081_2462_, lean_object* v_acc_2463_){
_start:
{
if (lean_obj_tag(v_p_u2081_2462_) == 0)
{
lean_object* v_k_2464_; lean_object* v___x_2465_; lean_object* v___x_2466_; 
v_k_2464_ = lean_ctor_get(v_p_u2081_2462_, 0);
lean_inc(v_k_2464_);
lean_dec_ref_known(v_p_u2081_2462_, 1);
v___x_2465_ = l_Lean_Grind_CommRing_Poly_mulConst(v_k_2464_, v_p_u2082_2461_);
lean_dec(v_k_2464_);
v___x_2466_ = l_Lean_Grind_CommRing_Poly_combine(v_acc_2463_, v___x_2465_);
return v___x_2466_;
}
else
{
lean_object* v_k_2467_; lean_object* v_v_2468_; lean_object* v_p_2469_; lean_object* v___x_2470_; lean_object* v___x_2471_; 
v_k_2467_ = lean_ctor_get(v_p_u2081_2462_, 0);
lean_inc(v_k_2467_);
v_v_2468_ = lean_ctor_get(v_p_u2081_2462_, 1);
lean_inc(v_v_2468_);
v_p_2469_ = lean_ctor_get(v_p_u2081_2462_, 2);
lean_inc_ref(v_p_2469_);
lean_dec_ref_known(v_p_u2081_2462_, 3);
lean_inc_ref(v_p_u2082_2461_);
v___x_2470_ = l_Lean_Grind_CommRing_Poly_mulMon(v_k_2467_, v_v_2468_, v_p_u2082_2461_);
lean_dec(v_k_2467_);
v___x_2471_ = l_Lean_Grind_CommRing_Poly_combine(v_acc_2463_, v___x_2470_);
v_p_u2081_2462_ = v_p_2469_;
v_acc_2463_ = v___x_2471_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mul(lean_object* v_p_u2081_2473_, lean_object* v_p_u2082_2474_){
_start:
{
lean_object* v___x_2475_; lean_object* v___x_2476_; 
v___x_2475_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
v___x_2476_ = l_Lean_Grind_CommRing_Poly_mul_go(v_p_u2082_2474_, v_p_u2081_2473_, v___x_2475_);
return v___x_2476_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mul__nc_go(lean_object* v_p_u2082_2477_, lean_object* v_p_u2081_2478_, lean_object* v_acc_2479_){
_start:
{
if (lean_obj_tag(v_p_u2081_2478_) == 0)
{
lean_object* v_k_2480_; lean_object* v___x_2481_; lean_object* v___x_2482_; 
v_k_2480_ = lean_ctor_get(v_p_u2081_2478_, 0);
lean_inc(v_k_2480_);
lean_dec_ref_known(v_p_u2081_2478_, 1);
v___x_2481_ = l_Lean_Grind_CommRing_Poly_mulConst(v_k_2480_, v_p_u2082_2477_);
lean_dec(v_k_2480_);
v___x_2482_ = l_Lean_Grind_CommRing_Poly_combine(v_acc_2479_, v___x_2481_);
return v___x_2482_;
}
else
{
lean_object* v_k_2483_; lean_object* v_v_2484_; lean_object* v_p_2485_; lean_object* v___x_2486_; lean_object* v___x_2487_; 
v_k_2483_ = lean_ctor_get(v_p_u2081_2478_, 0);
lean_inc(v_k_2483_);
v_v_2484_ = lean_ctor_get(v_p_u2081_2478_, 1);
lean_inc(v_v_2484_);
v_p_2485_ = lean_ctor_get(v_p_u2081_2478_, 2);
lean_inc_ref(v_p_2485_);
lean_dec_ref_known(v_p_u2081_2478_, 3);
lean_inc_ref(v_p_u2082_2477_);
v___x_2486_ = l_Lean_Grind_CommRing_Poly_mulMon__nc(v_k_2483_, v_v_2484_, v_p_u2082_2477_);
lean_dec(v_k_2483_);
v___x_2487_ = l_Lean_Grind_CommRing_Poly_combine(v_acc_2479_, v___x_2486_);
v_p_u2081_2478_ = v_p_2485_;
v_acc_2479_ = v___x_2487_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mul__nc(lean_object* v_p_u2081_2489_, lean_object* v_p_u2082_2490_){
_start:
{
lean_object* v___x_2491_; lean_object* v___x_2492_; 
v___x_2491_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
v___x_2492_ = l_Lean_Grind_CommRing_Poly_mul__nc_go(v_p_u2082_2490_, v_p_u2081_2489_, v___x_2491_);
return v___x_2492_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_Poly_pow___closed__0(void){
_start:
{
lean_object* v___x_2493_; lean_object* v___x_2494_; 
v___x_2493_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___x_2494_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2494_, 0, v___x_2493_);
return v___x_2494_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_pow(lean_object* v_p_2495_, lean_object* v_k_2496_){
_start:
{
lean_object* v_zero_2497_; uint8_t v_isZero_2498_; 
v_zero_2497_ = lean_unsigned_to_nat(0u);
v_isZero_2498_ = lean_nat_dec_eq(v_k_2496_, v_zero_2497_);
if (v_isZero_2498_ == 1)
{
lean_object* v___x_2499_; 
lean_dec_ref(v_p_2495_);
v___x_2499_ = lean_obj_once(&l_Lean_Grind_CommRing_Poly_pow___closed__0, &l_Lean_Grind_CommRing_Poly_pow___closed__0_once, _init_l_Lean_Grind_CommRing_Poly_pow___closed__0);
return v___x_2499_;
}
else
{
lean_object* v_one_2500_; lean_object* v_n_2501_; uint8_t v___x_2502_; 
v_one_2500_ = lean_unsigned_to_nat(1u);
v_n_2501_ = lean_nat_sub(v_k_2496_, v_one_2500_);
v___x_2502_ = lean_nat_dec_eq(v_n_2501_, v_zero_2497_);
if (v___x_2502_ == 0)
{
lean_object* v___x_2503_; lean_object* v___x_2504_; 
lean_inc_ref(v_p_2495_);
v___x_2503_ = l_Lean_Grind_CommRing_Poly_pow(v_p_2495_, v_n_2501_);
lean_dec(v_n_2501_);
v___x_2504_ = l_Lean_Grind_CommRing_Poly_mul(v_p_2495_, v___x_2503_);
return v___x_2504_;
}
else
{
lean_dec(v_n_2501_);
return v_p_2495_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_pow___boxed(lean_object* v_p_2505_, lean_object* v_k_2506_){
_start:
{
lean_object* v_res_2507_; 
v_res_2507_ = l_Lean_Grind_CommRing_Poly_pow(v_p_2505_, v_k_2506_);
lean_dec(v_k_2506_);
return v_res_2507_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Nat_beq_match__1_splitter___redArg(lean_object* v_x_2508_, lean_object* v_x_2509_, lean_object* v_h__1_2510_, lean_object* v_h__2_2511_, lean_object* v_h__3_2512_, lean_object* v_h__4_2513_){
_start:
{
lean_object* v_zero_2514_; uint8_t v_isZero_2515_; 
v_zero_2514_ = lean_unsigned_to_nat(0u);
v_isZero_2515_ = lean_nat_dec_eq(v_x_2508_, v_zero_2514_);
if (v_isZero_2515_ == 1)
{
uint8_t v_isZero_2516_; 
lean_dec(v_h__4_2513_);
lean_dec(v_h__3_2512_);
v_isZero_2516_ = lean_nat_dec_eq(v_x_2509_, v_zero_2514_);
if (v_isZero_2516_ == 1)
{
lean_object* v___x_2517_; lean_object* v___x_2518_; 
lean_dec(v_h__2_2511_);
v___x_2517_ = lean_box(0);
v___x_2518_ = lean_apply_1(v_h__1_2510_, v___x_2517_);
return v___x_2518_;
}
else
{
lean_object* v_one_2519_; lean_object* v_n_2520_; lean_object* v___x_2521_; 
lean_dec(v_h__1_2510_);
v_one_2519_ = lean_unsigned_to_nat(1u);
v_n_2520_ = lean_nat_sub(v_x_2509_, v_one_2519_);
v___x_2521_ = lean_apply_1(v_h__2_2511_, v_n_2520_);
return v___x_2521_;
}
}
else
{
lean_object* v_one_2522_; lean_object* v_n_2523_; uint8_t v_isZero_2524_; 
lean_dec(v_h__2_2511_);
lean_dec(v_h__1_2510_);
v_one_2522_ = lean_unsigned_to_nat(1u);
v_n_2523_ = lean_nat_sub(v_x_2508_, v_one_2522_);
v_isZero_2524_ = lean_nat_dec_eq(v_x_2509_, v_zero_2514_);
if (v_isZero_2524_ == 1)
{
lean_object* v___x_2525_; 
lean_dec(v_h__4_2513_);
v___x_2525_ = lean_apply_1(v_h__3_2512_, v_n_2523_);
return v___x_2525_;
}
else
{
lean_object* v_n_2526_; lean_object* v___x_2527_; 
lean_dec(v_h__3_2512_);
v_n_2526_ = lean_nat_sub(v_x_2509_, v_one_2522_);
v___x_2527_ = lean_apply_2(v_h__4_2513_, v_n_2523_, v_n_2526_);
return v___x_2527_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Nat_beq_match__1_splitter___redArg___boxed(lean_object* v_x_2528_, lean_object* v_x_2529_, lean_object* v_h__1_2530_, lean_object* v_h__2_2531_, lean_object* v_h__3_2532_, lean_object* v_h__4_2533_){
_start:
{
lean_object* v_res_2534_; 
v_res_2534_ = l___private_Init_Grind_Ring_CommSolver_0__Nat_beq_match__1_splitter___redArg(v_x_2528_, v_x_2529_, v_h__1_2530_, v_h__2_2531_, v_h__3_2532_, v_h__4_2533_);
lean_dec(v_x_2529_);
lean_dec(v_x_2528_);
return v_res_2534_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Nat_beq_match__1_splitter(lean_object* v_motive_2535_, lean_object* v_x_2536_, lean_object* v_x_2537_, lean_object* v_h__1_2538_, lean_object* v_h__2_2539_, lean_object* v_h__3_2540_, lean_object* v_h__4_2541_){
_start:
{
lean_object* v_zero_2542_; uint8_t v_isZero_2543_; 
v_zero_2542_ = lean_unsigned_to_nat(0u);
v_isZero_2543_ = lean_nat_dec_eq(v_x_2536_, v_zero_2542_);
if (v_isZero_2543_ == 1)
{
uint8_t v_isZero_2544_; 
lean_dec(v_h__4_2541_);
lean_dec(v_h__3_2540_);
v_isZero_2544_ = lean_nat_dec_eq(v_x_2537_, v_zero_2542_);
if (v_isZero_2544_ == 1)
{
lean_object* v___x_2545_; lean_object* v___x_2546_; 
lean_dec(v_h__2_2539_);
v___x_2545_ = lean_box(0);
v___x_2546_ = lean_apply_1(v_h__1_2538_, v___x_2545_);
return v___x_2546_;
}
else
{
lean_object* v_one_2547_; lean_object* v_n_2548_; lean_object* v___x_2549_; 
lean_dec(v_h__1_2538_);
v_one_2547_ = lean_unsigned_to_nat(1u);
v_n_2548_ = lean_nat_sub(v_x_2537_, v_one_2547_);
v___x_2549_ = lean_apply_1(v_h__2_2539_, v_n_2548_);
return v___x_2549_;
}
}
else
{
lean_object* v_one_2550_; lean_object* v_n_2551_; uint8_t v_isZero_2552_; 
lean_dec(v_h__2_2539_);
lean_dec(v_h__1_2538_);
v_one_2550_ = lean_unsigned_to_nat(1u);
v_n_2551_ = lean_nat_sub(v_x_2536_, v_one_2550_);
v_isZero_2552_ = lean_nat_dec_eq(v_x_2537_, v_zero_2542_);
if (v_isZero_2552_ == 1)
{
lean_object* v___x_2553_; 
lean_dec(v_h__4_2541_);
v___x_2553_ = lean_apply_1(v_h__3_2540_, v_n_2551_);
return v___x_2553_;
}
else
{
lean_object* v_n_2554_; lean_object* v___x_2555_; 
lean_dec(v_h__3_2540_);
v_n_2554_ = lean_nat_sub(v_x_2537_, v_one_2550_);
v___x_2555_ = lean_apply_2(v_h__4_2541_, v_n_2551_, v_n_2554_);
return v___x_2555_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Nat_beq_match__1_splitter___boxed(lean_object* v_motive_2556_, lean_object* v_x_2557_, lean_object* v_x_2558_, lean_object* v_h__1_2559_, lean_object* v_h__2_2560_, lean_object* v_h__3_2561_, lean_object* v_h__4_2562_){
_start:
{
lean_object* v_res_2563_; 
v_res_2563_ = l___private_Init_Grind_Ring_CommSolver_0__Nat_beq_match__1_splitter(v_motive_2556_, v_x_2557_, v_x_2558_, v_h__1_2559_, v_h__2_2560_, v_h__3_2561_, v_h__4_2562_);
lean_dec(v_x_2558_);
lean_dec(v_x_2557_);
return v_res_2563_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_pow__nc(lean_object* v_p_2564_, lean_object* v_k_2565_){
_start:
{
lean_object* v_zero_2566_; uint8_t v_isZero_2567_; 
v_zero_2566_ = lean_unsigned_to_nat(0u);
v_isZero_2567_ = lean_nat_dec_eq(v_k_2565_, v_zero_2566_);
if (v_isZero_2567_ == 1)
{
lean_object* v___x_2568_; 
lean_dec_ref(v_p_2564_);
v___x_2568_ = lean_obj_once(&l_Lean_Grind_CommRing_Poly_pow___closed__0, &l_Lean_Grind_CommRing_Poly_pow___closed__0_once, _init_l_Lean_Grind_CommRing_Poly_pow___closed__0);
return v___x_2568_;
}
else
{
lean_object* v_one_2569_; lean_object* v_n_2570_; uint8_t v___x_2571_; 
v_one_2569_ = lean_unsigned_to_nat(1u);
v_n_2570_ = lean_nat_sub(v_k_2565_, v_one_2569_);
v___x_2571_ = lean_nat_dec_eq(v_n_2570_, v_zero_2566_);
if (v___x_2571_ == 0)
{
lean_object* v___x_2572_; lean_object* v___x_2573_; 
lean_inc_ref(v_p_2564_);
v___x_2572_ = l_Lean_Grind_CommRing_Poly_pow__nc(v_p_2564_, v_n_2570_);
lean_dec(v_n_2570_);
v___x_2573_ = l_Lean_Grind_CommRing_Poly_mul__nc(v___x_2572_, v_p_2564_);
return v___x_2573_;
}
else
{
lean_dec(v_n_2570_);
return v_p_2564_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_pow__nc___boxed(lean_object* v_p_2574_, lean_object* v_k_2575_){
_start:
{
lean_object* v_res_2576_; 
v_res_2576_ = l_Lean_Grind_CommRing_Poly_pow__nc(v_p_2574_, v_k_2575_);
lean_dec(v_k_2575_);
return v_res_2576_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_Expr_toPoly___closed__0(void){
_start:
{
lean_object* v___x_2577_; lean_object* v___x_2578_; 
v___x_2577_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___x_2578_ = lean_int_neg(v___x_2577_);
return v___x_2578_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_toPoly(lean_object* v_x_2579_){
_start:
{
switch(lean_obj_tag(v_x_2579_))
{
case 0:
{
lean_object* v_k_2580_; lean_object* v___x_2582_; uint8_t v_isShared_2583_; uint8_t v_isSharedCheck_2587_; 
v_k_2580_ = lean_ctor_get(v_x_2579_, 0);
v_isSharedCheck_2587_ = !lean_is_exclusive(v_x_2579_);
if (v_isSharedCheck_2587_ == 0)
{
v___x_2582_ = v_x_2579_;
v_isShared_2583_ = v_isSharedCheck_2587_;
goto v_resetjp_2581_;
}
else
{
lean_inc(v_k_2580_);
lean_dec(v_x_2579_);
v___x_2582_ = lean_box(0);
v_isShared_2583_ = v_isSharedCheck_2587_;
goto v_resetjp_2581_;
}
v_resetjp_2581_:
{
lean_object* v___x_2585_; 
if (v_isShared_2583_ == 0)
{
v___x_2585_ = v___x_2582_;
goto v_reusejp_2584_;
}
else
{
lean_object* v_reuseFailAlloc_2586_; 
v_reuseFailAlloc_2586_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2586_, 0, v_k_2580_);
v___x_2585_ = v_reuseFailAlloc_2586_;
goto v_reusejp_2584_;
}
v_reusejp_2584_:
{
return v___x_2585_;
}
}
}
case 1:
{
lean_object* v_k_2588_; lean_object* v___x_2590_; uint8_t v_isShared_2591_; uint8_t v_isSharedCheck_2596_; 
v_k_2588_ = lean_ctor_get(v_x_2579_, 0);
v_isSharedCheck_2596_ = !lean_is_exclusive(v_x_2579_);
if (v_isSharedCheck_2596_ == 0)
{
v___x_2590_ = v_x_2579_;
v_isShared_2591_ = v_isSharedCheck_2596_;
goto v_resetjp_2589_;
}
else
{
lean_inc(v_k_2588_);
lean_dec(v_x_2579_);
v___x_2590_ = lean_box(0);
v_isShared_2591_ = v_isSharedCheck_2596_;
goto v_resetjp_2589_;
}
v_resetjp_2589_:
{
lean_object* v___x_2592_; lean_object* v___x_2594_; 
v___x_2592_ = lean_nat_to_int(v_k_2588_);
if (v_isShared_2591_ == 0)
{
lean_ctor_set_tag(v___x_2590_, 0);
lean_ctor_set(v___x_2590_, 0, v___x_2592_);
v___x_2594_ = v___x_2590_;
goto v_reusejp_2593_;
}
else
{
lean_object* v_reuseFailAlloc_2595_; 
v_reuseFailAlloc_2595_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2595_, 0, v___x_2592_);
v___x_2594_ = v_reuseFailAlloc_2595_;
goto v_reusejp_2593_;
}
v_reusejp_2593_:
{
return v___x_2594_;
}
}
}
case 2:
{
lean_object* v_k_2597_; lean_object* v___x_2599_; uint8_t v_isShared_2600_; uint8_t v_isSharedCheck_2604_; 
v_k_2597_ = lean_ctor_get(v_x_2579_, 0);
v_isSharedCheck_2604_ = !lean_is_exclusive(v_x_2579_);
if (v_isSharedCheck_2604_ == 0)
{
v___x_2599_ = v_x_2579_;
v_isShared_2600_ = v_isSharedCheck_2604_;
goto v_resetjp_2598_;
}
else
{
lean_inc(v_k_2597_);
lean_dec(v_x_2579_);
v___x_2599_ = lean_box(0);
v_isShared_2600_ = v_isSharedCheck_2604_;
goto v_resetjp_2598_;
}
v_resetjp_2598_:
{
lean_object* v___x_2602_; 
if (v_isShared_2600_ == 0)
{
lean_ctor_set_tag(v___x_2599_, 0);
v___x_2602_ = v___x_2599_;
goto v_reusejp_2601_;
}
else
{
lean_object* v_reuseFailAlloc_2603_; 
v_reuseFailAlloc_2603_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2603_, 0, v_k_2597_);
v___x_2602_ = v_reuseFailAlloc_2603_;
goto v_reusejp_2601_;
}
v_reusejp_2601_:
{
return v___x_2602_;
}
}
}
case 3:
{
lean_object* v_i_2605_; lean_object* v___x_2606_; 
v_i_2605_ = lean_ctor_get(v_x_2579_, 0);
lean_inc(v_i_2605_);
lean_dec_ref_known(v_x_2579_, 1);
v___x_2606_ = l_Lean_Grind_CommRing_Poly_ofVar(v_i_2605_);
return v___x_2606_;
}
case 4:
{
lean_object* v_a_2607_; lean_object* v___x_2608_; lean_object* v___x_2609_; lean_object* v___x_2610_; 
v_a_2607_ = lean_ctor_get(v_x_2579_, 0);
lean_inc_ref(v_a_2607_);
lean_dec_ref_known(v_x_2579_, 1);
v___x_2608_ = lean_obj_once(&l_Lean_Grind_CommRing_Expr_toPoly___closed__0, &l_Lean_Grind_CommRing_Expr_toPoly___closed__0_once, _init_l_Lean_Grind_CommRing_Expr_toPoly___closed__0);
v___x_2609_ = l_Lean_Grind_CommRing_Expr_toPoly(v_a_2607_);
v___x_2610_ = l_Lean_Grind_CommRing_Poly_mulConst(v___x_2608_, v___x_2609_);
return v___x_2610_;
}
case 5:
{
lean_object* v_a_2611_; lean_object* v_b_2612_; lean_object* v___x_2613_; lean_object* v___x_2614_; lean_object* v___x_2615_; 
v_a_2611_ = lean_ctor_get(v_x_2579_, 0);
lean_inc_ref(v_a_2611_);
v_b_2612_ = lean_ctor_get(v_x_2579_, 1);
lean_inc_ref(v_b_2612_);
lean_dec_ref_known(v_x_2579_, 2);
v___x_2613_ = l_Lean_Grind_CommRing_Expr_toPoly(v_a_2611_);
v___x_2614_ = l_Lean_Grind_CommRing_Expr_toPoly(v_b_2612_);
v___x_2615_ = l_Lean_Grind_CommRing_Poly_combine(v___x_2613_, v___x_2614_);
return v___x_2615_;
}
case 6:
{
lean_object* v_a_2616_; lean_object* v_b_2617_; lean_object* v___x_2618_; lean_object* v___x_2619_; lean_object* v___x_2620_; lean_object* v___x_2621_; lean_object* v___x_2622_; 
v_a_2616_ = lean_ctor_get(v_x_2579_, 0);
lean_inc_ref(v_a_2616_);
v_b_2617_ = lean_ctor_get(v_x_2579_, 1);
lean_inc_ref(v_b_2617_);
lean_dec_ref_known(v_x_2579_, 2);
v___x_2618_ = l_Lean_Grind_CommRing_Expr_toPoly(v_a_2616_);
v___x_2619_ = lean_obj_once(&l_Lean_Grind_CommRing_Expr_toPoly___closed__0, &l_Lean_Grind_CommRing_Expr_toPoly___closed__0_once, _init_l_Lean_Grind_CommRing_Expr_toPoly___closed__0);
v___x_2620_ = l_Lean_Grind_CommRing_Expr_toPoly(v_b_2617_);
v___x_2621_ = l_Lean_Grind_CommRing_Poly_mulConst(v___x_2619_, v___x_2620_);
v___x_2622_ = l_Lean_Grind_CommRing_Poly_combine(v___x_2618_, v___x_2621_);
return v___x_2622_;
}
case 7:
{
lean_object* v_a_2623_; lean_object* v_b_2624_; lean_object* v___x_2625_; lean_object* v___x_2626_; lean_object* v___x_2627_; 
v_a_2623_ = lean_ctor_get(v_x_2579_, 0);
lean_inc_ref(v_a_2623_);
v_b_2624_ = lean_ctor_get(v_x_2579_, 1);
lean_inc_ref(v_b_2624_);
lean_dec_ref_known(v_x_2579_, 2);
v___x_2625_ = l_Lean_Grind_CommRing_Expr_toPoly(v_a_2623_);
v___x_2626_ = l_Lean_Grind_CommRing_Expr_toPoly(v_b_2624_);
v___x_2627_ = l_Lean_Grind_CommRing_Poly_mul(v___x_2625_, v___x_2626_);
return v___x_2627_;
}
default: 
{
lean_object* v_a_2628_; lean_object* v_k_2629_; lean_object* v___x_2631_; uint8_t v_isShared_2632_; uint8_t v_isSharedCheck_2661_; 
v_a_2628_ = lean_ctor_get(v_x_2579_, 0);
v_k_2629_ = lean_ctor_get(v_x_2579_, 1);
v_isSharedCheck_2661_ = !lean_is_exclusive(v_x_2579_);
if (v_isSharedCheck_2661_ == 0)
{
v___x_2631_ = v_x_2579_;
v_isShared_2632_ = v_isSharedCheck_2661_;
goto v_resetjp_2630_;
}
else
{
lean_inc(v_k_2629_);
lean_inc(v_a_2628_);
lean_dec(v_x_2579_);
v___x_2631_ = lean_box(0);
v_isShared_2632_ = v_isSharedCheck_2661_;
goto v_resetjp_2630_;
}
v_resetjp_2630_:
{
lean_object* v_n_2634_; lean_object* v___x_2637_; uint8_t v___x_2638_; 
v___x_2637_ = lean_unsigned_to_nat(0u);
v___x_2638_ = lean_nat_dec_eq(v_k_2629_, v___x_2637_);
if (v___x_2638_ == 0)
{
switch(lean_obj_tag(v_a_2628_))
{
case 0:
{
lean_object* v_k_2639_; 
lean_del_object(v___x_2631_);
v_k_2639_ = lean_ctor_get(v_a_2628_, 0);
lean_inc(v_k_2639_);
lean_dec_ref_known(v_a_2628_, 1);
v_n_2634_ = v_k_2639_;
goto v___jp_2633_;
}
case 1:
{
lean_object* v_k_2640_; lean_object* v___x_2642_; uint8_t v_isShared_2643_; uint8_t v_isSharedCheck_2649_; 
lean_del_object(v___x_2631_);
v_k_2640_ = lean_ctor_get(v_a_2628_, 0);
v_isSharedCheck_2649_ = !lean_is_exclusive(v_a_2628_);
if (v_isSharedCheck_2649_ == 0)
{
v___x_2642_ = v_a_2628_;
v_isShared_2643_ = v_isSharedCheck_2649_;
goto v_resetjp_2641_;
}
else
{
lean_inc(v_k_2640_);
lean_dec(v_a_2628_);
v___x_2642_ = lean_box(0);
v_isShared_2643_ = v_isSharedCheck_2649_;
goto v_resetjp_2641_;
}
v_resetjp_2641_:
{
lean_object* v___x_2644_; lean_object* v___x_2645_; lean_object* v___x_2647_; 
v___x_2644_ = lean_nat_to_int(v_k_2640_);
v___x_2645_ = l_Int_pow(v___x_2644_, v_k_2629_);
lean_dec(v_k_2629_);
lean_dec(v___x_2644_);
if (v_isShared_2643_ == 0)
{
lean_ctor_set_tag(v___x_2642_, 0);
lean_ctor_set(v___x_2642_, 0, v___x_2645_);
v___x_2647_ = v___x_2642_;
goto v_reusejp_2646_;
}
else
{
lean_object* v_reuseFailAlloc_2648_; 
v_reuseFailAlloc_2648_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2648_, 0, v___x_2645_);
v___x_2647_ = v_reuseFailAlloc_2648_;
goto v_reusejp_2646_;
}
v_reusejp_2646_:
{
return v___x_2647_;
}
}
}
case 2:
{
lean_object* v_k_2650_; 
lean_del_object(v___x_2631_);
v_k_2650_ = lean_ctor_get(v_a_2628_, 0);
lean_inc(v_k_2650_);
lean_dec_ref_known(v_a_2628_, 1);
v_n_2634_ = v_k_2650_;
goto v___jp_2633_;
}
case 3:
{
lean_object* v_i_2651_; lean_object* v___x_2653_; 
v_i_2651_ = lean_ctor_get(v_a_2628_, 0);
lean_inc(v_i_2651_);
lean_dec_ref_known(v_a_2628_, 1);
if (v_isShared_2632_ == 0)
{
lean_ctor_set_tag(v___x_2631_, 0);
lean_ctor_set(v___x_2631_, 0, v_i_2651_);
v___x_2653_ = v___x_2631_;
goto v_reusejp_2652_;
}
else
{
lean_object* v_reuseFailAlloc_2657_; 
v_reuseFailAlloc_2657_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2657_, 0, v_i_2651_);
lean_ctor_set(v_reuseFailAlloc_2657_, 1, v_k_2629_);
v___x_2653_ = v_reuseFailAlloc_2657_;
goto v_reusejp_2652_;
}
v_reusejp_2652_:
{
lean_object* v___x_2654_; lean_object* v___x_2655_; lean_object* v___x_2656_; 
v___x_2654_ = lean_box(0);
v___x_2655_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2655_, 0, v___x_2653_);
lean_ctor_set(v___x_2655_, 1, v___x_2654_);
v___x_2656_ = l_Lean_Grind_CommRing_Poly_ofMon(v___x_2655_);
return v___x_2656_;
}
}
default: 
{
lean_object* v___x_2658_; lean_object* v___x_2659_; 
lean_del_object(v___x_2631_);
v___x_2658_ = l_Lean_Grind_CommRing_Expr_toPoly(v_a_2628_);
v___x_2659_ = l_Lean_Grind_CommRing_Poly_pow(v___x_2658_, v_k_2629_);
lean_dec(v_k_2629_);
return v___x_2659_;
}
}
}
else
{
lean_object* v___x_2660_; 
lean_del_object(v___x_2631_);
lean_dec(v_k_2629_);
lean_dec_ref(v_a_2628_);
v___x_2660_ = lean_obj_once(&l_Lean_Grind_CommRing_Poly_pow___closed__0, &l_Lean_Grind_CommRing_Poly_pow___closed__0_once, _init_l_Lean_Grind_CommRing_Poly_pow___closed__0);
return v___x_2660_;
}
v___jp_2633_:
{
lean_object* v___x_2635_; lean_object* v___x_2636_; 
v___x_2635_ = l_Int_pow(v_n_2634_, v_k_2629_);
lean_dec(v_k_2629_);
lean_dec(v_n_2634_);
v___x_2636_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2636_, 0, v___x_2635_);
return v___x_2636_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_degreeOf(lean_object* v_m_2662_, lean_object* v_x_2663_){
_start:
{
if (lean_obj_tag(v_m_2662_) == 0)
{
lean_object* v___x_2664_; 
v___x_2664_ = lean_unsigned_to_nat(0u);
return v___x_2664_;
}
else
{
lean_object* v_p_2665_; lean_object* v_m_2666_; lean_object* v_x_2667_; lean_object* v_k_2668_; uint8_t v___x_2669_; 
v_p_2665_ = lean_ctor_get(v_m_2662_, 0);
v_m_2666_ = lean_ctor_get(v_m_2662_, 1);
v_x_2667_ = lean_ctor_get(v_p_2665_, 0);
v_k_2668_ = lean_ctor_get(v_p_2665_, 1);
v___x_2669_ = lean_nat_dec_eq(v_x_2667_, v_x_2663_);
if (v___x_2669_ == 0)
{
v_m_2662_ = v_m_2666_;
goto _start;
}
else
{
lean_inc(v_k_2668_);
return v_k_2668_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_degreeOf___boxed(lean_object* v_m_2671_, lean_object* v_x_2672_){
_start:
{
lean_object* v_res_2673_; 
v_res_2673_ = l_Lean_Grind_CommRing_Mon_degreeOf(v_m_2671_, v_x_2672_);
lean_dec(v_x_2672_);
lean_dec(v_m_2671_);
return v_res_2673_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_cancelVar(lean_object* v_m_2674_, lean_object* v_x_2675_){
_start:
{
if (lean_obj_tag(v_m_2674_) == 0)
{
return v_m_2674_;
}
else
{
lean_object* v_p_2676_; lean_object* v_m_2677_; lean_object* v___x_2679_; uint8_t v_isShared_2680_; uint8_t v_isSharedCheck_2687_; 
v_p_2676_ = lean_ctor_get(v_m_2674_, 0);
v_m_2677_ = lean_ctor_get(v_m_2674_, 1);
v_isSharedCheck_2687_ = !lean_is_exclusive(v_m_2674_);
if (v_isSharedCheck_2687_ == 0)
{
v___x_2679_ = v_m_2674_;
v_isShared_2680_ = v_isSharedCheck_2687_;
goto v_resetjp_2678_;
}
else
{
lean_inc(v_m_2677_);
lean_inc(v_p_2676_);
lean_dec(v_m_2674_);
v___x_2679_ = lean_box(0);
v_isShared_2680_ = v_isSharedCheck_2687_;
goto v_resetjp_2678_;
}
v_resetjp_2678_:
{
lean_object* v_x_2681_; uint8_t v___x_2682_; 
v_x_2681_ = lean_ctor_get(v_p_2676_, 0);
v___x_2682_ = lean_nat_dec_eq(v_x_2681_, v_x_2675_);
if (v___x_2682_ == 0)
{
lean_object* v___x_2683_; lean_object* v___x_2685_; 
v___x_2683_ = l_Lean_Grind_CommRing_Mon_cancelVar(v_m_2677_, v_x_2675_);
if (v_isShared_2680_ == 0)
{
lean_ctor_set(v___x_2679_, 1, v___x_2683_);
v___x_2685_ = v___x_2679_;
goto v_reusejp_2684_;
}
else
{
lean_object* v_reuseFailAlloc_2686_; 
v_reuseFailAlloc_2686_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2686_, 0, v_p_2676_);
lean_ctor_set(v_reuseFailAlloc_2686_, 1, v___x_2683_);
v___x_2685_ = v_reuseFailAlloc_2686_;
goto v_reusejp_2684_;
}
v_reusejp_2684_:
{
return v___x_2685_;
}
}
else
{
lean_del_object(v___x_2679_);
lean_dec_ref(v_p_2676_);
return v_m_2677_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_cancelVar___boxed(lean_object* v_m_2688_, lean_object* v_x_2689_){
_start:
{
lean_object* v_res_2690_; 
v_res_2690_ = l_Lean_Grind_CommRing_Mon_cancelVar(v_m_2688_, v_x_2689_);
lean_dec(v_x_2689_);
return v_res_2690_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_cancelVar_x27(lean_object* v_c_2691_, lean_object* v_x_2692_, lean_object* v_p_2693_, lean_object* v_acc_2694_){
_start:
{
if (lean_obj_tag(v_p_2693_) == 0)
{
lean_object* v_k_2695_; lean_object* v___x_2696_; 
v_k_2695_ = lean_ctor_get(v_p_2693_, 0);
lean_inc(v_k_2695_);
lean_dec_ref_known(v_p_2693_, 1);
v___x_2696_ = l_Lean_Grind_CommRing_Poly_addConst(v_acc_2694_, v_k_2695_);
lean_dec(v_k_2695_);
return v___x_2696_;
}
else
{
lean_object* v_k_2697_; lean_object* v_v_2698_; lean_object* v_p_2699_; lean_object* v_n_2703_; lean_object* v___x_2704_; uint8_t v___x_2705_; 
v_k_2697_ = lean_ctor_get(v_p_2693_, 0);
lean_inc(v_k_2697_);
v_v_2698_ = lean_ctor_get(v_p_2693_, 1);
lean_inc(v_v_2698_);
v_p_2699_ = lean_ctor_get(v_p_2693_, 2);
lean_inc_ref(v_p_2699_);
lean_dec_ref_known(v_p_2693_, 3);
v_n_2703_ = l_Lean_Grind_CommRing_Mon_degreeOf(v_v_2698_, v_x_2692_);
v___x_2704_ = lean_unsigned_to_nat(0u);
v___x_2705_ = lean_nat_dec_lt(v___x_2704_, v_n_2703_);
if (v___x_2705_ == 0)
{
lean_dec(v_n_2703_);
goto v___jp_2700_;
}
else
{
lean_object* v___x_2706_; lean_object* v___x_2707_; lean_object* v___x_2708_; uint8_t v___x_2709_; 
v___x_2706_ = l_Int_pow(v_c_2691_, v_n_2703_);
lean_dec(v_n_2703_);
v___x_2707_ = lean_int_emod(v_k_2697_, v___x_2706_);
v___x_2708_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_2709_ = lean_int_dec_eq(v___x_2707_, v___x_2708_);
lean_dec(v___x_2707_);
if (v___x_2709_ == 0)
{
lean_dec(v___x_2706_);
goto v___jp_2700_;
}
else
{
lean_object* v___x_2710_; lean_object* v___x_2711_; lean_object* v___x_2712_; 
v___x_2710_ = lean_int_ediv(v_k_2697_, v___x_2706_);
lean_dec(v___x_2706_);
lean_dec(v_k_2697_);
v___x_2711_ = l_Lean_Grind_CommRing_Mon_cancelVar(v_v_2698_, v_x_2692_);
v___x_2712_ = l_Lean_Grind_CommRing_Poly_insert(v___x_2710_, v___x_2711_, v_acc_2694_);
v_p_2693_ = v_p_2699_;
v_acc_2694_ = v___x_2712_;
goto _start;
}
}
v___jp_2700_:
{
lean_object* v___x_2701_; 
v___x_2701_ = l_Lean_Grind_CommRing_Poly_insert(v_k_2697_, v_v_2698_, v_acc_2694_);
v_p_2693_ = v_p_2699_;
v_acc_2694_ = v___x_2701_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_cancelVar_x27___boxed(lean_object* v_c_2714_, lean_object* v_x_2715_, lean_object* v_p_2716_, lean_object* v_acc_2717_){
_start:
{
lean_object* v_res_2718_; 
v_res_2718_ = l_Lean_Grind_CommRing_Poly_cancelVar_x27(v_c_2714_, v_x_2715_, v_p_2716_, v_acc_2717_);
lean_dec(v_x_2715_);
lean_dec(v_c_2714_);
return v_res_2718_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_cancelVar(lean_object* v_c_2719_, lean_object* v_x_2720_, lean_object* v_p_2721_){
_start:
{
lean_object* v___x_2722_; lean_object* v___x_2723_; 
v___x_2722_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
v___x_2723_ = l_Lean_Grind_CommRing_Poly_cancelVar_x27(v_c_2719_, v_x_2720_, v_p_2721_, v___x_2722_);
return v___x_2723_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_cancelVar___boxed(lean_object* v_c_2724_, lean_object* v_x_2725_, lean_object* v_p_2726_){
_start:
{
lean_object* v_res_2727_; 
v_res_2727_ = l_Lean_Grind_CommRing_Poly_cancelVar(v_c_2724_, v_x_2725_, v_p_2726_);
lean_dec(v_x_2725_);
lean_dec(v_c_2724_);
return v_res_2727_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_gcdCoeffs_go(lean_object* v_p_2728_, lean_object* v_acc_2729_){
_start:
{
lean_object* v___x_2730_; uint8_t v___x_2731_; 
v___x_2730_ = lean_unsigned_to_nat(1u);
v___x_2731_ = lean_nat_dec_eq(v_acc_2729_, v___x_2730_);
if (v___x_2731_ == 0)
{
if (lean_obj_tag(v_p_2728_) == 0)
{
lean_object* v_k_2732_; lean_object* v___x_2733_; lean_object* v___x_2734_; 
v_k_2732_ = lean_ctor_get(v_p_2728_, 0);
v___x_2733_ = lean_nat_abs(v_k_2732_);
v___x_2734_ = lean_nat_gcd(v_acc_2729_, v___x_2733_);
lean_dec(v___x_2733_);
lean_dec(v_acc_2729_);
return v___x_2734_;
}
else
{
lean_object* v_k_2735_; lean_object* v_p_2736_; lean_object* v___x_2737_; lean_object* v___x_2738_; 
v_k_2735_ = lean_ctor_get(v_p_2728_, 0);
v_p_2736_ = lean_ctor_get(v_p_2728_, 2);
v___x_2737_ = lean_nat_abs(v_k_2735_);
v___x_2738_ = lean_nat_gcd(v_acc_2729_, v___x_2737_);
lean_dec(v___x_2737_);
lean_dec(v_acc_2729_);
v_p_2728_ = v_p_2736_;
v_acc_2729_ = v___x_2738_;
goto _start;
}
}
else
{
return v_acc_2729_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_gcdCoeffs_go___boxed(lean_object* v_p_2740_, lean_object* v_acc_2741_){
_start:
{
lean_object* v_res_2742_; 
v_res_2742_ = l_Lean_Grind_CommRing_Poly_gcdCoeffs_go(v_p_2740_, v_acc_2741_);
lean_dec_ref(v_p_2740_);
return v_res_2742_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_gcdCoeffs(lean_object* v_x_2743_){
_start:
{
if (lean_obj_tag(v_x_2743_) == 0)
{
lean_object* v_k_2744_; lean_object* v___x_2745_; 
v_k_2744_ = lean_ctor_get(v_x_2743_, 0);
v___x_2745_ = lean_nat_abs(v_k_2744_);
return v___x_2745_;
}
else
{
lean_object* v_k_2746_; lean_object* v_p_2747_; lean_object* v___x_2748_; lean_object* v___x_2749_; 
v_k_2746_ = lean_ctor_get(v_x_2743_, 0);
v_p_2747_ = lean_ctor_get(v_x_2743_, 2);
v___x_2748_ = lean_nat_abs(v_k_2746_);
v___x_2749_ = l_Lean_Grind_CommRing_Poly_gcdCoeffs_go(v_p_2747_, v___x_2748_);
return v___x_2749_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_gcdCoeffs___boxed(lean_object* v_x_2750_){
_start:
{
lean_object* v_res_2751_; 
v_res_2751_ = l_Lean_Grind_CommRing_Poly_gcdCoeffs(v_x_2750_);
lean_dec_ref(v_x_2750_);
return v_res_2751_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_divConst(lean_object* v_p_2752_, lean_object* v_a_2753_){
_start:
{
if (lean_obj_tag(v_p_2752_) == 0)
{
lean_object* v_k_2754_; lean_object* v___x_2756_; uint8_t v_isShared_2757_; uint8_t v_isSharedCheck_2762_; 
v_k_2754_ = lean_ctor_get(v_p_2752_, 0);
v_isSharedCheck_2762_ = !lean_is_exclusive(v_p_2752_);
if (v_isSharedCheck_2762_ == 0)
{
v___x_2756_ = v_p_2752_;
v_isShared_2757_ = v_isSharedCheck_2762_;
goto v_resetjp_2755_;
}
else
{
lean_inc(v_k_2754_);
lean_dec(v_p_2752_);
v___x_2756_ = lean_box(0);
v_isShared_2757_ = v_isSharedCheck_2762_;
goto v_resetjp_2755_;
}
v_resetjp_2755_:
{
lean_object* v___x_2758_; lean_object* v___x_2760_; 
v___x_2758_ = lean_int_ediv(v_k_2754_, v_a_2753_);
lean_dec(v_k_2754_);
if (v_isShared_2757_ == 0)
{
lean_ctor_set(v___x_2756_, 0, v___x_2758_);
v___x_2760_ = v___x_2756_;
goto v_reusejp_2759_;
}
else
{
lean_object* v_reuseFailAlloc_2761_; 
v_reuseFailAlloc_2761_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2761_, 0, v___x_2758_);
v___x_2760_ = v_reuseFailAlloc_2761_;
goto v_reusejp_2759_;
}
v_reusejp_2759_:
{
return v___x_2760_;
}
}
}
else
{
lean_object* v_k_2763_; lean_object* v_v_2764_; lean_object* v_p_2765_; lean_object* v___x_2767_; uint8_t v_isShared_2768_; uint8_t v_isSharedCheck_2774_; 
v_k_2763_ = lean_ctor_get(v_p_2752_, 0);
v_v_2764_ = lean_ctor_get(v_p_2752_, 1);
v_p_2765_ = lean_ctor_get(v_p_2752_, 2);
v_isSharedCheck_2774_ = !lean_is_exclusive(v_p_2752_);
if (v_isSharedCheck_2774_ == 0)
{
v___x_2767_ = v_p_2752_;
v_isShared_2768_ = v_isSharedCheck_2774_;
goto v_resetjp_2766_;
}
else
{
lean_inc(v_p_2765_);
lean_inc(v_v_2764_);
lean_inc(v_k_2763_);
lean_dec(v_p_2752_);
v___x_2767_ = lean_box(0);
v_isShared_2768_ = v_isSharedCheck_2774_;
goto v_resetjp_2766_;
}
v_resetjp_2766_:
{
lean_object* v___x_2769_; lean_object* v___x_2770_; lean_object* v___x_2772_; 
v___x_2769_ = lean_int_ediv(v_k_2763_, v_a_2753_);
lean_dec(v_k_2763_);
v___x_2770_ = l_Lean_Grind_CommRing_Poly_divConst(v_p_2765_, v_a_2753_);
if (v_isShared_2768_ == 0)
{
lean_ctor_set(v___x_2767_, 2, v___x_2770_);
lean_ctor_set(v___x_2767_, 0, v___x_2769_);
v___x_2772_ = v___x_2767_;
goto v_reusejp_2771_;
}
else
{
lean_object* v_reuseFailAlloc_2773_; 
v_reuseFailAlloc_2773_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2773_, 0, v___x_2769_);
lean_ctor_set(v_reuseFailAlloc_2773_, 1, v_v_2764_);
lean_ctor_set(v_reuseFailAlloc_2773_, 2, v___x_2770_);
v___x_2772_ = v_reuseFailAlloc_2773_;
goto v_reusejp_2771_;
}
v_reusejp_2771_:
{
return v___x_2772_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_divConst___boxed(lean_object* v_p_2775_, lean_object* v_a_2776_){
_start:
{
lean_object* v_res_2777_; 
v_res_2777_ = l_Lean_Grind_CommRing_Poly_divConst(v_p_2775_, v_a_2776_);
lean_dec(v_a_2776_);
return v_res_2777_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_maxDegreeOf_go(lean_object* v_x_2778_, lean_object* v_p_2779_, lean_object* v_max_2780_){
_start:
{
if (lean_obj_tag(v_p_2779_) == 0)
{
return v_max_2780_;
}
else
{
lean_object* v_v_2781_; lean_object* v_p_2782_; lean_object* v___x_2783_; uint8_t v___x_2784_; 
v_v_2781_ = lean_ctor_get(v_p_2779_, 1);
v_p_2782_ = lean_ctor_get(v_p_2779_, 2);
v___x_2783_ = l_Lean_Grind_CommRing_Mon_degreeOf(v_v_2781_, v_x_2778_);
v___x_2784_ = lean_nat_dec_le(v_max_2780_, v___x_2783_);
if (v___x_2784_ == 0)
{
lean_dec(v___x_2783_);
v_p_2779_ = v_p_2782_;
goto _start;
}
else
{
lean_dec(v_max_2780_);
v_p_2779_ = v_p_2782_;
v_max_2780_ = v___x_2783_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_maxDegreeOf_go___boxed(lean_object* v_x_2787_, lean_object* v_p_2788_, lean_object* v_max_2789_){
_start:
{
lean_object* v_res_2790_; 
v_res_2790_ = l_Lean_Grind_CommRing_Poly_maxDegreeOf_go(v_x_2787_, v_p_2788_, v_max_2789_);
lean_dec_ref(v_p_2788_);
lean_dec(v_x_2787_);
return v_res_2790_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_maxDegreeOf(lean_object* v_p_2791_, lean_object* v_x_2792_){
_start:
{
lean_object* v___x_2793_; lean_object* v___x_2794_; 
v___x_2793_ = lean_unsigned_to_nat(0u);
v___x_2794_ = l_Lean_Grind_CommRing_Poly_maxDegreeOf_go(v_x_2792_, v_p_2791_, v___x_2793_);
return v___x_2794_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_maxDegreeOf___boxed(lean_object* v_p_2795_, lean_object* v_x_2796_){
_start:
{
lean_object* v_res_2797_; 
v_res_2797_ = l_Lean_Grind_CommRing_Poly_maxDegreeOf(v_p_2795_, v_x_2796_);
lean_dec(v_x_2796_);
lean_dec_ref(v_p_2795_);
return v_res_2797_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Expr_toPoly_match__3_splitter___redArg(lean_object* v_x_2798_, lean_object* v_h__1_2799_, lean_object* v_h__2_2800_, lean_object* v_h__3_2801_, lean_object* v_h__4_2802_, lean_object* v_h__5_2803_, lean_object* v_h__6_2804_, lean_object* v_h__7_2805_, lean_object* v_h__8_2806_, lean_object* v_h__9_2807_){
_start:
{
switch(lean_obj_tag(v_x_2798_))
{
case 0:
{
lean_object* v_k_2808_; lean_object* v___x_2809_; 
lean_dec(v_h__9_2807_);
lean_dec(v_h__8_2806_);
lean_dec(v_h__7_2805_);
lean_dec(v_h__6_2804_);
lean_dec(v_h__5_2803_);
lean_dec(v_h__4_2802_);
lean_dec(v_h__3_2801_);
lean_dec(v_h__2_2800_);
v_k_2808_ = lean_ctor_get(v_x_2798_, 0);
lean_inc(v_k_2808_);
lean_dec_ref_known(v_x_2798_, 1);
v___x_2809_ = lean_apply_1(v_h__1_2799_, v_k_2808_);
return v___x_2809_;
}
case 1:
{
lean_object* v_k_2810_; lean_object* v___x_2811_; 
lean_dec(v_h__9_2807_);
lean_dec(v_h__8_2806_);
lean_dec(v_h__7_2805_);
lean_dec(v_h__6_2804_);
lean_dec(v_h__5_2803_);
lean_dec(v_h__4_2802_);
lean_dec(v_h__2_2800_);
lean_dec(v_h__1_2799_);
v_k_2810_ = lean_ctor_get(v_x_2798_, 0);
lean_inc(v_k_2810_);
lean_dec_ref_known(v_x_2798_, 1);
v___x_2811_ = lean_apply_1(v_h__3_2801_, v_k_2810_);
return v___x_2811_;
}
case 2:
{
lean_object* v_k_2812_; lean_object* v___x_2813_; 
lean_dec(v_h__9_2807_);
lean_dec(v_h__8_2806_);
lean_dec(v_h__7_2805_);
lean_dec(v_h__6_2804_);
lean_dec(v_h__5_2803_);
lean_dec(v_h__4_2802_);
lean_dec(v_h__3_2801_);
lean_dec(v_h__1_2799_);
v_k_2812_ = lean_ctor_get(v_x_2798_, 0);
lean_inc(v_k_2812_);
lean_dec_ref_known(v_x_2798_, 1);
v___x_2813_ = lean_apply_1(v_h__2_2800_, v_k_2812_);
return v___x_2813_;
}
case 3:
{
lean_object* v_i_2814_; lean_object* v___x_2815_; 
lean_dec(v_h__9_2807_);
lean_dec(v_h__8_2806_);
lean_dec(v_h__7_2805_);
lean_dec(v_h__6_2804_);
lean_dec(v_h__5_2803_);
lean_dec(v_h__3_2801_);
lean_dec(v_h__2_2800_);
lean_dec(v_h__1_2799_);
v_i_2814_ = lean_ctor_get(v_x_2798_, 0);
lean_inc(v_i_2814_);
lean_dec_ref_known(v_x_2798_, 1);
v___x_2815_ = lean_apply_1(v_h__4_2802_, v_i_2814_);
return v___x_2815_;
}
case 4:
{
lean_object* v_a_2816_; lean_object* v___x_2817_; 
lean_dec(v_h__9_2807_);
lean_dec(v_h__8_2806_);
lean_dec(v_h__6_2804_);
lean_dec(v_h__5_2803_);
lean_dec(v_h__4_2802_);
lean_dec(v_h__3_2801_);
lean_dec(v_h__2_2800_);
lean_dec(v_h__1_2799_);
v_a_2816_ = lean_ctor_get(v_x_2798_, 0);
lean_inc_ref(v_a_2816_);
lean_dec_ref_known(v_x_2798_, 1);
v___x_2817_ = lean_apply_1(v_h__7_2805_, v_a_2816_);
return v___x_2817_;
}
case 5:
{
lean_object* v_a_2818_; lean_object* v_b_2819_; lean_object* v___x_2820_; 
lean_dec(v_h__9_2807_);
lean_dec(v_h__8_2806_);
lean_dec(v_h__7_2805_);
lean_dec(v_h__6_2804_);
lean_dec(v_h__4_2802_);
lean_dec(v_h__3_2801_);
lean_dec(v_h__2_2800_);
lean_dec(v_h__1_2799_);
v_a_2818_ = lean_ctor_get(v_x_2798_, 0);
lean_inc_ref(v_a_2818_);
v_b_2819_ = lean_ctor_get(v_x_2798_, 1);
lean_inc_ref(v_b_2819_);
lean_dec_ref_known(v_x_2798_, 2);
v___x_2820_ = lean_apply_2(v_h__5_2803_, v_a_2818_, v_b_2819_);
return v___x_2820_;
}
case 6:
{
lean_object* v_a_2821_; lean_object* v_b_2822_; lean_object* v___x_2823_; 
lean_dec(v_h__9_2807_);
lean_dec(v_h__7_2805_);
lean_dec(v_h__6_2804_);
lean_dec(v_h__5_2803_);
lean_dec(v_h__4_2802_);
lean_dec(v_h__3_2801_);
lean_dec(v_h__2_2800_);
lean_dec(v_h__1_2799_);
v_a_2821_ = lean_ctor_get(v_x_2798_, 0);
lean_inc_ref(v_a_2821_);
v_b_2822_ = lean_ctor_get(v_x_2798_, 1);
lean_inc_ref(v_b_2822_);
lean_dec_ref_known(v_x_2798_, 2);
v___x_2823_ = lean_apply_2(v_h__8_2806_, v_a_2821_, v_b_2822_);
return v___x_2823_;
}
case 7:
{
lean_object* v_a_2824_; lean_object* v_b_2825_; lean_object* v___x_2826_; 
lean_dec(v_h__9_2807_);
lean_dec(v_h__8_2806_);
lean_dec(v_h__7_2805_);
lean_dec(v_h__5_2803_);
lean_dec(v_h__4_2802_);
lean_dec(v_h__3_2801_);
lean_dec(v_h__2_2800_);
lean_dec(v_h__1_2799_);
v_a_2824_ = lean_ctor_get(v_x_2798_, 0);
lean_inc_ref(v_a_2824_);
v_b_2825_ = lean_ctor_get(v_x_2798_, 1);
lean_inc_ref(v_b_2825_);
lean_dec_ref_known(v_x_2798_, 2);
v___x_2826_ = lean_apply_2(v_h__6_2804_, v_a_2824_, v_b_2825_);
return v___x_2826_;
}
default: 
{
lean_object* v_a_2827_; lean_object* v_k_2828_; lean_object* v___x_2829_; 
lean_dec(v_h__8_2806_);
lean_dec(v_h__7_2805_);
lean_dec(v_h__6_2804_);
lean_dec(v_h__5_2803_);
lean_dec(v_h__4_2802_);
lean_dec(v_h__3_2801_);
lean_dec(v_h__2_2800_);
lean_dec(v_h__1_2799_);
v_a_2827_ = lean_ctor_get(v_x_2798_, 0);
lean_inc_ref(v_a_2827_);
v_k_2828_ = lean_ctor_get(v_x_2798_, 1);
lean_inc(v_k_2828_);
lean_dec_ref_known(v_x_2798_, 2);
v___x_2829_ = lean_apply_2(v_h__9_2807_, v_a_2827_, v_k_2828_);
return v___x_2829_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Expr_toPoly_match__3_splitter(lean_object* v_motive_2830_, lean_object* v_x_2831_, lean_object* v_h__1_2832_, lean_object* v_h__2_2833_, lean_object* v_h__3_2834_, lean_object* v_h__4_2835_, lean_object* v_h__5_2836_, lean_object* v_h__6_2837_, lean_object* v_h__7_2838_, lean_object* v_h__8_2839_, lean_object* v_h__9_2840_){
_start:
{
switch(lean_obj_tag(v_x_2831_))
{
case 0:
{
lean_object* v_k_2841_; lean_object* v___x_2842_; 
lean_dec(v_h__9_2840_);
lean_dec(v_h__8_2839_);
lean_dec(v_h__7_2838_);
lean_dec(v_h__6_2837_);
lean_dec(v_h__5_2836_);
lean_dec(v_h__4_2835_);
lean_dec(v_h__3_2834_);
lean_dec(v_h__2_2833_);
v_k_2841_ = lean_ctor_get(v_x_2831_, 0);
lean_inc(v_k_2841_);
lean_dec_ref_known(v_x_2831_, 1);
v___x_2842_ = lean_apply_1(v_h__1_2832_, v_k_2841_);
return v___x_2842_;
}
case 1:
{
lean_object* v_k_2843_; lean_object* v___x_2844_; 
lean_dec(v_h__9_2840_);
lean_dec(v_h__8_2839_);
lean_dec(v_h__7_2838_);
lean_dec(v_h__6_2837_);
lean_dec(v_h__5_2836_);
lean_dec(v_h__4_2835_);
lean_dec(v_h__2_2833_);
lean_dec(v_h__1_2832_);
v_k_2843_ = lean_ctor_get(v_x_2831_, 0);
lean_inc(v_k_2843_);
lean_dec_ref_known(v_x_2831_, 1);
v___x_2844_ = lean_apply_1(v_h__3_2834_, v_k_2843_);
return v___x_2844_;
}
case 2:
{
lean_object* v_k_2845_; lean_object* v___x_2846_; 
lean_dec(v_h__9_2840_);
lean_dec(v_h__8_2839_);
lean_dec(v_h__7_2838_);
lean_dec(v_h__6_2837_);
lean_dec(v_h__5_2836_);
lean_dec(v_h__4_2835_);
lean_dec(v_h__3_2834_);
lean_dec(v_h__1_2832_);
v_k_2845_ = lean_ctor_get(v_x_2831_, 0);
lean_inc(v_k_2845_);
lean_dec_ref_known(v_x_2831_, 1);
v___x_2846_ = lean_apply_1(v_h__2_2833_, v_k_2845_);
return v___x_2846_;
}
case 3:
{
lean_object* v_i_2847_; lean_object* v___x_2848_; 
lean_dec(v_h__9_2840_);
lean_dec(v_h__8_2839_);
lean_dec(v_h__7_2838_);
lean_dec(v_h__6_2837_);
lean_dec(v_h__5_2836_);
lean_dec(v_h__3_2834_);
lean_dec(v_h__2_2833_);
lean_dec(v_h__1_2832_);
v_i_2847_ = lean_ctor_get(v_x_2831_, 0);
lean_inc(v_i_2847_);
lean_dec_ref_known(v_x_2831_, 1);
v___x_2848_ = lean_apply_1(v_h__4_2835_, v_i_2847_);
return v___x_2848_;
}
case 4:
{
lean_object* v_a_2849_; lean_object* v___x_2850_; 
lean_dec(v_h__9_2840_);
lean_dec(v_h__8_2839_);
lean_dec(v_h__6_2837_);
lean_dec(v_h__5_2836_);
lean_dec(v_h__4_2835_);
lean_dec(v_h__3_2834_);
lean_dec(v_h__2_2833_);
lean_dec(v_h__1_2832_);
v_a_2849_ = lean_ctor_get(v_x_2831_, 0);
lean_inc_ref(v_a_2849_);
lean_dec_ref_known(v_x_2831_, 1);
v___x_2850_ = lean_apply_1(v_h__7_2838_, v_a_2849_);
return v___x_2850_;
}
case 5:
{
lean_object* v_a_2851_; lean_object* v_b_2852_; lean_object* v___x_2853_; 
lean_dec(v_h__9_2840_);
lean_dec(v_h__8_2839_);
lean_dec(v_h__7_2838_);
lean_dec(v_h__6_2837_);
lean_dec(v_h__4_2835_);
lean_dec(v_h__3_2834_);
lean_dec(v_h__2_2833_);
lean_dec(v_h__1_2832_);
v_a_2851_ = lean_ctor_get(v_x_2831_, 0);
lean_inc_ref(v_a_2851_);
v_b_2852_ = lean_ctor_get(v_x_2831_, 1);
lean_inc_ref(v_b_2852_);
lean_dec_ref_known(v_x_2831_, 2);
v___x_2853_ = lean_apply_2(v_h__5_2836_, v_a_2851_, v_b_2852_);
return v___x_2853_;
}
case 6:
{
lean_object* v_a_2854_; lean_object* v_b_2855_; lean_object* v___x_2856_; 
lean_dec(v_h__9_2840_);
lean_dec(v_h__7_2838_);
lean_dec(v_h__6_2837_);
lean_dec(v_h__5_2836_);
lean_dec(v_h__4_2835_);
lean_dec(v_h__3_2834_);
lean_dec(v_h__2_2833_);
lean_dec(v_h__1_2832_);
v_a_2854_ = lean_ctor_get(v_x_2831_, 0);
lean_inc_ref(v_a_2854_);
v_b_2855_ = lean_ctor_get(v_x_2831_, 1);
lean_inc_ref(v_b_2855_);
lean_dec_ref_known(v_x_2831_, 2);
v___x_2856_ = lean_apply_2(v_h__8_2839_, v_a_2854_, v_b_2855_);
return v___x_2856_;
}
case 7:
{
lean_object* v_a_2857_; lean_object* v_b_2858_; lean_object* v___x_2859_; 
lean_dec(v_h__9_2840_);
lean_dec(v_h__8_2839_);
lean_dec(v_h__7_2838_);
lean_dec(v_h__5_2836_);
lean_dec(v_h__4_2835_);
lean_dec(v_h__3_2834_);
lean_dec(v_h__2_2833_);
lean_dec(v_h__1_2832_);
v_a_2857_ = lean_ctor_get(v_x_2831_, 0);
lean_inc_ref(v_a_2857_);
v_b_2858_ = lean_ctor_get(v_x_2831_, 1);
lean_inc_ref(v_b_2858_);
lean_dec_ref_known(v_x_2831_, 2);
v___x_2859_ = lean_apply_2(v_h__6_2837_, v_a_2857_, v_b_2858_);
return v___x_2859_;
}
default: 
{
lean_object* v_a_2860_; lean_object* v_k_2861_; lean_object* v___x_2862_; 
lean_dec(v_h__8_2839_);
lean_dec(v_h__7_2838_);
lean_dec(v_h__6_2837_);
lean_dec(v_h__5_2836_);
lean_dec(v_h__4_2835_);
lean_dec(v_h__3_2834_);
lean_dec(v_h__2_2833_);
lean_dec(v_h__1_2832_);
v_a_2860_ = lean_ctor_get(v_x_2831_, 0);
lean_inc_ref(v_a_2860_);
v_k_2861_ = lean_ctor_get(v_x_2831_, 1);
lean_inc(v_k_2861_);
lean_dec_ref_known(v_x_2831_, 2);
v___x_2862_ = lean_apply_2(v_h__9_2840_, v_a_2860_, v_k_2861_);
return v___x_2862_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Expr_toPoly_match__1_splitter___redArg(lean_object* v_a_2863_, lean_object* v_h__1_2864_, lean_object* v_h__2_2865_, lean_object* v_h__3_2866_, lean_object* v_h__4_2867_, lean_object* v_h__5_2868_){
_start:
{
switch(lean_obj_tag(v_a_2863_))
{
case 0:
{
lean_object* v_k_2869_; lean_object* v___x_2870_; 
lean_dec(v_h__5_2868_);
lean_dec(v_h__4_2867_);
lean_dec(v_h__3_2866_);
lean_dec(v_h__2_2865_);
v_k_2869_ = lean_ctor_get(v_a_2863_, 0);
lean_inc(v_k_2869_);
lean_dec_ref_known(v_a_2863_, 1);
v___x_2870_ = lean_apply_1(v_h__1_2864_, v_k_2869_);
return v___x_2870_;
}
case 1:
{
lean_object* v_k_2871_; lean_object* v___x_2872_; 
lean_dec(v_h__5_2868_);
lean_dec(v_h__4_2867_);
lean_dec(v_h__2_2865_);
lean_dec(v_h__1_2864_);
v_k_2871_ = lean_ctor_get(v_a_2863_, 0);
lean_inc(v_k_2871_);
lean_dec_ref_known(v_a_2863_, 1);
v___x_2872_ = lean_apply_1(v_h__3_2866_, v_k_2871_);
return v___x_2872_;
}
case 2:
{
lean_object* v_k_2873_; lean_object* v___x_2874_; 
lean_dec(v_h__5_2868_);
lean_dec(v_h__4_2867_);
lean_dec(v_h__3_2866_);
lean_dec(v_h__1_2864_);
v_k_2873_ = lean_ctor_get(v_a_2863_, 0);
lean_inc(v_k_2873_);
lean_dec_ref_known(v_a_2863_, 1);
v___x_2874_ = lean_apply_1(v_h__2_2865_, v_k_2873_);
return v___x_2874_;
}
case 3:
{
lean_object* v_i_2875_; lean_object* v___x_2876_; 
lean_dec(v_h__5_2868_);
lean_dec(v_h__3_2866_);
lean_dec(v_h__2_2865_);
lean_dec(v_h__1_2864_);
v_i_2875_ = lean_ctor_get(v_a_2863_, 0);
lean_inc(v_i_2875_);
lean_dec_ref_known(v_a_2863_, 1);
v___x_2876_ = lean_apply_1(v_h__4_2867_, v_i_2875_);
return v___x_2876_;
}
default: 
{
lean_object* v___x_2877_; 
lean_dec(v_h__4_2867_);
lean_dec(v_h__3_2866_);
lean_dec(v_h__2_2865_);
lean_dec(v_h__1_2864_);
v___x_2877_ = lean_apply_5(v_h__5_2868_, v_a_2863_, lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_2877_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Expr_toPoly_match__1_splitter(lean_object* v_motive_2878_, lean_object* v_a_2879_, lean_object* v_h__1_2880_, lean_object* v_h__2_2881_, lean_object* v_h__3_2882_, lean_object* v_h__4_2883_, lean_object* v_h__5_2884_){
_start:
{
switch(lean_obj_tag(v_a_2879_))
{
case 0:
{
lean_object* v_k_2885_; lean_object* v___x_2886_; 
lean_dec(v_h__5_2884_);
lean_dec(v_h__4_2883_);
lean_dec(v_h__3_2882_);
lean_dec(v_h__2_2881_);
v_k_2885_ = lean_ctor_get(v_a_2879_, 0);
lean_inc(v_k_2885_);
lean_dec_ref_known(v_a_2879_, 1);
v___x_2886_ = lean_apply_1(v_h__1_2880_, v_k_2885_);
return v___x_2886_;
}
case 1:
{
lean_object* v_k_2887_; lean_object* v___x_2888_; 
lean_dec(v_h__5_2884_);
lean_dec(v_h__4_2883_);
lean_dec(v_h__2_2881_);
lean_dec(v_h__1_2880_);
v_k_2887_ = lean_ctor_get(v_a_2879_, 0);
lean_inc(v_k_2887_);
lean_dec_ref_known(v_a_2879_, 1);
v___x_2888_ = lean_apply_1(v_h__3_2882_, v_k_2887_);
return v___x_2888_;
}
case 2:
{
lean_object* v_k_2889_; lean_object* v___x_2890_; 
lean_dec(v_h__5_2884_);
lean_dec(v_h__4_2883_);
lean_dec(v_h__3_2882_);
lean_dec(v_h__1_2880_);
v_k_2889_ = lean_ctor_get(v_a_2879_, 0);
lean_inc(v_k_2889_);
lean_dec_ref_known(v_a_2879_, 1);
v___x_2890_ = lean_apply_1(v_h__2_2881_, v_k_2889_);
return v___x_2890_;
}
case 3:
{
lean_object* v_i_2891_; lean_object* v___x_2892_; 
lean_dec(v_h__5_2884_);
lean_dec(v_h__3_2882_);
lean_dec(v_h__2_2881_);
lean_dec(v_h__1_2880_);
v_i_2891_ = lean_ctor_get(v_a_2879_, 0);
lean_inc(v_i_2891_);
lean_dec_ref_known(v_a_2879_, 1);
v___x_2892_ = lean_apply_1(v_h__4_2883_, v_i_2891_);
return v___x_2892_;
}
default: 
{
lean_object* v___x_2893_; 
lean_dec(v_h__4_2883_);
lean_dec(v_h__3_2882_);
lean_dec(v_h__2_2881_);
lean_dec(v_h__1_2880_);
v___x_2893_ = lean_apply_5(v_h__5_2884_, v_a_2879_, lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_2893_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_toPoly__nc(lean_object* v_x_2894_){
_start:
{
switch(lean_obj_tag(v_x_2894_))
{
case 0:
{
lean_object* v_k_2895_; lean_object* v___x_2897_; uint8_t v_isShared_2898_; uint8_t v_isSharedCheck_2902_; 
v_k_2895_ = lean_ctor_get(v_x_2894_, 0);
v_isSharedCheck_2902_ = !lean_is_exclusive(v_x_2894_);
if (v_isSharedCheck_2902_ == 0)
{
v___x_2897_ = v_x_2894_;
v_isShared_2898_ = v_isSharedCheck_2902_;
goto v_resetjp_2896_;
}
else
{
lean_inc(v_k_2895_);
lean_dec(v_x_2894_);
v___x_2897_ = lean_box(0);
v_isShared_2898_ = v_isSharedCheck_2902_;
goto v_resetjp_2896_;
}
v_resetjp_2896_:
{
lean_object* v___x_2900_; 
if (v_isShared_2898_ == 0)
{
v___x_2900_ = v___x_2897_;
goto v_reusejp_2899_;
}
else
{
lean_object* v_reuseFailAlloc_2901_; 
v_reuseFailAlloc_2901_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2901_, 0, v_k_2895_);
v___x_2900_ = v_reuseFailAlloc_2901_;
goto v_reusejp_2899_;
}
v_reusejp_2899_:
{
return v___x_2900_;
}
}
}
case 1:
{
lean_object* v_k_2903_; lean_object* v___x_2905_; uint8_t v_isShared_2906_; uint8_t v_isSharedCheck_2911_; 
v_k_2903_ = lean_ctor_get(v_x_2894_, 0);
v_isSharedCheck_2911_ = !lean_is_exclusive(v_x_2894_);
if (v_isSharedCheck_2911_ == 0)
{
v___x_2905_ = v_x_2894_;
v_isShared_2906_ = v_isSharedCheck_2911_;
goto v_resetjp_2904_;
}
else
{
lean_inc(v_k_2903_);
lean_dec(v_x_2894_);
v___x_2905_ = lean_box(0);
v_isShared_2906_ = v_isSharedCheck_2911_;
goto v_resetjp_2904_;
}
v_resetjp_2904_:
{
lean_object* v___x_2907_; lean_object* v___x_2909_; 
v___x_2907_ = lean_nat_to_int(v_k_2903_);
if (v_isShared_2906_ == 0)
{
lean_ctor_set_tag(v___x_2905_, 0);
lean_ctor_set(v___x_2905_, 0, v___x_2907_);
v___x_2909_ = v___x_2905_;
goto v_reusejp_2908_;
}
else
{
lean_object* v_reuseFailAlloc_2910_; 
v_reuseFailAlloc_2910_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2910_, 0, v___x_2907_);
v___x_2909_ = v_reuseFailAlloc_2910_;
goto v_reusejp_2908_;
}
v_reusejp_2908_:
{
return v___x_2909_;
}
}
}
case 2:
{
lean_object* v_k_2912_; lean_object* v___x_2914_; uint8_t v_isShared_2915_; uint8_t v_isSharedCheck_2919_; 
v_k_2912_ = lean_ctor_get(v_x_2894_, 0);
v_isSharedCheck_2919_ = !lean_is_exclusive(v_x_2894_);
if (v_isSharedCheck_2919_ == 0)
{
v___x_2914_ = v_x_2894_;
v_isShared_2915_ = v_isSharedCheck_2919_;
goto v_resetjp_2913_;
}
else
{
lean_inc(v_k_2912_);
lean_dec(v_x_2894_);
v___x_2914_ = lean_box(0);
v_isShared_2915_ = v_isSharedCheck_2919_;
goto v_resetjp_2913_;
}
v_resetjp_2913_:
{
lean_object* v___x_2917_; 
if (v_isShared_2915_ == 0)
{
lean_ctor_set_tag(v___x_2914_, 0);
v___x_2917_ = v___x_2914_;
goto v_reusejp_2916_;
}
else
{
lean_object* v_reuseFailAlloc_2918_; 
v_reuseFailAlloc_2918_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2918_, 0, v_k_2912_);
v___x_2917_ = v_reuseFailAlloc_2918_;
goto v_reusejp_2916_;
}
v_reusejp_2916_:
{
return v___x_2917_;
}
}
}
case 3:
{
lean_object* v_i_2920_; lean_object* v___x_2921_; 
v_i_2920_ = lean_ctor_get(v_x_2894_, 0);
lean_inc(v_i_2920_);
lean_dec_ref_known(v_x_2894_, 1);
v___x_2921_ = l_Lean_Grind_CommRing_Poly_ofVar(v_i_2920_);
return v___x_2921_;
}
case 4:
{
lean_object* v_a_2922_; lean_object* v___x_2923_; lean_object* v___x_2924_; lean_object* v___x_2925_; 
v_a_2922_ = lean_ctor_get(v_x_2894_, 0);
lean_inc_ref(v_a_2922_);
lean_dec_ref_known(v_x_2894_, 1);
v___x_2923_ = lean_obj_once(&l_Lean_Grind_CommRing_Expr_toPoly___closed__0, &l_Lean_Grind_CommRing_Expr_toPoly___closed__0_once, _init_l_Lean_Grind_CommRing_Expr_toPoly___closed__0);
v___x_2924_ = l_Lean_Grind_CommRing_Expr_toPoly__nc(v_a_2922_);
v___x_2925_ = l_Lean_Grind_CommRing_Poly_mulConst(v___x_2923_, v___x_2924_);
return v___x_2925_;
}
case 5:
{
lean_object* v_a_2926_; lean_object* v_b_2927_; lean_object* v___x_2928_; lean_object* v___x_2929_; lean_object* v___x_2930_; 
v_a_2926_ = lean_ctor_get(v_x_2894_, 0);
lean_inc_ref(v_a_2926_);
v_b_2927_ = lean_ctor_get(v_x_2894_, 1);
lean_inc_ref(v_b_2927_);
lean_dec_ref_known(v_x_2894_, 2);
v___x_2928_ = l_Lean_Grind_CommRing_Expr_toPoly__nc(v_a_2926_);
v___x_2929_ = l_Lean_Grind_CommRing_Expr_toPoly__nc(v_b_2927_);
v___x_2930_ = l_Lean_Grind_CommRing_Poly_combine(v___x_2928_, v___x_2929_);
return v___x_2930_;
}
case 6:
{
lean_object* v_a_2931_; lean_object* v_b_2932_; lean_object* v___x_2933_; lean_object* v___x_2934_; lean_object* v___x_2935_; lean_object* v___x_2936_; lean_object* v___x_2937_; 
v_a_2931_ = lean_ctor_get(v_x_2894_, 0);
lean_inc_ref(v_a_2931_);
v_b_2932_ = lean_ctor_get(v_x_2894_, 1);
lean_inc_ref(v_b_2932_);
lean_dec_ref_known(v_x_2894_, 2);
v___x_2933_ = l_Lean_Grind_CommRing_Expr_toPoly__nc(v_a_2931_);
v___x_2934_ = lean_obj_once(&l_Lean_Grind_CommRing_Expr_toPoly___closed__0, &l_Lean_Grind_CommRing_Expr_toPoly___closed__0_once, _init_l_Lean_Grind_CommRing_Expr_toPoly___closed__0);
v___x_2935_ = l_Lean_Grind_CommRing_Expr_toPoly__nc(v_b_2932_);
v___x_2936_ = l_Lean_Grind_CommRing_Poly_mulConst(v___x_2934_, v___x_2935_);
v___x_2937_ = l_Lean_Grind_CommRing_Poly_combine(v___x_2933_, v___x_2936_);
return v___x_2937_;
}
case 7:
{
lean_object* v_a_2938_; lean_object* v_b_2939_; lean_object* v___x_2940_; lean_object* v___x_2941_; lean_object* v___x_2942_; 
v_a_2938_ = lean_ctor_get(v_x_2894_, 0);
lean_inc_ref(v_a_2938_);
v_b_2939_ = lean_ctor_get(v_x_2894_, 1);
lean_inc_ref(v_b_2939_);
lean_dec_ref_known(v_x_2894_, 2);
v___x_2940_ = l_Lean_Grind_CommRing_Expr_toPoly__nc(v_a_2938_);
v___x_2941_ = l_Lean_Grind_CommRing_Expr_toPoly__nc(v_b_2939_);
v___x_2942_ = l_Lean_Grind_CommRing_Poly_mul__nc(v___x_2940_, v___x_2941_);
return v___x_2942_;
}
default: 
{
lean_object* v_a_2943_; lean_object* v_k_2944_; lean_object* v___x_2946_; uint8_t v_isShared_2947_; uint8_t v_isSharedCheck_2976_; 
v_a_2943_ = lean_ctor_get(v_x_2894_, 0);
v_k_2944_ = lean_ctor_get(v_x_2894_, 1);
v_isSharedCheck_2976_ = !lean_is_exclusive(v_x_2894_);
if (v_isSharedCheck_2976_ == 0)
{
v___x_2946_ = v_x_2894_;
v_isShared_2947_ = v_isSharedCheck_2976_;
goto v_resetjp_2945_;
}
else
{
lean_inc(v_k_2944_);
lean_inc(v_a_2943_);
lean_dec(v_x_2894_);
v___x_2946_ = lean_box(0);
v_isShared_2947_ = v_isSharedCheck_2976_;
goto v_resetjp_2945_;
}
v_resetjp_2945_:
{
lean_object* v_n_2949_; lean_object* v___x_2952_; uint8_t v___x_2953_; 
v___x_2952_ = lean_unsigned_to_nat(0u);
v___x_2953_ = lean_nat_dec_eq(v_k_2944_, v___x_2952_);
if (v___x_2953_ == 0)
{
switch(lean_obj_tag(v_a_2943_))
{
case 0:
{
lean_object* v_k_2954_; 
lean_del_object(v___x_2946_);
v_k_2954_ = lean_ctor_get(v_a_2943_, 0);
lean_inc(v_k_2954_);
lean_dec_ref_known(v_a_2943_, 1);
v_n_2949_ = v_k_2954_;
goto v___jp_2948_;
}
case 1:
{
lean_object* v_k_2955_; lean_object* v___x_2957_; uint8_t v_isShared_2958_; uint8_t v_isSharedCheck_2964_; 
lean_del_object(v___x_2946_);
v_k_2955_ = lean_ctor_get(v_a_2943_, 0);
v_isSharedCheck_2964_ = !lean_is_exclusive(v_a_2943_);
if (v_isSharedCheck_2964_ == 0)
{
v___x_2957_ = v_a_2943_;
v_isShared_2958_ = v_isSharedCheck_2964_;
goto v_resetjp_2956_;
}
else
{
lean_inc(v_k_2955_);
lean_dec(v_a_2943_);
v___x_2957_ = lean_box(0);
v_isShared_2958_ = v_isSharedCheck_2964_;
goto v_resetjp_2956_;
}
v_resetjp_2956_:
{
lean_object* v___x_2959_; lean_object* v___x_2960_; lean_object* v___x_2962_; 
v___x_2959_ = lean_nat_to_int(v_k_2955_);
v___x_2960_ = l_Int_pow(v___x_2959_, v_k_2944_);
lean_dec(v_k_2944_);
lean_dec(v___x_2959_);
if (v_isShared_2958_ == 0)
{
lean_ctor_set_tag(v___x_2957_, 0);
lean_ctor_set(v___x_2957_, 0, v___x_2960_);
v___x_2962_ = v___x_2957_;
goto v_reusejp_2961_;
}
else
{
lean_object* v_reuseFailAlloc_2963_; 
v_reuseFailAlloc_2963_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2963_, 0, v___x_2960_);
v___x_2962_ = v_reuseFailAlloc_2963_;
goto v_reusejp_2961_;
}
v_reusejp_2961_:
{
return v___x_2962_;
}
}
}
case 2:
{
lean_object* v_k_2965_; 
lean_del_object(v___x_2946_);
v_k_2965_ = lean_ctor_get(v_a_2943_, 0);
lean_inc(v_k_2965_);
lean_dec_ref_known(v_a_2943_, 1);
v_n_2949_ = v_k_2965_;
goto v___jp_2948_;
}
case 3:
{
lean_object* v_i_2966_; lean_object* v___x_2968_; 
v_i_2966_ = lean_ctor_get(v_a_2943_, 0);
lean_inc(v_i_2966_);
lean_dec_ref_known(v_a_2943_, 1);
if (v_isShared_2947_ == 0)
{
lean_ctor_set_tag(v___x_2946_, 0);
lean_ctor_set(v___x_2946_, 0, v_i_2966_);
v___x_2968_ = v___x_2946_;
goto v_reusejp_2967_;
}
else
{
lean_object* v_reuseFailAlloc_2972_; 
v_reuseFailAlloc_2972_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2972_, 0, v_i_2966_);
lean_ctor_set(v_reuseFailAlloc_2972_, 1, v_k_2944_);
v___x_2968_ = v_reuseFailAlloc_2972_;
goto v_reusejp_2967_;
}
v_reusejp_2967_:
{
lean_object* v___x_2969_; lean_object* v___x_2970_; lean_object* v___x_2971_; 
v___x_2969_ = lean_box(0);
v___x_2970_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2970_, 0, v___x_2968_);
lean_ctor_set(v___x_2970_, 1, v___x_2969_);
v___x_2971_ = l_Lean_Grind_CommRing_Poly_ofMon(v___x_2970_);
return v___x_2971_;
}
}
default: 
{
lean_object* v___x_2973_; lean_object* v___x_2974_; 
lean_del_object(v___x_2946_);
v___x_2973_ = l_Lean_Grind_CommRing_Expr_toPoly__nc(v_a_2943_);
v___x_2974_ = l_Lean_Grind_CommRing_Poly_pow__nc(v___x_2973_, v_k_2944_);
lean_dec(v_k_2944_);
return v___x_2974_;
}
}
}
else
{
lean_object* v___x_2975_; 
lean_del_object(v___x_2946_);
lean_dec(v_k_2944_);
lean_dec_ref(v_a_2943_);
v___x_2975_ = lean_obj_once(&l_Lean_Grind_CommRing_Poly_pow___closed__0, &l_Lean_Grind_CommRing_Poly_pow___closed__0_once, _init_l_Lean_Grind_CommRing_Poly_pow___closed__0);
return v___x_2975_;
}
v___jp_2948_:
{
lean_object* v___x_2950_; lean_object* v___x_2951_; 
v___x_2950_ = l_Int_pow(v_n_2949_, v_k_2944_);
lean_dec(v_k_2944_);
lean_dec(v_n_2949_);
v___x_2951_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2951_, 0, v___x_2950_);
return v___x_2951_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_normEq0(lean_object* v_p_2977_, lean_object* v_c_2978_){
_start:
{
if (lean_obj_tag(v_p_2977_) == 0)
{
lean_object* v_k_2979_; lean_object* v___x_2980_; lean_object* v___x_2981_; lean_object* v___x_2982_; uint8_t v___x_2983_; 
v_k_2979_ = lean_ctor_get(v_p_2977_, 0);
v___x_2980_ = lean_nat_to_int(v_c_2978_);
v___x_2981_ = lean_int_emod(v_k_2979_, v___x_2980_);
lean_dec(v___x_2980_);
v___x_2982_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_2983_ = lean_int_dec_eq(v___x_2981_, v___x_2982_);
lean_dec(v___x_2981_);
if (v___x_2983_ == 0)
{
return v_p_2977_;
}
else
{
lean_object* v___x_2984_; 
lean_dec_ref_known(v_p_2977_, 1);
v___x_2984_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
return v___x_2984_;
}
}
else
{
lean_object* v_k_2985_; lean_object* v_v_2986_; lean_object* v_p_2987_; lean_object* v___x_2989_; uint8_t v_isShared_2990_; uint8_t v_isSharedCheck_3000_; 
v_k_2985_ = lean_ctor_get(v_p_2977_, 0);
v_v_2986_ = lean_ctor_get(v_p_2977_, 1);
v_p_2987_ = lean_ctor_get(v_p_2977_, 2);
v_isSharedCheck_3000_ = !lean_is_exclusive(v_p_2977_);
if (v_isSharedCheck_3000_ == 0)
{
v___x_2989_ = v_p_2977_;
v_isShared_2990_ = v_isSharedCheck_3000_;
goto v_resetjp_2988_;
}
else
{
lean_inc(v_p_2987_);
lean_inc(v_v_2986_);
lean_inc(v_k_2985_);
lean_dec(v_p_2977_);
v___x_2989_ = lean_box(0);
v_isShared_2990_ = v_isSharedCheck_3000_;
goto v_resetjp_2988_;
}
v_resetjp_2988_:
{
lean_object* v___x_2991_; lean_object* v___x_2992_; lean_object* v___x_2993_; uint8_t v___x_2994_; 
lean_inc(v_c_2978_);
v___x_2991_ = lean_nat_to_int(v_c_2978_);
v___x_2992_ = lean_int_emod(v_k_2985_, v___x_2991_);
lean_dec(v___x_2991_);
v___x_2993_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_2994_ = lean_int_dec_eq(v___x_2992_, v___x_2993_);
lean_dec(v___x_2992_);
if (v___x_2994_ == 0)
{
lean_object* v___x_2995_; lean_object* v___x_2997_; 
v___x_2995_ = l_Lean_Grind_CommRing_Poly_normEq0(v_p_2987_, v_c_2978_);
if (v_isShared_2990_ == 0)
{
lean_ctor_set(v___x_2989_, 2, v___x_2995_);
v___x_2997_ = v___x_2989_;
goto v_reusejp_2996_;
}
else
{
lean_object* v_reuseFailAlloc_2998_; 
v_reuseFailAlloc_2998_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2998_, 0, v_k_2985_);
lean_ctor_set(v_reuseFailAlloc_2998_, 1, v_v_2986_);
lean_ctor_set(v_reuseFailAlloc_2998_, 2, v___x_2995_);
v___x_2997_ = v_reuseFailAlloc_2998_;
goto v_reusejp_2996_;
}
v_reusejp_2996_:
{
return v___x_2997_;
}
}
else
{
lean_del_object(v___x_2989_);
lean_dec(v_v_2986_);
lean_dec(v_k_2985_);
v_p_2977_ = v_p_2987_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_addConstC(lean_object* v_p_3001_, lean_object* v_k_3002_, lean_object* v_c_3003_){
_start:
{
if (lean_obj_tag(v_p_3001_) == 0)
{
lean_object* v_k_3004_; lean_object* v___x_3006_; uint8_t v_isShared_3007_; uint8_t v_isSharedCheck_3014_; 
v_k_3004_ = lean_ctor_get(v_p_3001_, 0);
v_isSharedCheck_3014_ = !lean_is_exclusive(v_p_3001_);
if (v_isSharedCheck_3014_ == 0)
{
v___x_3006_ = v_p_3001_;
v_isShared_3007_ = v_isSharedCheck_3014_;
goto v_resetjp_3005_;
}
else
{
lean_inc(v_k_3004_);
lean_dec(v_p_3001_);
v___x_3006_ = lean_box(0);
v_isShared_3007_ = v_isSharedCheck_3014_;
goto v_resetjp_3005_;
}
v_resetjp_3005_:
{
lean_object* v___x_3008_; lean_object* v___x_3009_; lean_object* v___x_3010_; lean_object* v___x_3012_; 
v___x_3008_ = lean_int_add(v_k_3004_, v_k_3002_);
lean_dec(v_k_3004_);
v___x_3009_ = lean_nat_to_int(v_c_3003_);
v___x_3010_ = lean_int_emod(v___x_3008_, v___x_3009_);
lean_dec(v___x_3009_);
lean_dec(v___x_3008_);
if (v_isShared_3007_ == 0)
{
lean_ctor_set(v___x_3006_, 0, v___x_3010_);
v___x_3012_ = v___x_3006_;
goto v_reusejp_3011_;
}
else
{
lean_object* v_reuseFailAlloc_3013_; 
v_reuseFailAlloc_3013_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3013_, 0, v___x_3010_);
v___x_3012_ = v_reuseFailAlloc_3013_;
goto v_reusejp_3011_;
}
v_reusejp_3011_:
{
return v___x_3012_;
}
}
}
else
{
lean_object* v_k_3015_; lean_object* v_v_3016_; lean_object* v_p_3017_; lean_object* v___x_3019_; uint8_t v_isShared_3020_; uint8_t v_isSharedCheck_3025_; 
v_k_3015_ = lean_ctor_get(v_p_3001_, 0);
v_v_3016_ = lean_ctor_get(v_p_3001_, 1);
v_p_3017_ = lean_ctor_get(v_p_3001_, 2);
v_isSharedCheck_3025_ = !lean_is_exclusive(v_p_3001_);
if (v_isSharedCheck_3025_ == 0)
{
v___x_3019_ = v_p_3001_;
v_isShared_3020_ = v_isSharedCheck_3025_;
goto v_resetjp_3018_;
}
else
{
lean_inc(v_p_3017_);
lean_inc(v_v_3016_);
lean_inc(v_k_3015_);
lean_dec(v_p_3001_);
v___x_3019_ = lean_box(0);
v_isShared_3020_ = v_isSharedCheck_3025_;
goto v_resetjp_3018_;
}
v_resetjp_3018_:
{
lean_object* v___x_3021_; lean_object* v___x_3023_; 
v___x_3021_ = l_Lean_Grind_CommRing_Poly_addConstC(v_p_3017_, v_k_3002_, v_c_3003_);
if (v_isShared_3020_ == 0)
{
lean_ctor_set(v___x_3019_, 2, v___x_3021_);
v___x_3023_ = v___x_3019_;
goto v_reusejp_3022_;
}
else
{
lean_object* v_reuseFailAlloc_3024_; 
v_reuseFailAlloc_3024_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3024_, 0, v_k_3015_);
lean_ctor_set(v_reuseFailAlloc_3024_, 1, v_v_3016_);
lean_ctor_set(v_reuseFailAlloc_3024_, 2, v___x_3021_);
v___x_3023_ = v_reuseFailAlloc_3024_;
goto v_reusejp_3022_;
}
v_reusejp_3022_:
{
return v___x_3023_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_addConstC___boxed(lean_object* v_p_3026_, lean_object* v_k_3027_, lean_object* v_c_3028_){
_start:
{
lean_object* v_res_3029_; 
v_res_3029_ = l_Lean_Grind_CommRing_Poly_addConstC(v_p_3026_, v_k_3027_, v_c_3028_);
lean_dec(v_k_3027_);
return v_res_3029_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_insertC_go(lean_object* v_m_3030_, lean_object* v_c_3031_, lean_object* v_k_3032_, lean_object* v_a_3033_){
_start:
{
if (lean_obj_tag(v_a_3033_) == 0)
{
lean_object* v___x_3034_; 
lean_dec(v_c_3031_);
v___x_3034_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3034_, 0, v_k_3032_);
lean_ctor_set(v___x_3034_, 1, v_m_3030_);
lean_ctor_set(v___x_3034_, 2, v_a_3033_);
return v___x_3034_;
}
else
{
lean_object* v_k_3035_; lean_object* v_v_3036_; lean_object* v_p_3037_; uint8_t v___x_3038_; 
v_k_3035_ = lean_ctor_get(v_a_3033_, 0);
v_v_3036_ = lean_ctor_get(v_a_3033_, 1);
v_p_3037_ = lean_ctor_get(v_a_3033_, 2);
v___x_3038_ = l_Lean_Grind_CommRing_Mon_grevlex(v_m_3030_, v_v_3036_);
switch(v___x_3038_)
{
case 0:
{
lean_object* v___x_3040_; uint8_t v_isShared_3041_; uint8_t v_isSharedCheck_3046_; 
lean_inc_ref(v_p_3037_);
lean_inc(v_v_3036_);
lean_inc(v_k_3035_);
v_isSharedCheck_3046_ = !lean_is_exclusive(v_a_3033_);
if (v_isSharedCheck_3046_ == 0)
{
lean_object* v_unused_3047_; lean_object* v_unused_3048_; lean_object* v_unused_3049_; 
v_unused_3047_ = lean_ctor_get(v_a_3033_, 2);
lean_dec(v_unused_3047_);
v_unused_3048_ = lean_ctor_get(v_a_3033_, 1);
lean_dec(v_unused_3048_);
v_unused_3049_ = lean_ctor_get(v_a_3033_, 0);
lean_dec(v_unused_3049_);
v___x_3040_ = v_a_3033_;
v_isShared_3041_ = v_isSharedCheck_3046_;
goto v_resetjp_3039_;
}
else
{
lean_dec(v_a_3033_);
v___x_3040_ = lean_box(0);
v_isShared_3041_ = v_isSharedCheck_3046_;
goto v_resetjp_3039_;
}
v_resetjp_3039_:
{
lean_object* v___x_3042_; lean_object* v___x_3044_; 
v___x_3042_ = l_Lean_Grind_CommRing_Poly_insertC_go(v_m_3030_, v_c_3031_, v_k_3032_, v_p_3037_);
if (v_isShared_3041_ == 0)
{
lean_ctor_set(v___x_3040_, 2, v___x_3042_);
v___x_3044_ = v___x_3040_;
goto v_reusejp_3043_;
}
else
{
lean_object* v_reuseFailAlloc_3045_; 
v_reuseFailAlloc_3045_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3045_, 0, v_k_3035_);
lean_ctor_set(v_reuseFailAlloc_3045_, 1, v_v_3036_);
lean_ctor_set(v_reuseFailAlloc_3045_, 2, v___x_3042_);
v___x_3044_ = v_reuseFailAlloc_3045_;
goto v_reusejp_3043_;
}
v_reusejp_3043_:
{
return v___x_3044_;
}
}
}
case 1:
{
lean_object* v___x_3051_; uint8_t v_isShared_3052_; uint8_t v_isSharedCheck_3061_; 
lean_inc_ref(v_p_3037_);
lean_inc(v_k_3035_);
v_isSharedCheck_3061_ = !lean_is_exclusive(v_a_3033_);
if (v_isSharedCheck_3061_ == 0)
{
lean_object* v_unused_3062_; lean_object* v_unused_3063_; lean_object* v_unused_3064_; 
v_unused_3062_ = lean_ctor_get(v_a_3033_, 2);
lean_dec(v_unused_3062_);
v_unused_3063_ = lean_ctor_get(v_a_3033_, 1);
lean_dec(v_unused_3063_);
v_unused_3064_ = lean_ctor_get(v_a_3033_, 0);
lean_dec(v_unused_3064_);
v___x_3051_ = v_a_3033_;
v_isShared_3052_ = v_isSharedCheck_3061_;
goto v_resetjp_3050_;
}
else
{
lean_dec(v_a_3033_);
v___x_3051_ = lean_box(0);
v_isShared_3052_ = v_isSharedCheck_3061_;
goto v_resetjp_3050_;
}
v_resetjp_3050_:
{
lean_object* v___x_3053_; lean_object* v___x_3054_; lean_object* v_k_x27_x27_3055_; lean_object* v___x_3056_; uint8_t v___x_3057_; 
v___x_3053_ = lean_int_add(v_k_3032_, v_k_3035_);
lean_dec(v_k_3035_);
lean_dec(v_k_3032_);
v___x_3054_ = lean_nat_to_int(v_c_3031_);
v_k_x27_x27_3055_ = lean_int_emod(v___x_3053_, v___x_3054_);
lean_dec(v___x_3054_);
lean_dec(v___x_3053_);
v___x_3056_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_3057_ = lean_int_dec_eq(v_k_x27_x27_3055_, v___x_3056_);
if (v___x_3057_ == 0)
{
lean_object* v___x_3059_; 
if (v_isShared_3052_ == 0)
{
lean_ctor_set(v___x_3051_, 1, v_m_3030_);
lean_ctor_set(v___x_3051_, 0, v_k_x27_x27_3055_);
v___x_3059_ = v___x_3051_;
goto v_reusejp_3058_;
}
else
{
lean_object* v_reuseFailAlloc_3060_; 
v_reuseFailAlloc_3060_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3060_, 0, v_k_x27_x27_3055_);
lean_ctor_set(v_reuseFailAlloc_3060_, 1, v_m_3030_);
lean_ctor_set(v_reuseFailAlloc_3060_, 2, v_p_3037_);
v___x_3059_ = v_reuseFailAlloc_3060_;
goto v_reusejp_3058_;
}
v_reusejp_3058_:
{
return v___x_3059_;
}
}
else
{
lean_dec(v_k_x27_x27_3055_);
lean_del_object(v___x_3051_);
lean_dec(v_m_3030_);
return v_p_3037_;
}
}
}
default: 
{
lean_object* v___x_3065_; 
lean_dec(v_c_3031_);
v___x_3065_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3065_, 0, v_k_3032_);
lean_ctor_set(v___x_3065_, 1, v_m_3030_);
lean_ctor_set(v___x_3065_, 2, v_a_3033_);
return v___x_3065_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_insertC(lean_object* v_k_3066_, lean_object* v_m_3067_, lean_object* v_p_3068_, lean_object* v_c_3069_){
_start:
{
lean_object* v___x_3070_; lean_object* v_k_3071_; lean_object* v___x_3072_; uint8_t v___x_3073_; 
lean_inc(v_c_3069_);
v___x_3070_ = lean_nat_to_int(v_c_3069_);
v_k_3071_ = lean_int_emod(v_k_3066_, v___x_3070_);
lean_dec(v___x_3070_);
v___x_3072_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_3073_ = lean_int_dec_eq(v_k_3071_, v___x_3072_);
if (v___x_3073_ == 0)
{
lean_object* v___x_3074_; 
v___x_3074_ = l_Lean_Grind_CommRing_Poly_insertC_go(v_m_3067_, v_c_3069_, v_k_3071_, v_p_3068_);
return v___x_3074_;
}
else
{
lean_dec(v_k_3071_);
lean_dec(v_c_3069_);
lean_dec(v_m_3067_);
return v_p_3068_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_insertC___boxed(lean_object* v_k_3075_, lean_object* v_m_3076_, lean_object* v_p_3077_, lean_object* v_c_3078_){
_start:
{
lean_object* v_res_3079_; 
v_res_3079_ = l_Lean_Grind_CommRing_Poly_insertC(v_k_3075_, v_m_3076_, v_p_3077_, v_c_3078_);
lean_dec(v_k_3075_);
return v_res_3079_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulConstC_go(lean_object* v_k_3080_, lean_object* v_c_3081_, lean_object* v_a_3082_){
_start:
{
if (lean_obj_tag(v_a_3082_) == 0)
{
lean_object* v_k_3083_; lean_object* v___x_3085_; uint8_t v_isShared_3086_; uint8_t v_isSharedCheck_3093_; 
v_k_3083_ = lean_ctor_get(v_a_3082_, 0);
v_isSharedCheck_3093_ = !lean_is_exclusive(v_a_3082_);
if (v_isSharedCheck_3093_ == 0)
{
v___x_3085_ = v_a_3082_;
v_isShared_3086_ = v_isSharedCheck_3093_;
goto v_resetjp_3084_;
}
else
{
lean_inc(v_k_3083_);
lean_dec(v_a_3082_);
v___x_3085_ = lean_box(0);
v_isShared_3086_ = v_isSharedCheck_3093_;
goto v_resetjp_3084_;
}
v_resetjp_3084_:
{
lean_object* v___x_3087_; lean_object* v___x_3088_; lean_object* v___x_3089_; lean_object* v___x_3091_; 
v___x_3087_ = lean_int_mul(v_k_3080_, v_k_3083_);
lean_dec(v_k_3083_);
v___x_3088_ = lean_nat_to_int(v_c_3081_);
v___x_3089_ = lean_int_emod(v___x_3087_, v___x_3088_);
lean_dec(v___x_3088_);
lean_dec(v___x_3087_);
if (v_isShared_3086_ == 0)
{
lean_ctor_set(v___x_3085_, 0, v___x_3089_);
v___x_3091_ = v___x_3085_;
goto v_reusejp_3090_;
}
else
{
lean_object* v_reuseFailAlloc_3092_; 
v_reuseFailAlloc_3092_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3092_, 0, v___x_3089_);
v___x_3091_ = v_reuseFailAlloc_3092_;
goto v_reusejp_3090_;
}
v_reusejp_3090_:
{
return v___x_3091_;
}
}
}
else
{
lean_object* v_k_3094_; lean_object* v_v_3095_; lean_object* v_p_3096_; lean_object* v___x_3098_; uint8_t v_isShared_3099_; uint8_t v_isSharedCheck_3110_; 
v_k_3094_ = lean_ctor_get(v_a_3082_, 0);
v_v_3095_ = lean_ctor_get(v_a_3082_, 1);
v_p_3096_ = lean_ctor_get(v_a_3082_, 2);
v_isSharedCheck_3110_ = !lean_is_exclusive(v_a_3082_);
if (v_isSharedCheck_3110_ == 0)
{
v___x_3098_ = v_a_3082_;
v_isShared_3099_ = v_isSharedCheck_3110_;
goto v_resetjp_3097_;
}
else
{
lean_inc(v_p_3096_);
lean_inc(v_v_3095_);
lean_inc(v_k_3094_);
lean_dec(v_a_3082_);
v___x_3098_ = lean_box(0);
v_isShared_3099_ = v_isSharedCheck_3110_;
goto v_resetjp_3097_;
}
v_resetjp_3097_:
{
lean_object* v___x_3100_; lean_object* v___x_3101_; lean_object* v_k_3102_; lean_object* v___x_3103_; uint8_t v___x_3104_; 
v___x_3100_ = lean_int_mul(v_k_3080_, v_k_3094_);
lean_dec(v_k_3094_);
lean_inc(v_c_3081_);
v___x_3101_ = lean_nat_to_int(v_c_3081_);
v_k_3102_ = lean_int_emod(v___x_3100_, v___x_3101_);
lean_dec(v___x_3101_);
lean_dec(v___x_3100_);
v___x_3103_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_3104_ = lean_int_dec_eq(v_k_3102_, v___x_3103_);
if (v___x_3104_ == 0)
{
lean_object* v___x_3105_; lean_object* v___x_3107_; 
v___x_3105_ = l_Lean_Grind_CommRing_Poly_mulConstC_go(v_k_3080_, v_c_3081_, v_p_3096_);
if (v_isShared_3099_ == 0)
{
lean_ctor_set(v___x_3098_, 2, v___x_3105_);
lean_ctor_set(v___x_3098_, 0, v_k_3102_);
v___x_3107_ = v___x_3098_;
goto v_reusejp_3106_;
}
else
{
lean_object* v_reuseFailAlloc_3108_; 
v_reuseFailAlloc_3108_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3108_, 0, v_k_3102_);
lean_ctor_set(v_reuseFailAlloc_3108_, 1, v_v_3095_);
lean_ctor_set(v_reuseFailAlloc_3108_, 2, v___x_3105_);
v___x_3107_ = v_reuseFailAlloc_3108_;
goto v_reusejp_3106_;
}
v_reusejp_3106_:
{
return v___x_3107_;
}
}
else
{
lean_dec(v_k_3102_);
lean_del_object(v___x_3098_);
lean_dec(v_v_3095_);
v_a_3082_ = v_p_3096_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulConstC_go___boxed(lean_object* v_k_3111_, lean_object* v_c_3112_, lean_object* v_a_3113_){
_start:
{
lean_object* v_res_3114_; 
v_res_3114_ = l_Lean_Grind_CommRing_Poly_mulConstC_go(v_k_3111_, v_c_3112_, v_a_3113_);
lean_dec(v_k_3111_);
return v_res_3114_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulConstC(lean_object* v_k_3115_, lean_object* v_p_3116_, lean_object* v_c_3117_){
_start:
{
lean_object* v___x_3118_; lean_object* v_k_3119_; lean_object* v___x_3120_; uint8_t v___x_3121_; 
lean_inc(v_c_3117_);
v___x_3118_ = lean_nat_to_int(v_c_3117_);
v_k_3119_ = lean_int_emod(v_k_3115_, v___x_3118_);
lean_dec(v___x_3118_);
v___x_3120_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_3121_ = lean_int_dec_eq(v_k_3119_, v___x_3120_);
if (v___x_3121_ == 0)
{
lean_object* v___x_3122_; uint8_t v___x_3123_; 
v___x_3122_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___x_3123_ = lean_int_dec_eq(v_k_3119_, v___x_3122_);
lean_dec(v_k_3119_);
if (v___x_3123_ == 0)
{
lean_object* v___x_3124_; 
v___x_3124_ = l_Lean_Grind_CommRing_Poly_mulConstC_go(v_k_3115_, v_c_3117_, v_p_3116_);
return v___x_3124_;
}
else
{
lean_dec(v_c_3117_);
return v_p_3116_;
}
}
else
{
lean_object* v___x_3125_; 
lean_dec(v_k_3119_);
lean_dec(v_c_3117_);
lean_dec_ref(v_p_3116_);
v___x_3125_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
return v___x_3125_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulConstC___boxed(lean_object* v_k_3126_, lean_object* v_p_3127_, lean_object* v_c_3128_){
_start:
{
lean_object* v_res_3129_; 
v_res_3129_ = l_Lean_Grind_CommRing_Poly_mulConstC(v_k_3126_, v_p_3127_, v_c_3128_);
lean_dec(v_k_3126_);
return v_res_3129_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMonC_go(lean_object* v_k_3130_, lean_object* v_m_3131_, lean_object* v_c_3132_, lean_object* v_a_3133_){
_start:
{
if (lean_obj_tag(v_a_3133_) == 0)
{
lean_object* v_k_3134_; lean_object* v___x_3135_; lean_object* v___x_3136_; lean_object* v_k_3137_; lean_object* v___x_3138_; uint8_t v___x_3139_; 
v_k_3134_ = lean_ctor_get(v_a_3133_, 0);
lean_inc(v_k_3134_);
lean_dec_ref_known(v_a_3133_, 1);
v___x_3135_ = lean_int_mul(v_k_3130_, v_k_3134_);
lean_dec(v_k_3134_);
v___x_3136_ = lean_nat_to_int(v_c_3132_);
v_k_3137_ = lean_int_emod(v___x_3135_, v___x_3136_);
lean_dec(v___x_3136_);
lean_dec(v___x_3135_);
v___x_3138_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_3139_ = lean_int_dec_eq(v_k_3137_, v___x_3138_);
if (v___x_3139_ == 0)
{
lean_object* v___x_3140_; lean_object* v___x_3141_; 
v___x_3140_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
v___x_3141_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3141_, 0, v_k_3137_);
lean_ctor_set(v___x_3141_, 1, v_m_3131_);
lean_ctor_set(v___x_3141_, 2, v___x_3140_);
return v___x_3141_;
}
else
{
lean_object* v___x_3142_; 
lean_dec(v_k_3137_);
lean_dec(v_m_3131_);
v___x_3142_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
return v___x_3142_;
}
}
else
{
lean_object* v_k_3143_; lean_object* v_v_3144_; lean_object* v_p_3145_; lean_object* v___x_3147_; uint8_t v_isShared_3148_; uint8_t v_isSharedCheck_3160_; 
v_k_3143_ = lean_ctor_get(v_a_3133_, 0);
v_v_3144_ = lean_ctor_get(v_a_3133_, 1);
v_p_3145_ = lean_ctor_get(v_a_3133_, 2);
v_isSharedCheck_3160_ = !lean_is_exclusive(v_a_3133_);
if (v_isSharedCheck_3160_ == 0)
{
v___x_3147_ = v_a_3133_;
v_isShared_3148_ = v_isSharedCheck_3160_;
goto v_resetjp_3146_;
}
else
{
lean_inc(v_p_3145_);
lean_inc(v_v_3144_);
lean_inc(v_k_3143_);
lean_dec(v_a_3133_);
v___x_3147_ = lean_box(0);
v_isShared_3148_ = v_isSharedCheck_3160_;
goto v_resetjp_3146_;
}
v_resetjp_3146_:
{
lean_object* v___x_3149_; lean_object* v___x_3150_; lean_object* v_k_3151_; lean_object* v___x_3152_; uint8_t v___x_3153_; 
v___x_3149_ = lean_int_mul(v_k_3130_, v_k_3143_);
lean_dec(v_k_3143_);
lean_inc(v_c_3132_);
v___x_3150_ = lean_nat_to_int(v_c_3132_);
v_k_3151_ = lean_int_emod(v___x_3149_, v___x_3150_);
lean_dec(v___x_3150_);
lean_dec(v___x_3149_);
v___x_3152_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_3153_ = lean_int_dec_eq(v_k_3151_, v___x_3152_);
if (v___x_3153_ == 0)
{
lean_object* v___x_3154_; lean_object* v___x_3155_; lean_object* v___x_3157_; 
lean_inc(v_m_3131_);
v___x_3154_ = l_Lean_Grind_CommRing_Mon_mul(v_m_3131_, v_v_3144_);
v___x_3155_ = l_Lean_Grind_CommRing_Poly_mulMonC_go(v_k_3130_, v_m_3131_, v_c_3132_, v_p_3145_);
if (v_isShared_3148_ == 0)
{
lean_ctor_set(v___x_3147_, 2, v___x_3155_);
lean_ctor_set(v___x_3147_, 1, v___x_3154_);
lean_ctor_set(v___x_3147_, 0, v_k_3151_);
v___x_3157_ = v___x_3147_;
goto v_reusejp_3156_;
}
else
{
lean_object* v_reuseFailAlloc_3158_; 
v_reuseFailAlloc_3158_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3158_, 0, v_k_3151_);
lean_ctor_set(v_reuseFailAlloc_3158_, 1, v___x_3154_);
lean_ctor_set(v_reuseFailAlloc_3158_, 2, v___x_3155_);
v___x_3157_ = v_reuseFailAlloc_3158_;
goto v_reusejp_3156_;
}
v_reusejp_3156_:
{
return v___x_3157_;
}
}
else
{
lean_dec(v_k_3151_);
lean_del_object(v___x_3147_);
lean_dec(v_v_3144_);
v_a_3133_ = v_p_3145_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMonC_go___boxed(lean_object* v_k_3161_, lean_object* v_m_3162_, lean_object* v_c_3163_, lean_object* v_a_3164_){
_start:
{
lean_object* v_res_3165_; 
v_res_3165_ = l_Lean_Grind_CommRing_Poly_mulMonC_go(v_k_3161_, v_m_3162_, v_c_3163_, v_a_3164_);
lean_dec(v_k_3161_);
return v_res_3165_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMonC(lean_object* v_k_3166_, lean_object* v_m_3167_, lean_object* v_p_3168_, lean_object* v_c_3169_){
_start:
{
lean_object* v___x_3170_; lean_object* v_k_3171_; lean_object* v___x_3172_; uint8_t v___x_3173_; 
lean_inc(v_c_3169_);
v___x_3170_ = lean_nat_to_int(v_c_3169_);
v_k_3171_ = lean_int_emod(v_k_3166_, v___x_3170_);
lean_dec(v___x_3170_);
v___x_3172_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_3173_ = lean_int_dec_eq(v_k_3171_, v___x_3172_);
if (v___x_3173_ == 0)
{
lean_object* v___x_3174_; uint8_t v___x_3175_; 
v___x_3174_ = lean_box(0);
v___x_3175_ = l_Lean_Grind_CommRing_instBEqMon_beq(v_m_3167_, v___x_3174_);
if (v___x_3175_ == 0)
{
lean_object* v___x_3176_; 
lean_dec(v_k_3171_);
v___x_3176_ = l_Lean_Grind_CommRing_Poly_mulMonC_go(v_k_3166_, v_m_3167_, v_c_3169_, v_p_3168_);
return v___x_3176_;
}
else
{
lean_object* v___x_3177_; 
lean_dec(v_m_3167_);
v___x_3177_ = l_Lean_Grind_CommRing_Poly_mulConstC(v_k_3171_, v_p_3168_, v_c_3169_);
lean_dec(v_k_3171_);
return v___x_3177_;
}
}
else
{
lean_object* v___x_3178_; 
lean_dec(v_k_3171_);
lean_dec(v_c_3169_);
lean_dec_ref(v_p_3168_);
lean_dec(v_m_3167_);
v___x_3178_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
return v___x_3178_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMonC___boxed(lean_object* v_k_3179_, lean_object* v_m_3180_, lean_object* v_p_3181_, lean_object* v_c_3182_){
_start:
{
lean_object* v_res_3183_; 
v_res_3183_ = l_Lean_Grind_CommRing_Poly_mulMonC(v_k_3179_, v_m_3180_, v_p_3181_, v_c_3182_);
lean_dec(v_k_3179_);
return v_res_3183_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMonC__nc_go(lean_object* v_k_3184_, lean_object* v_m_3185_, lean_object* v_c_3186_, lean_object* v_p_3187_, lean_object* v_acc_3188_){
_start:
{
if (lean_obj_tag(v_p_3187_) == 0)
{
lean_object* v_k_3189_; lean_object* v___x_3190_; lean_object* v___x_3191_; lean_object* v___x_3192_; lean_object* v___x_3193_; 
v_k_3189_ = lean_ctor_get(v_p_3187_, 0);
lean_inc(v_k_3189_);
lean_dec_ref_known(v_p_3187_, 1);
v___x_3190_ = lean_int_mul(v_k_3184_, v_k_3189_);
lean_dec(v_k_3189_);
v___x_3191_ = lean_nat_to_int(v_c_3186_);
v___x_3192_ = lean_int_emod(v___x_3190_, v___x_3191_);
lean_dec(v___x_3191_);
lean_dec(v___x_3190_);
v___x_3193_ = l_Lean_Grind_CommRing_Poly_insert(v___x_3192_, v_m_3185_, v_acc_3188_);
return v___x_3193_;
}
else
{
lean_object* v_k_3194_; lean_object* v_v_3195_; lean_object* v_p_3196_; lean_object* v___x_3197_; lean_object* v___x_3198_; lean_object* v___x_3199_; lean_object* v___x_3200_; lean_object* v___x_3201_; 
v_k_3194_ = lean_ctor_get(v_p_3187_, 0);
lean_inc(v_k_3194_);
v_v_3195_ = lean_ctor_get(v_p_3187_, 1);
lean_inc(v_v_3195_);
v_p_3196_ = lean_ctor_get(v_p_3187_, 2);
lean_inc_ref(v_p_3196_);
lean_dec_ref_known(v_p_3187_, 3);
v___x_3197_ = lean_int_mul(v_k_3184_, v_k_3194_);
lean_dec(v_k_3194_);
lean_inc(v_c_3186_);
v___x_3198_ = lean_nat_to_int(v_c_3186_);
v___x_3199_ = lean_int_emod(v___x_3197_, v___x_3198_);
lean_dec(v___x_3198_);
lean_dec(v___x_3197_);
lean_inc(v_m_3185_);
v___x_3200_ = l_Lean_Grind_CommRing_Mon_mul__nc(v_m_3185_, v_v_3195_);
v___x_3201_ = l_Lean_Grind_CommRing_Poly_insert(v___x_3199_, v___x_3200_, v_acc_3188_);
v_p_3187_ = v_p_3196_;
v_acc_3188_ = v___x_3201_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMonC__nc_go___boxed(lean_object* v_k_3203_, lean_object* v_m_3204_, lean_object* v_c_3205_, lean_object* v_p_3206_, lean_object* v_acc_3207_){
_start:
{
lean_object* v_res_3208_; 
v_res_3208_ = l_Lean_Grind_CommRing_Poly_mulMonC__nc_go(v_k_3203_, v_m_3204_, v_c_3205_, v_p_3206_, v_acc_3207_);
lean_dec(v_k_3203_);
return v_res_3208_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMonC__nc(lean_object* v_k_3209_, lean_object* v_m_3210_, lean_object* v_p_3211_, lean_object* v_c_3212_){
_start:
{
lean_object* v___x_3213_; lean_object* v_k_3214_; lean_object* v___x_3215_; uint8_t v___x_3216_; 
lean_inc(v_c_3212_);
v___x_3213_ = lean_nat_to_int(v_c_3212_);
v_k_3214_ = lean_int_emod(v_k_3209_, v___x_3213_);
lean_dec(v___x_3213_);
v___x_3215_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_3216_ = lean_int_dec_eq(v_k_3214_, v___x_3215_);
if (v___x_3216_ == 0)
{
lean_object* v___x_3217_; uint8_t v___x_3218_; 
v___x_3217_ = lean_box(0);
v___x_3218_ = l_Lean_Grind_CommRing_instBEqMon_beq(v_m_3210_, v___x_3217_);
if (v___x_3218_ == 0)
{
lean_object* v___x_3219_; lean_object* v___x_3220_; 
lean_dec(v_k_3214_);
v___x_3219_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
v___x_3220_ = l_Lean_Grind_CommRing_Poly_mulMonC__nc_go(v_k_3209_, v_m_3210_, v_c_3212_, v_p_3211_, v___x_3219_);
return v___x_3220_;
}
else
{
lean_object* v___x_3221_; 
lean_dec(v_m_3210_);
v___x_3221_ = l_Lean_Grind_CommRing_Poly_mulConstC(v_k_3214_, v_p_3211_, v_c_3212_);
lean_dec(v_k_3214_);
return v___x_3221_;
}
}
else
{
lean_object* v___x_3222_; 
lean_dec(v_k_3214_);
lean_dec(v_c_3212_);
lean_dec_ref(v_p_3211_);
lean_dec(v_m_3210_);
v___x_3222_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
return v___x_3222_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMonC__nc___boxed(lean_object* v_k_3223_, lean_object* v_m_3224_, lean_object* v_p_3225_, lean_object* v_c_3226_){
_start:
{
lean_object* v_res_3227_; 
v_res_3227_ = l_Lean_Grind_CommRing_Poly_mulMonC__nc(v_k_3223_, v_m_3224_, v_p_3225_, v_c_3226_);
lean_dec(v_k_3223_);
return v_res_3227_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_combineC(lean_object* v_p_u2081_3228_, lean_object* v_p_u2082_3229_, lean_object* v_c_3230_){
_start:
{
if (lean_obj_tag(v_p_u2081_3228_) == 0)
{
if (lean_obj_tag(v_p_u2082_3229_) == 0)
{
lean_object* v_k_3231_; lean_object* v_k_3232_; lean_object* v___x_3234_; uint8_t v_isShared_3235_; uint8_t v_isSharedCheck_3242_; 
v_k_3231_ = lean_ctor_get(v_p_u2081_3228_, 0);
lean_inc(v_k_3231_);
lean_dec_ref_known(v_p_u2081_3228_, 1);
v_k_3232_ = lean_ctor_get(v_p_u2082_3229_, 0);
v_isSharedCheck_3242_ = !lean_is_exclusive(v_p_u2082_3229_);
if (v_isSharedCheck_3242_ == 0)
{
v___x_3234_ = v_p_u2082_3229_;
v_isShared_3235_ = v_isSharedCheck_3242_;
goto v_resetjp_3233_;
}
else
{
lean_inc(v_k_3232_);
lean_dec(v_p_u2082_3229_);
v___x_3234_ = lean_box(0);
v_isShared_3235_ = v_isSharedCheck_3242_;
goto v_resetjp_3233_;
}
v_resetjp_3233_:
{
lean_object* v___x_3236_; lean_object* v___x_3237_; lean_object* v___x_3238_; lean_object* v___x_3240_; 
v___x_3236_ = lean_int_add(v_k_3231_, v_k_3232_);
lean_dec(v_k_3232_);
lean_dec(v_k_3231_);
v___x_3237_ = lean_nat_to_int(v_c_3230_);
v___x_3238_ = lean_int_emod(v___x_3236_, v___x_3237_);
lean_dec(v___x_3237_);
lean_dec(v___x_3236_);
if (v_isShared_3235_ == 0)
{
lean_ctor_set(v___x_3234_, 0, v___x_3238_);
v___x_3240_ = v___x_3234_;
goto v_reusejp_3239_;
}
else
{
lean_object* v_reuseFailAlloc_3241_; 
v_reuseFailAlloc_3241_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3241_, 0, v___x_3238_);
v___x_3240_ = v_reuseFailAlloc_3241_;
goto v_reusejp_3239_;
}
v_reusejp_3239_:
{
return v___x_3240_;
}
}
}
else
{
lean_object* v_k_3243_; lean_object* v___x_3244_; 
v_k_3243_ = lean_ctor_get(v_p_u2081_3228_, 0);
lean_inc(v_k_3243_);
lean_dec_ref_known(v_p_u2081_3228_, 1);
v___x_3244_ = l_Lean_Grind_CommRing_Poly_addConstC(v_p_u2082_3229_, v_k_3243_, v_c_3230_);
lean_dec(v_k_3243_);
return v___x_3244_;
}
}
else
{
if (lean_obj_tag(v_p_u2082_3229_) == 0)
{
lean_object* v_k_3245_; lean_object* v___x_3246_; 
v_k_3245_ = lean_ctor_get(v_p_u2082_3229_, 0);
lean_inc(v_k_3245_);
lean_dec_ref_known(v_p_u2082_3229_, 1);
v___x_3246_ = l_Lean_Grind_CommRing_Poly_addConstC(v_p_u2081_3228_, v_k_3245_, v_c_3230_);
lean_dec(v_k_3245_);
return v___x_3246_;
}
else
{
lean_object* v_k_3247_; lean_object* v_v_3248_; lean_object* v_p_3249_; lean_object* v_k_3250_; lean_object* v_v_3251_; lean_object* v_p_3252_; uint8_t v___x_3253_; 
v_k_3247_ = lean_ctor_get(v_p_u2081_3228_, 0);
v_v_3248_ = lean_ctor_get(v_p_u2081_3228_, 1);
v_p_3249_ = lean_ctor_get(v_p_u2081_3228_, 2);
v_k_3250_ = lean_ctor_get(v_p_u2082_3229_, 0);
v_v_3251_ = lean_ctor_get(v_p_u2082_3229_, 1);
v_p_3252_ = lean_ctor_get(v_p_u2082_3229_, 2);
v___x_3253_ = l_Lean_Grind_CommRing_Mon_grevlex(v_v_3248_, v_v_3251_);
switch(v___x_3253_)
{
case 0:
{
lean_object* v___x_3255_; uint8_t v_isShared_3256_; uint8_t v_isSharedCheck_3261_; 
lean_inc_ref(v_p_3252_);
lean_inc(v_v_3251_);
lean_inc(v_k_3250_);
v_isSharedCheck_3261_ = !lean_is_exclusive(v_p_u2082_3229_);
if (v_isSharedCheck_3261_ == 0)
{
lean_object* v_unused_3262_; lean_object* v_unused_3263_; lean_object* v_unused_3264_; 
v_unused_3262_ = lean_ctor_get(v_p_u2082_3229_, 2);
lean_dec(v_unused_3262_);
v_unused_3263_ = lean_ctor_get(v_p_u2082_3229_, 1);
lean_dec(v_unused_3263_);
v_unused_3264_ = lean_ctor_get(v_p_u2082_3229_, 0);
lean_dec(v_unused_3264_);
v___x_3255_ = v_p_u2082_3229_;
v_isShared_3256_ = v_isSharedCheck_3261_;
goto v_resetjp_3254_;
}
else
{
lean_dec(v_p_u2082_3229_);
v___x_3255_ = lean_box(0);
v_isShared_3256_ = v_isSharedCheck_3261_;
goto v_resetjp_3254_;
}
v_resetjp_3254_:
{
lean_object* v___x_3257_; lean_object* v___x_3259_; 
v___x_3257_ = l_Lean_Grind_CommRing_Poly_combineC(v_p_u2081_3228_, v_p_3252_, v_c_3230_);
if (v_isShared_3256_ == 0)
{
lean_ctor_set(v___x_3255_, 2, v___x_3257_);
v___x_3259_ = v___x_3255_;
goto v_reusejp_3258_;
}
else
{
lean_object* v_reuseFailAlloc_3260_; 
v_reuseFailAlloc_3260_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3260_, 0, v_k_3250_);
lean_ctor_set(v_reuseFailAlloc_3260_, 1, v_v_3251_);
lean_ctor_set(v_reuseFailAlloc_3260_, 2, v___x_3257_);
v___x_3259_ = v_reuseFailAlloc_3260_;
goto v_reusejp_3258_;
}
v_reusejp_3258_:
{
return v___x_3259_;
}
}
}
case 1:
{
lean_object* v___x_3266_; uint8_t v_isShared_3267_; uint8_t v_isSharedCheck_3278_; 
lean_inc_ref(v_p_3252_);
lean_inc(v_k_3250_);
lean_inc_ref(v_p_3249_);
lean_inc(v_v_3248_);
lean_inc(v_k_3247_);
lean_dec_ref_known(v_p_u2081_3228_, 3);
v_isSharedCheck_3278_ = !lean_is_exclusive(v_p_u2082_3229_);
if (v_isSharedCheck_3278_ == 0)
{
lean_object* v_unused_3279_; lean_object* v_unused_3280_; lean_object* v_unused_3281_; 
v_unused_3279_ = lean_ctor_get(v_p_u2082_3229_, 2);
lean_dec(v_unused_3279_);
v_unused_3280_ = lean_ctor_get(v_p_u2082_3229_, 1);
lean_dec(v_unused_3280_);
v_unused_3281_ = lean_ctor_get(v_p_u2082_3229_, 0);
lean_dec(v_unused_3281_);
v___x_3266_ = v_p_u2082_3229_;
v_isShared_3267_ = v_isSharedCheck_3278_;
goto v_resetjp_3265_;
}
else
{
lean_dec(v_p_u2082_3229_);
v___x_3266_ = lean_box(0);
v_isShared_3267_ = v_isSharedCheck_3278_;
goto v_resetjp_3265_;
}
v_resetjp_3265_:
{
lean_object* v___x_3268_; lean_object* v___x_3269_; lean_object* v_k_3270_; lean_object* v___x_3271_; uint8_t v___x_3272_; 
v___x_3268_ = lean_int_add(v_k_3247_, v_k_3250_);
lean_dec(v_k_3250_);
lean_dec(v_k_3247_);
lean_inc(v_c_3230_);
v___x_3269_ = lean_nat_to_int(v_c_3230_);
v_k_3270_ = lean_int_emod(v___x_3268_, v___x_3269_);
lean_dec(v___x_3269_);
lean_dec(v___x_3268_);
v___x_3271_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_3272_ = lean_int_dec_eq(v_k_3270_, v___x_3271_);
if (v___x_3272_ == 0)
{
lean_object* v___x_3273_; lean_object* v___x_3275_; 
v___x_3273_ = l_Lean_Grind_CommRing_Poly_combineC(v_p_3249_, v_p_3252_, v_c_3230_);
if (v_isShared_3267_ == 0)
{
lean_ctor_set(v___x_3266_, 2, v___x_3273_);
lean_ctor_set(v___x_3266_, 1, v_v_3248_);
lean_ctor_set(v___x_3266_, 0, v_k_3270_);
v___x_3275_ = v___x_3266_;
goto v_reusejp_3274_;
}
else
{
lean_object* v_reuseFailAlloc_3276_; 
v_reuseFailAlloc_3276_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3276_, 0, v_k_3270_);
lean_ctor_set(v_reuseFailAlloc_3276_, 1, v_v_3248_);
lean_ctor_set(v_reuseFailAlloc_3276_, 2, v___x_3273_);
v___x_3275_ = v_reuseFailAlloc_3276_;
goto v_reusejp_3274_;
}
v_reusejp_3274_:
{
return v___x_3275_;
}
}
else
{
lean_dec(v_k_3270_);
lean_del_object(v___x_3266_);
lean_dec(v_v_3248_);
v_p_u2081_3228_ = v_p_3249_;
v_p_u2082_3229_ = v_p_3252_;
goto _start;
}
}
}
default: 
{
lean_object* v___x_3283_; uint8_t v_isShared_3284_; uint8_t v_isSharedCheck_3289_; 
lean_inc_ref(v_p_3249_);
lean_inc(v_v_3248_);
lean_inc(v_k_3247_);
v_isSharedCheck_3289_ = !lean_is_exclusive(v_p_u2081_3228_);
if (v_isSharedCheck_3289_ == 0)
{
lean_object* v_unused_3290_; lean_object* v_unused_3291_; lean_object* v_unused_3292_; 
v_unused_3290_ = lean_ctor_get(v_p_u2081_3228_, 2);
lean_dec(v_unused_3290_);
v_unused_3291_ = lean_ctor_get(v_p_u2081_3228_, 1);
lean_dec(v_unused_3291_);
v_unused_3292_ = lean_ctor_get(v_p_u2081_3228_, 0);
lean_dec(v_unused_3292_);
v___x_3283_ = v_p_u2081_3228_;
v_isShared_3284_ = v_isSharedCheck_3289_;
goto v_resetjp_3282_;
}
else
{
lean_dec(v_p_u2081_3228_);
v___x_3283_ = lean_box(0);
v_isShared_3284_ = v_isSharedCheck_3289_;
goto v_resetjp_3282_;
}
v_resetjp_3282_:
{
lean_object* v___x_3285_; lean_object* v___x_3287_; 
v___x_3285_ = l_Lean_Grind_CommRing_Poly_combineC(v_p_3249_, v_p_u2082_3229_, v_c_3230_);
if (v_isShared_3284_ == 0)
{
lean_ctor_set(v___x_3283_, 2, v___x_3285_);
v___x_3287_ = v___x_3283_;
goto v_reusejp_3286_;
}
else
{
lean_object* v_reuseFailAlloc_3288_; 
v_reuseFailAlloc_3288_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3288_, 0, v_k_3247_);
lean_ctor_set(v_reuseFailAlloc_3288_, 1, v_v_3248_);
lean_ctor_set(v_reuseFailAlloc_3288_, 2, v___x_3285_);
v___x_3287_ = v_reuseFailAlloc_3288_;
goto v_reusejp_3286_;
}
v_reusejp_3286_:
{
return v___x_3287_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulC_go(lean_object* v_p_u2082_3293_, lean_object* v_c_3294_, lean_object* v_p_u2081_3295_, lean_object* v_acc_3296_){
_start:
{
if (lean_obj_tag(v_p_u2081_3295_) == 0)
{
lean_object* v_k_3297_; lean_object* v___x_3298_; lean_object* v___x_3299_; 
v_k_3297_ = lean_ctor_get(v_p_u2081_3295_, 0);
lean_inc(v_k_3297_);
lean_dec_ref_known(v_p_u2081_3295_, 1);
lean_inc(v_c_3294_);
v___x_3298_ = l_Lean_Grind_CommRing_Poly_mulConstC(v_k_3297_, v_p_u2082_3293_, v_c_3294_);
lean_dec(v_k_3297_);
v___x_3299_ = l_Lean_Grind_CommRing_Poly_combineC(v_acc_3296_, v___x_3298_, v_c_3294_);
return v___x_3299_;
}
else
{
lean_object* v_k_3300_; lean_object* v_v_3301_; lean_object* v_p_3302_; lean_object* v___x_3303_; lean_object* v___x_3304_; 
v_k_3300_ = lean_ctor_get(v_p_u2081_3295_, 0);
lean_inc(v_k_3300_);
v_v_3301_ = lean_ctor_get(v_p_u2081_3295_, 1);
lean_inc(v_v_3301_);
v_p_3302_ = lean_ctor_get(v_p_u2081_3295_, 2);
lean_inc_ref(v_p_3302_);
lean_dec_ref_known(v_p_u2081_3295_, 3);
lean_inc_n(v_c_3294_, 2);
lean_inc_ref(v_p_u2082_3293_);
v___x_3303_ = l_Lean_Grind_CommRing_Poly_mulMonC(v_k_3300_, v_v_3301_, v_p_u2082_3293_, v_c_3294_);
lean_dec(v_k_3300_);
v___x_3304_ = l_Lean_Grind_CommRing_Poly_combineC(v_acc_3296_, v___x_3303_, v_c_3294_);
v_p_u2081_3295_ = v_p_3302_;
v_acc_3296_ = v___x_3304_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulC(lean_object* v_p_u2081_3306_, lean_object* v_p_u2082_3307_, lean_object* v_c_3308_){
_start:
{
lean_object* v___x_3309_; lean_object* v___x_3310_; 
v___x_3309_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
v___x_3310_ = l_Lean_Grind_CommRing_Poly_mulC_go(v_p_u2082_3307_, v_c_3308_, v_p_u2081_3306_, v___x_3309_);
return v___x_3310_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulC__nc_go(lean_object* v_p_u2082_3311_, lean_object* v_c_3312_, lean_object* v_p_u2081_3313_, lean_object* v_acc_3314_){
_start:
{
if (lean_obj_tag(v_p_u2081_3313_) == 0)
{
lean_object* v_k_3315_; lean_object* v___x_3316_; lean_object* v___x_3317_; 
v_k_3315_ = lean_ctor_get(v_p_u2081_3313_, 0);
lean_inc(v_k_3315_);
lean_dec_ref_known(v_p_u2081_3313_, 1);
lean_inc(v_c_3312_);
v___x_3316_ = l_Lean_Grind_CommRing_Poly_mulConstC(v_k_3315_, v_p_u2082_3311_, v_c_3312_);
lean_dec(v_k_3315_);
v___x_3317_ = l_Lean_Grind_CommRing_Poly_combineC(v_acc_3314_, v___x_3316_, v_c_3312_);
return v___x_3317_;
}
else
{
lean_object* v_k_3318_; lean_object* v_v_3319_; lean_object* v_p_3320_; lean_object* v___x_3321_; lean_object* v___x_3322_; 
v_k_3318_ = lean_ctor_get(v_p_u2081_3313_, 0);
lean_inc(v_k_3318_);
v_v_3319_ = lean_ctor_get(v_p_u2081_3313_, 1);
lean_inc(v_v_3319_);
v_p_3320_ = lean_ctor_get(v_p_u2081_3313_, 2);
lean_inc_ref(v_p_3320_);
lean_dec_ref_known(v_p_u2081_3313_, 3);
lean_inc_n(v_c_3312_, 2);
lean_inc_ref(v_p_u2082_3311_);
v___x_3321_ = l_Lean_Grind_CommRing_Poly_mulMonC__nc(v_k_3318_, v_v_3319_, v_p_u2082_3311_, v_c_3312_);
lean_dec(v_k_3318_);
v___x_3322_ = l_Lean_Grind_CommRing_Poly_combineC(v_acc_3314_, v___x_3321_, v_c_3312_);
v_p_u2081_3313_ = v_p_3320_;
v_acc_3314_ = v___x_3322_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulC__nc(lean_object* v_p_u2081_3324_, lean_object* v_p_u2082_3325_, lean_object* v_c_3326_){
_start:
{
lean_object* v___x_3327_; lean_object* v___x_3328_; 
v___x_3327_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
v___x_3328_ = l_Lean_Grind_CommRing_Poly_mulC__nc_go(v_p_u2082_3325_, v_c_3326_, v_p_u2081_3324_, v___x_3327_);
return v___x_3328_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_powC(lean_object* v_p_3329_, lean_object* v_k_3330_, lean_object* v_c_3331_){
_start:
{
lean_object* v_zero_3332_; uint8_t v_isZero_3333_; 
v_zero_3332_ = lean_unsigned_to_nat(0u);
v_isZero_3333_ = lean_nat_dec_eq(v_k_3330_, v_zero_3332_);
if (v_isZero_3333_ == 1)
{
lean_object* v___x_3334_; 
lean_dec(v_c_3331_);
lean_dec_ref(v_p_3329_);
v___x_3334_ = lean_obj_once(&l_Lean_Grind_CommRing_Poly_pow___closed__0, &l_Lean_Grind_CommRing_Poly_pow___closed__0_once, _init_l_Lean_Grind_CommRing_Poly_pow___closed__0);
return v___x_3334_;
}
else
{
lean_object* v_one_3335_; lean_object* v_n_3336_; uint8_t v___x_3337_; 
v_one_3335_ = lean_unsigned_to_nat(1u);
v_n_3336_ = lean_nat_sub(v_k_3330_, v_one_3335_);
v___x_3337_ = lean_nat_dec_eq(v_n_3336_, v_zero_3332_);
if (v___x_3337_ == 0)
{
lean_object* v___x_3338_; lean_object* v___x_3339_; 
lean_inc(v_c_3331_);
lean_inc_ref(v_p_3329_);
v___x_3338_ = l_Lean_Grind_CommRing_Poly_powC(v_p_3329_, v_n_3336_, v_c_3331_);
lean_dec(v_n_3336_);
v___x_3339_ = l_Lean_Grind_CommRing_Poly_mulC(v_p_3329_, v___x_3338_, v_c_3331_);
return v___x_3339_;
}
else
{
lean_dec(v_n_3336_);
lean_dec(v_c_3331_);
return v_p_3329_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_powC___boxed(lean_object* v_p_3340_, lean_object* v_k_3341_, lean_object* v_c_3342_){
_start:
{
lean_object* v_res_3343_; 
v_res_3343_ = l_Lean_Grind_CommRing_Poly_powC(v_p_3340_, v_k_3341_, v_c_3342_);
lean_dec(v_k_3341_);
return v_res_3343_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_powC__nc(lean_object* v_p_3344_, lean_object* v_k_3345_, lean_object* v_c_3346_){
_start:
{
lean_object* v_zero_3347_; uint8_t v_isZero_3348_; 
v_zero_3347_ = lean_unsigned_to_nat(0u);
v_isZero_3348_ = lean_nat_dec_eq(v_k_3345_, v_zero_3347_);
if (v_isZero_3348_ == 1)
{
lean_object* v___x_3349_; 
lean_dec(v_c_3346_);
lean_dec_ref(v_p_3344_);
v___x_3349_ = lean_obj_once(&l_Lean_Grind_CommRing_Poly_pow___closed__0, &l_Lean_Grind_CommRing_Poly_pow___closed__0_once, _init_l_Lean_Grind_CommRing_Poly_pow___closed__0);
return v___x_3349_;
}
else
{
lean_object* v_one_3350_; lean_object* v_n_3351_; uint8_t v___x_3352_; 
v_one_3350_ = lean_unsigned_to_nat(1u);
v_n_3351_ = lean_nat_sub(v_k_3345_, v_one_3350_);
v___x_3352_ = lean_nat_dec_eq(v_n_3351_, v_zero_3347_);
if (v___x_3352_ == 0)
{
lean_object* v___x_3353_; lean_object* v___x_3354_; 
lean_inc(v_c_3346_);
lean_inc_ref(v_p_3344_);
v___x_3353_ = l_Lean_Grind_CommRing_Poly_powC__nc(v_p_3344_, v_n_3351_, v_c_3346_);
lean_dec(v_n_3351_);
v___x_3354_ = l_Lean_Grind_CommRing_Poly_mulC__nc(v___x_3353_, v_p_3344_, v_c_3346_);
return v___x_3354_;
}
else
{
lean_dec(v_n_3351_);
lean_dec(v_c_3346_);
return v_p_3344_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_powC__nc___boxed(lean_object* v_p_3355_, lean_object* v_k_3356_, lean_object* v_c_3357_){
_start:
{
lean_object* v_res_3358_; 
v_res_3358_ = l_Lean_Grind_CommRing_Poly_powC__nc(v_p_3355_, v_k_3356_, v_c_3357_);
lean_dec(v_k_3356_);
return v_res_3358_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_toPolyC_go(lean_object* v_c_3359_, lean_object* v_a_3360_){
_start:
{
lean_object* v_k_3362_; 
switch(lean_obj_tag(v_a_3360_))
{
case 1:
{
lean_object* v_k_3366_; lean_object* v___x_3368_; uint8_t v_isShared_3369_; uint8_t v_isSharedCheck_3376_; 
v_k_3366_ = lean_ctor_get(v_a_3360_, 0);
v_isSharedCheck_3376_ = !lean_is_exclusive(v_a_3360_);
if (v_isSharedCheck_3376_ == 0)
{
v___x_3368_ = v_a_3360_;
v_isShared_3369_ = v_isSharedCheck_3376_;
goto v_resetjp_3367_;
}
else
{
lean_inc(v_k_3366_);
lean_dec(v_a_3360_);
v___x_3368_ = lean_box(0);
v_isShared_3369_ = v_isSharedCheck_3376_;
goto v_resetjp_3367_;
}
v_resetjp_3367_:
{
lean_object* v___x_3370_; lean_object* v___x_3371_; lean_object* v___x_3372_; lean_object* v___x_3374_; 
v___x_3370_ = lean_nat_to_int(v_k_3366_);
v___x_3371_ = lean_nat_to_int(v_c_3359_);
v___x_3372_ = lean_int_emod(v___x_3370_, v___x_3371_);
lean_dec(v___x_3371_);
lean_dec(v___x_3370_);
if (v_isShared_3369_ == 0)
{
lean_ctor_set_tag(v___x_3368_, 0);
lean_ctor_set(v___x_3368_, 0, v___x_3372_);
v___x_3374_ = v___x_3368_;
goto v_reusejp_3373_;
}
else
{
lean_object* v_reuseFailAlloc_3375_; 
v_reuseFailAlloc_3375_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3375_, 0, v___x_3372_);
v___x_3374_ = v_reuseFailAlloc_3375_;
goto v_reusejp_3373_;
}
v_reusejp_3373_:
{
return v___x_3374_;
}
}
}
case 3:
{
lean_object* v_i_3377_; lean_object* v___x_3378_; 
lean_dec(v_c_3359_);
v_i_3377_ = lean_ctor_get(v_a_3360_, 0);
lean_inc(v_i_3377_);
lean_dec_ref_known(v_a_3360_, 1);
v___x_3378_ = l_Lean_Grind_CommRing_Poly_ofVar(v_i_3377_);
return v___x_3378_;
}
case 4:
{
lean_object* v_a_3379_; lean_object* v___x_3380_; lean_object* v___x_3381_; lean_object* v___x_3382_; 
v_a_3379_ = lean_ctor_get(v_a_3360_, 0);
lean_inc_ref(v_a_3379_);
lean_dec_ref_known(v_a_3360_, 1);
v___x_3380_ = lean_obj_once(&l_Lean_Grind_CommRing_Expr_toPoly___closed__0, &l_Lean_Grind_CommRing_Expr_toPoly___closed__0_once, _init_l_Lean_Grind_CommRing_Expr_toPoly___closed__0);
lean_inc(v_c_3359_);
v___x_3381_ = l_Lean_Grind_CommRing_Expr_toPolyC_go(v_c_3359_, v_a_3379_);
v___x_3382_ = l_Lean_Grind_CommRing_Poly_mulConstC(v___x_3380_, v___x_3381_, v_c_3359_);
return v___x_3382_;
}
case 5:
{
lean_object* v_a_3383_; lean_object* v_b_3384_; lean_object* v___x_3385_; lean_object* v___x_3386_; lean_object* v___x_3387_; 
v_a_3383_ = lean_ctor_get(v_a_3360_, 0);
lean_inc_ref(v_a_3383_);
v_b_3384_ = lean_ctor_get(v_a_3360_, 1);
lean_inc_ref(v_b_3384_);
lean_dec_ref_known(v_a_3360_, 2);
lean_inc_n(v_c_3359_, 2);
v___x_3385_ = l_Lean_Grind_CommRing_Expr_toPolyC_go(v_c_3359_, v_a_3383_);
v___x_3386_ = l_Lean_Grind_CommRing_Expr_toPolyC_go(v_c_3359_, v_b_3384_);
v___x_3387_ = l_Lean_Grind_CommRing_Poly_combineC(v___x_3385_, v___x_3386_, v_c_3359_);
return v___x_3387_;
}
case 6:
{
lean_object* v_a_3388_; lean_object* v_b_3389_; lean_object* v___x_3390_; lean_object* v___x_3391_; lean_object* v___x_3392_; lean_object* v___x_3393_; lean_object* v___x_3394_; 
v_a_3388_ = lean_ctor_get(v_a_3360_, 0);
lean_inc_ref(v_a_3388_);
v_b_3389_ = lean_ctor_get(v_a_3360_, 1);
lean_inc_ref(v_b_3389_);
lean_dec_ref_known(v_a_3360_, 2);
lean_inc_n(v_c_3359_, 3);
v___x_3390_ = l_Lean_Grind_CommRing_Expr_toPolyC_go(v_c_3359_, v_a_3388_);
v___x_3391_ = lean_obj_once(&l_Lean_Grind_CommRing_Expr_toPoly___closed__0, &l_Lean_Grind_CommRing_Expr_toPoly___closed__0_once, _init_l_Lean_Grind_CommRing_Expr_toPoly___closed__0);
v___x_3392_ = l_Lean_Grind_CommRing_Expr_toPolyC_go(v_c_3359_, v_b_3389_);
v___x_3393_ = l_Lean_Grind_CommRing_Poly_mulConstC(v___x_3391_, v___x_3392_, v_c_3359_);
v___x_3394_ = l_Lean_Grind_CommRing_Poly_combineC(v___x_3390_, v___x_3393_, v_c_3359_);
return v___x_3394_;
}
case 7:
{
lean_object* v_a_3395_; lean_object* v_b_3396_; lean_object* v___x_3397_; lean_object* v___x_3398_; lean_object* v___x_3399_; 
v_a_3395_ = lean_ctor_get(v_a_3360_, 0);
lean_inc_ref(v_a_3395_);
v_b_3396_ = lean_ctor_get(v_a_3360_, 1);
lean_inc_ref(v_b_3396_);
lean_dec_ref_known(v_a_3360_, 2);
lean_inc_n(v_c_3359_, 2);
v___x_3397_ = l_Lean_Grind_CommRing_Expr_toPolyC_go(v_c_3359_, v_a_3395_);
v___x_3398_ = l_Lean_Grind_CommRing_Expr_toPolyC_go(v_c_3359_, v_b_3396_);
v___x_3399_ = l_Lean_Grind_CommRing_Poly_mulC(v___x_3397_, v___x_3398_, v_c_3359_);
return v___x_3399_;
}
case 8:
{
lean_object* v_a_3400_; lean_object* v_k_3401_; lean_object* v___x_3403_; uint8_t v_isShared_3404_; uint8_t v_isSharedCheck_3428_; 
v_a_3400_ = lean_ctor_get(v_a_3360_, 0);
v_k_3401_ = lean_ctor_get(v_a_3360_, 1);
v_isSharedCheck_3428_ = !lean_is_exclusive(v_a_3360_);
if (v_isSharedCheck_3428_ == 0)
{
v___x_3403_ = v_a_3360_;
v_isShared_3404_ = v_isSharedCheck_3428_;
goto v_resetjp_3402_;
}
else
{
lean_inc(v_k_3401_);
lean_inc(v_a_3400_);
lean_dec(v_a_3360_);
v___x_3403_ = lean_box(0);
v_isShared_3404_ = v_isSharedCheck_3428_;
goto v_resetjp_3402_;
}
v_resetjp_3402_:
{
lean_object* v___x_3405_; uint8_t v___x_3406_; 
v___x_3405_ = lean_unsigned_to_nat(0u);
v___x_3406_ = lean_nat_dec_eq(v_k_3401_, v___x_3405_);
if (v___x_3406_ == 0)
{
switch(lean_obj_tag(v_a_3400_))
{
case 0:
{
lean_object* v_k_3407_; lean_object* v___x_3409_; uint8_t v_isShared_3410_; uint8_t v_isSharedCheck_3417_; 
lean_del_object(v___x_3403_);
v_k_3407_ = lean_ctor_get(v_a_3400_, 0);
v_isSharedCheck_3417_ = !lean_is_exclusive(v_a_3400_);
if (v_isSharedCheck_3417_ == 0)
{
v___x_3409_ = v_a_3400_;
v_isShared_3410_ = v_isSharedCheck_3417_;
goto v_resetjp_3408_;
}
else
{
lean_inc(v_k_3407_);
lean_dec(v_a_3400_);
v___x_3409_ = lean_box(0);
v_isShared_3410_ = v_isSharedCheck_3417_;
goto v_resetjp_3408_;
}
v_resetjp_3408_:
{
lean_object* v___x_3411_; lean_object* v___x_3412_; lean_object* v___x_3413_; lean_object* v___x_3415_; 
v___x_3411_ = l_Int_pow(v_k_3407_, v_k_3401_);
lean_dec(v_k_3401_);
lean_dec(v_k_3407_);
v___x_3412_ = lean_nat_to_int(v_c_3359_);
v___x_3413_ = lean_int_emod(v___x_3411_, v___x_3412_);
lean_dec(v___x_3412_);
lean_dec(v___x_3411_);
if (v_isShared_3410_ == 0)
{
lean_ctor_set(v___x_3409_, 0, v___x_3413_);
v___x_3415_ = v___x_3409_;
goto v_reusejp_3414_;
}
else
{
lean_object* v_reuseFailAlloc_3416_; 
v_reuseFailAlloc_3416_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3416_, 0, v___x_3413_);
v___x_3415_ = v_reuseFailAlloc_3416_;
goto v_reusejp_3414_;
}
v_reusejp_3414_:
{
return v___x_3415_;
}
}
}
case 3:
{
lean_object* v_i_3418_; lean_object* v___x_3420_; 
lean_dec(v_c_3359_);
v_i_3418_ = lean_ctor_get(v_a_3400_, 0);
lean_inc(v_i_3418_);
lean_dec_ref_known(v_a_3400_, 1);
if (v_isShared_3404_ == 0)
{
lean_ctor_set_tag(v___x_3403_, 0);
lean_ctor_set(v___x_3403_, 0, v_i_3418_);
v___x_3420_ = v___x_3403_;
goto v_reusejp_3419_;
}
else
{
lean_object* v_reuseFailAlloc_3424_; 
v_reuseFailAlloc_3424_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3424_, 0, v_i_3418_);
lean_ctor_set(v_reuseFailAlloc_3424_, 1, v_k_3401_);
v___x_3420_ = v_reuseFailAlloc_3424_;
goto v_reusejp_3419_;
}
v_reusejp_3419_:
{
lean_object* v___x_3421_; lean_object* v___x_3422_; lean_object* v___x_3423_; 
v___x_3421_ = lean_box(0);
v___x_3422_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3422_, 0, v___x_3420_);
lean_ctor_set(v___x_3422_, 1, v___x_3421_);
v___x_3423_ = l_Lean_Grind_CommRing_Poly_ofMon(v___x_3422_);
return v___x_3423_;
}
}
default: 
{
lean_object* v___x_3425_; lean_object* v___x_3426_; 
lean_del_object(v___x_3403_);
lean_inc(v_c_3359_);
v___x_3425_ = l_Lean_Grind_CommRing_Expr_toPolyC_go(v_c_3359_, v_a_3400_);
v___x_3426_ = l_Lean_Grind_CommRing_Poly_powC(v___x_3425_, v_k_3401_, v_c_3359_);
lean_dec(v_k_3401_);
return v___x_3426_;
}
}
}
else
{
lean_object* v___x_3427_; 
lean_del_object(v___x_3403_);
lean_dec(v_k_3401_);
lean_dec_ref(v_a_3400_);
lean_dec(v_c_3359_);
v___x_3427_ = lean_obj_once(&l_Lean_Grind_CommRing_Poly_pow___closed__0, &l_Lean_Grind_CommRing_Poly_pow___closed__0_once, _init_l_Lean_Grind_CommRing_Poly_pow___closed__0);
return v___x_3427_;
}
}
}
default: 
{
lean_object* v_k_3429_; 
v_k_3429_ = lean_ctor_get(v_a_3360_, 0);
lean_inc(v_k_3429_);
lean_dec_ref(v_a_3360_);
v_k_3362_ = v_k_3429_;
goto v___jp_3361_;
}
}
v___jp_3361_:
{
lean_object* v___x_3363_; lean_object* v___x_3364_; lean_object* v___x_3365_; 
v___x_3363_ = lean_nat_to_int(v_c_3359_);
v___x_3364_ = lean_int_emod(v_k_3362_, v___x_3363_);
lean_dec(v___x_3363_);
lean_dec(v_k_3362_);
v___x_3365_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3365_, 0, v___x_3364_);
return v___x_3365_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_toPolyC(lean_object* v_e_3430_, lean_object* v_c_3431_){
_start:
{
lean_object* v___x_3432_; 
v___x_3432_ = l_Lean_Grind_CommRing_Expr_toPolyC_go(v_c_3431_, v_e_3430_);
return v___x_3432_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_toPolyC__nc_go(lean_object* v_c_3433_, lean_object* v_a_3434_){
_start:
{
lean_object* v_k_3436_; 
switch(lean_obj_tag(v_a_3434_))
{
case 1:
{
lean_object* v_k_3440_; lean_object* v___x_3442_; uint8_t v_isShared_3443_; uint8_t v_isSharedCheck_3450_; 
v_k_3440_ = lean_ctor_get(v_a_3434_, 0);
v_isSharedCheck_3450_ = !lean_is_exclusive(v_a_3434_);
if (v_isSharedCheck_3450_ == 0)
{
v___x_3442_ = v_a_3434_;
v_isShared_3443_ = v_isSharedCheck_3450_;
goto v_resetjp_3441_;
}
else
{
lean_inc(v_k_3440_);
lean_dec(v_a_3434_);
v___x_3442_ = lean_box(0);
v_isShared_3443_ = v_isSharedCheck_3450_;
goto v_resetjp_3441_;
}
v_resetjp_3441_:
{
lean_object* v___x_3444_; lean_object* v___x_3445_; lean_object* v___x_3446_; lean_object* v___x_3448_; 
v___x_3444_ = lean_nat_to_int(v_k_3440_);
v___x_3445_ = lean_nat_to_int(v_c_3433_);
v___x_3446_ = lean_int_emod(v___x_3444_, v___x_3445_);
lean_dec(v___x_3445_);
lean_dec(v___x_3444_);
if (v_isShared_3443_ == 0)
{
lean_ctor_set_tag(v___x_3442_, 0);
lean_ctor_set(v___x_3442_, 0, v___x_3446_);
v___x_3448_ = v___x_3442_;
goto v_reusejp_3447_;
}
else
{
lean_object* v_reuseFailAlloc_3449_; 
v_reuseFailAlloc_3449_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3449_, 0, v___x_3446_);
v___x_3448_ = v_reuseFailAlloc_3449_;
goto v_reusejp_3447_;
}
v_reusejp_3447_:
{
return v___x_3448_;
}
}
}
case 3:
{
lean_object* v_i_3451_; lean_object* v___x_3452_; 
lean_dec(v_c_3433_);
v_i_3451_ = lean_ctor_get(v_a_3434_, 0);
lean_inc(v_i_3451_);
lean_dec_ref_known(v_a_3434_, 1);
v___x_3452_ = l_Lean_Grind_CommRing_Poly_ofVar(v_i_3451_);
return v___x_3452_;
}
case 4:
{
lean_object* v_a_3453_; lean_object* v___x_3454_; lean_object* v___x_3455_; lean_object* v___x_3456_; 
v_a_3453_ = lean_ctor_get(v_a_3434_, 0);
lean_inc_ref(v_a_3453_);
lean_dec_ref_known(v_a_3434_, 1);
v___x_3454_ = lean_obj_once(&l_Lean_Grind_CommRing_Expr_toPoly___closed__0, &l_Lean_Grind_CommRing_Expr_toPoly___closed__0_once, _init_l_Lean_Grind_CommRing_Expr_toPoly___closed__0);
lean_inc(v_c_3433_);
v___x_3455_ = l_Lean_Grind_CommRing_Expr_toPolyC__nc_go(v_c_3433_, v_a_3453_);
v___x_3456_ = l_Lean_Grind_CommRing_Poly_mulConstC(v___x_3454_, v___x_3455_, v_c_3433_);
return v___x_3456_;
}
case 5:
{
lean_object* v_a_3457_; lean_object* v_b_3458_; lean_object* v___x_3459_; lean_object* v___x_3460_; lean_object* v___x_3461_; 
v_a_3457_ = lean_ctor_get(v_a_3434_, 0);
lean_inc_ref(v_a_3457_);
v_b_3458_ = lean_ctor_get(v_a_3434_, 1);
lean_inc_ref(v_b_3458_);
lean_dec_ref_known(v_a_3434_, 2);
lean_inc_n(v_c_3433_, 2);
v___x_3459_ = l_Lean_Grind_CommRing_Expr_toPolyC__nc_go(v_c_3433_, v_a_3457_);
v___x_3460_ = l_Lean_Grind_CommRing_Expr_toPolyC__nc_go(v_c_3433_, v_b_3458_);
v___x_3461_ = l_Lean_Grind_CommRing_Poly_combineC(v___x_3459_, v___x_3460_, v_c_3433_);
return v___x_3461_;
}
case 6:
{
lean_object* v_a_3462_; lean_object* v_b_3463_; lean_object* v___x_3464_; lean_object* v___x_3465_; lean_object* v___x_3466_; lean_object* v___x_3467_; lean_object* v___x_3468_; 
v_a_3462_ = lean_ctor_get(v_a_3434_, 0);
lean_inc_ref(v_a_3462_);
v_b_3463_ = lean_ctor_get(v_a_3434_, 1);
lean_inc_ref(v_b_3463_);
lean_dec_ref_known(v_a_3434_, 2);
lean_inc_n(v_c_3433_, 3);
v___x_3464_ = l_Lean_Grind_CommRing_Expr_toPolyC__nc_go(v_c_3433_, v_a_3462_);
v___x_3465_ = lean_obj_once(&l_Lean_Grind_CommRing_Expr_toPoly___closed__0, &l_Lean_Grind_CommRing_Expr_toPoly___closed__0_once, _init_l_Lean_Grind_CommRing_Expr_toPoly___closed__0);
v___x_3466_ = l_Lean_Grind_CommRing_Expr_toPolyC__nc_go(v_c_3433_, v_b_3463_);
v___x_3467_ = l_Lean_Grind_CommRing_Poly_mulConstC(v___x_3465_, v___x_3466_, v_c_3433_);
v___x_3468_ = l_Lean_Grind_CommRing_Poly_combineC(v___x_3464_, v___x_3467_, v_c_3433_);
return v___x_3468_;
}
case 7:
{
lean_object* v_a_3469_; lean_object* v_b_3470_; lean_object* v___x_3471_; lean_object* v___x_3472_; lean_object* v___x_3473_; 
v_a_3469_ = lean_ctor_get(v_a_3434_, 0);
lean_inc_ref(v_a_3469_);
v_b_3470_ = lean_ctor_get(v_a_3434_, 1);
lean_inc_ref(v_b_3470_);
lean_dec_ref_known(v_a_3434_, 2);
lean_inc_n(v_c_3433_, 2);
v___x_3471_ = l_Lean_Grind_CommRing_Expr_toPolyC__nc_go(v_c_3433_, v_a_3469_);
v___x_3472_ = l_Lean_Grind_CommRing_Expr_toPolyC__nc_go(v_c_3433_, v_b_3470_);
v___x_3473_ = l_Lean_Grind_CommRing_Poly_mulC__nc(v___x_3471_, v___x_3472_, v_c_3433_);
return v___x_3473_;
}
case 8:
{
lean_object* v_a_3474_; lean_object* v_k_3475_; lean_object* v___x_3477_; uint8_t v_isShared_3478_; uint8_t v_isSharedCheck_3502_; 
v_a_3474_ = lean_ctor_get(v_a_3434_, 0);
v_k_3475_ = lean_ctor_get(v_a_3434_, 1);
v_isSharedCheck_3502_ = !lean_is_exclusive(v_a_3434_);
if (v_isSharedCheck_3502_ == 0)
{
v___x_3477_ = v_a_3434_;
v_isShared_3478_ = v_isSharedCheck_3502_;
goto v_resetjp_3476_;
}
else
{
lean_inc(v_k_3475_);
lean_inc(v_a_3474_);
lean_dec(v_a_3434_);
v___x_3477_ = lean_box(0);
v_isShared_3478_ = v_isSharedCheck_3502_;
goto v_resetjp_3476_;
}
v_resetjp_3476_:
{
lean_object* v___x_3479_; uint8_t v___x_3480_; 
v___x_3479_ = lean_unsigned_to_nat(0u);
v___x_3480_ = lean_nat_dec_eq(v_k_3475_, v___x_3479_);
if (v___x_3480_ == 0)
{
switch(lean_obj_tag(v_a_3474_))
{
case 0:
{
lean_object* v_k_3481_; lean_object* v___x_3483_; uint8_t v_isShared_3484_; uint8_t v_isSharedCheck_3491_; 
lean_del_object(v___x_3477_);
v_k_3481_ = lean_ctor_get(v_a_3474_, 0);
v_isSharedCheck_3491_ = !lean_is_exclusive(v_a_3474_);
if (v_isSharedCheck_3491_ == 0)
{
v___x_3483_ = v_a_3474_;
v_isShared_3484_ = v_isSharedCheck_3491_;
goto v_resetjp_3482_;
}
else
{
lean_inc(v_k_3481_);
lean_dec(v_a_3474_);
v___x_3483_ = lean_box(0);
v_isShared_3484_ = v_isSharedCheck_3491_;
goto v_resetjp_3482_;
}
v_resetjp_3482_:
{
lean_object* v___x_3485_; lean_object* v___x_3486_; lean_object* v___x_3487_; lean_object* v___x_3489_; 
v___x_3485_ = l_Int_pow(v_k_3481_, v_k_3475_);
lean_dec(v_k_3475_);
lean_dec(v_k_3481_);
v___x_3486_ = lean_nat_to_int(v_c_3433_);
v___x_3487_ = lean_int_emod(v___x_3485_, v___x_3486_);
lean_dec(v___x_3486_);
lean_dec(v___x_3485_);
if (v_isShared_3484_ == 0)
{
lean_ctor_set(v___x_3483_, 0, v___x_3487_);
v___x_3489_ = v___x_3483_;
goto v_reusejp_3488_;
}
else
{
lean_object* v_reuseFailAlloc_3490_; 
v_reuseFailAlloc_3490_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3490_, 0, v___x_3487_);
v___x_3489_ = v_reuseFailAlloc_3490_;
goto v_reusejp_3488_;
}
v_reusejp_3488_:
{
return v___x_3489_;
}
}
}
case 3:
{
lean_object* v_i_3492_; lean_object* v___x_3494_; 
lean_dec(v_c_3433_);
v_i_3492_ = lean_ctor_get(v_a_3474_, 0);
lean_inc(v_i_3492_);
lean_dec_ref_known(v_a_3474_, 1);
if (v_isShared_3478_ == 0)
{
lean_ctor_set_tag(v___x_3477_, 0);
lean_ctor_set(v___x_3477_, 0, v_i_3492_);
v___x_3494_ = v___x_3477_;
goto v_reusejp_3493_;
}
else
{
lean_object* v_reuseFailAlloc_3498_; 
v_reuseFailAlloc_3498_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3498_, 0, v_i_3492_);
lean_ctor_set(v_reuseFailAlloc_3498_, 1, v_k_3475_);
v___x_3494_ = v_reuseFailAlloc_3498_;
goto v_reusejp_3493_;
}
v_reusejp_3493_:
{
lean_object* v___x_3495_; lean_object* v___x_3496_; lean_object* v___x_3497_; 
v___x_3495_ = lean_box(0);
v___x_3496_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3496_, 0, v___x_3494_);
lean_ctor_set(v___x_3496_, 1, v___x_3495_);
v___x_3497_ = l_Lean_Grind_CommRing_Poly_ofMon(v___x_3496_);
return v___x_3497_;
}
}
default: 
{
lean_object* v___x_3499_; lean_object* v___x_3500_; 
lean_del_object(v___x_3477_);
lean_inc(v_c_3433_);
v___x_3499_ = l_Lean_Grind_CommRing_Expr_toPolyC__nc_go(v_c_3433_, v_a_3474_);
v___x_3500_ = l_Lean_Grind_CommRing_Poly_powC__nc(v___x_3499_, v_k_3475_, v_c_3433_);
lean_dec(v_k_3475_);
return v___x_3500_;
}
}
}
else
{
lean_object* v___x_3501_; 
lean_del_object(v___x_3477_);
lean_dec(v_k_3475_);
lean_dec_ref(v_a_3474_);
lean_dec(v_c_3433_);
v___x_3501_ = lean_obj_once(&l_Lean_Grind_CommRing_Poly_pow___closed__0, &l_Lean_Grind_CommRing_Poly_pow___closed__0_once, _init_l_Lean_Grind_CommRing_Poly_pow___closed__0);
return v___x_3501_;
}
}
}
default: 
{
lean_object* v_k_3503_; 
v_k_3503_ = lean_ctor_get(v_a_3434_, 0);
lean_inc(v_k_3503_);
lean_dec_ref(v_a_3434_);
v_k_3436_ = v_k_3503_;
goto v___jp_3435_;
}
}
v___jp_3435_:
{
lean_object* v___x_3437_; lean_object* v___x_3438_; lean_object* v___x_3439_; 
v___x_3437_ = lean_nat_to_int(v_c_3433_);
v___x_3438_ = lean_int_emod(v_k_3436_, v___x_3437_);
lean_dec(v___x_3437_);
lean_dec(v_k_3436_);
v___x_3439_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3439_, 0, v___x_3438_);
return v___x_3439_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_toPolyC__nc(lean_object* v_e_3504_, lean_object* v_c_3505_){
_start:
{
lean_object* v___x_3506_; 
v___x_3506_ = l_Lean_Grind_CommRing_Expr_toPolyC__nc_go(v_c_3505_, v_e_3504_);
return v___x_3506_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Expr_toPolyC_go_match__3_splitter___redArg(lean_object* v_x_3507_, lean_object* v_h__1_3508_, lean_object* v_h__2_3509_, lean_object* v_h__3_3510_, lean_object* v_h__4_3511_, lean_object* v_h__5_3512_, lean_object* v_h__6_3513_, lean_object* v_h__7_3514_, lean_object* v_h__8_3515_, lean_object* v_h__9_3516_){
_start:
{
switch(lean_obj_tag(v_x_3507_))
{
case 0:
{
lean_object* v_k_3517_; lean_object* v___x_3518_; 
lean_dec(v_h__9_3516_);
lean_dec(v_h__8_3515_);
lean_dec(v_h__7_3514_);
lean_dec(v_h__6_3513_);
lean_dec(v_h__5_3512_);
lean_dec(v_h__4_3511_);
lean_dec(v_h__3_3510_);
lean_dec(v_h__2_3509_);
v_k_3517_ = lean_ctor_get(v_x_3507_, 0);
lean_inc(v_k_3517_);
lean_dec_ref_known(v_x_3507_, 1);
v___x_3518_ = lean_apply_1(v_h__1_3508_, v_k_3517_);
return v___x_3518_;
}
case 1:
{
lean_object* v_k_3519_; lean_object* v___x_3520_; 
lean_dec(v_h__9_3516_);
lean_dec(v_h__8_3515_);
lean_dec(v_h__7_3514_);
lean_dec(v_h__6_3513_);
lean_dec(v_h__5_3512_);
lean_dec(v_h__4_3511_);
lean_dec(v_h__3_3510_);
lean_dec(v_h__1_3508_);
v_k_3519_ = lean_ctor_get(v_x_3507_, 0);
lean_inc(v_k_3519_);
lean_dec_ref_known(v_x_3507_, 1);
v___x_3520_ = lean_apply_1(v_h__2_3509_, v_k_3519_);
return v___x_3520_;
}
case 2:
{
lean_object* v_k_3521_; lean_object* v___x_3522_; 
lean_dec(v_h__9_3516_);
lean_dec(v_h__8_3515_);
lean_dec(v_h__7_3514_);
lean_dec(v_h__6_3513_);
lean_dec(v_h__5_3512_);
lean_dec(v_h__4_3511_);
lean_dec(v_h__2_3509_);
lean_dec(v_h__1_3508_);
v_k_3521_ = lean_ctor_get(v_x_3507_, 0);
lean_inc(v_k_3521_);
lean_dec_ref_known(v_x_3507_, 1);
v___x_3522_ = lean_apply_1(v_h__3_3510_, v_k_3521_);
return v___x_3522_;
}
case 3:
{
lean_object* v_i_3523_; lean_object* v___x_3524_; 
lean_dec(v_h__9_3516_);
lean_dec(v_h__8_3515_);
lean_dec(v_h__7_3514_);
lean_dec(v_h__6_3513_);
lean_dec(v_h__5_3512_);
lean_dec(v_h__3_3510_);
lean_dec(v_h__2_3509_);
lean_dec(v_h__1_3508_);
v_i_3523_ = lean_ctor_get(v_x_3507_, 0);
lean_inc(v_i_3523_);
lean_dec_ref_known(v_x_3507_, 1);
v___x_3524_ = lean_apply_1(v_h__4_3511_, v_i_3523_);
return v___x_3524_;
}
case 4:
{
lean_object* v_a_3525_; lean_object* v___x_3526_; 
lean_dec(v_h__9_3516_);
lean_dec(v_h__8_3515_);
lean_dec(v_h__6_3513_);
lean_dec(v_h__5_3512_);
lean_dec(v_h__4_3511_);
lean_dec(v_h__3_3510_);
lean_dec(v_h__2_3509_);
lean_dec(v_h__1_3508_);
v_a_3525_ = lean_ctor_get(v_x_3507_, 0);
lean_inc_ref(v_a_3525_);
lean_dec_ref_known(v_x_3507_, 1);
v___x_3526_ = lean_apply_1(v_h__7_3514_, v_a_3525_);
return v___x_3526_;
}
case 5:
{
lean_object* v_a_3527_; lean_object* v_b_3528_; lean_object* v___x_3529_; 
lean_dec(v_h__9_3516_);
lean_dec(v_h__8_3515_);
lean_dec(v_h__7_3514_);
lean_dec(v_h__6_3513_);
lean_dec(v_h__4_3511_);
lean_dec(v_h__3_3510_);
lean_dec(v_h__2_3509_);
lean_dec(v_h__1_3508_);
v_a_3527_ = lean_ctor_get(v_x_3507_, 0);
lean_inc_ref(v_a_3527_);
v_b_3528_ = lean_ctor_get(v_x_3507_, 1);
lean_inc_ref(v_b_3528_);
lean_dec_ref_known(v_x_3507_, 2);
v___x_3529_ = lean_apply_2(v_h__5_3512_, v_a_3527_, v_b_3528_);
return v___x_3529_;
}
case 6:
{
lean_object* v_a_3530_; lean_object* v_b_3531_; lean_object* v___x_3532_; 
lean_dec(v_h__9_3516_);
lean_dec(v_h__7_3514_);
lean_dec(v_h__6_3513_);
lean_dec(v_h__5_3512_);
lean_dec(v_h__4_3511_);
lean_dec(v_h__3_3510_);
lean_dec(v_h__2_3509_);
lean_dec(v_h__1_3508_);
v_a_3530_ = lean_ctor_get(v_x_3507_, 0);
lean_inc_ref(v_a_3530_);
v_b_3531_ = lean_ctor_get(v_x_3507_, 1);
lean_inc_ref(v_b_3531_);
lean_dec_ref_known(v_x_3507_, 2);
v___x_3532_ = lean_apply_2(v_h__8_3515_, v_a_3530_, v_b_3531_);
return v___x_3532_;
}
case 7:
{
lean_object* v_a_3533_; lean_object* v_b_3534_; lean_object* v___x_3535_; 
lean_dec(v_h__9_3516_);
lean_dec(v_h__8_3515_);
lean_dec(v_h__7_3514_);
lean_dec(v_h__5_3512_);
lean_dec(v_h__4_3511_);
lean_dec(v_h__3_3510_);
lean_dec(v_h__2_3509_);
lean_dec(v_h__1_3508_);
v_a_3533_ = lean_ctor_get(v_x_3507_, 0);
lean_inc_ref(v_a_3533_);
v_b_3534_ = lean_ctor_get(v_x_3507_, 1);
lean_inc_ref(v_b_3534_);
lean_dec_ref_known(v_x_3507_, 2);
v___x_3535_ = lean_apply_2(v_h__6_3513_, v_a_3533_, v_b_3534_);
return v___x_3535_;
}
default: 
{
lean_object* v_a_3536_; lean_object* v_k_3537_; lean_object* v___x_3538_; 
lean_dec(v_h__8_3515_);
lean_dec(v_h__7_3514_);
lean_dec(v_h__6_3513_);
lean_dec(v_h__5_3512_);
lean_dec(v_h__4_3511_);
lean_dec(v_h__3_3510_);
lean_dec(v_h__2_3509_);
lean_dec(v_h__1_3508_);
v_a_3536_ = lean_ctor_get(v_x_3507_, 0);
lean_inc_ref(v_a_3536_);
v_k_3537_ = lean_ctor_get(v_x_3507_, 1);
lean_inc(v_k_3537_);
lean_dec_ref_known(v_x_3507_, 2);
v___x_3538_ = lean_apply_2(v_h__9_3516_, v_a_3536_, v_k_3537_);
return v___x_3538_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Expr_toPolyC_go_match__3_splitter(lean_object* v_motive_3539_, lean_object* v_x_3540_, lean_object* v_h__1_3541_, lean_object* v_h__2_3542_, lean_object* v_h__3_3543_, lean_object* v_h__4_3544_, lean_object* v_h__5_3545_, lean_object* v_h__6_3546_, lean_object* v_h__7_3547_, lean_object* v_h__8_3548_, lean_object* v_h__9_3549_){
_start:
{
switch(lean_obj_tag(v_x_3540_))
{
case 0:
{
lean_object* v_k_3550_; lean_object* v___x_3551_; 
lean_dec(v_h__9_3549_);
lean_dec(v_h__8_3548_);
lean_dec(v_h__7_3547_);
lean_dec(v_h__6_3546_);
lean_dec(v_h__5_3545_);
lean_dec(v_h__4_3544_);
lean_dec(v_h__3_3543_);
lean_dec(v_h__2_3542_);
v_k_3550_ = lean_ctor_get(v_x_3540_, 0);
lean_inc(v_k_3550_);
lean_dec_ref_known(v_x_3540_, 1);
v___x_3551_ = lean_apply_1(v_h__1_3541_, v_k_3550_);
return v___x_3551_;
}
case 1:
{
lean_object* v_k_3552_; lean_object* v___x_3553_; 
lean_dec(v_h__9_3549_);
lean_dec(v_h__8_3548_);
lean_dec(v_h__7_3547_);
lean_dec(v_h__6_3546_);
lean_dec(v_h__5_3545_);
lean_dec(v_h__4_3544_);
lean_dec(v_h__3_3543_);
lean_dec(v_h__1_3541_);
v_k_3552_ = lean_ctor_get(v_x_3540_, 0);
lean_inc(v_k_3552_);
lean_dec_ref_known(v_x_3540_, 1);
v___x_3553_ = lean_apply_1(v_h__2_3542_, v_k_3552_);
return v___x_3553_;
}
case 2:
{
lean_object* v_k_3554_; lean_object* v___x_3555_; 
lean_dec(v_h__9_3549_);
lean_dec(v_h__8_3548_);
lean_dec(v_h__7_3547_);
lean_dec(v_h__6_3546_);
lean_dec(v_h__5_3545_);
lean_dec(v_h__4_3544_);
lean_dec(v_h__2_3542_);
lean_dec(v_h__1_3541_);
v_k_3554_ = lean_ctor_get(v_x_3540_, 0);
lean_inc(v_k_3554_);
lean_dec_ref_known(v_x_3540_, 1);
v___x_3555_ = lean_apply_1(v_h__3_3543_, v_k_3554_);
return v___x_3555_;
}
case 3:
{
lean_object* v_i_3556_; lean_object* v___x_3557_; 
lean_dec(v_h__9_3549_);
lean_dec(v_h__8_3548_);
lean_dec(v_h__7_3547_);
lean_dec(v_h__6_3546_);
lean_dec(v_h__5_3545_);
lean_dec(v_h__3_3543_);
lean_dec(v_h__2_3542_);
lean_dec(v_h__1_3541_);
v_i_3556_ = lean_ctor_get(v_x_3540_, 0);
lean_inc(v_i_3556_);
lean_dec_ref_known(v_x_3540_, 1);
v___x_3557_ = lean_apply_1(v_h__4_3544_, v_i_3556_);
return v___x_3557_;
}
case 4:
{
lean_object* v_a_3558_; lean_object* v___x_3559_; 
lean_dec(v_h__9_3549_);
lean_dec(v_h__8_3548_);
lean_dec(v_h__6_3546_);
lean_dec(v_h__5_3545_);
lean_dec(v_h__4_3544_);
lean_dec(v_h__3_3543_);
lean_dec(v_h__2_3542_);
lean_dec(v_h__1_3541_);
v_a_3558_ = lean_ctor_get(v_x_3540_, 0);
lean_inc_ref(v_a_3558_);
lean_dec_ref_known(v_x_3540_, 1);
v___x_3559_ = lean_apply_1(v_h__7_3547_, v_a_3558_);
return v___x_3559_;
}
case 5:
{
lean_object* v_a_3560_; lean_object* v_b_3561_; lean_object* v___x_3562_; 
lean_dec(v_h__9_3549_);
lean_dec(v_h__8_3548_);
lean_dec(v_h__7_3547_);
lean_dec(v_h__6_3546_);
lean_dec(v_h__4_3544_);
lean_dec(v_h__3_3543_);
lean_dec(v_h__2_3542_);
lean_dec(v_h__1_3541_);
v_a_3560_ = lean_ctor_get(v_x_3540_, 0);
lean_inc_ref(v_a_3560_);
v_b_3561_ = lean_ctor_get(v_x_3540_, 1);
lean_inc_ref(v_b_3561_);
lean_dec_ref_known(v_x_3540_, 2);
v___x_3562_ = lean_apply_2(v_h__5_3545_, v_a_3560_, v_b_3561_);
return v___x_3562_;
}
case 6:
{
lean_object* v_a_3563_; lean_object* v_b_3564_; lean_object* v___x_3565_; 
lean_dec(v_h__9_3549_);
lean_dec(v_h__7_3547_);
lean_dec(v_h__6_3546_);
lean_dec(v_h__5_3545_);
lean_dec(v_h__4_3544_);
lean_dec(v_h__3_3543_);
lean_dec(v_h__2_3542_);
lean_dec(v_h__1_3541_);
v_a_3563_ = lean_ctor_get(v_x_3540_, 0);
lean_inc_ref(v_a_3563_);
v_b_3564_ = lean_ctor_get(v_x_3540_, 1);
lean_inc_ref(v_b_3564_);
lean_dec_ref_known(v_x_3540_, 2);
v___x_3565_ = lean_apply_2(v_h__8_3548_, v_a_3563_, v_b_3564_);
return v___x_3565_;
}
case 7:
{
lean_object* v_a_3566_; lean_object* v_b_3567_; lean_object* v___x_3568_; 
lean_dec(v_h__9_3549_);
lean_dec(v_h__8_3548_);
lean_dec(v_h__7_3547_);
lean_dec(v_h__5_3545_);
lean_dec(v_h__4_3544_);
lean_dec(v_h__3_3543_);
lean_dec(v_h__2_3542_);
lean_dec(v_h__1_3541_);
v_a_3566_ = lean_ctor_get(v_x_3540_, 0);
lean_inc_ref(v_a_3566_);
v_b_3567_ = lean_ctor_get(v_x_3540_, 1);
lean_inc_ref(v_b_3567_);
lean_dec_ref_known(v_x_3540_, 2);
v___x_3568_ = lean_apply_2(v_h__6_3546_, v_a_3566_, v_b_3567_);
return v___x_3568_;
}
default: 
{
lean_object* v_a_3569_; lean_object* v_k_3570_; lean_object* v___x_3571_; 
lean_dec(v_h__8_3548_);
lean_dec(v_h__7_3547_);
lean_dec(v_h__6_3546_);
lean_dec(v_h__5_3545_);
lean_dec(v_h__4_3544_);
lean_dec(v_h__3_3543_);
lean_dec(v_h__2_3542_);
lean_dec(v_h__1_3541_);
v_a_3569_ = lean_ctor_get(v_x_3540_, 0);
lean_inc_ref(v_a_3569_);
v_k_3570_ = lean_ctor_get(v_x_3540_, 1);
lean_inc(v_k_3570_);
lean_dec_ref_known(v_x_3540_, 2);
v___x_3571_ = lean_apply_2(v_h__9_3549_, v_a_3569_, v_k_3570_);
return v___x_3571_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Expr_toPolyC_go_match__1_splitter___redArg(lean_object* v_a_3572_, lean_object* v_h__1_3573_, lean_object* v_h__2_3574_, lean_object* v_h__3_3575_){
_start:
{
switch(lean_obj_tag(v_a_3572_))
{
case 0:
{
lean_object* v_k_3576_; lean_object* v___x_3577_; 
lean_dec(v_h__3_3575_);
lean_dec(v_h__2_3574_);
v_k_3576_ = lean_ctor_get(v_a_3572_, 0);
lean_inc(v_k_3576_);
lean_dec_ref_known(v_a_3572_, 1);
v___x_3577_ = lean_apply_1(v_h__1_3573_, v_k_3576_);
return v___x_3577_;
}
case 3:
{
lean_object* v_i_3578_; lean_object* v___x_3579_; 
lean_dec(v_h__3_3575_);
lean_dec(v_h__1_3573_);
v_i_3578_ = lean_ctor_get(v_a_3572_, 0);
lean_inc(v_i_3578_);
lean_dec_ref_known(v_a_3572_, 1);
v___x_3579_ = lean_apply_1(v_h__2_3574_, v_i_3578_);
return v___x_3579_;
}
default: 
{
lean_object* v___x_3580_; 
lean_dec(v_h__2_3574_);
lean_dec(v_h__1_3573_);
v___x_3580_ = lean_apply_3(v_h__3_3575_, v_a_3572_, lean_box(0), lean_box(0));
return v___x_3580_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Expr_toPolyC_go_match__1_splitter(lean_object* v_motive_3581_, lean_object* v_a_3582_, lean_object* v_h__1_3583_, lean_object* v_h__2_3584_, lean_object* v_h__3_3585_){
_start:
{
switch(lean_obj_tag(v_a_3582_))
{
case 0:
{
lean_object* v_k_3586_; lean_object* v___x_3587_; 
lean_dec(v_h__3_3585_);
lean_dec(v_h__2_3584_);
v_k_3586_ = lean_ctor_get(v_a_3582_, 0);
lean_inc(v_k_3586_);
lean_dec_ref_known(v_a_3582_, 1);
v___x_3587_ = lean_apply_1(v_h__1_3583_, v_k_3586_);
return v___x_3587_;
}
case 3:
{
lean_object* v_i_3588_; lean_object* v___x_3589_; 
lean_dec(v_h__3_3585_);
lean_dec(v_h__1_3583_);
v_i_3588_ = lean_ctor_get(v_a_3582_, 0);
lean_inc(v_i_3588_);
lean_dec_ref_known(v_a_3582_, 1);
v___x_3589_ = lean_apply_1(v_h__2_3584_, v_i_3588_);
return v___x_3589_;
}
default: 
{
lean_object* v___x_3590_; 
lean_dec(v_h__2_3584_);
lean_dec(v_h__1_3583_);
v___x_3590_ = lean_apply_3(v_h__3_3585_, v_a_3582_, lean_box(0), lean_box(0));
return v___x_3590_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Power_denote_match__3_splitter___redArg(lean_object* v_x_3591_, lean_object* v_h__1_3592_){
_start:
{
lean_object* v_x_3593_; lean_object* v_k_3594_; lean_object* v___x_3595_; 
v_x_3593_ = lean_ctor_get(v_x_3591_, 0);
lean_inc(v_x_3593_);
v_k_3594_ = lean_ctor_get(v_x_3591_, 1);
lean_inc(v_k_3594_);
lean_dec_ref(v_x_3591_);
v___x_3595_ = lean_apply_2(v_h__1_3592_, v_x_3593_, v_k_3594_);
return v___x_3595_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Power_denote_match__3_splitter(lean_object* v_motive_3596_, lean_object* v_x_3597_, lean_object* v_h__1_3598_){
_start:
{
lean_object* v_x_3599_; lean_object* v_k_3600_; lean_object* v___x_3601_; 
v_x_3599_ = lean_ctor_get(v_x_3597_, 0);
lean_inc(v_x_3599_);
v_k_3600_ = lean_ctor_get(v_x_3597_, 1);
lean_inc(v_k_3600_);
lean_dec_ref(v_x_3597_);
v___x_3601_ = lean_apply_2(v_h__1_3598_, v_x_3599_, v_k_3600_);
return v___x_3601_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Power_denote_match__1_splitter___redArg(lean_object* v_k_3602_, lean_object* v_h__1_3603_, lean_object* v_h__2_3604_, lean_object* v_h__3_3605_){
_start:
{
lean_object* v___x_3606_; uint8_t v___x_3607_; 
v___x_3606_ = lean_unsigned_to_nat(0u);
v___x_3607_ = lean_nat_dec_eq(v_k_3602_, v___x_3606_);
if (v___x_3607_ == 0)
{
lean_object* v___x_3608_; uint8_t v___x_3609_; 
lean_dec(v_h__1_3603_);
v___x_3608_ = lean_unsigned_to_nat(1u);
v___x_3609_ = lean_nat_dec_eq(v_k_3602_, v___x_3608_);
if (v___x_3609_ == 0)
{
lean_object* v___x_3610_; 
lean_dec(v_h__2_3604_);
v___x_3610_ = lean_apply_3(v_h__3_3605_, v_k_3602_, lean_box(0), lean_box(0));
return v___x_3610_;
}
else
{
lean_object* v___x_3611_; lean_object* v___x_3612_; 
lean_dec(v_h__3_3605_);
lean_dec(v_k_3602_);
v___x_3611_ = lean_box(0);
v___x_3612_ = lean_apply_1(v_h__2_3604_, v___x_3611_);
return v___x_3612_;
}
}
else
{
lean_object* v___x_3613_; lean_object* v___x_3614_; 
lean_dec(v_h__3_3605_);
lean_dec(v_h__2_3604_);
lean_dec(v_k_3602_);
v___x_3613_ = lean_box(0);
v___x_3614_ = lean_apply_1(v_h__1_3603_, v___x_3613_);
return v___x_3614_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Power_denote_match__1_splitter(lean_object* v_motive_3615_, lean_object* v_k_3616_, lean_object* v_h__1_3617_, lean_object* v_h__2_3618_, lean_object* v_h__3_3619_){
_start:
{
lean_object* v___x_3620_; uint8_t v___x_3621_; 
v___x_3620_ = lean_unsigned_to_nat(0u);
v___x_3621_ = lean_nat_dec_eq(v_k_3616_, v___x_3620_);
if (v___x_3621_ == 0)
{
lean_object* v___x_3622_; uint8_t v___x_3623_; 
lean_dec(v_h__1_3617_);
v___x_3622_ = lean_unsigned_to_nat(1u);
v___x_3623_ = lean_nat_dec_eq(v_k_3616_, v___x_3622_);
if (v___x_3623_ == 0)
{
lean_object* v___x_3624_; 
lean_dec(v_h__2_3618_);
v___x_3624_ = lean_apply_3(v_h__3_3619_, v_k_3616_, lean_box(0), lean_box(0));
return v___x_3624_;
}
else
{
lean_object* v___x_3625_; lean_object* v___x_3626_; 
lean_dec(v_h__3_3619_);
lean_dec(v_k_3616_);
v___x_3625_ = lean_box(0);
v___x_3626_ = lean_apply_1(v_h__2_3618_, v___x_3625_);
return v___x_3626_;
}
}
else
{
lean_object* v___x_3627_; lean_object* v___x_3628_; 
lean_dec(v_h__3_3619_);
lean_dec(v_h__2_3618_);
lean_dec(v_k_3616_);
v___x_3627_ = lean_box(0);
v___x_3628_ = lean_apply_1(v_h__1_3617_, v___x_3627_);
return v___x_3628_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Mon_mul__nc_match__1_splitter___redArg(lean_object* v_m_u2081_3629_, lean_object* v_h__1_3630_, lean_object* v_h__2_3631_, lean_object* v_h__3_3632_){
_start:
{
if (lean_obj_tag(v_m_u2081_3629_) == 0)
{
lean_object* v___x_3633_; lean_object* v___x_3634_; 
lean_dec(v_h__3_3632_);
lean_dec(v_h__2_3631_);
v___x_3633_ = lean_box(0);
v___x_3634_ = lean_apply_1(v_h__1_3630_, v___x_3633_);
return v___x_3634_;
}
else
{
lean_object* v_m_3635_; 
lean_dec(v_h__1_3630_);
v_m_3635_ = lean_ctor_get(v_m_u2081_3629_, 1);
if (lean_obj_tag(v_m_3635_) == 0)
{
lean_object* v_p_3636_; lean_object* v___x_3637_; 
lean_dec(v_h__3_3632_);
v_p_3636_ = lean_ctor_get(v_m_u2081_3629_, 0);
lean_inc_ref(v_p_3636_);
lean_dec_ref_known(v_m_u2081_3629_, 2);
v___x_3637_ = lean_apply_1(v_h__2_3631_, v_p_3636_);
return v___x_3637_;
}
else
{
lean_object* v_p_3638_; lean_object* v___x_3639_; 
lean_inc_ref(v_m_3635_);
lean_dec(v_h__2_3631_);
v_p_3638_ = lean_ctor_get(v_m_u2081_3629_, 0);
lean_inc_ref(v_p_3638_);
lean_dec_ref_known(v_m_u2081_3629_, 2);
v___x_3639_ = lean_apply_3(v_h__3_3632_, v_p_3638_, v_m_3635_, lean_box(0));
return v___x_3639_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Mon_mul__nc_match__1_splitter(lean_object* v_motive_3640_, lean_object* v_m_u2081_3641_, lean_object* v_h__1_3642_, lean_object* v_h__2_3643_, lean_object* v_h__3_3644_){
_start:
{
if (lean_obj_tag(v_m_u2081_3641_) == 0)
{
lean_object* v___x_3645_; lean_object* v___x_3646_; 
lean_dec(v_h__3_3644_);
lean_dec(v_h__2_3643_);
v___x_3645_ = lean_box(0);
v___x_3646_ = lean_apply_1(v_h__1_3642_, v___x_3645_);
return v___x_3646_;
}
else
{
lean_object* v_m_3647_; 
lean_dec(v_h__1_3642_);
v_m_3647_ = lean_ctor_get(v_m_u2081_3641_, 1);
if (lean_obj_tag(v_m_3647_) == 0)
{
lean_object* v_p_3648_; lean_object* v___x_3649_; 
lean_dec(v_h__3_3644_);
v_p_3648_ = lean_ctor_get(v_m_u2081_3641_, 0);
lean_inc_ref(v_p_3648_);
lean_dec_ref_known(v_m_u2081_3641_, 2);
v___x_3649_ = lean_apply_1(v_h__2_3643_, v_p_3648_);
return v___x_3649_;
}
else
{
lean_object* v_p_3650_; lean_object* v___x_3651_; 
lean_inc_ref(v_m_3647_);
lean_dec(v_h__2_3643_);
v_p_3650_ = lean_ctor_get(v_m_u2081_3641_, 0);
lean_inc_ref(v_p_3650_);
lean_dec_ref_known(v_m_u2081_3641_, 2);
v___x_3651_ = lean_apply_3(v_h__3_3644_, v_p_3650_, v_m_3647_, lean_box(0));
return v___x_3651_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_denote_x27_go_match__1_splitter___redArg(lean_object* v_p_3652_, lean_object* v_h__1_3653_, lean_object* v_h__2_3654_, lean_object* v_h__3_3655_){
_start:
{
if (lean_obj_tag(v_p_3652_) == 0)
{
lean_object* v_k_3656_; lean_object* v___x_3657_; uint8_t v___x_3658_; 
lean_dec(v_h__3_3655_);
v_k_3656_ = lean_ctor_get(v_p_3652_, 0);
lean_inc(v_k_3656_);
lean_dec_ref_known(v_p_3652_, 1);
v___x_3657_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_3658_ = lean_int_dec_eq(v_k_3656_, v___x_3657_);
if (v___x_3658_ == 0)
{
lean_object* v___x_3659_; 
lean_dec(v_h__1_3653_);
v___x_3659_ = lean_apply_2(v_h__2_3654_, v_k_3656_, lean_box(0));
return v___x_3659_;
}
else
{
lean_object* v___x_3660_; lean_object* v___x_3661_; 
lean_dec(v_k_3656_);
lean_dec(v_h__2_3654_);
v___x_3660_ = lean_box(0);
v___x_3661_ = lean_apply_1(v_h__1_3653_, v___x_3660_);
return v___x_3661_;
}
}
else
{
lean_object* v_k_3662_; lean_object* v_v_3663_; lean_object* v_p_3664_; lean_object* v___x_3665_; 
lean_dec(v_h__2_3654_);
lean_dec(v_h__1_3653_);
v_k_3662_ = lean_ctor_get(v_p_3652_, 0);
lean_inc(v_k_3662_);
v_v_3663_ = lean_ctor_get(v_p_3652_, 1);
lean_inc(v_v_3663_);
v_p_3664_ = lean_ctor_get(v_p_3652_, 2);
lean_inc_ref(v_p_3664_);
lean_dec_ref_known(v_p_3652_, 3);
v___x_3665_ = lean_apply_3(v_h__3_3655_, v_k_3662_, v_v_3663_, v_p_3664_);
return v___x_3665_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_denote_x27_go_match__1_splitter(lean_object* v_motive_3666_, lean_object* v_p_3667_, lean_object* v_h__1_3668_, lean_object* v_h__2_3669_, lean_object* v_h__3_3670_){
_start:
{
if (lean_obj_tag(v_p_3667_) == 0)
{
lean_object* v_k_3671_; lean_object* v___x_3672_; uint8_t v___x_3673_; 
lean_dec(v_h__3_3670_);
v_k_3671_ = lean_ctor_get(v_p_3667_, 0);
lean_inc(v_k_3671_);
lean_dec_ref_known(v_p_3667_, 1);
v___x_3672_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_3673_ = lean_int_dec_eq(v_k_3671_, v___x_3672_);
if (v___x_3673_ == 0)
{
lean_object* v___x_3674_; 
lean_dec(v_h__1_3668_);
v___x_3674_ = lean_apply_2(v_h__2_3669_, v_k_3671_, lean_box(0));
return v___x_3674_;
}
else
{
lean_object* v___x_3675_; lean_object* v___x_3676_; 
lean_dec(v_k_3671_);
lean_dec(v_h__2_3669_);
v___x_3675_ = lean_box(0);
v___x_3676_ = lean_apply_1(v_h__1_3668_, v___x_3675_);
return v___x_3676_;
}
}
else
{
lean_object* v_k_3677_; lean_object* v_v_3678_; lean_object* v_p_3679_; lean_object* v___x_3680_; 
lean_dec(v_h__2_3669_);
lean_dec(v_h__1_3668_);
v_k_3677_ = lean_ctor_get(v_p_3667_, 0);
lean_inc(v_k_3677_);
v_v_3678_ = lean_ctor_get(v_p_3667_, 1);
lean_inc(v_v_3678_);
v_p_3679_ = lean_ctor_get(v_p_3667_, 2);
lean_inc_ref(v_p_3679_);
lean_dec_ref_known(v_p_3667_, 3);
v___x_3680_ = lean_apply_3(v_h__3_3670_, v_k_3677_, v_v_3678_, v_p_3679_);
return v___x_3680_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_pow_match__1_splitter___redArg(lean_object* v_k_3681_, lean_object* v_h__1_3682_, lean_object* v_h__2_3683_, lean_object* v_h__3_3684_){
_start:
{
lean_object* v_zero_3685_; uint8_t v_isZero_3686_; 
v_zero_3685_ = lean_unsigned_to_nat(0u);
v_isZero_3686_ = lean_nat_dec_eq(v_k_3681_, v_zero_3685_);
if (v_isZero_3686_ == 1)
{
lean_object* v___x_3687_; lean_object* v___x_3688_; 
lean_dec(v_h__3_3684_);
lean_dec(v_h__2_3683_);
v___x_3687_ = lean_box(0);
v___x_3688_ = lean_apply_1(v_h__1_3682_, v___x_3687_);
return v___x_3688_;
}
else
{
lean_object* v_one_3689_; lean_object* v_n_3690_; uint8_t v___x_3691_; 
lean_dec(v_h__1_3682_);
v_one_3689_ = lean_unsigned_to_nat(1u);
v_n_3690_ = lean_nat_sub(v_k_3681_, v_one_3689_);
v___x_3691_ = lean_nat_dec_eq(v_n_3690_, v_zero_3685_);
if (v___x_3691_ == 0)
{
lean_object* v___x_3692_; 
lean_dec(v_h__2_3683_);
v___x_3692_ = lean_apply_2(v_h__3_3684_, v_n_3690_, lean_box(0));
return v___x_3692_;
}
else
{
lean_object* v___x_3693_; lean_object* v___x_3694_; 
lean_dec(v_n_3690_);
lean_dec(v_h__3_3684_);
v___x_3693_ = lean_box(0);
v___x_3694_ = lean_apply_1(v_h__2_3683_, v___x_3693_);
return v___x_3694_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_pow_match__1_splitter___redArg___boxed(lean_object* v_k_3695_, lean_object* v_h__1_3696_, lean_object* v_h__2_3697_, lean_object* v_h__3_3698_){
_start:
{
lean_object* v_res_3699_; 
v_res_3699_ = l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_pow_match__1_splitter___redArg(v_k_3695_, v_h__1_3696_, v_h__2_3697_, v_h__3_3698_);
lean_dec(v_k_3695_);
return v_res_3699_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_pow_match__1_splitter(lean_object* v_motive_3700_, lean_object* v_k_3701_, lean_object* v_h__1_3702_, lean_object* v_h__2_3703_, lean_object* v_h__3_3704_){
_start:
{
lean_object* v_zero_3705_; uint8_t v_isZero_3706_; 
v_zero_3705_ = lean_unsigned_to_nat(0u);
v_isZero_3706_ = lean_nat_dec_eq(v_k_3701_, v_zero_3705_);
if (v_isZero_3706_ == 1)
{
lean_object* v___x_3707_; lean_object* v___x_3708_; 
lean_dec(v_h__3_3704_);
lean_dec(v_h__2_3703_);
v___x_3707_ = lean_box(0);
v___x_3708_ = lean_apply_1(v_h__1_3702_, v___x_3707_);
return v___x_3708_;
}
else
{
lean_object* v_one_3709_; lean_object* v_n_3710_; uint8_t v___x_3711_; 
lean_dec(v_h__1_3702_);
v_one_3709_ = lean_unsigned_to_nat(1u);
v_n_3710_ = lean_nat_sub(v_k_3701_, v_one_3709_);
v___x_3711_ = lean_nat_dec_eq(v_n_3710_, v_zero_3705_);
if (v___x_3711_ == 0)
{
lean_object* v___x_3712_; 
lean_dec(v_h__2_3703_);
v___x_3712_ = lean_apply_2(v_h__3_3704_, v_n_3710_, lean_box(0));
return v___x_3712_;
}
else
{
lean_object* v___x_3713_; lean_object* v___x_3714_; 
lean_dec(v_n_3710_);
lean_dec(v_h__3_3704_);
v___x_3713_ = lean_box(0);
v___x_3714_ = lean_apply_1(v_h__2_3703_, v___x_3713_);
return v___x_3714_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_pow_match__1_splitter___boxed(lean_object* v_motive_3715_, lean_object* v_k_3716_, lean_object* v_h__1_3717_, lean_object* v_h__2_3718_, lean_object* v_h__3_3719_){
_start:
{
lean_object* v_res_3720_; 
v_res_3720_ = l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_pow_match__1_splitter(v_motive_3715_, v_k_3716_, v_h__1_3717_, v_h__2_3718_, v_h__3_3719_);
lean_dec(v_k_3716_);
return v_res_3720_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Power_toExpr(lean_object* v_pw_3721_){
_start:
{
lean_object* v_x_3722_; lean_object* v_k_3723_; lean_object* v___x_3725_; uint8_t v_isShared_3726_; uint8_t v_isSharedCheck_3734_; 
v_x_3722_ = lean_ctor_get(v_pw_3721_, 0);
v_k_3723_ = lean_ctor_get(v_pw_3721_, 1);
v_isSharedCheck_3734_ = !lean_is_exclusive(v_pw_3721_);
if (v_isSharedCheck_3734_ == 0)
{
v___x_3725_ = v_pw_3721_;
v_isShared_3726_ = v_isSharedCheck_3734_;
goto v_resetjp_3724_;
}
else
{
lean_inc(v_k_3723_);
lean_inc(v_x_3722_);
lean_dec(v_pw_3721_);
v___x_3725_ = lean_box(0);
v_isShared_3726_ = v_isSharedCheck_3734_;
goto v_resetjp_3724_;
}
v_resetjp_3724_:
{
lean_object* v___x_3727_; uint8_t v___x_3728_; 
v___x_3727_ = lean_unsigned_to_nat(1u);
v___x_3728_ = lean_nat_dec_eq(v_k_3723_, v___x_3727_);
if (v___x_3728_ == 0)
{
lean_object* v___x_3729_; lean_object* v___x_3731_; 
v___x_3729_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3729_, 0, v_x_3722_);
if (v_isShared_3726_ == 0)
{
lean_ctor_set_tag(v___x_3725_, 8);
lean_ctor_set(v___x_3725_, 0, v___x_3729_);
v___x_3731_ = v___x_3725_;
goto v_reusejp_3730_;
}
else
{
lean_object* v_reuseFailAlloc_3732_; 
v_reuseFailAlloc_3732_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3732_, 0, v___x_3729_);
lean_ctor_set(v_reuseFailAlloc_3732_, 1, v_k_3723_);
v___x_3731_ = v_reuseFailAlloc_3732_;
goto v_reusejp_3730_;
}
v_reusejp_3730_:
{
return v___x_3731_;
}
}
else
{
lean_object* v___x_3733_; 
lean_del_object(v___x_3725_);
lean_dec(v_k_3723_);
v___x_3733_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3733_, 0, v_x_3722_);
return v___x_3733_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_toExpr_go(lean_object* v_m_3735_, lean_object* v_acc_3736_){
_start:
{
if (lean_obj_tag(v_m_3735_) == 0)
{
return v_acc_3736_;
}
else
{
lean_object* v_p_3737_; lean_object* v_m_3738_; lean_object* v___x_3740_; uint8_t v_isShared_3741_; uint8_t v_isSharedCheck_3747_; 
v_p_3737_ = lean_ctor_get(v_m_3735_, 0);
v_m_3738_ = lean_ctor_get(v_m_3735_, 1);
v_isSharedCheck_3747_ = !lean_is_exclusive(v_m_3735_);
if (v_isSharedCheck_3747_ == 0)
{
v___x_3740_ = v_m_3735_;
v_isShared_3741_ = v_isSharedCheck_3747_;
goto v_resetjp_3739_;
}
else
{
lean_inc(v_m_3738_);
lean_inc(v_p_3737_);
lean_dec(v_m_3735_);
v___x_3740_ = lean_box(0);
v_isShared_3741_ = v_isSharedCheck_3747_;
goto v_resetjp_3739_;
}
v_resetjp_3739_:
{
lean_object* v___x_3742_; lean_object* v___x_3744_; 
v___x_3742_ = l_Lean_Grind_CommRing_Power_toExpr(v_p_3737_);
if (v_isShared_3741_ == 0)
{
lean_ctor_set_tag(v___x_3740_, 7);
lean_ctor_set(v___x_3740_, 1, v___x_3742_);
lean_ctor_set(v___x_3740_, 0, v_acc_3736_);
v___x_3744_ = v___x_3740_;
goto v_reusejp_3743_;
}
else
{
lean_object* v_reuseFailAlloc_3746_; 
v_reuseFailAlloc_3746_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3746_, 0, v_acc_3736_);
lean_ctor_set(v_reuseFailAlloc_3746_, 1, v___x_3742_);
v___x_3744_ = v_reuseFailAlloc_3746_;
goto v_reusejp_3743_;
}
v_reusejp_3743_:
{
v_m_3735_ = v_m_3738_;
v_acc_3736_ = v___x_3744_;
goto _start;
}
}
}
}
}
static lean_object* _init_l_Lean_Grind_CommRing_Mon_toExpr___closed__0(void){
_start:
{
lean_object* v___x_3748_; lean_object* v___x_3749_; 
v___x_3748_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___x_3749_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3749_, 0, v___x_3748_);
return v___x_3749_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_toExpr(lean_object* v_m_3750_){
_start:
{
if (lean_obj_tag(v_m_3750_) == 0)
{
lean_object* v___x_3751_; 
v___x_3751_ = lean_obj_once(&l_Lean_Grind_CommRing_Mon_toExpr___closed__0, &l_Lean_Grind_CommRing_Mon_toExpr___closed__0_once, _init_l_Lean_Grind_CommRing_Mon_toExpr___closed__0);
return v___x_3751_;
}
else
{
lean_object* v_p_3752_; lean_object* v_m_3753_; lean_object* v___x_3754_; lean_object* v___x_3755_; 
v_p_3752_ = lean_ctor_get(v_m_3750_, 0);
lean_inc_ref(v_p_3752_);
v_m_3753_ = lean_ctor_get(v_m_3750_, 1);
lean_inc(v_m_3753_);
lean_dec_ref_known(v_m_3750_, 2);
v___x_3754_ = l_Lean_Grind_CommRing_Power_toExpr(v_p_3752_);
v___x_3755_ = l_Lean_Grind_CommRing_Mon_toExpr_go(v_m_3753_, v___x_3754_);
return v___x_3755_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_toExpr_goTerm(lean_object* v_k_3756_, lean_object* v_m_3757_){
_start:
{
lean_object* v___x_3758_; uint8_t v___x_3759_; 
v___x_3758_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___x_3759_ = lean_int_dec_eq(v_k_3756_, v___x_3758_);
if (v___x_3759_ == 0)
{
lean_object* v___x_3760_; lean_object* v___x_3761_; lean_object* v___x_3762_; 
v___x_3760_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3760_, 0, v_k_3756_);
v___x_3761_ = l_Lean_Grind_CommRing_Mon_toExpr(v_m_3757_);
v___x_3762_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3762_, 0, v___x_3760_);
lean_ctor_set(v___x_3762_, 1, v___x_3761_);
return v___x_3762_;
}
else
{
lean_object* v___x_3763_; 
lean_dec(v_k_3756_);
v___x_3763_ = l_Lean_Grind_CommRing_Mon_toExpr(v_m_3757_);
return v___x_3763_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_toExpr_go(lean_object* v_p_3764_, lean_object* v_acc_3765_){
_start:
{
if (lean_obj_tag(v_p_3764_) == 0)
{
lean_object* v_k_3766_; lean_object* v___x_3768_; uint8_t v_isShared_3769_; uint8_t v_isSharedCheck_3776_; 
v_k_3766_ = lean_ctor_get(v_p_3764_, 0);
v_isSharedCheck_3776_ = !lean_is_exclusive(v_p_3764_);
if (v_isSharedCheck_3776_ == 0)
{
v___x_3768_ = v_p_3764_;
v_isShared_3769_ = v_isSharedCheck_3776_;
goto v_resetjp_3767_;
}
else
{
lean_inc(v_k_3766_);
lean_dec(v_p_3764_);
v___x_3768_ = lean_box(0);
v_isShared_3769_ = v_isSharedCheck_3776_;
goto v_resetjp_3767_;
}
v_resetjp_3767_:
{
lean_object* v___x_3770_; uint8_t v___x_3771_; 
v___x_3770_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_3771_ = lean_int_dec_eq(v_k_3766_, v___x_3770_);
if (v___x_3771_ == 0)
{
lean_object* v___x_3773_; 
if (v_isShared_3769_ == 0)
{
v___x_3773_ = v___x_3768_;
goto v_reusejp_3772_;
}
else
{
lean_object* v_reuseFailAlloc_3775_; 
v_reuseFailAlloc_3775_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3775_, 0, v_k_3766_);
v___x_3773_ = v_reuseFailAlloc_3775_;
goto v_reusejp_3772_;
}
v_reusejp_3772_:
{
lean_object* v___x_3774_; 
v___x_3774_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3774_, 0, v_acc_3765_);
lean_ctor_set(v___x_3774_, 1, v___x_3773_);
return v___x_3774_;
}
}
else
{
lean_del_object(v___x_3768_);
lean_dec(v_k_3766_);
return v_acc_3765_;
}
}
}
else
{
lean_object* v_k_3777_; lean_object* v_v_3778_; lean_object* v_p_3779_; lean_object* v___x_3780_; lean_object* v___x_3781_; 
v_k_3777_ = lean_ctor_get(v_p_3764_, 0);
lean_inc(v_k_3777_);
v_v_3778_ = lean_ctor_get(v_p_3764_, 1);
lean_inc(v_v_3778_);
v_p_3779_ = lean_ctor_get(v_p_3764_, 2);
lean_inc_ref(v_p_3779_);
lean_dec_ref_known(v_p_3764_, 3);
v___x_3780_ = l_Lean_Grind_CommRing_Poly_toExpr_goTerm(v_k_3777_, v_v_3778_);
v___x_3781_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3781_, 0, v_acc_3765_);
lean_ctor_set(v___x_3781_, 1, v___x_3780_);
v_p_3764_ = v_p_3779_;
v_acc_3765_ = v___x_3781_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_toExpr(lean_object* v_p_3783_){
_start:
{
if (lean_obj_tag(v_p_3783_) == 0)
{
lean_object* v_k_3784_; lean_object* v___x_3786_; uint8_t v_isShared_3787_; uint8_t v_isSharedCheck_3791_; 
v_k_3784_ = lean_ctor_get(v_p_3783_, 0);
v_isSharedCheck_3791_ = !lean_is_exclusive(v_p_3783_);
if (v_isSharedCheck_3791_ == 0)
{
v___x_3786_ = v_p_3783_;
v_isShared_3787_ = v_isSharedCheck_3791_;
goto v_resetjp_3785_;
}
else
{
lean_inc(v_k_3784_);
lean_dec(v_p_3783_);
v___x_3786_ = lean_box(0);
v_isShared_3787_ = v_isSharedCheck_3791_;
goto v_resetjp_3785_;
}
v_resetjp_3785_:
{
lean_object* v___x_3789_; 
if (v_isShared_3787_ == 0)
{
v___x_3789_ = v___x_3786_;
goto v_reusejp_3788_;
}
else
{
lean_object* v_reuseFailAlloc_3790_; 
v_reuseFailAlloc_3790_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3790_, 0, v_k_3784_);
v___x_3789_ = v_reuseFailAlloc_3790_;
goto v_reusejp_3788_;
}
v_reusejp_3788_:
{
return v___x_3789_;
}
}
}
else
{
lean_object* v_k_3792_; lean_object* v_v_3793_; lean_object* v_p_3794_; lean_object* v___x_3795_; lean_object* v___x_3796_; 
v_k_3792_ = lean_ctor_get(v_p_3783_, 0);
lean_inc(v_k_3792_);
v_v_3793_ = lean_ctor_get(v_p_3783_, 1);
lean_inc(v_v_3793_);
v_p_3794_ = lean_ctor_get(v_p_3783_, 2);
lean_inc_ref(v_p_3794_);
lean_dec_ref_known(v_p_3783_, 3);
v___x_3795_ = l_Lean_Grind_CommRing_Poly_toExpr_goTerm(v_k_3792_, v_v_3793_);
v___x_3796_ = l_Lean_Grind_CommRing_Poly_toExpr_go(v_p_3794_, v___x_3795_);
return v___x_3796_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteList___redArg(lean_object* v_inst_3797_, lean_object* v_ctx_3798_, lean_object* v_x_3799_){
_start:
{
if (lean_obj_tag(v_x_3799_) == 0)
{
lean_object* v_toSemiring_3800_; lean_object* v_ofNat_3801_; lean_object* v___x_3802_; lean_object* v___x_3803_; 
v_toSemiring_3800_ = lean_ctor_get(v_inst_3797_, 0);
lean_inc_ref(v_toSemiring_3800_);
lean_dec_ref(v_inst_3797_);
v_ofNat_3801_ = lean_ctor_get(v_toSemiring_3800_, 3);
lean_inc(v_ofNat_3801_);
lean_dec_ref(v_toSemiring_3800_);
v___x_3802_ = lean_unsigned_to_nat(0u);
v___x_3803_ = lean_apply_1(v_ofNat_3801_, v___x_3802_);
return v___x_3803_;
}
else
{
lean_object* v_toSemiring_3804_; lean_object* v_toAdd_3805_; lean_object* v_head_3806_; lean_object* v_tail_3807_; lean_object* v___x_3808_; lean_object* v___x_3809_; lean_object* v___x_3810_; 
v_toSemiring_3804_ = lean_ctor_get(v_inst_3797_, 0);
v_toAdd_3805_ = lean_ctor_get(v_toSemiring_3804_, 0);
lean_inc(v_toAdd_3805_);
v_head_3806_ = lean_ctor_get(v_x_3799_, 0);
lean_inc(v_head_3806_);
v_tail_3807_ = lean_ctor_get(v_x_3799_, 1);
lean_inc(v_tail_3807_);
lean_dec_ref_known(v_x_3799_, 2);
lean_inc_ref(v_inst_3797_);
v___x_3808_ = l_Lean_Grind_CommRing_Poly_denote___redArg(v_inst_3797_, v_ctx_3798_, v_head_3806_);
v___x_3809_ = l_Lean_Grind_CommRing_Poly_denoteList___redArg(v_inst_3797_, v_ctx_3798_, v_tail_3807_);
v___x_3810_ = lean_apply_2(v_toAdd_3805_, v___x_3808_, v___x_3809_);
return v___x_3810_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteList___redArg___boxed(lean_object* v_inst_3811_, lean_object* v_ctx_3812_, lean_object* v_x_3813_){
_start:
{
lean_object* v_res_3814_; 
v_res_3814_ = l_Lean_Grind_CommRing_Poly_denoteList___redArg(v_inst_3811_, v_ctx_3812_, v_x_3813_);
lean_dec_ref(v_ctx_3812_);
return v_res_3814_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteList(lean_object* v_00_u03b1_3815_, lean_object* v_inst_3816_, lean_object* v_ctx_3817_, lean_object* v_x_3818_){
_start:
{
lean_object* v___x_3819_; 
v___x_3819_ = l_Lean_Grind_CommRing_Poly_denoteList___redArg(v_inst_3816_, v_ctx_3817_, v_x_3818_);
return v___x_3819_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteList___boxed(lean_object* v_00_u03b1_3820_, lean_object* v_inst_3821_, lean_object* v_ctx_3822_, lean_object* v_x_3823_){
_start:
{
lean_object* v_res_3824_; 
v_res_3824_ = l_Lean_Grind_CommRing_Poly_denoteList(v_00_u03b1_3820_, v_inst_3821_, v_ctx_3822_, v_x_3823_);
lean_dec_ref(v_ctx_3822_);
return v_res_3824_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_denoteList_match__1_splitter___redArg(lean_object* v_x_3825_, lean_object* v_h__1_3826_, lean_object* v_h__2_3827_){
_start:
{
if (lean_obj_tag(v_x_3825_) == 0)
{
lean_object* v___x_3828_; lean_object* v___x_3829_; 
lean_dec(v_h__2_3827_);
v___x_3828_ = lean_box(0);
v___x_3829_ = lean_apply_1(v_h__1_3826_, v___x_3828_);
return v___x_3829_;
}
else
{
lean_object* v_head_3830_; lean_object* v_tail_3831_; lean_object* v___x_3832_; 
lean_dec(v_h__1_3826_);
v_head_3830_ = lean_ctor_get(v_x_3825_, 0);
lean_inc(v_head_3830_);
v_tail_3831_ = lean_ctor_get(v_x_3825_, 1);
lean_inc(v_tail_3831_);
lean_dec_ref_known(v_x_3825_, 2);
v___x_3832_ = lean_apply_2(v_h__2_3827_, v_head_3830_, v_tail_3831_);
return v___x_3832_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_Poly_denoteList_match__1_splitter(lean_object* v_motive_3833_, lean_object* v_x_3834_, lean_object* v_h__1_3835_, lean_object* v_h__2_3836_){
_start:
{
if (lean_obj_tag(v_x_3834_) == 0)
{
lean_object* v___x_3837_; lean_object* v___x_3838_; 
lean_dec(v_h__2_3836_);
v___x_3837_ = lean_box(0);
v___x_3838_ = lean_apply_1(v_h__1_3835_, v___x_3837_);
return v___x_3838_;
}
else
{
lean_object* v_head_3839_; lean_object* v_tail_3840_; lean_object* v___x_3841_; 
lean_dec(v_h__1_3835_);
v_head_3839_ = lean_ctor_get(v_x_3834_, 0);
lean_inc(v_head_3839_);
v_tail_3840_ = lean_ctor_get(v_x_3834_, 1);
lean_inc(v_tail_3840_);
lean_dec_ref_known(v_x_3834_, 2);
v___x_3841_ = lean_apply_2(v_h__2_3836_, v_head_3839_, v_tail_3840_);
return v___x_3841_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denoteAsIntModule_go___redArg(lean_object* v_inst_3842_, lean_object* v_ctx_3843_, lean_object* v_m_3844_, lean_object* v_acc_3845_){
_start:
{
if (lean_obj_tag(v_m_3844_) == 0)
{
lean_dec_ref(v_inst_3842_);
return v_acc_3845_;
}
else
{
lean_object* v_toSemiring_3846_; lean_object* v_toMul_3847_; lean_object* v_ofNat_3848_; lean_object* v_npow_3849_; lean_object* v_p_3850_; lean_object* v_m_3851_; lean_object* v___y_3853_; lean_object* v_x_3856_; lean_object* v_k_3857_; lean_object* v___x_3858_; uint8_t v___x_3859_; 
v_toSemiring_3846_ = lean_ctor_get(v_inst_3842_, 0);
v_toMul_3847_ = lean_ctor_get(v_toSemiring_3846_, 1);
v_ofNat_3848_ = lean_ctor_get(v_toSemiring_3846_, 3);
v_npow_3849_ = lean_ctor_get(v_toSemiring_3846_, 5);
v_p_3850_ = lean_ctor_get(v_m_3844_, 0);
lean_inc_ref(v_p_3850_);
v_m_3851_ = lean_ctor_get(v_m_3844_, 1);
lean_inc(v_m_3851_);
lean_dec_ref_known(v_m_3844_, 2);
v_x_3856_ = lean_ctor_get(v_p_3850_, 0);
lean_inc(v_x_3856_);
v_k_3857_ = lean_ctor_get(v_p_3850_, 1);
lean_inc(v_k_3857_);
lean_dec_ref(v_p_3850_);
v___x_3858_ = lean_unsigned_to_nat(0u);
v___x_3859_ = lean_nat_dec_eq(v_k_3857_, v___x_3858_);
if (v___x_3859_ == 0)
{
lean_object* v___x_3860_; uint8_t v___x_3861_; 
v___x_3860_ = lean_unsigned_to_nat(1u);
v___x_3861_ = lean_nat_dec_eq(v_k_3857_, v___x_3860_);
if (v___x_3861_ == 0)
{
lean_object* v___x_3862_; lean_object* v___x_3863_; 
v___x_3862_ = l_Lean_RArray_getImpl___redArg(v_ctx_3843_, v_x_3856_);
lean_dec(v_x_3856_);
lean_inc(v_npow_3849_);
v___x_3863_ = lean_apply_2(v_npow_3849_, v___x_3862_, v_k_3857_);
v___y_3853_ = v___x_3863_;
goto v___jp_3852_;
}
else
{
lean_object* v___x_3864_; 
lean_dec(v_k_3857_);
v___x_3864_ = l_Lean_RArray_getImpl___redArg(v_ctx_3843_, v_x_3856_);
lean_dec(v_x_3856_);
v___y_3853_ = v___x_3864_;
goto v___jp_3852_;
}
}
else
{
lean_object* v___x_3865_; lean_object* v___x_3866_; 
lean_dec(v_k_3857_);
lean_dec(v_x_3856_);
v___x_3865_ = lean_unsigned_to_nat(1u);
lean_inc(v_ofNat_3848_);
v___x_3866_ = lean_apply_1(v_ofNat_3848_, v___x_3865_);
v___y_3853_ = v___x_3866_;
goto v___jp_3852_;
}
v___jp_3852_:
{
lean_object* v___x_3854_; 
lean_inc(v_toMul_3847_);
v___x_3854_ = lean_apply_2(v_toMul_3847_, v_acc_3845_, v___y_3853_);
v_m_3844_ = v_m_3851_;
v_acc_3845_ = v___x_3854_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denoteAsIntModule_go___redArg___boxed(lean_object* v_inst_3867_, lean_object* v_ctx_3868_, lean_object* v_m_3869_, lean_object* v_acc_3870_){
_start:
{
lean_object* v_res_3871_; 
v_res_3871_ = l_Lean_Grind_CommRing_Mon_denoteAsIntModule_go___redArg(v_inst_3867_, v_ctx_3868_, v_m_3869_, v_acc_3870_);
lean_dec_ref(v_ctx_3868_);
return v_res_3871_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denoteAsIntModule_go(lean_object* v_00_u03b1_3872_, lean_object* v_inst_3873_, lean_object* v_ctx_3874_, lean_object* v_m_3875_, lean_object* v_acc_3876_){
_start:
{
lean_object* v___x_3877_; 
v___x_3877_ = l_Lean_Grind_CommRing_Mon_denoteAsIntModule_go___redArg(v_inst_3873_, v_ctx_3874_, v_m_3875_, v_acc_3876_);
return v___x_3877_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denoteAsIntModule_go___boxed(lean_object* v_00_u03b1_3878_, lean_object* v_inst_3879_, lean_object* v_ctx_3880_, lean_object* v_m_3881_, lean_object* v_acc_3882_){
_start:
{
lean_object* v_res_3883_; 
v_res_3883_ = l_Lean_Grind_CommRing_Mon_denoteAsIntModule_go(v_00_u03b1_3878_, v_inst_3879_, v_ctx_3880_, v_m_3881_, v_acc_3882_);
lean_dec_ref(v_ctx_3880_);
return v_res_3883_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denoteAsIntModule___redArg(lean_object* v_inst_3884_, lean_object* v_ctx_3885_, lean_object* v_m_3886_){
_start:
{
if (lean_obj_tag(v_m_3886_) == 0)
{
lean_object* v_toSemiring_3887_; lean_object* v_ofNat_3888_; lean_object* v___x_3889_; lean_object* v___x_3890_; 
v_toSemiring_3887_ = lean_ctor_get(v_inst_3884_, 0);
lean_inc_ref(v_toSemiring_3887_);
lean_dec_ref(v_inst_3884_);
v_ofNat_3888_ = lean_ctor_get(v_toSemiring_3887_, 3);
lean_inc(v_ofNat_3888_);
lean_dec_ref(v_toSemiring_3887_);
v___x_3889_ = lean_unsigned_to_nat(1u);
v___x_3890_ = lean_apply_1(v_ofNat_3888_, v___x_3889_);
return v___x_3890_;
}
else
{
lean_object* v_toSemiring_3891_; lean_object* v_p_3892_; lean_object* v_m_3893_; lean_object* v_ofNat_3894_; lean_object* v_npow_3895_; lean_object* v_x_3896_; lean_object* v_k_3897_; lean_object* v___x_3898_; uint8_t v___x_3899_; 
v_toSemiring_3891_ = lean_ctor_get(v_inst_3884_, 0);
v_p_3892_ = lean_ctor_get(v_m_3886_, 0);
lean_inc_ref(v_p_3892_);
v_m_3893_ = lean_ctor_get(v_m_3886_, 1);
lean_inc(v_m_3893_);
lean_dec_ref_known(v_m_3886_, 2);
v_ofNat_3894_ = lean_ctor_get(v_toSemiring_3891_, 3);
v_npow_3895_ = lean_ctor_get(v_toSemiring_3891_, 5);
v_x_3896_ = lean_ctor_get(v_p_3892_, 0);
lean_inc(v_x_3896_);
v_k_3897_ = lean_ctor_get(v_p_3892_, 1);
lean_inc(v_k_3897_);
lean_dec_ref(v_p_3892_);
v___x_3898_ = lean_unsigned_to_nat(0u);
v___x_3899_ = lean_nat_dec_eq(v_k_3897_, v___x_3898_);
if (v___x_3899_ == 0)
{
lean_object* v___x_3900_; uint8_t v___x_3901_; 
v___x_3900_ = lean_unsigned_to_nat(1u);
v___x_3901_ = lean_nat_dec_eq(v_k_3897_, v___x_3900_);
if (v___x_3901_ == 0)
{
lean_object* v___x_3902_; lean_object* v___x_3903_; lean_object* v___x_3904_; 
v___x_3902_ = l_Lean_RArray_getImpl___redArg(v_ctx_3885_, v_x_3896_);
lean_dec(v_x_3896_);
lean_inc(v_npow_3895_);
v___x_3903_ = lean_apply_2(v_npow_3895_, v___x_3902_, v_k_3897_);
v___x_3904_ = l_Lean_Grind_CommRing_Mon_denoteAsIntModule_go___redArg(v_inst_3884_, v_ctx_3885_, v_m_3893_, v___x_3903_);
return v___x_3904_;
}
else
{
lean_object* v___x_3905_; lean_object* v___x_3906_; 
lean_dec(v_k_3897_);
v___x_3905_ = l_Lean_RArray_getImpl___redArg(v_ctx_3885_, v_x_3896_);
lean_dec(v_x_3896_);
v___x_3906_ = l_Lean_Grind_CommRing_Mon_denoteAsIntModule_go___redArg(v_inst_3884_, v_ctx_3885_, v_m_3893_, v___x_3905_);
return v___x_3906_;
}
}
else
{
lean_object* v___x_3907_; lean_object* v___x_3908_; lean_object* v___x_3909_; 
lean_dec(v_k_3897_);
lean_dec(v_x_3896_);
v___x_3907_ = lean_unsigned_to_nat(1u);
lean_inc(v_ofNat_3894_);
v___x_3908_ = lean_apply_1(v_ofNat_3894_, v___x_3907_);
v___x_3909_ = l_Lean_Grind_CommRing_Mon_denoteAsIntModule_go___redArg(v_inst_3884_, v_ctx_3885_, v_m_3893_, v___x_3908_);
return v___x_3909_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denoteAsIntModule___redArg___boxed(lean_object* v_inst_3910_, lean_object* v_ctx_3911_, lean_object* v_m_3912_){
_start:
{
lean_object* v_res_3913_; 
v_res_3913_ = l_Lean_Grind_CommRing_Mon_denoteAsIntModule___redArg(v_inst_3910_, v_ctx_3911_, v_m_3912_);
lean_dec_ref(v_ctx_3911_);
return v_res_3913_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denoteAsIntModule(lean_object* v_00_u03b1_3914_, lean_object* v_inst_3915_, lean_object* v_ctx_3916_, lean_object* v_m_3917_){
_start:
{
lean_object* v___x_3918_; 
v___x_3918_ = l_Lean_Grind_CommRing_Mon_denoteAsIntModule___redArg(v_inst_3915_, v_ctx_3916_, v_m_3917_);
return v___x_3918_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denoteAsIntModule___boxed(lean_object* v_00_u03b1_3919_, lean_object* v_inst_3920_, lean_object* v_ctx_3921_, lean_object* v_m_3922_){
_start:
{
lean_object* v_res_3923_; 
v_res_3923_ = l_Lean_Grind_CommRing_Mon_denoteAsIntModule(v_00_u03b1_3919_, v_inst_3920_, v_ctx_3921_, v_m_3922_);
lean_dec_ref(v_ctx_3921_);
return v_res_3923_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteAsIntModule___redArg(lean_object* v_inst_3924_, lean_object* v_ctx_3925_, lean_object* v_p_3926_){
_start:
{
lean_object* v___x_3927_; 
lean_inc_ref(v_inst_3924_);
v___x_3927_ = l_Lean_Grind_Ring_toIntModule___redArg(v_inst_3924_);
if (lean_obj_tag(v_p_3926_) == 0)
{
lean_object* v_toSemiring_3928_; lean_object* v_zsmul_3929_; lean_object* v_ofNat_3930_; lean_object* v_k_3931_; lean_object* v___x_3932_; lean_object* v___x_3933_; lean_object* v___x_3934_; 
v_toSemiring_3928_ = lean_ctor_get(v_inst_3924_, 0);
lean_inc_ref(v_toSemiring_3928_);
lean_dec_ref(v_inst_3924_);
v_zsmul_3929_ = lean_ctor_get(v___x_3927_, 2);
lean_inc(v_zsmul_3929_);
lean_dec_ref(v___x_3927_);
v_ofNat_3930_ = lean_ctor_get(v_toSemiring_3928_, 3);
lean_inc(v_ofNat_3930_);
lean_dec_ref(v_toSemiring_3928_);
v_k_3931_ = lean_ctor_get(v_p_3926_, 0);
lean_inc(v_k_3931_);
lean_dec_ref_known(v_p_3926_, 1);
v___x_3932_ = lean_unsigned_to_nat(1u);
v___x_3933_ = lean_apply_1(v_ofNat_3930_, v___x_3932_);
v___x_3934_ = lean_apply_2(v_zsmul_3929_, v_k_3931_, v___x_3933_);
return v___x_3934_;
}
else
{
lean_object* v_toSemiring_3935_; lean_object* v_zsmul_3936_; lean_object* v_toAdd_3937_; lean_object* v_k_3938_; lean_object* v_v_3939_; lean_object* v_p_3940_; lean_object* v___x_3941_; lean_object* v___x_3942_; lean_object* v___x_3943_; lean_object* v___x_3944_; 
v_toSemiring_3935_ = lean_ctor_get(v_inst_3924_, 0);
v_zsmul_3936_ = lean_ctor_get(v___x_3927_, 2);
lean_inc(v_zsmul_3936_);
lean_dec_ref(v___x_3927_);
v_toAdd_3937_ = lean_ctor_get(v_toSemiring_3935_, 0);
lean_inc(v_toAdd_3937_);
v_k_3938_ = lean_ctor_get(v_p_3926_, 0);
lean_inc(v_k_3938_);
v_v_3939_ = lean_ctor_get(v_p_3926_, 1);
lean_inc(v_v_3939_);
v_p_3940_ = lean_ctor_get(v_p_3926_, 2);
lean_inc_ref(v_p_3940_);
lean_dec_ref_known(v_p_3926_, 3);
lean_inc_ref(v_inst_3924_);
v___x_3941_ = l_Lean_Grind_CommRing_Mon_denoteAsIntModule___redArg(v_inst_3924_, v_ctx_3925_, v_v_3939_);
v___x_3942_ = lean_apply_2(v_zsmul_3936_, v_k_3938_, v___x_3941_);
v___x_3943_ = l_Lean_Grind_CommRing_Poly_denoteAsIntModule___redArg(v_inst_3924_, v_ctx_3925_, v_p_3940_);
v___x_3944_ = lean_apply_2(v_toAdd_3937_, v___x_3942_, v___x_3943_);
return v___x_3944_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteAsIntModule___redArg___boxed(lean_object* v_inst_3945_, lean_object* v_ctx_3946_, lean_object* v_p_3947_){
_start:
{
lean_object* v_res_3948_; 
v_res_3948_ = l_Lean_Grind_CommRing_Poly_denoteAsIntModule___redArg(v_inst_3945_, v_ctx_3946_, v_p_3947_);
lean_dec_ref(v_ctx_3946_);
return v_res_3948_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteAsIntModule(lean_object* v_00_u03b1_3949_, lean_object* v_inst_3950_, lean_object* v_ctx_3951_, lean_object* v_p_3952_){
_start:
{
lean_object* v___x_3953_; 
v___x_3953_ = l_Lean_Grind_CommRing_Poly_denoteAsIntModule___redArg(v_inst_3950_, v_ctx_3951_, v_p_3952_);
return v___x_3953_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteAsIntModule___boxed(lean_object* v_00_u03b1_3954_, lean_object* v_inst_3955_, lean_object* v_ctx_3956_, lean_object* v_p_3957_){
_start:
{
lean_object* v_res_3958_; 
v_res_3958_ = l_Lean_Grind_CommRing_Poly_denoteAsIntModule(v_00_u03b1_3954_, v_inst_3955_, v_ctx_3956_, v_p_3957_);
lean_dec_ref(v_ctx_3956_);
return v_res_3958_;
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_eq__gcd__cert(lean_object* v_a_3959_, lean_object* v_b_3960_, lean_object* v_p_u2081_3961_, lean_object* v_p_u2082_3962_, lean_object* v_p_3963_){
_start:
{
if (lean_obj_tag(v_p_u2081_3961_) == 0)
{
if (lean_obj_tag(v_p_u2082_3962_) == 0)
{
if (lean_obj_tag(v_p_3963_) == 0)
{
lean_object* v_k_3964_; lean_object* v_k_3965_; lean_object* v_k_3966_; lean_object* v___x_3967_; lean_object* v___x_3968_; lean_object* v___x_3969_; uint8_t v___x_3970_; 
v_k_3964_ = lean_ctor_get(v_p_u2081_3961_, 0);
v_k_3965_ = lean_ctor_get(v_p_u2082_3962_, 0);
v_k_3966_ = lean_ctor_get(v_p_3963_, 0);
v___x_3967_ = lean_int_mul(v_a_3959_, v_k_3964_);
v___x_3968_ = lean_int_mul(v_b_3960_, v_k_3965_);
v___x_3969_ = lean_int_add(v___x_3967_, v___x_3968_);
lean_dec(v___x_3968_);
lean_dec(v___x_3967_);
v___x_3970_ = lean_int_dec_eq(v_k_3966_, v___x_3969_);
lean_dec(v___x_3969_);
return v___x_3970_;
}
else
{
uint8_t v___x_3971_; 
v___x_3971_ = 0;
return v___x_3971_;
}
}
else
{
uint8_t v___x_3972_; 
v___x_3972_ = 0;
return v___x_3972_;
}
}
else
{
uint8_t v___x_3973_; 
v___x_3973_ = 0;
return v___x_3973_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_eq__gcd__cert___boxed(lean_object* v_a_3974_, lean_object* v_b_3975_, lean_object* v_p_u2081_3976_, lean_object* v_p_u2082_3977_, lean_object* v_p_3978_){
_start:
{
uint8_t v_res_3979_; lean_object* v_r_3980_; 
v_res_3979_ = l_Lean_Grind_CommRing_eq__gcd__cert(v_a_3974_, v_b_3975_, v_p_u2081_3976_, v_p_u2082_3977_, v_p_3978_);
lean_dec_ref(v_p_3978_);
lean_dec_ref(v_p_u2082_3977_);
lean_dec_ref(v_p_u2081_3976_);
lean_dec(v_b_3975_);
lean_dec(v_a_3974_);
v_r_3980_ = lean_box(v_res_3979_);
return v_r_3980_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_eq__gcd__cert_match__1_splitter___redArg(lean_object* v_p_3981_, lean_object* v_h__1_3982_, lean_object* v_h__2_3983_){
_start:
{
if (lean_obj_tag(v_p_3981_) == 0)
{
lean_object* v_k_3984_; lean_object* v___x_3985_; 
lean_dec(v_h__1_3982_);
v_k_3984_ = lean_ctor_get(v_p_3981_, 0);
lean_inc(v_k_3984_);
lean_dec_ref_known(v_p_3981_, 1);
v___x_3985_ = lean_apply_1(v_h__2_3983_, v_k_3984_);
return v___x_3985_;
}
else
{
lean_object* v_k_3986_; lean_object* v_v_3987_; lean_object* v_p_3988_; lean_object* v___x_3989_; 
lean_dec(v_h__2_3983_);
v_k_3986_ = lean_ctor_get(v_p_3981_, 0);
lean_inc(v_k_3986_);
v_v_3987_ = lean_ctor_get(v_p_3981_, 1);
lean_inc(v_v_3987_);
v_p_3988_ = lean_ctor_get(v_p_3981_, 2);
lean_inc_ref(v_p_3988_);
lean_dec_ref_known(v_p_3981_, 3);
v___x_3989_ = lean_apply_3(v_h__1_3982_, v_k_3986_, v_v_3987_, v_p_3988_);
return v___x_3989_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_CommSolver_0__Lean_Grind_CommRing_eq__gcd__cert_match__1_splitter(lean_object* v_motive_3990_, lean_object* v_p_3991_, lean_object* v_h__1_3992_, lean_object* v_h__2_3993_){
_start:
{
if (lean_obj_tag(v_p_3991_) == 0)
{
lean_object* v_k_3994_; lean_object* v___x_3995_; 
lean_dec(v_h__1_3992_);
v_k_3994_ = lean_ctor_get(v_p_3991_, 0);
lean_inc(v_k_3994_);
lean_dec_ref_known(v_p_3991_, 1);
v___x_3995_ = lean_apply_1(v_h__2_3993_, v_k_3994_);
return v___x_3995_;
}
else
{
lean_object* v_k_3996_; lean_object* v_v_3997_; lean_object* v_p_3998_; lean_object* v___x_3999_; 
lean_dec(v_h__2_3993_);
v_k_3996_ = lean_ctor_get(v_p_3991_, 0);
lean_inc(v_k_3996_);
v_v_3997_ = lean_ctor_get(v_p_3991_, 1);
lean_inc(v_v_3997_);
v_p_3998_ = lean_ctor_get(v_p_3991_, 2);
lean_inc_ref(v_p_3998_);
lean_dec_ref_known(v_p_3991_, 3);
v___x_3999_ = lean_apply_3(v_h__1_3992_, v_k_3996_, v_v_3997_, v_p_3998_);
return v___x_3999_;
}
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
