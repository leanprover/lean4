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
switch(lean_ptr_tag(v_t_5_))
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
switch(lean_ptr_tag(v_x_113_))
{
case 0:
{
if (lean_ptr_tag(v_x_114_) == 0)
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
if (lean_ptr_tag(v_x_114_) == 1)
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
if (lean_ptr_tag(v_x_114_) == 2)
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
if (lean_ptr_tag(v_x_114_) == 3)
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
if (lean_ptr_tag(v_x_114_) == 4)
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
if (lean_ptr_tag(v_x_114_) == 5)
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
if (lean_ptr_tag(v_x_114_) == 6)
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
if (lean_ptr_tag(v_x_114_) == 7)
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
case 8:
{
if (lean_ptr_tag(v_x_114_) == 8)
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
default: LEAN_UNREACHABLE();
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
switch(lean_ptr_tag(v_t_170_))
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
case 8:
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
default: LEAN_UNREACHABLE();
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
switch(lean_ptr_tag(v_x_308_))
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
v___y_320_ = v___x_334_;
v___y_321_ = v___y_333_;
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
v___y_320_ = v___x_334_;
v___y_321_ = v___y_333_;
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
v___y_311_ = v___x_379_;
v___y_312_ = v___y_378_;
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
v___y_311_ = v___x_379_;
v___y_312_ = v___y_378_;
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
case 8:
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
default: LEAN_UNREACHABLE();
}
v___jp_310_:
{
lean_object* v___x_314_; lean_object* v___x_315_; uint8_t v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; 
lean_inc(v___y_311_);
v___x_314_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_314_, 0, v___y_311_);
lean_ctor_set(v___x_314_, 1, v___y_313_);
lean_inc(v___y_312_);
v___x_315_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_315_, 0, v___y_312_);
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
lean_inc(v___y_320_);
v___x_323_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_323_, 0, v___y_320_);
lean_ctor_set(v___x_323_, 1, v___y_322_);
lean_inc(v___y_321_);
v___x_324_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_324_, 0, v___y_321_);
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
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Grind_CommRing_instReprPower_repr_spec__0(lean_object* v_a_566_){
_start:
{
lean_object* v___x_567_; 
v___x_567_ = lean_nat_to_int(v_a_566_);
return v___x_567_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_581_; lean_object* v___x_582_; 
v___x_581_ = lean_unsigned_to_nat(5u);
v___x_582_ = lean_nat_to_int(v___x_581_);
return v___x_582_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__13(void){
_start:
{
lean_object* v___x_590_; lean_object* v___x_591_; 
v___x_590_ = ((lean_object*)(l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__0));
v___x_591_ = lean_string_length(v___x_590_);
return v___x_591_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__14(void){
_start:
{
lean_object* v___x_592_; lean_object* v___x_593_; 
v___x_592_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__13, &l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__13_once, _init_l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__13);
v___x_593_ = lean_nat_to_int(v___x_592_);
return v___x_593_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instReprPower_repr___redArg(lean_object* v_x_598_){
_start:
{
lean_object* v_x_599_; lean_object* v_k_600_; lean_object* v___x_602_; uint8_t v_isShared_603_; uint8_t v_isSharedCheck_634_; 
v_x_599_ = lean_ctor_get(v_x_598_, 0);
v_k_600_ = lean_ctor_get(v_x_598_, 1);
v_isSharedCheck_634_ = !lean_is_exclusive(v_x_598_);
if (v_isSharedCheck_634_ == 0)
{
v___x_602_ = v_x_598_;
v_isShared_603_ = v_isSharedCheck_634_;
goto v_resetjp_601_;
}
else
{
lean_inc(v_k_600_);
lean_inc(v_x_599_);
lean_dec(v_x_598_);
v___x_602_ = lean_box(0);
v_isShared_603_ = v_isSharedCheck_634_;
goto v_resetjp_601_;
}
v_resetjp_601_:
{
lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_606_; lean_object* v___x_607_; lean_object* v___x_608_; lean_object* v___x_610_; 
v___x_604_ = ((lean_object*)(l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__5));
v___x_605_ = ((lean_object*)(l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__6));
v___x_606_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__7, &l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__7_once, _init_l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__7);
v___x_607_ = l_Nat_reprFast(v_x_599_);
lean_dec(v_x_599_);
v___x_608_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_608_, 0, v___x_607_);
if (v_isShared_603_ == 0)
{
lean_ctor_set_tag(v___x_602_, 4);
lean_ctor_set(v___x_602_, 1, v___x_608_);
lean_ctor_set(v___x_602_, 0, v___x_606_);
v___x_610_ = v___x_602_;
goto v_reusejp_609_;
}
else
{
lean_object* v_reuseFailAlloc_633_; 
v_reuseFailAlloc_633_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_633_, 0, v___x_606_);
lean_ctor_set(v_reuseFailAlloc_633_, 1, v___x_608_);
v___x_610_ = v_reuseFailAlloc_633_;
goto v_reusejp_609_;
}
v_reusejp_609_:
{
uint8_t v___x_611_; lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; lean_object* v___x_622_; lean_object* v___x_623_; lean_object* v___x_624_; lean_object* v___x_625_; lean_object* v___x_626_; lean_object* v___x_627_; lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; 
v___x_611_ = 0;
v___x_612_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_612_, 0, v___x_610_);
lean_ctor_set_uint8(v___x_612_, sizeof(void*)*1, v___x_611_);
v___x_613_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_613_, 0, v___x_605_);
lean_ctor_set(v___x_613_, 1, v___x_612_);
v___x_614_ = ((lean_object*)(l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__9));
v___x_615_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_615_, 0, v___x_613_);
lean_ctor_set(v___x_615_, 1, v___x_614_);
v___x_616_ = lean_box(1);
v___x_617_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_617_, 0, v___x_615_);
lean_ctor_set(v___x_617_, 1, v___x_616_);
v___x_618_ = ((lean_object*)(l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__11));
v___x_619_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_619_, 0, v___x_617_);
lean_ctor_set(v___x_619_, 1, v___x_618_);
v___x_620_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_620_, 0, v___x_619_);
lean_ctor_set(v___x_620_, 1, v___x_604_);
v___x_621_ = l_Nat_reprFast(v_k_600_);
lean_dec(v_k_600_);
v___x_622_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_622_, 0, v___x_621_);
v___x_623_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_623_, 0, v___x_606_);
lean_ctor_set(v___x_623_, 1, v___x_622_);
v___x_624_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_624_, 0, v___x_623_);
lean_ctor_set_uint8(v___x_624_, sizeof(void*)*1, v___x_611_);
v___x_625_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_625_, 0, v___x_620_);
lean_ctor_set(v___x_625_, 1, v___x_624_);
v___x_626_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__14, &l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__14_once, _init_l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__14);
v___x_627_ = ((lean_object*)(l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__15));
v___x_628_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_628_, 0, v___x_627_);
lean_ctor_set(v___x_628_, 1, v___x_625_);
v___x_629_ = ((lean_object*)(l_Lean_Grind_CommRing_instReprPower_repr___redArg___closed__16));
v___x_630_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_630_, 0, v___x_628_);
lean_ctor_set(v___x_630_, 1, v___x_629_);
v___x_631_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_631_, 0, v___x_626_);
lean_ctor_set(v___x_631_, 1, v___x_630_);
v___x_632_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_632_, 0, v___x_631_);
lean_ctor_set_uint8(v___x_632_, sizeof(void*)*1, v___x_611_);
return v___x_632_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instReprPower_repr(lean_object* v_x_635_, lean_object* v_prec_636_){
_start:
{
lean_object* v___x_637_; 
v___x_637_ = l_Lean_Grind_CommRing_instReprPower_repr___redArg(v_x_635_);
return v___x_637_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instReprPower_repr___boxed(lean_object* v_x_638_, lean_object* v_prec_639_){
_start:
{
lean_object* v_res_640_; 
v_res_640_ = l_Lean_Grind_CommRing_instReprPower_repr(v_x_638_, v_prec_639_);
lean_dec(v_prec_639_);
return v_res_640_;
}
}
LEAN_EXPORT uint64_t l_Lean_Grind_CommRing_instHashablePower_hash(lean_object* v_t_647_){
_start:
{
lean_object* v_x_648_; lean_object* v_k_649_; uint64_t v___x_650_; uint64_t v___x_651_; uint64_t v___x_652_; 
v_x_648_ = lean_ctor_get(v_t_647_, 0);
v_k_649_ = lean_ctor_get(v_t_647_, 1);
v___x_650_ = lean_uint64_of_nat(v_x_648_);
v___x_651_ = lean_uint64_of_nat(v_k_649_);
v___x_652_ = lean_uint64_mix_hash(v___x_650_, v___x_651_);
return v___x_652_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instHashablePower_hash___boxed(lean_object* v_t_653_){
_start:
{
uint64_t v_res_654_; lean_object* v_r_655_; 
v_res_654_ = l_Lean_Grind_CommRing_instHashablePower_hash(v_t_653_);
lean_dec_ref(v_t_653_);
v_r_655_ = lean_box_uint64(v_res_654_);
return v_r_655_;
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Power_varLt(lean_object* v_p_u2081_658_, lean_object* v_p_u2082_659_){
_start:
{
lean_object* v_x_660_; lean_object* v_x_661_; uint8_t v___x_662_; 
v_x_660_ = lean_ctor_get(v_p_u2081_658_, 0);
v_x_661_ = lean_ctor_get(v_p_u2082_659_, 0);
v___x_662_ = lean_nat_dec_lt(v_x_660_, v_x_661_);
return v___x_662_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Power_varLt___boxed(lean_object* v_p_u2081_663_, lean_object* v_p_u2082_664_){
_start:
{
uint8_t v_res_665_; lean_object* v_r_666_; 
v_res_665_ = l_Lean_Grind_CommRing_Power_varLt(v_p_u2081_663_, v_p_u2082_664_);
lean_dec_ref(v_p_u2082_664_);
lean_dec_ref(v_p_u2081_663_);
v_r_666_ = lean_box(v_res_665_);
return v_r_666_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Power_denote___redArg(lean_object* v_inst_667_, lean_object* v_ctx_668_, lean_object* v_x_669_){
_start:
{
lean_object* v_ofNat_670_; lean_object* v_npow_671_; lean_object* v_x_672_; lean_object* v_k_673_; lean_object* v___x_674_; uint8_t v___x_675_; 
v_ofNat_670_ = lean_ctor_get(v_inst_667_, 3);
lean_inc(v_ofNat_670_);
v_npow_671_ = lean_ctor_get(v_inst_667_, 5);
lean_inc(v_npow_671_);
lean_dec_ref(v_inst_667_);
v_x_672_ = lean_ctor_get(v_x_669_, 0);
lean_inc(v_x_672_);
v_k_673_ = lean_ctor_get(v_x_669_, 1);
lean_inc(v_k_673_);
lean_dec_ref(v_x_669_);
v___x_674_ = lean_unsigned_to_nat(0u);
v___x_675_ = lean_nat_dec_eq(v_k_673_, v___x_674_);
if (v___x_675_ == 0)
{
lean_object* v___x_676_; uint8_t v___x_677_; 
lean_dec(v_ofNat_670_);
v___x_676_ = lean_unsigned_to_nat(1u);
v___x_677_ = lean_nat_dec_eq(v_k_673_, v___x_676_);
if (v___x_677_ == 0)
{
lean_object* v___x_678_; lean_object* v___x_679_; 
v___x_678_ = l_Lean_RArray_getImpl___redArg(v_ctx_668_, v_x_672_);
lean_dec(v_x_672_);
v___x_679_ = lean_apply_2(v_npow_671_, v___x_678_, v_k_673_);
return v___x_679_;
}
else
{
lean_object* v___x_680_; 
lean_dec(v_k_673_);
lean_dec(v_npow_671_);
v___x_680_ = l_Lean_RArray_getImpl___redArg(v_ctx_668_, v_x_672_);
lean_dec(v_x_672_);
return v___x_680_;
}
}
else
{
lean_object* v___x_681_; lean_object* v___x_682_; 
lean_dec(v_k_673_);
lean_dec(v_x_672_);
lean_dec(v_npow_671_);
v___x_681_ = lean_unsigned_to_nat(1u);
v___x_682_ = lean_apply_1(v_ofNat_670_, v___x_681_);
return v___x_682_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Power_denote___redArg___boxed(lean_object* v_inst_683_, lean_object* v_ctx_684_, lean_object* v_x_685_){
_start:
{
lean_object* v_res_686_; 
v_res_686_ = l_Lean_Grind_CommRing_Power_denote___redArg(v_inst_683_, v_ctx_684_, v_x_685_);
lean_dec_ref(v_ctx_684_);
return v_res_686_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Power_denote(lean_object* v_00_u03b1_687_, lean_object* v_inst_688_, lean_object* v_ctx_689_, lean_object* v_x_690_){
_start:
{
lean_object* v_ofNat_691_; lean_object* v_npow_692_; lean_object* v_x_693_; lean_object* v_k_694_; lean_object* v___x_695_; uint8_t v___x_696_; 
v_ofNat_691_ = lean_ctor_get(v_inst_688_, 3);
lean_inc(v_ofNat_691_);
v_npow_692_ = lean_ctor_get(v_inst_688_, 5);
lean_inc(v_npow_692_);
lean_dec_ref(v_inst_688_);
v_x_693_ = lean_ctor_get(v_x_690_, 0);
lean_inc(v_x_693_);
v_k_694_ = lean_ctor_get(v_x_690_, 1);
lean_inc(v_k_694_);
lean_dec_ref(v_x_690_);
v___x_695_ = lean_unsigned_to_nat(0u);
v___x_696_ = lean_nat_dec_eq(v_k_694_, v___x_695_);
if (v___x_696_ == 0)
{
lean_object* v___x_697_; uint8_t v___x_698_; 
lean_dec(v_ofNat_691_);
v___x_697_ = lean_unsigned_to_nat(1u);
v___x_698_ = lean_nat_dec_eq(v_k_694_, v___x_697_);
if (v___x_698_ == 0)
{
lean_object* v___x_699_; lean_object* v___x_700_; 
v___x_699_ = l_Lean_RArray_getImpl___redArg(v_ctx_689_, v_x_693_);
lean_dec(v_x_693_);
v___x_700_ = lean_apply_2(v_npow_692_, v___x_699_, v_k_694_);
return v___x_700_;
}
else
{
lean_object* v___x_701_; 
lean_dec(v_k_694_);
lean_dec(v_npow_692_);
v___x_701_ = l_Lean_RArray_getImpl___redArg(v_ctx_689_, v_x_693_);
lean_dec(v_x_693_);
return v___x_701_;
}
}
else
{
lean_object* v___x_702_; lean_object* v___x_703_; 
lean_dec(v_k_694_);
lean_dec(v_x_693_);
lean_dec(v_npow_692_);
v___x_702_ = lean_unsigned_to_nat(1u);
v___x_703_ = lean_apply_1(v_ofNat_691_, v___x_702_);
return v___x_703_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Power_denote___boxed(lean_object* v_00_u03b1_704_, lean_object* v_inst_705_, lean_object* v_ctx_706_, lean_object* v_x_707_){
_start:
{
lean_object* v_res_708_; 
v_res_708_ = l_Lean_Grind_CommRing_Power_denote(v_00_u03b1_704_, v_inst_705_, v_ctx_706_, v_x_707_);
lean_dec_ref(v_ctx_706_);
return v_res_708_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_ctorIdx___impl(lean_object* v_x_709_){
_start:
{
lean_object* v___x_710_; 
v___x_710_ = lean_obj_tag_nat(v_x_709_);
return v___x_710_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_ctorIdx___impl___boxed(lean_object* v_x_711_){
_start:
{
lean_object* v_res_712_; 
v_res_712_ = l_Lean_Grind_CommRing_Mon_ctorIdx___impl(v_x_711_);
lean_dec(v_x_711_);
return v_res_712_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_ctorElim___redArg(lean_object* v_t_713_, lean_object* v_k_714_){
_start:
{
if (!lean_is_scalar(v_t_713_))
{
lean_object* v_p_715_; lean_object* v_m_716_; lean_object* v___x_717_; 
v_p_715_ = lean_ctor_get(v_t_713_, 0);
lean_inc_ref(v_p_715_);
v_m_716_ = lean_ctor_get(v_t_713_, 1);
lean_inc(v_m_716_);
lean_dec_ref_known(v_t_713_, 2);
v___x_717_ = lean_apply_2(v_k_714_, v_p_715_, v_m_716_);
return v___x_717_;
}
else
{
return v_k_714_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_ctorElim(lean_object* v_motive_718_, lean_object* v_ctorIdx_719_, lean_object* v_t_720_, lean_object* v_h_721_, lean_object* v_k_722_){
_start:
{
lean_object* v___x_723_; 
v___x_723_ = l_Lean_Grind_CommRing_Mon_ctorElim___redArg(v_t_720_, v_k_722_);
return v___x_723_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_ctorElim___boxed(lean_object* v_motive_724_, lean_object* v_ctorIdx_725_, lean_object* v_t_726_, lean_object* v_h_727_, lean_object* v_k_728_){
_start:
{
lean_object* v_res_729_; 
v_res_729_ = l_Lean_Grind_CommRing_Mon_ctorElim(v_motive_724_, v_ctorIdx_725_, v_t_726_, v_h_727_, v_k_728_);
lean_dec(v_ctorIdx_725_);
return v_res_729_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_unit_elim___redArg(lean_object* v_t_730_, lean_object* v_unit_731_){
_start:
{
lean_object* v___x_732_; 
v___x_732_ = l_Lean_Grind_CommRing_Mon_ctorElim___redArg(v_t_730_, v_unit_731_);
return v___x_732_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_unit_elim(lean_object* v_motive_733_, lean_object* v_t_734_, lean_object* v_h_735_, lean_object* v_unit_736_){
_start:
{
lean_object* v___x_737_; 
v___x_737_ = l_Lean_Grind_CommRing_Mon_ctorElim___redArg(v_t_734_, v_unit_736_);
return v___x_737_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_mult_elim___redArg(lean_object* v_t_738_, lean_object* v_mult_739_){
_start:
{
lean_object* v___x_740_; 
v___x_740_ = l_Lean_Grind_CommRing_Mon_ctorElim___redArg(v_t_738_, v_mult_739_);
return v___x_740_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_mult_elim(lean_object* v_motive_741_, lean_object* v_t_742_, lean_object* v_h_743_, lean_object* v_mult_744_){
_start:
{
lean_object* v___x_745_; 
v___x_745_ = l_Lean_Grind_CommRing_Mon_ctorElim___redArg(v_t_742_, v_mult_744_);
return v___x_745_;
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_instBEqMon_beq(lean_object* v_x_746_, lean_object* v_x_747_){
_start:
{
if (!lean_is_scalar(v_x_746_))
{
if (!lean_is_scalar(v_x_747_))
{
lean_object* v_p_751_; lean_object* v_m_752_; lean_object* v_p_753_; lean_object* v_m_754_; uint8_t v___x_755_; 
v_p_751_ = lean_ctor_get(v_x_746_, 0);
v_m_752_ = lean_ctor_get(v_x_746_, 1);
v_p_753_ = lean_ctor_get(v_x_747_, 0);
v_m_754_ = lean_ctor_get(v_x_747_, 1);
v___x_755_ = l_Lean_Grind_CommRing_instBEqPower_beq(v_p_751_, v_p_753_);
if (v___x_755_ == 0)
{
return v___x_755_;
}
else
{
v_x_746_ = v_m_752_;
v_x_747_ = v_m_754_;
goto _start;
}
}
else
{
uint8_t v___x_750_; 
v___x_750_ = 0;
return v___x_750_;
}
}
else
{
if (!lean_is_scalar(v_x_747_))
{
uint8_t v___x_749_; 
v___x_749_ = 0;
return v___x_749_;
}
else
{
uint8_t v___x_748_; 
v___x_748_ = 1;
return v___x_748_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instBEqMon_beq___boxed(lean_object* v_x_757_, lean_object* v_x_758_){
_start:
{
uint8_t v_res_759_; lean_object* v_r_760_; 
v_res_759_ = l_Lean_Grind_CommRing_instBEqMon_beq(v_x_757_, v_x_758_);
lean_dec(v_x_758_);
lean_dec(v_x_757_);
v_r_760_ = lean_box(v_res_759_);
return v_r_760_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instReprMon_repr(lean_object* v_x_772_, lean_object* v_prec_773_){
_start:
{
lean_object* v___y_775_; 
if (!lean_is_scalar(v_x_772_))
{
lean_object* v_p_785_; lean_object* v_m_786_; lean_object* v___x_788_; uint8_t v_isShared_789_; uint8_t v_isSharedCheck_809_; 
v_p_785_ = lean_ctor_get(v_x_772_, 0);
v_m_786_ = lean_ctor_get(v_x_772_, 1);
v_isSharedCheck_809_ = !lean_is_exclusive(v_x_772_);
if (v_isSharedCheck_809_ == 0)
{
v___x_788_ = v_x_772_;
v_isShared_789_ = v_isSharedCheck_809_;
goto v_resetjp_787_;
}
else
{
lean_inc(v_m_786_);
lean_inc(v_p_785_);
lean_dec(v_x_772_);
v___x_788_ = lean_box(0);
v_isShared_789_ = v_isSharedCheck_809_;
goto v_resetjp_787_;
}
v_resetjp_787_:
{
lean_object* v___x_790_; lean_object* v___y_792_; uint8_t v___x_806_; 
v___x_790_ = lean_unsigned_to_nat(1024u);
v___x_806_ = lean_nat_dec_le(v___x_790_, v_prec_773_);
if (v___x_806_ == 0)
{
lean_object* v___x_807_; 
v___x_807_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__3, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__3_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__3);
v___y_792_ = v___x_807_;
goto v___jp_791_;
}
else
{
lean_object* v___x_808_; 
v___x_808_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___y_792_ = v___x_808_;
goto v___jp_791_;
}
v___jp_791_:
{
lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; lean_object* v___x_797_; 
v___x_793_ = lean_box(1);
v___x_794_ = ((lean_object*)(l_Lean_Grind_CommRing_instReprMon_repr___closed__4));
v___x_795_ = l_Lean_Grind_CommRing_instReprPower_repr___redArg(v_p_785_);
if (v_isShared_789_ == 0)
{
lean_ctor_set_tag(v___x_788_, 5);
lean_ctor_set(v___x_788_, 1, v___x_795_);
lean_ctor_set(v___x_788_, 0, v___x_794_);
v___x_797_ = v___x_788_;
goto v_reusejp_796_;
}
else
{
lean_object* v_reuseFailAlloc_805_; 
v_reuseFailAlloc_805_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_805_, 0, v___x_794_);
lean_ctor_set(v_reuseFailAlloc_805_, 1, v___x_795_);
v___x_797_ = v_reuseFailAlloc_805_;
goto v_reusejp_796_;
}
v_reusejp_796_:
{
lean_object* v___x_798_; lean_object* v___x_799_; lean_object* v___x_800_; lean_object* v___x_801_; uint8_t v___x_802_; lean_object* v___x_803_; lean_object* v___x_804_; 
v___x_798_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_798_, 0, v___x_797_);
lean_ctor_set(v___x_798_, 1, v___x_793_);
v___x_799_ = l_Lean_Grind_CommRing_instReprMon_repr(v_m_786_, v___x_790_);
v___x_800_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_800_, 0, v___x_798_);
lean_ctor_set(v___x_800_, 1, v___x_799_);
lean_inc(v___y_792_);
v___x_801_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_801_, 0, v___y_792_);
lean_ctor_set(v___x_801_, 1, v___x_800_);
v___x_802_ = 0;
v___x_803_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_803_, 0, v___x_801_);
lean_ctor_set_uint8(v___x_803_, sizeof(void*)*1, v___x_802_);
v___x_804_ = l_Repr_addAppParen(v___x_803_, v_prec_773_);
return v___x_804_;
}
}
}
}
else
{
lean_object* v___x_781_; uint8_t v___x_782_; 
v___x_781_ = lean_unsigned_to_nat(1024u);
v___x_782_ = lean_nat_dec_le(v___x_781_, v_prec_773_);
if (v___x_782_ == 0)
{
lean_object* v___x_783_; 
v___x_783_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__3, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__3_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__3);
v___y_775_ = v___x_783_;
goto v___jp_774_;
}
else
{
lean_object* v___x_784_; 
v___x_784_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___y_775_ = v___x_784_;
goto v___jp_774_;
}
}
v___jp_774_:
{
lean_object* v___x_776_; lean_object* v___x_777_; uint8_t v___x_778_; lean_object* v___x_779_; lean_object* v___x_780_; 
v___x_776_ = ((lean_object*)(l_Lean_Grind_CommRing_instReprMon_repr___closed__1));
lean_inc(v___y_775_);
v___x_777_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_777_, 0, v___y_775_);
lean_ctor_set(v___x_777_, 1, v___x_776_);
v___x_778_ = 0;
v___x_779_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_779_, 0, v___x_777_);
lean_ctor_set_uint8(v___x_779_, sizeof(void*)*1, v___x_778_);
v___x_780_ = l_Repr_addAppParen(v___x_779_, v_prec_773_);
return v___x_780_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instReprMon_repr___boxed(lean_object* v_x_810_, lean_object* v_prec_811_){
_start:
{
lean_object* v_res_812_; 
v_res_812_ = l_Lean_Grind_CommRing_instReprMon_repr(v_x_810_, v_prec_811_);
lean_dec(v_prec_811_);
return v_res_812_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_instInhabitedMon_default(void){
_start:
{
lean_object* v___x_815_; 
v___x_815_ = lean_box(0);
return v___x_815_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_instInhabitedMon(void){
_start:
{
lean_object* v___x_816_; 
v___x_816_ = lean_box(0);
return v___x_816_;
}
}
LEAN_EXPORT uint64_t l_Lean_Grind_CommRing_instHashableMon_hash(lean_object* v_t_817_){
_start:
{
if (!lean_is_scalar(v_t_817_))
{
lean_object* v_p_819_; lean_object* v_m_820_; uint64_t v___x_821_; uint64_t v___x_822_; uint64_t v___x_823_; uint64_t v___x_824_; uint64_t v___x_825_; 
v_p_819_ = lean_ctor_get(v_t_817_, 0);
v_m_820_ = lean_ctor_get(v_t_817_, 1);
v___x_821_ = 1ULL;
v___x_822_ = l_Lean_Grind_CommRing_instHashablePower_hash(v_p_819_);
v___x_823_ = lean_uint64_mix_hash(v___x_821_, v___x_822_);
v___x_824_ = l_Lean_Grind_CommRing_instHashableMon_hash(v_m_820_);
v___x_825_ = lean_uint64_mix_hash(v___x_823_, v___x_824_);
return v___x_825_;
}
else
{
uint64_t v___x_818_; 
v___x_818_ = 0ULL;
return v___x_818_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instHashableMon_hash___boxed(lean_object* v_t_826_){
_start:
{
uint64_t v_res_827_; lean_object* v_r_828_; 
v_res_827_ = l_Lean_Grind_CommRing_instHashableMon_hash(v_t_826_);
lean_dec(v_t_826_);
v_r_828_ = lean_box_uint64(v_res_827_);
return v_r_828_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denote___redArg(lean_object* v_inst_831_, lean_object* v_ctx_832_, lean_object* v_x_833_){
_start:
{
if (!lean_is_scalar(v_x_833_))
{
lean_object* v_toMul_837_; lean_object* v_ofNat_838_; lean_object* v_npow_839_; lean_object* v_p_840_; lean_object* v_m_841_; lean_object* v___y_843_; lean_object* v_x_846_; lean_object* v_k_847_; lean_object* v___x_848_; uint8_t v___x_849_; 
v_toMul_837_ = lean_ctor_get(v_inst_831_, 1);
lean_inc(v_toMul_837_);
v_ofNat_838_ = lean_ctor_get(v_inst_831_, 3);
v_npow_839_ = lean_ctor_get(v_inst_831_, 5);
v_p_840_ = lean_ctor_get(v_x_833_, 0);
lean_inc_ref(v_p_840_);
v_m_841_ = lean_ctor_get(v_x_833_, 1);
lean_inc(v_m_841_);
lean_dec_ref_known(v_x_833_, 2);
v_x_846_ = lean_ctor_get(v_p_840_, 0);
lean_inc(v_x_846_);
v_k_847_ = lean_ctor_get(v_p_840_, 1);
lean_inc(v_k_847_);
lean_dec_ref(v_p_840_);
v___x_848_ = lean_unsigned_to_nat(0u);
v___x_849_ = lean_nat_dec_eq(v_k_847_, v___x_848_);
if (v___x_849_ == 0)
{
lean_object* v___x_850_; uint8_t v___x_851_; 
v___x_850_ = lean_unsigned_to_nat(1u);
v___x_851_ = lean_nat_dec_eq(v_k_847_, v___x_850_);
if (v___x_851_ == 0)
{
lean_object* v___x_852_; lean_object* v___x_853_; 
v___x_852_ = l_Lean_RArray_getImpl___redArg(v_ctx_832_, v_x_846_);
lean_dec(v_x_846_);
lean_inc(v_npow_839_);
v___x_853_ = lean_apply_2(v_npow_839_, v___x_852_, v_k_847_);
v___y_843_ = v___x_853_;
goto v___jp_842_;
}
else
{
lean_object* v___x_854_; 
lean_dec(v_k_847_);
v___x_854_ = l_Lean_RArray_getImpl___redArg(v_ctx_832_, v_x_846_);
lean_dec(v_x_846_);
v___y_843_ = v___x_854_;
goto v___jp_842_;
}
}
else
{
lean_object* v___x_855_; lean_object* v___x_856_; 
lean_dec(v_k_847_);
lean_dec(v_x_846_);
v___x_855_ = lean_unsigned_to_nat(1u);
lean_inc(v_ofNat_838_);
v___x_856_ = lean_apply_1(v_ofNat_838_, v___x_855_);
v___y_843_ = v___x_856_;
goto v___jp_842_;
}
v___jp_842_:
{
lean_object* v___x_844_; lean_object* v___x_845_; 
v___x_844_ = l_Lean_Grind_CommRing_Mon_denote___redArg(v_inst_831_, v_ctx_832_, v_m_841_);
v___x_845_ = lean_apply_2(v_toMul_837_, v___y_843_, v___x_844_);
return v___x_845_;
}
}
else
{
lean_object* v_ofNat_834_; lean_object* v___x_835_; lean_object* v___x_836_; 
v_ofNat_834_ = lean_ctor_get(v_inst_831_, 3);
lean_inc(v_ofNat_834_);
lean_dec_ref(v_inst_831_);
v___x_835_ = lean_unsigned_to_nat(1u);
v___x_836_ = lean_apply_1(v_ofNat_834_, v___x_835_);
return v___x_836_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denote___redArg___boxed(lean_object* v_inst_857_, lean_object* v_ctx_858_, lean_object* v_x_859_){
_start:
{
lean_object* v_res_860_; 
v_res_860_ = l_Lean_Grind_CommRing_Mon_denote___redArg(v_inst_857_, v_ctx_858_, v_x_859_);
lean_dec_ref(v_ctx_858_);
return v_res_860_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denote(lean_object* v_00_u03b1_861_, lean_object* v_inst_862_, lean_object* v_ctx_863_, lean_object* v_x_864_){
_start:
{
lean_object* v___x_865_; 
v___x_865_ = l_Lean_Grind_CommRing_Mon_denote___redArg(v_inst_862_, v_ctx_863_, v_x_864_);
return v___x_865_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denote___boxed(lean_object* v_00_u03b1_866_, lean_object* v_inst_867_, lean_object* v_ctx_868_, lean_object* v_x_869_){
_start:
{
lean_object* v_res_870_; 
v_res_870_ = l_Lean_Grind_CommRing_Mon_denote(v_00_u03b1_866_, v_inst_867_, v_ctx_868_, v_x_869_);
lean_dec_ref(v_ctx_868_);
return v_res_870_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(lean_object* v_inst_871_, lean_object* v_ctx_872_, lean_object* v_m_873_, lean_object* v_acc_874_){
_start:
{
if (!lean_is_scalar(v_m_873_))
{
lean_object* v_toMul_875_; lean_object* v_ofNat_876_; lean_object* v_npow_877_; lean_object* v_p_878_; lean_object* v_m_879_; lean_object* v___y_881_; lean_object* v_x_884_; lean_object* v_k_885_; lean_object* v___x_886_; uint8_t v___x_887_; 
v_toMul_875_ = lean_ctor_get(v_inst_871_, 1);
v_ofNat_876_ = lean_ctor_get(v_inst_871_, 3);
v_npow_877_ = lean_ctor_get(v_inst_871_, 5);
v_p_878_ = lean_ctor_get(v_m_873_, 0);
lean_inc_ref(v_p_878_);
v_m_879_ = lean_ctor_get(v_m_873_, 1);
lean_inc(v_m_879_);
lean_dec_ref_known(v_m_873_, 2);
v_x_884_ = lean_ctor_get(v_p_878_, 0);
lean_inc(v_x_884_);
v_k_885_ = lean_ctor_get(v_p_878_, 1);
lean_inc(v_k_885_);
lean_dec_ref(v_p_878_);
v___x_886_ = lean_unsigned_to_nat(0u);
v___x_887_ = lean_nat_dec_eq(v_k_885_, v___x_886_);
if (v___x_887_ == 0)
{
lean_object* v___x_888_; uint8_t v___x_889_; 
v___x_888_ = lean_unsigned_to_nat(1u);
v___x_889_ = lean_nat_dec_eq(v_k_885_, v___x_888_);
if (v___x_889_ == 0)
{
lean_object* v___x_890_; lean_object* v___x_891_; 
v___x_890_ = l_Lean_RArray_getImpl___redArg(v_ctx_872_, v_x_884_);
lean_dec(v_x_884_);
lean_inc(v_npow_877_);
v___x_891_ = lean_apply_2(v_npow_877_, v___x_890_, v_k_885_);
v___y_881_ = v___x_891_;
goto v___jp_880_;
}
else
{
lean_object* v___x_892_; 
lean_dec(v_k_885_);
v___x_892_ = l_Lean_RArray_getImpl___redArg(v_ctx_872_, v_x_884_);
lean_dec(v_x_884_);
v___y_881_ = v___x_892_;
goto v___jp_880_;
}
}
else
{
lean_object* v___x_893_; lean_object* v___x_894_; 
lean_dec(v_k_885_);
lean_dec(v_x_884_);
v___x_893_ = lean_unsigned_to_nat(1u);
lean_inc(v_ofNat_876_);
v___x_894_ = lean_apply_1(v_ofNat_876_, v___x_893_);
v___y_881_ = v___x_894_;
goto v___jp_880_;
}
v___jp_880_:
{
lean_object* v___x_882_; 
lean_inc(v_toMul_875_);
v___x_882_ = lean_apply_2(v_toMul_875_, v_acc_874_, v___y_881_);
v_m_873_ = v_m_879_;
v_acc_874_ = v___x_882_;
goto _start;
}
}
else
{
lean_dec_ref(v_inst_871_);
return v_acc_874_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg___boxed(lean_object* v_inst_895_, lean_object* v_ctx_896_, lean_object* v_m_897_, lean_object* v_acc_898_){
_start:
{
lean_object* v_res_899_; 
v_res_899_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_inst_895_, v_ctx_896_, v_m_897_, v_acc_898_);
lean_dec_ref(v_ctx_896_);
return v_res_899_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denote_x27_go(lean_object* v_00_u03b1_900_, lean_object* v_inst_901_, lean_object* v_ctx_902_, lean_object* v_m_903_, lean_object* v_acc_904_){
_start:
{
lean_object* v___x_905_; 
v___x_905_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_inst_901_, v_ctx_902_, v_m_903_, v_acc_904_);
return v___x_905_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denote_x27_go___boxed(lean_object* v_00_u03b1_906_, lean_object* v_inst_907_, lean_object* v_ctx_908_, lean_object* v_m_909_, lean_object* v_acc_910_){
_start:
{
lean_object* v_res_911_; 
v_res_911_ = l_Lean_Grind_CommRing_Mon_denote_x27_go(v_00_u03b1_906_, v_inst_907_, v_ctx_908_, v_m_909_, v_acc_910_);
lean_dec_ref(v_ctx_908_);
return v_res_911_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denote_x27___redArg(lean_object* v_inst_912_, lean_object* v_ctx_913_, lean_object* v_m_914_){
_start:
{
if (!lean_is_scalar(v_m_914_))
{
lean_object* v_p_918_; lean_object* v_m_919_; lean_object* v_ofNat_920_; lean_object* v_npow_921_; lean_object* v_x_922_; lean_object* v_k_923_; lean_object* v___x_924_; uint8_t v___x_925_; 
v_p_918_ = lean_ctor_get(v_m_914_, 0);
lean_inc_ref(v_p_918_);
v_m_919_ = lean_ctor_get(v_m_914_, 1);
lean_inc(v_m_919_);
lean_dec_ref_known(v_m_914_, 2);
v_ofNat_920_ = lean_ctor_get(v_inst_912_, 3);
v_npow_921_ = lean_ctor_get(v_inst_912_, 5);
v_x_922_ = lean_ctor_get(v_p_918_, 0);
lean_inc(v_x_922_);
v_k_923_ = lean_ctor_get(v_p_918_, 1);
lean_inc(v_k_923_);
lean_dec_ref(v_p_918_);
v___x_924_ = lean_unsigned_to_nat(0u);
v___x_925_ = lean_nat_dec_eq(v_k_923_, v___x_924_);
if (v___x_925_ == 0)
{
lean_object* v___x_926_; uint8_t v___x_927_; 
v___x_926_ = lean_unsigned_to_nat(1u);
v___x_927_ = lean_nat_dec_eq(v_k_923_, v___x_926_);
if (v___x_927_ == 0)
{
lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v___x_930_; 
v___x_928_ = l_Lean_RArray_getImpl___redArg(v_ctx_913_, v_x_922_);
lean_dec(v_x_922_);
lean_inc(v_npow_921_);
v___x_929_ = lean_apply_2(v_npow_921_, v___x_928_, v_k_923_);
v___x_930_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_inst_912_, v_ctx_913_, v_m_919_, v___x_929_);
return v___x_930_;
}
else
{
lean_object* v___x_931_; lean_object* v___x_932_; 
lean_dec(v_k_923_);
v___x_931_ = l_Lean_RArray_getImpl___redArg(v_ctx_913_, v_x_922_);
lean_dec(v_x_922_);
v___x_932_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_inst_912_, v_ctx_913_, v_m_919_, v___x_931_);
return v___x_932_;
}
}
else
{
lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; 
lean_dec(v_k_923_);
lean_dec(v_x_922_);
v___x_933_ = lean_unsigned_to_nat(1u);
lean_inc(v_ofNat_920_);
v___x_934_ = lean_apply_1(v_ofNat_920_, v___x_933_);
v___x_935_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_inst_912_, v_ctx_913_, v_m_919_, v___x_934_);
return v___x_935_;
}
}
else
{
lean_object* v_ofNat_915_; lean_object* v___x_916_; lean_object* v___x_917_; 
v_ofNat_915_ = lean_ctor_get(v_inst_912_, 3);
lean_inc(v_ofNat_915_);
lean_dec_ref(v_inst_912_);
v___x_916_ = lean_unsigned_to_nat(1u);
v___x_917_ = lean_apply_1(v_ofNat_915_, v___x_916_);
return v___x_917_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denote_x27___redArg___boxed(lean_object* v_inst_936_, lean_object* v_ctx_937_, lean_object* v_m_938_){
_start:
{
lean_object* v_res_939_; 
v_res_939_ = l_Lean_Grind_CommRing_Mon_denote_x27___redArg(v_inst_936_, v_ctx_937_, v_m_938_);
lean_dec_ref(v_ctx_937_);
return v_res_939_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denote_x27(lean_object* v_00_u03b1_940_, lean_object* v_inst_941_, lean_object* v_ctx_942_, lean_object* v_m_943_){
_start:
{
if (!lean_is_scalar(v_m_943_))
{
lean_object* v_p_947_; lean_object* v_m_948_; lean_object* v_ofNat_949_; lean_object* v_npow_950_; lean_object* v_x_951_; lean_object* v_k_952_; lean_object* v___x_953_; uint8_t v___x_954_; 
v_p_947_ = lean_ctor_get(v_m_943_, 0);
lean_inc_ref(v_p_947_);
v_m_948_ = lean_ctor_get(v_m_943_, 1);
lean_inc(v_m_948_);
lean_dec_ref_known(v_m_943_, 2);
v_ofNat_949_ = lean_ctor_get(v_inst_941_, 3);
v_npow_950_ = lean_ctor_get(v_inst_941_, 5);
v_x_951_ = lean_ctor_get(v_p_947_, 0);
lean_inc(v_x_951_);
v_k_952_ = lean_ctor_get(v_p_947_, 1);
lean_inc(v_k_952_);
lean_dec_ref(v_p_947_);
v___x_953_ = lean_unsigned_to_nat(0u);
v___x_954_ = lean_nat_dec_eq(v_k_952_, v___x_953_);
if (v___x_954_ == 0)
{
lean_object* v___x_955_; uint8_t v___x_956_; 
v___x_955_ = lean_unsigned_to_nat(1u);
v___x_956_ = lean_nat_dec_eq(v_k_952_, v___x_955_);
if (v___x_956_ == 0)
{
lean_object* v___x_957_; lean_object* v___x_958_; lean_object* v___x_959_; 
v___x_957_ = l_Lean_RArray_getImpl___redArg(v_ctx_942_, v_x_951_);
lean_dec(v_x_951_);
lean_inc(v_npow_950_);
v___x_958_ = lean_apply_2(v_npow_950_, v___x_957_, v_k_952_);
v___x_959_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_inst_941_, v_ctx_942_, v_m_948_, v___x_958_);
return v___x_959_;
}
else
{
lean_object* v___x_960_; lean_object* v___x_961_; 
lean_dec(v_k_952_);
v___x_960_ = l_Lean_RArray_getImpl___redArg(v_ctx_942_, v_x_951_);
lean_dec(v_x_951_);
v___x_961_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_inst_941_, v_ctx_942_, v_m_948_, v___x_960_);
return v___x_961_;
}
}
else
{
lean_object* v___x_962_; lean_object* v___x_963_; lean_object* v___x_964_; 
lean_dec(v_k_952_);
lean_dec(v_x_951_);
v___x_962_ = lean_unsigned_to_nat(1u);
lean_inc(v_ofNat_949_);
v___x_963_ = lean_apply_1(v_ofNat_949_, v___x_962_);
v___x_964_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_inst_941_, v_ctx_942_, v_m_948_, v___x_963_);
return v___x_964_;
}
}
else
{
lean_object* v_ofNat_944_; lean_object* v___x_945_; lean_object* v___x_946_; 
v_ofNat_944_ = lean_ctor_get(v_inst_941_, 3);
lean_inc(v_ofNat_944_);
lean_dec_ref(v_inst_941_);
v___x_945_ = lean_unsigned_to_nat(1u);
v___x_946_ = lean_apply_1(v_ofNat_944_, v___x_945_);
return v___x_946_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denote_x27___boxed(lean_object* v_00_u03b1_965_, lean_object* v_inst_966_, lean_object* v_ctx_967_, lean_object* v_m_968_){
_start:
{
lean_object* v_res_969_; 
v_res_969_ = l_Lean_Grind_CommRing_Mon_denote_x27(v_00_u03b1_965_, v_inst_966_, v_ctx_967_, v_m_968_);
lean_dec_ref(v_ctx_967_);
return v_res_969_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_ofVar(lean_object* v_x_970_){
_start:
{
lean_object* v___x_971_; lean_object* v___x_972_; lean_object* v___x_973_; lean_object* v___x_974_; 
v___x_971_ = lean_unsigned_to_nat(1u);
v___x_972_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_972_, 0, v_x_970_);
lean_ctor_set(v___x_972_, 1, v___x_971_);
v___x_973_ = lean_box(0);
v___x_974_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_974_, 0, v___x_972_);
lean_ctor_set(v___x_974_, 1, v___x_973_);
return v___x_974_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_concat(lean_object* v_m_u2081_975_, lean_object* v_m_u2082_976_){
_start:
{
if (!lean_is_scalar(v_m_u2081_975_))
{
lean_object* v_p_977_; lean_object* v_m_978_; lean_object* v___x_980_; uint8_t v_isShared_981_; uint8_t v_isSharedCheck_986_; 
v_p_977_ = lean_ctor_get(v_m_u2081_975_, 0);
v_m_978_ = lean_ctor_get(v_m_u2081_975_, 1);
v_isSharedCheck_986_ = !lean_is_exclusive(v_m_u2081_975_);
if (v_isSharedCheck_986_ == 0)
{
v___x_980_ = v_m_u2081_975_;
v_isShared_981_ = v_isSharedCheck_986_;
goto v_resetjp_979_;
}
else
{
lean_inc(v_m_978_);
lean_inc(v_p_977_);
lean_dec(v_m_u2081_975_);
v___x_980_ = lean_box(0);
v_isShared_981_ = v_isSharedCheck_986_;
goto v_resetjp_979_;
}
v_resetjp_979_:
{
lean_object* v___x_982_; lean_object* v___x_984_; 
v___x_982_ = l_Lean_Grind_CommRing_Mon_concat(v_m_978_, v_m_u2082_976_);
if (v_isShared_981_ == 0)
{
lean_ctor_set(v___x_980_, 1, v___x_982_);
v___x_984_ = v___x_980_;
goto v_reusejp_983_;
}
else
{
lean_object* v_reuseFailAlloc_985_; 
v_reuseFailAlloc_985_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_985_, 0, v_p_977_);
lean_ctor_set(v_reuseFailAlloc_985_, 1, v___x_982_);
v___x_984_ = v_reuseFailAlloc_985_;
goto v_reusejp_983_;
}
v_reusejp_983_:
{
return v___x_984_;
}
}
}
else
{
lean_inc(v_m_u2082_976_);
return v_m_u2082_976_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_concat___boxed(lean_object* v_m_u2081_987_, lean_object* v_m_u2082_988_){
_start:
{
lean_object* v_res_989_; 
v_res_989_ = l_Lean_Grind_CommRing_Mon_concat(v_m_u2081_987_, v_m_u2082_988_);
lean_dec(v_m_u2082_988_);
return v_res_989_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_mulPow(lean_object* v_pw_990_, lean_object* v_m_991_){
_start:
{
if (!lean_is_scalar(v_m_991_))
{
lean_object* v_p_993_; lean_object* v_m_994_; uint8_t v___x_995_; 
v_p_993_ = lean_ctor_get(v_m_991_, 0);
lean_inc_ref(v_p_993_);
v_m_994_ = lean_ctor_get(v_m_991_, 1);
v___x_995_ = l_Lean_Grind_CommRing_Power_varLt(v_pw_990_, v_p_993_);
if (v___x_995_ == 0)
{
lean_object* v___x_997_; uint8_t v_isShared_998_; uint8_t v_isSharedCheck_1019_; 
lean_inc(v_m_994_);
v_isSharedCheck_1019_ = !lean_is_exclusive(v_m_991_);
if (v_isSharedCheck_1019_ == 0)
{
lean_object* v_unused_1020_; lean_object* v_unused_1021_; 
v_unused_1020_ = lean_ctor_get(v_m_991_, 1);
lean_dec(v_unused_1020_);
v_unused_1021_ = lean_ctor_get(v_m_991_, 0);
lean_dec(v_unused_1021_);
v___x_997_ = v_m_991_;
v_isShared_998_ = v_isSharedCheck_1019_;
goto v_resetjp_996_;
}
else
{
lean_dec(v_m_991_);
v___x_997_ = lean_box(0);
v_isShared_998_ = v_isSharedCheck_1019_;
goto v_resetjp_996_;
}
v_resetjp_996_:
{
uint8_t v___x_999_; 
v___x_999_ = l_Lean_Grind_CommRing_Power_varLt(v_p_993_, v_pw_990_);
if (v___x_999_ == 0)
{
lean_object* v_x_1000_; lean_object* v_k_1001_; lean_object* v_k_1002_; lean_object* v___x_1004_; uint8_t v_isShared_1005_; uint8_t v_isSharedCheck_1013_; 
v_x_1000_ = lean_ctor_get(v_pw_990_, 0);
lean_inc(v_x_1000_);
v_k_1001_ = lean_ctor_get(v_pw_990_, 1);
lean_inc(v_k_1001_);
lean_dec_ref(v_pw_990_);
v_k_1002_ = lean_ctor_get(v_p_993_, 1);
v_isSharedCheck_1013_ = !lean_is_exclusive(v_p_993_);
if (v_isSharedCheck_1013_ == 0)
{
lean_object* v_unused_1014_; 
v_unused_1014_ = lean_ctor_get(v_p_993_, 0);
lean_dec(v_unused_1014_);
v___x_1004_ = v_p_993_;
v_isShared_1005_ = v_isSharedCheck_1013_;
goto v_resetjp_1003_;
}
else
{
lean_inc(v_k_1002_);
lean_dec(v_p_993_);
v___x_1004_ = lean_box(0);
v_isShared_1005_ = v_isSharedCheck_1013_;
goto v_resetjp_1003_;
}
v_resetjp_1003_:
{
lean_object* v___x_1006_; lean_object* v___x_1008_; 
v___x_1006_ = lean_nat_add(v_k_1001_, v_k_1002_);
lean_dec(v_k_1002_);
lean_dec(v_k_1001_);
if (v_isShared_1005_ == 0)
{
lean_ctor_set(v___x_1004_, 1, v___x_1006_);
lean_ctor_set(v___x_1004_, 0, v_x_1000_);
v___x_1008_ = v___x_1004_;
goto v_reusejp_1007_;
}
else
{
lean_object* v_reuseFailAlloc_1012_; 
v_reuseFailAlloc_1012_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1012_, 0, v_x_1000_);
lean_ctor_set(v_reuseFailAlloc_1012_, 1, v___x_1006_);
v___x_1008_ = v_reuseFailAlloc_1012_;
goto v_reusejp_1007_;
}
v_reusejp_1007_:
{
lean_object* v___x_1010_; 
if (v_isShared_998_ == 0)
{
lean_ctor_set(v___x_997_, 0, v___x_1008_);
v___x_1010_ = v___x_997_;
goto v_reusejp_1009_;
}
else
{
lean_object* v_reuseFailAlloc_1011_; 
v_reuseFailAlloc_1011_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1011_, 0, v___x_1008_);
lean_ctor_set(v_reuseFailAlloc_1011_, 1, v_m_994_);
v___x_1010_ = v_reuseFailAlloc_1011_;
goto v_reusejp_1009_;
}
v_reusejp_1009_:
{
return v___x_1010_;
}
}
}
}
else
{
lean_object* v___x_1015_; lean_object* v___x_1017_; 
v___x_1015_ = l_Lean_Grind_CommRing_Mon_mulPow(v_pw_990_, v_m_994_);
if (v_isShared_998_ == 0)
{
lean_ctor_set(v___x_997_, 1, v___x_1015_);
v___x_1017_ = v___x_997_;
goto v_reusejp_1016_;
}
else
{
lean_object* v_reuseFailAlloc_1018_; 
v_reuseFailAlloc_1018_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1018_, 0, v_p_993_);
lean_ctor_set(v_reuseFailAlloc_1018_, 1, v___x_1015_);
v___x_1017_ = v_reuseFailAlloc_1018_;
goto v_reusejp_1016_;
}
v_reusejp_1016_:
{
return v___x_1017_;
}
}
}
}
else
{
lean_object* v___x_1022_; 
lean_dec_ref(v_p_993_);
v___x_1022_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1022_, 0, v_pw_990_);
lean_ctor_set(v___x_1022_, 1, v_m_991_);
return v___x_1022_;
}
}
else
{
lean_object* v___x_992_; 
v___x_992_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_992_, 0, v_pw_990_);
lean_ctor_set(v___x_992_, 1, v_m_991_);
return v___x_992_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_mulPow__nc(lean_object* v_pw_1023_, lean_object* v_m_1024_){
_start:
{
if (!lean_is_scalar(v_m_1024_))
{
lean_object* v_p_1026_; lean_object* v_m_1027_; lean_object* v_x_1028_; lean_object* v_k_1029_; lean_object* v_x_1030_; lean_object* v_k_1031_; lean_object* v___x_1033_; uint8_t v_isShared_1034_; uint8_t v_isSharedCheck_1050_; 
v_p_1026_ = lean_ctor_get(v_m_1024_, 0);
lean_inc_ref(v_p_1026_);
v_m_1027_ = lean_ctor_get(v_m_1024_, 1);
v_x_1028_ = lean_ctor_get(v_pw_1023_, 0);
v_k_1029_ = lean_ctor_get(v_pw_1023_, 1);
v_x_1030_ = lean_ctor_get(v_p_1026_, 0);
v_k_1031_ = lean_ctor_get(v_p_1026_, 1);
v_isSharedCheck_1050_ = !lean_is_exclusive(v_p_1026_);
if (v_isSharedCheck_1050_ == 0)
{
v___x_1033_ = v_p_1026_;
v_isShared_1034_ = v_isSharedCheck_1050_;
goto v_resetjp_1032_;
}
else
{
lean_inc(v_k_1031_);
lean_inc(v_x_1030_);
lean_dec(v_p_1026_);
v___x_1033_ = lean_box(0);
v_isShared_1034_ = v_isSharedCheck_1050_;
goto v_resetjp_1032_;
}
v_resetjp_1032_:
{
uint8_t v___x_1035_; 
v___x_1035_ = lean_nat_dec_eq(v_x_1028_, v_x_1030_);
lean_dec(v_x_1030_);
if (v___x_1035_ == 0)
{
lean_object* v___x_1036_; 
lean_del_object(v___x_1033_);
lean_dec(v_k_1031_);
v___x_1036_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1036_, 0, v_pw_1023_);
lean_ctor_set(v___x_1036_, 1, v_m_1024_);
return v___x_1036_;
}
else
{
lean_object* v___x_1038_; uint8_t v_isShared_1039_; uint8_t v_isSharedCheck_1047_; 
lean_inc(v_k_1029_);
lean_inc(v_x_1028_);
lean_inc(v_m_1027_);
lean_dec_ref(v_pw_1023_);
v_isSharedCheck_1047_ = !lean_is_exclusive(v_m_1024_);
if (v_isSharedCheck_1047_ == 0)
{
lean_object* v_unused_1048_; lean_object* v_unused_1049_; 
v_unused_1048_ = lean_ctor_get(v_m_1024_, 1);
lean_dec(v_unused_1048_);
v_unused_1049_ = lean_ctor_get(v_m_1024_, 0);
lean_dec(v_unused_1049_);
v___x_1038_ = v_m_1024_;
v_isShared_1039_ = v_isSharedCheck_1047_;
goto v_resetjp_1037_;
}
else
{
lean_dec(v_m_1024_);
v___x_1038_ = lean_box(0);
v_isShared_1039_ = v_isSharedCheck_1047_;
goto v_resetjp_1037_;
}
v_resetjp_1037_:
{
lean_object* v___x_1040_; lean_object* v___x_1042_; 
v___x_1040_ = lean_nat_add(v_k_1029_, v_k_1031_);
lean_dec(v_k_1031_);
lean_dec(v_k_1029_);
if (v_isShared_1034_ == 0)
{
lean_ctor_set(v___x_1033_, 1, v___x_1040_);
lean_ctor_set(v___x_1033_, 0, v_x_1028_);
v___x_1042_ = v___x_1033_;
goto v_reusejp_1041_;
}
else
{
lean_object* v_reuseFailAlloc_1046_; 
v_reuseFailAlloc_1046_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1046_, 0, v_x_1028_);
lean_ctor_set(v_reuseFailAlloc_1046_, 1, v___x_1040_);
v___x_1042_ = v_reuseFailAlloc_1046_;
goto v_reusejp_1041_;
}
v_reusejp_1041_:
{
lean_object* v___x_1044_; 
if (v_isShared_1039_ == 0)
{
lean_ctor_set(v___x_1038_, 0, v___x_1042_);
v___x_1044_ = v___x_1038_;
goto v_reusejp_1043_;
}
else
{
lean_object* v_reuseFailAlloc_1045_; 
v_reuseFailAlloc_1045_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1045_, 0, v___x_1042_);
lean_ctor_set(v_reuseFailAlloc_1045_, 1, v_m_1027_);
v___x_1044_ = v_reuseFailAlloc_1045_;
goto v_reusejp_1043_;
}
v_reusejp_1043_:
{
return v___x_1044_;
}
}
}
}
}
}
else
{
lean_object* v___x_1025_; 
v___x_1025_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1025_, 0, v_pw_1023_);
lean_ctor_set(v___x_1025_, 1, v_m_1024_);
return v___x_1025_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_length(lean_object* v_x_1051_){
_start:
{
if (!lean_is_scalar(v_x_1051_))
{
lean_object* v_m_1053_; lean_object* v___x_1054_; lean_object* v___x_1055_; lean_object* v___x_1056_; 
v_m_1053_ = lean_ctor_get(v_x_1051_, 1);
v___x_1054_ = lean_unsigned_to_nat(1u);
v___x_1055_ = l_Lean_Grind_CommRing_Mon_length(v_m_1053_);
v___x_1056_ = lean_nat_add(v___x_1054_, v___x_1055_);
lean_dec(v___x_1055_);
return v___x_1056_;
}
else
{
lean_object* v___x_1052_; 
v___x_1052_ = lean_unsigned_to_nat(0u);
return v___x_1052_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_length___boxed(lean_object* v_x_1057_){
_start:
{
lean_object* v_res_1058_; 
v_res_1058_ = l_Lean_Grind_CommRing_Mon_length(v_x_1057_);
lean_dec(v_x_1057_);
return v_res_1058_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_mul_go(lean_object* v_fuel_1059_, lean_object* v_m_u2081_1060_, lean_object* v_m_u2082_1061_){
_start:
{
lean_object* v_zero_1062_; uint8_t v_isZero_1063_; 
v_zero_1062_ = lean_unsigned_to_nat(0u);
v_isZero_1063_ = lean_nat_dec_eq(v_fuel_1059_, v_zero_1062_);
if (v_isZero_1063_ == 1)
{
lean_object* v___x_1064_; 
v___x_1064_ = l_Lean_Grind_CommRing_Mon_concat(v_m_u2081_1060_, v_m_u2082_1061_);
lean_dec(v_m_u2082_1061_);
return v___x_1064_;
}
else
{
if (!lean_is_scalar(v_m_u2082_1061_))
{
if (!lean_is_scalar(v_m_u2081_1060_))
{
lean_object* v_p_1065_; lean_object* v_m_1066_; lean_object* v_p_1067_; lean_object* v_m_1068_; lean_object* v_one_1069_; lean_object* v_n_1070_; uint8_t v___x_1071_; 
v_p_1065_ = lean_ctor_get(v_m_u2082_1061_, 0);
lean_inc_ref(v_p_1065_);
v_m_1066_ = lean_ctor_get(v_m_u2082_1061_, 1);
v_p_1067_ = lean_ctor_get(v_m_u2081_1060_, 0);
v_m_1068_ = lean_ctor_get(v_m_u2081_1060_, 1);
v_one_1069_ = lean_unsigned_to_nat(1u);
v_n_1070_ = lean_nat_sub(v_fuel_1059_, v_one_1069_);
v___x_1071_ = l_Lean_Grind_CommRing_Power_varLt(v_p_1067_, v_p_1065_);
if (v___x_1071_ == 0)
{
lean_object* v___x_1073_; uint8_t v_isShared_1074_; uint8_t v_isSharedCheck_1102_; 
lean_inc(v_m_1066_);
v_isSharedCheck_1102_ = !lean_is_exclusive(v_m_u2082_1061_);
if (v_isSharedCheck_1102_ == 0)
{
lean_object* v_unused_1103_; lean_object* v_unused_1104_; 
v_unused_1103_ = lean_ctor_get(v_m_u2082_1061_, 1);
lean_dec(v_unused_1103_);
v_unused_1104_ = lean_ctor_get(v_m_u2082_1061_, 0);
lean_dec(v_unused_1104_);
v___x_1073_ = v_m_u2082_1061_;
v_isShared_1074_ = v_isSharedCheck_1102_;
goto v_resetjp_1072_;
}
else
{
lean_dec(v_m_u2082_1061_);
v___x_1073_ = lean_box(0);
v_isShared_1074_ = v_isSharedCheck_1102_;
goto v_resetjp_1072_;
}
v_resetjp_1072_:
{
uint8_t v___x_1075_; 
v___x_1075_ = l_Lean_Grind_CommRing_Power_varLt(v_p_1065_, v_p_1067_);
if (v___x_1075_ == 0)
{
lean_object* v___x_1077_; uint8_t v_isShared_1078_; uint8_t v_isSharedCheck_1095_; 
lean_inc(v_m_1068_);
lean_inc_ref(v_p_1067_);
lean_del_object(v___x_1073_);
v_isSharedCheck_1095_ = !lean_is_exclusive(v_m_u2081_1060_);
if (v_isSharedCheck_1095_ == 0)
{
lean_object* v_unused_1096_; lean_object* v_unused_1097_; 
v_unused_1096_ = lean_ctor_get(v_m_u2081_1060_, 1);
lean_dec(v_unused_1096_);
v_unused_1097_ = lean_ctor_get(v_m_u2081_1060_, 0);
lean_dec(v_unused_1097_);
v___x_1077_ = v_m_u2081_1060_;
v_isShared_1078_ = v_isSharedCheck_1095_;
goto v_resetjp_1076_;
}
else
{
lean_dec(v_m_u2081_1060_);
v___x_1077_ = lean_box(0);
v_isShared_1078_ = v_isSharedCheck_1095_;
goto v_resetjp_1076_;
}
v_resetjp_1076_:
{
lean_object* v_x_1079_; lean_object* v_k_1080_; lean_object* v_k_1081_; lean_object* v___x_1083_; uint8_t v_isShared_1084_; uint8_t v_isSharedCheck_1093_; 
v_x_1079_ = lean_ctor_get(v_p_1067_, 0);
lean_inc(v_x_1079_);
v_k_1080_ = lean_ctor_get(v_p_1067_, 1);
lean_inc(v_k_1080_);
lean_dec_ref(v_p_1067_);
v_k_1081_ = lean_ctor_get(v_p_1065_, 1);
v_isSharedCheck_1093_ = !lean_is_exclusive(v_p_1065_);
if (v_isSharedCheck_1093_ == 0)
{
lean_object* v_unused_1094_; 
v_unused_1094_ = lean_ctor_get(v_p_1065_, 0);
lean_dec(v_unused_1094_);
v___x_1083_ = v_p_1065_;
v_isShared_1084_ = v_isSharedCheck_1093_;
goto v_resetjp_1082_;
}
else
{
lean_inc(v_k_1081_);
lean_dec(v_p_1065_);
v___x_1083_ = lean_box(0);
v_isShared_1084_ = v_isSharedCheck_1093_;
goto v_resetjp_1082_;
}
v_resetjp_1082_:
{
lean_object* v___x_1085_; lean_object* v___x_1087_; 
v___x_1085_ = lean_nat_add(v_k_1080_, v_k_1081_);
lean_dec(v_k_1081_);
lean_dec(v_k_1080_);
if (v_isShared_1084_ == 0)
{
lean_ctor_set(v___x_1083_, 1, v___x_1085_);
lean_ctor_set(v___x_1083_, 0, v_x_1079_);
v___x_1087_ = v___x_1083_;
goto v_reusejp_1086_;
}
else
{
lean_object* v_reuseFailAlloc_1092_; 
v_reuseFailAlloc_1092_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1092_, 0, v_x_1079_);
lean_ctor_set(v_reuseFailAlloc_1092_, 1, v___x_1085_);
v___x_1087_ = v_reuseFailAlloc_1092_;
goto v_reusejp_1086_;
}
v_reusejp_1086_:
{
lean_object* v___x_1088_; lean_object* v___x_1090_; 
v___x_1088_ = l_Lean_Grind_CommRing_Mon_mul_go(v_n_1070_, v_m_1068_, v_m_1066_);
lean_dec(v_n_1070_);
if (v_isShared_1078_ == 0)
{
lean_ctor_set(v___x_1077_, 1, v___x_1088_);
lean_ctor_set(v___x_1077_, 0, v___x_1087_);
v___x_1090_ = v___x_1077_;
goto v_reusejp_1089_;
}
else
{
lean_object* v_reuseFailAlloc_1091_; 
v_reuseFailAlloc_1091_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1091_, 0, v___x_1087_);
lean_ctor_set(v_reuseFailAlloc_1091_, 1, v___x_1088_);
v___x_1090_ = v_reuseFailAlloc_1091_;
goto v_reusejp_1089_;
}
v_reusejp_1089_:
{
return v___x_1090_;
}
}
}
}
}
else
{
lean_object* v___x_1098_; lean_object* v___x_1100_; 
v___x_1098_ = l_Lean_Grind_CommRing_Mon_mul_go(v_n_1070_, v_m_u2081_1060_, v_m_1066_);
lean_dec(v_n_1070_);
if (v_isShared_1074_ == 0)
{
lean_ctor_set(v___x_1073_, 1, v___x_1098_);
v___x_1100_ = v___x_1073_;
goto v_reusejp_1099_;
}
else
{
lean_object* v_reuseFailAlloc_1101_; 
v_reuseFailAlloc_1101_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1101_, 0, v_p_1065_);
lean_ctor_set(v_reuseFailAlloc_1101_, 1, v___x_1098_);
v___x_1100_ = v_reuseFailAlloc_1101_;
goto v_reusejp_1099_;
}
v_reusejp_1099_:
{
return v___x_1100_;
}
}
}
}
else
{
lean_object* v___x_1106_; uint8_t v_isShared_1107_; uint8_t v_isSharedCheck_1112_; 
lean_inc(v_m_1068_);
lean_inc_ref(v_p_1067_);
lean_dec_ref(v_p_1065_);
v_isSharedCheck_1112_ = !lean_is_exclusive(v_m_u2081_1060_);
if (v_isSharedCheck_1112_ == 0)
{
lean_object* v_unused_1113_; lean_object* v_unused_1114_; 
v_unused_1113_ = lean_ctor_get(v_m_u2081_1060_, 1);
lean_dec(v_unused_1113_);
v_unused_1114_ = lean_ctor_get(v_m_u2081_1060_, 0);
lean_dec(v_unused_1114_);
v___x_1106_ = v_m_u2081_1060_;
v_isShared_1107_ = v_isSharedCheck_1112_;
goto v_resetjp_1105_;
}
else
{
lean_dec(v_m_u2081_1060_);
v___x_1106_ = lean_box(0);
v_isShared_1107_ = v_isSharedCheck_1112_;
goto v_resetjp_1105_;
}
v_resetjp_1105_:
{
lean_object* v___x_1108_; lean_object* v___x_1110_; 
v___x_1108_ = l_Lean_Grind_CommRing_Mon_mul_go(v_n_1070_, v_m_1068_, v_m_u2082_1061_);
lean_dec(v_n_1070_);
if (v_isShared_1107_ == 0)
{
lean_ctor_set(v___x_1106_, 1, v___x_1108_);
v___x_1110_ = v___x_1106_;
goto v_reusejp_1109_;
}
else
{
lean_object* v_reuseFailAlloc_1111_; 
v_reuseFailAlloc_1111_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1111_, 0, v_p_1067_);
lean_ctor_set(v_reuseFailAlloc_1111_, 1, v___x_1108_);
v___x_1110_ = v_reuseFailAlloc_1111_;
goto v_reusejp_1109_;
}
v_reusejp_1109_:
{
return v___x_1110_;
}
}
}
}
else
{
return v_m_u2082_1061_;
}
}
else
{
return v_m_u2081_1060_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_mul_go___boxed(lean_object* v_fuel_1115_, lean_object* v_m_u2081_1116_, lean_object* v_m_u2082_1117_){
_start:
{
lean_object* v_res_1118_; 
v_res_1118_ = l_Lean_Grind_CommRing_Mon_mul_go(v_fuel_1115_, v_m_u2081_1116_, v_m_u2082_1117_);
lean_dec(v_fuel_1115_);
return v_res_1118_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_mul(lean_object* v_m_u2081_1119_, lean_object* v_m_u2082_1120_){
_start:
{
lean_object* v___x_1121_; lean_object* v___x_1122_; lean_object* v___x_1123_; lean_object* v___x_1124_; lean_object* v___x_1125_; lean_object* v___x_1126_; 
v___x_1121_ = l_Lean_Grind_CommRing_Mon_length(v_m_u2081_1119_);
v___x_1122_ = l_Lean_Grind_CommRing_Mon_length(v_m_u2082_1120_);
v___x_1123_ = lean_nat_add(v___x_1121_, v___x_1122_);
lean_dec(v___x_1122_);
lean_dec(v___x_1121_);
v___x_1124_ = lean_unsigned_to_nat(1u);
v___x_1125_ = lean_nat_add(v___x_1123_, v___x_1124_);
lean_dec(v___x_1123_);
v___x_1126_ = l_Lean_Grind_CommRing_Mon_mul_go(v___x_1125_, v_m_u2081_1119_, v_m_u2082_1120_);
lean_dec(v___x_1125_);
return v___x_1126_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_mul__nc(lean_object* v_m_u2081_1127_, lean_object* v_m_u2082_1128_){
_start:
{
if (!lean_is_scalar(v_m_u2081_1127_))
{
lean_object* v_m_1129_; 
v_m_1129_ = lean_ctor_get(v_m_u2081_1127_, 1);
if (!lean_is_scalar(v_m_1129_))
{
lean_object* v_p_1132_; lean_object* v___x_1134_; uint8_t v_isShared_1135_; uint8_t v_isSharedCheck_1140_; 
lean_inc_ref(v_m_1129_);
v_p_1132_ = lean_ctor_get(v_m_u2081_1127_, 0);
v_isSharedCheck_1140_ = !lean_is_exclusive(v_m_u2081_1127_);
if (v_isSharedCheck_1140_ == 0)
{
lean_object* v_unused_1141_; 
v_unused_1141_ = lean_ctor_get(v_m_u2081_1127_, 1);
lean_dec(v_unused_1141_);
v___x_1134_ = v_m_u2081_1127_;
v_isShared_1135_ = v_isSharedCheck_1140_;
goto v_resetjp_1133_;
}
else
{
lean_inc(v_p_1132_);
lean_dec(v_m_u2081_1127_);
v___x_1134_ = lean_box(0);
v_isShared_1135_ = v_isSharedCheck_1140_;
goto v_resetjp_1133_;
}
v_resetjp_1133_:
{
lean_object* v___x_1136_; lean_object* v___x_1138_; 
v___x_1136_ = l_Lean_Grind_CommRing_Mon_mul__nc(v_m_1129_, v_m_u2082_1128_);
if (v_isShared_1135_ == 0)
{
lean_ctor_set(v___x_1134_, 1, v___x_1136_);
v___x_1138_ = v___x_1134_;
goto v_reusejp_1137_;
}
else
{
lean_object* v_reuseFailAlloc_1139_; 
v_reuseFailAlloc_1139_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1139_, 0, v_p_1132_);
lean_ctor_set(v_reuseFailAlloc_1139_, 1, v___x_1136_);
v___x_1138_ = v_reuseFailAlloc_1139_;
goto v_reusejp_1137_;
}
v_reusejp_1137_:
{
return v___x_1138_;
}
}
}
else
{
lean_object* v_p_1130_; lean_object* v___x_1131_; 
v_p_1130_ = lean_ctor_get(v_m_u2081_1127_, 0);
lean_inc_ref(v_p_1130_);
lean_dec_ref_known(v_m_u2081_1127_, 2);
v___x_1131_ = l_Lean_Grind_CommRing_Mon_mulPow__nc(v_p_1130_, v_m_u2082_1128_);
return v___x_1131_;
}
}
else
{
return v_m_u2082_1128_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_degree(lean_object* v_x_1142_){
_start:
{
if (!lean_is_scalar(v_x_1142_))
{
lean_object* v_p_1144_; lean_object* v_m_1145_; lean_object* v_k_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; 
v_p_1144_ = lean_ctor_get(v_x_1142_, 0);
v_m_1145_ = lean_ctor_get(v_x_1142_, 1);
v_k_1146_ = lean_ctor_get(v_p_1144_, 1);
v___x_1147_ = l_Lean_Grind_CommRing_Mon_degree(v_m_1145_);
v___x_1148_ = lean_nat_add(v_k_1146_, v___x_1147_);
lean_dec(v___x_1147_);
return v___x_1148_;
}
else
{
lean_object* v___x_1143_; 
v___x_1143_ = lean_unsigned_to_nat(0u);
return v___x_1143_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_degree___boxed(lean_object* v_x_1149_){
_start:
{
lean_object* v_res_1150_; 
v_res_1150_ = l_Lean_Grind_CommRing_Mon_degree(v_x_1149_);
lean_dec(v_x_1149_);
return v_res_1150_;
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Var_revlex(lean_object* v_x_1151_, lean_object* v_y_1152_){
_start:
{
uint8_t v___x_1153_; 
v___x_1153_ = lean_nat_dec_lt(v_x_1151_, v_y_1152_);
if (v___x_1153_ == 0)
{
uint8_t v___x_1154_; 
v___x_1154_ = lean_nat_dec_lt(v_y_1152_, v_x_1151_);
if (v___x_1154_ == 0)
{
uint8_t v___x_1155_; 
v___x_1155_ = 1;
return v___x_1155_;
}
else
{
uint8_t v___x_1156_; 
v___x_1156_ = 0;
return v___x_1156_;
}
}
else
{
uint8_t v___x_1157_; 
v___x_1157_ = 2;
return v___x_1157_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Var_revlex___boxed(lean_object* v_x_1158_, lean_object* v_y_1159_){
_start:
{
uint8_t v_res_1160_; lean_object* v_r_1161_; 
v_res_1160_ = l_Lean_Grind_CommRing_Var_revlex(v_x_1158_, v_y_1159_);
lean_dec(v_y_1159_);
lean_dec(v_x_1158_);
v_r_1161_ = lean_box(v_res_1160_);
return v_r_1161_;
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_powerRevlex(lean_object* v_k_u2081_1162_, lean_object* v_k_u2082_1163_){
_start:
{
uint8_t v___x_1164_; 
v___x_1164_ = lean_nat_dec_lt(v_k_u2081_1162_, v_k_u2082_1163_);
if (v___x_1164_ == 0)
{
uint8_t v___x_1165_; 
v___x_1165_ = lean_nat_dec_lt(v_k_u2082_1163_, v_k_u2081_1162_);
if (v___x_1165_ == 0)
{
uint8_t v___x_1166_; 
v___x_1166_ = 1;
return v___x_1166_;
}
else
{
uint8_t v___x_1167_; 
v___x_1167_ = 0;
return v___x_1167_;
}
}
else
{
uint8_t v___x_1168_; 
v___x_1168_ = 2;
return v___x_1168_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_powerRevlex___boxed(lean_object* v_k_u2081_1169_, lean_object* v_k_u2082_1170_){
_start:
{
uint8_t v_res_1171_; lean_object* v_r_1172_; 
v_res_1171_ = l_Lean_Grind_CommRing_powerRevlex(v_k_u2081_1169_, v_k_u2082_1170_);
lean_dec(v_k_u2082_1170_);
lean_dec(v_k_u2081_1169_);
v_r_1172_ = lean_box(v_res_1171_);
return v_r_1172_;
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Power_revlex(lean_object* v_p_u2081_1173_, lean_object* v_p_u2082_1174_){
_start:
{
lean_object* v_x_1175_; lean_object* v_k_1176_; lean_object* v_x_1177_; lean_object* v_k_1178_; uint8_t v___x_1179_; 
v_x_1175_ = lean_ctor_get(v_p_u2081_1173_, 0);
v_k_1176_ = lean_ctor_get(v_p_u2081_1173_, 1);
v_x_1177_ = lean_ctor_get(v_p_u2082_1174_, 0);
v_k_1178_ = lean_ctor_get(v_p_u2082_1174_, 1);
v___x_1179_ = l_Lean_Grind_CommRing_Var_revlex(v_x_1175_, v_x_1177_);
if (v___x_1179_ == 1)
{
uint8_t v___x_1180_; 
v___x_1180_ = l_Lean_Grind_CommRing_powerRevlex(v_k_1176_, v_k_1178_);
return v___x_1180_;
}
else
{
return v___x_1179_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Power_revlex___boxed(lean_object* v_p_u2081_1181_, lean_object* v_p_u2082_1182_){
_start:
{
uint8_t v_res_1183_; lean_object* v_r_1184_; 
v_res_1183_ = l_Lean_Grind_CommRing_Power_revlex(v_p_u2081_1181_, v_p_u2082_1182_);
lean_dec_ref(v_p_u2082_1182_);
lean_dec_ref(v_p_u2081_1181_);
v_r_1184_ = lean_box(v_res_1183_);
return v_r_1184_;
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Mon_revlexWF(lean_object* v_m_u2081_1185_, lean_object* v_m_u2082_1186_){
_start:
{
if (!lean_is_scalar(v_m_u2081_1185_))
{
if (!lean_is_scalar(v_m_u2082_1186_))
{
lean_object* v_p_1190_; lean_object* v_p_1191_; lean_object* v_m_1192_; lean_object* v_m_1193_; lean_object* v_x_1194_; lean_object* v_k_1195_; lean_object* v_x_1196_; lean_object* v_k_1197_; uint8_t v___x_1198_; 
v_p_1190_ = lean_ctor_get(v_m_u2081_1185_, 0);
v_p_1191_ = lean_ctor_get(v_m_u2082_1186_, 0);
v_m_1192_ = lean_ctor_get(v_m_u2081_1185_, 1);
v_m_1193_ = lean_ctor_get(v_m_u2082_1186_, 1);
v_x_1194_ = lean_ctor_get(v_p_1190_, 0);
v_k_1195_ = lean_ctor_get(v_p_1190_, 1);
v_x_1196_ = lean_ctor_get(v_p_1191_, 0);
v_k_1197_ = lean_ctor_get(v_p_1191_, 1);
v___x_1198_ = lean_nat_dec_eq(v_x_1194_, v_x_1196_);
if (v___x_1198_ == 0)
{
uint8_t v___x_1199_; 
v___x_1199_ = lean_nat_dec_lt(v_x_1194_, v_x_1196_);
if (v___x_1199_ == 0)
{
uint8_t v___x_1200_; 
v___x_1200_ = l_Lean_Grind_CommRing_Mon_revlexWF(v_m_u2081_1185_, v_m_1193_);
if (v___x_1200_ == 1)
{
uint8_t v___x_1201_; 
v___x_1201_ = 2;
return v___x_1201_;
}
else
{
return v___x_1200_;
}
}
else
{
uint8_t v___x_1202_; 
v___x_1202_ = l_Lean_Grind_CommRing_Mon_revlexWF(v_m_1192_, v_m_u2082_1186_);
if (v___x_1202_ == 1)
{
uint8_t v___x_1203_; 
v___x_1203_ = 0;
return v___x_1203_;
}
else
{
return v___x_1202_;
}
}
}
else
{
uint8_t v___x_1204_; 
v___x_1204_ = l_Lean_Grind_CommRing_Mon_revlexWF(v_m_1192_, v_m_1193_);
if (v___x_1204_ == 1)
{
uint8_t v___x_1205_; 
v___x_1205_ = l_Lean_Grind_CommRing_powerRevlex(v_k_1195_, v_k_1197_);
return v___x_1205_;
}
else
{
return v___x_1204_;
}
}
}
else
{
uint8_t v___x_1189_; 
v___x_1189_ = 0;
return v___x_1189_;
}
}
else
{
if (!lean_is_scalar(v_m_u2082_1186_))
{
uint8_t v___x_1188_; 
v___x_1188_ = 2;
return v___x_1188_;
}
else
{
uint8_t v___x_1187_; 
v___x_1187_ = 1;
return v___x_1187_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_revlexWF___boxed(lean_object* v_m_u2081_1206_, lean_object* v_m_u2082_1207_){
_start:
{
uint8_t v_res_1208_; lean_object* v_r_1209_; 
v_res_1208_ = l_Lean_Grind_CommRing_Mon_revlexWF(v_m_u2081_1206_, v_m_u2082_1207_);
lean_dec(v_m_u2082_1207_);
lean_dec(v_m_u2081_1206_);
v_r_1209_ = lean_box(v_res_1208_);
return v_r_1209_;
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Mon_revlexFuel(lean_object* v_fuel_1210_, lean_object* v_m_u2081_1211_, lean_object* v_m_u2082_1212_){
_start:
{
lean_object* v_zero_1213_; uint8_t v_isZero_1214_; 
v_zero_1213_ = lean_unsigned_to_nat(0u);
v_isZero_1214_ = lean_nat_dec_eq(v_fuel_1210_, v_zero_1213_);
if (v_isZero_1214_ == 1)
{
uint8_t v___x_1215_; 
v___x_1215_ = l_Lean_Grind_CommRing_Mon_revlexWF(v_m_u2081_1211_, v_m_u2082_1212_);
return v___x_1215_;
}
else
{
if (!lean_is_scalar(v_m_u2081_1211_))
{
if (!lean_is_scalar(v_m_u2082_1212_))
{
lean_object* v_p_1219_; lean_object* v_p_1220_; lean_object* v_m_1221_; lean_object* v_m_1222_; lean_object* v_x_1223_; lean_object* v_k_1224_; lean_object* v_x_1225_; lean_object* v_k_1226_; lean_object* v_one_1227_; lean_object* v_n_1228_; uint8_t v___x_1229_; 
v_p_1219_ = lean_ctor_get(v_m_u2081_1211_, 0);
v_p_1220_ = lean_ctor_get(v_m_u2082_1212_, 0);
v_m_1221_ = lean_ctor_get(v_m_u2081_1211_, 1);
v_m_1222_ = lean_ctor_get(v_m_u2082_1212_, 1);
v_x_1223_ = lean_ctor_get(v_p_1219_, 0);
v_k_1224_ = lean_ctor_get(v_p_1219_, 1);
v_x_1225_ = lean_ctor_get(v_p_1220_, 0);
v_k_1226_ = lean_ctor_get(v_p_1220_, 1);
v_one_1227_ = lean_unsigned_to_nat(1u);
v_n_1228_ = lean_nat_sub(v_fuel_1210_, v_one_1227_);
v___x_1229_ = lean_nat_dec_eq(v_x_1223_, v_x_1225_);
if (v___x_1229_ == 0)
{
uint8_t v___x_1230_; 
v___x_1230_ = lean_nat_dec_lt(v_x_1223_, v_x_1225_);
if (v___x_1230_ == 0)
{
uint8_t v___x_1231_; 
v___x_1231_ = l_Lean_Grind_CommRing_Mon_revlexFuel(v_n_1228_, v_m_u2081_1211_, v_m_1222_);
lean_dec(v_n_1228_);
if (v___x_1231_ == 1)
{
uint8_t v___x_1232_; 
v___x_1232_ = 2;
return v___x_1232_;
}
else
{
return v___x_1231_;
}
}
else
{
uint8_t v___x_1233_; 
v___x_1233_ = l_Lean_Grind_CommRing_Mon_revlexFuel(v_n_1228_, v_m_1221_, v_m_u2082_1212_);
lean_dec(v_n_1228_);
if (v___x_1233_ == 1)
{
uint8_t v___x_1234_; 
v___x_1234_ = 0;
return v___x_1234_;
}
else
{
return v___x_1233_;
}
}
}
else
{
uint8_t v___x_1235_; 
v___x_1235_ = l_Lean_Grind_CommRing_Mon_revlexFuel(v_n_1228_, v_m_1221_, v_m_1222_);
lean_dec(v_n_1228_);
if (v___x_1235_ == 1)
{
uint8_t v___x_1236_; 
v___x_1236_ = l_Lean_Grind_CommRing_powerRevlex(v_k_1224_, v_k_1226_);
return v___x_1236_;
}
else
{
return v___x_1235_;
}
}
}
else
{
uint8_t v___x_1218_; 
v___x_1218_ = 0;
return v___x_1218_;
}
}
else
{
if (!lean_is_scalar(v_m_u2082_1212_))
{
uint8_t v___x_1217_; 
v___x_1217_ = 2;
return v___x_1217_;
}
else
{
uint8_t v___x_1216_; 
v___x_1216_ = 1;
return v___x_1216_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_revlexFuel___boxed(lean_object* v_fuel_1237_, lean_object* v_m_u2081_1238_, lean_object* v_m_u2082_1239_){
_start:
{
uint8_t v_res_1240_; lean_object* v_r_1241_; 
v_res_1240_ = l_Lean_Grind_CommRing_Mon_revlexFuel(v_fuel_1237_, v_m_u2081_1238_, v_m_u2082_1239_);
lean_dec(v_m_u2082_1239_);
lean_dec(v_m_u2081_1238_);
lean_dec(v_fuel_1237_);
v_r_1241_ = lean_box(v_res_1240_);
return v_r_1241_;
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Mon_revlex(lean_object* v_m_u2081_1242_, lean_object* v_m_u2082_1243_){
_start:
{
lean_object* v___x_1244_; lean_object* v___x_1245_; lean_object* v___x_1246_; lean_object* v___x_1247_; lean_object* v___x_1248_; uint8_t v___x_1249_; 
v___x_1244_ = l_Lean_Grind_CommRing_Mon_length(v_m_u2081_1242_);
v___x_1245_ = l_Lean_Grind_CommRing_Mon_length(v_m_u2082_1243_);
v___x_1246_ = lean_nat_add(v___x_1244_, v___x_1245_);
lean_dec(v___x_1245_);
lean_dec(v___x_1244_);
v___x_1247_ = lean_unsigned_to_nat(1u);
v___x_1248_ = lean_nat_add(v___x_1246_, v___x_1247_);
lean_dec(v___x_1246_);
v___x_1249_ = l_Lean_Grind_CommRing_Mon_revlexFuel(v___x_1248_, v_m_u2081_1242_, v_m_u2082_1243_);
lean_dec(v___x_1248_);
return v___x_1249_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_revlex___boxed(lean_object* v_m_u2081_1250_, lean_object* v_m_u2082_1251_){
_start:
{
uint8_t v_res_1252_; lean_object* v_r_1253_; 
v_res_1252_ = l_Lean_Grind_CommRing_Mon_revlex(v_m_u2081_1250_, v_m_u2082_1251_);
lean_dec(v_m_u2082_1251_);
lean_dec(v_m_u2081_1250_);
v_r_1253_ = lean_box(v_res_1252_);
return v_r_1253_;
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Mon_grevlex(lean_object* v_m_u2081_1254_, lean_object* v_m_u2082_1255_){
_start:
{
lean_object* v___x_1256_; lean_object* v___x_1257_; uint8_t v___x_1258_; 
v___x_1256_ = l_Lean_Grind_CommRing_Mon_degree(v_m_u2081_1254_);
v___x_1257_ = l_Lean_Grind_CommRing_Mon_degree(v_m_u2082_1255_);
v___x_1258_ = lean_nat_dec_lt(v___x_1256_, v___x_1257_);
if (v___x_1258_ == 0)
{
uint8_t v___x_1259_; 
v___x_1259_ = lean_nat_dec_eq(v___x_1256_, v___x_1257_);
lean_dec(v___x_1257_);
lean_dec(v___x_1256_);
if (v___x_1259_ == 0)
{
uint8_t v___x_1260_; 
v___x_1260_ = 2;
return v___x_1260_;
}
else
{
uint8_t v___x_1261_; 
v___x_1261_ = l_Lean_Grind_CommRing_Mon_revlex(v_m_u2081_1254_, v_m_u2082_1255_);
return v___x_1261_;
}
}
else
{
uint8_t v___x_1262_; 
lean_dec(v___x_1257_);
lean_dec(v___x_1256_);
v___x_1262_ = 0;
return v___x_1262_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_grevlex___boxed(lean_object* v_m_u2081_1263_, lean_object* v_m_u2082_1264_){
_start:
{
uint8_t v_res_1265_; lean_object* v_r_1266_; 
v_res_1265_ = l_Lean_Grind_CommRing_Mon_grevlex(v_m_u2081_1263_, v_m_u2082_1264_);
lean_dec(v_m_u2082_1264_);
lean_dec(v_m_u2081_1263_);
v_r_1266_ = lean_box(v_res_1265_);
return v_r_1266_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_ctorIdx___impl(lean_object* v_x_1267_){
_start:
{
lean_object* v___x_1268_; 
v___x_1268_ = lean_obj_tag_nat(v_x_1267_);
return v___x_1268_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_ctorIdx___impl___boxed(lean_object* v_x_1269_){
_start:
{
lean_object* v_res_1270_; 
v_res_1270_ = l_Lean_Grind_CommRing_Poly_ctorIdx___impl(v_x_1269_);
lean_dec_ref(v_x_1269_);
return v_res_1270_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_ctorElim___redArg(lean_object* v_t_1271_, lean_object* v_k_1272_){
_start:
{
if (lean_ptr_tag(v_t_1271_) == 0)
{
lean_object* v_k_1273_; lean_object* v___x_1274_; 
v_k_1273_ = lean_ctor_get(v_t_1271_, 0);
lean_inc(v_k_1273_);
lean_dec_ref_known(v_t_1271_, 1);
v___x_1274_ = lean_apply_1(v_k_1272_, v_k_1273_);
return v___x_1274_;
}
else
{
lean_object* v_k_1275_; lean_object* v_v_1276_; lean_object* v_p_1277_; lean_object* v___x_1278_; 
v_k_1275_ = lean_ctor_get(v_t_1271_, 0);
lean_inc(v_k_1275_);
v_v_1276_ = lean_ctor_get(v_t_1271_, 1);
lean_inc(v_v_1276_);
v_p_1277_ = lean_ctor_get(v_t_1271_, 2);
lean_inc_ref(v_p_1277_);
lean_dec_ref_known(v_t_1271_, 3);
v___x_1278_ = lean_apply_3(v_k_1272_, v_k_1275_, v_v_1276_, v_p_1277_);
return v___x_1278_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_ctorElim(lean_object* v_motive_1279_, lean_object* v_ctorIdx_1280_, lean_object* v_t_1281_, lean_object* v_h_1282_, lean_object* v_k_1283_){
_start:
{
lean_object* v___x_1284_; 
v___x_1284_ = l_Lean_Grind_CommRing_Poly_ctorElim___redArg(v_t_1281_, v_k_1283_);
return v___x_1284_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_ctorElim___boxed(lean_object* v_motive_1285_, lean_object* v_ctorIdx_1286_, lean_object* v_t_1287_, lean_object* v_h_1288_, lean_object* v_k_1289_){
_start:
{
lean_object* v_res_1290_; 
v_res_1290_ = l_Lean_Grind_CommRing_Poly_ctorElim(v_motive_1285_, v_ctorIdx_1286_, v_t_1287_, v_h_1288_, v_k_1289_);
lean_dec(v_ctorIdx_1286_);
return v_res_1290_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_num_elim___redArg(lean_object* v_t_1291_, lean_object* v_num_1292_){
_start:
{
lean_object* v___x_1293_; 
v___x_1293_ = l_Lean_Grind_CommRing_Poly_ctorElim___redArg(v_t_1291_, v_num_1292_);
return v___x_1293_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_num_elim(lean_object* v_motive_1294_, lean_object* v_t_1295_, lean_object* v_h_1296_, lean_object* v_num_1297_){
_start:
{
lean_object* v___x_1298_; 
v___x_1298_ = l_Lean_Grind_CommRing_Poly_ctorElim___redArg(v_t_1295_, v_num_1297_);
return v___x_1298_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_add_elim___redArg(lean_object* v_t_1299_, lean_object* v_add_1300_){
_start:
{
lean_object* v___x_1301_; 
v___x_1301_ = l_Lean_Grind_CommRing_Poly_ctorElim___redArg(v_t_1299_, v_add_1300_);
return v___x_1301_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_add_elim(lean_object* v_motive_1302_, lean_object* v_t_1303_, lean_object* v_h_1304_, lean_object* v_add_1305_){
_start:
{
lean_object* v___x_1306_; 
v___x_1306_ = l_Lean_Grind_CommRing_Poly_ctorElim___redArg(v_t_1303_, v_add_1305_);
return v___x_1306_;
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_instBEqPoly_beq(lean_object* v_x_1307_, lean_object* v_x_1308_){
_start:
{
if (lean_ptr_tag(v_x_1307_) == 0)
{
if (lean_ptr_tag(v_x_1308_) == 0)
{
lean_object* v_k_1309_; lean_object* v_k_1310_; uint8_t v___x_1311_; 
v_k_1309_ = lean_ctor_get(v_x_1307_, 0);
v_k_1310_ = lean_ctor_get(v_x_1308_, 0);
v___x_1311_ = lean_int_dec_eq(v_k_1309_, v_k_1310_);
return v___x_1311_;
}
else
{
uint8_t v___x_1312_; 
v___x_1312_ = 0;
return v___x_1312_;
}
}
else
{
if (lean_ptr_tag(v_x_1308_) == 0)
{
uint8_t v___x_1313_; 
v___x_1313_ = 0;
return v___x_1313_;
}
else
{
lean_object* v_k_1314_; lean_object* v_v_1315_; lean_object* v_p_1316_; lean_object* v_k_1317_; lean_object* v_v_1318_; lean_object* v_p_1319_; uint8_t v___x_1320_; 
v_k_1314_ = lean_ctor_get(v_x_1307_, 0);
v_v_1315_ = lean_ctor_get(v_x_1307_, 1);
v_p_1316_ = lean_ctor_get(v_x_1307_, 2);
v_k_1317_ = lean_ctor_get(v_x_1308_, 0);
v_v_1318_ = lean_ctor_get(v_x_1308_, 1);
v_p_1319_ = lean_ctor_get(v_x_1308_, 2);
v___x_1320_ = lean_int_dec_eq(v_k_1314_, v_k_1317_);
if (v___x_1320_ == 0)
{
return v___x_1320_;
}
else
{
uint8_t v___x_1321_; 
v___x_1321_ = l_Lean_Grind_CommRing_instBEqMon_beq(v_v_1315_, v_v_1318_);
if (v___x_1321_ == 0)
{
return v___x_1321_;
}
else
{
v_x_1307_ = v_p_1316_;
v_x_1308_ = v_p_1319_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instBEqPoly_beq___boxed(lean_object* v_x_1323_, lean_object* v_x_1324_){
_start:
{
uint8_t v_res_1325_; lean_object* v_r_1326_; 
v_res_1325_ = l_Lean_Grind_CommRing_instBEqPoly_beq(v_x_1323_, v_x_1324_);
lean_dec_ref(v_x_1324_);
lean_dec_ref(v_x_1323_);
v_r_1326_ = lean_box(v_res_1325_);
return v_r_1326_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instReprPoly_repr(lean_object* v_x_1341_, lean_object* v_prec_1342_){
_start:
{
lean_object* v___y_1344_; lean_object* v___y_1345_; lean_object* v___y_1346_; 
if (lean_ptr_tag(v_x_1341_) == 0)
{
lean_object* v_k_1352_; lean_object* v___x_1354_; uint8_t v_isShared_1355_; uint8_t v_isSharedCheck_1375_; 
v_k_1352_ = lean_ctor_get(v_x_1341_, 0);
v_isSharedCheck_1375_ = !lean_is_exclusive(v_x_1341_);
if (v_isSharedCheck_1375_ == 0)
{
v___x_1354_ = v_x_1341_;
v_isShared_1355_ = v_isSharedCheck_1375_;
goto v_resetjp_1353_;
}
else
{
lean_inc(v_k_1352_);
lean_dec(v_x_1341_);
v___x_1354_ = lean_box(0);
v_isShared_1355_ = v_isSharedCheck_1375_;
goto v_resetjp_1353_;
}
v_resetjp_1353_:
{
lean_object* v___y_1357_; lean_object* v___x_1371_; uint8_t v___x_1372_; 
v___x_1371_ = lean_unsigned_to_nat(1024u);
v___x_1372_ = lean_nat_dec_le(v___x_1371_, v_prec_1342_);
if (v___x_1372_ == 0)
{
lean_object* v___x_1373_; 
v___x_1373_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__3, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__3_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__3);
v___y_1357_ = v___x_1373_;
goto v___jp_1356_;
}
else
{
lean_object* v___x_1374_; 
v___x_1374_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___y_1357_ = v___x_1374_;
goto v___jp_1356_;
}
v___jp_1356_:
{
lean_object* v___x_1358_; lean_object* v___x_1359_; uint8_t v___x_1360_; 
v___x_1358_ = ((lean_object*)(l_Lean_Grind_CommRing_instReprPoly_repr___closed__2));
v___x_1359_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_1360_ = lean_int_dec_lt(v_k_1352_, v___x_1359_);
if (v___x_1360_ == 0)
{
lean_object* v___x_1361_; lean_object* v___x_1363_; 
v___x_1361_ = l_Int_repr(v_k_1352_);
lean_dec(v_k_1352_);
if (v_isShared_1355_ == 0)
{
lean_ctor_set_tag(v___x_1354_, 3);
lean_ctor_set(v___x_1354_, 0, v___x_1361_);
v___x_1363_ = v___x_1354_;
goto v_reusejp_1362_;
}
else
{
lean_object* v_reuseFailAlloc_1364_; 
v_reuseFailAlloc_1364_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1364_, 0, v___x_1361_);
v___x_1363_ = v_reuseFailAlloc_1364_;
goto v_reusejp_1362_;
}
v_reusejp_1362_:
{
v___y_1344_ = v___x_1358_;
v___y_1345_ = v___y_1357_;
v___y_1346_ = v___x_1363_;
goto v___jp_1343_;
}
}
else
{
lean_object* v___x_1365_; lean_object* v___x_1366_; lean_object* v___x_1368_; 
v___x_1365_ = lean_unsigned_to_nat(1024u);
v___x_1366_ = l_Int_repr(v_k_1352_);
lean_dec(v_k_1352_);
if (v_isShared_1355_ == 0)
{
lean_ctor_set_tag(v___x_1354_, 3);
lean_ctor_set(v___x_1354_, 0, v___x_1366_);
v___x_1368_ = v___x_1354_;
goto v_reusejp_1367_;
}
else
{
lean_object* v_reuseFailAlloc_1370_; 
v_reuseFailAlloc_1370_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1370_, 0, v___x_1366_);
v___x_1368_ = v_reuseFailAlloc_1370_;
goto v_reusejp_1367_;
}
v_reusejp_1367_:
{
lean_object* v___x_1369_; 
v___x_1369_ = l_Repr_addAppParen(v___x_1368_, v___x_1365_);
v___y_1344_ = v___x_1358_;
v___y_1345_ = v___y_1357_;
v___y_1346_ = v___x_1369_;
goto v___jp_1343_;
}
}
}
}
}
else
{
lean_object* v_k_1376_; lean_object* v_v_1377_; lean_object* v_p_1378_; lean_object* v___x_1379_; lean_object* v___y_1381_; lean_object* v___y_1382_; lean_object* v___y_1383_; lean_object* v___y_1384_; lean_object* v___y_1397_; uint8_t v___x_1407_; 
v_k_1376_ = lean_ctor_get(v_x_1341_, 0);
lean_inc(v_k_1376_);
v_v_1377_ = lean_ctor_get(v_x_1341_, 1);
lean_inc(v_v_1377_);
v_p_1378_ = lean_ctor_get(v_x_1341_, 2);
lean_inc_ref(v_p_1378_);
lean_dec_ref_known(v_x_1341_, 3);
v___x_1379_ = lean_unsigned_to_nat(1024u);
v___x_1407_ = lean_nat_dec_le(v___x_1379_, v_prec_1342_);
if (v___x_1407_ == 0)
{
lean_object* v___x_1408_; 
v___x_1408_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__3, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__3_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__3);
v___y_1397_ = v___x_1408_;
goto v___jp_1396_;
}
else
{
lean_object* v___x_1409_; 
v___x_1409_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___y_1397_ = v___x_1409_;
goto v___jp_1396_;
}
v___jp_1380_:
{
lean_object* v___x_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; lean_object* v___x_1388_; lean_object* v___x_1389_; lean_object* v___x_1390_; lean_object* v___x_1391_; lean_object* v___x_1392_; uint8_t v___x_1393_; lean_object* v___x_1394_; lean_object* v___x_1395_; 
lean_inc(v___y_1382_);
v___x_1385_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1385_, 0, v___y_1382_);
lean_ctor_set(v___x_1385_, 1, v___y_1384_);
lean_inc_n(v___y_1381_, 2);
v___x_1386_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1386_, 0, v___x_1385_);
lean_ctor_set(v___x_1386_, 1, v___y_1381_);
v___x_1387_ = l_Lean_Grind_CommRing_instReprMon_repr(v_v_1377_, v___x_1379_);
v___x_1388_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1388_, 0, v___x_1386_);
lean_ctor_set(v___x_1388_, 1, v___x_1387_);
v___x_1389_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1389_, 0, v___x_1388_);
lean_ctor_set(v___x_1389_, 1, v___y_1381_);
v___x_1390_ = l_Lean_Grind_CommRing_instReprPoly_repr(v_p_1378_, v___x_1379_);
v___x_1391_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1391_, 0, v___x_1389_);
lean_ctor_set(v___x_1391_, 1, v___x_1390_);
lean_inc(v___y_1383_);
v___x_1392_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1392_, 0, v___y_1383_);
lean_ctor_set(v___x_1392_, 1, v___x_1391_);
v___x_1393_ = 0;
v___x_1394_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1394_, 0, v___x_1392_);
lean_ctor_set_uint8(v___x_1394_, sizeof(void*)*1, v___x_1393_);
v___x_1395_ = l_Repr_addAppParen(v___x_1394_, v_prec_1342_);
return v___x_1395_;
}
v___jp_1396_:
{
lean_object* v___x_1398_; lean_object* v___x_1399_; lean_object* v___x_1400_; uint8_t v___x_1401_; 
v___x_1398_ = lean_box(1);
v___x_1399_ = ((lean_object*)(l_Lean_Grind_CommRing_instReprPoly_repr___closed__5));
v___x_1400_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_1401_ = lean_int_dec_lt(v_k_1376_, v___x_1400_);
if (v___x_1401_ == 0)
{
lean_object* v___x_1402_; lean_object* v___x_1403_; 
v___x_1402_ = l_Int_repr(v_k_1376_);
lean_dec(v_k_1376_);
v___x_1403_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1403_, 0, v___x_1402_);
v___y_1381_ = v___x_1398_;
v___y_1382_ = v___x_1399_;
v___y_1383_ = v___y_1397_;
v___y_1384_ = v___x_1403_;
goto v___jp_1380_;
}
else
{
lean_object* v___x_1404_; lean_object* v___x_1405_; lean_object* v___x_1406_; 
v___x_1404_ = l_Int_repr(v_k_1376_);
lean_dec(v_k_1376_);
v___x_1405_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1405_, 0, v___x_1404_);
v___x_1406_ = l_Repr_addAppParen(v___x_1405_, v___x_1379_);
v___y_1381_ = v___x_1398_;
v___y_1382_ = v___x_1399_;
v___y_1383_ = v___y_1397_;
v___y_1384_ = v___x_1406_;
goto v___jp_1380_;
}
}
}
v___jp_1343_:
{
lean_object* v___x_1347_; lean_object* v___x_1348_; uint8_t v___x_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; 
lean_inc(v___y_1344_);
v___x_1347_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1347_, 0, v___y_1344_);
lean_ctor_set(v___x_1347_, 1, v___y_1346_);
lean_inc(v___y_1345_);
v___x_1348_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1348_, 0, v___y_1345_);
lean_ctor_set(v___x_1348_, 1, v___x_1347_);
v___x_1349_ = 0;
v___x_1350_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1350_, 0, v___x_1348_);
lean_ctor_set_uint8(v___x_1350_, sizeof(void*)*1, v___x_1349_);
v___x_1351_ = l_Repr_addAppParen(v___x_1350_, v_prec_1342_);
return v___x_1351_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instReprPoly_repr___boxed(lean_object* v_x_1410_, lean_object* v_prec_1411_){
_start:
{
lean_object* v_res_1412_; 
v_res_1412_ = l_Lean_Grind_CommRing_instReprPoly_repr(v_x_1410_, v_prec_1411_);
lean_dec(v_prec_1411_);
return v_res_1412_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0(void){
_start:
{
lean_object* v___x_1415_; lean_object* v___x_1416_; 
v___x_1415_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_1416_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1416_, 0, v___x_1415_);
return v___x_1416_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_instInhabitedPoly_default(void){
_start:
{
lean_object* v___x_1417_; 
v___x_1417_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
return v___x_1417_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_instInhabitedPoly(void){
_start:
{
lean_object* v___x_1418_; 
v___x_1418_ = l_Lean_Grind_CommRing_instInhabitedPoly_default;
return v___x_1418_;
}
}
LEAN_EXPORT uint64_t l_Lean_Grind_CommRing_instHashablePoly_hash(lean_object* v_t_1419_){
_start:
{
if (lean_ptr_tag(v_t_1419_) == 0)
{
lean_object* v_k_1420_; uint64_t v___x_1421_; lean_object* v_intZero_1422_; uint8_t v_isNeg_1423_; 
v_k_1420_ = lean_ctor_get(v_t_1419_, 0);
v___x_1421_ = 0ULL;
v_intZero_1422_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v_isNeg_1423_ = lean_int_dec_lt(v_k_1420_, v_intZero_1422_);
if (v_isNeg_1423_ == 0)
{
lean_object* v_a_1424_; lean_object* v___x_1425_; lean_object* v___x_1426_; uint64_t v___x_1427_; uint64_t v___x_1428_; 
v_a_1424_ = lean_nat_abs(v_k_1420_);
v___x_1425_ = lean_unsigned_to_nat(2u);
v___x_1426_ = lean_nat_mul(v___x_1425_, v_a_1424_);
lean_dec(v_a_1424_);
v___x_1427_ = lean_uint64_of_nat(v___x_1426_);
lean_dec(v___x_1426_);
v___x_1428_ = lean_uint64_mix_hash(v___x_1421_, v___x_1427_);
return v___x_1428_;
}
else
{
lean_object* v_abs_1429_; lean_object* v_one_1430_; lean_object* v_a_1431_; lean_object* v___x_1432_; lean_object* v___x_1433_; lean_object* v___x_1434_; uint64_t v___x_1435_; uint64_t v___x_1436_; 
v_abs_1429_ = lean_nat_abs(v_k_1420_);
v_one_1430_ = lean_unsigned_to_nat(1u);
v_a_1431_ = lean_nat_sub(v_abs_1429_, v_one_1430_);
lean_dec(v_abs_1429_);
v___x_1432_ = lean_unsigned_to_nat(2u);
v___x_1433_ = lean_nat_mul(v___x_1432_, v_a_1431_);
lean_dec(v_a_1431_);
v___x_1434_ = lean_nat_add(v___x_1433_, v_one_1430_);
lean_dec(v___x_1433_);
v___x_1435_ = lean_uint64_of_nat(v___x_1434_);
lean_dec(v___x_1434_);
v___x_1436_ = lean_uint64_mix_hash(v___x_1421_, v___x_1435_);
return v___x_1436_;
}
}
else
{
lean_object* v_k_1437_; lean_object* v_v_1438_; lean_object* v_p_1439_; uint64_t v___x_1440_; uint64_t v___y_1442_; lean_object* v_intZero_1448_; uint8_t v_isNeg_1449_; 
v_k_1437_ = lean_ctor_get(v_t_1419_, 0);
v_v_1438_ = lean_ctor_get(v_t_1419_, 1);
v_p_1439_ = lean_ctor_get(v_t_1419_, 2);
v___x_1440_ = 1ULL;
v_intZero_1448_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v_isNeg_1449_ = lean_int_dec_lt(v_k_1437_, v_intZero_1448_);
if (v_isNeg_1449_ == 0)
{
lean_object* v_a_1450_; lean_object* v___x_1451_; lean_object* v___x_1452_; uint64_t v___x_1453_; 
v_a_1450_ = lean_nat_abs(v_k_1437_);
v___x_1451_ = lean_unsigned_to_nat(2u);
v___x_1452_ = lean_nat_mul(v___x_1451_, v_a_1450_);
lean_dec(v_a_1450_);
v___x_1453_ = lean_uint64_of_nat(v___x_1452_);
lean_dec(v___x_1452_);
v___y_1442_ = v___x_1453_;
goto v___jp_1441_;
}
else
{
lean_object* v_abs_1454_; lean_object* v_one_1455_; lean_object* v_a_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; lean_object* v___x_1459_; uint64_t v___x_1460_; 
v_abs_1454_ = lean_nat_abs(v_k_1437_);
v_one_1455_ = lean_unsigned_to_nat(1u);
v_a_1456_ = lean_nat_sub(v_abs_1454_, v_one_1455_);
lean_dec(v_abs_1454_);
v___x_1457_ = lean_unsigned_to_nat(2u);
v___x_1458_ = lean_nat_mul(v___x_1457_, v_a_1456_);
lean_dec(v_a_1456_);
v___x_1459_ = lean_nat_add(v___x_1458_, v_one_1455_);
lean_dec(v___x_1458_);
v___x_1460_ = lean_uint64_of_nat(v___x_1459_);
lean_dec(v___x_1459_);
v___y_1442_ = v___x_1460_;
goto v___jp_1441_;
}
v___jp_1441_:
{
uint64_t v___x_1443_; uint64_t v___x_1444_; uint64_t v___x_1445_; uint64_t v___x_1446_; uint64_t v___x_1447_; 
v___x_1443_ = lean_uint64_mix_hash(v___x_1440_, v___y_1442_);
v___x_1444_ = l_Lean_Grind_CommRing_instHashableMon_hash(v_v_1438_);
v___x_1445_ = lean_uint64_mix_hash(v___x_1443_, v___x_1444_);
v___x_1446_ = l_Lean_Grind_CommRing_instHashablePoly_hash(v_p_1439_);
v___x_1447_ = lean_uint64_mix_hash(v___x_1445_, v___x_1446_);
return v___x_1447_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instHashablePoly_hash___boxed(lean_object* v_t_1461_){
_start:
{
uint64_t v_res_1462_; lean_object* v_r_1463_; 
v_res_1462_ = l_Lean_Grind_CommRing_instHashablePoly_hash(v_t_1461_);
lean_dec_ref(v_t_1461_);
v_r_1463_ = lean_box_uint64(v_res_1462_);
return v_r_1463_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote___redArg(lean_object* v_inst_1466_, lean_object* v_ctx_1467_, lean_object* v_p_1468_){
_start:
{
lean_object* v_toSemiring_1469_; lean_object* v_intCast_1470_; lean_object* v_toAdd_1471_; lean_object* v___x_1472_; 
v_toSemiring_1469_ = lean_ctor_get(v_inst_1466_, 0);
v_intCast_1470_ = lean_ctor_get(v_inst_1466_, 3);
v_toAdd_1471_ = lean_ctor_get(v_toSemiring_1469_, 0);
lean_inc(v_toAdd_1471_);
lean_inc_ref(v_inst_1466_);
v___x_1472_ = l_Lean_Grind_Ring_toIntModule___redArg(v_inst_1466_);
if (lean_ptr_tag(v_p_1468_) == 0)
{
lean_object* v_k_1473_; lean_object* v___x_1474_; 
lean_inc(v_intCast_1470_);
lean_dec_ref(v___x_1472_);
lean_dec(v_toAdd_1471_);
lean_dec_ref(v_inst_1466_);
v_k_1473_ = lean_ctor_get(v_p_1468_, 0);
lean_inc(v_k_1473_);
lean_dec_ref_known(v_p_1468_, 1);
v___x_1474_ = lean_apply_1(v_intCast_1470_, v_k_1473_);
return v___x_1474_;
}
else
{
lean_object* v_zsmul_1475_; lean_object* v_k_1476_; lean_object* v_v_1477_; lean_object* v_p_1478_; lean_object* v___x_1479_; lean_object* v___x_1480_; lean_object* v___x_1481_; lean_object* v___x_1482_; 
v_zsmul_1475_ = lean_ctor_get(v___x_1472_, 2);
lean_inc(v_zsmul_1475_);
lean_dec_ref(v___x_1472_);
v_k_1476_ = lean_ctor_get(v_p_1468_, 0);
lean_inc(v_k_1476_);
v_v_1477_ = lean_ctor_get(v_p_1468_, 1);
lean_inc(v_v_1477_);
v_p_1478_ = lean_ctor_get(v_p_1468_, 2);
lean_inc_ref(v_p_1478_);
lean_dec_ref_known(v_p_1468_, 3);
lean_inc_ref(v_toSemiring_1469_);
v___x_1479_ = l_Lean_Grind_CommRing_Mon_denote___redArg(v_toSemiring_1469_, v_ctx_1467_, v_v_1477_);
v___x_1480_ = lean_apply_2(v_zsmul_1475_, v_k_1476_, v___x_1479_);
v___x_1481_ = l_Lean_Grind_CommRing_Poly_denote___redArg(v_inst_1466_, v_ctx_1467_, v_p_1478_);
v___x_1482_ = lean_apply_2(v_toAdd_1471_, v___x_1480_, v___x_1481_);
return v___x_1482_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote___redArg___boxed(lean_object* v_inst_1483_, lean_object* v_ctx_1484_, lean_object* v_p_1485_){
_start:
{
lean_object* v_res_1486_; 
v_res_1486_ = l_Lean_Grind_CommRing_Poly_denote___redArg(v_inst_1483_, v_ctx_1484_, v_p_1485_);
lean_dec_ref(v_ctx_1484_);
return v_res_1486_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote(lean_object* v_00_u03b1_1487_, lean_object* v_inst_1488_, lean_object* v_ctx_1489_, lean_object* v_p_1490_){
_start:
{
lean_object* v___x_1491_; 
v___x_1491_ = l_Lean_Grind_CommRing_Poly_denote___redArg(v_inst_1488_, v_ctx_1489_, v_p_1490_);
return v___x_1491_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote___boxed(lean_object* v_00_u03b1_1492_, lean_object* v_inst_1493_, lean_object* v_ctx_1494_, lean_object* v_p_1495_){
_start:
{
lean_object* v_res_1496_; 
v_res_1496_ = l_Lean_Grind_CommRing_Poly_denote(v_00_u03b1_1492_, v_inst_1493_, v_ctx_1494_, v_p_1495_);
lean_dec_ref(v_ctx_1494_);
return v_res_1496_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_denoteTerm___redArg(lean_object* v_inst_1497_, lean_object* v_ctx_1498_, lean_object* v_k_1499_, lean_object* v_m_1500_){
_start:
{
lean_object* v_toSemiring_1501_; lean_object* v___x_1502_; lean_object* v_zsmul_1503_; lean_object* v___x_1504_; lean_object* v___x_1505_; uint8_t v___x_1506_; 
v_toSemiring_1501_ = lean_ctor_get(v_inst_1497_, 0);
lean_inc_ref(v_toSemiring_1501_);
v___x_1502_ = l_Lean_Grind_Ring_toIntModule___redArg(v_inst_1497_);
v_zsmul_1503_ = lean_ctor_get(v___x_1502_, 2);
lean_inc(v_zsmul_1503_);
lean_dec_ref(v___x_1502_);
v___x_1504_ = lean_unsigned_to_nat(1u);
v___x_1505_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___x_1506_ = lean_int_dec_eq(v_k_1499_, v___x_1505_);
if (v___x_1506_ == 0)
{
if (!lean_is_scalar(v_m_1500_))
{
lean_object* v_p_1510_; lean_object* v_m_1511_; lean_object* v_ofNat_1512_; lean_object* v_npow_1513_; lean_object* v_x_1514_; lean_object* v_k_1515_; lean_object* v___x_1516_; uint8_t v___x_1517_; 
v_p_1510_ = lean_ctor_get(v_m_1500_, 0);
lean_inc_ref(v_p_1510_);
v_m_1511_ = lean_ctor_get(v_m_1500_, 1);
lean_inc(v_m_1511_);
lean_dec_ref_known(v_m_1500_, 2);
v_ofNat_1512_ = lean_ctor_get(v_toSemiring_1501_, 3);
v_npow_1513_ = lean_ctor_get(v_toSemiring_1501_, 5);
v_x_1514_ = lean_ctor_get(v_p_1510_, 0);
lean_inc(v_x_1514_);
v_k_1515_ = lean_ctor_get(v_p_1510_, 1);
lean_inc(v_k_1515_);
lean_dec_ref(v_p_1510_);
v___x_1516_ = lean_unsigned_to_nat(0u);
v___x_1517_ = lean_nat_dec_eq(v_k_1515_, v___x_1516_);
if (v___x_1517_ == 0)
{
uint8_t v___x_1518_; 
v___x_1518_ = lean_nat_dec_eq(v_k_1515_, v___x_1504_);
if (v___x_1518_ == 0)
{
lean_object* v___x_1519_; lean_object* v___x_1520_; lean_object* v___x_1521_; lean_object* v___x_1522_; 
v___x_1519_ = l_Lean_RArray_getImpl___redArg(v_ctx_1498_, v_x_1514_);
lean_dec(v_x_1514_);
lean_inc(v_npow_1513_);
v___x_1520_ = lean_apply_2(v_npow_1513_, v___x_1519_, v_k_1515_);
v___x_1521_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1501_, v_ctx_1498_, v_m_1511_, v___x_1520_);
v___x_1522_ = lean_apply_2(v_zsmul_1503_, v_k_1499_, v___x_1521_);
return v___x_1522_;
}
else
{
lean_object* v___x_1523_; lean_object* v___x_1524_; lean_object* v___x_1525_; 
lean_dec(v_k_1515_);
v___x_1523_ = l_Lean_RArray_getImpl___redArg(v_ctx_1498_, v_x_1514_);
lean_dec(v_x_1514_);
v___x_1524_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1501_, v_ctx_1498_, v_m_1511_, v___x_1523_);
v___x_1525_ = lean_apply_2(v_zsmul_1503_, v_k_1499_, v___x_1524_);
return v___x_1525_;
}
}
else
{
lean_object* v___x_1526_; lean_object* v___x_1527_; lean_object* v___x_1528_; 
lean_dec(v_k_1515_);
lean_dec(v_x_1514_);
lean_inc(v_ofNat_1512_);
v___x_1526_ = lean_apply_1(v_ofNat_1512_, v___x_1504_);
v___x_1527_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1501_, v_ctx_1498_, v_m_1511_, v___x_1526_);
v___x_1528_ = lean_apply_2(v_zsmul_1503_, v_k_1499_, v___x_1527_);
return v___x_1528_;
}
}
else
{
lean_object* v_ofNat_1507_; lean_object* v___x_1508_; lean_object* v___x_1509_; 
v_ofNat_1507_ = lean_ctor_get(v_toSemiring_1501_, 3);
lean_inc(v_ofNat_1507_);
lean_dec_ref(v_toSemiring_1501_);
v___x_1508_ = lean_apply_1(v_ofNat_1507_, v___x_1504_);
v___x_1509_ = lean_apply_2(v_zsmul_1503_, v_k_1499_, v___x_1508_);
return v___x_1509_;
}
}
else
{
lean_dec(v_zsmul_1503_);
lean_dec(v_k_1499_);
if (!lean_is_scalar(v_m_1500_))
{
lean_object* v_p_1531_; lean_object* v_m_1532_; lean_object* v_ofNat_1533_; lean_object* v_npow_1534_; lean_object* v_x_1535_; lean_object* v_k_1536_; lean_object* v___x_1537_; uint8_t v___x_1538_; 
v_p_1531_ = lean_ctor_get(v_m_1500_, 0);
lean_inc_ref(v_p_1531_);
v_m_1532_ = lean_ctor_get(v_m_1500_, 1);
lean_inc(v_m_1532_);
lean_dec_ref_known(v_m_1500_, 2);
v_ofNat_1533_ = lean_ctor_get(v_toSemiring_1501_, 3);
v_npow_1534_ = lean_ctor_get(v_toSemiring_1501_, 5);
v_x_1535_ = lean_ctor_get(v_p_1531_, 0);
lean_inc(v_x_1535_);
v_k_1536_ = lean_ctor_get(v_p_1531_, 1);
lean_inc(v_k_1536_);
lean_dec_ref(v_p_1531_);
v___x_1537_ = lean_unsigned_to_nat(0u);
v___x_1538_ = lean_nat_dec_eq(v_k_1536_, v___x_1537_);
if (v___x_1538_ == 0)
{
uint8_t v___x_1539_; 
v___x_1539_ = lean_nat_dec_eq(v_k_1536_, v___x_1504_);
if (v___x_1539_ == 0)
{
lean_object* v___x_1540_; lean_object* v___x_1541_; lean_object* v___x_1542_; 
v___x_1540_ = l_Lean_RArray_getImpl___redArg(v_ctx_1498_, v_x_1535_);
lean_dec(v_x_1535_);
lean_inc(v_npow_1534_);
v___x_1541_ = lean_apply_2(v_npow_1534_, v___x_1540_, v_k_1536_);
v___x_1542_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1501_, v_ctx_1498_, v_m_1532_, v___x_1541_);
return v___x_1542_;
}
else
{
lean_object* v___x_1543_; lean_object* v___x_1544_; 
lean_dec(v_k_1536_);
v___x_1543_ = l_Lean_RArray_getImpl___redArg(v_ctx_1498_, v_x_1535_);
lean_dec(v_x_1535_);
v___x_1544_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1501_, v_ctx_1498_, v_m_1532_, v___x_1543_);
return v___x_1544_;
}
}
else
{
lean_object* v___x_1545_; lean_object* v___x_1546_; 
lean_dec(v_k_1536_);
lean_dec(v_x_1535_);
lean_inc(v_ofNat_1533_);
v___x_1545_ = lean_apply_1(v_ofNat_1533_, v___x_1504_);
v___x_1546_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1501_, v_ctx_1498_, v_m_1532_, v___x_1545_);
return v___x_1546_;
}
}
else
{
lean_object* v_ofNat_1529_; lean_object* v___x_1530_; 
v_ofNat_1529_ = lean_ctor_get(v_toSemiring_1501_, 3);
lean_inc(v_ofNat_1529_);
lean_dec_ref(v_toSemiring_1501_);
v___x_1530_ = lean_apply_1(v_ofNat_1529_, v___x_1504_);
return v___x_1530_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_denoteTerm___redArg___boxed(lean_object* v_inst_1547_, lean_object* v_ctx_1548_, lean_object* v_k_1549_, lean_object* v_m_1550_){
_start:
{
lean_object* v_res_1551_; 
v_res_1551_ = l_Lean_Grind_CommRing_denoteTerm___redArg(v_inst_1547_, v_ctx_1548_, v_k_1549_, v_m_1550_);
lean_dec_ref(v_ctx_1548_);
return v_res_1551_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_denoteTerm(lean_object* v_00_u03b1_1552_, lean_object* v_inst_1553_, lean_object* v_ctx_1554_, lean_object* v_k_1555_, lean_object* v_m_1556_){
_start:
{
lean_object* v_toSemiring_1557_; lean_object* v___x_1558_; lean_object* v_zsmul_1559_; lean_object* v___x_1560_; lean_object* v___x_1561_; uint8_t v___x_1562_; 
v_toSemiring_1557_ = lean_ctor_get(v_inst_1553_, 0);
lean_inc_ref(v_toSemiring_1557_);
v___x_1558_ = l_Lean_Grind_Ring_toIntModule___redArg(v_inst_1553_);
v_zsmul_1559_ = lean_ctor_get(v___x_1558_, 2);
lean_inc(v_zsmul_1559_);
lean_dec_ref(v___x_1558_);
v___x_1560_ = lean_unsigned_to_nat(1u);
v___x_1561_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___x_1562_ = lean_int_dec_eq(v_k_1555_, v___x_1561_);
if (v___x_1562_ == 0)
{
if (!lean_is_scalar(v_m_1556_))
{
lean_object* v_p_1566_; lean_object* v_m_1567_; lean_object* v_ofNat_1568_; lean_object* v_npow_1569_; lean_object* v_x_1570_; lean_object* v_k_1571_; lean_object* v___x_1572_; uint8_t v___x_1573_; 
v_p_1566_ = lean_ctor_get(v_m_1556_, 0);
lean_inc_ref(v_p_1566_);
v_m_1567_ = lean_ctor_get(v_m_1556_, 1);
lean_inc(v_m_1567_);
lean_dec_ref_known(v_m_1556_, 2);
v_ofNat_1568_ = lean_ctor_get(v_toSemiring_1557_, 3);
v_npow_1569_ = lean_ctor_get(v_toSemiring_1557_, 5);
v_x_1570_ = lean_ctor_get(v_p_1566_, 0);
lean_inc(v_x_1570_);
v_k_1571_ = lean_ctor_get(v_p_1566_, 1);
lean_inc(v_k_1571_);
lean_dec_ref(v_p_1566_);
v___x_1572_ = lean_unsigned_to_nat(0u);
v___x_1573_ = lean_nat_dec_eq(v_k_1571_, v___x_1572_);
if (v___x_1573_ == 0)
{
uint8_t v___x_1574_; 
v___x_1574_ = lean_nat_dec_eq(v_k_1571_, v___x_1560_);
if (v___x_1574_ == 0)
{
lean_object* v___x_1575_; lean_object* v___x_1576_; lean_object* v___x_1577_; lean_object* v___x_1578_; 
v___x_1575_ = l_Lean_RArray_getImpl___redArg(v_ctx_1554_, v_x_1570_);
lean_dec(v_x_1570_);
lean_inc(v_npow_1569_);
v___x_1576_ = lean_apply_2(v_npow_1569_, v___x_1575_, v_k_1571_);
v___x_1577_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1557_, v_ctx_1554_, v_m_1567_, v___x_1576_);
v___x_1578_ = lean_apply_2(v_zsmul_1559_, v_k_1555_, v___x_1577_);
return v___x_1578_;
}
else
{
lean_object* v___x_1579_; lean_object* v___x_1580_; lean_object* v___x_1581_; 
lean_dec(v_k_1571_);
v___x_1579_ = l_Lean_RArray_getImpl___redArg(v_ctx_1554_, v_x_1570_);
lean_dec(v_x_1570_);
v___x_1580_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1557_, v_ctx_1554_, v_m_1567_, v___x_1579_);
v___x_1581_ = lean_apply_2(v_zsmul_1559_, v_k_1555_, v___x_1580_);
return v___x_1581_;
}
}
else
{
lean_object* v___x_1582_; lean_object* v___x_1583_; lean_object* v___x_1584_; 
lean_dec(v_k_1571_);
lean_dec(v_x_1570_);
lean_inc(v_ofNat_1568_);
v___x_1582_ = lean_apply_1(v_ofNat_1568_, v___x_1560_);
v___x_1583_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1557_, v_ctx_1554_, v_m_1567_, v___x_1582_);
v___x_1584_ = lean_apply_2(v_zsmul_1559_, v_k_1555_, v___x_1583_);
return v___x_1584_;
}
}
else
{
lean_object* v_ofNat_1563_; lean_object* v___x_1564_; lean_object* v___x_1565_; 
v_ofNat_1563_ = lean_ctor_get(v_toSemiring_1557_, 3);
lean_inc(v_ofNat_1563_);
lean_dec_ref(v_toSemiring_1557_);
v___x_1564_ = lean_apply_1(v_ofNat_1563_, v___x_1560_);
v___x_1565_ = lean_apply_2(v_zsmul_1559_, v_k_1555_, v___x_1564_);
return v___x_1565_;
}
}
else
{
lean_dec(v_zsmul_1559_);
lean_dec(v_k_1555_);
if (!lean_is_scalar(v_m_1556_))
{
lean_object* v_p_1587_; lean_object* v_m_1588_; lean_object* v_ofNat_1589_; lean_object* v_npow_1590_; lean_object* v_x_1591_; lean_object* v_k_1592_; lean_object* v___x_1593_; uint8_t v___x_1594_; 
v_p_1587_ = lean_ctor_get(v_m_1556_, 0);
lean_inc_ref(v_p_1587_);
v_m_1588_ = lean_ctor_get(v_m_1556_, 1);
lean_inc(v_m_1588_);
lean_dec_ref_known(v_m_1556_, 2);
v_ofNat_1589_ = lean_ctor_get(v_toSemiring_1557_, 3);
v_npow_1590_ = lean_ctor_get(v_toSemiring_1557_, 5);
v_x_1591_ = lean_ctor_get(v_p_1587_, 0);
lean_inc(v_x_1591_);
v_k_1592_ = lean_ctor_get(v_p_1587_, 1);
lean_inc(v_k_1592_);
lean_dec_ref(v_p_1587_);
v___x_1593_ = lean_unsigned_to_nat(0u);
v___x_1594_ = lean_nat_dec_eq(v_k_1592_, v___x_1593_);
if (v___x_1594_ == 0)
{
uint8_t v___x_1595_; 
v___x_1595_ = lean_nat_dec_eq(v_k_1592_, v___x_1560_);
if (v___x_1595_ == 0)
{
lean_object* v___x_1596_; lean_object* v___x_1597_; lean_object* v___x_1598_; 
v___x_1596_ = l_Lean_RArray_getImpl___redArg(v_ctx_1554_, v_x_1591_);
lean_dec(v_x_1591_);
lean_inc(v_npow_1590_);
v___x_1597_ = lean_apply_2(v_npow_1590_, v___x_1596_, v_k_1592_);
v___x_1598_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1557_, v_ctx_1554_, v_m_1588_, v___x_1597_);
return v___x_1598_;
}
else
{
lean_object* v___x_1599_; lean_object* v___x_1600_; 
lean_dec(v_k_1592_);
v___x_1599_ = l_Lean_RArray_getImpl___redArg(v_ctx_1554_, v_x_1591_);
lean_dec(v_x_1591_);
v___x_1600_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1557_, v_ctx_1554_, v_m_1588_, v___x_1599_);
return v___x_1600_;
}
}
else
{
lean_object* v___x_1601_; lean_object* v___x_1602_; 
lean_dec(v_k_1592_);
lean_dec(v_x_1591_);
lean_inc(v_ofNat_1589_);
v___x_1601_ = lean_apply_1(v_ofNat_1589_, v___x_1560_);
v___x_1602_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1557_, v_ctx_1554_, v_m_1588_, v___x_1601_);
return v___x_1602_;
}
}
else
{
lean_object* v_ofNat_1585_; lean_object* v___x_1586_; 
v_ofNat_1585_ = lean_ctor_get(v_toSemiring_1557_, 3);
lean_inc(v_ofNat_1585_);
lean_dec_ref(v_toSemiring_1557_);
v___x_1586_ = lean_apply_1(v_ofNat_1585_, v___x_1560_);
return v___x_1586_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_denoteTerm___boxed(lean_object* v_00_u03b1_1603_, lean_object* v_inst_1604_, lean_object* v_ctx_1605_, lean_object* v_k_1606_, lean_object* v_m_1607_){
_start:
{
lean_object* v_res_1608_; 
v_res_1608_ = l_Lean_Grind_CommRing_denoteTerm(v_00_u03b1_1603_, v_inst_1604_, v_ctx_1605_, v_k_1606_, v_m_1607_);
lean_dec_ref(v_ctx_1605_);
return v_res_1608_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(lean_object* v_inst_1609_, lean_object* v_ctx_1610_, lean_object* v_p_1611_, lean_object* v_acc_1612_){
_start:
{
if (lean_ptr_tag(v_p_1611_) == 0)
{
lean_object* v_toSemiring_1613_; lean_object* v_intCast_1614_; lean_object* v_toAdd_1615_; lean_object* v_k_1616_; lean_object* v___x_1617_; uint8_t v___x_1618_; 
v_toSemiring_1613_ = lean_ctor_get(v_inst_1609_, 0);
lean_inc_ref(v_toSemiring_1613_);
v_intCast_1614_ = lean_ctor_get(v_inst_1609_, 3);
lean_inc(v_intCast_1614_);
lean_dec_ref(v_inst_1609_);
v_toAdd_1615_ = lean_ctor_get(v_toSemiring_1613_, 0);
lean_inc(v_toAdd_1615_);
lean_dec_ref(v_toSemiring_1613_);
v_k_1616_ = lean_ctor_get(v_p_1611_, 0);
lean_inc(v_k_1616_);
lean_dec_ref_known(v_p_1611_, 1);
v___x_1617_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_1618_ = lean_int_dec_eq(v_k_1616_, v___x_1617_);
if (v___x_1618_ == 0)
{
lean_object* v___x_1619_; lean_object* v___x_1620_; 
v___x_1619_ = lean_apply_1(v_intCast_1614_, v_k_1616_);
v___x_1620_ = lean_apply_2(v_toAdd_1615_, v_acc_1612_, v___x_1619_);
return v___x_1620_;
}
else
{
lean_dec(v_k_1616_);
lean_dec(v_toAdd_1615_);
lean_dec(v_intCast_1614_);
return v_acc_1612_;
}
}
else
{
lean_object* v_toSemiring_1621_; lean_object* v_toAdd_1622_; lean_object* v_ofNat_1623_; lean_object* v_npow_1624_; lean_object* v_k_1625_; lean_object* v_v_1626_; lean_object* v_p_1627_; lean_object* v___y_1629_; lean_object* v___x_1632_; lean_object* v_zsmul_1633_; lean_object* v___x_1634_; lean_object* v___x_1635_; uint8_t v___x_1636_; 
v_toSemiring_1621_ = lean_ctor_get(v_inst_1609_, 0);
v_toAdd_1622_ = lean_ctor_get(v_toSemiring_1621_, 0);
v_ofNat_1623_ = lean_ctor_get(v_toSemiring_1621_, 3);
v_npow_1624_ = lean_ctor_get(v_toSemiring_1621_, 5);
v_k_1625_ = lean_ctor_get(v_p_1611_, 0);
lean_inc(v_k_1625_);
v_v_1626_ = lean_ctor_get(v_p_1611_, 1);
lean_inc(v_v_1626_);
v_p_1627_ = lean_ctor_get(v_p_1611_, 2);
lean_inc_ref(v_p_1627_);
lean_dec_ref_known(v_p_1611_, 3);
lean_inc_ref(v_inst_1609_);
v___x_1632_ = l_Lean_Grind_Ring_toIntModule___redArg(v_inst_1609_);
v_zsmul_1633_ = lean_ctor_get(v___x_1632_, 2);
lean_inc(v_zsmul_1633_);
lean_dec_ref(v___x_1632_);
v___x_1634_ = lean_unsigned_to_nat(1u);
v___x_1635_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___x_1636_ = lean_int_dec_eq(v_k_1625_, v___x_1635_);
if (v___x_1636_ == 0)
{
if (!lean_is_scalar(v_v_1626_))
{
lean_object* v_p_1639_; lean_object* v_m_1640_; lean_object* v_x_1641_; lean_object* v_k_1642_; lean_object* v___x_1643_; uint8_t v___x_1644_; 
v_p_1639_ = lean_ctor_get(v_v_1626_, 0);
lean_inc_ref(v_p_1639_);
v_m_1640_ = lean_ctor_get(v_v_1626_, 1);
lean_inc(v_m_1640_);
lean_dec_ref_known(v_v_1626_, 2);
v_x_1641_ = lean_ctor_get(v_p_1639_, 0);
lean_inc(v_x_1641_);
v_k_1642_ = lean_ctor_get(v_p_1639_, 1);
lean_inc(v_k_1642_);
lean_dec_ref(v_p_1639_);
v___x_1643_ = lean_unsigned_to_nat(0u);
v___x_1644_ = lean_nat_dec_eq(v_k_1642_, v___x_1643_);
if (v___x_1644_ == 0)
{
uint8_t v___x_1645_; 
v___x_1645_ = lean_nat_dec_eq(v_k_1642_, v___x_1634_);
if (v___x_1645_ == 0)
{
lean_object* v___x_1646_; lean_object* v___x_1647_; lean_object* v___x_1648_; lean_object* v___x_1649_; 
v___x_1646_ = l_Lean_RArray_getImpl___redArg(v_ctx_1610_, v_x_1641_);
lean_dec(v_x_1641_);
lean_inc(v_npow_1624_);
v___x_1647_ = lean_apply_2(v_npow_1624_, v___x_1646_, v_k_1642_);
lean_inc_ref(v_toSemiring_1621_);
v___x_1648_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1621_, v_ctx_1610_, v_m_1640_, v___x_1647_);
v___x_1649_ = lean_apply_2(v_zsmul_1633_, v_k_1625_, v___x_1648_);
v___y_1629_ = v___x_1649_;
goto v___jp_1628_;
}
else
{
lean_object* v___x_1650_; lean_object* v___x_1651_; lean_object* v___x_1652_; 
lean_dec(v_k_1642_);
v___x_1650_ = l_Lean_RArray_getImpl___redArg(v_ctx_1610_, v_x_1641_);
lean_dec(v_x_1641_);
lean_inc_ref(v_toSemiring_1621_);
v___x_1651_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1621_, v_ctx_1610_, v_m_1640_, v___x_1650_);
v___x_1652_ = lean_apply_2(v_zsmul_1633_, v_k_1625_, v___x_1651_);
v___y_1629_ = v___x_1652_;
goto v___jp_1628_;
}
}
else
{
lean_object* v___x_1653_; lean_object* v___x_1654_; lean_object* v___x_1655_; 
lean_dec(v_k_1642_);
lean_dec(v_x_1641_);
lean_inc(v_ofNat_1623_);
v___x_1653_ = lean_apply_1(v_ofNat_1623_, v___x_1634_);
lean_inc_ref(v_toSemiring_1621_);
v___x_1654_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1621_, v_ctx_1610_, v_m_1640_, v___x_1653_);
v___x_1655_ = lean_apply_2(v_zsmul_1633_, v_k_1625_, v___x_1654_);
v___y_1629_ = v___x_1655_;
goto v___jp_1628_;
}
}
else
{
lean_object* v___x_1637_; lean_object* v___x_1638_; 
lean_inc(v_ofNat_1623_);
v___x_1637_ = lean_apply_1(v_ofNat_1623_, v___x_1634_);
v___x_1638_ = lean_apply_2(v_zsmul_1633_, v_k_1625_, v___x_1637_);
v___y_1629_ = v___x_1638_;
goto v___jp_1628_;
}
}
else
{
lean_dec(v_zsmul_1633_);
lean_dec(v_k_1625_);
if (!lean_is_scalar(v_v_1626_))
{
lean_object* v_p_1657_; lean_object* v_m_1658_; lean_object* v_x_1659_; lean_object* v_k_1660_; lean_object* v___x_1661_; uint8_t v___x_1662_; 
v_p_1657_ = lean_ctor_get(v_v_1626_, 0);
lean_inc_ref(v_p_1657_);
v_m_1658_ = lean_ctor_get(v_v_1626_, 1);
lean_inc(v_m_1658_);
lean_dec_ref_known(v_v_1626_, 2);
v_x_1659_ = lean_ctor_get(v_p_1657_, 0);
lean_inc(v_x_1659_);
v_k_1660_ = lean_ctor_get(v_p_1657_, 1);
lean_inc(v_k_1660_);
lean_dec_ref(v_p_1657_);
v___x_1661_ = lean_unsigned_to_nat(0u);
v___x_1662_ = lean_nat_dec_eq(v_k_1660_, v___x_1661_);
if (v___x_1662_ == 0)
{
uint8_t v___x_1663_; 
v___x_1663_ = lean_nat_dec_eq(v_k_1660_, v___x_1634_);
if (v___x_1663_ == 0)
{
lean_object* v___x_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; 
v___x_1664_ = l_Lean_RArray_getImpl___redArg(v_ctx_1610_, v_x_1659_);
lean_dec(v_x_1659_);
lean_inc(v_npow_1624_);
v___x_1665_ = lean_apply_2(v_npow_1624_, v___x_1664_, v_k_1660_);
lean_inc_ref(v_toSemiring_1621_);
v___x_1666_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1621_, v_ctx_1610_, v_m_1658_, v___x_1665_);
v___y_1629_ = v___x_1666_;
goto v___jp_1628_;
}
else
{
lean_object* v___x_1667_; lean_object* v___x_1668_; 
lean_dec(v_k_1660_);
v___x_1667_ = l_Lean_RArray_getImpl___redArg(v_ctx_1610_, v_x_1659_);
lean_dec(v_x_1659_);
lean_inc_ref(v_toSemiring_1621_);
v___x_1668_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1621_, v_ctx_1610_, v_m_1658_, v___x_1667_);
v___y_1629_ = v___x_1668_;
goto v___jp_1628_;
}
}
else
{
lean_object* v___x_1669_; lean_object* v___x_1670_; 
lean_dec(v_k_1660_);
lean_dec(v_x_1659_);
lean_inc(v_ofNat_1623_);
v___x_1669_ = lean_apply_1(v_ofNat_1623_, v___x_1634_);
lean_inc_ref(v_toSemiring_1621_);
v___x_1670_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1621_, v_ctx_1610_, v_m_1658_, v___x_1669_);
v___y_1629_ = v___x_1670_;
goto v___jp_1628_;
}
}
else
{
lean_object* v___x_1656_; 
lean_inc(v_ofNat_1623_);
v___x_1656_ = lean_apply_1(v_ofNat_1623_, v___x_1634_);
v___y_1629_ = v___x_1656_;
goto v___jp_1628_;
}
}
v___jp_1628_:
{
lean_object* v___x_1630_; 
lean_inc(v_toAdd_1622_);
v___x_1630_ = lean_apply_2(v_toAdd_1622_, v_acc_1612_, v___y_1629_);
v_p_1611_ = v_p_1627_;
v_acc_1612_ = v___x_1630_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg___boxed(lean_object* v_inst_1671_, lean_object* v_ctx_1672_, lean_object* v_p_1673_, lean_object* v_acc_1674_){
_start:
{
lean_object* v_res_1675_; 
v_res_1675_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1671_, v_ctx_1672_, v_p_1673_, v_acc_1674_);
lean_dec_ref(v_ctx_1672_);
return v_res_1675_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote_x27_go(lean_object* v_00_u03b1_1676_, lean_object* v_inst_1677_, lean_object* v_ctx_1678_, lean_object* v_p_1679_, lean_object* v_acc_1680_){
_start:
{
lean_object* v___x_1681_; 
v___x_1681_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1677_, v_ctx_1678_, v_p_1679_, v_acc_1680_);
return v___x_1681_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote_x27_go___boxed(lean_object* v_00_u03b1_1682_, lean_object* v_inst_1683_, lean_object* v_ctx_1684_, lean_object* v_p_1685_, lean_object* v_acc_1686_){
_start:
{
lean_object* v_res_1687_; 
v_res_1687_ = l_Lean_Grind_CommRing_Poly_denote_x27_go(v_00_u03b1_1682_, v_inst_1683_, v_ctx_1684_, v_p_1685_, v_acc_1686_);
lean_dec_ref(v_ctx_1684_);
return v_res_1687_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote_x27___redArg(lean_object* v_inst_1688_, lean_object* v_ctx_1689_, lean_object* v_p_1690_){
_start:
{
if (lean_ptr_tag(v_p_1690_) == 0)
{
lean_object* v_intCast_1691_; lean_object* v_k_1692_; lean_object* v___x_1693_; 
v_intCast_1691_ = lean_ctor_get(v_inst_1688_, 3);
lean_inc(v_intCast_1691_);
lean_dec_ref(v_inst_1688_);
v_k_1692_ = lean_ctor_get(v_p_1690_, 0);
lean_inc(v_k_1692_);
lean_dec_ref_known(v_p_1690_, 1);
v___x_1693_ = lean_apply_1(v_intCast_1691_, v_k_1692_);
return v___x_1693_;
}
else
{
lean_object* v_toSemiring_1694_; lean_object* v_k_1695_; lean_object* v_v_1696_; lean_object* v_p_1697_; lean_object* v___x_1698_; lean_object* v_zsmul_1699_; lean_object* v___x_1700_; lean_object* v___x_1701_; uint8_t v___x_1702_; 
v_toSemiring_1694_ = lean_ctor_get(v_inst_1688_, 0);
v_k_1695_ = lean_ctor_get(v_p_1690_, 0);
lean_inc(v_k_1695_);
v_v_1696_ = lean_ctor_get(v_p_1690_, 1);
lean_inc(v_v_1696_);
v_p_1697_ = lean_ctor_get(v_p_1690_, 2);
lean_inc_ref(v_p_1697_);
lean_dec_ref_known(v_p_1690_, 3);
lean_inc_ref(v_inst_1688_);
v___x_1698_ = l_Lean_Grind_Ring_toIntModule___redArg(v_inst_1688_);
v_zsmul_1699_ = lean_ctor_get(v___x_1698_, 2);
lean_inc(v_zsmul_1699_);
lean_dec_ref(v___x_1698_);
v___x_1700_ = lean_unsigned_to_nat(1u);
v___x_1701_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___x_1702_ = lean_int_dec_eq(v_k_1695_, v___x_1701_);
if (v___x_1702_ == 0)
{
if (!lean_is_scalar(v_v_1696_))
{
lean_object* v_p_1707_; lean_object* v_m_1708_; lean_object* v_ofNat_1709_; lean_object* v_npow_1710_; lean_object* v_x_1711_; lean_object* v_k_1712_; lean_object* v___x_1713_; uint8_t v___x_1714_; 
v_p_1707_ = lean_ctor_get(v_v_1696_, 0);
lean_inc_ref(v_p_1707_);
v_m_1708_ = lean_ctor_get(v_v_1696_, 1);
lean_inc(v_m_1708_);
lean_dec_ref_known(v_v_1696_, 2);
v_ofNat_1709_ = lean_ctor_get(v_toSemiring_1694_, 3);
v_npow_1710_ = lean_ctor_get(v_toSemiring_1694_, 5);
v_x_1711_ = lean_ctor_get(v_p_1707_, 0);
lean_inc(v_x_1711_);
v_k_1712_ = lean_ctor_get(v_p_1707_, 1);
lean_inc(v_k_1712_);
lean_dec_ref(v_p_1707_);
v___x_1713_ = lean_unsigned_to_nat(0u);
v___x_1714_ = lean_nat_dec_eq(v_k_1712_, v___x_1713_);
if (v___x_1714_ == 0)
{
uint8_t v___x_1715_; 
v___x_1715_ = lean_nat_dec_eq(v_k_1712_, v___x_1700_);
if (v___x_1715_ == 0)
{
lean_object* v___x_1716_; lean_object* v___x_1717_; lean_object* v___x_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; 
v___x_1716_ = l_Lean_RArray_getImpl___redArg(v_ctx_1689_, v_x_1711_);
lean_dec(v_x_1711_);
lean_inc(v_npow_1710_);
v___x_1717_ = lean_apply_2(v_npow_1710_, v___x_1716_, v_k_1712_);
lean_inc_ref(v_toSemiring_1694_);
v___x_1718_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1694_, v_ctx_1689_, v_m_1708_, v___x_1717_);
v___x_1719_ = lean_apply_2(v_zsmul_1699_, v_k_1695_, v___x_1718_);
v___x_1720_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1688_, v_ctx_1689_, v_p_1697_, v___x_1719_);
return v___x_1720_;
}
else
{
lean_object* v___x_1721_; lean_object* v___x_1722_; lean_object* v___x_1723_; lean_object* v___x_1724_; 
lean_dec(v_k_1712_);
v___x_1721_ = l_Lean_RArray_getImpl___redArg(v_ctx_1689_, v_x_1711_);
lean_dec(v_x_1711_);
lean_inc_ref(v_toSemiring_1694_);
v___x_1722_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1694_, v_ctx_1689_, v_m_1708_, v___x_1721_);
v___x_1723_ = lean_apply_2(v_zsmul_1699_, v_k_1695_, v___x_1722_);
v___x_1724_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1688_, v_ctx_1689_, v_p_1697_, v___x_1723_);
return v___x_1724_;
}
}
else
{
lean_object* v___x_1725_; lean_object* v___x_1726_; lean_object* v___x_1727_; lean_object* v___x_1728_; 
lean_dec(v_k_1712_);
lean_dec(v_x_1711_);
lean_inc(v_ofNat_1709_);
v___x_1725_ = lean_apply_1(v_ofNat_1709_, v___x_1700_);
lean_inc_ref(v_toSemiring_1694_);
v___x_1726_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1694_, v_ctx_1689_, v_m_1708_, v___x_1725_);
v___x_1727_ = lean_apply_2(v_zsmul_1699_, v_k_1695_, v___x_1726_);
v___x_1728_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1688_, v_ctx_1689_, v_p_1697_, v___x_1727_);
return v___x_1728_;
}
}
else
{
lean_object* v_ofNat_1703_; lean_object* v___x_1704_; lean_object* v___x_1705_; lean_object* v___x_1706_; 
v_ofNat_1703_ = lean_ctor_get(v_toSemiring_1694_, 3);
lean_inc(v_ofNat_1703_);
v___x_1704_ = lean_apply_1(v_ofNat_1703_, v___x_1700_);
v___x_1705_ = lean_apply_2(v_zsmul_1699_, v_k_1695_, v___x_1704_);
v___x_1706_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1688_, v_ctx_1689_, v_p_1697_, v___x_1705_);
return v___x_1706_;
}
}
else
{
lean_dec(v_zsmul_1699_);
lean_dec(v_k_1695_);
if (!lean_is_scalar(v_v_1696_))
{
lean_object* v_p_1732_; lean_object* v_m_1733_; lean_object* v_ofNat_1734_; lean_object* v_npow_1735_; lean_object* v_x_1736_; lean_object* v_k_1737_; lean_object* v___x_1738_; uint8_t v___x_1739_; 
v_p_1732_ = lean_ctor_get(v_v_1696_, 0);
lean_inc_ref(v_p_1732_);
v_m_1733_ = lean_ctor_get(v_v_1696_, 1);
lean_inc(v_m_1733_);
lean_dec_ref_known(v_v_1696_, 2);
v_ofNat_1734_ = lean_ctor_get(v_toSemiring_1694_, 3);
v_npow_1735_ = lean_ctor_get(v_toSemiring_1694_, 5);
v_x_1736_ = lean_ctor_get(v_p_1732_, 0);
lean_inc(v_x_1736_);
v_k_1737_ = lean_ctor_get(v_p_1732_, 1);
lean_inc(v_k_1737_);
lean_dec_ref(v_p_1732_);
v___x_1738_ = lean_unsigned_to_nat(0u);
v___x_1739_ = lean_nat_dec_eq(v_k_1737_, v___x_1738_);
if (v___x_1739_ == 0)
{
uint8_t v___x_1740_; 
v___x_1740_ = lean_nat_dec_eq(v_k_1737_, v___x_1700_);
if (v___x_1740_ == 0)
{
lean_object* v___x_1741_; lean_object* v___x_1742_; lean_object* v___x_1743_; lean_object* v___x_1744_; 
v___x_1741_ = l_Lean_RArray_getImpl___redArg(v_ctx_1689_, v_x_1736_);
lean_dec(v_x_1736_);
lean_inc(v_npow_1735_);
v___x_1742_ = lean_apply_2(v_npow_1735_, v___x_1741_, v_k_1737_);
lean_inc_ref(v_toSemiring_1694_);
v___x_1743_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1694_, v_ctx_1689_, v_m_1733_, v___x_1742_);
v___x_1744_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1688_, v_ctx_1689_, v_p_1697_, v___x_1743_);
return v___x_1744_;
}
else
{
lean_object* v___x_1745_; lean_object* v___x_1746_; lean_object* v___x_1747_; 
lean_dec(v_k_1737_);
v___x_1745_ = l_Lean_RArray_getImpl___redArg(v_ctx_1689_, v_x_1736_);
lean_dec(v_x_1736_);
lean_inc_ref(v_toSemiring_1694_);
v___x_1746_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1694_, v_ctx_1689_, v_m_1733_, v___x_1745_);
v___x_1747_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1688_, v_ctx_1689_, v_p_1697_, v___x_1746_);
return v___x_1747_;
}
}
else
{
lean_object* v___x_1748_; lean_object* v___x_1749_; lean_object* v___x_1750_; 
lean_dec(v_k_1737_);
lean_dec(v_x_1736_);
lean_inc(v_ofNat_1734_);
v___x_1748_ = lean_apply_1(v_ofNat_1734_, v___x_1700_);
lean_inc_ref(v_toSemiring_1694_);
v___x_1749_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1694_, v_ctx_1689_, v_m_1733_, v___x_1748_);
v___x_1750_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1688_, v_ctx_1689_, v_p_1697_, v___x_1749_);
return v___x_1750_;
}
}
else
{
lean_object* v_ofNat_1729_; lean_object* v___x_1730_; lean_object* v___x_1731_; 
v_ofNat_1729_ = lean_ctor_get(v_toSemiring_1694_, 3);
lean_inc(v_ofNat_1729_);
v___x_1730_ = lean_apply_1(v_ofNat_1729_, v___x_1700_);
v___x_1731_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1688_, v_ctx_1689_, v_p_1697_, v___x_1730_);
return v___x_1731_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote_x27___redArg___boxed(lean_object* v_inst_1751_, lean_object* v_ctx_1752_, lean_object* v_p_1753_){
_start:
{
lean_object* v_res_1754_; 
v_res_1754_ = l_Lean_Grind_CommRing_Poly_denote_x27___redArg(v_inst_1751_, v_ctx_1752_, v_p_1753_);
lean_dec_ref(v_ctx_1752_);
return v_res_1754_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote_x27(lean_object* v_00_u03b1_1755_, lean_object* v_inst_1756_, lean_object* v_ctx_1757_, lean_object* v_p_1758_){
_start:
{
if (lean_ptr_tag(v_p_1758_) == 0)
{
lean_object* v_intCast_1759_; lean_object* v_k_1760_; lean_object* v___x_1761_; 
v_intCast_1759_ = lean_ctor_get(v_inst_1756_, 3);
lean_inc(v_intCast_1759_);
lean_dec_ref(v_inst_1756_);
v_k_1760_ = lean_ctor_get(v_p_1758_, 0);
lean_inc(v_k_1760_);
lean_dec_ref_known(v_p_1758_, 1);
v___x_1761_ = lean_apply_1(v_intCast_1759_, v_k_1760_);
return v___x_1761_;
}
else
{
lean_object* v_toSemiring_1762_; lean_object* v_k_1763_; lean_object* v_v_1764_; lean_object* v_p_1765_; lean_object* v___x_1766_; lean_object* v_zsmul_1767_; lean_object* v___x_1768_; lean_object* v___x_1769_; uint8_t v___x_1770_; 
v_toSemiring_1762_ = lean_ctor_get(v_inst_1756_, 0);
v_k_1763_ = lean_ctor_get(v_p_1758_, 0);
lean_inc(v_k_1763_);
v_v_1764_ = lean_ctor_get(v_p_1758_, 1);
lean_inc(v_v_1764_);
v_p_1765_ = lean_ctor_get(v_p_1758_, 2);
lean_inc_ref(v_p_1765_);
lean_dec_ref_known(v_p_1758_, 3);
lean_inc_ref(v_inst_1756_);
v___x_1766_ = l_Lean_Grind_Ring_toIntModule___redArg(v_inst_1756_);
v_zsmul_1767_ = lean_ctor_get(v___x_1766_, 2);
lean_inc(v_zsmul_1767_);
lean_dec_ref(v___x_1766_);
v___x_1768_ = lean_unsigned_to_nat(1u);
v___x_1769_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___x_1770_ = lean_int_dec_eq(v_k_1763_, v___x_1769_);
if (v___x_1770_ == 0)
{
if (!lean_is_scalar(v_v_1764_))
{
lean_object* v_p_1775_; lean_object* v_m_1776_; lean_object* v_ofNat_1777_; lean_object* v_npow_1778_; lean_object* v_x_1779_; lean_object* v_k_1780_; lean_object* v___x_1781_; uint8_t v___x_1782_; 
v_p_1775_ = lean_ctor_get(v_v_1764_, 0);
lean_inc_ref(v_p_1775_);
v_m_1776_ = lean_ctor_get(v_v_1764_, 1);
lean_inc(v_m_1776_);
lean_dec_ref_known(v_v_1764_, 2);
v_ofNat_1777_ = lean_ctor_get(v_toSemiring_1762_, 3);
v_npow_1778_ = lean_ctor_get(v_toSemiring_1762_, 5);
v_x_1779_ = lean_ctor_get(v_p_1775_, 0);
lean_inc(v_x_1779_);
v_k_1780_ = lean_ctor_get(v_p_1775_, 1);
lean_inc(v_k_1780_);
lean_dec_ref(v_p_1775_);
v___x_1781_ = lean_unsigned_to_nat(0u);
v___x_1782_ = lean_nat_dec_eq(v_k_1780_, v___x_1781_);
if (v___x_1782_ == 0)
{
uint8_t v___x_1783_; 
v___x_1783_ = lean_nat_dec_eq(v_k_1780_, v___x_1768_);
if (v___x_1783_ == 0)
{
lean_object* v___x_1784_; lean_object* v___x_1785_; lean_object* v___x_1786_; lean_object* v___x_1787_; lean_object* v___x_1788_; 
v___x_1784_ = l_Lean_RArray_getImpl___redArg(v_ctx_1757_, v_x_1779_);
lean_dec(v_x_1779_);
lean_inc(v_npow_1778_);
v___x_1785_ = lean_apply_2(v_npow_1778_, v___x_1784_, v_k_1780_);
lean_inc_ref(v_toSemiring_1762_);
v___x_1786_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1762_, v_ctx_1757_, v_m_1776_, v___x_1785_);
v___x_1787_ = lean_apply_2(v_zsmul_1767_, v_k_1763_, v___x_1786_);
v___x_1788_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1756_, v_ctx_1757_, v_p_1765_, v___x_1787_);
return v___x_1788_;
}
else
{
lean_object* v___x_1789_; lean_object* v___x_1790_; lean_object* v___x_1791_; lean_object* v___x_1792_; 
lean_dec(v_k_1780_);
v___x_1789_ = l_Lean_RArray_getImpl___redArg(v_ctx_1757_, v_x_1779_);
lean_dec(v_x_1779_);
lean_inc_ref(v_toSemiring_1762_);
v___x_1790_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1762_, v_ctx_1757_, v_m_1776_, v___x_1789_);
v___x_1791_ = lean_apply_2(v_zsmul_1767_, v_k_1763_, v___x_1790_);
v___x_1792_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1756_, v_ctx_1757_, v_p_1765_, v___x_1791_);
return v___x_1792_;
}
}
else
{
lean_object* v___x_1793_; lean_object* v___x_1794_; lean_object* v___x_1795_; lean_object* v___x_1796_; 
lean_dec(v_k_1780_);
lean_dec(v_x_1779_);
lean_inc(v_ofNat_1777_);
v___x_1793_ = lean_apply_1(v_ofNat_1777_, v___x_1768_);
lean_inc_ref(v_toSemiring_1762_);
v___x_1794_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1762_, v_ctx_1757_, v_m_1776_, v___x_1793_);
v___x_1795_ = lean_apply_2(v_zsmul_1767_, v_k_1763_, v___x_1794_);
v___x_1796_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1756_, v_ctx_1757_, v_p_1765_, v___x_1795_);
return v___x_1796_;
}
}
else
{
lean_object* v_ofNat_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; lean_object* v___x_1774_; 
v_ofNat_1771_ = lean_ctor_get(v_toSemiring_1762_, 3);
lean_inc(v_ofNat_1771_);
v___x_1772_ = lean_apply_1(v_ofNat_1771_, v___x_1768_);
v___x_1773_ = lean_apply_2(v_zsmul_1767_, v_k_1763_, v___x_1772_);
v___x_1774_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1756_, v_ctx_1757_, v_p_1765_, v___x_1773_);
return v___x_1774_;
}
}
else
{
lean_dec(v_zsmul_1767_);
lean_dec(v_k_1763_);
if (!lean_is_scalar(v_v_1764_))
{
lean_object* v_p_1800_; lean_object* v_m_1801_; lean_object* v_ofNat_1802_; lean_object* v_npow_1803_; lean_object* v_x_1804_; lean_object* v_k_1805_; lean_object* v___x_1806_; uint8_t v___x_1807_; 
v_p_1800_ = lean_ctor_get(v_v_1764_, 0);
lean_inc_ref(v_p_1800_);
v_m_1801_ = lean_ctor_get(v_v_1764_, 1);
lean_inc(v_m_1801_);
lean_dec_ref_known(v_v_1764_, 2);
v_ofNat_1802_ = lean_ctor_get(v_toSemiring_1762_, 3);
v_npow_1803_ = lean_ctor_get(v_toSemiring_1762_, 5);
v_x_1804_ = lean_ctor_get(v_p_1800_, 0);
lean_inc(v_x_1804_);
v_k_1805_ = lean_ctor_get(v_p_1800_, 1);
lean_inc(v_k_1805_);
lean_dec_ref(v_p_1800_);
v___x_1806_ = lean_unsigned_to_nat(0u);
v___x_1807_ = lean_nat_dec_eq(v_k_1805_, v___x_1806_);
if (v___x_1807_ == 0)
{
uint8_t v___x_1808_; 
v___x_1808_ = lean_nat_dec_eq(v_k_1805_, v___x_1768_);
if (v___x_1808_ == 0)
{
lean_object* v___x_1809_; lean_object* v___x_1810_; lean_object* v___x_1811_; lean_object* v___x_1812_; 
v___x_1809_ = l_Lean_RArray_getImpl___redArg(v_ctx_1757_, v_x_1804_);
lean_dec(v_x_1804_);
lean_inc(v_npow_1803_);
v___x_1810_ = lean_apply_2(v_npow_1803_, v___x_1809_, v_k_1805_);
lean_inc_ref(v_toSemiring_1762_);
v___x_1811_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1762_, v_ctx_1757_, v_m_1801_, v___x_1810_);
v___x_1812_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1756_, v_ctx_1757_, v_p_1765_, v___x_1811_);
return v___x_1812_;
}
else
{
lean_object* v___x_1813_; lean_object* v___x_1814_; lean_object* v___x_1815_; 
lean_dec(v_k_1805_);
v___x_1813_ = l_Lean_RArray_getImpl___redArg(v_ctx_1757_, v_x_1804_);
lean_dec(v_x_1804_);
lean_inc_ref(v_toSemiring_1762_);
v___x_1814_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1762_, v_ctx_1757_, v_m_1801_, v___x_1813_);
v___x_1815_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1756_, v_ctx_1757_, v_p_1765_, v___x_1814_);
return v___x_1815_;
}
}
else
{
lean_object* v___x_1816_; lean_object* v___x_1817_; lean_object* v___x_1818_; 
lean_dec(v_k_1805_);
lean_dec(v_x_1804_);
lean_inc(v_ofNat_1802_);
v___x_1816_ = lean_apply_1(v_ofNat_1802_, v___x_1768_);
lean_inc_ref(v_toSemiring_1762_);
v___x_1817_ = l_Lean_Grind_CommRing_Mon_denote_x27_go___redArg(v_toSemiring_1762_, v_ctx_1757_, v_m_1801_, v___x_1816_);
v___x_1818_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1756_, v_ctx_1757_, v_p_1765_, v___x_1817_);
return v___x_1818_;
}
}
else
{
lean_object* v_ofNat_1797_; lean_object* v___x_1798_; lean_object* v___x_1799_; 
v_ofNat_1797_ = lean_ctor_get(v_toSemiring_1762_, 3);
lean_inc(v_ofNat_1797_);
v___x_1798_ = lean_apply_1(v_ofNat_1797_, v___x_1768_);
v___x_1799_ = l_Lean_Grind_CommRing_Poly_denote_x27_go___redArg(v_inst_1756_, v_ctx_1757_, v_p_1765_, v___x_1798_);
return v___x_1799_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denote_x27___boxed(lean_object* v_00_u03b1_1819_, lean_object* v_inst_1820_, lean_object* v_ctx_1821_, lean_object* v_p_1822_){
_start:
{
lean_object* v_res_1823_; 
v_res_1823_ = l_Lean_Grind_CommRing_Poly_denote_x27(v_00_u03b1_1819_, v_inst_1820_, v_ctx_1821_, v_p_1822_);
lean_dec_ref(v_ctx_1821_);
return v_res_1823_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_ofMon(lean_object* v_m_1824_){
_start:
{
lean_object* v___x_1825_; lean_object* v___x_1826_; lean_object* v___x_1827_; 
v___x_1825_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___x_1826_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
v___x_1827_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1827_, 0, v___x_1825_);
lean_ctor_set(v___x_1827_, 1, v_m_1824_);
lean_ctor_set(v___x_1827_, 2, v___x_1826_);
return v___x_1827_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_ofVar(lean_object* v_x_1828_){
_start:
{
lean_object* v___x_1829_; lean_object* v___x_1830_; 
v___x_1829_ = l_Lean_Grind_CommRing_Mon_ofVar(v_x_1828_);
v___x_1830_ = l_Lean_Grind_CommRing_Poly_ofMon(v___x_1829_);
return v___x_1830_;
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Poly_isSorted(lean_object* v_x_1831_){
_start:
{
if (lean_ptr_tag(v_x_1831_) == 0)
{
uint8_t v___x_1832_; 
v___x_1832_ = 1;
return v___x_1832_;
}
else
{
lean_object* v_p_1833_; 
v_p_1833_ = lean_ctor_get(v_x_1831_, 2);
if (lean_ptr_tag(v_p_1833_) == 0)
{
uint8_t v___x_1834_; 
v___x_1834_ = 1;
return v___x_1834_;
}
else
{
lean_object* v_v_1835_; lean_object* v_v_1836_; uint8_t v___x_1837_; lean_object* v___x_1838_; lean_object* v___x_1839_; lean_object* v___x_1840_; uint8_t v___x_1841_; 
v_v_1835_ = lean_ctor_get(v_x_1831_, 1);
v_v_1836_ = lean_ctor_get(v_p_1833_, 1);
v___x_1837_ = l_Lean_Grind_CommRing_Mon_grevlex(v_v_1835_, v_v_1836_);
v___x_1838_ = lean_box(v___x_1837_);
v___x_1839_ = lean_obj_tag_nat(v___x_1838_);
lean_dec(v___x_1838_);
v___x_1840_ = lean_unsigned_to_nat(2u);
v___x_1841_ = lean_nat_dec_eq(v___x_1839_, v___x_1840_);
if (v___x_1841_ == 0)
{
return v___x_1841_;
}
else
{
v_x_1831_ = v_p_1833_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_isSorted___boxed(lean_object* v_x_1843_){
_start:
{
uint8_t v_res_1844_; lean_object* v_r_1845_; 
v_res_1844_ = l_Lean_Grind_CommRing_Poly_isSorted(v_x_1843_);
lean_dec_ref(v_x_1843_);
v_r_1845_ = lean_box(v_res_1844_);
return v_r_1845_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_addConst_go(lean_object* v_k_1846_, lean_object* v_a_1847_){
_start:
{
if (lean_ptr_tag(v_a_1847_) == 0)
{
lean_object* v_k_1848_; lean_object* v___x_1850_; uint8_t v_isShared_1851_; uint8_t v_isSharedCheck_1856_; 
v_k_1848_ = lean_ctor_get(v_a_1847_, 0);
v_isSharedCheck_1856_ = !lean_is_exclusive(v_a_1847_);
if (v_isSharedCheck_1856_ == 0)
{
v___x_1850_ = v_a_1847_;
v_isShared_1851_ = v_isSharedCheck_1856_;
goto v_resetjp_1849_;
}
else
{
lean_inc(v_k_1848_);
lean_dec(v_a_1847_);
v___x_1850_ = lean_box(0);
v_isShared_1851_ = v_isSharedCheck_1856_;
goto v_resetjp_1849_;
}
v_resetjp_1849_:
{
lean_object* v___x_1852_; lean_object* v___x_1854_; 
v___x_1852_ = lean_int_add(v_k_1848_, v_k_1846_);
lean_dec(v_k_1848_);
if (v_isShared_1851_ == 0)
{
lean_ctor_set(v___x_1850_, 0, v___x_1852_);
v___x_1854_ = v___x_1850_;
goto v_reusejp_1853_;
}
else
{
lean_object* v_reuseFailAlloc_1855_; 
v_reuseFailAlloc_1855_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1855_, 0, v___x_1852_);
v___x_1854_ = v_reuseFailAlloc_1855_;
goto v_reusejp_1853_;
}
v_reusejp_1853_:
{
return v___x_1854_;
}
}
}
else
{
lean_object* v_k_1857_; lean_object* v_v_1858_; lean_object* v_p_1859_; lean_object* v___x_1861_; uint8_t v_isShared_1862_; uint8_t v_isSharedCheck_1867_; 
v_k_1857_ = lean_ctor_get(v_a_1847_, 0);
v_v_1858_ = lean_ctor_get(v_a_1847_, 1);
v_p_1859_ = lean_ctor_get(v_a_1847_, 2);
v_isSharedCheck_1867_ = !lean_is_exclusive(v_a_1847_);
if (v_isSharedCheck_1867_ == 0)
{
v___x_1861_ = v_a_1847_;
v_isShared_1862_ = v_isSharedCheck_1867_;
goto v_resetjp_1860_;
}
else
{
lean_inc(v_p_1859_);
lean_inc(v_v_1858_);
lean_inc(v_k_1857_);
lean_dec(v_a_1847_);
v___x_1861_ = lean_box(0);
v_isShared_1862_ = v_isSharedCheck_1867_;
goto v_resetjp_1860_;
}
v_resetjp_1860_:
{
lean_object* v___x_1863_; lean_object* v___x_1865_; 
v___x_1863_ = l_Lean_Grind_CommRing_Poly_addConst_go(v_k_1846_, v_p_1859_);
if (v_isShared_1862_ == 0)
{
lean_ctor_set(v___x_1861_, 2, v___x_1863_);
v___x_1865_ = v___x_1861_;
goto v_reusejp_1864_;
}
else
{
lean_object* v_reuseFailAlloc_1866_; 
v_reuseFailAlloc_1866_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1866_, 0, v_k_1857_);
lean_ctor_set(v_reuseFailAlloc_1866_, 1, v_v_1858_);
lean_ctor_set(v_reuseFailAlloc_1866_, 2, v___x_1863_);
v___x_1865_ = v_reuseFailAlloc_1866_;
goto v_reusejp_1864_;
}
v_reusejp_1864_:
{
return v___x_1865_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_addConst_go___boxed(lean_object* v_k_1868_, lean_object* v_a_1869_){
_start:
{
lean_object* v_res_1870_; 
v_res_1870_ = l_Lean_Grind_CommRing_Poly_addConst_go(v_k_1868_, v_a_1869_);
lean_dec(v_k_1868_);
return v_res_1870_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_addConst(lean_object* v_p_1871_, lean_object* v_k_1872_){
_start:
{
lean_object* v___x_1873_; uint8_t v___x_1874_; 
v___x_1873_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_1874_ = lean_int_dec_eq(v_k_1872_, v___x_1873_);
if (v___x_1874_ == 0)
{
lean_object* v___x_1875_; 
v___x_1875_ = l_Lean_Grind_CommRing_Poly_addConst_go(v_k_1872_, v_p_1871_);
return v___x_1875_;
}
else
{
return v_p_1871_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_addConst___boxed(lean_object* v_p_1876_, lean_object* v_k_1877_){
_start:
{
lean_object* v_res_1878_; 
v_res_1878_ = l_Lean_Grind_CommRing_Poly_addConst(v_p_1876_, v_k_1877_);
lean_dec(v_k_1877_);
return v_res_1878_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_insert_go(lean_object* v_k_1879_, lean_object* v_m_1880_, lean_object* v_a_1881_){
_start:
{
if (lean_ptr_tag(v_a_1881_) == 0)
{
lean_object* v___x_1882_; 
v___x_1882_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1882_, 0, v_k_1879_);
lean_ctor_set(v___x_1882_, 1, v_m_1880_);
lean_ctor_set(v___x_1882_, 2, v_a_1881_);
return v___x_1882_;
}
else
{
lean_object* v_k_1883_; lean_object* v_v_1884_; lean_object* v_p_1885_; uint8_t v___x_1886_; 
v_k_1883_ = lean_ctor_get(v_a_1881_, 0);
v_v_1884_ = lean_ctor_get(v_a_1881_, 1);
v_p_1885_ = lean_ctor_get(v_a_1881_, 2);
v___x_1886_ = l_Lean_Grind_CommRing_Mon_grevlex(v_m_1880_, v_v_1884_);
switch(v___x_1886_)
{
case 0:
{
lean_object* v___x_1888_; uint8_t v_isShared_1889_; uint8_t v_isSharedCheck_1894_; 
lean_inc_ref(v_p_1885_);
lean_inc(v_v_1884_);
lean_inc(v_k_1883_);
v_isSharedCheck_1894_ = !lean_is_exclusive(v_a_1881_);
if (v_isSharedCheck_1894_ == 0)
{
lean_object* v_unused_1895_; lean_object* v_unused_1896_; lean_object* v_unused_1897_; 
v_unused_1895_ = lean_ctor_get(v_a_1881_, 2);
lean_dec(v_unused_1895_);
v_unused_1896_ = lean_ctor_get(v_a_1881_, 1);
lean_dec(v_unused_1896_);
v_unused_1897_ = lean_ctor_get(v_a_1881_, 0);
lean_dec(v_unused_1897_);
v___x_1888_ = v_a_1881_;
v_isShared_1889_ = v_isSharedCheck_1894_;
goto v_resetjp_1887_;
}
else
{
lean_dec(v_a_1881_);
v___x_1888_ = lean_box(0);
v_isShared_1889_ = v_isSharedCheck_1894_;
goto v_resetjp_1887_;
}
v_resetjp_1887_:
{
lean_object* v___x_1890_; lean_object* v___x_1892_; 
v___x_1890_ = l_Lean_Grind_CommRing_Poly_insert_go(v_k_1879_, v_m_1880_, v_p_1885_);
if (v_isShared_1889_ == 0)
{
lean_ctor_set(v___x_1888_, 2, v___x_1890_);
v___x_1892_ = v___x_1888_;
goto v_reusejp_1891_;
}
else
{
lean_object* v_reuseFailAlloc_1893_; 
v_reuseFailAlloc_1893_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1893_, 0, v_k_1883_);
lean_ctor_set(v_reuseFailAlloc_1893_, 1, v_v_1884_);
lean_ctor_set(v_reuseFailAlloc_1893_, 2, v___x_1890_);
v___x_1892_ = v_reuseFailAlloc_1893_;
goto v_reusejp_1891_;
}
v_reusejp_1891_:
{
return v___x_1892_;
}
}
}
case 1:
{
lean_object* v___x_1899_; uint8_t v_isShared_1900_; uint8_t v_isSharedCheck_1907_; 
lean_inc_ref(v_p_1885_);
lean_inc(v_k_1883_);
v_isSharedCheck_1907_ = !lean_is_exclusive(v_a_1881_);
if (v_isSharedCheck_1907_ == 0)
{
lean_object* v_unused_1908_; lean_object* v_unused_1909_; lean_object* v_unused_1910_; 
v_unused_1908_ = lean_ctor_get(v_a_1881_, 2);
lean_dec(v_unused_1908_);
v_unused_1909_ = lean_ctor_get(v_a_1881_, 1);
lean_dec(v_unused_1909_);
v_unused_1910_ = lean_ctor_get(v_a_1881_, 0);
lean_dec(v_unused_1910_);
v___x_1899_ = v_a_1881_;
v_isShared_1900_ = v_isSharedCheck_1907_;
goto v_resetjp_1898_;
}
else
{
lean_dec(v_a_1881_);
v___x_1899_ = lean_box(0);
v_isShared_1900_ = v_isSharedCheck_1907_;
goto v_resetjp_1898_;
}
v_resetjp_1898_:
{
lean_object* v_k_1901_; lean_object* v___x_1902_; uint8_t v___x_1903_; 
v_k_1901_ = lean_int_add(v_k_1879_, v_k_1883_);
lean_dec(v_k_1883_);
lean_dec(v_k_1879_);
v___x_1902_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_1903_ = lean_int_dec_eq(v_k_1901_, v___x_1902_);
if (v___x_1903_ == 0)
{
lean_object* v___x_1905_; 
if (v_isShared_1900_ == 0)
{
lean_ctor_set(v___x_1899_, 1, v_m_1880_);
lean_ctor_set(v___x_1899_, 0, v_k_1901_);
v___x_1905_ = v___x_1899_;
goto v_reusejp_1904_;
}
else
{
lean_object* v_reuseFailAlloc_1906_; 
v_reuseFailAlloc_1906_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1906_, 0, v_k_1901_);
lean_ctor_set(v_reuseFailAlloc_1906_, 1, v_m_1880_);
lean_ctor_set(v_reuseFailAlloc_1906_, 2, v_p_1885_);
v___x_1905_ = v_reuseFailAlloc_1906_;
goto v_reusejp_1904_;
}
v_reusejp_1904_:
{
return v___x_1905_;
}
}
else
{
lean_dec(v_k_1901_);
lean_del_object(v___x_1899_);
lean_dec(v_m_1880_);
return v_p_1885_;
}
}
}
case 2:
{
lean_object* v___x_1911_; 
v___x_1911_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1911_, 0, v_k_1879_);
lean_ctor_set(v___x_1911_, 1, v_m_1880_);
lean_ctor_set(v___x_1911_, 2, v_a_1881_);
return v___x_1911_;
}
default: LEAN_UNREACHABLE();
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_insert(lean_object* v_k_1912_, lean_object* v_m_1913_, lean_object* v_p_1914_){
_start:
{
lean_object* v___x_1915_; uint8_t v___x_1916_; 
v___x_1915_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_1916_ = lean_int_dec_eq(v_k_1912_, v___x_1915_);
if (v___x_1916_ == 0)
{
lean_object* v___x_1917_; uint8_t v___x_1918_; 
v___x_1917_ = lean_box(0);
v___x_1918_ = l_Lean_Grind_CommRing_instBEqMon_beq(v_m_1913_, v___x_1917_);
if (v___x_1918_ == 0)
{
lean_object* v___x_1919_; 
v___x_1919_ = l_Lean_Grind_CommRing_Poly_insert_go(v_k_1912_, v_m_1913_, v_p_1914_);
return v___x_1919_;
}
else
{
lean_object* v___x_1920_; 
lean_dec(v_m_1913_);
v___x_1920_ = l_Lean_Grind_CommRing_Poly_addConst(v_p_1914_, v_k_1912_);
lean_dec(v_k_1912_);
return v___x_1920_;
}
}
else
{
lean_dec(v_m_1913_);
lean_dec(v_k_1912_);
return v_p_1914_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_concat(lean_object* v_p_u2081_1921_, lean_object* v_p_u2082_1922_){
_start:
{
if (lean_ptr_tag(v_p_u2081_1921_) == 0)
{
lean_object* v_k_1923_; lean_object* v___x_1924_; 
v_k_1923_ = lean_ctor_get(v_p_u2081_1921_, 0);
lean_inc(v_k_1923_);
lean_dec_ref_known(v_p_u2081_1921_, 1);
v___x_1924_ = l_Lean_Grind_CommRing_Poly_addConst(v_p_u2082_1922_, v_k_1923_);
lean_dec(v_k_1923_);
return v___x_1924_;
}
else
{
lean_object* v_k_1925_; lean_object* v_v_1926_; lean_object* v_p_1927_; lean_object* v___x_1929_; uint8_t v_isShared_1930_; uint8_t v_isSharedCheck_1935_; 
v_k_1925_ = lean_ctor_get(v_p_u2081_1921_, 0);
v_v_1926_ = lean_ctor_get(v_p_u2081_1921_, 1);
v_p_1927_ = lean_ctor_get(v_p_u2081_1921_, 2);
v_isSharedCheck_1935_ = !lean_is_exclusive(v_p_u2081_1921_);
if (v_isSharedCheck_1935_ == 0)
{
v___x_1929_ = v_p_u2081_1921_;
v_isShared_1930_ = v_isSharedCheck_1935_;
goto v_resetjp_1928_;
}
else
{
lean_inc(v_p_1927_);
lean_inc(v_v_1926_);
lean_inc(v_k_1925_);
lean_dec(v_p_u2081_1921_);
v___x_1929_ = lean_box(0);
v_isShared_1930_ = v_isSharedCheck_1935_;
goto v_resetjp_1928_;
}
v_resetjp_1928_:
{
lean_object* v___x_1931_; lean_object* v___x_1933_; 
v___x_1931_ = l_Lean_Grind_CommRing_Poly_concat(v_p_1927_, v_p_u2082_1922_);
if (v_isShared_1930_ == 0)
{
lean_ctor_set(v___x_1929_, 2, v___x_1931_);
v___x_1933_ = v___x_1929_;
goto v_reusejp_1932_;
}
else
{
lean_object* v_reuseFailAlloc_1934_; 
v_reuseFailAlloc_1934_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1934_, 0, v_k_1925_);
lean_ctor_set(v_reuseFailAlloc_1934_, 1, v_v_1926_);
lean_ctor_set(v_reuseFailAlloc_1934_, 2, v___x_1931_);
v___x_1933_ = v_reuseFailAlloc_1934_;
goto v_reusejp_1932_;
}
v_reusejp_1932_:
{
return v___x_1933_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulConst_go(lean_object* v_k_1936_, lean_object* v_a_1937_){
_start:
{
if (lean_ptr_tag(v_a_1937_) == 0)
{
lean_object* v_k_1938_; lean_object* v___x_1940_; uint8_t v_isShared_1941_; uint8_t v_isSharedCheck_1946_; 
v_k_1938_ = lean_ctor_get(v_a_1937_, 0);
v_isSharedCheck_1946_ = !lean_is_exclusive(v_a_1937_);
if (v_isSharedCheck_1946_ == 0)
{
v___x_1940_ = v_a_1937_;
v_isShared_1941_ = v_isSharedCheck_1946_;
goto v_resetjp_1939_;
}
else
{
lean_inc(v_k_1938_);
lean_dec(v_a_1937_);
v___x_1940_ = lean_box(0);
v_isShared_1941_ = v_isSharedCheck_1946_;
goto v_resetjp_1939_;
}
v_resetjp_1939_:
{
lean_object* v___x_1942_; lean_object* v___x_1944_; 
v___x_1942_ = lean_int_mul(v_k_1936_, v_k_1938_);
lean_dec(v_k_1938_);
if (v_isShared_1941_ == 0)
{
lean_ctor_set(v___x_1940_, 0, v___x_1942_);
v___x_1944_ = v___x_1940_;
goto v_reusejp_1943_;
}
else
{
lean_object* v_reuseFailAlloc_1945_; 
v_reuseFailAlloc_1945_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1945_, 0, v___x_1942_);
v___x_1944_ = v_reuseFailAlloc_1945_;
goto v_reusejp_1943_;
}
v_reusejp_1943_:
{
return v___x_1944_;
}
}
}
else
{
lean_object* v_k_1947_; lean_object* v_v_1948_; lean_object* v_p_1949_; lean_object* v___x_1951_; uint8_t v_isShared_1952_; uint8_t v_isSharedCheck_1958_; 
v_k_1947_ = lean_ctor_get(v_a_1937_, 0);
v_v_1948_ = lean_ctor_get(v_a_1937_, 1);
v_p_1949_ = lean_ctor_get(v_a_1937_, 2);
v_isSharedCheck_1958_ = !lean_is_exclusive(v_a_1937_);
if (v_isSharedCheck_1958_ == 0)
{
v___x_1951_ = v_a_1937_;
v_isShared_1952_ = v_isSharedCheck_1958_;
goto v_resetjp_1950_;
}
else
{
lean_inc(v_p_1949_);
lean_inc(v_v_1948_);
lean_inc(v_k_1947_);
lean_dec(v_a_1937_);
v___x_1951_ = lean_box(0);
v_isShared_1952_ = v_isSharedCheck_1958_;
goto v_resetjp_1950_;
}
v_resetjp_1950_:
{
lean_object* v___x_1953_; lean_object* v___x_1954_; lean_object* v___x_1956_; 
v___x_1953_ = lean_int_mul(v_k_1936_, v_k_1947_);
lean_dec(v_k_1947_);
v___x_1954_ = l_Lean_Grind_CommRing_Poly_mulConst_go(v_k_1936_, v_p_1949_);
if (v_isShared_1952_ == 0)
{
lean_ctor_set(v___x_1951_, 2, v___x_1954_);
lean_ctor_set(v___x_1951_, 0, v___x_1953_);
v___x_1956_ = v___x_1951_;
goto v_reusejp_1955_;
}
else
{
lean_object* v_reuseFailAlloc_1957_; 
v_reuseFailAlloc_1957_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1957_, 0, v___x_1953_);
lean_ctor_set(v_reuseFailAlloc_1957_, 1, v_v_1948_);
lean_ctor_set(v_reuseFailAlloc_1957_, 2, v___x_1954_);
v___x_1956_ = v_reuseFailAlloc_1957_;
goto v_reusejp_1955_;
}
v_reusejp_1955_:
{
return v___x_1956_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulConst_go___boxed(lean_object* v_k_1959_, lean_object* v_a_1960_){
_start:
{
lean_object* v_res_1961_; 
v_res_1961_ = l_Lean_Grind_CommRing_Poly_mulConst_go(v_k_1959_, v_a_1960_);
lean_dec(v_k_1959_);
return v_res_1961_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulConst(lean_object* v_k_1962_, lean_object* v_p_1963_){
_start:
{
lean_object* v___x_1964_; uint8_t v___x_1965_; 
v___x_1964_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_1965_ = lean_int_dec_eq(v_k_1962_, v___x_1964_);
if (v___x_1965_ == 0)
{
lean_object* v___x_1966_; uint8_t v___x_1967_; 
v___x_1966_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___x_1967_ = lean_int_dec_eq(v_k_1962_, v___x_1966_);
if (v___x_1967_ == 0)
{
lean_object* v___x_1968_; 
v___x_1968_ = l_Lean_Grind_CommRing_Poly_mulConst_go(v_k_1962_, v_p_1963_);
return v___x_1968_;
}
else
{
return v_p_1963_;
}
}
else
{
lean_object* v___x_1969_; 
lean_dec_ref(v_p_1963_);
v___x_1969_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
return v___x_1969_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulConst___boxed(lean_object* v_k_1970_, lean_object* v_p_1971_){
_start:
{
lean_object* v_res_1972_; 
v_res_1972_ = l_Lean_Grind_CommRing_Poly_mulConst(v_k_1970_, v_p_1971_);
lean_dec(v_k_1970_);
return v_res_1972_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMon_go(lean_object* v_k_1973_, lean_object* v_m_1974_, lean_object* v_a_1975_){
_start:
{
if (lean_ptr_tag(v_a_1975_) == 0)
{
lean_object* v_k_1976_; lean_object* v___x_1977_; uint8_t v___x_1978_; 
v_k_1976_ = lean_ctor_get(v_a_1975_, 0);
lean_inc(v_k_1976_);
lean_dec_ref_known(v_a_1975_, 1);
v___x_1977_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_1978_ = lean_int_dec_eq(v_k_1976_, v___x_1977_);
if (v___x_1978_ == 0)
{
lean_object* v___x_1979_; lean_object* v___x_1980_; lean_object* v___x_1981_; 
v___x_1979_ = lean_int_mul(v_k_1973_, v_k_1976_);
lean_dec(v_k_1976_);
v___x_1980_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
v___x_1981_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1981_, 0, v___x_1979_);
lean_ctor_set(v___x_1981_, 1, v_m_1974_);
lean_ctor_set(v___x_1981_, 2, v___x_1980_);
return v___x_1981_;
}
else
{
lean_object* v___x_1982_; 
lean_dec(v_k_1976_);
lean_dec(v_m_1974_);
v___x_1982_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
return v___x_1982_;
}
}
else
{
lean_object* v_k_1983_; lean_object* v_v_1984_; lean_object* v_p_1985_; lean_object* v___x_1987_; uint8_t v_isShared_1988_; uint8_t v_isSharedCheck_1995_; 
v_k_1983_ = lean_ctor_get(v_a_1975_, 0);
v_v_1984_ = lean_ctor_get(v_a_1975_, 1);
v_p_1985_ = lean_ctor_get(v_a_1975_, 2);
v_isSharedCheck_1995_ = !lean_is_exclusive(v_a_1975_);
if (v_isSharedCheck_1995_ == 0)
{
v___x_1987_ = v_a_1975_;
v_isShared_1988_ = v_isSharedCheck_1995_;
goto v_resetjp_1986_;
}
else
{
lean_inc(v_p_1985_);
lean_inc(v_v_1984_);
lean_inc(v_k_1983_);
lean_dec(v_a_1975_);
v___x_1987_ = lean_box(0);
v_isShared_1988_ = v_isSharedCheck_1995_;
goto v_resetjp_1986_;
}
v_resetjp_1986_:
{
lean_object* v___x_1989_; lean_object* v___x_1990_; lean_object* v___x_1991_; lean_object* v___x_1993_; 
v___x_1989_ = lean_int_mul(v_k_1973_, v_k_1983_);
lean_dec(v_k_1983_);
lean_inc(v_m_1974_);
v___x_1990_ = l_Lean_Grind_CommRing_Mon_mul(v_m_1974_, v_v_1984_);
v___x_1991_ = l_Lean_Grind_CommRing_Poly_mulMon_go(v_k_1973_, v_m_1974_, v_p_1985_);
if (v_isShared_1988_ == 0)
{
lean_ctor_set(v___x_1987_, 2, v___x_1991_);
lean_ctor_set(v___x_1987_, 1, v___x_1990_);
lean_ctor_set(v___x_1987_, 0, v___x_1989_);
v___x_1993_ = v___x_1987_;
goto v_reusejp_1992_;
}
else
{
lean_object* v_reuseFailAlloc_1994_; 
v_reuseFailAlloc_1994_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1994_, 0, v___x_1989_);
lean_ctor_set(v_reuseFailAlloc_1994_, 1, v___x_1990_);
lean_ctor_set(v_reuseFailAlloc_1994_, 2, v___x_1991_);
v___x_1993_ = v_reuseFailAlloc_1994_;
goto v_reusejp_1992_;
}
v_reusejp_1992_:
{
return v___x_1993_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMon_go___boxed(lean_object* v_k_1996_, lean_object* v_m_1997_, lean_object* v_a_1998_){
_start:
{
lean_object* v_res_1999_; 
v_res_1999_ = l_Lean_Grind_CommRing_Poly_mulMon_go(v_k_1996_, v_m_1997_, v_a_1998_);
lean_dec(v_k_1996_);
return v_res_1999_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMon(lean_object* v_k_2000_, lean_object* v_m_2001_, lean_object* v_p_2002_){
_start:
{
lean_object* v___x_2003_; uint8_t v___x_2004_; 
v___x_2003_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_2004_ = lean_int_dec_eq(v_k_2000_, v___x_2003_);
if (v___x_2004_ == 0)
{
lean_object* v___x_2005_; uint8_t v___x_2006_; 
v___x_2005_ = lean_box(0);
v___x_2006_ = l_Lean_Grind_CommRing_instBEqMon_beq(v_m_2001_, v___x_2005_);
if (v___x_2006_ == 0)
{
lean_object* v___x_2007_; 
v___x_2007_ = l_Lean_Grind_CommRing_Poly_mulMon_go(v_k_2000_, v_m_2001_, v_p_2002_);
return v___x_2007_;
}
else
{
lean_object* v___x_2008_; 
lean_dec(v_m_2001_);
v___x_2008_ = l_Lean_Grind_CommRing_Poly_mulConst(v_k_2000_, v_p_2002_);
return v___x_2008_;
}
}
else
{
lean_object* v___x_2009_; 
lean_dec_ref(v_p_2002_);
lean_dec(v_m_2001_);
v___x_2009_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
return v___x_2009_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMon___boxed(lean_object* v_k_2010_, lean_object* v_m_2011_, lean_object* v_p_2012_){
_start:
{
lean_object* v_res_2013_; 
v_res_2013_ = l_Lean_Grind_CommRing_Poly_mulMon(v_k_2010_, v_m_2011_, v_p_2012_);
lean_dec(v_k_2010_);
return v_res_2013_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMon__nc_go(lean_object* v_k_2014_, lean_object* v_m_2015_, lean_object* v_p_2016_, lean_object* v_acc_2017_){
_start:
{
if (lean_ptr_tag(v_p_2016_) == 0)
{
lean_object* v_k_2018_; lean_object* v___x_2019_; lean_object* v___x_2020_; 
v_k_2018_ = lean_ctor_get(v_p_2016_, 0);
lean_inc(v_k_2018_);
lean_dec_ref_known(v_p_2016_, 1);
v___x_2019_ = lean_int_mul(v_k_2014_, v_k_2018_);
lean_dec(v_k_2018_);
v___x_2020_ = l_Lean_Grind_CommRing_Poly_insert(v___x_2019_, v_m_2015_, v_acc_2017_);
return v___x_2020_;
}
else
{
lean_object* v_k_2021_; lean_object* v_v_2022_; lean_object* v_p_2023_; lean_object* v___x_2024_; lean_object* v___x_2025_; lean_object* v___x_2026_; 
v_k_2021_ = lean_ctor_get(v_p_2016_, 0);
lean_inc(v_k_2021_);
v_v_2022_ = lean_ctor_get(v_p_2016_, 1);
lean_inc(v_v_2022_);
v_p_2023_ = lean_ctor_get(v_p_2016_, 2);
lean_inc_ref(v_p_2023_);
lean_dec_ref_known(v_p_2016_, 3);
v___x_2024_ = lean_int_mul(v_k_2014_, v_k_2021_);
lean_dec(v_k_2021_);
lean_inc(v_m_2015_);
v___x_2025_ = l_Lean_Grind_CommRing_Mon_mul__nc(v_m_2015_, v_v_2022_);
v___x_2026_ = l_Lean_Grind_CommRing_Poly_insert(v___x_2024_, v___x_2025_, v_acc_2017_);
v_p_2016_ = v_p_2023_;
v_acc_2017_ = v___x_2026_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMon__nc_go___boxed(lean_object* v_k_2028_, lean_object* v_m_2029_, lean_object* v_p_2030_, lean_object* v_acc_2031_){
_start:
{
lean_object* v_res_2032_; 
v_res_2032_ = l_Lean_Grind_CommRing_Poly_mulMon__nc_go(v_k_2028_, v_m_2029_, v_p_2030_, v_acc_2031_);
lean_dec(v_k_2028_);
return v_res_2032_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMon__nc(lean_object* v_k_2033_, lean_object* v_m_2034_, lean_object* v_p_2035_){
_start:
{
lean_object* v___x_2036_; uint8_t v___x_2037_; 
v___x_2036_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_2037_ = lean_int_dec_eq(v_k_2033_, v___x_2036_);
if (v___x_2037_ == 0)
{
lean_object* v___x_2038_; uint8_t v___x_2039_; 
v___x_2038_ = lean_box(0);
v___x_2039_ = l_Lean_Grind_CommRing_instBEqMon_beq(v_m_2034_, v___x_2038_);
if (v___x_2039_ == 0)
{
lean_object* v___x_2040_; lean_object* v___x_2041_; 
v___x_2040_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
v___x_2041_ = l_Lean_Grind_CommRing_Poly_mulMon__nc_go(v_k_2033_, v_m_2034_, v_p_2035_, v___x_2040_);
return v___x_2041_;
}
else
{
lean_object* v___x_2042_; 
lean_dec(v_m_2034_);
v___x_2042_ = l_Lean_Grind_CommRing_Poly_mulConst(v_k_2033_, v_p_2035_);
return v___x_2042_;
}
}
else
{
lean_object* v___x_2043_; 
lean_dec_ref(v_p_2035_);
lean_dec(v_m_2034_);
v___x_2043_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
return v___x_2043_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMon__nc___boxed(lean_object* v_k_2044_, lean_object* v_m_2045_, lean_object* v_p_2046_){
_start:
{
lean_object* v_res_2047_; 
v_res_2047_ = l_Lean_Grind_CommRing_Poly_mulMon__nc(v_k_2044_, v_m_2045_, v_p_2046_);
lean_dec(v_k_2044_);
return v_res_2047_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_length(lean_object* v_x_2048_){
_start:
{
if (lean_ptr_tag(v_x_2048_) == 0)
{
lean_object* v___x_2049_; 
v___x_2049_ = lean_unsigned_to_nat(0u);
return v___x_2049_;
}
else
{
lean_object* v_p_2050_; lean_object* v___x_2051_; lean_object* v___x_2052_; lean_object* v___x_2053_; 
v_p_2050_ = lean_ctor_get(v_x_2048_, 2);
v___x_2051_ = lean_unsigned_to_nat(1u);
v___x_2052_ = l_Lean_Grind_CommRing_Poly_length(v_p_2050_);
v___x_2053_ = lean_nat_add(v___x_2051_, v___x_2052_);
lean_dec(v___x_2052_);
return v___x_2053_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_length___boxed(lean_object* v_x_2054_){
_start:
{
lean_object* v_res_2055_; 
v_res_2055_ = l_Lean_Grind_CommRing_Poly_length(v_x_2054_);
lean_dec_ref(v_x_2054_);
return v_res_2055_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_combine_go(lean_object* v_fuel_2056_, lean_object* v_p_u2081_2057_, lean_object* v_p_u2082_2058_){
_start:
{
lean_object* v_zero_2059_; uint8_t v_isZero_2060_; 
v_zero_2059_ = lean_unsigned_to_nat(0u);
v_isZero_2060_ = lean_nat_dec_eq(v_fuel_2056_, v_zero_2059_);
if (v_isZero_2060_ == 1)
{
lean_object* v___x_2061_; 
lean_dec(v_fuel_2056_);
v___x_2061_ = l_Lean_Grind_CommRing_Poly_concat(v_p_u2081_2057_, v_p_u2082_2058_);
return v___x_2061_;
}
else
{
if (lean_ptr_tag(v_p_u2081_2057_) == 0)
{
lean_dec(v_fuel_2056_);
if (lean_ptr_tag(v_p_u2082_2058_) == 0)
{
lean_object* v_k_2062_; lean_object* v_k_2063_; lean_object* v___x_2065_; uint8_t v_isShared_2066_; uint8_t v_isSharedCheck_2071_; 
v_k_2062_ = lean_ctor_get(v_p_u2081_2057_, 0);
lean_inc(v_k_2062_);
lean_dec_ref_known(v_p_u2081_2057_, 1);
v_k_2063_ = lean_ctor_get(v_p_u2082_2058_, 0);
v_isSharedCheck_2071_ = !lean_is_exclusive(v_p_u2082_2058_);
if (v_isSharedCheck_2071_ == 0)
{
v___x_2065_ = v_p_u2082_2058_;
v_isShared_2066_ = v_isSharedCheck_2071_;
goto v_resetjp_2064_;
}
else
{
lean_inc(v_k_2063_);
lean_dec(v_p_u2082_2058_);
v___x_2065_ = lean_box(0);
v_isShared_2066_ = v_isSharedCheck_2071_;
goto v_resetjp_2064_;
}
v_resetjp_2064_:
{
lean_object* v___x_2067_; lean_object* v___x_2069_; 
v___x_2067_ = lean_int_add(v_k_2062_, v_k_2063_);
lean_dec(v_k_2063_);
lean_dec(v_k_2062_);
if (v_isShared_2066_ == 0)
{
lean_ctor_set(v___x_2065_, 0, v___x_2067_);
v___x_2069_ = v___x_2065_;
goto v_reusejp_2068_;
}
else
{
lean_object* v_reuseFailAlloc_2070_; 
v_reuseFailAlloc_2070_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2070_, 0, v___x_2067_);
v___x_2069_ = v_reuseFailAlloc_2070_;
goto v_reusejp_2068_;
}
v_reusejp_2068_:
{
return v___x_2069_;
}
}
}
else
{
lean_object* v_k_2072_; lean_object* v___x_2073_; 
v_k_2072_ = lean_ctor_get(v_p_u2081_2057_, 0);
lean_inc(v_k_2072_);
lean_dec_ref_known(v_p_u2081_2057_, 1);
v___x_2073_ = l_Lean_Grind_CommRing_Poly_addConst(v_p_u2082_2058_, v_k_2072_);
lean_dec(v_k_2072_);
return v___x_2073_;
}
}
else
{
if (lean_ptr_tag(v_p_u2082_2058_) == 0)
{
lean_object* v_k_2074_; lean_object* v___x_2075_; 
lean_dec(v_fuel_2056_);
v_k_2074_ = lean_ctor_get(v_p_u2082_2058_, 0);
lean_inc(v_k_2074_);
lean_dec_ref_known(v_p_u2082_2058_, 1);
v___x_2075_ = l_Lean_Grind_CommRing_Poly_addConst(v_p_u2081_2057_, v_k_2074_);
lean_dec(v_k_2074_);
return v___x_2075_;
}
else
{
lean_object* v_k_2076_; lean_object* v_v_2077_; lean_object* v_p_2078_; lean_object* v_k_2079_; lean_object* v_v_2080_; lean_object* v_p_2081_; lean_object* v_one_2082_; lean_object* v_n_2083_; uint8_t v___x_2084_; 
v_k_2076_ = lean_ctor_get(v_p_u2081_2057_, 0);
v_v_2077_ = lean_ctor_get(v_p_u2081_2057_, 1);
v_p_2078_ = lean_ctor_get(v_p_u2081_2057_, 2);
v_k_2079_ = lean_ctor_get(v_p_u2082_2058_, 0);
v_v_2080_ = lean_ctor_get(v_p_u2082_2058_, 1);
v_p_2081_ = lean_ctor_get(v_p_u2082_2058_, 2);
v_one_2082_ = lean_unsigned_to_nat(1u);
v_n_2083_ = lean_nat_sub(v_fuel_2056_, v_one_2082_);
lean_dec(v_fuel_2056_);
v___x_2084_ = l_Lean_Grind_CommRing_Mon_grevlex(v_v_2077_, v_v_2080_);
switch(v___x_2084_)
{
case 0:
{
lean_object* v___x_2086_; uint8_t v_isShared_2087_; uint8_t v_isSharedCheck_2092_; 
lean_inc_ref(v_p_2081_);
lean_inc(v_v_2080_);
lean_inc(v_k_2079_);
v_isSharedCheck_2092_ = !lean_is_exclusive(v_p_u2082_2058_);
if (v_isSharedCheck_2092_ == 0)
{
lean_object* v_unused_2093_; lean_object* v_unused_2094_; lean_object* v_unused_2095_; 
v_unused_2093_ = lean_ctor_get(v_p_u2082_2058_, 2);
lean_dec(v_unused_2093_);
v_unused_2094_ = lean_ctor_get(v_p_u2082_2058_, 1);
lean_dec(v_unused_2094_);
v_unused_2095_ = lean_ctor_get(v_p_u2082_2058_, 0);
lean_dec(v_unused_2095_);
v___x_2086_ = v_p_u2082_2058_;
v_isShared_2087_ = v_isSharedCheck_2092_;
goto v_resetjp_2085_;
}
else
{
lean_dec(v_p_u2082_2058_);
v___x_2086_ = lean_box(0);
v_isShared_2087_ = v_isSharedCheck_2092_;
goto v_resetjp_2085_;
}
v_resetjp_2085_:
{
lean_object* v___x_2088_; lean_object* v___x_2090_; 
v___x_2088_ = l_Lean_Grind_CommRing_Poly_combine_go(v_n_2083_, v_p_u2081_2057_, v_p_2081_);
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
lean_ctor_set(v_reuseFailAlloc_2091_, 0, v_k_2079_);
lean_ctor_set(v_reuseFailAlloc_2091_, 1, v_v_2080_);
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
case 1:
{
lean_object* v___x_2097_; uint8_t v_isShared_2098_; uint8_t v_isSharedCheck_2107_; 
lean_inc_ref(v_p_2081_);
lean_inc(v_k_2079_);
lean_inc_ref(v_p_2078_);
lean_inc(v_v_2077_);
lean_inc(v_k_2076_);
lean_dec_ref_known(v_p_u2081_2057_, 3);
v_isSharedCheck_2107_ = !lean_is_exclusive(v_p_u2082_2058_);
if (v_isSharedCheck_2107_ == 0)
{
lean_object* v_unused_2108_; lean_object* v_unused_2109_; lean_object* v_unused_2110_; 
v_unused_2108_ = lean_ctor_get(v_p_u2082_2058_, 2);
lean_dec(v_unused_2108_);
v_unused_2109_ = lean_ctor_get(v_p_u2082_2058_, 1);
lean_dec(v_unused_2109_);
v_unused_2110_ = lean_ctor_get(v_p_u2082_2058_, 0);
lean_dec(v_unused_2110_);
v___x_2097_ = v_p_u2082_2058_;
v_isShared_2098_ = v_isSharedCheck_2107_;
goto v_resetjp_2096_;
}
else
{
lean_dec(v_p_u2082_2058_);
v___x_2097_ = lean_box(0);
v_isShared_2098_ = v_isSharedCheck_2107_;
goto v_resetjp_2096_;
}
v_resetjp_2096_:
{
lean_object* v_k_2099_; lean_object* v___x_2100_; uint8_t v___x_2101_; 
v_k_2099_ = lean_int_add(v_k_2076_, v_k_2079_);
lean_dec(v_k_2079_);
lean_dec(v_k_2076_);
v___x_2100_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_2101_ = lean_int_dec_eq(v_k_2099_, v___x_2100_);
if (v___x_2101_ == 0)
{
lean_object* v___x_2102_; lean_object* v___x_2104_; 
v___x_2102_ = l_Lean_Grind_CommRing_Poly_combine_go(v_n_2083_, v_p_2078_, v_p_2081_);
if (v_isShared_2098_ == 0)
{
lean_ctor_set(v___x_2097_, 2, v___x_2102_);
lean_ctor_set(v___x_2097_, 1, v_v_2077_);
lean_ctor_set(v___x_2097_, 0, v_k_2099_);
v___x_2104_ = v___x_2097_;
goto v_reusejp_2103_;
}
else
{
lean_object* v_reuseFailAlloc_2105_; 
v_reuseFailAlloc_2105_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2105_, 0, v_k_2099_);
lean_ctor_set(v_reuseFailAlloc_2105_, 1, v_v_2077_);
lean_ctor_set(v_reuseFailAlloc_2105_, 2, v___x_2102_);
v___x_2104_ = v_reuseFailAlloc_2105_;
goto v_reusejp_2103_;
}
v_reusejp_2103_:
{
return v___x_2104_;
}
}
else
{
lean_dec(v_k_2099_);
lean_del_object(v___x_2097_);
lean_dec(v_v_2077_);
v_fuel_2056_ = v_n_2083_;
v_p_u2081_2057_ = v_p_2078_;
v_p_u2082_2058_ = v_p_2081_;
goto _start;
}
}
}
case 2:
{
lean_object* v___x_2112_; uint8_t v_isShared_2113_; uint8_t v_isSharedCheck_2118_; 
lean_inc_ref(v_p_2078_);
lean_inc(v_v_2077_);
lean_inc(v_k_2076_);
v_isSharedCheck_2118_ = !lean_is_exclusive(v_p_u2081_2057_);
if (v_isSharedCheck_2118_ == 0)
{
lean_object* v_unused_2119_; lean_object* v_unused_2120_; lean_object* v_unused_2121_; 
v_unused_2119_ = lean_ctor_get(v_p_u2081_2057_, 2);
lean_dec(v_unused_2119_);
v_unused_2120_ = lean_ctor_get(v_p_u2081_2057_, 1);
lean_dec(v_unused_2120_);
v_unused_2121_ = lean_ctor_get(v_p_u2081_2057_, 0);
lean_dec(v_unused_2121_);
v___x_2112_ = v_p_u2081_2057_;
v_isShared_2113_ = v_isSharedCheck_2118_;
goto v_resetjp_2111_;
}
else
{
lean_dec(v_p_u2081_2057_);
v___x_2112_ = lean_box(0);
v_isShared_2113_ = v_isSharedCheck_2118_;
goto v_resetjp_2111_;
}
v_resetjp_2111_:
{
lean_object* v___x_2114_; lean_object* v___x_2116_; 
v___x_2114_ = l_Lean_Grind_CommRing_Poly_combine_go(v_n_2083_, v_p_2078_, v_p_u2082_2058_);
if (v_isShared_2113_ == 0)
{
lean_ctor_set(v___x_2112_, 2, v___x_2114_);
v___x_2116_ = v___x_2112_;
goto v_reusejp_2115_;
}
else
{
lean_object* v_reuseFailAlloc_2117_; 
v_reuseFailAlloc_2117_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2117_, 0, v_k_2076_);
lean_ctor_set(v_reuseFailAlloc_2117_, 1, v_v_2077_);
lean_ctor_set(v_reuseFailAlloc_2117_, 2, v___x_2114_);
v___x_2116_ = v_reuseFailAlloc_2117_;
goto v_reusejp_2115_;
}
v_reusejp_2115_:
{
return v___x_2116_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_combine(lean_object* v_p_u2081_2122_, lean_object* v_p_u2082_2123_){
_start:
{
lean_object* v___x_2124_; lean_object* v___x_2125_; lean_object* v___x_2126_; lean_object* v___x_2127_; lean_object* v___x_2128_; lean_object* v___x_2129_; 
v___x_2124_ = l_Lean_Grind_CommRing_Poly_length(v_p_u2081_2122_);
v___x_2125_ = l_Lean_Grind_CommRing_Poly_length(v_p_u2082_2123_);
v___x_2126_ = lean_nat_add(v___x_2124_, v___x_2125_);
lean_dec(v___x_2125_);
lean_dec(v___x_2124_);
v___x_2127_ = lean_unsigned_to_nat(1u);
v___x_2128_ = lean_nat_add(v___x_2126_, v___x_2127_);
lean_dec(v___x_2126_);
v___x_2129_ = l_Lean_Grind_CommRing_Poly_combine_go(v___x_2128_, v_p_u2081_2122_, v_p_u2082_2123_);
return v___x_2129_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mul_go(lean_object* v_p_u2082_2130_, lean_object* v_p_u2081_2131_, lean_object* v_acc_2132_){
_start:
{
if (lean_ptr_tag(v_p_u2081_2131_) == 0)
{
lean_object* v_k_2133_; lean_object* v___x_2134_; lean_object* v___x_2135_; 
v_k_2133_ = lean_ctor_get(v_p_u2081_2131_, 0);
lean_inc(v_k_2133_);
lean_dec_ref_known(v_p_u2081_2131_, 1);
v___x_2134_ = l_Lean_Grind_CommRing_Poly_mulConst(v_k_2133_, v_p_u2082_2130_);
lean_dec(v_k_2133_);
v___x_2135_ = l_Lean_Grind_CommRing_Poly_combine(v_acc_2132_, v___x_2134_);
return v___x_2135_;
}
else
{
lean_object* v_k_2136_; lean_object* v_v_2137_; lean_object* v_p_2138_; lean_object* v___x_2139_; lean_object* v___x_2140_; 
v_k_2136_ = lean_ctor_get(v_p_u2081_2131_, 0);
lean_inc(v_k_2136_);
v_v_2137_ = lean_ctor_get(v_p_u2081_2131_, 1);
lean_inc(v_v_2137_);
v_p_2138_ = lean_ctor_get(v_p_u2081_2131_, 2);
lean_inc_ref(v_p_2138_);
lean_dec_ref_known(v_p_u2081_2131_, 3);
lean_inc_ref(v_p_u2082_2130_);
v___x_2139_ = l_Lean_Grind_CommRing_Poly_mulMon(v_k_2136_, v_v_2137_, v_p_u2082_2130_);
lean_dec(v_k_2136_);
v___x_2140_ = l_Lean_Grind_CommRing_Poly_combine(v_acc_2132_, v___x_2139_);
v_p_u2081_2131_ = v_p_2138_;
v_acc_2132_ = v___x_2140_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mul(lean_object* v_p_u2081_2142_, lean_object* v_p_u2082_2143_){
_start:
{
lean_object* v___x_2144_; lean_object* v___x_2145_; 
v___x_2144_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
v___x_2145_ = l_Lean_Grind_CommRing_Poly_mul_go(v_p_u2082_2143_, v_p_u2081_2142_, v___x_2144_);
return v___x_2145_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mul__nc_go(lean_object* v_p_u2082_2146_, lean_object* v_p_u2081_2147_, lean_object* v_acc_2148_){
_start:
{
if (lean_ptr_tag(v_p_u2081_2147_) == 0)
{
lean_object* v_k_2149_; lean_object* v___x_2150_; lean_object* v___x_2151_; 
v_k_2149_ = lean_ctor_get(v_p_u2081_2147_, 0);
lean_inc(v_k_2149_);
lean_dec_ref_known(v_p_u2081_2147_, 1);
v___x_2150_ = l_Lean_Grind_CommRing_Poly_mulConst(v_k_2149_, v_p_u2082_2146_);
lean_dec(v_k_2149_);
v___x_2151_ = l_Lean_Grind_CommRing_Poly_combine(v_acc_2148_, v___x_2150_);
return v___x_2151_;
}
else
{
lean_object* v_k_2152_; lean_object* v_v_2153_; lean_object* v_p_2154_; lean_object* v___x_2155_; lean_object* v___x_2156_; 
v_k_2152_ = lean_ctor_get(v_p_u2081_2147_, 0);
lean_inc(v_k_2152_);
v_v_2153_ = lean_ctor_get(v_p_u2081_2147_, 1);
lean_inc(v_v_2153_);
v_p_2154_ = lean_ctor_get(v_p_u2081_2147_, 2);
lean_inc_ref(v_p_2154_);
lean_dec_ref_known(v_p_u2081_2147_, 3);
lean_inc_ref(v_p_u2082_2146_);
v___x_2155_ = l_Lean_Grind_CommRing_Poly_mulMon__nc(v_k_2152_, v_v_2153_, v_p_u2082_2146_);
lean_dec(v_k_2152_);
v___x_2156_ = l_Lean_Grind_CommRing_Poly_combine(v_acc_2148_, v___x_2155_);
v_p_u2081_2147_ = v_p_2154_;
v_acc_2148_ = v___x_2156_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mul__nc(lean_object* v_p_u2081_2158_, lean_object* v_p_u2082_2159_){
_start:
{
lean_object* v___x_2160_; lean_object* v___x_2161_; 
v___x_2160_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
v___x_2161_ = l_Lean_Grind_CommRing_Poly_mul__nc_go(v_p_u2082_2159_, v_p_u2081_2158_, v___x_2160_);
return v___x_2161_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_Poly_pow___closed__0(void){
_start:
{
lean_object* v___x_2162_; lean_object* v___x_2163_; 
v___x_2162_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___x_2163_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2163_, 0, v___x_2162_);
return v___x_2163_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_pow(lean_object* v_p_2164_, lean_object* v_k_2165_){
_start:
{
lean_object* v_zero_2166_; uint8_t v_isZero_2167_; 
v_zero_2166_ = lean_unsigned_to_nat(0u);
v_isZero_2167_ = lean_nat_dec_eq(v_k_2165_, v_zero_2166_);
if (v_isZero_2167_ == 1)
{
lean_object* v___x_2168_; 
lean_dec_ref(v_p_2164_);
v___x_2168_ = lean_obj_once(&l_Lean_Grind_CommRing_Poly_pow___closed__0, &l_Lean_Grind_CommRing_Poly_pow___closed__0_once, _init_l_Lean_Grind_CommRing_Poly_pow___closed__0);
return v___x_2168_;
}
else
{
lean_object* v_one_2169_; lean_object* v_n_2170_; uint8_t v___x_2171_; 
v_one_2169_ = lean_unsigned_to_nat(1u);
v_n_2170_ = lean_nat_sub(v_k_2165_, v_one_2169_);
v___x_2171_ = lean_nat_dec_eq(v_n_2170_, v_zero_2166_);
if (v___x_2171_ == 0)
{
lean_object* v___x_2172_; lean_object* v___x_2173_; 
lean_inc_ref(v_p_2164_);
v___x_2172_ = l_Lean_Grind_CommRing_Poly_pow(v_p_2164_, v_n_2170_);
lean_dec(v_n_2170_);
v___x_2173_ = l_Lean_Grind_CommRing_Poly_mul(v_p_2164_, v___x_2172_);
return v___x_2173_;
}
else
{
lean_dec(v_n_2170_);
return v_p_2164_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_pow___boxed(lean_object* v_p_2174_, lean_object* v_k_2175_){
_start:
{
lean_object* v_res_2176_; 
v_res_2176_ = l_Lean_Grind_CommRing_Poly_pow(v_p_2174_, v_k_2175_);
lean_dec(v_k_2175_);
return v_res_2176_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_pow__nc(lean_object* v_p_2177_, lean_object* v_k_2178_){
_start:
{
lean_object* v_zero_2179_; uint8_t v_isZero_2180_; 
v_zero_2179_ = lean_unsigned_to_nat(0u);
v_isZero_2180_ = lean_nat_dec_eq(v_k_2178_, v_zero_2179_);
if (v_isZero_2180_ == 1)
{
lean_object* v___x_2181_; 
lean_dec_ref(v_p_2177_);
v___x_2181_ = lean_obj_once(&l_Lean_Grind_CommRing_Poly_pow___closed__0, &l_Lean_Grind_CommRing_Poly_pow___closed__0_once, _init_l_Lean_Grind_CommRing_Poly_pow___closed__0);
return v___x_2181_;
}
else
{
lean_object* v_one_2182_; lean_object* v_n_2183_; uint8_t v___x_2184_; 
v_one_2182_ = lean_unsigned_to_nat(1u);
v_n_2183_ = lean_nat_sub(v_k_2178_, v_one_2182_);
v___x_2184_ = lean_nat_dec_eq(v_n_2183_, v_zero_2179_);
if (v___x_2184_ == 0)
{
lean_object* v___x_2185_; lean_object* v___x_2186_; 
lean_inc_ref(v_p_2177_);
v___x_2185_ = l_Lean_Grind_CommRing_Poly_pow__nc(v_p_2177_, v_n_2183_);
lean_dec(v_n_2183_);
v___x_2186_ = l_Lean_Grind_CommRing_Poly_mul__nc(v___x_2185_, v_p_2177_);
return v___x_2186_;
}
else
{
lean_dec(v_n_2183_);
return v_p_2177_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_pow__nc___boxed(lean_object* v_p_2187_, lean_object* v_k_2188_){
_start:
{
lean_object* v_res_2189_; 
v_res_2189_ = l_Lean_Grind_CommRing_Poly_pow__nc(v_p_2187_, v_k_2188_);
lean_dec(v_k_2188_);
return v_res_2189_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_Expr_toPoly___closed__0(void){
_start:
{
lean_object* v___x_2190_; lean_object* v___x_2191_; 
v___x_2190_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___x_2191_ = lean_int_neg(v___x_2190_);
return v___x_2191_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_toPoly(lean_object* v_x_2192_){
_start:
{
switch(lean_ptr_tag(v_x_2192_))
{
case 0:
{
lean_object* v_k_2193_; lean_object* v___x_2195_; uint8_t v_isShared_2196_; uint8_t v_isSharedCheck_2200_; 
v_k_2193_ = lean_ctor_get(v_x_2192_, 0);
v_isSharedCheck_2200_ = !lean_is_exclusive(v_x_2192_);
if (v_isSharedCheck_2200_ == 0)
{
v___x_2195_ = v_x_2192_;
v_isShared_2196_ = v_isSharedCheck_2200_;
goto v_resetjp_2194_;
}
else
{
lean_inc(v_k_2193_);
lean_dec(v_x_2192_);
v___x_2195_ = lean_box(0);
v_isShared_2196_ = v_isSharedCheck_2200_;
goto v_resetjp_2194_;
}
v_resetjp_2194_:
{
lean_object* v___x_2198_; 
if (v_isShared_2196_ == 0)
{
v___x_2198_ = v___x_2195_;
goto v_reusejp_2197_;
}
else
{
lean_object* v_reuseFailAlloc_2199_; 
v_reuseFailAlloc_2199_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2199_, 0, v_k_2193_);
v___x_2198_ = v_reuseFailAlloc_2199_;
goto v_reusejp_2197_;
}
v_reusejp_2197_:
{
return v___x_2198_;
}
}
}
case 1:
{
lean_object* v_k_2201_; lean_object* v___x_2203_; uint8_t v_isShared_2204_; uint8_t v_isSharedCheck_2209_; 
v_k_2201_ = lean_ctor_get(v_x_2192_, 0);
v_isSharedCheck_2209_ = !lean_is_exclusive(v_x_2192_);
if (v_isSharedCheck_2209_ == 0)
{
v___x_2203_ = v_x_2192_;
v_isShared_2204_ = v_isSharedCheck_2209_;
goto v_resetjp_2202_;
}
else
{
lean_inc(v_k_2201_);
lean_dec(v_x_2192_);
v___x_2203_ = lean_box(0);
v_isShared_2204_ = v_isSharedCheck_2209_;
goto v_resetjp_2202_;
}
v_resetjp_2202_:
{
lean_object* v___x_2205_; lean_object* v___x_2207_; 
v___x_2205_ = lean_nat_to_int(v_k_2201_);
if (v_isShared_2204_ == 0)
{
lean_ctor_set_tag(v___x_2203_, 0);
lean_ctor_set(v___x_2203_, 0, v___x_2205_);
v___x_2207_ = v___x_2203_;
goto v_reusejp_2206_;
}
else
{
lean_object* v_reuseFailAlloc_2208_; 
v_reuseFailAlloc_2208_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2208_, 0, v___x_2205_);
v___x_2207_ = v_reuseFailAlloc_2208_;
goto v_reusejp_2206_;
}
v_reusejp_2206_:
{
return v___x_2207_;
}
}
}
case 2:
{
lean_object* v_k_2210_; lean_object* v___x_2212_; uint8_t v_isShared_2213_; uint8_t v_isSharedCheck_2217_; 
v_k_2210_ = lean_ctor_get(v_x_2192_, 0);
v_isSharedCheck_2217_ = !lean_is_exclusive(v_x_2192_);
if (v_isSharedCheck_2217_ == 0)
{
v___x_2212_ = v_x_2192_;
v_isShared_2213_ = v_isSharedCheck_2217_;
goto v_resetjp_2211_;
}
else
{
lean_inc(v_k_2210_);
lean_dec(v_x_2192_);
v___x_2212_ = lean_box(0);
v_isShared_2213_ = v_isSharedCheck_2217_;
goto v_resetjp_2211_;
}
v_resetjp_2211_:
{
lean_object* v___x_2215_; 
if (v_isShared_2213_ == 0)
{
lean_ctor_set_tag(v___x_2212_, 0);
v___x_2215_ = v___x_2212_;
goto v_reusejp_2214_;
}
else
{
lean_object* v_reuseFailAlloc_2216_; 
v_reuseFailAlloc_2216_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2216_, 0, v_k_2210_);
v___x_2215_ = v_reuseFailAlloc_2216_;
goto v_reusejp_2214_;
}
v_reusejp_2214_:
{
return v___x_2215_;
}
}
}
case 3:
{
lean_object* v_i_2218_; lean_object* v___x_2219_; 
v_i_2218_ = lean_ctor_get(v_x_2192_, 0);
lean_inc(v_i_2218_);
lean_dec_ref_known(v_x_2192_, 1);
v___x_2219_ = l_Lean_Grind_CommRing_Poly_ofVar(v_i_2218_);
return v___x_2219_;
}
case 4:
{
lean_object* v_a_2220_; lean_object* v___x_2221_; lean_object* v___x_2222_; lean_object* v___x_2223_; 
v_a_2220_ = lean_ctor_get(v_x_2192_, 0);
lean_inc_ref(v_a_2220_);
lean_dec_ref_known(v_x_2192_, 1);
v___x_2221_ = lean_obj_once(&l_Lean_Grind_CommRing_Expr_toPoly___closed__0, &l_Lean_Grind_CommRing_Expr_toPoly___closed__0_once, _init_l_Lean_Grind_CommRing_Expr_toPoly___closed__0);
v___x_2222_ = l_Lean_Grind_CommRing_Expr_toPoly(v_a_2220_);
v___x_2223_ = l_Lean_Grind_CommRing_Poly_mulConst(v___x_2221_, v___x_2222_);
return v___x_2223_;
}
case 5:
{
lean_object* v_a_2224_; lean_object* v_b_2225_; lean_object* v___x_2226_; lean_object* v___x_2227_; lean_object* v___x_2228_; 
v_a_2224_ = lean_ctor_get(v_x_2192_, 0);
lean_inc_ref(v_a_2224_);
v_b_2225_ = lean_ctor_get(v_x_2192_, 1);
lean_inc_ref(v_b_2225_);
lean_dec_ref_known(v_x_2192_, 2);
v___x_2226_ = l_Lean_Grind_CommRing_Expr_toPoly(v_a_2224_);
v___x_2227_ = l_Lean_Grind_CommRing_Expr_toPoly(v_b_2225_);
v___x_2228_ = l_Lean_Grind_CommRing_Poly_combine(v___x_2226_, v___x_2227_);
return v___x_2228_;
}
case 6:
{
lean_object* v_a_2229_; lean_object* v_b_2230_; lean_object* v___x_2231_; lean_object* v___x_2232_; lean_object* v___x_2233_; lean_object* v___x_2234_; lean_object* v___x_2235_; 
v_a_2229_ = lean_ctor_get(v_x_2192_, 0);
lean_inc_ref(v_a_2229_);
v_b_2230_ = lean_ctor_get(v_x_2192_, 1);
lean_inc_ref(v_b_2230_);
lean_dec_ref_known(v_x_2192_, 2);
v___x_2231_ = l_Lean_Grind_CommRing_Expr_toPoly(v_a_2229_);
v___x_2232_ = lean_obj_once(&l_Lean_Grind_CommRing_Expr_toPoly___closed__0, &l_Lean_Grind_CommRing_Expr_toPoly___closed__0_once, _init_l_Lean_Grind_CommRing_Expr_toPoly___closed__0);
v___x_2233_ = l_Lean_Grind_CommRing_Expr_toPoly(v_b_2230_);
v___x_2234_ = l_Lean_Grind_CommRing_Poly_mulConst(v___x_2232_, v___x_2233_);
v___x_2235_ = l_Lean_Grind_CommRing_Poly_combine(v___x_2231_, v___x_2234_);
return v___x_2235_;
}
case 7:
{
lean_object* v_a_2236_; lean_object* v_b_2237_; lean_object* v___x_2238_; lean_object* v___x_2239_; lean_object* v___x_2240_; 
v_a_2236_ = lean_ctor_get(v_x_2192_, 0);
lean_inc_ref(v_a_2236_);
v_b_2237_ = lean_ctor_get(v_x_2192_, 1);
lean_inc_ref(v_b_2237_);
lean_dec_ref_known(v_x_2192_, 2);
v___x_2238_ = l_Lean_Grind_CommRing_Expr_toPoly(v_a_2236_);
v___x_2239_ = l_Lean_Grind_CommRing_Expr_toPoly(v_b_2237_);
v___x_2240_ = l_Lean_Grind_CommRing_Poly_mul(v___x_2238_, v___x_2239_);
return v___x_2240_;
}
case 8:
{
lean_object* v_a_2241_; lean_object* v_k_2242_; lean_object* v___x_2244_; uint8_t v_isShared_2245_; uint8_t v_isSharedCheck_2274_; 
v_a_2241_ = lean_ctor_get(v_x_2192_, 0);
v_k_2242_ = lean_ctor_get(v_x_2192_, 1);
v_isSharedCheck_2274_ = !lean_is_exclusive(v_x_2192_);
if (v_isSharedCheck_2274_ == 0)
{
v___x_2244_ = v_x_2192_;
v_isShared_2245_ = v_isSharedCheck_2274_;
goto v_resetjp_2243_;
}
else
{
lean_inc(v_k_2242_);
lean_inc(v_a_2241_);
lean_dec(v_x_2192_);
v___x_2244_ = lean_box(0);
v_isShared_2245_ = v_isSharedCheck_2274_;
goto v_resetjp_2243_;
}
v_resetjp_2243_:
{
lean_object* v_n_2247_; lean_object* v___x_2250_; uint8_t v___x_2251_; 
v___x_2250_ = lean_unsigned_to_nat(0u);
v___x_2251_ = lean_nat_dec_eq(v_k_2242_, v___x_2250_);
if (v___x_2251_ == 0)
{
switch(lean_ptr_tag(v_a_2241_))
{
case 0:
{
lean_object* v_k_2252_; 
lean_del_object(v___x_2244_);
v_k_2252_ = lean_ctor_get(v_a_2241_, 0);
lean_inc(v_k_2252_);
lean_dec_ref_known(v_a_2241_, 1);
v_n_2247_ = v_k_2252_;
goto v___jp_2246_;
}
case 1:
{
lean_object* v_k_2253_; lean_object* v___x_2255_; uint8_t v_isShared_2256_; uint8_t v_isSharedCheck_2262_; 
lean_del_object(v___x_2244_);
v_k_2253_ = lean_ctor_get(v_a_2241_, 0);
v_isSharedCheck_2262_ = !lean_is_exclusive(v_a_2241_);
if (v_isSharedCheck_2262_ == 0)
{
v___x_2255_ = v_a_2241_;
v_isShared_2256_ = v_isSharedCheck_2262_;
goto v_resetjp_2254_;
}
else
{
lean_inc(v_k_2253_);
lean_dec(v_a_2241_);
v___x_2255_ = lean_box(0);
v_isShared_2256_ = v_isSharedCheck_2262_;
goto v_resetjp_2254_;
}
v_resetjp_2254_:
{
lean_object* v___x_2257_; lean_object* v___x_2258_; lean_object* v___x_2260_; 
v___x_2257_ = lean_nat_to_int(v_k_2253_);
v___x_2258_ = l_Int_pow(v___x_2257_, v_k_2242_);
lean_dec(v_k_2242_);
lean_dec(v___x_2257_);
if (v_isShared_2256_ == 0)
{
lean_ctor_set_tag(v___x_2255_, 0);
lean_ctor_set(v___x_2255_, 0, v___x_2258_);
v___x_2260_ = v___x_2255_;
goto v_reusejp_2259_;
}
else
{
lean_object* v_reuseFailAlloc_2261_; 
v_reuseFailAlloc_2261_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2261_, 0, v___x_2258_);
v___x_2260_ = v_reuseFailAlloc_2261_;
goto v_reusejp_2259_;
}
v_reusejp_2259_:
{
return v___x_2260_;
}
}
}
case 2:
{
lean_object* v_k_2263_; 
lean_del_object(v___x_2244_);
v_k_2263_ = lean_ctor_get(v_a_2241_, 0);
lean_inc(v_k_2263_);
lean_dec_ref_known(v_a_2241_, 1);
v_n_2247_ = v_k_2263_;
goto v___jp_2246_;
}
case 3:
{
lean_object* v_i_2264_; lean_object* v___x_2266_; 
v_i_2264_ = lean_ctor_get(v_a_2241_, 0);
lean_inc(v_i_2264_);
lean_dec_ref_known(v_a_2241_, 1);
if (v_isShared_2245_ == 0)
{
lean_ctor_set_tag(v___x_2244_, 0);
lean_ctor_set(v___x_2244_, 0, v_i_2264_);
v___x_2266_ = v___x_2244_;
goto v_reusejp_2265_;
}
else
{
lean_object* v_reuseFailAlloc_2270_; 
v_reuseFailAlloc_2270_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2270_, 0, v_i_2264_);
lean_ctor_set(v_reuseFailAlloc_2270_, 1, v_k_2242_);
v___x_2266_ = v_reuseFailAlloc_2270_;
goto v_reusejp_2265_;
}
v_reusejp_2265_:
{
lean_object* v___x_2267_; lean_object* v___x_2268_; lean_object* v___x_2269_; 
v___x_2267_ = lean_box(0);
v___x_2268_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2268_, 0, v___x_2266_);
lean_ctor_set(v___x_2268_, 1, v___x_2267_);
v___x_2269_ = l_Lean_Grind_CommRing_Poly_ofMon(v___x_2268_);
return v___x_2269_;
}
}
default: 
{
lean_object* v___x_2271_; lean_object* v___x_2272_; 
lean_del_object(v___x_2244_);
v___x_2271_ = l_Lean_Grind_CommRing_Expr_toPoly(v_a_2241_);
v___x_2272_ = l_Lean_Grind_CommRing_Poly_pow(v___x_2271_, v_k_2242_);
lean_dec(v_k_2242_);
return v___x_2272_;
}
}
}
else
{
lean_object* v___x_2273_; 
lean_del_object(v___x_2244_);
lean_dec(v_k_2242_);
lean_dec_ref(v_a_2241_);
v___x_2273_ = lean_obj_once(&l_Lean_Grind_CommRing_Poly_pow___closed__0, &l_Lean_Grind_CommRing_Poly_pow___closed__0_once, _init_l_Lean_Grind_CommRing_Poly_pow___closed__0);
return v___x_2273_;
}
v___jp_2246_:
{
lean_object* v___x_2248_; lean_object* v___x_2249_; 
v___x_2248_ = l_Int_pow(v_n_2247_, v_k_2242_);
lean_dec(v_k_2242_);
lean_dec(v_n_2247_);
v___x_2249_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2249_, 0, v___x_2248_);
return v___x_2249_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_degreeOf(lean_object* v_m_2275_, lean_object* v_x_2276_){
_start:
{
if (!lean_is_scalar(v_m_2275_))
{
lean_object* v_p_2278_; lean_object* v_m_2279_; lean_object* v_x_2280_; lean_object* v_k_2281_; uint8_t v___x_2282_; 
v_p_2278_ = lean_ctor_get(v_m_2275_, 0);
v_m_2279_ = lean_ctor_get(v_m_2275_, 1);
v_x_2280_ = lean_ctor_get(v_p_2278_, 0);
v_k_2281_ = lean_ctor_get(v_p_2278_, 1);
v___x_2282_ = lean_nat_dec_eq(v_x_2280_, v_x_2276_);
if (v___x_2282_ == 0)
{
v_m_2275_ = v_m_2279_;
goto _start;
}
else
{
lean_inc(v_k_2281_);
return v_k_2281_;
}
}
else
{
lean_object* v___x_2277_; 
v___x_2277_ = lean_unsigned_to_nat(0u);
return v___x_2277_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_degreeOf___boxed(lean_object* v_m_2284_, lean_object* v_x_2285_){
_start:
{
lean_object* v_res_2286_; 
v_res_2286_ = l_Lean_Grind_CommRing_Mon_degreeOf(v_m_2284_, v_x_2285_);
lean_dec(v_x_2285_);
lean_dec(v_m_2284_);
return v_res_2286_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_cancelVar(lean_object* v_m_2287_, lean_object* v_x_2288_){
_start:
{
if (!lean_is_scalar(v_m_2287_))
{
lean_object* v_p_2289_; lean_object* v_m_2290_; lean_object* v___x_2292_; uint8_t v_isShared_2293_; uint8_t v_isSharedCheck_2300_; 
v_p_2289_ = lean_ctor_get(v_m_2287_, 0);
v_m_2290_ = lean_ctor_get(v_m_2287_, 1);
v_isSharedCheck_2300_ = !lean_is_exclusive(v_m_2287_);
if (v_isSharedCheck_2300_ == 0)
{
v___x_2292_ = v_m_2287_;
v_isShared_2293_ = v_isSharedCheck_2300_;
goto v_resetjp_2291_;
}
else
{
lean_inc(v_m_2290_);
lean_inc(v_p_2289_);
lean_dec(v_m_2287_);
v___x_2292_ = lean_box(0);
v_isShared_2293_ = v_isSharedCheck_2300_;
goto v_resetjp_2291_;
}
v_resetjp_2291_:
{
lean_object* v_x_2294_; uint8_t v___x_2295_; 
v_x_2294_ = lean_ctor_get(v_p_2289_, 0);
v___x_2295_ = lean_nat_dec_eq(v_x_2294_, v_x_2288_);
if (v___x_2295_ == 0)
{
lean_object* v___x_2296_; lean_object* v___x_2298_; 
v___x_2296_ = l_Lean_Grind_CommRing_Mon_cancelVar(v_m_2290_, v_x_2288_);
if (v_isShared_2293_ == 0)
{
lean_ctor_set(v___x_2292_, 1, v___x_2296_);
v___x_2298_ = v___x_2292_;
goto v_reusejp_2297_;
}
else
{
lean_object* v_reuseFailAlloc_2299_; 
v_reuseFailAlloc_2299_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2299_, 0, v_p_2289_);
lean_ctor_set(v_reuseFailAlloc_2299_, 1, v___x_2296_);
v___x_2298_ = v_reuseFailAlloc_2299_;
goto v_reusejp_2297_;
}
v_reusejp_2297_:
{
return v___x_2298_;
}
}
else
{
lean_del_object(v___x_2292_);
lean_dec_ref(v_p_2289_);
return v_m_2290_;
}
}
}
else
{
return v_m_2287_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_cancelVar___boxed(lean_object* v_m_2301_, lean_object* v_x_2302_){
_start:
{
lean_object* v_res_2303_; 
v_res_2303_ = l_Lean_Grind_CommRing_Mon_cancelVar(v_m_2301_, v_x_2302_);
lean_dec(v_x_2302_);
return v_res_2303_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_cancelVar_x27(lean_object* v_c_2304_, lean_object* v_x_2305_, lean_object* v_p_2306_, lean_object* v_acc_2307_){
_start:
{
if (lean_ptr_tag(v_p_2306_) == 0)
{
lean_object* v_k_2308_; lean_object* v___x_2309_; 
v_k_2308_ = lean_ctor_get(v_p_2306_, 0);
lean_inc(v_k_2308_);
lean_dec_ref_known(v_p_2306_, 1);
v___x_2309_ = l_Lean_Grind_CommRing_Poly_addConst(v_acc_2307_, v_k_2308_);
lean_dec(v_k_2308_);
return v___x_2309_;
}
else
{
lean_object* v_k_2310_; lean_object* v_v_2311_; lean_object* v_p_2312_; lean_object* v_n_2316_; lean_object* v___x_2317_; uint8_t v___x_2318_; 
v_k_2310_ = lean_ctor_get(v_p_2306_, 0);
lean_inc(v_k_2310_);
v_v_2311_ = lean_ctor_get(v_p_2306_, 1);
lean_inc(v_v_2311_);
v_p_2312_ = lean_ctor_get(v_p_2306_, 2);
lean_inc_ref(v_p_2312_);
lean_dec_ref_known(v_p_2306_, 3);
v_n_2316_ = l_Lean_Grind_CommRing_Mon_degreeOf(v_v_2311_, v_x_2305_);
v___x_2317_ = lean_unsigned_to_nat(0u);
v___x_2318_ = lean_nat_dec_lt(v___x_2317_, v_n_2316_);
if (v___x_2318_ == 0)
{
lean_dec(v_n_2316_);
goto v___jp_2313_;
}
else
{
lean_object* v___x_2319_; lean_object* v___x_2320_; lean_object* v___x_2321_; uint8_t v___x_2322_; 
v___x_2319_ = l_Int_pow(v_c_2304_, v_n_2316_);
lean_dec(v_n_2316_);
v___x_2320_ = lean_int_emod(v_k_2310_, v___x_2319_);
v___x_2321_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_2322_ = lean_int_dec_eq(v___x_2320_, v___x_2321_);
lean_dec(v___x_2320_);
if (v___x_2322_ == 0)
{
lean_dec(v___x_2319_);
goto v___jp_2313_;
}
else
{
lean_object* v___x_2323_; lean_object* v___x_2324_; lean_object* v___x_2325_; 
v___x_2323_ = lean_int_ediv(v_k_2310_, v___x_2319_);
lean_dec(v___x_2319_);
lean_dec(v_k_2310_);
v___x_2324_ = l_Lean_Grind_CommRing_Mon_cancelVar(v_v_2311_, v_x_2305_);
v___x_2325_ = l_Lean_Grind_CommRing_Poly_insert(v___x_2323_, v___x_2324_, v_acc_2307_);
v_p_2306_ = v_p_2312_;
v_acc_2307_ = v___x_2325_;
goto _start;
}
}
v___jp_2313_:
{
lean_object* v___x_2314_; 
v___x_2314_ = l_Lean_Grind_CommRing_Poly_insert(v_k_2310_, v_v_2311_, v_acc_2307_);
v_p_2306_ = v_p_2312_;
v_acc_2307_ = v___x_2314_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_cancelVar_x27___boxed(lean_object* v_c_2327_, lean_object* v_x_2328_, lean_object* v_p_2329_, lean_object* v_acc_2330_){
_start:
{
lean_object* v_res_2331_; 
v_res_2331_ = l_Lean_Grind_CommRing_Poly_cancelVar_x27(v_c_2327_, v_x_2328_, v_p_2329_, v_acc_2330_);
lean_dec(v_x_2328_);
lean_dec(v_c_2327_);
return v_res_2331_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_cancelVar(lean_object* v_c_2332_, lean_object* v_x_2333_, lean_object* v_p_2334_){
_start:
{
lean_object* v___x_2335_; lean_object* v___x_2336_; 
v___x_2335_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
v___x_2336_ = l_Lean_Grind_CommRing_Poly_cancelVar_x27(v_c_2332_, v_x_2333_, v_p_2334_, v___x_2335_);
return v___x_2336_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_cancelVar___boxed(lean_object* v_c_2337_, lean_object* v_x_2338_, lean_object* v_p_2339_){
_start:
{
lean_object* v_res_2340_; 
v_res_2340_ = l_Lean_Grind_CommRing_Poly_cancelVar(v_c_2337_, v_x_2338_, v_p_2339_);
lean_dec(v_x_2338_);
lean_dec(v_c_2337_);
return v_res_2340_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_gcdCoeffs_go(lean_object* v_p_2341_, lean_object* v_acc_2342_){
_start:
{
lean_object* v___x_2343_; uint8_t v___x_2344_; 
v___x_2343_ = lean_unsigned_to_nat(1u);
v___x_2344_ = lean_nat_dec_eq(v_acc_2342_, v___x_2343_);
if (v___x_2344_ == 0)
{
if (lean_ptr_tag(v_p_2341_) == 0)
{
lean_object* v_k_2345_; lean_object* v___x_2346_; lean_object* v___x_2347_; 
v_k_2345_ = lean_ctor_get(v_p_2341_, 0);
v___x_2346_ = lean_nat_abs(v_k_2345_);
v___x_2347_ = lean_nat_gcd(v_acc_2342_, v___x_2346_);
lean_dec(v___x_2346_);
lean_dec(v_acc_2342_);
return v___x_2347_;
}
else
{
lean_object* v_k_2348_; lean_object* v_p_2349_; lean_object* v___x_2350_; lean_object* v___x_2351_; 
v_k_2348_ = lean_ctor_get(v_p_2341_, 0);
v_p_2349_ = lean_ctor_get(v_p_2341_, 2);
v___x_2350_ = lean_nat_abs(v_k_2348_);
v___x_2351_ = lean_nat_gcd(v_acc_2342_, v___x_2350_);
lean_dec(v___x_2350_);
lean_dec(v_acc_2342_);
v_p_2341_ = v_p_2349_;
v_acc_2342_ = v___x_2351_;
goto _start;
}
}
else
{
return v_acc_2342_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_gcdCoeffs_go___boxed(lean_object* v_p_2353_, lean_object* v_acc_2354_){
_start:
{
lean_object* v_res_2355_; 
v_res_2355_ = l_Lean_Grind_CommRing_Poly_gcdCoeffs_go(v_p_2353_, v_acc_2354_);
lean_dec_ref(v_p_2353_);
return v_res_2355_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_gcdCoeffs(lean_object* v_x_2356_){
_start:
{
if (lean_ptr_tag(v_x_2356_) == 0)
{
lean_object* v_k_2357_; lean_object* v___x_2358_; 
v_k_2357_ = lean_ctor_get(v_x_2356_, 0);
v___x_2358_ = lean_nat_abs(v_k_2357_);
return v___x_2358_;
}
else
{
lean_object* v_k_2359_; lean_object* v_p_2360_; lean_object* v___x_2361_; lean_object* v___x_2362_; 
v_k_2359_ = lean_ctor_get(v_x_2356_, 0);
v_p_2360_ = lean_ctor_get(v_x_2356_, 2);
v___x_2361_ = lean_nat_abs(v_k_2359_);
v___x_2362_ = l_Lean_Grind_CommRing_Poly_gcdCoeffs_go(v_p_2360_, v___x_2361_);
return v___x_2362_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_gcdCoeffs___boxed(lean_object* v_x_2363_){
_start:
{
lean_object* v_res_2364_; 
v_res_2364_ = l_Lean_Grind_CommRing_Poly_gcdCoeffs(v_x_2363_);
lean_dec_ref(v_x_2363_);
return v_res_2364_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_divConst(lean_object* v_p_2365_, lean_object* v_a_2366_){
_start:
{
if (lean_ptr_tag(v_p_2365_) == 0)
{
lean_object* v_k_2367_; lean_object* v___x_2369_; uint8_t v_isShared_2370_; uint8_t v_isSharedCheck_2375_; 
v_k_2367_ = lean_ctor_get(v_p_2365_, 0);
v_isSharedCheck_2375_ = !lean_is_exclusive(v_p_2365_);
if (v_isSharedCheck_2375_ == 0)
{
v___x_2369_ = v_p_2365_;
v_isShared_2370_ = v_isSharedCheck_2375_;
goto v_resetjp_2368_;
}
else
{
lean_inc(v_k_2367_);
lean_dec(v_p_2365_);
v___x_2369_ = lean_box(0);
v_isShared_2370_ = v_isSharedCheck_2375_;
goto v_resetjp_2368_;
}
v_resetjp_2368_:
{
lean_object* v___x_2371_; lean_object* v___x_2373_; 
v___x_2371_ = lean_int_ediv(v_k_2367_, v_a_2366_);
lean_dec(v_k_2367_);
if (v_isShared_2370_ == 0)
{
lean_ctor_set(v___x_2369_, 0, v___x_2371_);
v___x_2373_ = v___x_2369_;
goto v_reusejp_2372_;
}
else
{
lean_object* v_reuseFailAlloc_2374_; 
v_reuseFailAlloc_2374_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2374_, 0, v___x_2371_);
v___x_2373_ = v_reuseFailAlloc_2374_;
goto v_reusejp_2372_;
}
v_reusejp_2372_:
{
return v___x_2373_;
}
}
}
else
{
lean_object* v_k_2376_; lean_object* v_v_2377_; lean_object* v_p_2378_; lean_object* v___x_2380_; uint8_t v_isShared_2381_; uint8_t v_isSharedCheck_2387_; 
v_k_2376_ = lean_ctor_get(v_p_2365_, 0);
v_v_2377_ = lean_ctor_get(v_p_2365_, 1);
v_p_2378_ = lean_ctor_get(v_p_2365_, 2);
v_isSharedCheck_2387_ = !lean_is_exclusive(v_p_2365_);
if (v_isSharedCheck_2387_ == 0)
{
v___x_2380_ = v_p_2365_;
v_isShared_2381_ = v_isSharedCheck_2387_;
goto v_resetjp_2379_;
}
else
{
lean_inc(v_p_2378_);
lean_inc(v_v_2377_);
lean_inc(v_k_2376_);
lean_dec(v_p_2365_);
v___x_2380_ = lean_box(0);
v_isShared_2381_ = v_isSharedCheck_2387_;
goto v_resetjp_2379_;
}
v_resetjp_2379_:
{
lean_object* v___x_2382_; lean_object* v___x_2383_; lean_object* v___x_2385_; 
v___x_2382_ = lean_int_ediv(v_k_2376_, v_a_2366_);
lean_dec(v_k_2376_);
v___x_2383_ = l_Lean_Grind_CommRing_Poly_divConst(v_p_2378_, v_a_2366_);
if (v_isShared_2381_ == 0)
{
lean_ctor_set(v___x_2380_, 2, v___x_2383_);
lean_ctor_set(v___x_2380_, 0, v___x_2382_);
v___x_2385_ = v___x_2380_;
goto v_reusejp_2384_;
}
else
{
lean_object* v_reuseFailAlloc_2386_; 
v_reuseFailAlloc_2386_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2386_, 0, v___x_2382_);
lean_ctor_set(v_reuseFailAlloc_2386_, 1, v_v_2377_);
lean_ctor_set(v_reuseFailAlloc_2386_, 2, v___x_2383_);
v___x_2385_ = v_reuseFailAlloc_2386_;
goto v_reusejp_2384_;
}
v_reusejp_2384_:
{
return v___x_2385_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_divConst___boxed(lean_object* v_p_2388_, lean_object* v_a_2389_){
_start:
{
lean_object* v_res_2390_; 
v_res_2390_ = l_Lean_Grind_CommRing_Poly_divConst(v_p_2388_, v_a_2389_);
lean_dec(v_a_2389_);
return v_res_2390_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_maxDegreeOf_go(lean_object* v_x_2391_, lean_object* v_p_2392_, lean_object* v_max_2393_){
_start:
{
if (lean_ptr_tag(v_p_2392_) == 0)
{
return v_max_2393_;
}
else
{
lean_object* v_v_2394_; lean_object* v_p_2395_; lean_object* v___x_2396_; uint8_t v___x_2397_; 
v_v_2394_ = lean_ctor_get(v_p_2392_, 1);
v_p_2395_ = lean_ctor_get(v_p_2392_, 2);
v___x_2396_ = l_Lean_Grind_CommRing_Mon_degreeOf(v_v_2394_, v_x_2391_);
v___x_2397_ = lean_nat_dec_le(v_max_2393_, v___x_2396_);
if (v___x_2397_ == 0)
{
lean_dec(v___x_2396_);
v_p_2392_ = v_p_2395_;
goto _start;
}
else
{
lean_dec(v_max_2393_);
v_p_2392_ = v_p_2395_;
v_max_2393_ = v___x_2396_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_maxDegreeOf_go___boxed(lean_object* v_x_2400_, lean_object* v_p_2401_, lean_object* v_max_2402_){
_start:
{
lean_object* v_res_2403_; 
v_res_2403_ = l_Lean_Grind_CommRing_Poly_maxDegreeOf_go(v_x_2400_, v_p_2401_, v_max_2402_);
lean_dec_ref(v_p_2401_);
lean_dec(v_x_2400_);
return v_res_2403_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_maxDegreeOf(lean_object* v_p_2404_, lean_object* v_x_2405_){
_start:
{
lean_object* v___x_2406_; lean_object* v___x_2407_; 
v___x_2406_ = lean_unsigned_to_nat(0u);
v___x_2407_ = l_Lean_Grind_CommRing_Poly_maxDegreeOf_go(v_x_2405_, v_p_2404_, v___x_2406_);
return v___x_2407_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_maxDegreeOf___boxed(lean_object* v_p_2408_, lean_object* v_x_2409_){
_start:
{
lean_object* v_res_2410_; 
v_res_2410_ = l_Lean_Grind_CommRing_Poly_maxDegreeOf(v_p_2408_, v_x_2409_);
lean_dec(v_x_2409_);
lean_dec_ref(v_p_2408_);
return v_res_2410_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_toPoly__nc(lean_object* v_x_2411_){
_start:
{
switch(lean_ptr_tag(v_x_2411_))
{
case 0:
{
lean_object* v_k_2412_; lean_object* v___x_2414_; uint8_t v_isShared_2415_; uint8_t v_isSharedCheck_2419_; 
v_k_2412_ = lean_ctor_get(v_x_2411_, 0);
v_isSharedCheck_2419_ = !lean_is_exclusive(v_x_2411_);
if (v_isSharedCheck_2419_ == 0)
{
v___x_2414_ = v_x_2411_;
v_isShared_2415_ = v_isSharedCheck_2419_;
goto v_resetjp_2413_;
}
else
{
lean_inc(v_k_2412_);
lean_dec(v_x_2411_);
v___x_2414_ = lean_box(0);
v_isShared_2415_ = v_isSharedCheck_2419_;
goto v_resetjp_2413_;
}
v_resetjp_2413_:
{
lean_object* v___x_2417_; 
if (v_isShared_2415_ == 0)
{
v___x_2417_ = v___x_2414_;
goto v_reusejp_2416_;
}
else
{
lean_object* v_reuseFailAlloc_2418_; 
v_reuseFailAlloc_2418_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2418_, 0, v_k_2412_);
v___x_2417_ = v_reuseFailAlloc_2418_;
goto v_reusejp_2416_;
}
v_reusejp_2416_:
{
return v___x_2417_;
}
}
}
case 1:
{
lean_object* v_k_2420_; lean_object* v___x_2422_; uint8_t v_isShared_2423_; uint8_t v_isSharedCheck_2428_; 
v_k_2420_ = lean_ctor_get(v_x_2411_, 0);
v_isSharedCheck_2428_ = !lean_is_exclusive(v_x_2411_);
if (v_isSharedCheck_2428_ == 0)
{
v___x_2422_ = v_x_2411_;
v_isShared_2423_ = v_isSharedCheck_2428_;
goto v_resetjp_2421_;
}
else
{
lean_inc(v_k_2420_);
lean_dec(v_x_2411_);
v___x_2422_ = lean_box(0);
v_isShared_2423_ = v_isSharedCheck_2428_;
goto v_resetjp_2421_;
}
v_resetjp_2421_:
{
lean_object* v___x_2424_; lean_object* v___x_2426_; 
v___x_2424_ = lean_nat_to_int(v_k_2420_);
if (v_isShared_2423_ == 0)
{
lean_ctor_set_tag(v___x_2422_, 0);
lean_ctor_set(v___x_2422_, 0, v___x_2424_);
v___x_2426_ = v___x_2422_;
goto v_reusejp_2425_;
}
else
{
lean_object* v_reuseFailAlloc_2427_; 
v_reuseFailAlloc_2427_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2427_, 0, v___x_2424_);
v___x_2426_ = v_reuseFailAlloc_2427_;
goto v_reusejp_2425_;
}
v_reusejp_2425_:
{
return v___x_2426_;
}
}
}
case 2:
{
lean_object* v_k_2429_; lean_object* v___x_2431_; uint8_t v_isShared_2432_; uint8_t v_isSharedCheck_2436_; 
v_k_2429_ = lean_ctor_get(v_x_2411_, 0);
v_isSharedCheck_2436_ = !lean_is_exclusive(v_x_2411_);
if (v_isSharedCheck_2436_ == 0)
{
v___x_2431_ = v_x_2411_;
v_isShared_2432_ = v_isSharedCheck_2436_;
goto v_resetjp_2430_;
}
else
{
lean_inc(v_k_2429_);
lean_dec(v_x_2411_);
v___x_2431_ = lean_box(0);
v_isShared_2432_ = v_isSharedCheck_2436_;
goto v_resetjp_2430_;
}
v_resetjp_2430_:
{
lean_object* v___x_2434_; 
if (v_isShared_2432_ == 0)
{
lean_ctor_set_tag(v___x_2431_, 0);
v___x_2434_ = v___x_2431_;
goto v_reusejp_2433_;
}
else
{
lean_object* v_reuseFailAlloc_2435_; 
v_reuseFailAlloc_2435_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2435_, 0, v_k_2429_);
v___x_2434_ = v_reuseFailAlloc_2435_;
goto v_reusejp_2433_;
}
v_reusejp_2433_:
{
return v___x_2434_;
}
}
}
case 3:
{
lean_object* v_i_2437_; lean_object* v___x_2438_; 
v_i_2437_ = lean_ctor_get(v_x_2411_, 0);
lean_inc(v_i_2437_);
lean_dec_ref_known(v_x_2411_, 1);
v___x_2438_ = l_Lean_Grind_CommRing_Poly_ofVar(v_i_2437_);
return v___x_2438_;
}
case 4:
{
lean_object* v_a_2439_; lean_object* v___x_2440_; lean_object* v___x_2441_; lean_object* v___x_2442_; 
v_a_2439_ = lean_ctor_get(v_x_2411_, 0);
lean_inc_ref(v_a_2439_);
lean_dec_ref_known(v_x_2411_, 1);
v___x_2440_ = lean_obj_once(&l_Lean_Grind_CommRing_Expr_toPoly___closed__0, &l_Lean_Grind_CommRing_Expr_toPoly___closed__0_once, _init_l_Lean_Grind_CommRing_Expr_toPoly___closed__0);
v___x_2441_ = l_Lean_Grind_CommRing_Expr_toPoly__nc(v_a_2439_);
v___x_2442_ = l_Lean_Grind_CommRing_Poly_mulConst(v___x_2440_, v___x_2441_);
return v___x_2442_;
}
case 5:
{
lean_object* v_a_2443_; lean_object* v_b_2444_; lean_object* v___x_2445_; lean_object* v___x_2446_; lean_object* v___x_2447_; 
v_a_2443_ = lean_ctor_get(v_x_2411_, 0);
lean_inc_ref(v_a_2443_);
v_b_2444_ = lean_ctor_get(v_x_2411_, 1);
lean_inc_ref(v_b_2444_);
lean_dec_ref_known(v_x_2411_, 2);
v___x_2445_ = l_Lean_Grind_CommRing_Expr_toPoly__nc(v_a_2443_);
v___x_2446_ = l_Lean_Grind_CommRing_Expr_toPoly__nc(v_b_2444_);
v___x_2447_ = l_Lean_Grind_CommRing_Poly_combine(v___x_2445_, v___x_2446_);
return v___x_2447_;
}
case 6:
{
lean_object* v_a_2448_; lean_object* v_b_2449_; lean_object* v___x_2450_; lean_object* v___x_2451_; lean_object* v___x_2452_; lean_object* v___x_2453_; lean_object* v___x_2454_; 
v_a_2448_ = lean_ctor_get(v_x_2411_, 0);
lean_inc_ref(v_a_2448_);
v_b_2449_ = lean_ctor_get(v_x_2411_, 1);
lean_inc_ref(v_b_2449_);
lean_dec_ref_known(v_x_2411_, 2);
v___x_2450_ = l_Lean_Grind_CommRing_Expr_toPoly__nc(v_a_2448_);
v___x_2451_ = lean_obj_once(&l_Lean_Grind_CommRing_Expr_toPoly___closed__0, &l_Lean_Grind_CommRing_Expr_toPoly___closed__0_once, _init_l_Lean_Grind_CommRing_Expr_toPoly___closed__0);
v___x_2452_ = l_Lean_Grind_CommRing_Expr_toPoly__nc(v_b_2449_);
v___x_2453_ = l_Lean_Grind_CommRing_Poly_mulConst(v___x_2451_, v___x_2452_);
v___x_2454_ = l_Lean_Grind_CommRing_Poly_combine(v___x_2450_, v___x_2453_);
return v___x_2454_;
}
case 7:
{
lean_object* v_a_2455_; lean_object* v_b_2456_; lean_object* v___x_2457_; lean_object* v___x_2458_; lean_object* v___x_2459_; 
v_a_2455_ = lean_ctor_get(v_x_2411_, 0);
lean_inc_ref(v_a_2455_);
v_b_2456_ = lean_ctor_get(v_x_2411_, 1);
lean_inc_ref(v_b_2456_);
lean_dec_ref_known(v_x_2411_, 2);
v___x_2457_ = l_Lean_Grind_CommRing_Expr_toPoly__nc(v_a_2455_);
v___x_2458_ = l_Lean_Grind_CommRing_Expr_toPoly__nc(v_b_2456_);
v___x_2459_ = l_Lean_Grind_CommRing_Poly_mul__nc(v___x_2457_, v___x_2458_);
return v___x_2459_;
}
case 8:
{
lean_object* v_a_2460_; lean_object* v_k_2461_; lean_object* v___x_2463_; uint8_t v_isShared_2464_; uint8_t v_isSharedCheck_2493_; 
v_a_2460_ = lean_ctor_get(v_x_2411_, 0);
v_k_2461_ = lean_ctor_get(v_x_2411_, 1);
v_isSharedCheck_2493_ = !lean_is_exclusive(v_x_2411_);
if (v_isSharedCheck_2493_ == 0)
{
v___x_2463_ = v_x_2411_;
v_isShared_2464_ = v_isSharedCheck_2493_;
goto v_resetjp_2462_;
}
else
{
lean_inc(v_k_2461_);
lean_inc(v_a_2460_);
lean_dec(v_x_2411_);
v___x_2463_ = lean_box(0);
v_isShared_2464_ = v_isSharedCheck_2493_;
goto v_resetjp_2462_;
}
v_resetjp_2462_:
{
lean_object* v_n_2466_; lean_object* v___x_2469_; uint8_t v___x_2470_; 
v___x_2469_ = lean_unsigned_to_nat(0u);
v___x_2470_ = lean_nat_dec_eq(v_k_2461_, v___x_2469_);
if (v___x_2470_ == 0)
{
switch(lean_ptr_tag(v_a_2460_))
{
case 0:
{
lean_object* v_k_2471_; 
lean_del_object(v___x_2463_);
v_k_2471_ = lean_ctor_get(v_a_2460_, 0);
lean_inc(v_k_2471_);
lean_dec_ref_known(v_a_2460_, 1);
v_n_2466_ = v_k_2471_;
goto v___jp_2465_;
}
case 1:
{
lean_object* v_k_2472_; lean_object* v___x_2474_; uint8_t v_isShared_2475_; uint8_t v_isSharedCheck_2481_; 
lean_del_object(v___x_2463_);
v_k_2472_ = lean_ctor_get(v_a_2460_, 0);
v_isSharedCheck_2481_ = !lean_is_exclusive(v_a_2460_);
if (v_isSharedCheck_2481_ == 0)
{
v___x_2474_ = v_a_2460_;
v_isShared_2475_ = v_isSharedCheck_2481_;
goto v_resetjp_2473_;
}
else
{
lean_inc(v_k_2472_);
lean_dec(v_a_2460_);
v___x_2474_ = lean_box(0);
v_isShared_2475_ = v_isSharedCheck_2481_;
goto v_resetjp_2473_;
}
v_resetjp_2473_:
{
lean_object* v___x_2476_; lean_object* v___x_2477_; lean_object* v___x_2479_; 
v___x_2476_ = lean_nat_to_int(v_k_2472_);
v___x_2477_ = l_Int_pow(v___x_2476_, v_k_2461_);
lean_dec(v_k_2461_);
lean_dec(v___x_2476_);
if (v_isShared_2475_ == 0)
{
lean_ctor_set_tag(v___x_2474_, 0);
lean_ctor_set(v___x_2474_, 0, v___x_2477_);
v___x_2479_ = v___x_2474_;
goto v_reusejp_2478_;
}
else
{
lean_object* v_reuseFailAlloc_2480_; 
v_reuseFailAlloc_2480_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2480_, 0, v___x_2477_);
v___x_2479_ = v_reuseFailAlloc_2480_;
goto v_reusejp_2478_;
}
v_reusejp_2478_:
{
return v___x_2479_;
}
}
}
case 2:
{
lean_object* v_k_2482_; 
lean_del_object(v___x_2463_);
v_k_2482_ = lean_ctor_get(v_a_2460_, 0);
lean_inc(v_k_2482_);
lean_dec_ref_known(v_a_2460_, 1);
v_n_2466_ = v_k_2482_;
goto v___jp_2465_;
}
case 3:
{
lean_object* v_i_2483_; lean_object* v___x_2485_; 
v_i_2483_ = lean_ctor_get(v_a_2460_, 0);
lean_inc(v_i_2483_);
lean_dec_ref_known(v_a_2460_, 1);
if (v_isShared_2464_ == 0)
{
lean_ctor_set_tag(v___x_2463_, 0);
lean_ctor_set(v___x_2463_, 0, v_i_2483_);
v___x_2485_ = v___x_2463_;
goto v_reusejp_2484_;
}
else
{
lean_object* v_reuseFailAlloc_2489_; 
v_reuseFailAlloc_2489_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2489_, 0, v_i_2483_);
lean_ctor_set(v_reuseFailAlloc_2489_, 1, v_k_2461_);
v___x_2485_ = v_reuseFailAlloc_2489_;
goto v_reusejp_2484_;
}
v_reusejp_2484_:
{
lean_object* v___x_2486_; lean_object* v___x_2487_; lean_object* v___x_2488_; 
v___x_2486_ = lean_box(0);
v___x_2487_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2487_, 0, v___x_2485_);
lean_ctor_set(v___x_2487_, 1, v___x_2486_);
v___x_2488_ = l_Lean_Grind_CommRing_Poly_ofMon(v___x_2487_);
return v___x_2488_;
}
}
default: 
{
lean_object* v___x_2490_; lean_object* v___x_2491_; 
lean_del_object(v___x_2463_);
v___x_2490_ = l_Lean_Grind_CommRing_Expr_toPoly__nc(v_a_2460_);
v___x_2491_ = l_Lean_Grind_CommRing_Poly_pow__nc(v___x_2490_, v_k_2461_);
lean_dec(v_k_2461_);
return v___x_2491_;
}
}
}
else
{
lean_object* v___x_2492_; 
lean_del_object(v___x_2463_);
lean_dec(v_k_2461_);
lean_dec_ref(v_a_2460_);
v___x_2492_ = lean_obj_once(&l_Lean_Grind_CommRing_Poly_pow___closed__0, &l_Lean_Grind_CommRing_Poly_pow___closed__0_once, _init_l_Lean_Grind_CommRing_Poly_pow___closed__0);
return v___x_2492_;
}
v___jp_2465_:
{
lean_object* v___x_2467_; lean_object* v___x_2468_; 
v___x_2467_ = l_Int_pow(v_n_2466_, v_k_2461_);
lean_dec(v_k_2461_);
lean_dec(v_n_2466_);
v___x_2468_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2468_, 0, v___x_2467_);
return v___x_2468_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_normEq0(lean_object* v_p_2494_, lean_object* v_c_2495_){
_start:
{
if (lean_ptr_tag(v_p_2494_) == 0)
{
lean_object* v_k_2496_; lean_object* v___x_2497_; lean_object* v___x_2498_; lean_object* v___x_2499_; uint8_t v___x_2500_; 
v_k_2496_ = lean_ctor_get(v_p_2494_, 0);
v___x_2497_ = lean_nat_to_int(v_c_2495_);
v___x_2498_ = lean_int_emod(v_k_2496_, v___x_2497_);
lean_dec(v___x_2497_);
v___x_2499_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_2500_ = lean_int_dec_eq(v___x_2498_, v___x_2499_);
lean_dec(v___x_2498_);
if (v___x_2500_ == 0)
{
return v_p_2494_;
}
else
{
lean_object* v___x_2501_; 
lean_dec_ref_known(v_p_2494_, 1);
v___x_2501_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
return v___x_2501_;
}
}
else
{
lean_object* v_k_2502_; lean_object* v_v_2503_; lean_object* v_p_2504_; lean_object* v___x_2506_; uint8_t v_isShared_2507_; uint8_t v_isSharedCheck_2517_; 
v_k_2502_ = lean_ctor_get(v_p_2494_, 0);
v_v_2503_ = lean_ctor_get(v_p_2494_, 1);
v_p_2504_ = lean_ctor_get(v_p_2494_, 2);
v_isSharedCheck_2517_ = !lean_is_exclusive(v_p_2494_);
if (v_isSharedCheck_2517_ == 0)
{
v___x_2506_ = v_p_2494_;
v_isShared_2507_ = v_isSharedCheck_2517_;
goto v_resetjp_2505_;
}
else
{
lean_inc(v_p_2504_);
lean_inc(v_v_2503_);
lean_inc(v_k_2502_);
lean_dec(v_p_2494_);
v___x_2506_ = lean_box(0);
v_isShared_2507_ = v_isSharedCheck_2517_;
goto v_resetjp_2505_;
}
v_resetjp_2505_:
{
lean_object* v___x_2508_; lean_object* v___x_2509_; lean_object* v___x_2510_; uint8_t v___x_2511_; 
lean_inc(v_c_2495_);
v___x_2508_ = lean_nat_to_int(v_c_2495_);
v___x_2509_ = lean_int_emod(v_k_2502_, v___x_2508_);
lean_dec(v___x_2508_);
v___x_2510_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_2511_ = lean_int_dec_eq(v___x_2509_, v___x_2510_);
lean_dec(v___x_2509_);
if (v___x_2511_ == 0)
{
lean_object* v___x_2512_; lean_object* v___x_2514_; 
v___x_2512_ = l_Lean_Grind_CommRing_Poly_normEq0(v_p_2504_, v_c_2495_);
if (v_isShared_2507_ == 0)
{
lean_ctor_set(v___x_2506_, 2, v___x_2512_);
v___x_2514_ = v___x_2506_;
goto v_reusejp_2513_;
}
else
{
lean_object* v_reuseFailAlloc_2515_; 
v_reuseFailAlloc_2515_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2515_, 0, v_k_2502_);
lean_ctor_set(v_reuseFailAlloc_2515_, 1, v_v_2503_);
lean_ctor_set(v_reuseFailAlloc_2515_, 2, v___x_2512_);
v___x_2514_ = v_reuseFailAlloc_2515_;
goto v_reusejp_2513_;
}
v_reusejp_2513_:
{
return v___x_2514_;
}
}
else
{
lean_del_object(v___x_2506_);
lean_dec(v_v_2503_);
lean_dec(v_k_2502_);
v_p_2494_ = v_p_2504_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_addConstC(lean_object* v_p_2518_, lean_object* v_k_2519_, lean_object* v_c_2520_){
_start:
{
if (lean_ptr_tag(v_p_2518_) == 0)
{
lean_object* v_k_2521_; lean_object* v___x_2523_; uint8_t v_isShared_2524_; uint8_t v_isSharedCheck_2531_; 
v_k_2521_ = lean_ctor_get(v_p_2518_, 0);
v_isSharedCheck_2531_ = !lean_is_exclusive(v_p_2518_);
if (v_isSharedCheck_2531_ == 0)
{
v___x_2523_ = v_p_2518_;
v_isShared_2524_ = v_isSharedCheck_2531_;
goto v_resetjp_2522_;
}
else
{
lean_inc(v_k_2521_);
lean_dec(v_p_2518_);
v___x_2523_ = lean_box(0);
v_isShared_2524_ = v_isSharedCheck_2531_;
goto v_resetjp_2522_;
}
v_resetjp_2522_:
{
lean_object* v___x_2525_; lean_object* v___x_2526_; lean_object* v___x_2527_; lean_object* v___x_2529_; 
v___x_2525_ = lean_int_add(v_k_2521_, v_k_2519_);
lean_dec(v_k_2521_);
v___x_2526_ = lean_nat_to_int(v_c_2520_);
v___x_2527_ = lean_int_emod(v___x_2525_, v___x_2526_);
lean_dec(v___x_2526_);
lean_dec(v___x_2525_);
if (v_isShared_2524_ == 0)
{
lean_ctor_set(v___x_2523_, 0, v___x_2527_);
v___x_2529_ = v___x_2523_;
goto v_reusejp_2528_;
}
else
{
lean_object* v_reuseFailAlloc_2530_; 
v_reuseFailAlloc_2530_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2530_, 0, v___x_2527_);
v___x_2529_ = v_reuseFailAlloc_2530_;
goto v_reusejp_2528_;
}
v_reusejp_2528_:
{
return v___x_2529_;
}
}
}
else
{
lean_object* v_k_2532_; lean_object* v_v_2533_; lean_object* v_p_2534_; lean_object* v___x_2536_; uint8_t v_isShared_2537_; uint8_t v_isSharedCheck_2542_; 
v_k_2532_ = lean_ctor_get(v_p_2518_, 0);
v_v_2533_ = lean_ctor_get(v_p_2518_, 1);
v_p_2534_ = lean_ctor_get(v_p_2518_, 2);
v_isSharedCheck_2542_ = !lean_is_exclusive(v_p_2518_);
if (v_isSharedCheck_2542_ == 0)
{
v___x_2536_ = v_p_2518_;
v_isShared_2537_ = v_isSharedCheck_2542_;
goto v_resetjp_2535_;
}
else
{
lean_inc(v_p_2534_);
lean_inc(v_v_2533_);
lean_inc(v_k_2532_);
lean_dec(v_p_2518_);
v___x_2536_ = lean_box(0);
v_isShared_2537_ = v_isSharedCheck_2542_;
goto v_resetjp_2535_;
}
v_resetjp_2535_:
{
lean_object* v___x_2538_; lean_object* v___x_2540_; 
v___x_2538_ = l_Lean_Grind_CommRing_Poly_addConstC(v_p_2534_, v_k_2519_, v_c_2520_);
if (v_isShared_2537_ == 0)
{
lean_ctor_set(v___x_2536_, 2, v___x_2538_);
v___x_2540_ = v___x_2536_;
goto v_reusejp_2539_;
}
else
{
lean_object* v_reuseFailAlloc_2541_; 
v_reuseFailAlloc_2541_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2541_, 0, v_k_2532_);
lean_ctor_set(v_reuseFailAlloc_2541_, 1, v_v_2533_);
lean_ctor_set(v_reuseFailAlloc_2541_, 2, v___x_2538_);
v___x_2540_ = v_reuseFailAlloc_2541_;
goto v_reusejp_2539_;
}
v_reusejp_2539_:
{
return v___x_2540_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_addConstC___boxed(lean_object* v_p_2543_, lean_object* v_k_2544_, lean_object* v_c_2545_){
_start:
{
lean_object* v_res_2546_; 
v_res_2546_ = l_Lean_Grind_CommRing_Poly_addConstC(v_p_2543_, v_k_2544_, v_c_2545_);
lean_dec(v_k_2544_);
return v_res_2546_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_insertC_go(lean_object* v_m_2547_, lean_object* v_c_2548_, lean_object* v_k_2549_, lean_object* v_a_2550_){
_start:
{
if (lean_ptr_tag(v_a_2550_) == 0)
{
lean_object* v___x_2551_; 
lean_dec(v_c_2548_);
v___x_2551_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2551_, 0, v_k_2549_);
lean_ctor_set(v___x_2551_, 1, v_m_2547_);
lean_ctor_set(v___x_2551_, 2, v_a_2550_);
return v___x_2551_;
}
else
{
lean_object* v_k_2552_; lean_object* v_v_2553_; lean_object* v_p_2554_; uint8_t v___x_2555_; 
v_k_2552_ = lean_ctor_get(v_a_2550_, 0);
v_v_2553_ = lean_ctor_get(v_a_2550_, 1);
v_p_2554_ = lean_ctor_get(v_a_2550_, 2);
v___x_2555_ = l_Lean_Grind_CommRing_Mon_grevlex(v_m_2547_, v_v_2553_);
switch(v___x_2555_)
{
case 0:
{
lean_object* v___x_2557_; uint8_t v_isShared_2558_; uint8_t v_isSharedCheck_2563_; 
lean_inc_ref(v_p_2554_);
lean_inc(v_v_2553_);
lean_inc(v_k_2552_);
v_isSharedCheck_2563_ = !lean_is_exclusive(v_a_2550_);
if (v_isSharedCheck_2563_ == 0)
{
lean_object* v_unused_2564_; lean_object* v_unused_2565_; lean_object* v_unused_2566_; 
v_unused_2564_ = lean_ctor_get(v_a_2550_, 2);
lean_dec(v_unused_2564_);
v_unused_2565_ = lean_ctor_get(v_a_2550_, 1);
lean_dec(v_unused_2565_);
v_unused_2566_ = lean_ctor_get(v_a_2550_, 0);
lean_dec(v_unused_2566_);
v___x_2557_ = v_a_2550_;
v_isShared_2558_ = v_isSharedCheck_2563_;
goto v_resetjp_2556_;
}
else
{
lean_dec(v_a_2550_);
v___x_2557_ = lean_box(0);
v_isShared_2558_ = v_isSharedCheck_2563_;
goto v_resetjp_2556_;
}
v_resetjp_2556_:
{
lean_object* v___x_2559_; lean_object* v___x_2561_; 
v___x_2559_ = l_Lean_Grind_CommRing_Poly_insertC_go(v_m_2547_, v_c_2548_, v_k_2549_, v_p_2554_);
if (v_isShared_2558_ == 0)
{
lean_ctor_set(v___x_2557_, 2, v___x_2559_);
v___x_2561_ = v___x_2557_;
goto v_reusejp_2560_;
}
else
{
lean_object* v_reuseFailAlloc_2562_; 
v_reuseFailAlloc_2562_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2562_, 0, v_k_2552_);
lean_ctor_set(v_reuseFailAlloc_2562_, 1, v_v_2553_);
lean_ctor_set(v_reuseFailAlloc_2562_, 2, v___x_2559_);
v___x_2561_ = v_reuseFailAlloc_2562_;
goto v_reusejp_2560_;
}
v_reusejp_2560_:
{
return v___x_2561_;
}
}
}
case 1:
{
lean_object* v___x_2568_; uint8_t v_isShared_2569_; uint8_t v_isSharedCheck_2578_; 
lean_inc_ref(v_p_2554_);
lean_inc(v_k_2552_);
v_isSharedCheck_2578_ = !lean_is_exclusive(v_a_2550_);
if (v_isSharedCheck_2578_ == 0)
{
lean_object* v_unused_2579_; lean_object* v_unused_2580_; lean_object* v_unused_2581_; 
v_unused_2579_ = lean_ctor_get(v_a_2550_, 2);
lean_dec(v_unused_2579_);
v_unused_2580_ = lean_ctor_get(v_a_2550_, 1);
lean_dec(v_unused_2580_);
v_unused_2581_ = lean_ctor_get(v_a_2550_, 0);
lean_dec(v_unused_2581_);
v___x_2568_ = v_a_2550_;
v_isShared_2569_ = v_isSharedCheck_2578_;
goto v_resetjp_2567_;
}
else
{
lean_dec(v_a_2550_);
v___x_2568_ = lean_box(0);
v_isShared_2569_ = v_isSharedCheck_2578_;
goto v_resetjp_2567_;
}
v_resetjp_2567_:
{
lean_object* v___x_2570_; lean_object* v___x_2571_; lean_object* v_k_x27_x27_2572_; lean_object* v___x_2573_; uint8_t v___x_2574_; 
v___x_2570_ = lean_int_add(v_k_2549_, v_k_2552_);
lean_dec(v_k_2552_);
lean_dec(v_k_2549_);
v___x_2571_ = lean_nat_to_int(v_c_2548_);
v_k_x27_x27_2572_ = lean_int_emod(v___x_2570_, v___x_2571_);
lean_dec(v___x_2571_);
lean_dec(v___x_2570_);
v___x_2573_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_2574_ = lean_int_dec_eq(v_k_x27_x27_2572_, v___x_2573_);
if (v___x_2574_ == 0)
{
lean_object* v___x_2576_; 
if (v_isShared_2569_ == 0)
{
lean_ctor_set(v___x_2568_, 1, v_m_2547_);
lean_ctor_set(v___x_2568_, 0, v_k_x27_x27_2572_);
v___x_2576_ = v___x_2568_;
goto v_reusejp_2575_;
}
else
{
lean_object* v_reuseFailAlloc_2577_; 
v_reuseFailAlloc_2577_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2577_, 0, v_k_x27_x27_2572_);
lean_ctor_set(v_reuseFailAlloc_2577_, 1, v_m_2547_);
lean_ctor_set(v_reuseFailAlloc_2577_, 2, v_p_2554_);
v___x_2576_ = v_reuseFailAlloc_2577_;
goto v_reusejp_2575_;
}
v_reusejp_2575_:
{
return v___x_2576_;
}
}
else
{
lean_dec(v_k_x27_x27_2572_);
lean_del_object(v___x_2568_);
lean_dec(v_m_2547_);
return v_p_2554_;
}
}
}
case 2:
{
lean_object* v___x_2582_; 
lean_dec(v_c_2548_);
v___x_2582_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2582_, 0, v_k_2549_);
lean_ctor_set(v___x_2582_, 1, v_m_2547_);
lean_ctor_set(v___x_2582_, 2, v_a_2550_);
return v___x_2582_;
}
default: LEAN_UNREACHABLE();
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_insertC(lean_object* v_k_2583_, lean_object* v_m_2584_, lean_object* v_p_2585_, lean_object* v_c_2586_){
_start:
{
lean_object* v___x_2587_; lean_object* v_k_2588_; lean_object* v___x_2589_; uint8_t v___x_2590_; 
lean_inc(v_c_2586_);
v___x_2587_ = lean_nat_to_int(v_c_2586_);
v_k_2588_ = lean_int_emod(v_k_2583_, v___x_2587_);
lean_dec(v___x_2587_);
v___x_2589_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_2590_ = lean_int_dec_eq(v_k_2588_, v___x_2589_);
if (v___x_2590_ == 0)
{
lean_object* v___x_2591_; 
v___x_2591_ = l_Lean_Grind_CommRing_Poly_insertC_go(v_m_2584_, v_c_2586_, v_k_2588_, v_p_2585_);
return v___x_2591_;
}
else
{
lean_dec(v_k_2588_);
lean_dec(v_c_2586_);
lean_dec(v_m_2584_);
return v_p_2585_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_insertC___boxed(lean_object* v_k_2592_, lean_object* v_m_2593_, lean_object* v_p_2594_, lean_object* v_c_2595_){
_start:
{
lean_object* v_res_2596_; 
v_res_2596_ = l_Lean_Grind_CommRing_Poly_insertC(v_k_2592_, v_m_2593_, v_p_2594_, v_c_2595_);
lean_dec(v_k_2592_);
return v_res_2596_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulConstC_go(lean_object* v_k_2597_, lean_object* v_c_2598_, lean_object* v_a_2599_){
_start:
{
if (lean_ptr_tag(v_a_2599_) == 0)
{
lean_object* v_k_2600_; lean_object* v___x_2602_; uint8_t v_isShared_2603_; uint8_t v_isSharedCheck_2610_; 
v_k_2600_ = lean_ctor_get(v_a_2599_, 0);
v_isSharedCheck_2610_ = !lean_is_exclusive(v_a_2599_);
if (v_isSharedCheck_2610_ == 0)
{
v___x_2602_ = v_a_2599_;
v_isShared_2603_ = v_isSharedCheck_2610_;
goto v_resetjp_2601_;
}
else
{
lean_inc(v_k_2600_);
lean_dec(v_a_2599_);
v___x_2602_ = lean_box(0);
v_isShared_2603_ = v_isSharedCheck_2610_;
goto v_resetjp_2601_;
}
v_resetjp_2601_:
{
lean_object* v___x_2604_; lean_object* v___x_2605_; lean_object* v___x_2606_; lean_object* v___x_2608_; 
v___x_2604_ = lean_int_mul(v_k_2597_, v_k_2600_);
lean_dec(v_k_2600_);
v___x_2605_ = lean_nat_to_int(v_c_2598_);
v___x_2606_ = lean_int_emod(v___x_2604_, v___x_2605_);
lean_dec(v___x_2605_);
lean_dec(v___x_2604_);
if (v_isShared_2603_ == 0)
{
lean_ctor_set(v___x_2602_, 0, v___x_2606_);
v___x_2608_ = v___x_2602_;
goto v_reusejp_2607_;
}
else
{
lean_object* v_reuseFailAlloc_2609_; 
v_reuseFailAlloc_2609_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2609_, 0, v___x_2606_);
v___x_2608_ = v_reuseFailAlloc_2609_;
goto v_reusejp_2607_;
}
v_reusejp_2607_:
{
return v___x_2608_;
}
}
}
else
{
lean_object* v_k_2611_; lean_object* v_v_2612_; lean_object* v_p_2613_; lean_object* v___x_2615_; uint8_t v_isShared_2616_; uint8_t v_isSharedCheck_2627_; 
v_k_2611_ = lean_ctor_get(v_a_2599_, 0);
v_v_2612_ = lean_ctor_get(v_a_2599_, 1);
v_p_2613_ = lean_ctor_get(v_a_2599_, 2);
v_isSharedCheck_2627_ = !lean_is_exclusive(v_a_2599_);
if (v_isSharedCheck_2627_ == 0)
{
v___x_2615_ = v_a_2599_;
v_isShared_2616_ = v_isSharedCheck_2627_;
goto v_resetjp_2614_;
}
else
{
lean_inc(v_p_2613_);
lean_inc(v_v_2612_);
lean_inc(v_k_2611_);
lean_dec(v_a_2599_);
v___x_2615_ = lean_box(0);
v_isShared_2616_ = v_isSharedCheck_2627_;
goto v_resetjp_2614_;
}
v_resetjp_2614_:
{
lean_object* v___x_2617_; lean_object* v___x_2618_; lean_object* v_k_2619_; lean_object* v___x_2620_; uint8_t v___x_2621_; 
v___x_2617_ = lean_int_mul(v_k_2597_, v_k_2611_);
lean_dec(v_k_2611_);
lean_inc(v_c_2598_);
v___x_2618_ = lean_nat_to_int(v_c_2598_);
v_k_2619_ = lean_int_emod(v___x_2617_, v___x_2618_);
lean_dec(v___x_2618_);
lean_dec(v___x_2617_);
v___x_2620_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_2621_ = lean_int_dec_eq(v_k_2619_, v___x_2620_);
if (v___x_2621_ == 0)
{
lean_object* v___x_2622_; lean_object* v___x_2624_; 
v___x_2622_ = l_Lean_Grind_CommRing_Poly_mulConstC_go(v_k_2597_, v_c_2598_, v_p_2613_);
if (v_isShared_2616_ == 0)
{
lean_ctor_set(v___x_2615_, 2, v___x_2622_);
lean_ctor_set(v___x_2615_, 0, v_k_2619_);
v___x_2624_ = v___x_2615_;
goto v_reusejp_2623_;
}
else
{
lean_object* v_reuseFailAlloc_2625_; 
v_reuseFailAlloc_2625_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2625_, 0, v_k_2619_);
lean_ctor_set(v_reuseFailAlloc_2625_, 1, v_v_2612_);
lean_ctor_set(v_reuseFailAlloc_2625_, 2, v___x_2622_);
v___x_2624_ = v_reuseFailAlloc_2625_;
goto v_reusejp_2623_;
}
v_reusejp_2623_:
{
return v___x_2624_;
}
}
else
{
lean_dec(v_k_2619_);
lean_del_object(v___x_2615_);
lean_dec(v_v_2612_);
v_a_2599_ = v_p_2613_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulConstC_go___boxed(lean_object* v_k_2628_, lean_object* v_c_2629_, lean_object* v_a_2630_){
_start:
{
lean_object* v_res_2631_; 
v_res_2631_ = l_Lean_Grind_CommRing_Poly_mulConstC_go(v_k_2628_, v_c_2629_, v_a_2630_);
lean_dec(v_k_2628_);
return v_res_2631_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulConstC(lean_object* v_k_2632_, lean_object* v_p_2633_, lean_object* v_c_2634_){
_start:
{
lean_object* v___x_2635_; lean_object* v_k_2636_; lean_object* v___x_2637_; uint8_t v___x_2638_; 
lean_inc(v_c_2634_);
v___x_2635_ = lean_nat_to_int(v_c_2634_);
v_k_2636_ = lean_int_emod(v_k_2632_, v___x_2635_);
lean_dec(v___x_2635_);
v___x_2637_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_2638_ = lean_int_dec_eq(v_k_2636_, v___x_2637_);
if (v___x_2638_ == 0)
{
lean_object* v___x_2639_; uint8_t v___x_2640_; 
v___x_2639_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___x_2640_ = lean_int_dec_eq(v_k_2636_, v___x_2639_);
lean_dec(v_k_2636_);
if (v___x_2640_ == 0)
{
lean_object* v___x_2641_; 
v___x_2641_ = l_Lean_Grind_CommRing_Poly_mulConstC_go(v_k_2632_, v_c_2634_, v_p_2633_);
return v___x_2641_;
}
else
{
lean_dec(v_c_2634_);
return v_p_2633_;
}
}
else
{
lean_object* v___x_2642_; 
lean_dec(v_k_2636_);
lean_dec(v_c_2634_);
lean_dec_ref(v_p_2633_);
v___x_2642_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
return v___x_2642_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulConstC___boxed(lean_object* v_k_2643_, lean_object* v_p_2644_, lean_object* v_c_2645_){
_start:
{
lean_object* v_res_2646_; 
v_res_2646_ = l_Lean_Grind_CommRing_Poly_mulConstC(v_k_2643_, v_p_2644_, v_c_2645_);
lean_dec(v_k_2643_);
return v_res_2646_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMonC_go(lean_object* v_k_2647_, lean_object* v_m_2648_, lean_object* v_c_2649_, lean_object* v_a_2650_){
_start:
{
if (lean_ptr_tag(v_a_2650_) == 0)
{
lean_object* v_k_2651_; lean_object* v___x_2652_; lean_object* v___x_2653_; lean_object* v_k_2654_; lean_object* v___x_2655_; uint8_t v___x_2656_; 
v_k_2651_ = lean_ctor_get(v_a_2650_, 0);
lean_inc(v_k_2651_);
lean_dec_ref_known(v_a_2650_, 1);
v___x_2652_ = lean_int_mul(v_k_2647_, v_k_2651_);
lean_dec(v_k_2651_);
v___x_2653_ = lean_nat_to_int(v_c_2649_);
v_k_2654_ = lean_int_emod(v___x_2652_, v___x_2653_);
lean_dec(v___x_2653_);
lean_dec(v___x_2652_);
v___x_2655_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_2656_ = lean_int_dec_eq(v_k_2654_, v___x_2655_);
if (v___x_2656_ == 0)
{
lean_object* v___x_2657_; lean_object* v___x_2658_; 
v___x_2657_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
v___x_2658_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2658_, 0, v_k_2654_);
lean_ctor_set(v___x_2658_, 1, v_m_2648_);
lean_ctor_set(v___x_2658_, 2, v___x_2657_);
return v___x_2658_;
}
else
{
lean_object* v___x_2659_; 
lean_dec(v_k_2654_);
lean_dec(v_m_2648_);
v___x_2659_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
return v___x_2659_;
}
}
else
{
lean_object* v_k_2660_; lean_object* v_v_2661_; lean_object* v_p_2662_; lean_object* v___x_2664_; uint8_t v_isShared_2665_; uint8_t v_isSharedCheck_2677_; 
v_k_2660_ = lean_ctor_get(v_a_2650_, 0);
v_v_2661_ = lean_ctor_get(v_a_2650_, 1);
v_p_2662_ = lean_ctor_get(v_a_2650_, 2);
v_isSharedCheck_2677_ = !lean_is_exclusive(v_a_2650_);
if (v_isSharedCheck_2677_ == 0)
{
v___x_2664_ = v_a_2650_;
v_isShared_2665_ = v_isSharedCheck_2677_;
goto v_resetjp_2663_;
}
else
{
lean_inc(v_p_2662_);
lean_inc(v_v_2661_);
lean_inc(v_k_2660_);
lean_dec(v_a_2650_);
v___x_2664_ = lean_box(0);
v_isShared_2665_ = v_isSharedCheck_2677_;
goto v_resetjp_2663_;
}
v_resetjp_2663_:
{
lean_object* v___x_2666_; lean_object* v___x_2667_; lean_object* v_k_2668_; lean_object* v___x_2669_; uint8_t v___x_2670_; 
v___x_2666_ = lean_int_mul(v_k_2647_, v_k_2660_);
lean_dec(v_k_2660_);
lean_inc(v_c_2649_);
v___x_2667_ = lean_nat_to_int(v_c_2649_);
v_k_2668_ = lean_int_emod(v___x_2666_, v___x_2667_);
lean_dec(v___x_2667_);
lean_dec(v___x_2666_);
v___x_2669_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_2670_ = lean_int_dec_eq(v_k_2668_, v___x_2669_);
if (v___x_2670_ == 0)
{
lean_object* v___x_2671_; lean_object* v___x_2672_; lean_object* v___x_2674_; 
lean_inc(v_m_2648_);
v___x_2671_ = l_Lean_Grind_CommRing_Mon_mul(v_m_2648_, v_v_2661_);
v___x_2672_ = l_Lean_Grind_CommRing_Poly_mulMonC_go(v_k_2647_, v_m_2648_, v_c_2649_, v_p_2662_);
if (v_isShared_2665_ == 0)
{
lean_ctor_set(v___x_2664_, 2, v___x_2672_);
lean_ctor_set(v___x_2664_, 1, v___x_2671_);
lean_ctor_set(v___x_2664_, 0, v_k_2668_);
v___x_2674_ = v___x_2664_;
goto v_reusejp_2673_;
}
else
{
lean_object* v_reuseFailAlloc_2675_; 
v_reuseFailAlloc_2675_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2675_, 0, v_k_2668_);
lean_ctor_set(v_reuseFailAlloc_2675_, 1, v___x_2671_);
lean_ctor_set(v_reuseFailAlloc_2675_, 2, v___x_2672_);
v___x_2674_ = v_reuseFailAlloc_2675_;
goto v_reusejp_2673_;
}
v_reusejp_2673_:
{
return v___x_2674_;
}
}
else
{
lean_dec(v_k_2668_);
lean_del_object(v___x_2664_);
lean_dec(v_v_2661_);
v_a_2650_ = v_p_2662_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMonC_go___boxed(lean_object* v_k_2678_, lean_object* v_m_2679_, lean_object* v_c_2680_, lean_object* v_a_2681_){
_start:
{
lean_object* v_res_2682_; 
v_res_2682_ = l_Lean_Grind_CommRing_Poly_mulMonC_go(v_k_2678_, v_m_2679_, v_c_2680_, v_a_2681_);
lean_dec(v_k_2678_);
return v_res_2682_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMonC(lean_object* v_k_2683_, lean_object* v_m_2684_, lean_object* v_p_2685_, lean_object* v_c_2686_){
_start:
{
lean_object* v___x_2687_; lean_object* v_k_2688_; lean_object* v___x_2689_; uint8_t v___x_2690_; 
lean_inc(v_c_2686_);
v___x_2687_ = lean_nat_to_int(v_c_2686_);
v_k_2688_ = lean_int_emod(v_k_2683_, v___x_2687_);
lean_dec(v___x_2687_);
v___x_2689_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_2690_ = lean_int_dec_eq(v_k_2688_, v___x_2689_);
if (v___x_2690_ == 0)
{
lean_object* v___x_2691_; uint8_t v___x_2692_; 
v___x_2691_ = lean_box(0);
v___x_2692_ = l_Lean_Grind_CommRing_instBEqMon_beq(v_m_2684_, v___x_2691_);
if (v___x_2692_ == 0)
{
lean_object* v___x_2693_; 
lean_dec(v_k_2688_);
v___x_2693_ = l_Lean_Grind_CommRing_Poly_mulMonC_go(v_k_2683_, v_m_2684_, v_c_2686_, v_p_2685_);
return v___x_2693_;
}
else
{
lean_object* v___x_2694_; 
lean_dec(v_m_2684_);
v___x_2694_ = l_Lean_Grind_CommRing_Poly_mulConstC(v_k_2688_, v_p_2685_, v_c_2686_);
lean_dec(v_k_2688_);
return v___x_2694_;
}
}
else
{
lean_object* v___x_2695_; 
lean_dec(v_k_2688_);
lean_dec(v_c_2686_);
lean_dec_ref(v_p_2685_);
lean_dec(v_m_2684_);
v___x_2695_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
return v___x_2695_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMonC___boxed(lean_object* v_k_2696_, lean_object* v_m_2697_, lean_object* v_p_2698_, lean_object* v_c_2699_){
_start:
{
lean_object* v_res_2700_; 
v_res_2700_ = l_Lean_Grind_CommRing_Poly_mulMonC(v_k_2696_, v_m_2697_, v_p_2698_, v_c_2699_);
lean_dec(v_k_2696_);
return v_res_2700_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMonC__nc_go(lean_object* v_k_2701_, lean_object* v_m_2702_, lean_object* v_c_2703_, lean_object* v_p_2704_, lean_object* v_acc_2705_){
_start:
{
if (lean_ptr_tag(v_p_2704_) == 0)
{
lean_object* v_k_2706_; lean_object* v___x_2707_; lean_object* v___x_2708_; lean_object* v___x_2709_; lean_object* v___x_2710_; 
v_k_2706_ = lean_ctor_get(v_p_2704_, 0);
lean_inc(v_k_2706_);
lean_dec_ref_known(v_p_2704_, 1);
v___x_2707_ = lean_int_mul(v_k_2701_, v_k_2706_);
lean_dec(v_k_2706_);
v___x_2708_ = lean_nat_to_int(v_c_2703_);
v___x_2709_ = lean_int_emod(v___x_2707_, v___x_2708_);
lean_dec(v___x_2708_);
lean_dec(v___x_2707_);
v___x_2710_ = l_Lean_Grind_CommRing_Poly_insert(v___x_2709_, v_m_2702_, v_acc_2705_);
return v___x_2710_;
}
else
{
lean_object* v_k_2711_; lean_object* v_v_2712_; lean_object* v_p_2713_; lean_object* v___x_2714_; lean_object* v___x_2715_; lean_object* v___x_2716_; lean_object* v___x_2717_; lean_object* v___x_2718_; 
v_k_2711_ = lean_ctor_get(v_p_2704_, 0);
lean_inc(v_k_2711_);
v_v_2712_ = lean_ctor_get(v_p_2704_, 1);
lean_inc(v_v_2712_);
v_p_2713_ = lean_ctor_get(v_p_2704_, 2);
lean_inc_ref(v_p_2713_);
lean_dec_ref_known(v_p_2704_, 3);
v___x_2714_ = lean_int_mul(v_k_2701_, v_k_2711_);
lean_dec(v_k_2711_);
lean_inc(v_c_2703_);
v___x_2715_ = lean_nat_to_int(v_c_2703_);
v___x_2716_ = lean_int_emod(v___x_2714_, v___x_2715_);
lean_dec(v___x_2715_);
lean_dec(v___x_2714_);
lean_inc(v_m_2702_);
v___x_2717_ = l_Lean_Grind_CommRing_Mon_mul__nc(v_m_2702_, v_v_2712_);
v___x_2718_ = l_Lean_Grind_CommRing_Poly_insert(v___x_2716_, v___x_2717_, v_acc_2705_);
v_p_2704_ = v_p_2713_;
v_acc_2705_ = v___x_2718_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMonC__nc_go___boxed(lean_object* v_k_2720_, lean_object* v_m_2721_, lean_object* v_c_2722_, lean_object* v_p_2723_, lean_object* v_acc_2724_){
_start:
{
lean_object* v_res_2725_; 
v_res_2725_ = l_Lean_Grind_CommRing_Poly_mulMonC__nc_go(v_k_2720_, v_m_2721_, v_c_2722_, v_p_2723_, v_acc_2724_);
lean_dec(v_k_2720_);
return v_res_2725_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMonC__nc(lean_object* v_k_2726_, lean_object* v_m_2727_, lean_object* v_p_2728_, lean_object* v_c_2729_){
_start:
{
lean_object* v___x_2730_; lean_object* v_k_2731_; lean_object* v___x_2732_; uint8_t v___x_2733_; 
lean_inc(v_c_2729_);
v___x_2730_ = lean_nat_to_int(v_c_2729_);
v_k_2731_ = lean_int_emod(v_k_2726_, v___x_2730_);
lean_dec(v___x_2730_);
v___x_2732_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_2733_ = lean_int_dec_eq(v_k_2731_, v___x_2732_);
if (v___x_2733_ == 0)
{
lean_object* v___x_2734_; uint8_t v___x_2735_; 
v___x_2734_ = lean_box(0);
v___x_2735_ = l_Lean_Grind_CommRing_instBEqMon_beq(v_m_2727_, v___x_2734_);
if (v___x_2735_ == 0)
{
lean_object* v___x_2736_; lean_object* v___x_2737_; 
lean_dec(v_k_2731_);
v___x_2736_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
v___x_2737_ = l_Lean_Grind_CommRing_Poly_mulMonC__nc_go(v_k_2726_, v_m_2727_, v_c_2729_, v_p_2728_, v___x_2736_);
return v___x_2737_;
}
else
{
lean_object* v___x_2738_; 
lean_dec(v_m_2727_);
v___x_2738_ = l_Lean_Grind_CommRing_Poly_mulConstC(v_k_2731_, v_p_2728_, v_c_2729_);
lean_dec(v_k_2731_);
return v___x_2738_;
}
}
else
{
lean_object* v___x_2739_; 
lean_dec(v_k_2731_);
lean_dec(v_c_2729_);
lean_dec_ref(v_p_2728_);
lean_dec(v_m_2727_);
v___x_2739_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
return v___x_2739_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMonC__nc___boxed(lean_object* v_k_2740_, lean_object* v_m_2741_, lean_object* v_p_2742_, lean_object* v_c_2743_){
_start:
{
lean_object* v_res_2744_; 
v_res_2744_ = l_Lean_Grind_CommRing_Poly_mulMonC__nc(v_k_2740_, v_m_2741_, v_p_2742_, v_c_2743_);
lean_dec(v_k_2740_);
return v_res_2744_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_combineC(lean_object* v_p_u2081_2745_, lean_object* v_p_u2082_2746_, lean_object* v_c_2747_){
_start:
{
if (lean_ptr_tag(v_p_u2081_2745_) == 0)
{
if (lean_ptr_tag(v_p_u2082_2746_) == 0)
{
lean_object* v_k_2748_; lean_object* v_k_2749_; lean_object* v___x_2751_; uint8_t v_isShared_2752_; uint8_t v_isSharedCheck_2759_; 
v_k_2748_ = lean_ctor_get(v_p_u2081_2745_, 0);
lean_inc(v_k_2748_);
lean_dec_ref_known(v_p_u2081_2745_, 1);
v_k_2749_ = lean_ctor_get(v_p_u2082_2746_, 0);
v_isSharedCheck_2759_ = !lean_is_exclusive(v_p_u2082_2746_);
if (v_isSharedCheck_2759_ == 0)
{
v___x_2751_ = v_p_u2082_2746_;
v_isShared_2752_ = v_isSharedCheck_2759_;
goto v_resetjp_2750_;
}
else
{
lean_inc(v_k_2749_);
lean_dec(v_p_u2082_2746_);
v___x_2751_ = lean_box(0);
v_isShared_2752_ = v_isSharedCheck_2759_;
goto v_resetjp_2750_;
}
v_resetjp_2750_:
{
lean_object* v___x_2753_; lean_object* v___x_2754_; lean_object* v___x_2755_; lean_object* v___x_2757_; 
v___x_2753_ = lean_int_add(v_k_2748_, v_k_2749_);
lean_dec(v_k_2749_);
lean_dec(v_k_2748_);
v___x_2754_ = lean_nat_to_int(v_c_2747_);
v___x_2755_ = lean_int_emod(v___x_2753_, v___x_2754_);
lean_dec(v___x_2754_);
lean_dec(v___x_2753_);
if (v_isShared_2752_ == 0)
{
lean_ctor_set(v___x_2751_, 0, v___x_2755_);
v___x_2757_ = v___x_2751_;
goto v_reusejp_2756_;
}
else
{
lean_object* v_reuseFailAlloc_2758_; 
v_reuseFailAlloc_2758_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2758_, 0, v___x_2755_);
v___x_2757_ = v_reuseFailAlloc_2758_;
goto v_reusejp_2756_;
}
v_reusejp_2756_:
{
return v___x_2757_;
}
}
}
else
{
lean_object* v_k_2760_; lean_object* v___x_2761_; 
v_k_2760_ = lean_ctor_get(v_p_u2081_2745_, 0);
lean_inc(v_k_2760_);
lean_dec_ref_known(v_p_u2081_2745_, 1);
v___x_2761_ = l_Lean_Grind_CommRing_Poly_addConstC(v_p_u2082_2746_, v_k_2760_, v_c_2747_);
lean_dec(v_k_2760_);
return v___x_2761_;
}
}
else
{
if (lean_ptr_tag(v_p_u2082_2746_) == 0)
{
lean_object* v_k_2762_; lean_object* v___x_2763_; 
v_k_2762_ = lean_ctor_get(v_p_u2082_2746_, 0);
lean_inc(v_k_2762_);
lean_dec_ref_known(v_p_u2082_2746_, 1);
v___x_2763_ = l_Lean_Grind_CommRing_Poly_addConstC(v_p_u2081_2745_, v_k_2762_, v_c_2747_);
lean_dec(v_k_2762_);
return v___x_2763_;
}
else
{
lean_object* v_k_2764_; lean_object* v_v_2765_; lean_object* v_p_2766_; lean_object* v_k_2767_; lean_object* v_v_2768_; lean_object* v_p_2769_; uint8_t v___x_2770_; 
v_k_2764_ = lean_ctor_get(v_p_u2081_2745_, 0);
v_v_2765_ = lean_ctor_get(v_p_u2081_2745_, 1);
v_p_2766_ = lean_ctor_get(v_p_u2081_2745_, 2);
v_k_2767_ = lean_ctor_get(v_p_u2082_2746_, 0);
v_v_2768_ = lean_ctor_get(v_p_u2082_2746_, 1);
v_p_2769_ = lean_ctor_get(v_p_u2082_2746_, 2);
v___x_2770_ = l_Lean_Grind_CommRing_Mon_grevlex(v_v_2765_, v_v_2768_);
switch(v___x_2770_)
{
case 0:
{
lean_object* v___x_2772_; uint8_t v_isShared_2773_; uint8_t v_isSharedCheck_2778_; 
lean_inc_ref(v_p_2769_);
lean_inc(v_v_2768_);
lean_inc(v_k_2767_);
v_isSharedCheck_2778_ = !lean_is_exclusive(v_p_u2082_2746_);
if (v_isSharedCheck_2778_ == 0)
{
lean_object* v_unused_2779_; lean_object* v_unused_2780_; lean_object* v_unused_2781_; 
v_unused_2779_ = lean_ctor_get(v_p_u2082_2746_, 2);
lean_dec(v_unused_2779_);
v_unused_2780_ = lean_ctor_get(v_p_u2082_2746_, 1);
lean_dec(v_unused_2780_);
v_unused_2781_ = lean_ctor_get(v_p_u2082_2746_, 0);
lean_dec(v_unused_2781_);
v___x_2772_ = v_p_u2082_2746_;
v_isShared_2773_ = v_isSharedCheck_2778_;
goto v_resetjp_2771_;
}
else
{
lean_dec(v_p_u2082_2746_);
v___x_2772_ = lean_box(0);
v_isShared_2773_ = v_isSharedCheck_2778_;
goto v_resetjp_2771_;
}
v_resetjp_2771_:
{
lean_object* v___x_2774_; lean_object* v___x_2776_; 
v___x_2774_ = l_Lean_Grind_CommRing_Poly_combineC(v_p_u2081_2745_, v_p_2769_, v_c_2747_);
if (v_isShared_2773_ == 0)
{
lean_ctor_set(v___x_2772_, 2, v___x_2774_);
v___x_2776_ = v___x_2772_;
goto v_reusejp_2775_;
}
else
{
lean_object* v_reuseFailAlloc_2777_; 
v_reuseFailAlloc_2777_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2777_, 0, v_k_2767_);
lean_ctor_set(v_reuseFailAlloc_2777_, 1, v_v_2768_);
lean_ctor_set(v_reuseFailAlloc_2777_, 2, v___x_2774_);
v___x_2776_ = v_reuseFailAlloc_2777_;
goto v_reusejp_2775_;
}
v_reusejp_2775_:
{
return v___x_2776_;
}
}
}
case 1:
{
lean_object* v___x_2783_; uint8_t v_isShared_2784_; uint8_t v_isSharedCheck_2795_; 
lean_inc_ref(v_p_2769_);
lean_inc(v_k_2767_);
lean_inc_ref(v_p_2766_);
lean_inc(v_v_2765_);
lean_inc(v_k_2764_);
lean_dec_ref_known(v_p_u2081_2745_, 3);
v_isSharedCheck_2795_ = !lean_is_exclusive(v_p_u2082_2746_);
if (v_isSharedCheck_2795_ == 0)
{
lean_object* v_unused_2796_; lean_object* v_unused_2797_; lean_object* v_unused_2798_; 
v_unused_2796_ = lean_ctor_get(v_p_u2082_2746_, 2);
lean_dec(v_unused_2796_);
v_unused_2797_ = lean_ctor_get(v_p_u2082_2746_, 1);
lean_dec(v_unused_2797_);
v_unused_2798_ = lean_ctor_get(v_p_u2082_2746_, 0);
lean_dec(v_unused_2798_);
v___x_2783_ = v_p_u2082_2746_;
v_isShared_2784_ = v_isSharedCheck_2795_;
goto v_resetjp_2782_;
}
else
{
lean_dec(v_p_u2082_2746_);
v___x_2783_ = lean_box(0);
v_isShared_2784_ = v_isSharedCheck_2795_;
goto v_resetjp_2782_;
}
v_resetjp_2782_:
{
lean_object* v___x_2785_; lean_object* v___x_2786_; lean_object* v_k_2787_; lean_object* v___x_2788_; uint8_t v___x_2789_; 
v___x_2785_ = lean_int_add(v_k_2764_, v_k_2767_);
lean_dec(v_k_2767_);
lean_dec(v_k_2764_);
lean_inc(v_c_2747_);
v___x_2786_ = lean_nat_to_int(v_c_2747_);
v_k_2787_ = lean_int_emod(v___x_2785_, v___x_2786_);
lean_dec(v___x_2786_);
lean_dec(v___x_2785_);
v___x_2788_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_2789_ = lean_int_dec_eq(v_k_2787_, v___x_2788_);
if (v___x_2789_ == 0)
{
lean_object* v___x_2790_; lean_object* v___x_2792_; 
v___x_2790_ = l_Lean_Grind_CommRing_Poly_combineC(v_p_2766_, v_p_2769_, v_c_2747_);
if (v_isShared_2784_ == 0)
{
lean_ctor_set(v___x_2783_, 2, v___x_2790_);
lean_ctor_set(v___x_2783_, 1, v_v_2765_);
lean_ctor_set(v___x_2783_, 0, v_k_2787_);
v___x_2792_ = v___x_2783_;
goto v_reusejp_2791_;
}
else
{
lean_object* v_reuseFailAlloc_2793_; 
v_reuseFailAlloc_2793_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2793_, 0, v_k_2787_);
lean_ctor_set(v_reuseFailAlloc_2793_, 1, v_v_2765_);
lean_ctor_set(v_reuseFailAlloc_2793_, 2, v___x_2790_);
v___x_2792_ = v_reuseFailAlloc_2793_;
goto v_reusejp_2791_;
}
v_reusejp_2791_:
{
return v___x_2792_;
}
}
else
{
lean_dec(v_k_2787_);
lean_del_object(v___x_2783_);
lean_dec(v_v_2765_);
v_p_u2081_2745_ = v_p_2766_;
v_p_u2082_2746_ = v_p_2769_;
goto _start;
}
}
}
case 2:
{
lean_object* v___x_2800_; uint8_t v_isShared_2801_; uint8_t v_isSharedCheck_2806_; 
lean_inc_ref(v_p_2766_);
lean_inc(v_v_2765_);
lean_inc(v_k_2764_);
v_isSharedCheck_2806_ = !lean_is_exclusive(v_p_u2081_2745_);
if (v_isSharedCheck_2806_ == 0)
{
lean_object* v_unused_2807_; lean_object* v_unused_2808_; lean_object* v_unused_2809_; 
v_unused_2807_ = lean_ctor_get(v_p_u2081_2745_, 2);
lean_dec(v_unused_2807_);
v_unused_2808_ = lean_ctor_get(v_p_u2081_2745_, 1);
lean_dec(v_unused_2808_);
v_unused_2809_ = lean_ctor_get(v_p_u2081_2745_, 0);
lean_dec(v_unused_2809_);
v___x_2800_ = v_p_u2081_2745_;
v_isShared_2801_ = v_isSharedCheck_2806_;
goto v_resetjp_2799_;
}
else
{
lean_dec(v_p_u2081_2745_);
v___x_2800_ = lean_box(0);
v_isShared_2801_ = v_isSharedCheck_2806_;
goto v_resetjp_2799_;
}
v_resetjp_2799_:
{
lean_object* v___x_2802_; lean_object* v___x_2804_; 
v___x_2802_ = l_Lean_Grind_CommRing_Poly_combineC(v_p_2766_, v_p_u2082_2746_, v_c_2747_);
if (v_isShared_2801_ == 0)
{
lean_ctor_set(v___x_2800_, 2, v___x_2802_);
v___x_2804_ = v___x_2800_;
goto v_reusejp_2803_;
}
else
{
lean_object* v_reuseFailAlloc_2805_; 
v_reuseFailAlloc_2805_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2805_, 0, v_k_2764_);
lean_ctor_set(v_reuseFailAlloc_2805_, 1, v_v_2765_);
lean_ctor_set(v_reuseFailAlloc_2805_, 2, v___x_2802_);
v___x_2804_ = v_reuseFailAlloc_2805_;
goto v_reusejp_2803_;
}
v_reusejp_2803_:
{
return v___x_2804_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulC_go(lean_object* v_p_u2082_2810_, lean_object* v_c_2811_, lean_object* v_p_u2081_2812_, lean_object* v_acc_2813_){
_start:
{
if (lean_ptr_tag(v_p_u2081_2812_) == 0)
{
lean_object* v_k_2814_; lean_object* v___x_2815_; lean_object* v___x_2816_; 
v_k_2814_ = lean_ctor_get(v_p_u2081_2812_, 0);
lean_inc(v_k_2814_);
lean_dec_ref_known(v_p_u2081_2812_, 1);
lean_inc(v_c_2811_);
v___x_2815_ = l_Lean_Grind_CommRing_Poly_mulConstC(v_k_2814_, v_p_u2082_2810_, v_c_2811_);
lean_dec(v_k_2814_);
v___x_2816_ = l_Lean_Grind_CommRing_Poly_combineC(v_acc_2813_, v___x_2815_, v_c_2811_);
return v___x_2816_;
}
else
{
lean_object* v_k_2817_; lean_object* v_v_2818_; lean_object* v_p_2819_; lean_object* v___x_2820_; lean_object* v___x_2821_; 
v_k_2817_ = lean_ctor_get(v_p_u2081_2812_, 0);
lean_inc(v_k_2817_);
v_v_2818_ = lean_ctor_get(v_p_u2081_2812_, 1);
lean_inc(v_v_2818_);
v_p_2819_ = lean_ctor_get(v_p_u2081_2812_, 2);
lean_inc_ref(v_p_2819_);
lean_dec_ref_known(v_p_u2081_2812_, 3);
lean_inc_n(v_c_2811_, 2);
lean_inc_ref(v_p_u2082_2810_);
v___x_2820_ = l_Lean_Grind_CommRing_Poly_mulMonC(v_k_2817_, v_v_2818_, v_p_u2082_2810_, v_c_2811_);
lean_dec(v_k_2817_);
v___x_2821_ = l_Lean_Grind_CommRing_Poly_combineC(v_acc_2813_, v___x_2820_, v_c_2811_);
v_p_u2081_2812_ = v_p_2819_;
v_acc_2813_ = v___x_2821_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulC(lean_object* v_p_u2081_2823_, lean_object* v_p_u2082_2824_, lean_object* v_c_2825_){
_start:
{
lean_object* v___x_2826_; lean_object* v___x_2827_; 
v___x_2826_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
v___x_2827_ = l_Lean_Grind_CommRing_Poly_mulC_go(v_p_u2082_2824_, v_c_2825_, v_p_u2081_2823_, v___x_2826_);
return v___x_2827_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulC__nc_go(lean_object* v_p_u2082_2828_, lean_object* v_c_2829_, lean_object* v_p_u2081_2830_, lean_object* v_acc_2831_){
_start:
{
if (lean_ptr_tag(v_p_u2081_2830_) == 0)
{
lean_object* v_k_2832_; lean_object* v___x_2833_; lean_object* v___x_2834_; 
v_k_2832_ = lean_ctor_get(v_p_u2081_2830_, 0);
lean_inc(v_k_2832_);
lean_dec_ref_known(v_p_u2081_2830_, 1);
lean_inc(v_c_2829_);
v___x_2833_ = l_Lean_Grind_CommRing_Poly_mulConstC(v_k_2832_, v_p_u2082_2828_, v_c_2829_);
lean_dec(v_k_2832_);
v___x_2834_ = l_Lean_Grind_CommRing_Poly_combineC(v_acc_2831_, v___x_2833_, v_c_2829_);
return v___x_2834_;
}
else
{
lean_object* v_k_2835_; lean_object* v_v_2836_; lean_object* v_p_2837_; lean_object* v___x_2838_; lean_object* v___x_2839_; 
v_k_2835_ = lean_ctor_get(v_p_u2081_2830_, 0);
lean_inc(v_k_2835_);
v_v_2836_ = lean_ctor_get(v_p_u2081_2830_, 1);
lean_inc(v_v_2836_);
v_p_2837_ = lean_ctor_get(v_p_u2081_2830_, 2);
lean_inc_ref(v_p_2837_);
lean_dec_ref_known(v_p_u2081_2830_, 3);
lean_inc_n(v_c_2829_, 2);
lean_inc_ref(v_p_u2082_2828_);
v___x_2838_ = l_Lean_Grind_CommRing_Poly_mulMonC__nc(v_k_2835_, v_v_2836_, v_p_u2082_2828_, v_c_2829_);
lean_dec(v_k_2835_);
v___x_2839_ = l_Lean_Grind_CommRing_Poly_combineC(v_acc_2831_, v___x_2838_, v_c_2829_);
v_p_u2081_2830_ = v_p_2837_;
v_acc_2831_ = v___x_2839_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulC__nc(lean_object* v_p_u2081_2841_, lean_object* v_p_u2082_2842_, lean_object* v_c_2843_){
_start:
{
lean_object* v___x_2844_; lean_object* v___x_2845_; 
v___x_2844_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPoly_default___closed__0);
v___x_2845_ = l_Lean_Grind_CommRing_Poly_mulC__nc_go(v_p_u2082_2842_, v_c_2843_, v_p_u2081_2841_, v___x_2844_);
return v___x_2845_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_powC(lean_object* v_p_2846_, lean_object* v_k_2847_, lean_object* v_c_2848_){
_start:
{
lean_object* v_zero_2849_; uint8_t v_isZero_2850_; 
v_zero_2849_ = lean_unsigned_to_nat(0u);
v_isZero_2850_ = lean_nat_dec_eq(v_k_2847_, v_zero_2849_);
if (v_isZero_2850_ == 1)
{
lean_object* v___x_2851_; 
lean_dec(v_c_2848_);
lean_dec_ref(v_p_2846_);
v___x_2851_ = lean_obj_once(&l_Lean_Grind_CommRing_Poly_pow___closed__0, &l_Lean_Grind_CommRing_Poly_pow___closed__0_once, _init_l_Lean_Grind_CommRing_Poly_pow___closed__0);
return v___x_2851_;
}
else
{
lean_object* v_one_2852_; lean_object* v_n_2853_; uint8_t v___x_2854_; 
v_one_2852_ = lean_unsigned_to_nat(1u);
v_n_2853_ = lean_nat_sub(v_k_2847_, v_one_2852_);
v___x_2854_ = lean_nat_dec_eq(v_n_2853_, v_zero_2849_);
if (v___x_2854_ == 0)
{
lean_object* v___x_2855_; lean_object* v___x_2856_; 
lean_inc(v_c_2848_);
lean_inc_ref(v_p_2846_);
v___x_2855_ = l_Lean_Grind_CommRing_Poly_powC(v_p_2846_, v_n_2853_, v_c_2848_);
lean_dec(v_n_2853_);
v___x_2856_ = l_Lean_Grind_CommRing_Poly_mulC(v_p_2846_, v___x_2855_, v_c_2848_);
return v___x_2856_;
}
else
{
lean_dec(v_n_2853_);
lean_dec(v_c_2848_);
return v_p_2846_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_powC___boxed(lean_object* v_p_2857_, lean_object* v_k_2858_, lean_object* v_c_2859_){
_start:
{
lean_object* v_res_2860_; 
v_res_2860_ = l_Lean_Grind_CommRing_Poly_powC(v_p_2857_, v_k_2858_, v_c_2859_);
lean_dec(v_k_2858_);
return v_res_2860_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_powC__nc(lean_object* v_p_2861_, lean_object* v_k_2862_, lean_object* v_c_2863_){
_start:
{
lean_object* v_zero_2864_; uint8_t v_isZero_2865_; 
v_zero_2864_ = lean_unsigned_to_nat(0u);
v_isZero_2865_ = lean_nat_dec_eq(v_k_2862_, v_zero_2864_);
if (v_isZero_2865_ == 1)
{
lean_object* v___x_2866_; 
lean_dec(v_c_2863_);
lean_dec_ref(v_p_2861_);
v___x_2866_ = lean_obj_once(&l_Lean_Grind_CommRing_Poly_pow___closed__0, &l_Lean_Grind_CommRing_Poly_pow___closed__0_once, _init_l_Lean_Grind_CommRing_Poly_pow___closed__0);
return v___x_2866_;
}
else
{
lean_object* v_one_2867_; lean_object* v_n_2868_; uint8_t v___x_2869_; 
v_one_2867_ = lean_unsigned_to_nat(1u);
v_n_2868_ = lean_nat_sub(v_k_2862_, v_one_2867_);
v___x_2869_ = lean_nat_dec_eq(v_n_2868_, v_zero_2864_);
if (v___x_2869_ == 0)
{
lean_object* v___x_2870_; lean_object* v___x_2871_; 
lean_inc(v_c_2863_);
lean_inc_ref(v_p_2861_);
v___x_2870_ = l_Lean_Grind_CommRing_Poly_powC__nc(v_p_2861_, v_n_2868_, v_c_2863_);
lean_dec(v_n_2868_);
v___x_2871_ = l_Lean_Grind_CommRing_Poly_mulC__nc(v___x_2870_, v_p_2861_, v_c_2863_);
return v___x_2871_;
}
else
{
lean_dec(v_n_2868_);
lean_dec(v_c_2863_);
return v_p_2861_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_powC__nc___boxed(lean_object* v_p_2872_, lean_object* v_k_2873_, lean_object* v_c_2874_){
_start:
{
lean_object* v_res_2875_; 
v_res_2875_ = l_Lean_Grind_CommRing_Poly_powC__nc(v_p_2872_, v_k_2873_, v_c_2874_);
lean_dec(v_k_2873_);
return v_res_2875_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_toPolyC_go(lean_object* v_c_2876_, lean_object* v_a_2877_){
_start:
{
lean_object* v_k_2879_; 
switch(lean_ptr_tag(v_a_2877_))
{
case 1:
{
lean_object* v_k_2883_; lean_object* v___x_2885_; uint8_t v_isShared_2886_; uint8_t v_isSharedCheck_2893_; 
v_k_2883_ = lean_ctor_get(v_a_2877_, 0);
v_isSharedCheck_2893_ = !lean_is_exclusive(v_a_2877_);
if (v_isSharedCheck_2893_ == 0)
{
v___x_2885_ = v_a_2877_;
v_isShared_2886_ = v_isSharedCheck_2893_;
goto v_resetjp_2884_;
}
else
{
lean_inc(v_k_2883_);
lean_dec(v_a_2877_);
v___x_2885_ = lean_box(0);
v_isShared_2886_ = v_isSharedCheck_2893_;
goto v_resetjp_2884_;
}
v_resetjp_2884_:
{
lean_object* v___x_2887_; lean_object* v___x_2888_; lean_object* v___x_2889_; lean_object* v___x_2891_; 
v___x_2887_ = lean_nat_to_int(v_k_2883_);
v___x_2888_ = lean_nat_to_int(v_c_2876_);
v___x_2889_ = lean_int_emod(v___x_2887_, v___x_2888_);
lean_dec(v___x_2888_);
lean_dec(v___x_2887_);
if (v_isShared_2886_ == 0)
{
lean_ctor_set_tag(v___x_2885_, 0);
lean_ctor_set(v___x_2885_, 0, v___x_2889_);
v___x_2891_ = v___x_2885_;
goto v_reusejp_2890_;
}
else
{
lean_object* v_reuseFailAlloc_2892_; 
v_reuseFailAlloc_2892_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2892_, 0, v___x_2889_);
v___x_2891_ = v_reuseFailAlloc_2892_;
goto v_reusejp_2890_;
}
v_reusejp_2890_:
{
return v___x_2891_;
}
}
}
case 3:
{
lean_object* v_i_2894_; lean_object* v___x_2895_; 
lean_dec(v_c_2876_);
v_i_2894_ = lean_ctor_get(v_a_2877_, 0);
lean_inc(v_i_2894_);
lean_dec_ref_known(v_a_2877_, 1);
v___x_2895_ = l_Lean_Grind_CommRing_Poly_ofVar(v_i_2894_);
return v___x_2895_;
}
case 4:
{
lean_object* v_a_2896_; lean_object* v___x_2897_; lean_object* v___x_2898_; lean_object* v___x_2899_; 
v_a_2896_ = lean_ctor_get(v_a_2877_, 0);
lean_inc_ref(v_a_2896_);
lean_dec_ref_known(v_a_2877_, 1);
v___x_2897_ = lean_obj_once(&l_Lean_Grind_CommRing_Expr_toPoly___closed__0, &l_Lean_Grind_CommRing_Expr_toPoly___closed__0_once, _init_l_Lean_Grind_CommRing_Expr_toPoly___closed__0);
lean_inc(v_c_2876_);
v___x_2898_ = l_Lean_Grind_CommRing_Expr_toPolyC_go(v_c_2876_, v_a_2896_);
v___x_2899_ = l_Lean_Grind_CommRing_Poly_mulConstC(v___x_2897_, v___x_2898_, v_c_2876_);
return v___x_2899_;
}
case 5:
{
lean_object* v_a_2900_; lean_object* v_b_2901_; lean_object* v___x_2902_; lean_object* v___x_2903_; lean_object* v___x_2904_; 
v_a_2900_ = lean_ctor_get(v_a_2877_, 0);
lean_inc_ref(v_a_2900_);
v_b_2901_ = lean_ctor_get(v_a_2877_, 1);
lean_inc_ref(v_b_2901_);
lean_dec_ref_known(v_a_2877_, 2);
lean_inc_n(v_c_2876_, 2);
v___x_2902_ = l_Lean_Grind_CommRing_Expr_toPolyC_go(v_c_2876_, v_a_2900_);
v___x_2903_ = l_Lean_Grind_CommRing_Expr_toPolyC_go(v_c_2876_, v_b_2901_);
v___x_2904_ = l_Lean_Grind_CommRing_Poly_combineC(v___x_2902_, v___x_2903_, v_c_2876_);
return v___x_2904_;
}
case 6:
{
lean_object* v_a_2905_; lean_object* v_b_2906_; lean_object* v___x_2907_; lean_object* v___x_2908_; lean_object* v___x_2909_; lean_object* v___x_2910_; lean_object* v___x_2911_; 
v_a_2905_ = lean_ctor_get(v_a_2877_, 0);
lean_inc_ref(v_a_2905_);
v_b_2906_ = lean_ctor_get(v_a_2877_, 1);
lean_inc_ref(v_b_2906_);
lean_dec_ref_known(v_a_2877_, 2);
lean_inc_n(v_c_2876_, 3);
v___x_2907_ = l_Lean_Grind_CommRing_Expr_toPolyC_go(v_c_2876_, v_a_2905_);
v___x_2908_ = lean_obj_once(&l_Lean_Grind_CommRing_Expr_toPoly___closed__0, &l_Lean_Grind_CommRing_Expr_toPoly___closed__0_once, _init_l_Lean_Grind_CommRing_Expr_toPoly___closed__0);
v___x_2909_ = l_Lean_Grind_CommRing_Expr_toPolyC_go(v_c_2876_, v_b_2906_);
v___x_2910_ = l_Lean_Grind_CommRing_Poly_mulConstC(v___x_2908_, v___x_2909_, v_c_2876_);
v___x_2911_ = l_Lean_Grind_CommRing_Poly_combineC(v___x_2907_, v___x_2910_, v_c_2876_);
return v___x_2911_;
}
case 7:
{
lean_object* v_a_2912_; lean_object* v_b_2913_; lean_object* v___x_2914_; lean_object* v___x_2915_; lean_object* v___x_2916_; 
v_a_2912_ = lean_ctor_get(v_a_2877_, 0);
lean_inc_ref(v_a_2912_);
v_b_2913_ = lean_ctor_get(v_a_2877_, 1);
lean_inc_ref(v_b_2913_);
lean_dec_ref_known(v_a_2877_, 2);
lean_inc_n(v_c_2876_, 2);
v___x_2914_ = l_Lean_Grind_CommRing_Expr_toPolyC_go(v_c_2876_, v_a_2912_);
v___x_2915_ = l_Lean_Grind_CommRing_Expr_toPolyC_go(v_c_2876_, v_b_2913_);
v___x_2916_ = l_Lean_Grind_CommRing_Poly_mulC(v___x_2914_, v___x_2915_, v_c_2876_);
return v___x_2916_;
}
case 8:
{
lean_object* v_a_2917_; lean_object* v_k_2918_; lean_object* v___x_2920_; uint8_t v_isShared_2921_; uint8_t v_isSharedCheck_2945_; 
v_a_2917_ = lean_ctor_get(v_a_2877_, 0);
v_k_2918_ = lean_ctor_get(v_a_2877_, 1);
v_isSharedCheck_2945_ = !lean_is_exclusive(v_a_2877_);
if (v_isSharedCheck_2945_ == 0)
{
v___x_2920_ = v_a_2877_;
v_isShared_2921_ = v_isSharedCheck_2945_;
goto v_resetjp_2919_;
}
else
{
lean_inc(v_k_2918_);
lean_inc(v_a_2917_);
lean_dec(v_a_2877_);
v___x_2920_ = lean_box(0);
v_isShared_2921_ = v_isSharedCheck_2945_;
goto v_resetjp_2919_;
}
v_resetjp_2919_:
{
lean_object* v___x_2922_; uint8_t v___x_2923_; 
v___x_2922_ = lean_unsigned_to_nat(0u);
v___x_2923_ = lean_nat_dec_eq(v_k_2918_, v___x_2922_);
if (v___x_2923_ == 0)
{
switch(lean_ptr_tag(v_a_2917_))
{
case 0:
{
lean_object* v_k_2924_; lean_object* v___x_2926_; uint8_t v_isShared_2927_; uint8_t v_isSharedCheck_2934_; 
lean_del_object(v___x_2920_);
v_k_2924_ = lean_ctor_get(v_a_2917_, 0);
v_isSharedCheck_2934_ = !lean_is_exclusive(v_a_2917_);
if (v_isSharedCheck_2934_ == 0)
{
v___x_2926_ = v_a_2917_;
v_isShared_2927_ = v_isSharedCheck_2934_;
goto v_resetjp_2925_;
}
else
{
lean_inc(v_k_2924_);
lean_dec(v_a_2917_);
v___x_2926_ = lean_box(0);
v_isShared_2927_ = v_isSharedCheck_2934_;
goto v_resetjp_2925_;
}
v_resetjp_2925_:
{
lean_object* v___x_2928_; lean_object* v___x_2929_; lean_object* v___x_2930_; lean_object* v___x_2932_; 
v___x_2928_ = l_Int_pow(v_k_2924_, v_k_2918_);
lean_dec(v_k_2918_);
lean_dec(v_k_2924_);
v___x_2929_ = lean_nat_to_int(v_c_2876_);
v___x_2930_ = lean_int_emod(v___x_2928_, v___x_2929_);
lean_dec(v___x_2929_);
lean_dec(v___x_2928_);
if (v_isShared_2927_ == 0)
{
lean_ctor_set(v___x_2926_, 0, v___x_2930_);
v___x_2932_ = v___x_2926_;
goto v_reusejp_2931_;
}
else
{
lean_object* v_reuseFailAlloc_2933_; 
v_reuseFailAlloc_2933_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2933_, 0, v___x_2930_);
v___x_2932_ = v_reuseFailAlloc_2933_;
goto v_reusejp_2931_;
}
v_reusejp_2931_:
{
return v___x_2932_;
}
}
}
case 3:
{
lean_object* v_i_2935_; lean_object* v___x_2937_; 
lean_dec(v_c_2876_);
v_i_2935_ = lean_ctor_get(v_a_2917_, 0);
lean_inc(v_i_2935_);
lean_dec_ref_known(v_a_2917_, 1);
if (v_isShared_2921_ == 0)
{
lean_ctor_set_tag(v___x_2920_, 0);
lean_ctor_set(v___x_2920_, 0, v_i_2935_);
v___x_2937_ = v___x_2920_;
goto v_reusejp_2936_;
}
else
{
lean_object* v_reuseFailAlloc_2941_; 
v_reuseFailAlloc_2941_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2941_, 0, v_i_2935_);
lean_ctor_set(v_reuseFailAlloc_2941_, 1, v_k_2918_);
v___x_2937_ = v_reuseFailAlloc_2941_;
goto v_reusejp_2936_;
}
v_reusejp_2936_:
{
lean_object* v___x_2938_; lean_object* v___x_2939_; lean_object* v___x_2940_; 
v___x_2938_ = lean_box(0);
v___x_2939_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2939_, 0, v___x_2937_);
lean_ctor_set(v___x_2939_, 1, v___x_2938_);
v___x_2940_ = l_Lean_Grind_CommRing_Poly_ofMon(v___x_2939_);
return v___x_2940_;
}
}
default: 
{
lean_object* v___x_2942_; lean_object* v___x_2943_; 
lean_del_object(v___x_2920_);
lean_inc(v_c_2876_);
v___x_2942_ = l_Lean_Grind_CommRing_Expr_toPolyC_go(v_c_2876_, v_a_2917_);
v___x_2943_ = l_Lean_Grind_CommRing_Poly_powC(v___x_2942_, v_k_2918_, v_c_2876_);
lean_dec(v_k_2918_);
return v___x_2943_;
}
}
}
else
{
lean_object* v___x_2944_; 
lean_del_object(v___x_2920_);
lean_dec(v_k_2918_);
lean_dec_ref(v_a_2917_);
lean_dec(v_c_2876_);
v___x_2944_ = lean_obj_once(&l_Lean_Grind_CommRing_Poly_pow___closed__0, &l_Lean_Grind_CommRing_Poly_pow___closed__0_once, _init_l_Lean_Grind_CommRing_Poly_pow___closed__0);
return v___x_2944_;
}
}
}
default: 
{
lean_object* v_k_2946_; 
v_k_2946_ = lean_ctor_get(v_a_2877_, 0);
lean_inc(v_k_2946_);
lean_dec_ref(v_a_2877_);
v_k_2879_ = v_k_2946_;
goto v___jp_2878_;
}
}
v___jp_2878_:
{
lean_object* v___x_2880_; lean_object* v___x_2881_; lean_object* v___x_2882_; 
v___x_2880_ = lean_nat_to_int(v_c_2876_);
v___x_2881_ = lean_int_emod(v_k_2879_, v___x_2880_);
lean_dec(v___x_2880_);
lean_dec(v_k_2879_);
v___x_2882_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2882_, 0, v___x_2881_);
return v___x_2882_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_toPolyC(lean_object* v_e_2947_, lean_object* v_c_2948_){
_start:
{
lean_object* v___x_2949_; 
v___x_2949_ = l_Lean_Grind_CommRing_Expr_toPolyC_go(v_c_2948_, v_e_2947_);
return v___x_2949_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_toPolyC__nc_go(lean_object* v_c_2950_, lean_object* v_a_2951_){
_start:
{
lean_object* v_k_2953_; 
switch(lean_ptr_tag(v_a_2951_))
{
case 1:
{
lean_object* v_k_2957_; lean_object* v___x_2959_; uint8_t v_isShared_2960_; uint8_t v_isSharedCheck_2967_; 
v_k_2957_ = lean_ctor_get(v_a_2951_, 0);
v_isSharedCheck_2967_ = !lean_is_exclusive(v_a_2951_);
if (v_isSharedCheck_2967_ == 0)
{
v___x_2959_ = v_a_2951_;
v_isShared_2960_ = v_isSharedCheck_2967_;
goto v_resetjp_2958_;
}
else
{
lean_inc(v_k_2957_);
lean_dec(v_a_2951_);
v___x_2959_ = lean_box(0);
v_isShared_2960_ = v_isSharedCheck_2967_;
goto v_resetjp_2958_;
}
v_resetjp_2958_:
{
lean_object* v___x_2961_; lean_object* v___x_2962_; lean_object* v___x_2963_; lean_object* v___x_2965_; 
v___x_2961_ = lean_nat_to_int(v_k_2957_);
v___x_2962_ = lean_nat_to_int(v_c_2950_);
v___x_2963_ = lean_int_emod(v___x_2961_, v___x_2962_);
lean_dec(v___x_2962_);
lean_dec(v___x_2961_);
if (v_isShared_2960_ == 0)
{
lean_ctor_set_tag(v___x_2959_, 0);
lean_ctor_set(v___x_2959_, 0, v___x_2963_);
v___x_2965_ = v___x_2959_;
goto v_reusejp_2964_;
}
else
{
lean_object* v_reuseFailAlloc_2966_; 
v_reuseFailAlloc_2966_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2966_, 0, v___x_2963_);
v___x_2965_ = v_reuseFailAlloc_2966_;
goto v_reusejp_2964_;
}
v_reusejp_2964_:
{
return v___x_2965_;
}
}
}
case 3:
{
lean_object* v_i_2968_; lean_object* v___x_2969_; 
lean_dec(v_c_2950_);
v_i_2968_ = lean_ctor_get(v_a_2951_, 0);
lean_inc(v_i_2968_);
lean_dec_ref_known(v_a_2951_, 1);
v___x_2969_ = l_Lean_Grind_CommRing_Poly_ofVar(v_i_2968_);
return v___x_2969_;
}
case 4:
{
lean_object* v_a_2970_; lean_object* v___x_2971_; lean_object* v___x_2972_; lean_object* v___x_2973_; 
v_a_2970_ = lean_ctor_get(v_a_2951_, 0);
lean_inc_ref(v_a_2970_);
lean_dec_ref_known(v_a_2951_, 1);
v___x_2971_ = lean_obj_once(&l_Lean_Grind_CommRing_Expr_toPoly___closed__0, &l_Lean_Grind_CommRing_Expr_toPoly___closed__0_once, _init_l_Lean_Grind_CommRing_Expr_toPoly___closed__0);
lean_inc(v_c_2950_);
v___x_2972_ = l_Lean_Grind_CommRing_Expr_toPolyC__nc_go(v_c_2950_, v_a_2970_);
v___x_2973_ = l_Lean_Grind_CommRing_Poly_mulConstC(v___x_2971_, v___x_2972_, v_c_2950_);
return v___x_2973_;
}
case 5:
{
lean_object* v_a_2974_; lean_object* v_b_2975_; lean_object* v___x_2976_; lean_object* v___x_2977_; lean_object* v___x_2978_; 
v_a_2974_ = lean_ctor_get(v_a_2951_, 0);
lean_inc_ref(v_a_2974_);
v_b_2975_ = lean_ctor_get(v_a_2951_, 1);
lean_inc_ref(v_b_2975_);
lean_dec_ref_known(v_a_2951_, 2);
lean_inc_n(v_c_2950_, 2);
v___x_2976_ = l_Lean_Grind_CommRing_Expr_toPolyC__nc_go(v_c_2950_, v_a_2974_);
v___x_2977_ = l_Lean_Grind_CommRing_Expr_toPolyC__nc_go(v_c_2950_, v_b_2975_);
v___x_2978_ = l_Lean_Grind_CommRing_Poly_combineC(v___x_2976_, v___x_2977_, v_c_2950_);
return v___x_2978_;
}
case 6:
{
lean_object* v_a_2979_; lean_object* v_b_2980_; lean_object* v___x_2981_; lean_object* v___x_2982_; lean_object* v___x_2983_; lean_object* v___x_2984_; lean_object* v___x_2985_; 
v_a_2979_ = lean_ctor_get(v_a_2951_, 0);
lean_inc_ref(v_a_2979_);
v_b_2980_ = lean_ctor_get(v_a_2951_, 1);
lean_inc_ref(v_b_2980_);
lean_dec_ref_known(v_a_2951_, 2);
lean_inc_n(v_c_2950_, 3);
v___x_2981_ = l_Lean_Grind_CommRing_Expr_toPolyC__nc_go(v_c_2950_, v_a_2979_);
v___x_2982_ = lean_obj_once(&l_Lean_Grind_CommRing_Expr_toPoly___closed__0, &l_Lean_Grind_CommRing_Expr_toPoly___closed__0_once, _init_l_Lean_Grind_CommRing_Expr_toPoly___closed__0);
v___x_2983_ = l_Lean_Grind_CommRing_Expr_toPolyC__nc_go(v_c_2950_, v_b_2980_);
v___x_2984_ = l_Lean_Grind_CommRing_Poly_mulConstC(v___x_2982_, v___x_2983_, v_c_2950_);
v___x_2985_ = l_Lean_Grind_CommRing_Poly_combineC(v___x_2981_, v___x_2984_, v_c_2950_);
return v___x_2985_;
}
case 7:
{
lean_object* v_a_2986_; lean_object* v_b_2987_; lean_object* v___x_2988_; lean_object* v___x_2989_; lean_object* v___x_2990_; 
v_a_2986_ = lean_ctor_get(v_a_2951_, 0);
lean_inc_ref(v_a_2986_);
v_b_2987_ = lean_ctor_get(v_a_2951_, 1);
lean_inc_ref(v_b_2987_);
lean_dec_ref_known(v_a_2951_, 2);
lean_inc_n(v_c_2950_, 2);
v___x_2988_ = l_Lean_Grind_CommRing_Expr_toPolyC__nc_go(v_c_2950_, v_a_2986_);
v___x_2989_ = l_Lean_Grind_CommRing_Expr_toPolyC__nc_go(v_c_2950_, v_b_2987_);
v___x_2990_ = l_Lean_Grind_CommRing_Poly_mulC__nc(v___x_2988_, v___x_2989_, v_c_2950_);
return v___x_2990_;
}
case 8:
{
lean_object* v_a_2991_; lean_object* v_k_2992_; lean_object* v___x_2994_; uint8_t v_isShared_2995_; uint8_t v_isSharedCheck_3019_; 
v_a_2991_ = lean_ctor_get(v_a_2951_, 0);
v_k_2992_ = lean_ctor_get(v_a_2951_, 1);
v_isSharedCheck_3019_ = !lean_is_exclusive(v_a_2951_);
if (v_isSharedCheck_3019_ == 0)
{
v___x_2994_ = v_a_2951_;
v_isShared_2995_ = v_isSharedCheck_3019_;
goto v_resetjp_2993_;
}
else
{
lean_inc(v_k_2992_);
lean_inc(v_a_2991_);
lean_dec(v_a_2951_);
v___x_2994_ = lean_box(0);
v_isShared_2995_ = v_isSharedCheck_3019_;
goto v_resetjp_2993_;
}
v_resetjp_2993_:
{
lean_object* v___x_2996_; uint8_t v___x_2997_; 
v___x_2996_ = lean_unsigned_to_nat(0u);
v___x_2997_ = lean_nat_dec_eq(v_k_2992_, v___x_2996_);
if (v___x_2997_ == 0)
{
switch(lean_ptr_tag(v_a_2991_))
{
case 0:
{
lean_object* v_k_2998_; lean_object* v___x_3000_; uint8_t v_isShared_3001_; uint8_t v_isSharedCheck_3008_; 
lean_del_object(v___x_2994_);
v_k_2998_ = lean_ctor_get(v_a_2991_, 0);
v_isSharedCheck_3008_ = !lean_is_exclusive(v_a_2991_);
if (v_isSharedCheck_3008_ == 0)
{
v___x_3000_ = v_a_2991_;
v_isShared_3001_ = v_isSharedCheck_3008_;
goto v_resetjp_2999_;
}
else
{
lean_inc(v_k_2998_);
lean_dec(v_a_2991_);
v___x_3000_ = lean_box(0);
v_isShared_3001_ = v_isSharedCheck_3008_;
goto v_resetjp_2999_;
}
v_resetjp_2999_:
{
lean_object* v___x_3002_; lean_object* v___x_3003_; lean_object* v___x_3004_; lean_object* v___x_3006_; 
v___x_3002_ = l_Int_pow(v_k_2998_, v_k_2992_);
lean_dec(v_k_2992_);
lean_dec(v_k_2998_);
v___x_3003_ = lean_nat_to_int(v_c_2950_);
v___x_3004_ = lean_int_emod(v___x_3002_, v___x_3003_);
lean_dec(v___x_3003_);
lean_dec(v___x_3002_);
if (v_isShared_3001_ == 0)
{
lean_ctor_set(v___x_3000_, 0, v___x_3004_);
v___x_3006_ = v___x_3000_;
goto v_reusejp_3005_;
}
else
{
lean_object* v_reuseFailAlloc_3007_; 
v_reuseFailAlloc_3007_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3007_, 0, v___x_3004_);
v___x_3006_ = v_reuseFailAlloc_3007_;
goto v_reusejp_3005_;
}
v_reusejp_3005_:
{
return v___x_3006_;
}
}
}
case 3:
{
lean_object* v_i_3009_; lean_object* v___x_3011_; 
lean_dec(v_c_2950_);
v_i_3009_ = lean_ctor_get(v_a_2991_, 0);
lean_inc(v_i_3009_);
lean_dec_ref_known(v_a_2991_, 1);
if (v_isShared_2995_ == 0)
{
lean_ctor_set_tag(v___x_2994_, 0);
lean_ctor_set(v___x_2994_, 0, v_i_3009_);
v___x_3011_ = v___x_2994_;
goto v_reusejp_3010_;
}
else
{
lean_object* v_reuseFailAlloc_3015_; 
v_reuseFailAlloc_3015_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3015_, 0, v_i_3009_);
lean_ctor_set(v_reuseFailAlloc_3015_, 1, v_k_2992_);
v___x_3011_ = v_reuseFailAlloc_3015_;
goto v_reusejp_3010_;
}
v_reusejp_3010_:
{
lean_object* v___x_3012_; lean_object* v___x_3013_; lean_object* v___x_3014_; 
v___x_3012_ = lean_box(0);
v___x_3013_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3013_, 0, v___x_3011_);
lean_ctor_set(v___x_3013_, 1, v___x_3012_);
v___x_3014_ = l_Lean_Grind_CommRing_Poly_ofMon(v___x_3013_);
return v___x_3014_;
}
}
default: 
{
lean_object* v___x_3016_; lean_object* v___x_3017_; 
lean_del_object(v___x_2994_);
lean_inc(v_c_2950_);
v___x_3016_ = l_Lean_Grind_CommRing_Expr_toPolyC__nc_go(v_c_2950_, v_a_2991_);
v___x_3017_ = l_Lean_Grind_CommRing_Poly_powC__nc(v___x_3016_, v_k_2992_, v_c_2950_);
lean_dec(v_k_2992_);
return v___x_3017_;
}
}
}
else
{
lean_object* v___x_3018_; 
lean_del_object(v___x_2994_);
lean_dec(v_k_2992_);
lean_dec_ref(v_a_2991_);
lean_dec(v_c_2950_);
v___x_3018_ = lean_obj_once(&l_Lean_Grind_CommRing_Poly_pow___closed__0, &l_Lean_Grind_CommRing_Poly_pow___closed__0_once, _init_l_Lean_Grind_CommRing_Poly_pow___closed__0);
return v___x_3018_;
}
}
}
default: 
{
lean_object* v_k_3020_; 
v_k_3020_ = lean_ctor_get(v_a_2951_, 0);
lean_inc(v_k_3020_);
lean_dec_ref(v_a_2951_);
v_k_2953_ = v_k_3020_;
goto v___jp_2952_;
}
}
v___jp_2952_:
{
lean_object* v___x_2954_; lean_object* v___x_2955_; lean_object* v___x_2956_; 
v___x_2954_ = lean_nat_to_int(v_c_2950_);
v___x_2955_ = lean_int_emod(v_k_2953_, v___x_2954_);
lean_dec(v___x_2954_);
lean_dec(v_k_2953_);
v___x_2956_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2956_, 0, v___x_2955_);
return v___x_2956_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_toPolyC__nc(lean_object* v_e_3021_, lean_object* v_c_3022_){
_start:
{
lean_object* v___x_3023_; 
v___x_3023_ = l_Lean_Grind_CommRing_Expr_toPolyC__nc_go(v_c_3022_, v_e_3021_);
return v___x_3023_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Power_toExpr(lean_object* v_pw_3024_){
_start:
{
lean_object* v_x_3025_; lean_object* v_k_3026_; lean_object* v___x_3028_; uint8_t v_isShared_3029_; uint8_t v_isSharedCheck_3037_; 
v_x_3025_ = lean_ctor_get(v_pw_3024_, 0);
v_k_3026_ = lean_ctor_get(v_pw_3024_, 1);
v_isSharedCheck_3037_ = !lean_is_exclusive(v_pw_3024_);
if (v_isSharedCheck_3037_ == 0)
{
v___x_3028_ = v_pw_3024_;
v_isShared_3029_ = v_isSharedCheck_3037_;
goto v_resetjp_3027_;
}
else
{
lean_inc(v_k_3026_);
lean_inc(v_x_3025_);
lean_dec(v_pw_3024_);
v___x_3028_ = lean_box(0);
v_isShared_3029_ = v_isSharedCheck_3037_;
goto v_resetjp_3027_;
}
v_resetjp_3027_:
{
lean_object* v___x_3030_; uint8_t v___x_3031_; 
v___x_3030_ = lean_unsigned_to_nat(1u);
v___x_3031_ = lean_nat_dec_eq(v_k_3026_, v___x_3030_);
if (v___x_3031_ == 0)
{
lean_object* v___x_3032_; lean_object* v___x_3034_; 
v___x_3032_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3032_, 0, v_x_3025_);
if (v_isShared_3029_ == 0)
{
lean_ctor_set_tag(v___x_3028_, 8);
lean_ctor_set(v___x_3028_, 0, v___x_3032_);
v___x_3034_ = v___x_3028_;
goto v_reusejp_3033_;
}
else
{
lean_object* v_reuseFailAlloc_3035_; 
v_reuseFailAlloc_3035_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3035_, 0, v___x_3032_);
lean_ctor_set(v_reuseFailAlloc_3035_, 1, v_k_3026_);
v___x_3034_ = v_reuseFailAlloc_3035_;
goto v_reusejp_3033_;
}
v_reusejp_3033_:
{
return v___x_3034_;
}
}
else
{
lean_object* v___x_3036_; 
lean_del_object(v___x_3028_);
lean_dec(v_k_3026_);
v___x_3036_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3036_, 0, v_x_3025_);
return v___x_3036_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_toExpr_go(lean_object* v_m_3038_, lean_object* v_acc_3039_){
_start:
{
if (!lean_is_scalar(v_m_3038_))
{
lean_object* v_p_3040_; lean_object* v_m_3041_; lean_object* v___x_3043_; uint8_t v_isShared_3044_; uint8_t v_isSharedCheck_3050_; 
v_p_3040_ = lean_ctor_get(v_m_3038_, 0);
v_m_3041_ = lean_ctor_get(v_m_3038_, 1);
v_isSharedCheck_3050_ = !lean_is_exclusive(v_m_3038_);
if (v_isSharedCheck_3050_ == 0)
{
v___x_3043_ = v_m_3038_;
v_isShared_3044_ = v_isSharedCheck_3050_;
goto v_resetjp_3042_;
}
else
{
lean_inc(v_m_3041_);
lean_inc(v_p_3040_);
lean_dec(v_m_3038_);
v___x_3043_ = lean_box(0);
v_isShared_3044_ = v_isSharedCheck_3050_;
goto v_resetjp_3042_;
}
v_resetjp_3042_:
{
lean_object* v___x_3045_; lean_object* v___x_3047_; 
v___x_3045_ = l_Lean_Grind_CommRing_Power_toExpr(v_p_3040_);
if (v_isShared_3044_ == 0)
{
lean_ctor_set_tag(v___x_3043_, 7);
lean_ctor_set(v___x_3043_, 1, v___x_3045_);
lean_ctor_set(v___x_3043_, 0, v_acc_3039_);
v___x_3047_ = v___x_3043_;
goto v_reusejp_3046_;
}
else
{
lean_object* v_reuseFailAlloc_3049_; 
v_reuseFailAlloc_3049_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3049_, 0, v_acc_3039_);
lean_ctor_set(v_reuseFailAlloc_3049_, 1, v___x_3045_);
v___x_3047_ = v_reuseFailAlloc_3049_;
goto v_reusejp_3046_;
}
v_reusejp_3046_:
{
v_m_3038_ = v_m_3041_;
v_acc_3039_ = v___x_3047_;
goto _start;
}
}
}
else
{
return v_acc_3039_;
}
}
}
static lean_object* _init_l_Lean_Grind_CommRing_Mon_toExpr___closed__0(void){
_start:
{
lean_object* v___x_3051_; lean_object* v___x_3052_; 
v___x_3051_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___x_3052_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3052_, 0, v___x_3051_);
return v___x_3052_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_toExpr(lean_object* v_m_3053_){
_start:
{
if (!lean_is_scalar(v_m_3053_))
{
lean_object* v_p_3055_; lean_object* v_m_3056_; lean_object* v___x_3057_; lean_object* v___x_3058_; 
v_p_3055_ = lean_ctor_get(v_m_3053_, 0);
lean_inc_ref(v_p_3055_);
v_m_3056_ = lean_ctor_get(v_m_3053_, 1);
lean_inc(v_m_3056_);
lean_dec_ref_known(v_m_3053_, 2);
v___x_3057_ = l_Lean_Grind_CommRing_Power_toExpr(v_p_3055_);
v___x_3058_ = l_Lean_Grind_CommRing_Mon_toExpr_go(v_m_3056_, v___x_3057_);
return v___x_3058_;
}
else
{
lean_object* v___x_3054_; 
v___x_3054_ = lean_obj_once(&l_Lean_Grind_CommRing_Mon_toExpr___closed__0, &l_Lean_Grind_CommRing_Mon_toExpr___closed__0_once, _init_l_Lean_Grind_CommRing_Mon_toExpr___closed__0);
return v___x_3054_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_toExpr_goTerm(lean_object* v_k_3059_, lean_object* v_m_3060_){
_start:
{
lean_object* v___x_3061_; uint8_t v___x_3062_; 
v___x_3061_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprExpr_repr___closed__4, &l_Lean_Grind_CommRing_instReprExpr_repr___closed__4_once, _init_l_Lean_Grind_CommRing_instReprExpr_repr___closed__4);
v___x_3062_ = lean_int_dec_eq(v_k_3059_, v___x_3061_);
if (v___x_3062_ == 0)
{
lean_object* v___x_3063_; lean_object* v___x_3064_; lean_object* v___x_3065_; 
v___x_3063_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3063_, 0, v_k_3059_);
v___x_3064_ = l_Lean_Grind_CommRing_Mon_toExpr(v_m_3060_);
v___x_3065_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3065_, 0, v___x_3063_);
lean_ctor_set(v___x_3065_, 1, v___x_3064_);
return v___x_3065_;
}
else
{
lean_object* v___x_3066_; 
lean_dec(v_k_3059_);
v___x_3066_ = l_Lean_Grind_CommRing_Mon_toExpr(v_m_3060_);
return v___x_3066_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_toExpr_go(lean_object* v_p_3067_, lean_object* v_acc_3068_){
_start:
{
if (lean_ptr_tag(v_p_3067_) == 0)
{
lean_object* v_k_3069_; lean_object* v___x_3071_; uint8_t v_isShared_3072_; uint8_t v_isSharedCheck_3079_; 
v_k_3069_ = lean_ctor_get(v_p_3067_, 0);
v_isSharedCheck_3079_ = !lean_is_exclusive(v_p_3067_);
if (v_isSharedCheck_3079_ == 0)
{
v___x_3071_ = v_p_3067_;
v_isShared_3072_ = v_isSharedCheck_3079_;
goto v_resetjp_3070_;
}
else
{
lean_inc(v_k_3069_);
lean_dec(v_p_3067_);
v___x_3071_ = lean_box(0);
v_isShared_3072_ = v_isSharedCheck_3079_;
goto v_resetjp_3070_;
}
v_resetjp_3070_:
{
lean_object* v___x_3073_; uint8_t v___x_3074_; 
v___x_3073_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedExpr_default___closed__0);
v___x_3074_ = lean_int_dec_eq(v_k_3069_, v___x_3073_);
if (v___x_3074_ == 0)
{
lean_object* v___x_3076_; 
if (v_isShared_3072_ == 0)
{
v___x_3076_ = v___x_3071_;
goto v_reusejp_3075_;
}
else
{
lean_object* v_reuseFailAlloc_3078_; 
v_reuseFailAlloc_3078_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3078_, 0, v_k_3069_);
v___x_3076_ = v_reuseFailAlloc_3078_;
goto v_reusejp_3075_;
}
v_reusejp_3075_:
{
lean_object* v___x_3077_; 
v___x_3077_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3077_, 0, v_acc_3068_);
lean_ctor_set(v___x_3077_, 1, v___x_3076_);
return v___x_3077_;
}
}
else
{
lean_del_object(v___x_3071_);
lean_dec(v_k_3069_);
return v_acc_3068_;
}
}
}
else
{
lean_object* v_k_3080_; lean_object* v_v_3081_; lean_object* v_p_3082_; lean_object* v___x_3083_; lean_object* v___x_3084_; 
v_k_3080_ = lean_ctor_get(v_p_3067_, 0);
lean_inc(v_k_3080_);
v_v_3081_ = lean_ctor_get(v_p_3067_, 1);
lean_inc(v_v_3081_);
v_p_3082_ = lean_ctor_get(v_p_3067_, 2);
lean_inc_ref(v_p_3082_);
lean_dec_ref_known(v_p_3067_, 3);
v___x_3083_ = l_Lean_Grind_CommRing_Poly_toExpr_goTerm(v_k_3080_, v_v_3081_);
v___x_3084_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3084_, 0, v_acc_3068_);
lean_ctor_set(v___x_3084_, 1, v___x_3083_);
v_p_3067_ = v_p_3082_;
v_acc_3068_ = v___x_3084_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_toExpr(lean_object* v_p_3086_){
_start:
{
if (lean_ptr_tag(v_p_3086_) == 0)
{
lean_object* v_k_3087_; lean_object* v___x_3089_; uint8_t v_isShared_3090_; uint8_t v_isSharedCheck_3094_; 
v_k_3087_ = lean_ctor_get(v_p_3086_, 0);
v_isSharedCheck_3094_ = !lean_is_exclusive(v_p_3086_);
if (v_isSharedCheck_3094_ == 0)
{
v___x_3089_ = v_p_3086_;
v_isShared_3090_ = v_isSharedCheck_3094_;
goto v_resetjp_3088_;
}
else
{
lean_inc(v_k_3087_);
lean_dec(v_p_3086_);
v___x_3089_ = lean_box(0);
v_isShared_3090_ = v_isSharedCheck_3094_;
goto v_resetjp_3088_;
}
v_resetjp_3088_:
{
lean_object* v___x_3092_; 
if (v_isShared_3090_ == 0)
{
v___x_3092_ = v___x_3089_;
goto v_reusejp_3091_;
}
else
{
lean_object* v_reuseFailAlloc_3093_; 
v_reuseFailAlloc_3093_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3093_, 0, v_k_3087_);
v___x_3092_ = v_reuseFailAlloc_3093_;
goto v_reusejp_3091_;
}
v_reusejp_3091_:
{
return v___x_3092_;
}
}
}
else
{
lean_object* v_k_3095_; lean_object* v_v_3096_; lean_object* v_p_3097_; lean_object* v___x_3098_; lean_object* v___x_3099_; 
v_k_3095_ = lean_ctor_get(v_p_3086_, 0);
lean_inc(v_k_3095_);
v_v_3096_ = lean_ctor_get(v_p_3086_, 1);
lean_inc(v_v_3096_);
v_p_3097_ = lean_ctor_get(v_p_3086_, 2);
lean_inc_ref(v_p_3097_);
lean_dec_ref_known(v_p_3086_, 3);
v___x_3098_ = l_Lean_Grind_CommRing_Poly_toExpr_goTerm(v_k_3095_, v_v_3096_);
v___x_3099_ = l_Lean_Grind_CommRing_Poly_toExpr_go(v_p_3097_, v___x_3098_);
return v___x_3099_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteList___redArg(lean_object* v_inst_3100_, lean_object* v_ctx_3101_, lean_object* v_x_3102_){
_start:
{
if (!lean_is_scalar(v_x_3102_))
{
lean_object* v_toSemiring_3107_; lean_object* v_toAdd_3108_; lean_object* v_head_3109_; lean_object* v_tail_3110_; lean_object* v___x_3111_; lean_object* v___x_3112_; lean_object* v___x_3113_; 
v_toSemiring_3107_ = lean_ctor_get(v_inst_3100_, 0);
v_toAdd_3108_ = lean_ctor_get(v_toSemiring_3107_, 0);
lean_inc(v_toAdd_3108_);
v_head_3109_ = lean_ctor_get(v_x_3102_, 0);
lean_inc(v_head_3109_);
v_tail_3110_ = lean_ctor_get(v_x_3102_, 1);
lean_inc(v_tail_3110_);
lean_dec_ref_known(v_x_3102_, 2);
lean_inc_ref(v_inst_3100_);
v___x_3111_ = l_Lean_Grind_CommRing_Poly_denote___redArg(v_inst_3100_, v_ctx_3101_, v_head_3109_);
v___x_3112_ = l_Lean_Grind_CommRing_Poly_denoteList___redArg(v_inst_3100_, v_ctx_3101_, v_tail_3110_);
v___x_3113_ = lean_apply_2(v_toAdd_3108_, v___x_3111_, v___x_3112_);
return v___x_3113_;
}
else
{
lean_object* v_toSemiring_3103_; lean_object* v_ofNat_3104_; lean_object* v___x_3105_; lean_object* v___x_3106_; 
v_toSemiring_3103_ = lean_ctor_get(v_inst_3100_, 0);
lean_inc_ref(v_toSemiring_3103_);
lean_dec_ref(v_inst_3100_);
v_ofNat_3104_ = lean_ctor_get(v_toSemiring_3103_, 3);
lean_inc(v_ofNat_3104_);
lean_dec_ref(v_toSemiring_3103_);
v___x_3105_ = lean_unsigned_to_nat(0u);
v___x_3106_ = lean_apply_1(v_ofNat_3104_, v___x_3105_);
return v___x_3106_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteList___redArg___boxed(lean_object* v_inst_3114_, lean_object* v_ctx_3115_, lean_object* v_x_3116_){
_start:
{
lean_object* v_res_3117_; 
v_res_3117_ = l_Lean_Grind_CommRing_Poly_denoteList___redArg(v_inst_3114_, v_ctx_3115_, v_x_3116_);
lean_dec_ref(v_ctx_3115_);
return v_res_3117_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteList(lean_object* v_00_u03b1_3118_, lean_object* v_inst_3119_, lean_object* v_ctx_3120_, lean_object* v_x_3121_){
_start:
{
lean_object* v___x_3122_; 
v___x_3122_ = l_Lean_Grind_CommRing_Poly_denoteList___redArg(v_inst_3119_, v_ctx_3120_, v_x_3121_);
return v___x_3122_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteList___boxed(lean_object* v_00_u03b1_3123_, lean_object* v_inst_3124_, lean_object* v_ctx_3125_, lean_object* v_x_3126_){
_start:
{
lean_object* v_res_3127_; 
v_res_3127_ = l_Lean_Grind_CommRing_Poly_denoteList(v_00_u03b1_3123_, v_inst_3124_, v_ctx_3125_, v_x_3126_);
lean_dec_ref(v_ctx_3125_);
return v_res_3127_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denoteAsIntModule_go___redArg(lean_object* v_inst_3128_, lean_object* v_ctx_3129_, lean_object* v_m_3130_, lean_object* v_acc_3131_){
_start:
{
if (!lean_is_scalar(v_m_3130_))
{
lean_object* v_toSemiring_3132_; lean_object* v_toMul_3133_; lean_object* v_ofNat_3134_; lean_object* v_npow_3135_; lean_object* v_p_3136_; lean_object* v_m_3137_; lean_object* v___y_3139_; lean_object* v_x_3142_; lean_object* v_k_3143_; lean_object* v___x_3144_; uint8_t v___x_3145_; 
v_toSemiring_3132_ = lean_ctor_get(v_inst_3128_, 0);
v_toMul_3133_ = lean_ctor_get(v_toSemiring_3132_, 1);
v_ofNat_3134_ = lean_ctor_get(v_toSemiring_3132_, 3);
v_npow_3135_ = lean_ctor_get(v_toSemiring_3132_, 5);
v_p_3136_ = lean_ctor_get(v_m_3130_, 0);
lean_inc_ref(v_p_3136_);
v_m_3137_ = lean_ctor_get(v_m_3130_, 1);
lean_inc(v_m_3137_);
lean_dec_ref_known(v_m_3130_, 2);
v_x_3142_ = lean_ctor_get(v_p_3136_, 0);
lean_inc(v_x_3142_);
v_k_3143_ = lean_ctor_get(v_p_3136_, 1);
lean_inc(v_k_3143_);
lean_dec_ref(v_p_3136_);
v___x_3144_ = lean_unsigned_to_nat(0u);
v___x_3145_ = lean_nat_dec_eq(v_k_3143_, v___x_3144_);
if (v___x_3145_ == 0)
{
lean_object* v___x_3146_; uint8_t v___x_3147_; 
v___x_3146_ = lean_unsigned_to_nat(1u);
v___x_3147_ = lean_nat_dec_eq(v_k_3143_, v___x_3146_);
if (v___x_3147_ == 0)
{
lean_object* v___x_3148_; lean_object* v___x_3149_; 
v___x_3148_ = l_Lean_RArray_getImpl___redArg(v_ctx_3129_, v_x_3142_);
lean_dec(v_x_3142_);
lean_inc(v_npow_3135_);
v___x_3149_ = lean_apply_2(v_npow_3135_, v___x_3148_, v_k_3143_);
v___y_3139_ = v___x_3149_;
goto v___jp_3138_;
}
else
{
lean_object* v___x_3150_; 
lean_dec(v_k_3143_);
v___x_3150_ = l_Lean_RArray_getImpl___redArg(v_ctx_3129_, v_x_3142_);
lean_dec(v_x_3142_);
v___y_3139_ = v___x_3150_;
goto v___jp_3138_;
}
}
else
{
lean_object* v___x_3151_; lean_object* v___x_3152_; 
lean_dec(v_k_3143_);
lean_dec(v_x_3142_);
v___x_3151_ = lean_unsigned_to_nat(1u);
lean_inc(v_ofNat_3134_);
v___x_3152_ = lean_apply_1(v_ofNat_3134_, v___x_3151_);
v___y_3139_ = v___x_3152_;
goto v___jp_3138_;
}
v___jp_3138_:
{
lean_object* v___x_3140_; 
lean_inc(v_toMul_3133_);
v___x_3140_ = lean_apply_2(v_toMul_3133_, v_acc_3131_, v___y_3139_);
v_m_3130_ = v_m_3137_;
v_acc_3131_ = v___x_3140_;
goto _start;
}
}
else
{
lean_dec_ref(v_inst_3128_);
return v_acc_3131_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denoteAsIntModule_go___redArg___boxed(lean_object* v_inst_3153_, lean_object* v_ctx_3154_, lean_object* v_m_3155_, lean_object* v_acc_3156_){
_start:
{
lean_object* v_res_3157_; 
v_res_3157_ = l_Lean_Grind_CommRing_Mon_denoteAsIntModule_go___redArg(v_inst_3153_, v_ctx_3154_, v_m_3155_, v_acc_3156_);
lean_dec_ref(v_ctx_3154_);
return v_res_3157_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denoteAsIntModule_go(lean_object* v_00_u03b1_3158_, lean_object* v_inst_3159_, lean_object* v_ctx_3160_, lean_object* v_m_3161_, lean_object* v_acc_3162_){
_start:
{
lean_object* v___x_3163_; 
v___x_3163_ = l_Lean_Grind_CommRing_Mon_denoteAsIntModule_go___redArg(v_inst_3159_, v_ctx_3160_, v_m_3161_, v_acc_3162_);
return v___x_3163_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denoteAsIntModule_go___boxed(lean_object* v_00_u03b1_3164_, lean_object* v_inst_3165_, lean_object* v_ctx_3166_, lean_object* v_m_3167_, lean_object* v_acc_3168_){
_start:
{
lean_object* v_res_3169_; 
v_res_3169_ = l_Lean_Grind_CommRing_Mon_denoteAsIntModule_go(v_00_u03b1_3164_, v_inst_3165_, v_ctx_3166_, v_m_3167_, v_acc_3168_);
lean_dec_ref(v_ctx_3166_);
return v_res_3169_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denoteAsIntModule___redArg(lean_object* v_inst_3170_, lean_object* v_ctx_3171_, lean_object* v_m_3172_){
_start:
{
if (!lean_is_scalar(v_m_3172_))
{
lean_object* v_toSemiring_3177_; lean_object* v_p_3178_; lean_object* v_m_3179_; lean_object* v_ofNat_3180_; lean_object* v_npow_3181_; lean_object* v_x_3182_; lean_object* v_k_3183_; lean_object* v___x_3184_; uint8_t v___x_3185_; 
v_toSemiring_3177_ = lean_ctor_get(v_inst_3170_, 0);
v_p_3178_ = lean_ctor_get(v_m_3172_, 0);
lean_inc_ref(v_p_3178_);
v_m_3179_ = lean_ctor_get(v_m_3172_, 1);
lean_inc(v_m_3179_);
lean_dec_ref_known(v_m_3172_, 2);
v_ofNat_3180_ = lean_ctor_get(v_toSemiring_3177_, 3);
v_npow_3181_ = lean_ctor_get(v_toSemiring_3177_, 5);
v_x_3182_ = lean_ctor_get(v_p_3178_, 0);
lean_inc(v_x_3182_);
v_k_3183_ = lean_ctor_get(v_p_3178_, 1);
lean_inc(v_k_3183_);
lean_dec_ref(v_p_3178_);
v___x_3184_ = lean_unsigned_to_nat(0u);
v___x_3185_ = lean_nat_dec_eq(v_k_3183_, v___x_3184_);
if (v___x_3185_ == 0)
{
lean_object* v___x_3186_; uint8_t v___x_3187_; 
v___x_3186_ = lean_unsigned_to_nat(1u);
v___x_3187_ = lean_nat_dec_eq(v_k_3183_, v___x_3186_);
if (v___x_3187_ == 0)
{
lean_object* v___x_3188_; lean_object* v___x_3189_; lean_object* v___x_3190_; 
v___x_3188_ = l_Lean_RArray_getImpl___redArg(v_ctx_3171_, v_x_3182_);
lean_dec(v_x_3182_);
lean_inc(v_npow_3181_);
v___x_3189_ = lean_apply_2(v_npow_3181_, v___x_3188_, v_k_3183_);
v___x_3190_ = l_Lean_Grind_CommRing_Mon_denoteAsIntModule_go___redArg(v_inst_3170_, v_ctx_3171_, v_m_3179_, v___x_3189_);
return v___x_3190_;
}
else
{
lean_object* v___x_3191_; lean_object* v___x_3192_; 
lean_dec(v_k_3183_);
v___x_3191_ = l_Lean_RArray_getImpl___redArg(v_ctx_3171_, v_x_3182_);
lean_dec(v_x_3182_);
v___x_3192_ = l_Lean_Grind_CommRing_Mon_denoteAsIntModule_go___redArg(v_inst_3170_, v_ctx_3171_, v_m_3179_, v___x_3191_);
return v___x_3192_;
}
}
else
{
lean_object* v___x_3193_; lean_object* v___x_3194_; lean_object* v___x_3195_; 
lean_dec(v_k_3183_);
lean_dec(v_x_3182_);
v___x_3193_ = lean_unsigned_to_nat(1u);
lean_inc(v_ofNat_3180_);
v___x_3194_ = lean_apply_1(v_ofNat_3180_, v___x_3193_);
v___x_3195_ = l_Lean_Grind_CommRing_Mon_denoteAsIntModule_go___redArg(v_inst_3170_, v_ctx_3171_, v_m_3179_, v___x_3194_);
return v___x_3195_;
}
}
else
{
lean_object* v_toSemiring_3173_; lean_object* v_ofNat_3174_; lean_object* v___x_3175_; lean_object* v___x_3176_; 
v_toSemiring_3173_ = lean_ctor_get(v_inst_3170_, 0);
lean_inc_ref(v_toSemiring_3173_);
lean_dec_ref(v_inst_3170_);
v_ofNat_3174_ = lean_ctor_get(v_toSemiring_3173_, 3);
lean_inc(v_ofNat_3174_);
lean_dec_ref(v_toSemiring_3173_);
v___x_3175_ = lean_unsigned_to_nat(1u);
v___x_3176_ = lean_apply_1(v_ofNat_3174_, v___x_3175_);
return v___x_3176_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denoteAsIntModule___redArg___boxed(lean_object* v_inst_3196_, lean_object* v_ctx_3197_, lean_object* v_m_3198_){
_start:
{
lean_object* v_res_3199_; 
v_res_3199_ = l_Lean_Grind_CommRing_Mon_denoteAsIntModule___redArg(v_inst_3196_, v_ctx_3197_, v_m_3198_);
lean_dec_ref(v_ctx_3197_);
return v_res_3199_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denoteAsIntModule(lean_object* v_00_u03b1_3200_, lean_object* v_inst_3201_, lean_object* v_ctx_3202_, lean_object* v_m_3203_){
_start:
{
lean_object* v___x_3204_; 
v___x_3204_ = l_Lean_Grind_CommRing_Mon_denoteAsIntModule___redArg(v_inst_3201_, v_ctx_3202_, v_m_3203_);
return v___x_3204_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_denoteAsIntModule___boxed(lean_object* v_00_u03b1_3205_, lean_object* v_inst_3206_, lean_object* v_ctx_3207_, lean_object* v_m_3208_){
_start:
{
lean_object* v_res_3209_; 
v_res_3209_ = l_Lean_Grind_CommRing_Mon_denoteAsIntModule(v_00_u03b1_3205_, v_inst_3206_, v_ctx_3207_, v_m_3208_);
lean_dec_ref(v_ctx_3207_);
return v_res_3209_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteAsIntModule___redArg(lean_object* v_inst_3210_, lean_object* v_ctx_3211_, lean_object* v_p_3212_){
_start:
{
lean_object* v___x_3213_; 
lean_inc_ref(v_inst_3210_);
v___x_3213_ = l_Lean_Grind_Ring_toIntModule___redArg(v_inst_3210_);
if (lean_ptr_tag(v_p_3212_) == 0)
{
lean_object* v_toSemiring_3214_; lean_object* v_zsmul_3215_; lean_object* v_ofNat_3216_; lean_object* v_k_3217_; lean_object* v___x_3218_; lean_object* v___x_3219_; lean_object* v___x_3220_; 
v_toSemiring_3214_ = lean_ctor_get(v_inst_3210_, 0);
lean_inc_ref(v_toSemiring_3214_);
lean_dec_ref(v_inst_3210_);
v_zsmul_3215_ = lean_ctor_get(v___x_3213_, 2);
lean_inc(v_zsmul_3215_);
lean_dec_ref(v___x_3213_);
v_ofNat_3216_ = lean_ctor_get(v_toSemiring_3214_, 3);
lean_inc(v_ofNat_3216_);
lean_dec_ref(v_toSemiring_3214_);
v_k_3217_ = lean_ctor_get(v_p_3212_, 0);
lean_inc(v_k_3217_);
lean_dec_ref_known(v_p_3212_, 1);
v___x_3218_ = lean_unsigned_to_nat(1u);
v___x_3219_ = lean_apply_1(v_ofNat_3216_, v___x_3218_);
v___x_3220_ = lean_apply_2(v_zsmul_3215_, v_k_3217_, v___x_3219_);
return v___x_3220_;
}
else
{
lean_object* v_toSemiring_3221_; lean_object* v_zsmul_3222_; lean_object* v_toAdd_3223_; lean_object* v_k_3224_; lean_object* v_v_3225_; lean_object* v_p_3226_; lean_object* v___x_3227_; lean_object* v___x_3228_; lean_object* v___x_3229_; lean_object* v___x_3230_; 
v_toSemiring_3221_ = lean_ctor_get(v_inst_3210_, 0);
v_zsmul_3222_ = lean_ctor_get(v___x_3213_, 2);
lean_inc(v_zsmul_3222_);
lean_dec_ref(v___x_3213_);
v_toAdd_3223_ = lean_ctor_get(v_toSemiring_3221_, 0);
lean_inc(v_toAdd_3223_);
v_k_3224_ = lean_ctor_get(v_p_3212_, 0);
lean_inc(v_k_3224_);
v_v_3225_ = lean_ctor_get(v_p_3212_, 1);
lean_inc(v_v_3225_);
v_p_3226_ = lean_ctor_get(v_p_3212_, 2);
lean_inc_ref(v_p_3226_);
lean_dec_ref_known(v_p_3212_, 3);
lean_inc_ref(v_inst_3210_);
v___x_3227_ = l_Lean_Grind_CommRing_Mon_denoteAsIntModule___redArg(v_inst_3210_, v_ctx_3211_, v_v_3225_);
v___x_3228_ = lean_apply_2(v_zsmul_3222_, v_k_3224_, v___x_3227_);
v___x_3229_ = l_Lean_Grind_CommRing_Poly_denoteAsIntModule___redArg(v_inst_3210_, v_ctx_3211_, v_p_3226_);
v___x_3230_ = lean_apply_2(v_toAdd_3223_, v___x_3228_, v___x_3229_);
return v___x_3230_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteAsIntModule___redArg___boxed(lean_object* v_inst_3231_, lean_object* v_ctx_3232_, lean_object* v_p_3233_){
_start:
{
lean_object* v_res_3234_; 
v_res_3234_ = l_Lean_Grind_CommRing_Poly_denoteAsIntModule___redArg(v_inst_3231_, v_ctx_3232_, v_p_3233_);
lean_dec_ref(v_ctx_3232_);
return v_res_3234_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteAsIntModule(lean_object* v_00_u03b1_3235_, lean_object* v_inst_3236_, lean_object* v_ctx_3237_, lean_object* v_p_3238_){
_start:
{
lean_object* v___x_3239_; 
v___x_3239_ = l_Lean_Grind_CommRing_Poly_denoteAsIntModule___redArg(v_inst_3236_, v_ctx_3237_, v_p_3238_);
return v___x_3239_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteAsIntModule___boxed(lean_object* v_00_u03b1_3240_, lean_object* v_inst_3241_, lean_object* v_ctx_3242_, lean_object* v_p_3243_){
_start:
{
lean_object* v_res_3244_; 
v_res_3244_ = l_Lean_Grind_CommRing_Poly_denoteAsIntModule(v_00_u03b1_3240_, v_inst_3241_, v_ctx_3242_, v_p_3243_);
lean_dec_ref(v_ctx_3242_);
return v_res_3244_;
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_eq__gcd__cert(lean_object* v_a_3245_, lean_object* v_b_3246_, lean_object* v_p_u2081_3247_, lean_object* v_p_u2082_3248_, lean_object* v_p_3249_){
_start:
{
if (lean_ptr_tag(v_p_u2081_3247_) == 0)
{
if (lean_ptr_tag(v_p_u2082_3248_) == 0)
{
if (lean_ptr_tag(v_p_3249_) == 0)
{
lean_object* v_k_3250_; lean_object* v_k_3251_; lean_object* v_k_3252_; lean_object* v___x_3253_; lean_object* v___x_3254_; lean_object* v___x_3255_; uint8_t v___x_3256_; 
v_k_3250_ = lean_ctor_get(v_p_u2081_3247_, 0);
v_k_3251_ = lean_ctor_get(v_p_u2082_3248_, 0);
v_k_3252_ = lean_ctor_get(v_p_3249_, 0);
v___x_3253_ = lean_int_mul(v_a_3245_, v_k_3250_);
v___x_3254_ = lean_int_mul(v_b_3246_, v_k_3251_);
v___x_3255_ = lean_int_add(v___x_3253_, v___x_3254_);
lean_dec(v___x_3254_);
lean_dec(v___x_3253_);
v___x_3256_ = lean_int_dec_eq(v_k_3252_, v___x_3255_);
lean_dec(v___x_3255_);
return v___x_3256_;
}
else
{
uint8_t v___x_3257_; 
v___x_3257_ = 0;
return v___x_3257_;
}
}
else
{
uint8_t v___x_3258_; 
v___x_3258_ = 0;
return v___x_3258_;
}
}
else
{
uint8_t v___x_3259_; 
v___x_3259_ = 0;
return v___x_3259_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_eq__gcd__cert___boxed(lean_object* v_a_3260_, lean_object* v_b_3261_, lean_object* v_p_u2081_3262_, lean_object* v_p_u2082_3263_, lean_object* v_p_3264_){
_start:
{
uint8_t v_res_3265_; lean_object* v_r_3266_; 
v_res_3265_ = l_Lean_Grind_CommRing_eq__gcd__cert(v_a_3260_, v_b_3261_, v_p_u2081_3262_, v_p_u2082_3263_, v_p_3264_);
lean_dec_ref(v_p_3264_);
lean_dec_ref(v_p_u2082_3263_);
lean_dec_ref(v_p_u2081_3262_);
lean_dec(v_b_3261_);
lean_dec(v_a_3260_);
v_r_3266_ = lean_box(v_res_3265_);
return v_r_3266_;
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
