// Lean compiler output
// Module: Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
// Imports: public import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat import Init.Omega import Lean.Util.SafeExponentiation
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
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_getFinValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_mkRawNatLit(lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkNatLit(lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_registerBuiltinDSimproc(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(lean_object*, uint8_t, lean_object*);
struct lean_results_1 l_Lean_Meta_getNatValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_evalPropStep___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_registerBuiltinSimproc(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Fin_shiftRight(lean_object*, lean_object*, lean_object*);
lean_object* l_Fin_mul(lean_object*, lean_object*, lean_object*);
lean_object* l_Fin_succ___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_addSimprocBuiltinAttr(lean_object*, uint8_t, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* lean_nat_powmod(lean_object*, lean_object*, lean_object*);
lean_object* l_Fin_xor(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_evalNat(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Fin_sub(lean_object*, lean_object*, lean_object*);
lean_object* l_Fin_add(lean_object*, lean_object*, lean_object*);
lean_object* l_Fin_lor(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_checkShiftLeft(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Fin_shiftLeft(lean_object*, lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* l_Fin_land(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instDecidableEqValue_decEq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instDecidableEqValue_decEq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instDecidableEqValue(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instDecidableEqValue___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr_spec__0(lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "{ "};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "n"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__1_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__2_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__4_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__5_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__3_value),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__5_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__6_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__7;
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__8_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__8_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__9_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "value"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__10 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__10_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__10_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__11 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__11_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__12;
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " }"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__13 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__13_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__14;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__15;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__0_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__16 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__16_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__13_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__17 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__17_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 2}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "OfNat"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ofNat"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(135, 241, 166, 108, 243, 216, 193, 244)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(2, 108, 58, 34, 100, 49, 50, 216)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__3_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__4;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__5;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6;
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fin"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__8_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9;
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "instOfNat"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__10 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__10_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__11_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__10_value),LEAN_SCALAR_PTR_LITERAL(92, 84, 52, 176, 228, 163, 228, 83)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__11 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__11_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12;
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__13 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__13_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "instNeZeroSucc"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__14 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__14_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__15_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__13_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__15_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__14_value),LEAN_SCALAR_PTR_LITERAL(163, 205, 35, 215, 215, 220, 7, 150)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__15 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__15_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNatOp___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNatOp___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNatOp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNatOp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBin___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBin___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBin(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBin___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBinPred___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 2}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBinPred___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBinPred___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBinPred___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBinPred___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBinPred(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBinPred___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Bool"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(117, 151, 161, 190, 111, 237, 188, 218)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__3;
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(22, 245, 194, 28, 184, 9, 113, 128)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__5_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__6;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Fin_reduceSucc___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "succ"};
static const lean_object* l_Fin_reduceSucc___redArg___closed__0 = (const lean_object*)&l_Fin_reduceSucc___redArg___closed__0_value;
static const lean_ctor_object l_Fin_reduceSucc___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l_Fin_reduceSucc___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Fin_reduceSucc___redArg___closed__1_value_aux_0),((lean_object*)&l_Fin_reduceSucc___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(252, 14, 36, 53, 174, 148, 72, 33)}};
static const lean_object* l_Fin_reduceSucc___redArg___closed__1 = (const lean_object*)&l_Fin_reduceSucc___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Fin_reduceSucc___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceSucc___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Fin_reduceSucc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceSucc___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSucc_declare__36___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_791383148____hygCtx___hyg_20__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "reduceSucc"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSucc_declare__36___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_791383148____hygCtx___hyg_20_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSucc_declare__36___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_791383148____hygCtx___hyg_20__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSucc_declare__36___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_791383148____hygCtx___hyg_20__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSucc_declare__36___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_791383148____hygCtx___hyg_20__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSucc_declare__36___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_791383148____hygCtx___hyg_20__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSucc_declare__36___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_791383148____hygCtx___hyg_20__value),LEAN_SCALAR_PTR_LITERAL(70, 241, 165, 75, 234, 146, 18, 15)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSucc_declare__36___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_791383148____hygCtx___hyg_20_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSucc_declare__36___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_791383148____hygCtx___hyg_20__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSucc_declare__36___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_791383148____hygCtx___hyg_20__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l_Fin_reduceSucc___redArg___closed__1_value),((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSucc_declare__36___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_791383148____hygCtx___hyg_20_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSucc_declare__36___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_791383148____hygCtx___hyg_20__value;
static const lean_array_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSucc_declare__36___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_791383148____hygCtx___hyg_20__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 246}, .m_size = 3, .m_capacity = 3, .m_data = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSucc_declare__36___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_791383148____hygCtx___hyg_20__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSucc_declare__36___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_791383148____hygCtx___hyg_20_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSucc_declare__36___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_791383148____hygCtx___hyg_20__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSucc_declare__36_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_791383148____hygCtx___hyg_20_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSucc_declare__36_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_791383148____hygCtx___hyg_20____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSucc___regBuiltin_Fin_reduceSucc_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_791383148____hygCtx___hyg_22__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSucc___regBuiltin_Fin_reduceSucc_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_791383148____hygCtx___hyg_22_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSucc___regBuiltin_Fin_reduceSucc_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_791383148____hygCtx___hyg_22_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSucc___regBuiltin_Fin_reduceSucc_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_791383148____hygCtx___hyg_22____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSucc___regBuiltin_Fin_reduceSucc_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_791383148____hygCtx___hyg_24_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSucc___regBuiltin_Fin_reduceSucc_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_791383148____hygCtx___hyg_24____boxed(lean_object*);
static const lean_string_object l_Fin_reduceRev___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "rev"};
static const lean_object* l_Fin_reduceRev___redArg___closed__0 = (const lean_object*)&l_Fin_reduceRev___redArg___closed__0_value;
static const lean_ctor_object l_Fin_reduceRev___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l_Fin_reduceRev___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Fin_reduceRev___redArg___closed__1_value_aux_0),((lean_object*)&l_Fin_reduceRev___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(22, 4, 185, 91, 40, 121, 242, 146)}};
static const lean_object* l_Fin_reduceRev___redArg___closed__1 = (const lean_object*)&l_Fin_reduceRev___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Fin_reduceRev___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceRev___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Fin_reduceRev(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceRev___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceRev_declare__41___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1908203373____hygCtx___hyg_20__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "reduceRev"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceRev_declare__41___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1908203373____hygCtx___hyg_20_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceRev_declare__41___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1908203373____hygCtx___hyg_20__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceRev_declare__41___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1908203373____hygCtx___hyg_20__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceRev_declare__41___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1908203373____hygCtx___hyg_20__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceRev_declare__41___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1908203373____hygCtx___hyg_20__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceRev_declare__41___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1908203373____hygCtx___hyg_20__value),LEAN_SCALAR_PTR_LITERAL(235, 69, 83, 89, 221, 51, 94, 89)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceRev_declare__41___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1908203373____hygCtx___hyg_20_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceRev_declare__41___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1908203373____hygCtx___hyg_20__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceRev_declare__41___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1908203373____hygCtx___hyg_20__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l_Fin_reduceRev___redArg___closed__1_value),((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceRev_declare__41___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1908203373____hygCtx___hyg_20_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceRev_declare__41___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1908203373____hygCtx___hyg_20__value;
static const lean_array_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceRev_declare__41___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1908203373____hygCtx___hyg_20__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 246}, .m_size = 3, .m_capacity = 3, .m_data = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceRev_declare__41___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1908203373____hygCtx___hyg_20__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceRev_declare__41___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1908203373____hygCtx___hyg_20_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceRev_declare__41___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1908203373____hygCtx___hyg_20__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceRev_declare__41_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1908203373____hygCtx___hyg_20_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceRev_declare__41_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1908203373____hygCtx___hyg_20____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceRev___regBuiltin_Fin_reduceRev_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1908203373____hygCtx___hyg_22__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceRev___regBuiltin_Fin_reduceRev_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1908203373____hygCtx___hyg_22_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceRev___regBuiltin_Fin_reduceRev_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1908203373____hygCtx___hyg_22_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceRev___regBuiltin_Fin_reduceRev_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1908203373____hygCtx___hyg_22____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceRev___regBuiltin_Fin_reduceRev_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1908203373____hygCtx___hyg_24_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceRev___regBuiltin_Fin_reduceRev_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1908203373____hygCtx___hyg_24____boxed(lean_object*);
static const lean_string_object l_Fin_reduceLast___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "last"};
static const lean_object* l_Fin_reduceLast___redArg___closed__0 = (const lean_object*)&l_Fin_reduceLast___redArg___closed__0_value;
static const lean_ctor_object l_Fin_reduceLast___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l_Fin_reduceLast___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Fin_reduceLast___redArg___closed__1_value_aux_0),((lean_object*)&l_Fin_reduceLast___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(41, 172, 111, 7, 56, 53, 125, 161)}};
static const lean_object* l_Fin_reduceLast___redArg___closed__1 = (const lean_object*)&l_Fin_reduceLast___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Fin_reduceLast___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceLast___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Fin_reduceLast(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceLast___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLast_declare__46___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2283357283____hygCtx___hyg_20__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "reduceLast"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLast_declare__46___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2283357283____hygCtx___hyg_20_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLast_declare__46___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2283357283____hygCtx___hyg_20__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLast_declare__46___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2283357283____hygCtx___hyg_20__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLast_declare__46___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2283357283____hygCtx___hyg_20__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLast_declare__46___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2283357283____hygCtx___hyg_20__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLast_declare__46___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2283357283____hygCtx___hyg_20__value),LEAN_SCALAR_PTR_LITERAL(47, 120, 245, 245, 142, 100, 81, 153)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLast_declare__46___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2283357283____hygCtx___hyg_20_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLast_declare__46___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2283357283____hygCtx___hyg_20__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLast_declare__46___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2283357283____hygCtx___hyg_20__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l_Fin_reduceLast___redArg___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLast_declare__46___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2283357283____hygCtx___hyg_20_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLast_declare__46___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2283357283____hygCtx___hyg_20__value;
static const lean_array_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLast_declare__46___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2283357283____hygCtx___hyg_20__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 246}, .m_size = 2, .m_capacity = 2, .m_data = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLast_declare__46___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2283357283____hygCtx___hyg_20__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLast_declare__46___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2283357283____hygCtx___hyg_20_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLast_declare__46___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2283357283____hygCtx___hyg_20__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLast_declare__46_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2283357283____hygCtx___hyg_20_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLast_declare__46_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2283357283____hygCtx___hyg_20____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLast___regBuiltin_Fin_reduceLast_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2283357283____hygCtx___hyg_22__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLast___regBuiltin_Fin_reduceLast_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2283357283____hygCtx___hyg_22_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLast___regBuiltin_Fin_reduceLast_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2283357283____hygCtx___hyg_22_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLast___regBuiltin_Fin_reduceLast_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2283357283____hygCtx___hyg_22____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLast___regBuiltin_Fin_reduceLast_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2283357283____hygCtx___hyg_24_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLast___regBuiltin_Fin_reduceLast_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2283357283____hygCtx___hyg_24____boxed(lean_object*);
static const lean_string_object l_Fin_reduceAdd___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HAdd"};
static const lean_object* l_Fin_reduceAdd___redArg___closed__0 = (const lean_object*)&l_Fin_reduceAdd___redArg___closed__0_value;
static const lean_string_object l_Fin_reduceAdd___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hAdd"};
static const lean_object* l_Fin_reduceAdd___redArg___closed__1 = (const lean_object*)&l_Fin_reduceAdd___redArg___closed__1_value;
static const lean_ctor_object l_Fin_reduceAdd___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Fin_reduceAdd___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(221, 239, 47, 196, 170, 166, 59, 144)}};
static const lean_ctor_object l_Fin_reduceAdd___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Fin_reduceAdd___redArg___closed__2_value_aux_0),((lean_object*)&l_Fin_reduceAdd___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(134, 172, 115, 219, 189, 252, 56, 148)}};
static const lean_object* l_Fin_reduceAdd___redArg___closed__2 = (const lean_object*)&l_Fin_reduceAdd___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Fin_reduceAdd___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceAdd___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Fin_reduceAdd(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceAdd___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "reduceAdd"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value),LEAN_SCALAR_PTR_LITERAL(8, 167, 230, 175, 222, 73, 36, 15)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l_Fin_reduceAdd___redArg___closed__2_value),((lean_object*)(((size_t)(6) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__8_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value;
static const lean_array_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__4_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*10, .m_other = 0, .m_tag = 246}, .m_size = 10, .m_capacity = 10, .m_data = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__4_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__4_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAdd___regBuiltin_Fin_reduceAdd_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_29__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAdd___regBuiltin_Fin_reduceAdd_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_29_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAdd___regBuiltin_Fin_reduceAdd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_29_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAdd___regBuiltin_Fin_reduceAdd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_29____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAdd___regBuiltin_Fin_reduceAdd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_31_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAdd___regBuiltin_Fin_reduceAdd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_31____boxed(lean_object*);
static const lean_string_object l_Fin_reduceMul___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HMul"};
static const lean_object* l_Fin_reduceMul___redArg___closed__0 = (const lean_object*)&l_Fin_reduceMul___redArg___closed__0_value;
static const lean_string_object l_Fin_reduceMul___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hMul"};
static const lean_object* l_Fin_reduceMul___redArg___closed__1 = (const lean_object*)&l_Fin_reduceMul___redArg___closed__1_value;
static const lean_ctor_object l_Fin_reduceMul___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Fin_reduceMul___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(254, 113, 255, 140, 142, 9, 169, 40)}};
static const lean_ctor_object l_Fin_reduceMul___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Fin_reduceMul___redArg___closed__2_value_aux_0),((lean_object*)&l_Fin_reduceMul___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(248, 227, 200, 215, 229, 255, 92, 22)}};
static const lean_object* l_Fin_reduceMul___redArg___closed__2 = (const lean_object*)&l_Fin_reduceMul___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Fin_reduceMul___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceMul___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Fin_reduceMul(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceMul___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMul_declare__56___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3294261355____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "reduceMul"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMul_declare__56___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3294261355____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMul_declare__56___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3294261355____hygCtx___hyg_27__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMul_declare__56___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3294261355____hygCtx___hyg_27__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMul_declare__56___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3294261355____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMul_declare__56___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3294261355____hygCtx___hyg_27__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMul_declare__56___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3294261355____hygCtx___hyg_27__value),LEAN_SCALAR_PTR_LITERAL(134, 158, 209, 197, 124, 248, 89, 191)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMul_declare__56___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3294261355____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMul_declare__56___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3294261355____hygCtx___hyg_27__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMul_declare__56___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3294261355____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l_Fin_reduceMul___redArg___closed__2_value),((lean_object*)(((size_t)(6) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMul_declare__56___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3294261355____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMul_declare__56___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3294261355____hygCtx___hyg_27__value;
static const lean_array_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMul_declare__56___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3294261355____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*10, .m_other = 0, .m_tag = 246}, .m_size = 10, .m_capacity = 10, .m_data = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMul_declare__56___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3294261355____hygCtx___hyg_27__value),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMul_declare__56___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3294261355____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMul_declare__56___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3294261355____hygCtx___hyg_27__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMul_declare__56_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3294261355____hygCtx___hyg_27_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMul_declare__56_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3294261355____hygCtx___hyg_27____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceMul___regBuiltin_Fin_reduceMul_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3294261355____hygCtx___hyg_29__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceMul___regBuiltin_Fin_reduceMul_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3294261355____hygCtx___hyg_29_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceMul___regBuiltin_Fin_reduceMul_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3294261355____hygCtx___hyg_29_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceMul___regBuiltin_Fin_reduceMul_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3294261355____hygCtx___hyg_29____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceMul___regBuiltin_Fin_reduceMul_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3294261355____hygCtx___hyg_31_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceMul___regBuiltin_Fin_reduceMul_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3294261355____hygCtx___hyg_31____boxed(lean_object*);
static const lean_string_object l_Fin_reduceSub___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HSub"};
static const lean_object* l_Fin_reduceSub___redArg___closed__0 = (const lean_object*)&l_Fin_reduceSub___redArg___closed__0_value;
static const lean_string_object l_Fin_reduceSub___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hSub"};
static const lean_object* l_Fin_reduceSub___redArg___closed__1 = (const lean_object*)&l_Fin_reduceSub___redArg___closed__1_value;
static const lean_ctor_object l_Fin_reduceSub___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Fin_reduceSub___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(121, 130, 45, 212, 110, 237, 236, 233)}};
static const lean_ctor_object l_Fin_reduceSub___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Fin_reduceSub___redArg___closed__2_value_aux_0),((lean_object*)&l_Fin_reduceSub___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(231, 253, 204, 163, 168, 77, 27, 58)}};
static const lean_object* l_Fin_reduceSub___redArg___closed__2 = (const lean_object*)&l_Fin_reduceSub___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Fin_reduceSub___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceSub___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Fin_reduceSub(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceSub___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSub_declare__61___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3249477966____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "reduceSub"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSub_declare__61___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3249477966____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSub_declare__61___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3249477966____hygCtx___hyg_27__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSub_declare__61___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3249477966____hygCtx___hyg_27__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSub_declare__61___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3249477966____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSub_declare__61___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3249477966____hygCtx___hyg_27__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSub_declare__61___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3249477966____hygCtx___hyg_27__value),LEAN_SCALAR_PTR_LITERAL(162, 189, 44, 168, 20, 38, 80, 127)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSub_declare__61___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3249477966____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSub_declare__61___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3249477966____hygCtx___hyg_27__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSub_declare__61___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3249477966____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l_Fin_reduceSub___redArg___closed__2_value),((lean_object*)(((size_t)(6) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSub_declare__61___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3249477966____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSub_declare__61___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3249477966____hygCtx___hyg_27__value;
static const lean_array_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSub_declare__61___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3249477966____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*10, .m_other = 0, .m_tag = 246}, .m_size = 10, .m_capacity = 10, .m_data = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSub_declare__61___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3249477966____hygCtx___hyg_27__value),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSub_declare__61___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3249477966____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSub_declare__61___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3249477966____hygCtx___hyg_27__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSub_declare__61_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3249477966____hygCtx___hyg_27_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSub_declare__61_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3249477966____hygCtx___hyg_27____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSub___regBuiltin_Fin_reduceSub_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3249477966____hygCtx___hyg_29__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSub___regBuiltin_Fin_reduceSub_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3249477966____hygCtx___hyg_29_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSub___regBuiltin_Fin_reduceSub_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3249477966____hygCtx___hyg_29_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSub___regBuiltin_Fin_reduceSub_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3249477966____hygCtx___hyg_29____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSub___regBuiltin_Fin_reduceSub_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3249477966____hygCtx___hyg_31_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSub___regBuiltin_Fin_reduceSub_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3249477966____hygCtx___hyg_31____boxed(lean_object*);
static const lean_string_object l_Fin_reduceDiv___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HDiv"};
static const lean_object* l_Fin_reduceDiv___redArg___closed__0 = (const lean_object*)&l_Fin_reduceDiv___redArg___closed__0_value;
static const lean_string_object l_Fin_reduceDiv___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hDiv"};
static const lean_object* l_Fin_reduceDiv___redArg___closed__1 = (const lean_object*)&l_Fin_reduceDiv___redArg___closed__1_value;
static const lean_ctor_object l_Fin_reduceDiv___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Fin_reduceDiv___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(74, 223, 78, 88, 255, 236, 144, 164)}};
static const lean_ctor_object l_Fin_reduceDiv___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Fin_reduceDiv___redArg___closed__2_value_aux_0),((lean_object*)&l_Fin_reduceDiv___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(26, 183, 188, 240, 156, 118, 170, 84)}};
static const lean_object* l_Fin_reduceDiv___redArg___closed__2 = (const lean_object*)&l_Fin_reduceDiv___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Fin_reduceDiv___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceDiv___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Fin_reduceDiv(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceDiv___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceDiv_declare__66___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3177220161____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "reduceDiv"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceDiv_declare__66___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3177220161____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceDiv_declare__66___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3177220161____hygCtx___hyg_27__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceDiv_declare__66___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3177220161____hygCtx___hyg_27__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceDiv_declare__66___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3177220161____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceDiv_declare__66___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3177220161____hygCtx___hyg_27__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceDiv_declare__66___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3177220161____hygCtx___hyg_27__value),LEAN_SCALAR_PTR_LITERAL(198, 82, 73, 57, 98, 103, 180, 163)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceDiv_declare__66___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3177220161____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceDiv_declare__66___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3177220161____hygCtx___hyg_27__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceDiv_declare__66___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3177220161____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l_Fin_reduceDiv___redArg___closed__2_value),((lean_object*)(((size_t)(6) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceDiv_declare__66___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3177220161____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceDiv_declare__66___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3177220161____hygCtx___hyg_27__value;
static const lean_array_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceDiv_declare__66___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3177220161____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*10, .m_other = 0, .m_tag = 246}, .m_size = 10, .m_capacity = 10, .m_data = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceDiv_declare__66___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3177220161____hygCtx___hyg_27__value),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceDiv_declare__66___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3177220161____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceDiv_declare__66___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3177220161____hygCtx___hyg_27__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceDiv_declare__66_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3177220161____hygCtx___hyg_27_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceDiv_declare__66_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3177220161____hygCtx___hyg_27____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceDiv___regBuiltin_Fin_reduceDiv_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3177220161____hygCtx___hyg_29__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceDiv___regBuiltin_Fin_reduceDiv_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3177220161____hygCtx___hyg_29_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceDiv___regBuiltin_Fin_reduceDiv_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3177220161____hygCtx___hyg_29_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceDiv___regBuiltin_Fin_reduceDiv_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3177220161____hygCtx___hyg_29____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceDiv___regBuiltin_Fin_reduceDiv_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3177220161____hygCtx___hyg_31_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceDiv___regBuiltin_Fin_reduceDiv_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3177220161____hygCtx___hyg_31____boxed(lean_object*);
static const lean_string_object l_Fin_reduceMod___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HMod"};
static const lean_object* l_Fin_reduceMod___redArg___closed__0 = (const lean_object*)&l_Fin_reduceMod___redArg___closed__0_value;
static const lean_string_object l_Fin_reduceMod___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hMod"};
static const lean_object* l_Fin_reduceMod___redArg___closed__1 = (const lean_object*)&l_Fin_reduceMod___redArg___closed__1_value;
static const lean_ctor_object l_Fin_reduceMod___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Fin_reduceMod___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(93, 4, 3, 35, 188, 254, 191, 190)}};
static const lean_ctor_object l_Fin_reduceMod___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Fin_reduceMod___redArg___closed__2_value_aux_0),((lean_object*)&l_Fin_reduceMod___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(120, 199, 142, 238, 9, 44, 94, 134)}};
static const lean_object* l_Fin_reduceMod___redArg___closed__2 = (const lean_object*)&l_Fin_reduceMod___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Fin_reduceMod___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceMod___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Fin_reduceMod(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceMod___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMod_declare__71___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1376000905____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "reduceMod"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMod_declare__71___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1376000905____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMod_declare__71___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1376000905____hygCtx___hyg_27__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMod_declare__71___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1376000905____hygCtx___hyg_27__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMod_declare__71___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1376000905____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMod_declare__71___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1376000905____hygCtx___hyg_27__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMod_declare__71___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1376000905____hygCtx___hyg_27__value),LEAN_SCALAR_PTR_LITERAL(150, 154, 119, 133, 118, 92, 253, 22)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMod_declare__71___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1376000905____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMod_declare__71___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1376000905____hygCtx___hyg_27__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMod_declare__71___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1376000905____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l_Fin_reduceMod___redArg___closed__2_value),((lean_object*)(((size_t)(6) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMod_declare__71___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1376000905____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMod_declare__71___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1376000905____hygCtx___hyg_27__value;
static const lean_array_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMod_declare__71___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1376000905____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*10, .m_other = 0, .m_tag = 246}, .m_size = 10, .m_capacity = 10, .m_data = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMod_declare__71___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1376000905____hygCtx___hyg_27__value),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMod_declare__71___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1376000905____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMod_declare__71___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1376000905____hygCtx___hyg_27__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMod_declare__71_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1376000905____hygCtx___hyg_27_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMod_declare__71_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1376000905____hygCtx___hyg_27____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceMod___regBuiltin_Fin_reduceMod_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1376000905____hygCtx___hyg_29__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceMod___regBuiltin_Fin_reduceMod_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1376000905____hygCtx___hyg_29_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceMod___regBuiltin_Fin_reduceMod_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1376000905____hygCtx___hyg_29_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceMod___regBuiltin_Fin_reduceMod_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1376000905____hygCtx___hyg_29____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceMod___regBuiltin_Fin_reduceMod_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1376000905____hygCtx___hyg_31_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceMod___regBuiltin_Fin_reduceMod_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1376000905____hygCtx___hyg_31____boxed(lean_object*);
static const lean_string_object l_Fin_reducePow___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HPow"};
static const lean_object* l_Fin_reducePow___redArg___closed__0 = (const lean_object*)&l_Fin_reducePow___redArg___closed__0_value;
static const lean_string_object l_Fin_reducePow___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hPow"};
static const lean_object* l_Fin_reducePow___redArg___closed__1 = (const lean_object*)&l_Fin_reducePow___redArg___closed__1_value;
static const lean_ctor_object l_Fin_reducePow___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Fin_reducePow___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 188, 136, 200, 106, 253, 76, 178)}};
static const lean_ctor_object l_Fin_reducePow___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Fin_reducePow___redArg___closed__2_value_aux_0),((lean_object*)&l_Fin_reducePow___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(32, 63, 208, 57, 56, 184, 164, 144)}};
static const lean_object* l_Fin_reducePow___redArg___closed__2 = (const lean_object*)&l_Fin_reducePow___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Fin_reducePow___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reducePow___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Fin_reducePow(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reducePow___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePow_declare__76___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_111440985____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "reducePow"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePow_declare__76___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_111440985____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePow_declare__76___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_111440985____hygCtx___hyg_27__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePow_declare__76___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_111440985____hygCtx___hyg_27__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePow_declare__76___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_111440985____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePow_declare__76___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_111440985____hygCtx___hyg_27__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePow_declare__76___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_111440985____hygCtx___hyg_27__value),LEAN_SCALAR_PTR_LITERAL(157, 209, 64, 214, 122, 38, 28, 200)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePow_declare__76___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_111440985____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePow_declare__76___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_111440985____hygCtx___hyg_27__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePow_declare__76___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_111440985____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l_Fin_reducePow___redArg___closed__2_value),((lean_object*)(((size_t)(6) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePow_declare__76___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_111440985____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePow_declare__76___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_111440985____hygCtx___hyg_27__value;
static const lean_array_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePow_declare__76___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_111440985____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*9, .m_other = 0, .m_tag = 246}, .m_size = 9, .m_capacity = 9, .m_data = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePow_declare__76___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_111440985____hygCtx___hyg_27__value),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePow_declare__76___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_111440985____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePow_declare__76___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_111440985____hygCtx___hyg_27__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePow_declare__76_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_111440985____hygCtx___hyg_27_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePow_declare__76_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_111440985____hygCtx___hyg_27____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reducePow___regBuiltin_Fin_reducePow_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_111440985____hygCtx___hyg_29__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reducePow___regBuiltin_Fin_reducePow_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_111440985____hygCtx___hyg_29_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reducePow___regBuiltin_Fin_reducePow_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_111440985____hygCtx___hyg_29_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reducePow___regBuiltin_Fin_reducePow_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_111440985____hygCtx___hyg_29____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reducePow___regBuiltin_Fin_reducePow_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_111440985____hygCtx___hyg_31_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reducePow___regBuiltin_Fin_reducePow_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_111440985____hygCtx___hyg_31____boxed(lean_object*);
static const lean_string_object l_Fin_reduceAnd___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HAnd"};
static const lean_object* l_Fin_reduceAnd___redArg___closed__0 = (const lean_object*)&l_Fin_reduceAnd___redArg___closed__0_value;
static const lean_string_object l_Fin_reduceAnd___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hAnd"};
static const lean_object* l_Fin_reduceAnd___redArg___closed__1 = (const lean_object*)&l_Fin_reduceAnd___redArg___closed__1_value;
static const lean_ctor_object l_Fin_reduceAnd___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Fin_reduceAnd___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(222, 205, 8, 181, 48, 134, 168, 175)}};
static const lean_ctor_object l_Fin_reduceAnd___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Fin_reduceAnd___redArg___closed__2_value_aux_0),((lean_object*)&l_Fin_reduceAnd___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(54, 171, 107, 112, 94, 43, 106, 200)}};
static const lean_object* l_Fin_reduceAnd___redArg___closed__2 = (const lean_object*)&l_Fin_reduceAnd___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Fin_reduceAnd___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceAnd___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Fin_reduceAnd(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceAnd___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAnd_declare__81___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_466245808____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "reduceAnd"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAnd_declare__81___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_466245808____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAnd_declare__81___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_466245808____hygCtx___hyg_27__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAnd_declare__81___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_466245808____hygCtx___hyg_27__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAnd_declare__81___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_466245808____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAnd_declare__81___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_466245808____hygCtx___hyg_27__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAnd_declare__81___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_466245808____hygCtx___hyg_27__value),LEAN_SCALAR_PTR_LITERAL(245, 39, 198, 79, 20, 208, 34, 106)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAnd_declare__81___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_466245808____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAnd_declare__81___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_466245808____hygCtx___hyg_27__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAnd_declare__81___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_466245808____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l_Fin_reduceAnd___redArg___closed__2_value),((lean_object*)(((size_t)(6) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAnd_declare__81___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_466245808____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAnd_declare__81___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_466245808____hygCtx___hyg_27__value;
static const lean_array_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAnd_declare__81___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_466245808____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*10, .m_other = 0, .m_tag = 246}, .m_size = 10, .m_capacity = 10, .m_data = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAnd_declare__81___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_466245808____hygCtx___hyg_27__value),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAnd_declare__81___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_466245808____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAnd_declare__81___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_466245808____hygCtx___hyg_27__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAnd_declare__81_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_466245808____hygCtx___hyg_27_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAnd_declare__81_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_466245808____hygCtx___hyg_27____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAnd___regBuiltin_Fin_reduceAnd_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_466245808____hygCtx___hyg_29__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAnd___regBuiltin_Fin_reduceAnd_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_466245808____hygCtx___hyg_29_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAnd___regBuiltin_Fin_reduceAnd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_466245808____hygCtx___hyg_29_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAnd___regBuiltin_Fin_reduceAnd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_466245808____hygCtx___hyg_29____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAnd___regBuiltin_Fin_reduceAnd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_466245808____hygCtx___hyg_31_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAnd___regBuiltin_Fin_reduceAnd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_466245808____hygCtx___hyg_31____boxed(lean_object*);
static const lean_string_object l_Fin_reduceOr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "HOr"};
static const lean_object* l_Fin_reduceOr___redArg___closed__0 = (const lean_object*)&l_Fin_reduceOr___redArg___closed__0_value;
static const lean_string_object l_Fin_reduceOr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "hOr"};
static const lean_object* l_Fin_reduceOr___redArg___closed__1 = (const lean_object*)&l_Fin_reduceOr___redArg___closed__1_value;
static const lean_ctor_object l_Fin_reduceOr___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Fin_reduceOr___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(145, 77, 185, 226, 52, 149, 89, 139)}};
static const lean_ctor_object l_Fin_reduceOr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Fin_reduceOr___redArg___closed__2_value_aux_0),((lean_object*)&l_Fin_reduceOr___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(45, 86, 165, 237, 21, 139, 25, 132)}};
static const lean_object* l_Fin_reduceOr___redArg___closed__2 = (const lean_object*)&l_Fin_reduceOr___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Fin_reduceOr___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceOr___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Fin_reduceOr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceOr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOr_declare__86___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1854448451____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "reduceOr"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOr_declare__86___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1854448451____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOr_declare__86___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1854448451____hygCtx___hyg_27__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOr_declare__86___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1854448451____hygCtx___hyg_27__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOr_declare__86___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1854448451____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOr_declare__86___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1854448451____hygCtx___hyg_27__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOr_declare__86___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1854448451____hygCtx___hyg_27__value),LEAN_SCALAR_PTR_LITERAL(124, 5, 192, 134, 75, 11, 11, 226)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOr_declare__86___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1854448451____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOr_declare__86___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1854448451____hygCtx___hyg_27__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOr_declare__86___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1854448451____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l_Fin_reduceOr___redArg___closed__2_value),((lean_object*)(((size_t)(6) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOr_declare__86___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1854448451____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOr_declare__86___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1854448451____hygCtx___hyg_27__value;
static const lean_array_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOr_declare__86___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1854448451____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*10, .m_other = 0, .m_tag = 246}, .m_size = 10, .m_capacity = 10, .m_data = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOr_declare__86___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1854448451____hygCtx___hyg_27__value),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOr_declare__86___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1854448451____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOr_declare__86___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1854448451____hygCtx___hyg_27__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOr_declare__86_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1854448451____hygCtx___hyg_27_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOr_declare__86_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1854448451____hygCtx___hyg_27____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOr___regBuiltin_Fin_reduceOr_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1854448451____hygCtx___hyg_29__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOr___regBuiltin_Fin_reduceOr_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1854448451____hygCtx___hyg_29_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOr___regBuiltin_Fin_reduceOr_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1854448451____hygCtx___hyg_29_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOr___regBuiltin_Fin_reduceOr_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1854448451____hygCtx___hyg_29____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOr___regBuiltin_Fin_reduceOr_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1854448451____hygCtx___hyg_31_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOr___regBuiltin_Fin_reduceOr_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1854448451____hygCtx___hyg_31____boxed(lean_object*);
static const lean_string_object l_Fin_reduceXor___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HXor"};
static const lean_object* l_Fin_reduceXor___redArg___closed__0 = (const lean_object*)&l_Fin_reduceXor___redArg___closed__0_value;
static const lean_string_object l_Fin_reduceXor___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hXor"};
static const lean_object* l_Fin_reduceXor___redArg___closed__1 = (const lean_object*)&l_Fin_reduceXor___redArg___closed__1_value;
static const lean_ctor_object l_Fin_reduceXor___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Fin_reduceXor___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(92, 198, 212, 133, 26, 7, 147, 78)}};
static const lean_ctor_object l_Fin_reduceXor___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Fin_reduceXor___redArg___closed__2_value_aux_0),((lean_object*)&l_Fin_reduceXor___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(109, 159, 33, 254, 118, 42, 120, 166)}};
static const lean_object* l_Fin_reduceXor___redArg___closed__2 = (const lean_object*)&l_Fin_reduceXor___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Fin_reduceXor___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceXor___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Fin_reduceXor(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceXor___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceXor_declare__91___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2860328996____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "reduceXor"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceXor_declare__91___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2860328996____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceXor_declare__91___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2860328996____hygCtx___hyg_27__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceXor_declare__91___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2860328996____hygCtx___hyg_27__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceXor_declare__91___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2860328996____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceXor_declare__91___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2860328996____hygCtx___hyg_27__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceXor_declare__91___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2860328996____hygCtx___hyg_27__value),LEAN_SCALAR_PTR_LITERAL(214, 116, 22, 82, 219, 12, 134, 174)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceXor_declare__91___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2860328996____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceXor_declare__91___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2860328996____hygCtx___hyg_27__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceXor_declare__91___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2860328996____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l_Fin_reduceXor___redArg___closed__2_value),((lean_object*)(((size_t)(6) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceXor_declare__91___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2860328996____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceXor_declare__91___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2860328996____hygCtx___hyg_27__value;
static const lean_array_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceXor_declare__91___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2860328996____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*10, .m_other = 0, .m_tag = 246}, .m_size = 10, .m_capacity = 10, .m_data = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceXor_declare__91___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2860328996____hygCtx___hyg_27__value),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceXor_declare__91___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2860328996____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceXor_declare__91___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2860328996____hygCtx___hyg_27__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceXor_declare__91_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2860328996____hygCtx___hyg_27_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceXor_declare__91_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2860328996____hygCtx___hyg_27____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceXor___regBuiltin_Fin_reduceXor_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2860328996____hygCtx___hyg_29__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceXor___regBuiltin_Fin_reduceXor_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2860328996____hygCtx___hyg_29_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceXor___regBuiltin_Fin_reduceXor_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2860328996____hygCtx___hyg_29_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceXor___regBuiltin_Fin_reduceXor_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2860328996____hygCtx___hyg_29____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceXor___regBuiltin_Fin_reduceXor_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2860328996____hygCtx___hyg_31_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceXor___regBuiltin_Fin_reduceXor_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2860328996____hygCtx___hyg_31____boxed(lean_object*);
static const lean_string_object l_Fin_reduceShiftLeft___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "HShiftLeft"};
static const lean_object* l_Fin_reduceShiftLeft___redArg___closed__0 = (const lean_object*)&l_Fin_reduceShiftLeft___redArg___closed__0_value;
static const lean_string_object l_Fin_reduceShiftLeft___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "hShiftLeft"};
static const lean_object* l_Fin_reduceShiftLeft___redArg___closed__1 = (const lean_object*)&l_Fin_reduceShiftLeft___redArg___closed__1_value;
static const lean_ctor_object l_Fin_reduceShiftLeft___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Fin_reduceShiftLeft___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(215, 217, 51, 89, 252, 54, 156, 169)}};
static const lean_ctor_object l_Fin_reduceShiftLeft___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Fin_reduceShiftLeft___redArg___closed__2_value_aux_0),((lean_object*)&l_Fin_reduceShiftLeft___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(181, 245, 218, 3, 224, 235, 179, 59)}};
static const lean_object* l_Fin_reduceShiftLeft___redArg___closed__2 = (const lean_object*)&l_Fin_reduceShiftLeft___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Fin_reduceShiftLeft___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceShiftLeft___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Fin_reduceShiftLeft(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceShiftLeft___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftLeft_declare__96___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_750898588____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "reduceShiftLeft"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftLeft_declare__96___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_750898588____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftLeft_declare__96___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_750898588____hygCtx___hyg_27__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftLeft_declare__96___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_750898588____hygCtx___hyg_27__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftLeft_declare__96___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_750898588____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftLeft_declare__96___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_750898588____hygCtx___hyg_27__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftLeft_declare__96___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_750898588____hygCtx___hyg_27__value),LEAN_SCALAR_PTR_LITERAL(174, 100, 139, 113, 139, 164, 235, 191)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftLeft_declare__96___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_750898588____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftLeft_declare__96___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_750898588____hygCtx___hyg_27__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftLeft_declare__96___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_750898588____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l_Fin_reduceShiftLeft___redArg___closed__2_value),((lean_object*)(((size_t)(6) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftLeft_declare__96___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_750898588____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftLeft_declare__96___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_750898588____hygCtx___hyg_27__value;
static const lean_array_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftLeft_declare__96___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_750898588____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*8, .m_other = 0, .m_tag = 246}, .m_size = 8, .m_capacity = 8, .m_data = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftLeft_declare__96___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_750898588____hygCtx___hyg_27__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftLeft_declare__96___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_750898588____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftLeft_declare__96___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_750898588____hygCtx___hyg_27__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftLeft_declare__96_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_750898588____hygCtx___hyg_27_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftLeft_declare__96_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_750898588____hygCtx___hyg_27____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceShiftLeft___regBuiltin_Fin_reduceShiftLeft_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_750898588____hygCtx___hyg_29__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceShiftLeft___regBuiltin_Fin_reduceShiftLeft_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_750898588____hygCtx___hyg_29_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceShiftLeft___regBuiltin_Fin_reduceShiftLeft_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_750898588____hygCtx___hyg_29_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceShiftLeft___regBuiltin_Fin_reduceShiftLeft_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_750898588____hygCtx___hyg_29____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceShiftLeft___regBuiltin_Fin_reduceShiftLeft_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_750898588____hygCtx___hyg_31_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceShiftLeft___regBuiltin_Fin_reduceShiftLeft_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_750898588____hygCtx___hyg_31____boxed(lean_object*);
static const lean_string_object l_Fin_reduceShiftRight___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "HShiftRight"};
static const lean_object* l_Fin_reduceShiftRight___redArg___closed__0 = (const lean_object*)&l_Fin_reduceShiftRight___redArg___closed__0_value;
static const lean_string_object l_Fin_reduceShiftRight___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "hShiftRight"};
static const lean_object* l_Fin_reduceShiftRight___redArg___closed__1 = (const lean_object*)&l_Fin_reduceShiftRight___redArg___closed__1_value;
static const lean_ctor_object l_Fin_reduceShiftRight___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Fin_reduceShiftRight___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(123, 35, 163, 146, 1, 76, 65, 75)}};
static const lean_ctor_object l_Fin_reduceShiftRight___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Fin_reduceShiftRight___redArg___closed__2_value_aux_0),((lean_object*)&l_Fin_reduceShiftRight___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(52, 65, 204, 240, 51, 126, 9, 157)}};
static const lean_object* l_Fin_reduceShiftRight___redArg___closed__2 = (const lean_object*)&l_Fin_reduceShiftRight___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Fin_reduceShiftRight___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceShiftRight___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Fin_reduceShiftRight(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceShiftRight___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftRight_declare__101___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4137178727____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "reduceShiftRight"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftRight_declare__101___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4137178727____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftRight_declare__101___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4137178727____hygCtx___hyg_27__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftRight_declare__101___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4137178727____hygCtx___hyg_27__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftRight_declare__101___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4137178727____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftRight_declare__101___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4137178727____hygCtx___hyg_27__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftRight_declare__101___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4137178727____hygCtx___hyg_27__value),LEAN_SCALAR_PTR_LITERAL(234, 235, 191, 14, 98, 88, 191, 236)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftRight_declare__101___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4137178727____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftRight_declare__101___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4137178727____hygCtx___hyg_27__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftRight_declare__101___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4137178727____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l_Fin_reduceShiftRight___redArg___closed__2_value),((lean_object*)(((size_t)(6) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftRight_declare__101___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4137178727____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftRight_declare__101___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4137178727____hygCtx___hyg_27__value;
static const lean_array_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftRight_declare__101___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4137178727____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*8, .m_other = 0, .m_tag = 246}, .m_size = 8, .m_capacity = 8, .m_data = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftRight_declare__101___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4137178727____hygCtx___hyg_27__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftRight_declare__101___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4137178727____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftRight_declare__101___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4137178727____hygCtx___hyg_27__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftRight_declare__101_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4137178727____hygCtx___hyg_27_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftRight_declare__101_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4137178727____hygCtx___hyg_27____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceShiftRight___regBuiltin_Fin_reduceShiftRight_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4137178727____hygCtx___hyg_29__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceShiftRight___regBuiltin_Fin_reduceShiftRight_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4137178727____hygCtx___hyg_29_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceShiftRight___regBuiltin_Fin_reduceShiftRight_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4137178727____hygCtx___hyg_29_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceShiftRight___regBuiltin_Fin_reduceShiftRight_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4137178727____hygCtx___hyg_29____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceShiftRight___regBuiltin_Fin_reduceShiftRight_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4137178727____hygCtx___hyg_31_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceShiftRight___regBuiltin_Fin_reduceShiftRight_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4137178727____hygCtx___hyg_31____boxed(lean_object*);
static const lean_string_object l_Fin_reduceLT___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "LT"};
static const lean_object* l_Fin_reduceLT___redArg___closed__0 = (const lean_object*)&l_Fin_reduceLT___redArg___closed__0_value;
static const lean_string_object l_Fin_reduceLT___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "lt"};
static const lean_object* l_Fin_reduceLT___redArg___closed__1 = (const lean_object*)&l_Fin_reduceLT___redArg___closed__1_value;
static const lean_ctor_object l_Fin_reduceLT___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Fin_reduceLT___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(71, 235, 154, 184, 62, 135, 30, 248)}};
static const lean_ctor_object l_Fin_reduceLT___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Fin_reduceLT___redArg___closed__2_value_aux_0),((lean_object*)&l_Fin_reduceLT___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(54, 235, 251, 9, 4, 74, 57, 164)}};
static const lean_object* l_Fin_reduceLT___redArg___closed__2 = (const lean_object*)&l_Fin_reduceLT___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Fin_reduceLT___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceLT___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Fin_reduceLT(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceLT___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLT_declare__106___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_28__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "reduceLT"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLT_declare__106___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_28_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLT_declare__106___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_28__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLT_declare__106___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_28__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLT_declare__106___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_28__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLT_declare__106___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_28__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLT_declare__106___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_28__value),LEAN_SCALAR_PTR_LITERAL(235, 28, 77, 184, 98, 74, 14, 32)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLT_declare__106___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_28_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLT_declare__106___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_28__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLT_declare__106___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_28__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l_Fin_reduceLT___redArg___closed__2_value),((lean_object*)(((size_t)(4) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLT_declare__106___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_28_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLT_declare__106___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_28__value;
static const lean_array_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLT_declare__106___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_28__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*6, .m_other = 0, .m_tag = 246}, .m_size = 6, .m_capacity = 6, .m_data = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLT_declare__106___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_28__value),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLT_declare__106___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_28_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLT_declare__106___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_28__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLT_declare__106_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_28_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLT_declare__106_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_28____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLT___regBuiltin_Fin_reduceLT_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_30__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLT___regBuiltin_Fin_reduceLT_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_30_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLT___regBuiltin_Fin_reduceLT_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_30_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLT___regBuiltin_Fin_reduceLT_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_30____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLT___regBuiltin_Fin_reduceLT_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_32_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLT___regBuiltin_Fin_reduceLT_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_32____boxed(lean_object*);
static const lean_string_object l_Fin_reduceLE___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "LE"};
static const lean_object* l_Fin_reduceLE___redArg___closed__0 = (const lean_object*)&l_Fin_reduceLE___redArg___closed__0_value;
static const lean_string_object l_Fin_reduceLE___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "le"};
static const lean_object* l_Fin_reduceLE___redArg___closed__1 = (const lean_object*)&l_Fin_reduceLE___redArg___closed__1_value;
static const lean_ctor_object l_Fin_reduceLE___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Fin_reduceLE___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(216, 149, 183, 186, 191, 145, 216, 115)}};
static const lean_ctor_object l_Fin_reduceLE___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Fin_reduceLE___redArg___closed__2_value_aux_0),((lean_object*)&l_Fin_reduceLE___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(109, 14, 90, 172, 72, 170, 136, 101)}};
static const lean_object* l_Fin_reduceLE___redArg___closed__2 = (const lean_object*)&l_Fin_reduceLE___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Fin_reduceLE___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceLE___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Fin_reduceLE(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceLE___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLE_declare__111___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_28__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "reduceLE"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLE_declare__111___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_28_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLE_declare__111___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_28__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLE_declare__111___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_28__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLE_declare__111___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_28__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLE_declare__111___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_28__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLE_declare__111___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_28__value),LEAN_SCALAR_PTR_LITERAL(13, 117, 93, 0, 5, 207, 125, 168)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLE_declare__111___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_28_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLE_declare__111___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_28__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLE_declare__111___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_28__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l_Fin_reduceLE___redArg___closed__2_value),((lean_object*)(((size_t)(4) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLE_declare__111___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_28_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLE_declare__111___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_28__value;
static const lean_array_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLE_declare__111___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_28__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*6, .m_other = 0, .m_tag = 246}, .m_size = 6, .m_capacity = 6, .m_data = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLE_declare__111___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_28__value),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLE_declare__111___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_28_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLE_declare__111___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_28__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLE_declare__111_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_28_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLE_declare__111_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_28____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLE___regBuiltin_Fin_reduceLE_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_30__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLE___regBuiltin_Fin_reduceLE_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_30_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLE___regBuiltin_Fin_reduceLE_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_30_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLE___regBuiltin_Fin_reduceLE_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_30____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLE___regBuiltin_Fin_reduceLE_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_32_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLE___regBuiltin_Fin_reduceLE_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_32____boxed(lean_object*);
static const lean_string_object l_Fin_reduceGT___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "GT"};
static const lean_object* l_Fin_reduceGT___redArg___closed__0 = (const lean_object*)&l_Fin_reduceGT___redArg___closed__0_value;
static const lean_string_object l_Fin_reduceGT___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "gt"};
static const lean_object* l_Fin_reduceGT___redArg___closed__1 = (const lean_object*)&l_Fin_reduceGT___redArg___closed__1_value;
static const lean_ctor_object l_Fin_reduceGT___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Fin_reduceGT___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(240, 16, 15, 58, 66, 186, 138, 31)}};
static const lean_ctor_object l_Fin_reduceGT___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Fin_reduceGT___redArg___closed__2_value_aux_0),((lean_object*)&l_Fin_reduceGT___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(239, 75, 137, 103, 59, 22, 209, 130)}};
static const lean_object* l_Fin_reduceGT___redArg___closed__2 = (const lean_object*)&l_Fin_reduceGT___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Fin_reduceGT___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceGT___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Fin_reduceGT(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceGT___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceGT_declare__116___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3563392524____hygCtx___hyg_28__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "reduceGT"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceGT_declare__116___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3563392524____hygCtx___hyg_28_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceGT_declare__116___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3563392524____hygCtx___hyg_28__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceGT_declare__116___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3563392524____hygCtx___hyg_28__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceGT_declare__116___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3563392524____hygCtx___hyg_28__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceGT_declare__116___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3563392524____hygCtx___hyg_28__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceGT_declare__116___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3563392524____hygCtx___hyg_28__value),LEAN_SCALAR_PTR_LITERAL(29, 54, 133, 23, 37, 58, 44, 72)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceGT_declare__116___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3563392524____hygCtx___hyg_28_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceGT_declare__116___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3563392524____hygCtx___hyg_28__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceGT_declare__116_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3563392524____hygCtx___hyg_28_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceGT_declare__116_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3563392524____hygCtx___hyg_28____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceGT___regBuiltin_Fin_reduceGT_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3563392524____hygCtx___hyg_30__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceGT___regBuiltin_Fin_reduceGT_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3563392524____hygCtx___hyg_30_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceGT___regBuiltin_Fin_reduceGT_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3563392524____hygCtx___hyg_30_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceGT___regBuiltin_Fin_reduceGT_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3563392524____hygCtx___hyg_30____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceGT___regBuiltin_Fin_reduceGT_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3563392524____hygCtx___hyg_32_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceGT___regBuiltin_Fin_reduceGT_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3563392524____hygCtx___hyg_32____boxed(lean_object*);
static const lean_string_object l_Fin_reduceGE___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "GE"};
static const lean_object* l_Fin_reduceGE___redArg___closed__0 = (const lean_object*)&l_Fin_reduceGE___redArg___closed__0_value;
static const lean_string_object l_Fin_reduceGE___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "ge"};
static const lean_object* l_Fin_reduceGE___redArg___closed__1 = (const lean_object*)&l_Fin_reduceGE___redArg___closed__1_value;
static const lean_ctor_object l_Fin_reduceGE___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Fin_reduceGE___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(74, 169, 4, 72, 62, 21, 91, 24)}};
static const lean_ctor_object l_Fin_reduceGE___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Fin_reduceGE___redArg___closed__2_value_aux_0),((lean_object*)&l_Fin_reduceGE___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(71, 88, 92, 156, 129, 215, 23, 77)}};
static const lean_object* l_Fin_reduceGE___redArg___closed__2 = (const lean_object*)&l_Fin_reduceGE___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Fin_reduceGE___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceGE___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Fin_reduceGE(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceGE___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceGE_declare__121___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_915650657____hygCtx___hyg_28__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "reduceGE"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceGE_declare__121___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_915650657____hygCtx___hyg_28_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceGE_declare__121___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_915650657____hygCtx___hyg_28__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceGE_declare__121___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_915650657____hygCtx___hyg_28__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceGE_declare__121___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_915650657____hygCtx___hyg_28__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceGE_declare__121___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_915650657____hygCtx___hyg_28__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceGE_declare__121___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_915650657____hygCtx___hyg_28__value),LEAN_SCALAR_PTR_LITERAL(88, 137, 13, 193, 16, 45, 189, 53)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceGE_declare__121___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_915650657____hygCtx___hyg_28_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceGE_declare__121___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_915650657____hygCtx___hyg_28__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceGE_declare__121_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_915650657____hygCtx___hyg_28_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceGE_declare__121_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_915650657____hygCtx___hyg_28____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceGE___regBuiltin_Fin_reduceGE_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_915650657____hygCtx___hyg_30__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceGE___regBuiltin_Fin_reduceGE_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_915650657____hygCtx___hyg_30_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceGE___regBuiltin_Fin_reduceGE_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_915650657____hygCtx___hyg_30_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceGE___regBuiltin_Fin_reduceGE_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_915650657____hygCtx___hyg_30____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceGE___regBuiltin_Fin_reduceGE_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_915650657____hygCtx___hyg_32_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceGE___regBuiltin_Fin_reduceGE_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_915650657____hygCtx___hyg_32____boxed(lean_object*);
static const lean_string_object l_Fin_reduceEq___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l_Fin_reduceEq___redArg___closed__0 = (const lean_object*)&l_Fin_reduceEq___redArg___closed__0_value;
static const lean_ctor_object l_Fin_reduceEq___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Fin_reduceEq___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l_Fin_reduceEq___redArg___closed__1 = (const lean_object*)&l_Fin_reduceEq___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Fin_reduceEq___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceEq___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Fin_reduceEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceEq_declare__126___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_28__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "reduceEq"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceEq_declare__126___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_28_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceEq_declare__126___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_28__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceEq_declare__126___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_28__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceEq_declare__126___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_28__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceEq_declare__126___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_28__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceEq_declare__126___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_28__value),LEAN_SCALAR_PTR_LITERAL(138, 204, 240, 140, 80, 232, 137, 228)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceEq_declare__126___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_28_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceEq_declare__126___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_28__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceEq_declare__126___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_28__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l_Fin_reduceEq___redArg___closed__1_value),((lean_object*)(((size_t)(3) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceEq_declare__126___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_28_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceEq_declare__126___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_28__value;
static const lean_array_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceEq_declare__126___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_28__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*5, .m_other = 0, .m_tag = 246}, .m_size = 5, .m_capacity = 5, .m_data = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceEq_declare__126___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_28__value),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceEq_declare__126___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_28_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceEq_declare__126___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_28__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceEq_declare__126_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_28_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceEq_declare__126_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_28____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceEq___regBuiltin_Fin_reduceEq_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_30__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceEq___regBuiltin_Fin_reduceEq_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_30_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceEq___regBuiltin_Fin_reduceEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_30_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceEq___regBuiltin_Fin_reduceEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_30____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceEq___regBuiltin_Fin_reduceEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_32_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceEq___regBuiltin_Fin_reduceEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_32____boxed(lean_object*);
static const lean_string_object l_Fin_reduceNe___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Ne"};
static const lean_object* l_Fin_reduceNe___redArg___closed__0 = (const lean_object*)&l_Fin_reduceNe___redArg___closed__0_value;
static const lean_ctor_object l_Fin_reduceNe___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Fin_reduceNe___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(161, 247, 70, 70, 118, 145, 235, 92)}};
static const lean_object* l_Fin_reduceNe___redArg___closed__1 = (const lean_object*)&l_Fin_reduceNe___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Fin_reduceNe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceNe___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Fin_reduceNe(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceNe___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNe_declare__131___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_28__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "reduceNe"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNe_declare__131___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_28_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNe_declare__131___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_28__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNe_declare__131___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_28__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNe_declare__131___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_28__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNe_declare__131___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_28__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNe_declare__131___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_28__value),LEAN_SCALAR_PTR_LITERAL(217, 244, 96, 231, 240, 118, 224, 168)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNe_declare__131___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_28_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNe_declare__131___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_28__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNe_declare__131___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_28__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Not"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNe_declare__131___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_28_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNe_declare__131___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_28__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNe_declare__131___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_28__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNe_declare__131___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_28__value),LEAN_SCALAR_PTR_LITERAL(185, 11, 203, 55, 27, 192, 137, 230)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNe_declare__131___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_28_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNe_declare__131___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_28__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNe_declare__131___closed__4_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_28__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNe_declare__131___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_28__value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNe_declare__131___closed__4_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_28_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNe_declare__131___closed__4_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_28__value;
static const lean_array_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNe_declare__131___closed__5_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_28__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*6, .m_other = 0, .m_tag = 246}, .m_size = 6, .m_capacity = 6, .m_data = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNe_declare__131___closed__4_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_28__value),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceEq_declare__126___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_28__value),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNe_declare__131___closed__5_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_28_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNe_declare__131___closed__5_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_28__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNe_declare__131_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_28_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNe_declare__131_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_28____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNe___regBuiltin_Fin_reduceNe_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_30__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNe___regBuiltin_Fin_reduceNe_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_30_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNe___regBuiltin_Fin_reduceNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_30_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNe___regBuiltin_Fin_reduceNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_30____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNe___regBuiltin_Fin_reduceNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_32_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNe___regBuiltin_Fin_reduceNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_32____boxed(lean_object*);
static const lean_string_object l_Fin_reduceBEq___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "BEq"};
static const lean_object* l_Fin_reduceBEq___redArg___closed__0 = (const lean_object*)&l_Fin_reduceBEq___redArg___closed__0_value;
static const lean_string_object l_Fin_reduceBEq___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "beq"};
static const lean_object* l_Fin_reduceBEq___redArg___closed__1 = (const lean_object*)&l_Fin_reduceBEq___redArg___closed__1_value;
static const lean_ctor_object l_Fin_reduceBEq___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Fin_reduceBEq___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(195, 188, 39, 55, 57, 152, 88, 223)}};
static const lean_ctor_object l_Fin_reduceBEq___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Fin_reduceBEq___redArg___closed__2_value_aux_0),((lean_object*)&l_Fin_reduceBEq___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(82, 52, 243, 194, 7, 226, 90, 135)}};
static const lean_object* l_Fin_reduceBEq___redArg___closed__2 = (const lean_object*)&l_Fin_reduceBEq___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Fin_reduceBEq___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceBEq___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Fin_reduceBEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceBEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBEq_declare__136___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1529655650____hygCtx___hyg_28__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "reduceBEq"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBEq_declare__136___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1529655650____hygCtx___hyg_28_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBEq_declare__136___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1529655650____hygCtx___hyg_28__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBEq_declare__136___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1529655650____hygCtx___hyg_28__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBEq_declare__136___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1529655650____hygCtx___hyg_28__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBEq_declare__136___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1529655650____hygCtx___hyg_28__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBEq_declare__136___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1529655650____hygCtx___hyg_28__value),LEAN_SCALAR_PTR_LITERAL(70, 137, 77, 17, 110, 24, 168, 199)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBEq_declare__136___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1529655650____hygCtx___hyg_28_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBEq_declare__136___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1529655650____hygCtx___hyg_28__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBEq_declare__136___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1529655650____hygCtx___hyg_28__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l_Fin_reduceBEq___redArg___closed__2_value),((lean_object*)(((size_t)(4) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBEq_declare__136___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1529655650____hygCtx___hyg_28_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBEq_declare__136___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1529655650____hygCtx___hyg_28__value;
static const lean_array_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBEq_declare__136___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1529655650____hygCtx___hyg_28__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*6, .m_other = 0, .m_tag = 246}, .m_size = 6, .m_capacity = 6, .m_data = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBEq_declare__136___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1529655650____hygCtx___hyg_28__value),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBEq_declare__136___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1529655650____hygCtx___hyg_28_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBEq_declare__136___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1529655650____hygCtx___hyg_28__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBEq_declare__136_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1529655650____hygCtx___hyg_28_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBEq_declare__136_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1529655650____hygCtx___hyg_28____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBEq___regBuiltin_Fin_reduceBEq_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1529655650____hygCtx___hyg_30__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBEq___regBuiltin_Fin_reduceBEq_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1529655650____hygCtx___hyg_30_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBEq___regBuiltin_Fin_reduceBEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1529655650____hygCtx___hyg_30_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBEq___regBuiltin_Fin_reduceBEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1529655650____hygCtx___hyg_30____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBEq___regBuiltin_Fin_reduceBEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1529655650____hygCtx___hyg_32_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBEq___regBuiltin_Fin_reduceBEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1529655650____hygCtx___hyg_32____boxed(lean_object*);
static const lean_string_object l_Fin_reduceBNe___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "bne"};
static const lean_object* l_Fin_reduceBNe___redArg___closed__0 = (const lean_object*)&l_Fin_reduceBNe___redArg___closed__0_value;
static const lean_ctor_object l_Fin_reduceBNe___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Fin_reduceBNe___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(232, 187, 84, 23, 255, 12, 25, 13)}};
static const lean_object* l_Fin_reduceBNe___redArg___closed__1 = (const lean_object*)&l_Fin_reduceBNe___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Fin_reduceBNe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceBNe___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Fin_reduceBNe(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceBNe___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBNe_declare__141___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1962683155____hygCtx___hyg_28__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "reduceBNe"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBNe_declare__141___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1962683155____hygCtx___hyg_28_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBNe_declare__141___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1962683155____hygCtx___hyg_28__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBNe_declare__141___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1962683155____hygCtx___hyg_28__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBNe_declare__141___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1962683155____hygCtx___hyg_28__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBNe_declare__141___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1962683155____hygCtx___hyg_28__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBNe_declare__141___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1962683155____hygCtx___hyg_28__value),LEAN_SCALAR_PTR_LITERAL(168, 140, 220, 2, 99, 220, 162, 4)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBNe_declare__141___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1962683155____hygCtx___hyg_28_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBNe_declare__141___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1962683155____hygCtx___hyg_28__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBNe_declare__141___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1962683155____hygCtx___hyg_28__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l_Fin_reduceBNe___redArg___closed__1_value),((lean_object*)(((size_t)(4) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBNe_declare__141___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1962683155____hygCtx___hyg_28_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBNe_declare__141___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1962683155____hygCtx___hyg_28__value;
static const lean_array_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBNe_declare__141___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1962683155____hygCtx___hyg_28__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*6, .m_other = 0, .m_tag = 246}, .m_size = 6, .m_capacity = 6, .m_data = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBNe_declare__141___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1962683155____hygCtx___hyg_28__value),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBNe_declare__141___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1962683155____hygCtx___hyg_28_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBNe_declare__141___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1962683155____hygCtx___hyg_28__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBNe_declare__141_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1962683155____hygCtx___hyg_28_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBNe_declare__141_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1962683155____hygCtx___hyg_28____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBNe___regBuiltin_Fin_reduceBNe_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1962683155____hygCtx___hyg_30__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBNe___regBuiltin_Fin_reduceBNe_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1962683155____hygCtx___hyg_30_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBNe___regBuiltin_Fin_reduceBNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1962683155____hygCtx___hyg_30_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBNe___regBuiltin_Fin_reduceBNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1962683155____hygCtx___hyg_30____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBNe___regBuiltin_Fin_reduceBNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1962683155____hygCtx___hyg_32_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBNe___regBuiltin_Fin_reduceBNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1962683155____hygCtx___hyg_32____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Fin_isValue___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_isValue___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Fin_isValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_isValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_isValue_declare__146___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2142250532____hygCtx___hyg_24__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "isValue"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_isValue_declare__146___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2142250532____hygCtx___hyg_24_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_isValue_declare__146___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2142250532____hygCtx___hyg_24__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_isValue_declare__146___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2142250532____hygCtx___hyg_24__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_isValue_declare__146___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2142250532____hygCtx___hyg_24__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_isValue_declare__146___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2142250532____hygCtx___hyg_24__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_isValue_declare__146___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2142250532____hygCtx___hyg_24__value),LEAN_SCALAR_PTR_LITERAL(31, 133, 81, 142, 143, 238, 252, 147)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_isValue_declare__146___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2142250532____hygCtx___hyg_24_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_isValue_declare__146___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2142250532____hygCtx___hyg_24__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_isValue_declare__146___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2142250532____hygCtx___hyg_24__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__3_value),((lean_object*)(((size_t)(3) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_isValue_declare__146___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2142250532____hygCtx___hyg_24_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_isValue_declare__146___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2142250532____hygCtx___hyg_24__value;
static const lean_array_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_isValue_declare__146___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2142250532____hygCtx___hyg_24__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*5, .m_other = 0, .m_tag = 246}, .m_size = 5, .m_capacity = 5, .m_data = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_isValue_declare__146___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2142250532____hygCtx___hyg_24__value),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_isValue_declare__146___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2142250532____hygCtx___hyg_24_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_isValue_declare__146___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2142250532____hygCtx___hyg_24__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_isValue_declare__146_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2142250532____hygCtx___hyg_24_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_isValue_declare__146_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2142250532____hygCtx___hyg_24____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_isValue___regBuiltin_Fin_isValue_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2142250532____hygCtx___hyg_26__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_isValue___regBuiltin_Fin_isValue_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2142250532____hygCtx___hyg_26_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_isValue___regBuiltin_Fin_isValue_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2142250532____hygCtx___hyg_26_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_isValue___regBuiltin_Fin_isValue_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2142250532____hygCtx___hyg_26____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_isValue___regBuiltin_Fin_isValue_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2142250532____hygCtx___hyg_28_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_isValue___regBuiltin_Fin_isValue_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2142250532____hygCtx___hyg_28____boxed(lean_object*);
static const lean_string_object l_Fin_reduceFinMk___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "mk"};
static const lean_object* l_Fin_reduceFinMk___redArg___closed__0 = (const lean_object*)&l_Fin_reduceFinMk___redArg___closed__0_value;
static const lean_ctor_object l_Fin_reduceFinMk___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l_Fin_reduceFinMk___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Fin_reduceFinMk___redArg___closed__1_value_aux_0),((lean_object*)&l_Fin_reduceFinMk___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(30, 240, 210, 97, 67, 170, 216, 80)}};
static const lean_object* l_Fin_reduceFinMk___redArg___closed__1 = (const lean_object*)&l_Fin_reduceFinMk___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Fin_reduceFinMk___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceFinMk___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Fin_reduceFinMk(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceFinMk___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceFinMk_declare__151___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_949825538____hygCtx___hyg_21__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "reduceFinMk"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceFinMk_declare__151___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_949825538____hygCtx___hyg_21_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceFinMk_declare__151___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_949825538____hygCtx___hyg_21__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceFinMk_declare__151___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_949825538____hygCtx___hyg_21__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceFinMk_declare__151___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_949825538____hygCtx___hyg_21__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceFinMk_declare__151___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_949825538____hygCtx___hyg_21__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceFinMk_declare__151___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_949825538____hygCtx___hyg_21__value),LEAN_SCALAR_PTR_LITERAL(179, 78, 16, 199, 20, 110, 106, 96)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceFinMk_declare__151___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_949825538____hygCtx___hyg_21_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceFinMk_declare__151___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_949825538____hygCtx___hyg_21__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceFinMk_declare__151___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_949825538____hygCtx___hyg_21__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l_Fin_reduceFinMk___redArg___closed__1_value),((lean_object*)(((size_t)(3) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceFinMk_declare__151___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_949825538____hygCtx___hyg_21_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceFinMk_declare__151___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_949825538____hygCtx___hyg_21__value;
static const lean_array_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceFinMk_declare__151___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_949825538____hygCtx___hyg_21__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*4, .m_other = 0, .m_tag = 246}, .m_size = 4, .m_capacity = 4, .m_data = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceFinMk_declare__151___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_949825538____hygCtx___hyg_21__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceFinMk_declare__151___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_949825538____hygCtx___hyg_21_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceFinMk_declare__151___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_949825538____hygCtx___hyg_21__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceFinMk_declare__151_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_949825538____hygCtx___hyg_21_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceFinMk_declare__151_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_949825538____hygCtx___hyg_21____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceFinMk___regBuiltin_Fin_reduceFinMk_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_949825538____hygCtx___hyg_23__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceFinMk___regBuiltin_Fin_reduceFinMk_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_949825538____hygCtx___hyg_23_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceFinMk___regBuiltin_Fin_reduceFinMk_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_949825538____hygCtx___hyg_23_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceFinMk___regBuiltin_Fin_reduceFinMk_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_949825538____hygCtx___hyg_23____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceFinMk___regBuiltin_Fin_reduceFinMk_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_949825538____hygCtx___hyg_25_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceFinMk___regBuiltin_Fin_reduceFinMk_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_949825538____hygCtx___hyg_25____boxed(lean_object*);
static const lean_ctor_object l_Fin_reduceOfNat___redArg___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l_Fin_reduceOfNat___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Fin_reduceOfNat___redArg___closed__0_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(127, 21, 77, 8, 216, 186, 116, 67)}};
static const lean_object* l_Fin_reduceOfNat___redArg___closed__0 = (const lean_object*)&l_Fin_reduceOfNat___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Fin_reduceOfNat___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceOfNat___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Fin_reduceOfNat(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceOfNat___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOfNat_declare__156___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2648448030____hygCtx___hyg_21__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "reduceOfNat"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOfNat_declare__156___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2648448030____hygCtx___hyg_21_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOfNat_declare__156___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2648448030____hygCtx___hyg_21__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOfNat_declare__156___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2648448030____hygCtx___hyg_21__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOfNat_declare__156___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2648448030____hygCtx___hyg_21__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOfNat_declare__156___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2648448030____hygCtx___hyg_21__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOfNat_declare__156___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2648448030____hygCtx___hyg_21__value),LEAN_SCALAR_PTR_LITERAL(240, 139, 52, 76, 178, 127, 142, 19)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOfNat_declare__156___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2648448030____hygCtx___hyg_21_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOfNat_declare__156___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2648448030____hygCtx___hyg_21__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOfNat_declare__156___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2648448030____hygCtx___hyg_21__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l_Fin_reduceOfNat___redArg___closed__0_value),((lean_object*)(((size_t)(3) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOfNat_declare__156___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2648448030____hygCtx___hyg_21_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOfNat_declare__156___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2648448030____hygCtx___hyg_21__value;
static const lean_array_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOfNat_declare__156___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2648448030____hygCtx___hyg_21__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*4, .m_other = 0, .m_tag = 246}, .m_size = 4, .m_capacity = 4, .m_data = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOfNat_declare__156___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2648448030____hygCtx___hyg_21__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOfNat_declare__156___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2648448030____hygCtx___hyg_21_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOfNat_declare__156___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2648448030____hygCtx___hyg_21__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOfNat_declare__156_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2648448030____hygCtx___hyg_21_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOfNat_declare__156_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2648448030____hygCtx___hyg_21____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOfNat___regBuiltin_Fin_reduceOfNat_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2648448030____hygCtx___hyg_23__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOfNat___regBuiltin_Fin_reduceOfNat_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2648448030____hygCtx___hyg_23_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOfNat___regBuiltin_Fin_reduceOfNat_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2648448030____hygCtx___hyg_23_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOfNat___regBuiltin_Fin_reduceOfNat_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2648448030____hygCtx___hyg_23____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOfNat___regBuiltin_Fin_reduceOfNat_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2648448030____hygCtx___hyg_25_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOfNat___regBuiltin_Fin_reduceOfNat_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2648448030____hygCtx___hyg_25____boxed(lean_object*);
static const lean_string_object l_Fin_reduceCastSucc___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "castSucc"};
static const lean_object* l_Fin_reduceCastSucc___redArg___closed__0 = (const lean_object*)&l_Fin_reduceCastSucc___redArg___closed__0_value;
static const lean_ctor_object l_Fin_reduceCastSucc___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l_Fin_reduceCastSucc___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Fin_reduceCastSucc___redArg___closed__1_value_aux_0),((lean_object*)&l_Fin_reduceCastSucc___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(170, 252, 152, 234, 90, 85, 75, 209)}};
static const lean_object* l_Fin_reduceCastSucc___redArg___closed__1 = (const lean_object*)&l_Fin_reduceCastSucc___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Fin_reduceCastSucc___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceCastSucc___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Fin_reduceCastSucc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceCastSucc___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastSucc_declare__161___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_51717081____hygCtx___hyg_20__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "reduceCastSucc"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastSucc_declare__161___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_51717081____hygCtx___hyg_20_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastSucc_declare__161___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_51717081____hygCtx___hyg_20__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastSucc_declare__161___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_51717081____hygCtx___hyg_20__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastSucc_declare__161___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_51717081____hygCtx___hyg_20__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastSucc_declare__161___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_51717081____hygCtx___hyg_20__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastSucc_declare__161___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_51717081____hygCtx___hyg_20__value),LEAN_SCALAR_PTR_LITERAL(252, 81, 30, 180, 127, 242, 29, 146)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastSucc_declare__161___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_51717081____hygCtx___hyg_20_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastSucc_declare__161___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_51717081____hygCtx___hyg_20__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastSucc_declare__161___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_51717081____hygCtx___hyg_20__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l_Fin_reduceCastSucc___redArg___closed__1_value),((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastSucc_declare__161___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_51717081____hygCtx___hyg_20_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastSucc_declare__161___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_51717081____hygCtx___hyg_20__value;
static const lean_array_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastSucc_declare__161___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_51717081____hygCtx___hyg_20__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 246}, .m_size = 3, .m_capacity = 3, .m_data = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastSucc_declare__161___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_51717081____hygCtx___hyg_20__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastSucc_declare__161___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_51717081____hygCtx___hyg_20_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastSucc_declare__161___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_51717081____hygCtx___hyg_20__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastSucc_declare__161_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_51717081____hygCtx___hyg_20_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastSucc_declare__161_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_51717081____hygCtx___hyg_20____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastSucc___regBuiltin_Fin_reduceCastSucc_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_51717081____hygCtx___hyg_22__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastSucc___regBuiltin_Fin_reduceCastSucc_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_51717081____hygCtx___hyg_22_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastSucc___regBuiltin_Fin_reduceCastSucc_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_51717081____hygCtx___hyg_22_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastSucc___regBuiltin_Fin_reduceCastSucc_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_51717081____hygCtx___hyg_22____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastSucc___regBuiltin_Fin_reduceCastSucc_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_51717081____hygCtx___hyg_24_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastSucc___regBuiltin_Fin_reduceCastSucc_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_51717081____hygCtx___hyg_24____boxed(lean_object*);
static const lean_string_object l_Fin_reduceCastAdd___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "castAdd"};
static const lean_object* l_Fin_reduceCastAdd___redArg___closed__0 = (const lean_object*)&l_Fin_reduceCastAdd___redArg___closed__0_value;
static const lean_ctor_object l_Fin_reduceCastAdd___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l_Fin_reduceCastAdd___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Fin_reduceCastAdd___redArg___closed__1_value_aux_0),((lean_object*)&l_Fin_reduceCastAdd___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(129, 138, 64, 29, 113, 32, 187, 33)}};
static const lean_object* l_Fin_reduceCastAdd___redArg___closed__1 = (const lean_object*)&l_Fin_reduceCastAdd___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Fin_reduceCastAdd___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceCastAdd___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Fin_reduceCastAdd(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceCastAdd___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastAdd_declare__166___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2707181694____hygCtx___hyg_21__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "reduceCastAdd"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastAdd_declare__166___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2707181694____hygCtx___hyg_21_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastAdd_declare__166___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2707181694____hygCtx___hyg_21__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastAdd_declare__166___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2707181694____hygCtx___hyg_21__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastAdd_declare__166___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2707181694____hygCtx___hyg_21__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastAdd_declare__166___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2707181694____hygCtx___hyg_21__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastAdd_declare__166___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2707181694____hygCtx___hyg_21__value),LEAN_SCALAR_PTR_LITERAL(77, 172, 163, 67, 168, 24, 29, 238)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastAdd_declare__166___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2707181694____hygCtx___hyg_21_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastAdd_declare__166___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2707181694____hygCtx___hyg_21__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastAdd_declare__166___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2707181694____hygCtx___hyg_21__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l_Fin_reduceCastAdd___redArg___closed__1_value),((lean_object*)(((size_t)(3) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastAdd_declare__166___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2707181694____hygCtx___hyg_21_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastAdd_declare__166___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2707181694____hygCtx___hyg_21__value;
static const lean_array_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastAdd_declare__166___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2707181694____hygCtx___hyg_21__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*4, .m_other = 0, .m_tag = 246}, .m_size = 4, .m_capacity = 4, .m_data = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastAdd_declare__166___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2707181694____hygCtx___hyg_21__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastAdd_declare__166___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2707181694____hygCtx___hyg_21_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastAdd_declare__166___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2707181694____hygCtx___hyg_21__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastAdd_declare__166_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2707181694____hygCtx___hyg_21_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastAdd_declare__166_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2707181694____hygCtx___hyg_21____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastAdd___regBuiltin_Fin_reduceCastAdd_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2707181694____hygCtx___hyg_23__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastAdd___regBuiltin_Fin_reduceCastAdd_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2707181694____hygCtx___hyg_23_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastAdd___regBuiltin_Fin_reduceCastAdd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2707181694____hygCtx___hyg_23_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastAdd___regBuiltin_Fin_reduceCastAdd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2707181694____hygCtx___hyg_23____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastAdd___regBuiltin_Fin_reduceCastAdd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2707181694____hygCtx___hyg_25_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastAdd___regBuiltin_Fin_reduceCastAdd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2707181694____hygCtx___hyg_25____boxed(lean_object*);
static const lean_string_object l_Fin_reduceAddNat___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "addNat"};
static const lean_object* l_Fin_reduceAddNat___redArg___closed__0 = (const lean_object*)&l_Fin_reduceAddNat___redArg___closed__0_value;
static const lean_ctor_object l_Fin_reduceAddNat___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l_Fin_reduceAddNat___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Fin_reduceAddNat___redArg___closed__1_value_aux_0),((lean_object*)&l_Fin_reduceAddNat___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(211, 41, 151, 136, 143, 2, 251, 239)}};
static const lean_object* l_Fin_reduceAddNat___redArg___closed__1 = (const lean_object*)&l_Fin_reduceAddNat___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Fin_reduceAddNat___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceAddNat___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Fin_reduceAddNat(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceAddNat___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAddNat_declare__171___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3460124049____hygCtx___hyg_21__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "reduceAddNat"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAddNat_declare__171___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3460124049____hygCtx___hyg_21_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAddNat_declare__171___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3460124049____hygCtx___hyg_21__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAddNat_declare__171___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3460124049____hygCtx___hyg_21__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAddNat_declare__171___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3460124049____hygCtx___hyg_21__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAddNat_declare__171___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3460124049____hygCtx___hyg_21__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAddNat_declare__171___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3460124049____hygCtx___hyg_21__value),LEAN_SCALAR_PTR_LITERAL(246, 196, 154, 234, 50, 242, 241, 95)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAddNat_declare__171___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3460124049____hygCtx___hyg_21_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAddNat_declare__171___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3460124049____hygCtx___hyg_21__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAddNat_declare__171___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3460124049____hygCtx___hyg_21__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l_Fin_reduceAddNat___redArg___closed__1_value),((lean_object*)(((size_t)(3) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAddNat_declare__171___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3460124049____hygCtx___hyg_21_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAddNat_declare__171___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3460124049____hygCtx___hyg_21__value;
static const lean_array_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAddNat_declare__171___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3460124049____hygCtx___hyg_21__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*4, .m_other = 0, .m_tag = 246}, .m_size = 4, .m_capacity = 4, .m_data = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAddNat_declare__171___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3460124049____hygCtx___hyg_21__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAddNat_declare__171___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3460124049____hygCtx___hyg_21_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAddNat_declare__171___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3460124049____hygCtx___hyg_21__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAddNat_declare__171_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3460124049____hygCtx___hyg_21_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAddNat_declare__171_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3460124049____hygCtx___hyg_21____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAddNat___regBuiltin_Fin_reduceAddNat_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3460124049____hygCtx___hyg_23__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAddNat___regBuiltin_Fin_reduceAddNat_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3460124049____hygCtx___hyg_23_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAddNat___regBuiltin_Fin_reduceAddNat_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3460124049____hygCtx___hyg_23_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAddNat___regBuiltin_Fin_reduceAddNat_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3460124049____hygCtx___hyg_23____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAddNat___regBuiltin_Fin_reduceAddNat_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3460124049____hygCtx___hyg_25_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAddNat___regBuiltin_Fin_reduceAddNat_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3460124049____hygCtx___hyg_25____boxed(lean_object*);
static const lean_string_object l_Fin_reduceNatAdd___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "natAdd"};
static const lean_object* l_Fin_reduceNatAdd___redArg___closed__0 = (const lean_object*)&l_Fin_reduceNatAdd___redArg___closed__0_value;
static const lean_ctor_object l_Fin_reduceNatAdd___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l_Fin_reduceNatAdd___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Fin_reduceNatAdd___redArg___closed__1_value_aux_0),((lean_object*)&l_Fin_reduceNatAdd___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(229, 25, 235, 119, 162, 248, 28, 21)}};
static const lean_object* l_Fin_reduceNatAdd___redArg___closed__1 = (const lean_object*)&l_Fin_reduceNatAdd___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Fin_reduceNatAdd___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceNatAdd___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Fin_reduceNatAdd(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceNatAdd___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNatAdd_declare__176___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1282248690____hygCtx___hyg_21__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "reduceNatAdd"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNatAdd_declare__176___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1282248690____hygCtx___hyg_21_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNatAdd_declare__176___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1282248690____hygCtx___hyg_21__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNatAdd_declare__176___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1282248690____hygCtx___hyg_21__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNatAdd_declare__176___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1282248690____hygCtx___hyg_21__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNatAdd_declare__176___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1282248690____hygCtx___hyg_21__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNatAdd_declare__176___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1282248690____hygCtx___hyg_21__value),LEAN_SCALAR_PTR_LITERAL(191, 37, 191, 69, 159, 115, 98, 81)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNatAdd_declare__176___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1282248690____hygCtx___hyg_21_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNatAdd_declare__176___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1282248690____hygCtx___hyg_21__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNatAdd_declare__176___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1282248690____hygCtx___hyg_21__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l_Fin_reduceNatAdd___redArg___closed__1_value),((lean_object*)(((size_t)(3) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNatAdd_declare__176___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1282248690____hygCtx___hyg_21_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNatAdd_declare__176___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1282248690____hygCtx___hyg_21__value;
static const lean_array_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNatAdd_declare__176___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1282248690____hygCtx___hyg_21__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*4, .m_other = 0, .m_tag = 246}, .m_size = 4, .m_capacity = 4, .m_data = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNatAdd_declare__176___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1282248690____hygCtx___hyg_21__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNatAdd_declare__176___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1282248690____hygCtx___hyg_21_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNatAdd_declare__176___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1282248690____hygCtx___hyg_21__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNatAdd_declare__176_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1282248690____hygCtx___hyg_21_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNatAdd_declare__176_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1282248690____hygCtx___hyg_21____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNatAdd___regBuiltin_Fin_reduceNatAdd_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1282248690____hygCtx___hyg_23__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNatAdd___regBuiltin_Fin_reduceNatAdd_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1282248690____hygCtx___hyg_23_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNatAdd___regBuiltin_Fin_reduceNatAdd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1282248690____hygCtx___hyg_23_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNatAdd___regBuiltin_Fin_reduceNatAdd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1282248690____hygCtx___hyg_23____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNatAdd___regBuiltin_Fin_reduceNatAdd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1282248690____hygCtx___hyg_25_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNatAdd___regBuiltin_Fin_reduceNatAdd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1282248690____hygCtx___hyg_25____boxed(lean_object*);
static const lean_string_object l_Fin_reduceCastLT___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "castLT"};
static const lean_object* l_Fin_reduceCastLT___redArg___closed__0 = (const lean_object*)&l_Fin_reduceCastLT___redArg___closed__0_value;
static const lean_ctor_object l_Fin_reduceCastLT___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l_Fin_reduceCastLT___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Fin_reduceCastLT___redArg___closed__1_value_aux_0),((lean_object*)&l_Fin_reduceCastLT___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(204, 26, 143, 206, 54, 70, 217, 254)}};
static const lean_object* l_Fin_reduceCastLT___redArg___closed__1 = (const lean_object*)&l_Fin_reduceCastLT___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Fin_reduceCastLT___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceCastLT___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Fin_reduceCastLT(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceCastLT___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLT_declare__181___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3019290488____hygCtx___hyg_21__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "reduceCastLT"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLT_declare__181___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3019290488____hygCtx___hyg_21_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLT_declare__181___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3019290488____hygCtx___hyg_21__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLT_declare__181___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3019290488____hygCtx___hyg_21__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLT_declare__181___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3019290488____hygCtx___hyg_21__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLT_declare__181___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3019290488____hygCtx___hyg_21__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLT_declare__181___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3019290488____hygCtx___hyg_21__value),LEAN_SCALAR_PTR_LITERAL(90, 16, 30, 153, 164, 113, 44, 249)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLT_declare__181___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3019290488____hygCtx___hyg_21_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLT_declare__181___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3019290488____hygCtx___hyg_21__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLT_declare__181___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3019290488____hygCtx___hyg_21__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l_Fin_reduceCastLT___redArg___closed__1_value),((lean_object*)(((size_t)(4) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLT_declare__181___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3019290488____hygCtx___hyg_21_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLT_declare__181___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3019290488____hygCtx___hyg_21__value;
static const lean_array_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLT_declare__181___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3019290488____hygCtx___hyg_21__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*5, .m_other = 0, .m_tag = 246}, .m_size = 5, .m_capacity = 5, .m_data = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLT_declare__181___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3019290488____hygCtx___hyg_21__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLT_declare__181___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3019290488____hygCtx___hyg_21_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLT_declare__181___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3019290488____hygCtx___hyg_21__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLT_declare__181_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3019290488____hygCtx___hyg_21_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLT_declare__181_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3019290488____hygCtx___hyg_21____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastLT___regBuiltin_Fin_reduceCastLT_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3019290488____hygCtx___hyg_23__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastLT___regBuiltin_Fin_reduceCastLT_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3019290488____hygCtx___hyg_23_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastLT___regBuiltin_Fin_reduceCastLT_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3019290488____hygCtx___hyg_23_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastLT___regBuiltin_Fin_reduceCastLT_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3019290488____hygCtx___hyg_23____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastLT___regBuiltin_Fin_reduceCastLT_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3019290488____hygCtx___hyg_25_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastLT___regBuiltin_Fin_reduceCastLT_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3019290488____hygCtx___hyg_25____boxed(lean_object*);
static const lean_string_object l_Fin_reduceCastLE___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "castLE"};
static const lean_object* l_Fin_reduceCastLE___redArg___closed__0 = (const lean_object*)&l_Fin_reduceCastLE___redArg___closed__0_value;
static const lean_ctor_object l_Fin_reduceCastLE___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l_Fin_reduceCastLE___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Fin_reduceCastLE___redArg___closed__1_value_aux_0),((lean_object*)&l_Fin_reduceCastLE___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(31, 64, 243, 109, 134, 60, 61, 40)}};
static const lean_object* l_Fin_reduceCastLE___redArg___closed__1 = (const lean_object*)&l_Fin_reduceCastLE___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Fin_reduceCastLE___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceCastLE___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Fin_reduceCastLE(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceCastLE___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLE_declare__186___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4222132389____hygCtx___hyg_21__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "reduceCastLE"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLE_declare__186___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4222132389____hygCtx___hyg_21_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLE_declare__186___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4222132389____hygCtx___hyg_21__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLE_declare__186___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4222132389____hygCtx___hyg_21__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLE_declare__186___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4222132389____hygCtx___hyg_21__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLE_declare__186___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4222132389____hygCtx___hyg_21__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLE_declare__186___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4222132389____hygCtx___hyg_21__value),LEAN_SCALAR_PTR_LITERAL(45, 227, 24, 52, 220, 95, 230, 208)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLE_declare__186___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4222132389____hygCtx___hyg_21_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLE_declare__186___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4222132389____hygCtx___hyg_21__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLE_declare__186___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4222132389____hygCtx___hyg_21__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l_Fin_reduceCastLE___redArg___closed__1_value),((lean_object*)(((size_t)(4) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLE_declare__186___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4222132389____hygCtx___hyg_21_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLE_declare__186___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4222132389____hygCtx___hyg_21__value;
static const lean_array_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLE_declare__186___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4222132389____hygCtx___hyg_21__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*5, .m_other = 0, .m_tag = 246}, .m_size = 5, .m_capacity = 5, .m_data = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLE_declare__186___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4222132389____hygCtx___hyg_21__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLE_declare__186___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4222132389____hygCtx___hyg_21_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLE_declare__186___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4222132389____hygCtx___hyg_21__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLE_declare__186_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4222132389____hygCtx___hyg_21_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLE_declare__186_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4222132389____hygCtx___hyg_21____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastLE___regBuiltin_Fin_reduceCastLE_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4222132389____hygCtx___hyg_23__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastLE___regBuiltin_Fin_reduceCastLE_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4222132389____hygCtx___hyg_23_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastLE___regBuiltin_Fin_reduceCastLE_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4222132389____hygCtx___hyg_23_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastLE___regBuiltin_Fin_reduceCastLE_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4222132389____hygCtx___hyg_23____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastLE___regBuiltin_Fin_reduceCastLE_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4222132389____hygCtx___hyg_25_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastLE___regBuiltin_Fin_reduceCastLE_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4222132389____hygCtx___hyg_25____boxed(lean_object*);
static const lean_string_object l_Fin_reduceSubNat___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "subNat"};
static const lean_object* l_Fin_reduceSubNat___redArg___closed__0 = (const lean_object*)&l_Fin_reduceSubNat___redArg___closed__0_value;
static const lean_ctor_object l_Fin_reduceSubNat___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l_Fin_reduceSubNat___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Fin_reduceSubNat___redArg___closed__1_value_aux_0),((lean_object*)&l_Fin_reduceSubNat___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(7, 167, 73, 161, 87, 83, 197, 163)}};
static const lean_object* l_Fin_reduceSubNat___redArg___closed__1 = (const lean_object*)&l_Fin_reduceSubNat___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Fin_reduceSubNat___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceSubNat___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Fin_reduceSubNat(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reduceSubNat___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSubNat_declare__191___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2103365366____hygCtx___hyg_22__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "reduceSubNat"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSubNat_declare__191___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2103365366____hygCtx___hyg_22_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSubNat_declare__191___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2103365366____hygCtx___hyg_22__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSubNat_declare__191___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2103365366____hygCtx___hyg_22__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSubNat_declare__191___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2103365366____hygCtx___hyg_22__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSubNat_declare__191___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2103365366____hygCtx___hyg_22__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSubNat_declare__191___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2103365366____hygCtx___hyg_22__value),LEAN_SCALAR_PTR_LITERAL(212, 148, 184, 199, 216, 75, 130, 34)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSubNat_declare__191___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2103365366____hygCtx___hyg_22_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSubNat_declare__191___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2103365366____hygCtx___hyg_22__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSubNat_declare__191___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2103365366____hygCtx___hyg_22__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l_Fin_reduceSubNat___redArg___closed__1_value),((lean_object*)(((size_t)(4) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSubNat_declare__191___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2103365366____hygCtx___hyg_22_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSubNat_declare__191___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2103365366____hygCtx___hyg_22__value;
static const lean_array_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSubNat_declare__191___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2103365366____hygCtx___hyg_22__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*5, .m_other = 0, .m_tag = 246}, .m_size = 5, .m_capacity = 5, .m_data = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSubNat_declare__191___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2103365366____hygCtx___hyg_22__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSubNat_declare__191___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2103365366____hygCtx___hyg_22_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSubNat_declare__191___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2103365366____hygCtx___hyg_22__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSubNat_declare__191_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2103365366____hygCtx___hyg_22_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSubNat_declare__191_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2103365366____hygCtx___hyg_22____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSubNat___regBuiltin_Fin_reduceSubNat_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2103365366____hygCtx___hyg_24__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSubNat___regBuiltin_Fin_reduceSubNat_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2103365366____hygCtx___hyg_24_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSubNat___regBuiltin_Fin_reduceSubNat_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2103365366____hygCtx___hyg_24_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSubNat___regBuiltin_Fin_reduceSubNat_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2103365366____hygCtx___hyg_24____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSubNat___regBuiltin_Fin_reduceSubNat_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2103365366____hygCtx___hyg_26_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSubNat___regBuiltin_Fin_reduceSubNat_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2103365366____hygCtx___hyg_26____boxed(lean_object*);
static const lean_string_object l_Fin_reducePred___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "pred"};
static const lean_object* l_Fin_reducePred___redArg___closed__0 = (const lean_object*)&l_Fin_reducePred___redArg___closed__0_value;
static const lean_ctor_object l_Fin_reducePred___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l_Fin_reducePred___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Fin_reducePred___redArg___closed__1_value_aux_0),((lean_object*)&l_Fin_reducePred___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(53, 37, 243, 138, 3, 157, 120, 33)}};
static const lean_object* l_Fin_reducePred___redArg___closed__1 = (const lean_object*)&l_Fin_reducePred___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Fin_reducePred___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reducePred___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Fin_reducePred(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Fin_reducePred___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePred_declare__196___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4084980396____hygCtx___hyg_21__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "reducePred"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePred_declare__196___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4084980396____hygCtx___hyg_21_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePred_declare__196___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4084980396____hygCtx___hyg_21__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePred_declare__196___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4084980396____hygCtx___hyg_21__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePred_declare__196___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4084980396____hygCtx___hyg_21__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePred_declare__196___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4084980396____hygCtx___hyg_21__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePred_declare__196___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4084980396____hygCtx___hyg_21__value),LEAN_SCALAR_PTR_LITERAL(140, 213, 200, 224, 159, 202, 65, 10)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePred_declare__196___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4084980396____hygCtx___hyg_21_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePred_declare__196___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4084980396____hygCtx___hyg_21__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePred_declare__196___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4084980396____hygCtx___hyg_21__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l_Fin_reducePred___redArg___closed__1_value),((lean_object*)(((size_t)(3) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePred_declare__196___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4084980396____hygCtx___hyg_21_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePred_declare__196___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4084980396____hygCtx___hyg_21__value;
static const lean_array_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePred_declare__196___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4084980396____hygCtx___hyg_21__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*4, .m_other = 0, .m_tag = 246}, .m_size = 4, .m_capacity = 4, .m_data = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePred_declare__196___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4084980396____hygCtx___hyg_21__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePred_declare__196___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4084980396____hygCtx___hyg_21_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePred_declare__196___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4084980396____hygCtx___hyg_21__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePred_declare__196_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4084980396____hygCtx___hyg_21_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePred_declare__196_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4084980396____hygCtx___hyg_21____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reducePred___regBuiltin_Fin_reducePred_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4084980396____hygCtx___hyg_23__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reducePred___regBuiltin_Fin_reducePred_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4084980396____hygCtx___hyg_23_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reducePred___regBuiltin_Fin_reducePred_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4084980396____hygCtx___hyg_23_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reducePred___regBuiltin_Fin_reducePred_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4084980396____hygCtx___hyg_23____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reducePred___regBuiltin_Fin_reducePred_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4084980396____hygCtx___hyg_25_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reducePred___regBuiltin_Fin_reducePred_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4084980396____hygCtx___hyg_25____boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instDecidableEqValue_decEq(lean_object* v_x_1_, lean_object* v_x_2_){
_start:
{
lean_object* v_n_3_; lean_object* v_value_4_; lean_object* v_n_5_; lean_object* v_value_6_; uint8_t v___x_7_; 
v_n_3_ = lean_ctor_get(v_x_1_, 0);
v_value_4_ = lean_ctor_get(v_x_1_, 1);
v_n_5_ = lean_ctor_get(v_x_2_, 0);
v_value_6_ = lean_ctor_get(v_x_2_, 1);
v___x_7_ = lean_nat_dec_eq(v_n_3_, v_n_5_);
if (v___x_7_ == 0)
{
return v___x_7_;
}
else
{
uint8_t v___x_8_; 
v___x_8_ = lean_nat_dec_eq(v_value_4_, v_value_6_);
return v___x_8_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instDecidableEqValue_decEq___boxed(lean_object* v_x_9_, lean_object* v_x_10_){
_start:
{
uint8_t v_res_11_; lean_object* v_r_12_; 
v_res_11_ = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instDecidableEqValue_decEq(v_x_9_, v_x_10_);
lean_dec_ref(v_x_10_);
lean_dec_ref(v_x_9_);
v_r_12_ = lean_box(v_res_11_);
return v_r_12_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instDecidableEqValue(lean_object* v_x_13_, lean_object* v_x_14_){
_start:
{
uint8_t v___x_15_; 
v___x_15_ = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instDecidableEqValue_decEq(v_x_13_, v_x_14_);
return v___x_15_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instDecidableEqValue___boxed(lean_object* v_x_16_, lean_object* v_x_17_){
_start:
{
uint8_t v_res_18_; lean_object* v_r_19_; 
v_res_18_ = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instDecidableEqValue(v_x_16_, v_x_17_);
lean_dec_ref(v_x_17_);
lean_dec_ref(v_x_16_);
v_r_19_ = lean_box(v_res_18_);
return v_r_19_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr_spec__0(lean_object* v_a_20_){
_start:
{
lean_object* v___x_21_; 
v___x_21_ = lean_nat_to_int(v_a_20_);
return v___x_21_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_35_; lean_object* v___x_36_; 
v___x_35_ = lean_unsigned_to_nat(5u);
v___x_36_ = lean_nat_to_int(v___x_35_);
return v___x_36_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__12(void){
_start:
{
lean_object* v___x_43_; lean_object* v___x_44_; 
v___x_43_ = lean_unsigned_to_nat(9u);
v___x_44_ = lean_nat_to_int(v___x_43_);
return v___x_44_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__14(void){
_start:
{
lean_object* v___x_46_; lean_object* v___x_47_; 
v___x_46_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__0));
v___x_47_ = lean_string_length(v___x_46_);
return v___x_47_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__15(void){
_start:
{
lean_object* v___x_48_; lean_object* v___x_49_; 
v___x_48_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__14, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__14_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__14);
v___x_49_ = lean_nat_to_int(v___x_48_);
return v___x_49_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg(lean_object* v_x_54_){
_start:
{
lean_object* v_n_55_; lean_object* v_value_56_; lean_object* v___x_58_; uint8_t v_isShared_59_; uint8_t v_isSharedCheck_91_; 
v_n_55_ = lean_ctor_get(v_x_54_, 0);
v_value_56_ = lean_ctor_get(v_x_54_, 1);
v_isSharedCheck_91_ = !lean_is_exclusive(v_x_54_);
if (v_isSharedCheck_91_ == 0)
{
v___x_58_ = v_x_54_;
v_isShared_59_ = v_isSharedCheck_91_;
goto v_resetjp_57_;
}
else
{
lean_inc(v_value_56_);
lean_inc(v_n_55_);
lean_dec(v_x_54_);
v___x_58_ = lean_box(0);
v_isShared_59_ = v_isSharedCheck_91_;
goto v_resetjp_57_;
}
v_resetjp_57_:
{
lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_66_; 
v___x_60_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__5));
v___x_61_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__6));
v___x_62_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__7, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__7_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__7);
v___x_63_ = l_Nat_reprFast(v_n_55_);
lean_dec(v_n_55_);
v___x_64_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_64_, 0, v___x_63_);
if (v_isShared_59_ == 0)
{
lean_ctor_set_tag(v___x_58_, 4);
lean_ctor_set(v___x_58_, 1, v___x_64_);
lean_ctor_set(v___x_58_, 0, v___x_62_);
v___x_66_ = v___x_58_;
goto v_reusejp_65_;
}
else
{
lean_object* v_reuseFailAlloc_90_; 
v_reuseFailAlloc_90_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_90_, 0, v___x_62_);
lean_ctor_set(v_reuseFailAlloc_90_, 1, v___x_64_);
v___x_66_ = v_reuseFailAlloc_90_;
goto v_reusejp_65_;
}
v_reusejp_65_:
{
uint8_t v___x_67_; lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; 
v___x_67_ = 0;
v___x_68_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_68_, 0, v___x_66_);
lean_ctor_set_uint8(v___x_68_, sizeof(void*)*1, v___x_67_);
v___x_69_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_69_, 0, v___x_61_);
lean_ctor_set(v___x_69_, 1, v___x_68_);
v___x_70_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__9));
v___x_71_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_71_, 0, v___x_69_);
lean_ctor_set(v___x_71_, 1, v___x_70_);
v___x_72_ = lean_box(1);
v___x_73_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_73_, 0, v___x_71_);
lean_ctor_set(v___x_73_, 1, v___x_72_);
v___x_74_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__11));
v___x_75_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_75_, 0, v___x_73_);
lean_ctor_set(v___x_75_, 1, v___x_74_);
v___x_76_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_76_, 0, v___x_75_);
lean_ctor_set(v___x_76_, 1, v___x_60_);
v___x_77_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__12, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__12_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__12);
v___x_78_ = l_Nat_reprFast(v_value_56_);
lean_dec(v_value_56_);
v___x_79_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_79_, 0, v___x_78_);
v___x_80_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_80_, 0, v___x_77_);
lean_ctor_set(v___x_80_, 1, v___x_79_);
v___x_81_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_81_, 0, v___x_80_);
lean_ctor_set_uint8(v___x_81_, sizeof(void*)*1, v___x_67_);
v___x_82_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_82_, 0, v___x_76_);
lean_ctor_set(v___x_82_, 1, v___x_81_);
v___x_83_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__15, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__15_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__15);
v___x_84_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__16));
v___x_85_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_85_, 0, v___x_84_);
lean_ctor_set(v___x_85_, 1, v___x_82_);
v___x_86_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg___closed__17));
v___x_87_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_87_, 0, v___x_85_);
lean_ctor_set(v___x_87_, 1, v___x_86_);
v___x_88_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_88_, 0, v___x_83_);
lean_ctor_set(v___x_88_, 1, v___x_87_);
v___x_89_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_89_, 0, v___x_88_);
lean_ctor_set_uint8(v___x_89_, sizeof(void*)*1, v___x_67_);
return v___x_89_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr(lean_object* v_x_92_, lean_object* v_prec_93_){
_start:
{
lean_object* v___x_94_; 
v___x_94_ = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___redArg(v_x_92_);
return v___x_94_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr___boxed(lean_object* v_x_95_, lean_object* v_prec_96_){
_start:
{
lean_object* v_res_97_; 
v_res_97_ = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_instReprValue_repr(v_x_95_, v_prec_96_);
lean_dec(v_prec_96_);
return v_res_97_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(lean_object* v_e_100_, lean_object* v_a_101_, lean_object* v_a_102_, lean_object* v_a_103_, lean_object* v_a_104_){
_start:
{
lean_object* v___y_106_; uint8_t v___y_107_; 
{
struct lean_results_1 _res = l_Lean_Meta_getFinValue_x3f(v_e_100_, v_a_101_, v_a_102_, v_a_103_, v_a_104_);
v___y_106_ = _res.v0;
v___y_107_ = _res.v1;
}
if (v___y_107_ == 0)
{
if (lean_obj_tag(v___y_106_) == 1)
{
lean_object* v_val_108_; lean_object* v___x_110_; uint8_t v_isShared_111_; uint8_t v_isSharedCheck_125_; 
v_val_108_ = lean_ctor_get(v___y_106_, 0);
v_isSharedCheck_125_ = !lean_is_exclusive(v___y_106_);
if (v_isSharedCheck_125_ == 0)
{
v___x_110_ = v___y_106_;
v_isShared_111_ = v_isSharedCheck_125_;
goto v_resetjp_109_;
}
else
{
lean_inc(v_val_108_);
lean_dec(v___y_106_);
v___x_110_ = lean_box(0);
v_isShared_111_ = v_isSharedCheck_125_;
goto v_resetjp_109_;
}
v_resetjp_109_:
{
lean_object* v_fst_112_; lean_object* v_snd_113_; lean_object* v___x_115_; uint8_t v_isShared_116_; uint8_t v_isSharedCheck_124_; 
v_fst_112_ = lean_ctor_get(v_val_108_, 0);
v_snd_113_ = lean_ctor_get(v_val_108_, 1);
v_isSharedCheck_124_ = !lean_is_exclusive(v_val_108_);
if (v_isSharedCheck_124_ == 0)
{
v___x_115_ = v_val_108_;
v_isShared_116_ = v_isSharedCheck_124_;
goto v_resetjp_114_;
}
else
{
lean_inc(v_snd_113_);
lean_inc(v_fst_112_);
lean_dec(v_val_108_);
v___x_115_ = lean_box(0);
v_isShared_116_ = v_isSharedCheck_124_;
goto v_resetjp_114_;
}
v_resetjp_114_:
{
lean_object* v___x_118_; 
if (v_isShared_116_ == 0)
{
v___x_118_ = v___x_115_;
goto v_reusejp_117_;
}
else
{
lean_object* v_reuseFailAlloc_123_; 
v_reuseFailAlloc_123_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_123_, 0, v_fst_112_);
lean_ctor_set(v_reuseFailAlloc_123_, 1, v_snd_113_);
v___x_118_ = v_reuseFailAlloc_123_;
goto v_reusejp_117_;
}
v_reusejp_117_:
{
lean_object* v___x_120_; 
if (v_isShared_111_ == 0)
{
lean_ctor_set(v___x_110_, 0, v___x_118_);
v___x_120_ = v___x_110_;
goto v_reusejp_119_;
}
else
{
lean_object* v_reuseFailAlloc_122_; 
v_reuseFailAlloc_122_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_122_, 0, v___x_118_);
v___x_120_ = v_reuseFailAlloc_122_;
goto v_reusejp_119_;
}
v_reusejp_119_:
{
uint8_t v_tag_121_; 
v_tag_121_ = 0;
struct lean_results_1 _res = {v___x_120_, v_tag_121_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_126_; uint8_t v_tag_127_; 
lean_dec(v___y_106_);
v___x_126_ = lean_box(0);
v_tag_127_ = 0;
struct lean_results_1 _res = {v___x_126_, v_tag_127_};
return _res;
}
}
else
{
uint8_t v_tag_128_; 
v_tag_128_ = 1;
struct lean_results_1 _res = {v___y_106_, v_tag_128_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg___boxed(lean_object* v_e_129_, lean_object* v_a_130_, lean_object* v_a_131_, lean_object* v_a_132_, lean_object* v_a_133_, lean_object* v_a_134_){
_start:
{
lean_object* v_res_135_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v_e_129_, v_a_130_, v_a_131_, v_a_132_, v_a_133_);
v_res_135_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_135_, 0, _res.v0);
}
lean_dec(v_a_133_);
lean_dec_ref(v_a_132_);
lean_dec(v_a_131_);
lean_dec_ref(v_a_130_);
return v_res_135_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f(lean_object* v_e_136_, lean_object* v_a_137_, lean_object* v_a_138_, lean_object* v_a_139_, lean_object* v_a_140_, lean_object* v_a_141_, lean_object* v_a_142_, lean_object* v_a_143_){
_start:
{
return l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v_e_136_, v_a_140_, v_a_141_, v_a_142_, v_a_143_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___boxed(lean_object* v_e_147_, lean_object* v_a_148_, lean_object* v_a_149_, lean_object* v_a_150_, lean_object* v_a_151_, lean_object* v_a_152_, lean_object* v_a_153_, lean_object* v_a_154_, lean_object* v_a_155_){
_start:
{
lean_object* v_res_156_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f(v_e_147_, v_a_148_, v_a_149_, v_a_150_, v_a_151_, v_a_152_, v_a_153_, v_a_154_);
v_res_156_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_156_, 0, _res.v0);
}
lean_dec(v_a_154_);
lean_dec_ref(v_a_153_);
lean_dec(v_a_152_);
lean_dec_ref(v_a_151_);
lean_dec(v_a_150_);
lean_dec_ref(v_a_149_);
lean_dec(v_a_148_);
return v_res_156_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__4(void){
_start:
{
lean_object* v___x_164_; lean_object* v___x_165_; 
v___x_164_ = lean_unsigned_to_nat(0u);
v___x_165_ = l_Lean_Level_ofNat(v___x_164_);
return v___x_165_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__5(void){
_start:
{
lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; 
v___x_166_ = lean_box(0);
v___x_167_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__4, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__4_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__4);
v___x_168_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_168_, 0, v___x_167_);
lean_ctor_set(v___x_168_, 1, v___x_166_);
return v___x_168_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6(void){
_start:
{
lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v___x_171_; 
v___x_169_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__5, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__5_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__5);
v___x_170_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__3));
v___x_171_ = l_Lean_Expr_const___override(v___x_170_, v___x_169_);
return v___x_171_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9(void){
_start:
{
lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; 
v___x_175_ = lean_box(0);
v___x_176_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__8));
v___x_177_ = l_Lean_mkConst(v___x_176_, v___x_175_);
return v___x_177_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12(void){
_start:
{
lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___x_184_; 
v___x_182_ = lean_box(0);
v___x_183_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__11));
v___x_184_ = l_Lean_Expr_const___override(v___x_183_, v___x_182_);
return v___x_184_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16(void){
_start:
{
lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v___x_192_; 
v___x_190_ = lean_box(0);
v___x_191_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__15));
v___x_192_ = l_Lean_Expr_const___override(v___x_191_, v___x_190_);
return v___x_192_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg(lean_object* v_declName_193_, lean_object* v_arity_194_, lean_object* v_f_195_, lean_object* v_op_196_, lean_object* v_e_197_, lean_object* v_a_198_, lean_object* v_a_199_, lean_object* v_a_200_, lean_object* v_a_201_){
_start:
{
uint8_t v___x_203_; 
v___x_203_ = l_Lean_Expr_isAppOfArity(v_e_197_, v_declName_193_, v_arity_194_);
if (v___x_203_ == 0)
{
lean_object* v___x_204_; uint8_t v_tag_205_; 
lean_dec_ref(v_op_196_);
lean_dec_ref(v_f_195_);
v___x_204_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_205_ = 0;
struct lean_results_1 _res = {v___x_204_, v_tag_205_};
return _res;
}
else
{
lean_object* v___x_206_; lean_object* v___y_207_; uint8_t v___y_208_; 
v___x_206_ = l_Lean_Expr_appArg_x21(v_e_197_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_206_, v_a_198_, v_a_199_, v_a_200_, v_a_201_);
v___y_207_ = _res.v0;
v___y_208_ = _res.v1;
}
if (v___y_208_ == 0)
{
if (lean_obj_tag(v___y_207_) == 1)
{
lean_object* v_val_209_; lean_object* v___x_211_; uint8_t v_isShared_212_; uint8_t v_isSharedCheck_234_; 
v_val_209_ = lean_ctor_get(v___y_207_, 0);
v_isSharedCheck_234_ = !lean_is_exclusive(v___y_207_);
if (v_isSharedCheck_234_ == 0)
{
v___x_211_ = v___y_207_;
v_isShared_212_ = v_isSharedCheck_234_;
goto v_resetjp_210_;
}
else
{
lean_inc(v_val_209_);
lean_dec(v___y_207_);
v___x_211_ = lean_box(0);
v_isShared_212_ = v_isSharedCheck_234_;
goto v_resetjp_210_;
}
v_resetjp_210_:
{
lean_object* v_n_213_; lean_object* v_value_214_; lean_object* v___x_215_; lean_object* v___x_216_; lean_object* v_r_217_; lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_231_; 
v_n_213_ = lean_ctor_get(v_val_209_, 0);
lean_inc_n(v_n_213_, 2);
v_value_214_ = lean_ctor_get(v_val_209_, 1);
lean_inc(v_value_214_);
lean_dec(v_val_209_);
v___x_215_ = lean_apply_2(v_op_196_, v_n_213_, v_value_214_);
v___x_216_ = lean_apply_1(v_f_195_, v_n_213_);
v_r_217_ = l_Lean_mkRawNatLit(v___x_215_);
v___x_218_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6);
v___x_219_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9);
lean_inc(v___x_216_);
v___x_220_ = l_Lean_mkNatLit(v___x_216_);
lean_inc_ref(v___x_220_);
v___x_221_ = l_Lean_Expr_app___override(v___x_219_, v___x_220_);
v___x_222_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12);
v___x_223_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16);
v___x_224_ = lean_unsigned_to_nat(1u);
v___x_225_ = lean_nat_sub(v___x_216_, v___x_224_);
lean_dec(v___x_216_);
v___x_226_ = l_Lean_mkNatLit(v___x_225_);
v___x_227_ = l_Lean_Expr_app___override(v___x_223_, v___x_226_);
lean_inc_ref(v_r_217_);
v___x_228_ = l_Lean_mkApp3(v___x_222_, v___x_220_, v___x_227_, v_r_217_);
v___x_229_ = l_Lean_mkApp3(v___x_218_, v___x_221_, v_r_217_, v___x_228_);
if (v_isShared_212_ == 0)
{
lean_ctor_set_tag(v___x_211_, 0);
lean_ctor_set(v___x_211_, 0, v___x_229_);
v___x_231_ = v___x_211_;
goto v_reusejp_230_;
}
else
{
lean_object* v_reuseFailAlloc_233_; 
v_reuseFailAlloc_233_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_233_, 0, v___x_229_);
v___x_231_ = v_reuseFailAlloc_233_;
goto v_reusejp_230_;
}
v_reusejp_230_:
{
uint8_t v_tag_232_; 
v_tag_232_ = 0;
struct lean_results_1 _res = {v___x_231_, v_tag_232_};
return _res;
}
}
}
else
{
lean_object* v___x_235_; uint8_t v_tag_236_; 
lean_dec(v___y_207_);
lean_dec_ref(v_op_196_);
lean_dec_ref(v_f_195_);
v___x_235_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_236_ = 0;
struct lean_results_1 _res = {v___x_235_, v_tag_236_};
return _res;
}
}
else
{
uint8_t v_tag_237_; 
lean_dec_ref(v_op_196_);
lean_dec_ref(v_f_195_);
v_tag_237_ = 1;
struct lean_results_1 _res = {v___y_207_, v_tag_237_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___boxed(lean_object* v_declName_238_, lean_object* v_arity_239_, lean_object* v_f_240_, lean_object* v_op_241_, lean_object* v_e_242_, lean_object* v_a_243_, lean_object* v_a_244_, lean_object* v_a_245_, lean_object* v_a_246_, lean_object* v_a_247_){
_start:
{
lean_object* v_res_248_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg(v_declName_238_, v_arity_239_, v_f_240_, v_op_241_, v_e_242_, v_a_243_, v_a_244_, v_a_245_, v_a_246_);
v_res_248_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_248_, 0, _res.v0);
}
lean_dec(v_a_246_);
lean_dec_ref(v_a_245_);
lean_dec(v_a_244_);
lean_dec_ref(v_a_243_);
lean_dec_ref(v_e_242_);
lean_dec(v_declName_238_);
return v_res_248_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp(lean_object* v_declName_249_, lean_object* v_arity_250_, lean_object* v_f_251_, lean_object* v_op_252_, lean_object* v_e_253_, lean_object* v_a_254_, lean_object* v_a_255_, lean_object* v_a_256_, lean_object* v_a_257_, lean_object* v_a_258_, lean_object* v_a_259_, lean_object* v_a_260_){
_start:
{
uint8_t v___x_262_; 
v___x_262_ = l_Lean_Expr_isAppOfArity(v_e_253_, v_declName_249_, v_arity_250_);
if (v___x_262_ == 0)
{
lean_object* v___x_263_; uint8_t v_tag_264_; 
lean_dec_ref(v_op_252_);
lean_dec_ref(v_f_251_);
v___x_263_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_264_ = 0;
struct lean_results_1 _res = {v___x_263_, v_tag_264_};
return _res;
}
else
{
lean_object* v___x_265_; lean_object* v___y_266_; uint8_t v___y_267_; 
v___x_265_ = l_Lean_Expr_appArg_x21(v_e_253_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_265_, v_a_257_, v_a_258_, v_a_259_, v_a_260_);
v___y_266_ = _res.v0;
v___y_267_ = _res.v1;
}
if (v___y_267_ == 0)
{
if (lean_obj_tag(v___y_266_) == 1)
{
lean_object* v_val_268_; lean_object* v___x_270_; uint8_t v_isShared_271_; uint8_t v_isSharedCheck_293_; 
v_val_268_ = lean_ctor_get(v___y_266_, 0);
v_isSharedCheck_293_ = !lean_is_exclusive(v___y_266_);
if (v_isSharedCheck_293_ == 0)
{
v___x_270_ = v___y_266_;
v_isShared_271_ = v_isSharedCheck_293_;
goto v_resetjp_269_;
}
else
{
lean_inc(v_val_268_);
lean_dec(v___y_266_);
v___x_270_ = lean_box(0);
v_isShared_271_ = v_isSharedCheck_293_;
goto v_resetjp_269_;
}
v_resetjp_269_:
{
lean_object* v_n_272_; lean_object* v_value_273_; lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v_r_276_; lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_290_; 
v_n_272_ = lean_ctor_get(v_val_268_, 0);
lean_inc_n(v_n_272_, 2);
v_value_273_ = lean_ctor_get(v_val_268_, 1);
lean_inc(v_value_273_);
lean_dec(v_val_268_);
v___x_274_ = lean_apply_2(v_op_252_, v_n_272_, v_value_273_);
v___x_275_ = lean_apply_1(v_f_251_, v_n_272_);
v_r_276_ = l_Lean_mkRawNatLit(v___x_274_);
v___x_277_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6);
v___x_278_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9);
lean_inc(v___x_275_);
v___x_279_ = l_Lean_mkNatLit(v___x_275_);
lean_inc_ref(v___x_279_);
v___x_280_ = l_Lean_Expr_app___override(v___x_278_, v___x_279_);
v___x_281_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12);
v___x_282_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16);
v___x_283_ = lean_unsigned_to_nat(1u);
v___x_284_ = lean_nat_sub(v___x_275_, v___x_283_);
lean_dec(v___x_275_);
v___x_285_ = l_Lean_mkNatLit(v___x_284_);
v___x_286_ = l_Lean_Expr_app___override(v___x_282_, v___x_285_);
lean_inc_ref(v_r_276_);
v___x_287_ = l_Lean_mkApp3(v___x_281_, v___x_279_, v___x_286_, v_r_276_);
v___x_288_ = l_Lean_mkApp3(v___x_277_, v___x_280_, v_r_276_, v___x_287_);
if (v_isShared_271_ == 0)
{
lean_ctor_set_tag(v___x_270_, 0);
lean_ctor_set(v___x_270_, 0, v___x_288_);
v___x_290_ = v___x_270_;
goto v_reusejp_289_;
}
else
{
lean_object* v_reuseFailAlloc_292_; 
v_reuseFailAlloc_292_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_292_, 0, v___x_288_);
v___x_290_ = v_reuseFailAlloc_292_;
goto v_reusejp_289_;
}
v_reusejp_289_:
{
uint8_t v_tag_291_; 
v_tag_291_ = 0;
struct lean_results_1 _res = {v___x_290_, v_tag_291_};
return _res;
}
}
}
else
{
lean_object* v___x_294_; uint8_t v_tag_295_; 
lean_dec(v___y_266_);
lean_dec_ref(v_op_252_);
lean_dec_ref(v_f_251_);
v___x_294_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_295_ = 0;
struct lean_results_1 _res = {v___x_294_, v_tag_295_};
return _res;
}
}
else
{
uint8_t v_tag_296_; 
lean_dec_ref(v_op_252_);
lean_dec_ref(v_f_251_);
v_tag_296_ = 1;
struct lean_results_1 _res = {v___y_266_, v_tag_296_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___boxed(lean_object* v_declName_297_, lean_object* v_arity_298_, lean_object* v_f_299_, lean_object* v_op_300_, lean_object* v_e_301_, lean_object* v_a_302_, lean_object* v_a_303_, lean_object* v_a_304_, lean_object* v_a_305_, lean_object* v_a_306_, lean_object* v_a_307_, lean_object* v_a_308_, lean_object* v_a_309_){
_start:
{
lean_object* v_res_310_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp(v_declName_297_, v_arity_298_, v_f_299_, v_op_300_, v_e_301_, v_a_302_, v_a_303_, v_a_304_, v_a_305_, v_a_306_, v_a_307_, v_a_308_);
v_res_310_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_310_, 0, _res.v0);
}
lean_dec(v_a_308_);
lean_dec_ref(v_a_307_);
lean_dec(v_a_306_);
lean_dec_ref(v_a_305_);
lean_dec(v_a_304_);
lean_dec_ref(v_a_303_);
lean_dec(v_a_302_);
lean_dec_ref(v_e_301_);
lean_dec(v_declName_297_);
return v_res_310_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNatOp___redArg(lean_object* v_declName_311_, lean_object* v_arity_312_, lean_object* v_f_313_, lean_object* v_op_314_, lean_object* v_e_315_, lean_object* v_a_316_, lean_object* v_a_317_, lean_object* v_a_318_, lean_object* v_a_319_){
_start:
{
uint8_t v___x_321_; 
v___x_321_ = l_Lean_Expr_isAppOfArity(v_e_315_, v_declName_311_, v_arity_312_);
if (v___x_321_ == 0)
{
lean_object* v___x_322_; uint8_t v_tag_323_; 
lean_dec_ref(v_op_314_);
lean_dec_ref(v_f_313_);
v___x_322_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_323_ = 0;
struct lean_results_1 _res = {v___x_322_, v_tag_323_};
return _res;
}
else
{
lean_object* v___x_324_; lean_object* v___y_325_; uint8_t v___y_326_; 
v___x_324_ = l_Lean_Expr_appArg_x21(v_e_315_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v___x_324_, v_a_316_, v_a_317_, v_a_318_, v_a_319_);
v___y_325_ = _res.v0;
v___y_326_ = _res.v1;
}
lean_dec_ref(v___x_324_);
if (v___y_326_ == 0)
{
if (lean_obj_tag(v___y_325_) == 1)
{
lean_object* v_val_327_; lean_object* v___x_329_; uint8_t v_isShared_330_; uint8_t v_isSharedCheck_350_; 
v_val_327_ = lean_ctor_get(v___y_325_, 0);
v_isSharedCheck_350_ = !lean_is_exclusive(v___y_325_);
if (v_isSharedCheck_350_ == 0)
{
v___x_329_ = v___y_325_;
v_isShared_330_ = v_isSharedCheck_350_;
goto v_resetjp_328_;
}
else
{
lean_inc(v_val_327_);
lean_dec(v___y_325_);
v___x_329_ = lean_box(0);
v_isShared_330_ = v_isSharedCheck_350_;
goto v_resetjp_328_;
}
v_resetjp_328_:
{
lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v_r_333_; lean_object* v___x_334_; lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_347_; 
lean_inc(v_val_327_);
v___x_331_ = lean_apply_1(v_op_314_, v_val_327_);
v___x_332_ = lean_apply_1(v_f_313_, v_val_327_);
v_r_333_ = l_Lean_mkRawNatLit(v___x_331_);
v___x_334_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6);
v___x_335_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9);
lean_inc(v___x_332_);
v___x_336_ = l_Lean_mkNatLit(v___x_332_);
lean_inc_ref(v___x_336_);
v___x_337_ = l_Lean_Expr_app___override(v___x_335_, v___x_336_);
v___x_338_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12);
v___x_339_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16);
v___x_340_ = lean_unsigned_to_nat(1u);
v___x_341_ = lean_nat_sub(v___x_332_, v___x_340_);
lean_dec(v___x_332_);
v___x_342_ = l_Lean_mkNatLit(v___x_341_);
v___x_343_ = l_Lean_Expr_app___override(v___x_339_, v___x_342_);
lean_inc_ref(v_r_333_);
v___x_344_ = l_Lean_mkApp3(v___x_338_, v___x_336_, v___x_343_, v_r_333_);
v___x_345_ = l_Lean_mkApp3(v___x_334_, v___x_337_, v_r_333_, v___x_344_);
if (v_isShared_330_ == 0)
{
lean_ctor_set_tag(v___x_329_, 0);
lean_ctor_set(v___x_329_, 0, v___x_345_);
v___x_347_ = v___x_329_;
goto v_reusejp_346_;
}
else
{
lean_object* v_reuseFailAlloc_349_; 
v_reuseFailAlloc_349_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_349_, 0, v___x_345_);
v___x_347_ = v_reuseFailAlloc_349_;
goto v_reusejp_346_;
}
v_reusejp_346_:
{
uint8_t v_tag_348_; 
v_tag_348_ = 0;
struct lean_results_1 _res = {v___x_347_, v_tag_348_};
return _res;
}
}
}
else
{
lean_object* v___x_351_; uint8_t v_tag_352_; 
lean_dec(v___y_325_);
lean_dec_ref(v_op_314_);
lean_dec_ref(v_f_313_);
v___x_351_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_352_ = 0;
struct lean_results_1 _res = {v___x_351_, v_tag_352_};
return _res;
}
}
else
{
uint8_t v_tag_353_; 
lean_dec_ref(v_op_314_);
lean_dec_ref(v_f_313_);
v_tag_353_ = 1;
struct lean_results_1 _res = {v___y_325_, v_tag_353_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNatOp___redArg___boxed(lean_object* v_declName_354_, lean_object* v_arity_355_, lean_object* v_f_356_, lean_object* v_op_357_, lean_object* v_e_358_, lean_object* v_a_359_, lean_object* v_a_360_, lean_object* v_a_361_, lean_object* v_a_362_, lean_object* v_a_363_){
_start:
{
lean_object* v_res_364_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNatOp___redArg(v_declName_354_, v_arity_355_, v_f_356_, v_op_357_, v_e_358_, v_a_359_, v_a_360_, v_a_361_, v_a_362_);
v_res_364_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_364_, 0, _res.v0);
}
lean_dec(v_a_362_);
lean_dec_ref(v_a_361_);
lean_dec(v_a_360_);
lean_dec_ref(v_a_359_);
lean_dec_ref(v_e_358_);
lean_dec(v_declName_354_);
return v_res_364_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNatOp(lean_object* v_declName_365_, lean_object* v_arity_366_, lean_object* v_f_367_, lean_object* v_op_368_, lean_object* v_e_369_, lean_object* v_a_370_, lean_object* v_a_371_, lean_object* v_a_372_, lean_object* v_a_373_, lean_object* v_a_374_, lean_object* v_a_375_, lean_object* v_a_376_){
_start:
{
uint8_t v___x_378_; 
v___x_378_ = l_Lean_Expr_isAppOfArity(v_e_369_, v_declName_365_, v_arity_366_);
if (v___x_378_ == 0)
{
lean_object* v___x_379_; uint8_t v_tag_380_; 
lean_dec_ref(v_op_368_);
lean_dec_ref(v_f_367_);
v___x_379_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_380_ = 0;
struct lean_results_1 _res = {v___x_379_, v_tag_380_};
return _res;
}
else
{
lean_object* v___x_381_; lean_object* v___y_382_; uint8_t v___y_383_; 
v___x_381_ = l_Lean_Expr_appArg_x21(v_e_369_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v___x_381_, v_a_373_, v_a_374_, v_a_375_, v_a_376_);
v___y_382_ = _res.v0;
v___y_383_ = _res.v1;
}
lean_dec_ref(v___x_381_);
if (v___y_383_ == 0)
{
if (lean_obj_tag(v___y_382_) == 1)
{
lean_object* v_val_384_; lean_object* v___x_386_; uint8_t v_isShared_387_; uint8_t v_isSharedCheck_407_; 
v_val_384_ = lean_ctor_get(v___y_382_, 0);
v_isSharedCheck_407_ = !lean_is_exclusive(v___y_382_);
if (v_isSharedCheck_407_ == 0)
{
v___x_386_ = v___y_382_;
v_isShared_387_ = v_isSharedCheck_407_;
goto v_resetjp_385_;
}
else
{
lean_inc(v_val_384_);
lean_dec(v___y_382_);
v___x_386_ = lean_box(0);
v_isShared_387_ = v_isSharedCheck_407_;
goto v_resetjp_385_;
}
v_resetjp_385_:
{
lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v_r_390_; lean_object* v___x_391_; lean_object* v___x_392_; lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; lean_object* v___x_404_; 
lean_inc(v_val_384_);
v___x_388_ = lean_apply_1(v_op_368_, v_val_384_);
v___x_389_ = lean_apply_1(v_f_367_, v_val_384_);
v_r_390_ = l_Lean_mkRawNatLit(v___x_388_);
v___x_391_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6);
v___x_392_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9);
lean_inc(v___x_389_);
v___x_393_ = l_Lean_mkNatLit(v___x_389_);
lean_inc_ref(v___x_393_);
v___x_394_ = l_Lean_Expr_app___override(v___x_392_, v___x_393_);
v___x_395_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12);
v___x_396_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16);
v___x_397_ = lean_unsigned_to_nat(1u);
v___x_398_ = lean_nat_sub(v___x_389_, v___x_397_);
lean_dec(v___x_389_);
v___x_399_ = l_Lean_mkNatLit(v___x_398_);
v___x_400_ = l_Lean_Expr_app___override(v___x_396_, v___x_399_);
lean_inc_ref(v_r_390_);
v___x_401_ = l_Lean_mkApp3(v___x_395_, v___x_393_, v___x_400_, v_r_390_);
v___x_402_ = l_Lean_mkApp3(v___x_391_, v___x_394_, v_r_390_, v___x_401_);
if (v_isShared_387_ == 0)
{
lean_ctor_set_tag(v___x_386_, 0);
lean_ctor_set(v___x_386_, 0, v___x_402_);
v___x_404_ = v___x_386_;
goto v_reusejp_403_;
}
else
{
lean_object* v_reuseFailAlloc_406_; 
v_reuseFailAlloc_406_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_406_, 0, v___x_402_);
v___x_404_ = v_reuseFailAlloc_406_;
goto v_reusejp_403_;
}
v_reusejp_403_:
{
uint8_t v_tag_405_; 
v_tag_405_ = 0;
struct lean_results_1 _res = {v___x_404_, v_tag_405_};
return _res;
}
}
}
else
{
lean_object* v___x_408_; uint8_t v_tag_409_; 
lean_dec(v___y_382_);
lean_dec_ref(v_op_368_);
lean_dec_ref(v_f_367_);
v___x_408_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_409_ = 0;
struct lean_results_1 _res = {v___x_408_, v_tag_409_};
return _res;
}
}
else
{
uint8_t v_tag_410_; 
lean_dec_ref(v_op_368_);
lean_dec_ref(v_f_367_);
v_tag_410_ = 1;
struct lean_results_1 _res = {v___y_382_, v_tag_410_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNatOp___boxed(lean_object* v_declName_411_, lean_object* v_arity_412_, lean_object* v_f_413_, lean_object* v_op_414_, lean_object* v_e_415_, lean_object* v_a_416_, lean_object* v_a_417_, lean_object* v_a_418_, lean_object* v_a_419_, lean_object* v_a_420_, lean_object* v_a_421_, lean_object* v_a_422_, lean_object* v_a_423_){
_start:
{
lean_object* v_res_424_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNatOp(v_declName_411_, v_arity_412_, v_f_413_, v_op_414_, v_e_415_, v_a_416_, v_a_417_, v_a_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_);
v_res_424_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_424_, 0, _res.v0);
}
lean_dec(v_a_422_);
lean_dec_ref(v_a_421_);
lean_dec(v_a_420_);
lean_dec_ref(v_a_419_);
lean_dec(v_a_418_);
lean_dec_ref(v_a_417_);
lean_dec(v_a_416_);
lean_dec_ref(v_e_415_);
lean_dec(v_declName_411_);
return v_res_424_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBin___redArg(lean_object* v_declName_425_, lean_object* v_arity_426_, lean_object* v_op_427_, lean_object* v_e_428_, lean_object* v_a_429_, lean_object* v_a_430_, lean_object* v_a_431_, lean_object* v_a_432_){
_start:
{
uint8_t v___x_434_; 
v___x_434_ = l_Lean_Expr_isAppOfArity(v_e_428_, v_declName_425_, v_arity_426_);
if (v___x_434_ == 0)
{
lean_object* v___x_435_; uint8_t v_tag_436_; 
lean_dec_ref(v_op_427_);
v___x_435_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_436_ = 0;
struct lean_results_1 _res = {v___x_435_, v_tag_436_};
return _res;
}
else
{
lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___y_439_; uint8_t v___y_440_; 
v___x_437_ = l_Lean_Expr_appFn_x21(v_e_428_);
v___x_438_ = l_Lean_Expr_appArg_x21(v___x_437_);
lean_dec_ref(v___x_437_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_438_, v_a_429_, v_a_430_, v_a_431_, v_a_432_);
v___y_439_ = _res.v0;
v___y_440_ = _res.v1;
}
if (v___y_440_ == 0)
{
if (lean_obj_tag(v___y_439_) == 1)
{
lean_object* v_val_441_; lean_object* v___x_442_; lean_object* v___y_443_; uint8_t v___y_444_; 
v_val_441_ = lean_ctor_get(v___y_439_, 0);
lean_inc(v_val_441_);
lean_dec_ref_known(v___y_439_, 1);
v___x_442_ = l_Lean_Expr_appArg_x21(v_e_428_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_442_, v_a_429_, v_a_430_, v_a_431_, v_a_432_);
v___y_443_ = _res.v0;
v___y_444_ = _res.v1;
}
if (v___y_444_ == 0)
{
if (lean_obj_tag(v___y_443_) == 1)
{
lean_object* v_val_445_; lean_object* v___x_447_; uint8_t v_isShared_448_; uint8_t v_isSharedCheck_474_; 
v_val_445_ = lean_ctor_get(v___y_443_, 0);
v_isSharedCheck_474_ = !lean_is_exclusive(v___y_443_);
if (v_isSharedCheck_474_ == 0)
{
v___x_447_ = v___y_443_;
v_isShared_448_ = v_isSharedCheck_474_;
goto v_resetjp_446_;
}
else
{
lean_inc(v_val_445_);
lean_dec(v___y_443_);
v___x_447_ = lean_box(0);
v_isShared_448_ = v_isSharedCheck_474_;
goto v_resetjp_446_;
}
v_resetjp_446_:
{
lean_object* v_n_449_; lean_object* v_value_450_; lean_object* v_n_451_; lean_object* v_value_452_; uint8_t v___x_453_; 
v_n_449_ = lean_ctor_get(v_val_441_, 0);
lean_inc(v_n_449_);
v_value_450_ = lean_ctor_get(v_val_441_, 1);
lean_inc(v_value_450_);
lean_dec(v_val_441_);
v_n_451_ = lean_ctor_get(v_val_445_, 0);
lean_inc(v_n_451_);
v_value_452_ = lean_ctor_get(v_val_445_, 1);
lean_inc(v_value_452_);
lean_dec(v_val_445_);
v___x_453_ = lean_nat_dec_eq(v_n_449_, v_n_451_);
lean_dec(v_n_451_);
if (v___x_453_ == 0)
{
lean_object* v___x_454_; uint8_t v_tag_455_; 
lean_dec(v_value_452_);
lean_dec(v_value_450_);
lean_dec(v_n_449_);
lean_del_object(v___x_447_);
lean_dec_ref(v_op_427_);
v___x_454_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_455_ = 0;
struct lean_results_1 _res = {v___x_454_, v_tag_455_};
return _res;
}
else
{
lean_object* v___x_456_; lean_object* v_r_457_; lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v___x_462_; lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v___x_468_; lean_object* v___x_469_; lean_object* v___x_471_; 
lean_inc_n(v_n_449_, 2);
v___x_456_ = lean_apply_3(v_op_427_, v_n_449_, v_value_450_, v_value_452_);
v_r_457_ = l_Lean_mkRawNatLit(v___x_456_);
v___x_458_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6);
v___x_459_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9);
v___x_460_ = l_Lean_mkNatLit(v_n_449_);
lean_inc_ref(v___x_460_);
v___x_461_ = l_Lean_Expr_app___override(v___x_459_, v___x_460_);
v___x_462_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12);
v___x_463_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16);
v___x_464_ = lean_unsigned_to_nat(1u);
v___x_465_ = lean_nat_sub(v_n_449_, v___x_464_);
lean_dec(v_n_449_);
v___x_466_ = l_Lean_mkNatLit(v___x_465_);
v___x_467_ = l_Lean_Expr_app___override(v___x_463_, v___x_466_);
lean_inc_ref(v_r_457_);
v___x_468_ = l_Lean_mkApp3(v___x_462_, v___x_460_, v___x_467_, v_r_457_);
v___x_469_ = l_Lean_mkApp3(v___x_458_, v___x_461_, v_r_457_, v___x_468_);
if (v_isShared_448_ == 0)
{
lean_ctor_set_tag(v___x_447_, 0);
lean_ctor_set(v___x_447_, 0, v___x_469_);
v___x_471_ = v___x_447_;
goto v_reusejp_470_;
}
else
{
lean_object* v_reuseFailAlloc_473_; 
v_reuseFailAlloc_473_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_473_, 0, v___x_469_);
v___x_471_ = v_reuseFailAlloc_473_;
goto v_reusejp_470_;
}
v_reusejp_470_:
{
uint8_t v_tag_472_; 
v_tag_472_ = 0;
struct lean_results_1 _res = {v___x_471_, v_tag_472_};
return _res;
}
}
}
}
else
{
lean_object* v___x_475_; uint8_t v_tag_476_; 
lean_dec(v___y_443_);
lean_dec(v_val_441_);
lean_dec_ref(v_op_427_);
v___x_475_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_476_ = 0;
struct lean_results_1 _res = {v___x_475_, v_tag_476_};
return _res;
}
}
else
{
uint8_t v_tag_477_; 
lean_dec(v_val_441_);
lean_dec_ref(v_op_427_);
v_tag_477_ = 1;
struct lean_results_1 _res = {v___y_443_, v_tag_477_};
return _res;
}
}
else
{
lean_object* v___x_478_; uint8_t v_tag_479_; 
lean_dec(v___y_439_);
lean_dec_ref(v_op_427_);
v___x_478_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_479_ = 0;
struct lean_results_1 _res = {v___x_478_, v_tag_479_};
return _res;
}
}
else
{
uint8_t v_tag_480_; 
lean_dec_ref(v_op_427_);
v_tag_480_ = 1;
struct lean_results_1 _res = {v___y_439_, v_tag_480_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBin___redArg___boxed(lean_object* v_declName_481_, lean_object* v_arity_482_, lean_object* v_op_483_, lean_object* v_e_484_, lean_object* v_a_485_, lean_object* v_a_486_, lean_object* v_a_487_, lean_object* v_a_488_, lean_object* v_a_489_){
_start:
{
lean_object* v_res_490_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBin___redArg(v_declName_481_, v_arity_482_, v_op_483_, v_e_484_, v_a_485_, v_a_486_, v_a_487_, v_a_488_);
v_res_490_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_490_, 0, _res.v0);
}
lean_dec(v_a_488_);
lean_dec_ref(v_a_487_);
lean_dec(v_a_486_);
lean_dec_ref(v_a_485_);
lean_dec_ref(v_e_484_);
lean_dec(v_declName_481_);
return v_res_490_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBin(lean_object* v_declName_491_, lean_object* v_arity_492_, lean_object* v_op_493_, lean_object* v_e_494_, lean_object* v_a_495_, lean_object* v_a_496_, lean_object* v_a_497_, lean_object* v_a_498_, lean_object* v_a_499_, lean_object* v_a_500_, lean_object* v_a_501_){
_start:
{
uint8_t v___x_503_; 
v___x_503_ = l_Lean_Expr_isAppOfArity(v_e_494_, v_declName_491_, v_arity_492_);
if (v___x_503_ == 0)
{
lean_object* v___x_504_; uint8_t v_tag_505_; 
lean_dec_ref(v_op_493_);
v___x_504_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_505_ = 0;
struct lean_results_1 _res = {v___x_504_, v_tag_505_};
return _res;
}
else
{
lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___y_508_; uint8_t v___y_509_; 
v___x_506_ = l_Lean_Expr_appFn_x21(v_e_494_);
v___x_507_ = l_Lean_Expr_appArg_x21(v___x_506_);
lean_dec_ref(v___x_506_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_507_, v_a_498_, v_a_499_, v_a_500_, v_a_501_);
v___y_508_ = _res.v0;
v___y_509_ = _res.v1;
}
if (v___y_509_ == 0)
{
if (lean_obj_tag(v___y_508_) == 1)
{
lean_object* v_val_510_; lean_object* v___x_511_; lean_object* v___y_512_; uint8_t v___y_513_; 
v_val_510_ = lean_ctor_get(v___y_508_, 0);
lean_inc(v_val_510_);
lean_dec_ref_known(v___y_508_, 1);
v___x_511_ = l_Lean_Expr_appArg_x21(v_e_494_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_511_, v_a_498_, v_a_499_, v_a_500_, v_a_501_);
v___y_512_ = _res.v0;
v___y_513_ = _res.v1;
}
if (v___y_513_ == 0)
{
if (lean_obj_tag(v___y_512_) == 1)
{
lean_object* v_val_514_; lean_object* v___x_516_; uint8_t v_isShared_517_; uint8_t v_isSharedCheck_543_; 
v_val_514_ = lean_ctor_get(v___y_512_, 0);
v_isSharedCheck_543_ = !lean_is_exclusive(v___y_512_);
if (v_isSharedCheck_543_ == 0)
{
v___x_516_ = v___y_512_;
v_isShared_517_ = v_isSharedCheck_543_;
goto v_resetjp_515_;
}
else
{
lean_inc(v_val_514_);
lean_dec(v___y_512_);
v___x_516_ = lean_box(0);
v_isShared_517_ = v_isSharedCheck_543_;
goto v_resetjp_515_;
}
v_resetjp_515_:
{
lean_object* v_n_518_; lean_object* v_value_519_; lean_object* v_n_520_; lean_object* v_value_521_; uint8_t v___x_522_; 
v_n_518_ = lean_ctor_get(v_val_510_, 0);
lean_inc(v_n_518_);
v_value_519_ = lean_ctor_get(v_val_510_, 1);
lean_inc(v_value_519_);
lean_dec(v_val_510_);
v_n_520_ = lean_ctor_get(v_val_514_, 0);
lean_inc(v_n_520_);
v_value_521_ = lean_ctor_get(v_val_514_, 1);
lean_inc(v_value_521_);
lean_dec(v_val_514_);
v___x_522_ = lean_nat_dec_eq(v_n_518_, v_n_520_);
lean_dec(v_n_520_);
if (v___x_522_ == 0)
{
lean_object* v___x_523_; uint8_t v_tag_524_; 
lean_dec(v_value_521_);
lean_dec(v_value_519_);
lean_dec(v_n_518_);
lean_del_object(v___x_516_);
lean_dec_ref(v_op_493_);
v___x_523_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_524_ = 0;
struct lean_results_1 _res = {v___x_523_, v_tag_524_};
return _res;
}
else
{
lean_object* v___x_525_; lean_object* v_r_526_; lean_object* v___x_527_; lean_object* v___x_528_; lean_object* v___x_529_; lean_object* v___x_530_; lean_object* v___x_531_; lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v___x_534_; lean_object* v___x_535_; lean_object* v___x_536_; lean_object* v___x_537_; lean_object* v___x_538_; lean_object* v___x_540_; 
lean_inc_n(v_n_518_, 2);
v___x_525_ = lean_apply_3(v_op_493_, v_n_518_, v_value_519_, v_value_521_);
v_r_526_ = l_Lean_mkRawNatLit(v___x_525_);
v___x_527_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6);
v___x_528_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9);
v___x_529_ = l_Lean_mkNatLit(v_n_518_);
lean_inc_ref(v___x_529_);
v___x_530_ = l_Lean_Expr_app___override(v___x_528_, v___x_529_);
v___x_531_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12);
v___x_532_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16);
v___x_533_ = lean_unsigned_to_nat(1u);
v___x_534_ = lean_nat_sub(v_n_518_, v___x_533_);
lean_dec(v_n_518_);
v___x_535_ = l_Lean_mkNatLit(v___x_534_);
v___x_536_ = l_Lean_Expr_app___override(v___x_532_, v___x_535_);
lean_inc_ref(v_r_526_);
v___x_537_ = l_Lean_mkApp3(v___x_531_, v___x_529_, v___x_536_, v_r_526_);
v___x_538_ = l_Lean_mkApp3(v___x_527_, v___x_530_, v_r_526_, v___x_537_);
if (v_isShared_517_ == 0)
{
lean_ctor_set_tag(v___x_516_, 0);
lean_ctor_set(v___x_516_, 0, v___x_538_);
v___x_540_ = v___x_516_;
goto v_reusejp_539_;
}
else
{
lean_object* v_reuseFailAlloc_542_; 
v_reuseFailAlloc_542_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_542_, 0, v___x_538_);
v___x_540_ = v_reuseFailAlloc_542_;
goto v_reusejp_539_;
}
v_reusejp_539_:
{
uint8_t v_tag_541_; 
v_tag_541_ = 0;
struct lean_results_1 _res = {v___x_540_, v_tag_541_};
return _res;
}
}
}
}
else
{
lean_object* v___x_544_; uint8_t v_tag_545_; 
lean_dec(v___y_512_);
lean_dec(v_val_510_);
lean_dec_ref(v_op_493_);
v___x_544_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_545_ = 0;
struct lean_results_1 _res = {v___x_544_, v_tag_545_};
return _res;
}
}
else
{
uint8_t v_tag_546_; 
lean_dec(v_val_510_);
lean_dec_ref(v_op_493_);
v_tag_546_ = 1;
struct lean_results_1 _res = {v___y_512_, v_tag_546_};
return _res;
}
}
else
{
lean_object* v___x_547_; uint8_t v_tag_548_; 
lean_dec(v___y_508_);
lean_dec_ref(v_op_493_);
v___x_547_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_548_ = 0;
struct lean_results_1 _res = {v___x_547_, v_tag_548_};
return _res;
}
}
else
{
uint8_t v_tag_549_; 
lean_dec_ref(v_op_493_);
v_tag_549_ = 1;
struct lean_results_1 _res = {v___y_508_, v_tag_549_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBin___boxed(lean_object* v_declName_550_, lean_object* v_arity_551_, lean_object* v_op_552_, lean_object* v_e_553_, lean_object* v_a_554_, lean_object* v_a_555_, lean_object* v_a_556_, lean_object* v_a_557_, lean_object* v_a_558_, lean_object* v_a_559_, lean_object* v_a_560_, lean_object* v_a_561_){
_start:
{
lean_object* v_res_562_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBin(v_declName_550_, v_arity_551_, v_op_552_, v_e_553_, v_a_554_, v_a_555_, v_a_556_, v_a_557_, v_a_558_, v_a_559_, v_a_560_);
v_res_562_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_562_, 0, _res.v0);
}
lean_dec(v_a_560_);
lean_dec_ref(v_a_559_);
lean_dec(v_a_558_);
lean_dec_ref(v_a_557_);
lean_dec(v_a_556_);
lean_dec_ref(v_a_555_);
lean_dec(v_a_554_);
lean_dec_ref(v_e_553_);
lean_dec(v_declName_550_);
return v_res_562_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBinPred___redArg(lean_object* v_declName_565_, lean_object* v_arity_566_, lean_object* v_op_567_, lean_object* v_e_568_, lean_object* v_a_569_, lean_object* v_a_570_, lean_object* v_a_571_, lean_object* v_a_572_){
_start:
{
uint8_t v___x_574_; 
v___x_574_ = l_Lean_Expr_isAppOfArity(v_e_568_, v_declName_565_, v_arity_566_);
if (v___x_574_ == 0)
{
lean_object* v___x_575_; uint8_t v_tag_576_; 
lean_dec_ref(v_e_568_);
lean_dec_ref(v_op_567_);
v___x_575_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBinPred___redArg___closed__0));
v_tag_576_ = 0;
struct lean_results_1 _res = {v___x_575_, v_tag_576_};
return _res;
}
else
{
lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___y_579_; uint8_t v___y_580_; 
v___x_577_ = l_Lean_Expr_appFn_x21(v_e_568_);
v___x_578_ = l_Lean_Expr_appArg_x21(v___x_577_);
lean_dec_ref(v___x_577_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_578_, v_a_569_, v_a_570_, v_a_571_, v_a_572_);
v___y_579_ = _res.v0;
v___y_580_ = _res.v1;
}
if (v___y_580_ == 0)
{
if (lean_obj_tag(v___y_579_) == 1)
{
lean_object* v_val_581_; lean_object* v___x_582_; lean_object* v___y_583_; uint8_t v___y_584_; 
v_val_581_ = lean_ctor_get(v___y_579_, 0);
lean_inc(v_val_581_);
lean_dec_ref_known(v___y_579_, 1);
v___x_582_ = l_Lean_Expr_appArg_x21(v_e_568_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_582_, v_a_569_, v_a_570_, v_a_571_, v_a_572_);
v___y_583_ = _res.v0;
v___y_584_ = _res.v1;
}
if (v___y_584_ == 0)
{
if (lean_obj_tag(v___y_583_) == 1)
{
lean_object* v_val_585_; lean_object* v_value_586_; lean_object* v_value_587_; lean_object* v___x_588_; uint8_t v___x_589_; 
v_val_585_ = lean_ctor_get(v___y_583_, 0);
lean_inc(v_val_585_);
lean_dec_ref_known(v___y_583_, 1);
v_value_586_ = lean_ctor_get(v_val_581_, 1);
lean_inc(v_value_586_);
lean_dec(v_val_581_);
v_value_587_ = lean_ctor_get(v_val_585_, 1);
lean_inc(v_value_587_);
lean_dec(v_val_585_);
v___x_588_ = lean_apply_2(v_op_567_, v_value_586_, v_value_587_);
v___x_589_ = lean_unbox(v___x_588_);
return l_Lean_Meta_Simp_evalPropStep___redArg(v_e_568_, v___x_589_, v_a_569_, v_a_570_, v_a_571_, v_a_572_);
}
else
{
lean_object* v___x_592_; uint8_t v_tag_593_; 
lean_dec(v___y_583_);
lean_dec(v_val_581_);
lean_dec_ref(v_e_568_);
lean_dec_ref(v_op_567_);
v___x_592_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBinPred___redArg___closed__0));
v_tag_593_ = 0;
struct lean_results_1 _res = {v___x_592_, v_tag_593_};
return _res;
}
}
else
{
uint8_t v_tag_594_; 
lean_dec(v_val_581_);
lean_dec_ref(v_e_568_);
lean_dec_ref(v_op_567_);
v_tag_594_ = 1;
struct lean_results_1 _res = {v___y_583_, v_tag_594_};
return _res;
}
}
else
{
lean_object* v___x_595_; uint8_t v_tag_596_; 
lean_dec(v___y_579_);
lean_dec_ref(v_e_568_);
lean_dec_ref(v_op_567_);
v___x_595_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBinPred___redArg___closed__0));
v_tag_596_ = 0;
struct lean_results_1 _res = {v___x_595_, v_tag_596_};
return _res;
}
}
else
{
uint8_t v_tag_597_; 
lean_dec_ref(v_e_568_);
lean_dec_ref(v_op_567_);
v_tag_597_ = 1;
struct lean_results_1 _res = {v___y_579_, v_tag_597_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBinPred___redArg___boxed(lean_object* v_declName_598_, lean_object* v_arity_599_, lean_object* v_op_600_, lean_object* v_e_601_, lean_object* v_a_602_, lean_object* v_a_603_, lean_object* v_a_604_, lean_object* v_a_605_, lean_object* v_a_606_){
_start:
{
lean_object* v_res_607_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBinPred___redArg(v_declName_598_, v_arity_599_, v_op_600_, v_e_601_, v_a_602_, v_a_603_, v_a_604_, v_a_605_);
v_res_607_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_607_, 0, _res.v0);
}
lean_dec(v_a_605_);
lean_dec_ref(v_a_604_);
lean_dec(v_a_603_);
lean_dec_ref(v_a_602_);
lean_dec(v_declName_598_);
return v_res_607_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBinPred(lean_object* v_declName_608_, lean_object* v_arity_609_, lean_object* v_op_610_, lean_object* v_e_611_, lean_object* v_a_612_, lean_object* v_a_613_, lean_object* v_a_614_, lean_object* v_a_615_, lean_object* v_a_616_, lean_object* v_a_617_, lean_object* v_a_618_){
_start:
{
uint8_t v___x_620_; 
v___x_620_ = l_Lean_Expr_isAppOfArity(v_e_611_, v_declName_608_, v_arity_609_);
if (v___x_620_ == 0)
{
lean_object* v___x_621_; uint8_t v_tag_622_; 
lean_dec_ref(v_e_611_);
lean_dec_ref(v_op_610_);
v___x_621_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBinPred___redArg___closed__0));
v_tag_622_ = 0;
struct lean_results_1 _res = {v___x_621_, v_tag_622_};
return _res;
}
else
{
lean_object* v___x_623_; lean_object* v___x_624_; lean_object* v___y_625_; uint8_t v___y_626_; 
v___x_623_ = l_Lean_Expr_appFn_x21(v_e_611_);
v___x_624_ = l_Lean_Expr_appArg_x21(v___x_623_);
lean_dec_ref(v___x_623_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_624_, v_a_615_, v_a_616_, v_a_617_, v_a_618_);
v___y_625_ = _res.v0;
v___y_626_ = _res.v1;
}
if (v___y_626_ == 0)
{
if (lean_obj_tag(v___y_625_) == 1)
{
lean_object* v_val_627_; lean_object* v___x_628_; lean_object* v___y_629_; uint8_t v___y_630_; 
v_val_627_ = lean_ctor_get(v___y_625_, 0);
lean_inc(v_val_627_);
lean_dec_ref_known(v___y_625_, 1);
v___x_628_ = l_Lean_Expr_appArg_x21(v_e_611_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_628_, v_a_615_, v_a_616_, v_a_617_, v_a_618_);
v___y_629_ = _res.v0;
v___y_630_ = _res.v1;
}
if (v___y_630_ == 0)
{
if (lean_obj_tag(v___y_629_) == 1)
{
lean_object* v_val_631_; lean_object* v_value_632_; lean_object* v_value_633_; lean_object* v___x_634_; uint8_t v___x_635_; 
v_val_631_ = lean_ctor_get(v___y_629_, 0);
lean_inc(v_val_631_);
lean_dec_ref_known(v___y_629_, 1);
v_value_632_ = lean_ctor_get(v_val_627_, 1);
lean_inc(v_value_632_);
lean_dec(v_val_627_);
v_value_633_ = lean_ctor_get(v_val_631_, 1);
lean_inc(v_value_633_);
lean_dec(v_val_631_);
v___x_634_ = lean_apply_2(v_op_610_, v_value_632_, v_value_633_);
v___x_635_ = lean_unbox(v___x_634_);
return l_Lean_Meta_Simp_evalPropStep___redArg(v_e_611_, v___x_635_, v_a_615_, v_a_616_, v_a_617_, v_a_618_);
}
else
{
lean_object* v___x_638_; uint8_t v_tag_639_; 
lean_dec(v___y_629_);
lean_dec(v_val_627_);
lean_dec_ref(v_e_611_);
lean_dec_ref(v_op_610_);
v___x_638_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBinPred___redArg___closed__0));
v_tag_639_ = 0;
struct lean_results_1 _res = {v___x_638_, v_tag_639_};
return _res;
}
}
else
{
uint8_t v_tag_640_; 
lean_dec(v_val_627_);
lean_dec_ref(v_e_611_);
lean_dec_ref(v_op_610_);
v_tag_640_ = 1;
struct lean_results_1 _res = {v___y_629_, v_tag_640_};
return _res;
}
}
else
{
lean_object* v___x_641_; uint8_t v_tag_642_; 
lean_dec(v___y_625_);
lean_dec_ref(v_e_611_);
lean_dec_ref(v_op_610_);
v___x_641_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBinPred___redArg___closed__0));
v_tag_642_ = 0;
struct lean_results_1 _res = {v___x_641_, v_tag_642_};
return _res;
}
}
else
{
uint8_t v_tag_643_; 
lean_dec_ref(v_e_611_);
lean_dec_ref(v_op_610_);
v_tag_643_ = 1;
struct lean_results_1 _res = {v___y_625_, v_tag_643_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBinPred___boxed(lean_object* v_declName_644_, lean_object* v_arity_645_, lean_object* v_op_646_, lean_object* v_e_647_, lean_object* v_a_648_, lean_object* v_a_649_, lean_object* v_a_650_, lean_object* v_a_651_, lean_object* v_a_652_, lean_object* v_a_653_, lean_object* v_a_654_, lean_object* v_a_655_){
_start:
{
lean_object* v_res_656_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBinPred(v_declName_644_, v_arity_645_, v_op_646_, v_e_647_, v_a_648_, v_a_649_, v_a_650_, v_a_651_, v_a_652_, v_a_653_, v_a_654_);
v_res_656_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_656_, 0, _res.v0);
}
lean_dec(v_a_654_);
lean_dec_ref(v_a_653_);
lean_dec(v_a_652_);
lean_dec_ref(v_a_651_);
lean_dec(v_a_650_);
lean_dec_ref(v_a_649_);
lean_dec(v_a_648_);
lean_dec(v_declName_644_);
return v_res_656_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__3(void){
_start:
{
lean_object* v___x_662_; lean_object* v___x_663_; lean_object* v___x_664_; 
v___x_662_ = lean_box(0);
v___x_663_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__2));
v___x_664_ = l_Lean_mkConst(v___x_663_, v___x_662_);
return v___x_664_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__6(void){
_start:
{
lean_object* v___x_669_; lean_object* v___x_670_; lean_object* v___x_671_; 
v___x_669_ = lean_box(0);
v___x_670_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__5));
v___x_671_ = l_Lean_mkConst(v___x_670_, v___x_669_);
return v___x_671_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg(lean_object* v_declName_672_, lean_object* v_arity_673_, lean_object* v_op_674_, lean_object* v_e_675_, lean_object* v_a_676_, lean_object* v_a_677_, lean_object* v_a_678_, lean_object* v_a_679_){
_start:
{
uint8_t v___x_681_; 
v___x_681_ = l_Lean_Expr_isAppOfArity(v_e_675_, v_declName_672_, v_arity_673_);
if (v___x_681_ == 0)
{
lean_object* v___x_682_; uint8_t v_tag_683_; 
lean_dec_ref(v_op_674_);
v___x_682_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_683_ = 0;
struct lean_results_1 _res = {v___x_682_, v_tag_683_};
return _res;
}
else
{
lean_object* v___x_684_; lean_object* v___x_685_; lean_object* v___y_686_; uint8_t v___y_687_; 
v___x_684_ = l_Lean_Expr_appFn_x21(v_e_675_);
v___x_685_ = l_Lean_Expr_appArg_x21(v___x_684_);
lean_dec_ref(v___x_684_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_685_, v_a_676_, v_a_677_, v_a_678_, v_a_679_);
v___y_686_ = _res.v0;
v___y_687_ = _res.v1;
}
if (v___y_687_ == 0)
{
if (lean_obj_tag(v___y_686_) == 1)
{
lean_object* v_val_688_; lean_object* v___x_690_; uint8_t v_isShared_691_; uint8_t v_isSharedCheck_711_; 
v_val_688_ = lean_ctor_get(v___y_686_, 0);
v_isSharedCheck_711_ = !lean_is_exclusive(v___y_686_);
if (v_isSharedCheck_711_ == 0)
{
v___x_690_ = v___y_686_;
v_isShared_691_ = v_isSharedCheck_711_;
goto v_resetjp_689_;
}
else
{
lean_inc(v_val_688_);
lean_dec(v___y_686_);
v___x_690_ = lean_box(0);
v_isShared_691_ = v_isSharedCheck_711_;
goto v_resetjp_689_;
}
v_resetjp_689_:
{
lean_object* v___x_692_; lean_object* v___y_693_; uint8_t v___y_694_; 
v___x_692_ = l_Lean_Expr_appArg_x21(v_e_675_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_692_, v_a_676_, v_a_677_, v_a_678_, v_a_679_);
v___y_693_ = _res.v0;
v___y_694_ = _res.v1;
}
if (v___y_694_ == 0)
{
lean_object* v___y_696_; 
if (lean_obj_tag(v___y_693_) == 1)
{
lean_object* v_val_701_; lean_object* v_value_702_; lean_object* v_value_703_; lean_object* v___x_704_; uint8_t v___x_705_; 
v_val_701_ = lean_ctor_get(v___y_693_, 0);
lean_inc(v_val_701_);
lean_dec_ref_known(v___y_693_, 1);
v_value_702_ = lean_ctor_get(v_val_688_, 1);
lean_inc(v_value_702_);
lean_dec(v_val_688_);
v_value_703_ = lean_ctor_get(v_val_701_, 1);
lean_inc(v_value_703_);
lean_dec(v_val_701_);
v___x_704_ = lean_apply_2(v_op_674_, v_value_702_, v_value_703_);
v___x_705_ = lean_unbox(v___x_704_);
if (v___x_705_ == 0)
{
lean_object* v___x_706_; 
v___x_706_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__3, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__3_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__3);
v___y_696_ = v___x_706_;
goto v___jp_695_;
}
else
{
lean_object* v___x_707_; 
v___x_707_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__6, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__6_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__6);
v___y_696_ = v___x_707_;
goto v___jp_695_;
}
}
else
{
lean_object* v___x_708_; uint8_t v_tag_709_; 
lean_dec(v___y_693_);
lean_del_object(v___x_690_);
lean_dec(v_val_688_);
lean_dec_ref(v_op_674_);
v___x_708_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_709_ = 0;
struct lean_results_1 _res = {v___x_708_, v_tag_709_};
return _res;
}
v___jp_695_:
{
lean_object* v___x_698_; 
lean_inc_ref(v___y_696_);
if (v_isShared_691_ == 0)
{
lean_ctor_set_tag(v___x_690_, 0);
lean_ctor_set(v___x_690_, 0, v___y_696_);
v___x_698_ = v___x_690_;
goto v_reusejp_697_;
}
else
{
lean_object* v_reuseFailAlloc_700_; 
v_reuseFailAlloc_700_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_700_, 0, v___y_696_);
v___x_698_ = v_reuseFailAlloc_700_;
goto v_reusejp_697_;
}
v_reusejp_697_:
{
uint8_t v_tag_699_; 
v_tag_699_ = 0;
struct lean_results_1 _res = {v___x_698_, v_tag_699_};
return _res;
}
}
}
else
{
uint8_t v_tag_710_; 
lean_del_object(v___x_690_);
lean_dec(v_val_688_);
lean_dec_ref(v_op_674_);
v_tag_710_ = 1;
struct lean_results_1 _res = {v___y_693_, v_tag_710_};
return _res;
}
}
}
else
{
lean_object* v___x_712_; uint8_t v_tag_713_; 
lean_dec(v___y_686_);
lean_dec_ref(v_op_674_);
v___x_712_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_713_ = 0;
struct lean_results_1 _res = {v___x_712_, v_tag_713_};
return _res;
}
}
else
{
uint8_t v_tag_714_; 
lean_dec_ref(v_op_674_);
v_tag_714_ = 1;
struct lean_results_1 _res = {v___y_686_, v_tag_714_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___boxed(lean_object* v_declName_715_, lean_object* v_arity_716_, lean_object* v_op_717_, lean_object* v_e_718_, lean_object* v_a_719_, lean_object* v_a_720_, lean_object* v_a_721_, lean_object* v_a_722_, lean_object* v_a_723_){
_start:
{
lean_object* v_res_724_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg(v_declName_715_, v_arity_716_, v_op_717_, v_e_718_, v_a_719_, v_a_720_, v_a_721_, v_a_722_);
v_res_724_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_724_, 0, _res.v0);
}
lean_dec(v_a_722_);
lean_dec_ref(v_a_721_);
lean_dec(v_a_720_);
lean_dec_ref(v_a_719_);
lean_dec_ref(v_e_718_);
lean_dec(v_declName_715_);
return v_res_724_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred(lean_object* v_declName_725_, lean_object* v_arity_726_, lean_object* v_op_727_, lean_object* v_e_728_, lean_object* v_a_729_, lean_object* v_a_730_, lean_object* v_a_731_, lean_object* v_a_732_, lean_object* v_a_733_, lean_object* v_a_734_, lean_object* v_a_735_){
_start:
{
uint8_t v___x_737_; 
v___x_737_ = l_Lean_Expr_isAppOfArity(v_e_728_, v_declName_725_, v_arity_726_);
if (v___x_737_ == 0)
{
lean_object* v___x_738_; uint8_t v_tag_739_; 
lean_dec_ref(v_op_727_);
v___x_738_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_739_ = 0;
struct lean_results_1 _res = {v___x_738_, v_tag_739_};
return _res;
}
else
{
lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v___y_742_; uint8_t v___y_743_; 
v___x_740_ = l_Lean_Expr_appFn_x21(v_e_728_);
v___x_741_ = l_Lean_Expr_appArg_x21(v___x_740_);
lean_dec_ref(v___x_740_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_741_, v_a_732_, v_a_733_, v_a_734_, v_a_735_);
v___y_742_ = _res.v0;
v___y_743_ = _res.v1;
}
if (v___y_743_ == 0)
{
if (lean_obj_tag(v___y_742_) == 1)
{
lean_object* v_val_744_; lean_object* v___x_746_; uint8_t v_isShared_747_; uint8_t v_isSharedCheck_767_; 
v_val_744_ = lean_ctor_get(v___y_742_, 0);
v_isSharedCheck_767_ = !lean_is_exclusive(v___y_742_);
if (v_isSharedCheck_767_ == 0)
{
v___x_746_ = v___y_742_;
v_isShared_747_ = v_isSharedCheck_767_;
goto v_resetjp_745_;
}
else
{
lean_inc(v_val_744_);
lean_dec(v___y_742_);
v___x_746_ = lean_box(0);
v_isShared_747_ = v_isSharedCheck_767_;
goto v_resetjp_745_;
}
v_resetjp_745_:
{
lean_object* v___x_748_; lean_object* v___y_749_; uint8_t v___y_750_; 
v___x_748_ = l_Lean_Expr_appArg_x21(v_e_728_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_748_, v_a_732_, v_a_733_, v_a_734_, v_a_735_);
v___y_749_ = _res.v0;
v___y_750_ = _res.v1;
}
if (v___y_750_ == 0)
{
lean_object* v___y_752_; 
if (lean_obj_tag(v___y_749_) == 1)
{
lean_object* v_val_757_; lean_object* v_value_758_; lean_object* v_value_759_; lean_object* v___x_760_; uint8_t v___x_761_; 
v_val_757_ = lean_ctor_get(v___y_749_, 0);
lean_inc(v_val_757_);
lean_dec_ref_known(v___y_749_, 1);
v_value_758_ = lean_ctor_get(v_val_744_, 1);
lean_inc(v_value_758_);
lean_dec(v_val_744_);
v_value_759_ = lean_ctor_get(v_val_757_, 1);
lean_inc(v_value_759_);
lean_dec(v_val_757_);
v___x_760_ = lean_apply_2(v_op_727_, v_value_758_, v_value_759_);
v___x_761_ = lean_unbox(v___x_760_);
if (v___x_761_ == 0)
{
lean_object* v___x_762_; 
v___x_762_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__3, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__3_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__3);
v___y_752_ = v___x_762_;
goto v___jp_751_;
}
else
{
lean_object* v___x_763_; 
v___x_763_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__6, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__6_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__6);
v___y_752_ = v___x_763_;
goto v___jp_751_;
}
}
else
{
lean_object* v___x_764_; uint8_t v_tag_765_; 
lean_dec(v___y_749_);
lean_del_object(v___x_746_);
lean_dec(v_val_744_);
lean_dec_ref(v_op_727_);
v___x_764_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_765_ = 0;
struct lean_results_1 _res = {v___x_764_, v_tag_765_};
return _res;
}
v___jp_751_:
{
lean_object* v___x_754_; 
lean_inc_ref(v___y_752_);
if (v_isShared_747_ == 0)
{
lean_ctor_set_tag(v___x_746_, 0);
lean_ctor_set(v___x_746_, 0, v___y_752_);
v___x_754_ = v___x_746_;
goto v_reusejp_753_;
}
else
{
lean_object* v_reuseFailAlloc_756_; 
v_reuseFailAlloc_756_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_756_, 0, v___y_752_);
v___x_754_ = v_reuseFailAlloc_756_;
goto v_reusejp_753_;
}
v_reusejp_753_:
{
uint8_t v_tag_755_; 
v_tag_755_ = 0;
struct lean_results_1 _res = {v___x_754_, v_tag_755_};
return _res;
}
}
}
else
{
uint8_t v_tag_766_; 
lean_del_object(v___x_746_);
lean_dec(v_val_744_);
lean_dec_ref(v_op_727_);
v_tag_766_ = 1;
struct lean_results_1 _res = {v___y_749_, v_tag_766_};
return _res;
}
}
}
else
{
lean_object* v___x_768_; uint8_t v_tag_769_; 
lean_dec(v___y_742_);
lean_dec_ref(v_op_727_);
v___x_768_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_769_ = 0;
struct lean_results_1 _res = {v___x_768_, v_tag_769_};
return _res;
}
}
else
{
uint8_t v_tag_770_; 
lean_dec_ref(v_op_727_);
v_tag_770_ = 1;
struct lean_results_1 _res = {v___y_742_, v_tag_770_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___boxed(lean_object* v_declName_771_, lean_object* v_arity_772_, lean_object* v_op_773_, lean_object* v_e_774_, lean_object* v_a_775_, lean_object* v_a_776_, lean_object* v_a_777_, lean_object* v_a_778_, lean_object* v_a_779_, lean_object* v_a_780_, lean_object* v_a_781_, lean_object* v_a_782_){
_start:
{
lean_object* v_res_783_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred(v_declName_771_, v_arity_772_, v_op_773_, v_e_774_, v_a_775_, v_a_776_, v_a_777_, v_a_778_, v_a_779_, v_a_780_, v_a_781_);
v_res_783_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_783_, 0, _res.v0);
}
lean_dec(v_a_781_);
lean_dec_ref(v_a_780_);
lean_dec(v_a_779_);
lean_dec_ref(v_a_778_);
lean_dec(v_a_777_);
lean_dec_ref(v_a_776_);
lean_dec(v_a_775_);
lean_dec_ref(v_e_774_);
lean_dec(v_declName_771_);
return v_res_783_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceSucc___redArg(lean_object* v_e_788_, lean_object* v_a_789_, lean_object* v_a_790_, lean_object* v_a_791_, lean_object* v_a_792_){
_start:
{
lean_object* v___x_794_; lean_object* v___x_795_; uint8_t v___x_796_; 
v___x_794_ = ((lean_object*)(l_Fin_reduceSucc___redArg___closed__1));
v___x_795_ = lean_unsigned_to_nat(2u);
v___x_796_ = l_Lean_Expr_isAppOfArity(v_e_788_, v___x_794_, v___x_795_);
if (v___x_796_ == 0)
{
lean_object* v___x_797_; uint8_t v_tag_798_; 
v___x_797_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_798_ = 0;
struct lean_results_1 _res = {v___x_797_, v_tag_798_};
return _res;
}
else
{
lean_object* v___x_799_; lean_object* v___y_800_; uint8_t v___y_801_; 
v___x_799_ = l_Lean_Expr_appArg_x21(v_e_788_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_799_, v_a_789_, v_a_790_, v_a_791_, v_a_792_);
v___y_800_ = _res.v0;
v___y_801_ = _res.v1;
}
if (v___y_801_ == 0)
{
if (lean_obj_tag(v___y_800_) == 1)
{
lean_object* v_val_802_; lean_object* v___x_804_; uint8_t v_isShared_805_; uint8_t v_isSharedCheck_827_; 
v_val_802_ = lean_ctor_get(v___y_800_, 0);
v_isSharedCheck_827_ = !lean_is_exclusive(v___y_800_);
if (v_isSharedCheck_827_ == 0)
{
v___x_804_ = v___y_800_;
v_isShared_805_ = v_isSharedCheck_827_;
goto v_resetjp_803_;
}
else
{
lean_inc(v_val_802_);
lean_dec(v___y_800_);
v___x_804_ = lean_box(0);
v_isShared_805_ = v_isSharedCheck_827_;
goto v_resetjp_803_;
}
v_resetjp_803_:
{
lean_object* v_n_806_; lean_object* v_value_807_; lean_object* v___x_808_; lean_object* v___x_809_; lean_object* v___x_810_; lean_object* v_r_811_; lean_object* v___x_812_; lean_object* v___x_813_; lean_object* v___x_814_; lean_object* v___x_815_; lean_object* v___x_816_; lean_object* v___x_817_; lean_object* v___x_818_; lean_object* v___x_819_; lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_824_; 
v_n_806_ = lean_ctor_get(v_val_802_, 0);
lean_inc(v_n_806_);
v_value_807_ = lean_ctor_get(v_val_802_, 1);
lean_inc(v_value_807_);
lean_dec(v_val_802_);
v___x_808_ = l_Fin_succ___redArg(v_value_807_);
lean_dec(v_value_807_);
v___x_809_ = lean_unsigned_to_nat(1u);
v___x_810_ = lean_nat_add(v_n_806_, v___x_809_);
lean_dec(v_n_806_);
v_r_811_ = l_Lean_mkRawNatLit(v___x_808_);
v___x_812_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6);
v___x_813_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9);
lean_inc(v___x_810_);
v___x_814_ = l_Lean_mkNatLit(v___x_810_);
lean_inc_ref(v___x_814_);
v___x_815_ = l_Lean_Expr_app___override(v___x_813_, v___x_814_);
v___x_816_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12);
v___x_817_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16);
v___x_818_ = lean_nat_sub(v___x_810_, v___x_809_);
lean_dec(v___x_810_);
v___x_819_ = l_Lean_mkNatLit(v___x_818_);
v___x_820_ = l_Lean_Expr_app___override(v___x_817_, v___x_819_);
lean_inc_ref(v_r_811_);
v___x_821_ = l_Lean_mkApp3(v___x_816_, v___x_814_, v___x_820_, v_r_811_);
v___x_822_ = l_Lean_mkApp3(v___x_812_, v___x_815_, v_r_811_, v___x_821_);
if (v_isShared_805_ == 0)
{
lean_ctor_set_tag(v___x_804_, 0);
lean_ctor_set(v___x_804_, 0, v___x_822_);
v___x_824_ = v___x_804_;
goto v_reusejp_823_;
}
else
{
lean_object* v_reuseFailAlloc_826_; 
v_reuseFailAlloc_826_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_826_, 0, v___x_822_);
v___x_824_ = v_reuseFailAlloc_826_;
goto v_reusejp_823_;
}
v_reusejp_823_:
{
uint8_t v_tag_825_; 
v_tag_825_ = 0;
struct lean_results_1 _res = {v___x_824_, v_tag_825_};
return _res;
}
}
}
else
{
lean_object* v___x_828_; uint8_t v_tag_829_; 
lean_dec(v___y_800_);
v___x_828_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_829_ = 0;
struct lean_results_1 _res = {v___x_828_, v_tag_829_};
return _res;
}
}
else
{
uint8_t v_tag_830_; 
v_tag_830_ = 1;
struct lean_results_1 _res = {v___y_800_, v_tag_830_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Fin_reduceSucc___redArg___boxed(lean_object* v_e_831_, lean_object* v_a_832_, lean_object* v_a_833_, lean_object* v_a_834_, lean_object* v_a_835_, lean_object* v_a_836_){
_start:
{
lean_object* v_res_837_; 
{
struct lean_results_1 _res = l_Fin_reduceSucc___redArg(v_e_831_, v_a_832_, v_a_833_, v_a_834_, v_a_835_);
v_res_837_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_837_, 0, _res.v0);
}
lean_dec(v_a_835_);
lean_dec_ref(v_a_834_);
lean_dec(v_a_833_);
lean_dec_ref(v_a_832_);
lean_dec_ref(v_e_831_);
return v_res_837_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceSucc(lean_object* v_e_838_, lean_object* v_a_839_, lean_object* v_a_840_, lean_object* v_a_841_, lean_object* v_a_842_, lean_object* v_a_843_, lean_object* v_a_844_, lean_object* v_a_845_){
_start:
{
return l_Fin_reduceSucc___redArg(v_e_838_, v_a_842_, v_a_843_, v_a_844_, v_a_845_);
}
}
LEAN_EXPORT lean_object* l_Fin_reduceSucc___boxed(lean_object* v_e_849_, lean_object* v_a_850_, lean_object* v_a_851_, lean_object* v_a_852_, lean_object* v_a_853_, lean_object* v_a_854_, lean_object* v_a_855_, lean_object* v_a_856_, lean_object* v_a_857_){
_start:
{
lean_object* v_res_858_; 
{
struct lean_results_1 _res = l_Fin_reduceSucc(v_e_849_, v_a_850_, v_a_851_, v_a_852_, v_a_853_, v_a_854_, v_a_855_, v_a_856_);
v_res_858_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_858_, 0, _res.v0);
}
lean_dec(v_a_856_);
lean_dec_ref(v_a_855_);
lean_dec(v_a_854_);
lean_dec_ref(v_a_853_);
lean_dec(v_a_852_);
lean_dec_ref(v_a_851_);
lean_dec(v_a_850_);
lean_dec_ref(v_e_849_);
return v_res_858_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSucc_declare__36_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_791383148____hygCtx___hyg_20_(){
_start:
{
lean_object* v___x_874_; lean_object* v___x_875_; lean_object* v___x_876_; 
v___x_874_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSucc_declare__36___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_791383148____hygCtx___hyg_20_));
v___x_875_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSucc_declare__36___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_791383148____hygCtx___hyg_20_));
v___x_876_ = lean_alloc_closure((void*)(l_Fin_reduceSucc___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinDSimproc(v___x_874_, v___x_875_, v___x_876_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSucc_declare__36_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_791383148____hygCtx___hyg_20____boxed(lean_object* v_a_879_){
_start:
{
lean_object* v_res_880_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSucc_declare__36_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_791383148____hygCtx___hyg_20_();
v_res_880_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_880_, 0, _res.v0);
}
return v_res_880_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSucc___regBuiltin_Fin_reduceSucc_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_791383148____hygCtx___hyg_22_(void){
_start:
{
lean_object* v___x_881_; lean_object* v___x_882_; 
v___x_881_ = lean_alloc_closure((void*)(l_Fin_reduceSucc___boxed), 9, 0);
v___x_882_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_882_, 0, v___x_881_);
return v___x_882_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSucc___regBuiltin_Fin_reduceSucc_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_791383148____hygCtx___hyg_22_(){
_start:
{
lean_object* v___x_884_; uint8_t v___x_885_; lean_object* v___x_886_; 
v___x_884_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSucc_declare__36___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_791383148____hygCtx___hyg_20_));
v___x_885_ = 1;
v___x_886_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSucc___regBuiltin_Fin_reduceSucc_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_791383148____hygCtx___hyg_22_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSucc___regBuiltin_Fin_reduceSucc_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_791383148____hygCtx___hyg_22__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSucc___regBuiltin_Fin_reduceSucc_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_791383148____hygCtx___hyg_22_);
return l_Lean_Meta_Simp_addSimprocBuiltinAttr(v___x_884_, v___x_885_, v___x_886_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSucc___regBuiltin_Fin_reduceSucc_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_791383148____hygCtx___hyg_22____boxed(lean_object* v_a_889_){
_start:
{
lean_object* v_res_890_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSucc___regBuiltin_Fin_reduceSucc_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_791383148____hygCtx___hyg_22_();
v_res_890_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_890_, 0, _res.v0);
}
return v_res_890_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSucc___regBuiltin_Fin_reduceSucc_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_791383148____hygCtx___hyg_24_(){
_start:
{
lean_object* v___x_892_; uint8_t v___x_893_; lean_object* v___x_894_; 
v___x_892_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSucc_declare__36___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_791383148____hygCtx___hyg_20_));
v___x_893_ = 1;
v___x_894_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSucc___regBuiltin_Fin_reduceSucc_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_791383148____hygCtx___hyg_22_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSucc___regBuiltin_Fin_reduceSucc_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_791383148____hygCtx___hyg_22__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSucc___regBuiltin_Fin_reduceSucc_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_791383148____hygCtx___hyg_22_);
return l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(v___x_892_, v___x_893_, v___x_894_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSucc___regBuiltin_Fin_reduceSucc_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_791383148____hygCtx___hyg_24____boxed(lean_object* v_a_897_){
_start:
{
lean_object* v_res_898_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSucc___regBuiltin_Fin_reduceSucc_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_791383148____hygCtx___hyg_24_();
v_res_898_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_898_, 0, _res.v0);
}
return v_res_898_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceRev___redArg(lean_object* v_e_903_, lean_object* v_a_904_, lean_object* v_a_905_, lean_object* v_a_906_, lean_object* v_a_907_){
_start:
{
lean_object* v___x_909_; lean_object* v___x_910_; uint8_t v___x_911_; 
v___x_909_ = ((lean_object*)(l_Fin_reduceRev___redArg___closed__1));
v___x_910_ = lean_unsigned_to_nat(2u);
v___x_911_ = l_Lean_Expr_isAppOfArity(v_e_903_, v___x_909_, v___x_910_);
if (v___x_911_ == 0)
{
lean_object* v___x_912_; uint8_t v_tag_913_; 
v___x_912_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_913_ = 0;
struct lean_results_1 _res = {v___x_912_, v_tag_913_};
return _res;
}
else
{
lean_object* v___x_914_; lean_object* v___y_915_; uint8_t v___y_916_; 
v___x_914_ = l_Lean_Expr_appArg_x21(v_e_903_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_914_, v_a_904_, v_a_905_, v_a_906_, v_a_907_);
v___y_915_ = _res.v0;
v___y_916_ = _res.v1;
}
if (v___y_916_ == 0)
{
if (lean_obj_tag(v___y_915_) == 1)
{
lean_object* v_val_917_; lean_object* v___x_919_; uint8_t v_isShared_920_; uint8_t v_isSharedCheck_942_; 
v_val_917_ = lean_ctor_get(v___y_915_, 0);
v_isSharedCheck_942_ = !lean_is_exclusive(v___y_915_);
if (v_isSharedCheck_942_ == 0)
{
v___x_919_ = v___y_915_;
v_isShared_920_ = v_isSharedCheck_942_;
goto v_resetjp_918_;
}
else
{
lean_inc(v_val_917_);
lean_dec(v___y_915_);
v___x_919_ = lean_box(0);
v_isShared_920_ = v_isSharedCheck_942_;
goto v_resetjp_918_;
}
v_resetjp_918_:
{
lean_object* v_n_921_; lean_object* v_value_922_; lean_object* v___x_923_; lean_object* v___x_924_; lean_object* v___x_925_; lean_object* v_r_926_; lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v___x_930_; lean_object* v___x_931_; lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_939_; 
v_n_921_ = lean_ctor_get(v_val_917_, 0);
lean_inc_n(v_n_921_, 2);
v_value_922_ = lean_ctor_get(v_val_917_, 1);
lean_inc(v_value_922_);
lean_dec(v_val_917_);
v___x_923_ = lean_unsigned_to_nat(1u);
v___x_924_ = lean_nat_add(v_value_922_, v___x_923_);
lean_dec(v_value_922_);
v___x_925_ = lean_nat_sub(v_n_921_, v___x_924_);
lean_dec(v___x_924_);
v_r_926_ = l_Lean_mkRawNatLit(v___x_925_);
v___x_927_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6);
v___x_928_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9);
v___x_929_ = l_Lean_mkNatLit(v_n_921_);
lean_inc_ref(v___x_929_);
v___x_930_ = l_Lean_Expr_app___override(v___x_928_, v___x_929_);
v___x_931_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12);
v___x_932_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16);
v___x_933_ = lean_nat_sub(v_n_921_, v___x_923_);
lean_dec(v_n_921_);
v___x_934_ = l_Lean_mkNatLit(v___x_933_);
v___x_935_ = l_Lean_Expr_app___override(v___x_932_, v___x_934_);
lean_inc_ref(v_r_926_);
v___x_936_ = l_Lean_mkApp3(v___x_931_, v___x_929_, v___x_935_, v_r_926_);
v___x_937_ = l_Lean_mkApp3(v___x_927_, v___x_930_, v_r_926_, v___x_936_);
if (v_isShared_920_ == 0)
{
lean_ctor_set_tag(v___x_919_, 0);
lean_ctor_set(v___x_919_, 0, v___x_937_);
v___x_939_ = v___x_919_;
goto v_reusejp_938_;
}
else
{
lean_object* v_reuseFailAlloc_941_; 
v_reuseFailAlloc_941_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_941_, 0, v___x_937_);
v___x_939_ = v_reuseFailAlloc_941_;
goto v_reusejp_938_;
}
v_reusejp_938_:
{
uint8_t v_tag_940_; 
v_tag_940_ = 0;
struct lean_results_1 _res = {v___x_939_, v_tag_940_};
return _res;
}
}
}
else
{
lean_object* v___x_943_; uint8_t v_tag_944_; 
lean_dec(v___y_915_);
v___x_943_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_944_ = 0;
struct lean_results_1 _res = {v___x_943_, v_tag_944_};
return _res;
}
}
else
{
uint8_t v_tag_945_; 
v_tag_945_ = 1;
struct lean_results_1 _res = {v___y_915_, v_tag_945_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Fin_reduceRev___redArg___boxed(lean_object* v_e_946_, lean_object* v_a_947_, lean_object* v_a_948_, lean_object* v_a_949_, lean_object* v_a_950_, lean_object* v_a_951_){
_start:
{
lean_object* v_res_952_; 
{
struct lean_results_1 _res = l_Fin_reduceRev___redArg(v_e_946_, v_a_947_, v_a_948_, v_a_949_, v_a_950_);
v_res_952_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_952_, 0, _res.v0);
}
lean_dec(v_a_950_);
lean_dec_ref(v_a_949_);
lean_dec(v_a_948_);
lean_dec_ref(v_a_947_);
lean_dec_ref(v_e_946_);
return v_res_952_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceRev(lean_object* v_e_953_, lean_object* v_a_954_, lean_object* v_a_955_, lean_object* v_a_956_, lean_object* v_a_957_, lean_object* v_a_958_, lean_object* v_a_959_, lean_object* v_a_960_){
_start:
{
return l_Fin_reduceRev___redArg(v_e_953_, v_a_957_, v_a_958_, v_a_959_, v_a_960_);
}
}
LEAN_EXPORT lean_object* l_Fin_reduceRev___boxed(lean_object* v_e_964_, lean_object* v_a_965_, lean_object* v_a_966_, lean_object* v_a_967_, lean_object* v_a_968_, lean_object* v_a_969_, lean_object* v_a_970_, lean_object* v_a_971_, lean_object* v_a_972_){
_start:
{
lean_object* v_res_973_; 
{
struct lean_results_1 _res = l_Fin_reduceRev(v_e_964_, v_a_965_, v_a_966_, v_a_967_, v_a_968_, v_a_969_, v_a_970_, v_a_971_);
v_res_973_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_973_, 0, _res.v0);
}
lean_dec(v_a_971_);
lean_dec_ref(v_a_970_);
lean_dec(v_a_969_);
lean_dec_ref(v_a_968_);
lean_dec(v_a_967_);
lean_dec_ref(v_a_966_);
lean_dec(v_a_965_);
lean_dec_ref(v_e_964_);
return v_res_973_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceRev_declare__41_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1908203373____hygCtx___hyg_20_(){
_start:
{
lean_object* v___x_989_; lean_object* v___x_990_; lean_object* v___x_991_; 
v___x_989_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceRev_declare__41___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1908203373____hygCtx___hyg_20_));
v___x_990_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceRev_declare__41___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1908203373____hygCtx___hyg_20_));
v___x_991_ = lean_alloc_closure((void*)(l_Fin_reduceRev___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinDSimproc(v___x_989_, v___x_990_, v___x_991_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceRev_declare__41_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1908203373____hygCtx___hyg_20____boxed(lean_object* v_a_994_){
_start:
{
lean_object* v_res_995_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceRev_declare__41_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1908203373____hygCtx___hyg_20_();
v_res_995_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_995_, 0, _res.v0);
}
return v_res_995_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceRev___regBuiltin_Fin_reduceRev_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1908203373____hygCtx___hyg_22_(void){
_start:
{
lean_object* v___x_996_; lean_object* v___x_997_; 
v___x_996_ = lean_alloc_closure((void*)(l_Fin_reduceRev___boxed), 9, 0);
v___x_997_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_997_, 0, v___x_996_);
return v___x_997_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceRev___regBuiltin_Fin_reduceRev_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1908203373____hygCtx___hyg_22_(){
_start:
{
lean_object* v___x_999_; uint8_t v___x_1000_; lean_object* v___x_1001_; 
v___x_999_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceRev_declare__41___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1908203373____hygCtx___hyg_20_));
v___x_1000_ = 1;
v___x_1001_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceRev___regBuiltin_Fin_reduceRev_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1908203373____hygCtx___hyg_22_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceRev___regBuiltin_Fin_reduceRev_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1908203373____hygCtx___hyg_22__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceRev___regBuiltin_Fin_reduceRev_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1908203373____hygCtx___hyg_22_);
return l_Lean_Meta_Simp_addSimprocBuiltinAttr(v___x_999_, v___x_1000_, v___x_1001_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceRev___regBuiltin_Fin_reduceRev_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1908203373____hygCtx___hyg_22____boxed(lean_object* v_a_1004_){
_start:
{
lean_object* v_res_1005_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceRev___regBuiltin_Fin_reduceRev_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1908203373____hygCtx___hyg_22_();
v_res_1005_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1005_, 0, _res.v0);
}
return v_res_1005_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceRev___regBuiltin_Fin_reduceRev_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1908203373____hygCtx___hyg_24_(){
_start:
{
lean_object* v___x_1007_; uint8_t v___x_1008_; lean_object* v___x_1009_; 
v___x_1007_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceRev_declare__41___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1908203373____hygCtx___hyg_20_));
v___x_1008_ = 1;
v___x_1009_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceRev___regBuiltin_Fin_reduceRev_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1908203373____hygCtx___hyg_22_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceRev___regBuiltin_Fin_reduceRev_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1908203373____hygCtx___hyg_22__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceRev___regBuiltin_Fin_reduceRev_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1908203373____hygCtx___hyg_22_);
return l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(v___x_1007_, v___x_1008_, v___x_1009_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceRev___regBuiltin_Fin_reduceRev_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1908203373____hygCtx___hyg_24____boxed(lean_object* v_a_1012_){
_start:
{
lean_object* v_res_1013_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceRev___regBuiltin_Fin_reduceRev_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1908203373____hygCtx___hyg_24_();
v_res_1013_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1013_, 0, _res.v0);
}
return v_res_1013_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceLast___redArg(lean_object* v_e_1018_, lean_object* v_a_1019_, lean_object* v_a_1020_, lean_object* v_a_1021_, lean_object* v_a_1022_){
_start:
{
lean_object* v___x_1024_; lean_object* v___x_1025_; uint8_t v___x_1026_; 
v___x_1024_ = ((lean_object*)(l_Fin_reduceLast___redArg___closed__1));
v___x_1025_ = lean_unsigned_to_nat(1u);
v___x_1026_ = l_Lean_Expr_isAppOfArity(v_e_1018_, v___x_1024_, v___x_1025_);
if (v___x_1026_ == 0)
{
lean_object* v___x_1027_; uint8_t v_tag_1028_; 
v___x_1027_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_1028_ = 0;
struct lean_results_1 _res = {v___x_1027_, v_tag_1028_};
return _res;
}
else
{
lean_object* v___x_1029_; lean_object* v___y_1030_; uint8_t v___y_1031_; 
v___x_1029_ = l_Lean_Expr_appArg_x21(v_e_1018_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v___x_1029_, v_a_1019_, v_a_1020_, v_a_1021_, v_a_1022_);
v___y_1030_ = _res.v0;
v___y_1031_ = _res.v1;
}
lean_dec_ref(v___x_1029_);
if (v___y_1031_ == 0)
{
if (lean_obj_tag(v___y_1030_) == 1)
{
lean_object* v_val_1032_; lean_object* v___x_1034_; uint8_t v_isShared_1035_; uint8_t v_isSharedCheck_1053_; 
v_val_1032_ = lean_ctor_get(v___y_1030_, 0);
v_isSharedCheck_1053_ = !lean_is_exclusive(v___y_1030_);
if (v_isSharedCheck_1053_ == 0)
{
v___x_1034_ = v___y_1030_;
v_isShared_1035_ = v_isSharedCheck_1053_;
goto v_resetjp_1033_;
}
else
{
lean_inc(v_val_1032_);
lean_dec(v___y_1030_);
v___x_1034_ = lean_box(0);
v_isShared_1035_ = v_isSharedCheck_1053_;
goto v_resetjp_1033_;
}
v_resetjp_1033_:
{
lean_object* v___x_1036_; lean_object* v_r_1037_; lean_object* v___x_1038_; lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; lean_object* v___x_1044_; lean_object* v___x_1045_; lean_object* v___x_1046_; lean_object* v___x_1047_; lean_object* v___x_1048_; lean_object* v___x_1050_; 
v___x_1036_ = lean_nat_add(v_val_1032_, v___x_1025_);
v_r_1037_ = l_Lean_mkRawNatLit(v_val_1032_);
v___x_1038_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6);
v___x_1039_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9);
lean_inc(v___x_1036_);
v___x_1040_ = l_Lean_mkNatLit(v___x_1036_);
lean_inc_ref(v___x_1040_);
v___x_1041_ = l_Lean_Expr_app___override(v___x_1039_, v___x_1040_);
v___x_1042_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12);
v___x_1043_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16);
v___x_1044_ = lean_nat_sub(v___x_1036_, v___x_1025_);
lean_dec(v___x_1036_);
v___x_1045_ = l_Lean_mkNatLit(v___x_1044_);
v___x_1046_ = l_Lean_Expr_app___override(v___x_1043_, v___x_1045_);
lean_inc_ref(v_r_1037_);
v___x_1047_ = l_Lean_mkApp3(v___x_1042_, v___x_1040_, v___x_1046_, v_r_1037_);
v___x_1048_ = l_Lean_mkApp3(v___x_1038_, v___x_1041_, v_r_1037_, v___x_1047_);
if (v_isShared_1035_ == 0)
{
lean_ctor_set_tag(v___x_1034_, 0);
lean_ctor_set(v___x_1034_, 0, v___x_1048_);
v___x_1050_ = v___x_1034_;
goto v_reusejp_1049_;
}
else
{
lean_object* v_reuseFailAlloc_1052_; 
v_reuseFailAlloc_1052_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1052_, 0, v___x_1048_);
v___x_1050_ = v_reuseFailAlloc_1052_;
goto v_reusejp_1049_;
}
v_reusejp_1049_:
{
uint8_t v_tag_1051_; 
v_tag_1051_ = 0;
struct lean_results_1 _res = {v___x_1050_, v_tag_1051_};
return _res;
}
}
}
else
{
lean_object* v___x_1054_; uint8_t v_tag_1055_; 
lean_dec(v___y_1030_);
v___x_1054_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_1055_ = 0;
struct lean_results_1 _res = {v___x_1054_, v_tag_1055_};
return _res;
}
}
else
{
uint8_t v_tag_1056_; 
v_tag_1056_ = 1;
struct lean_results_1 _res = {v___y_1030_, v_tag_1056_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Fin_reduceLast___redArg___boxed(lean_object* v_e_1057_, lean_object* v_a_1058_, lean_object* v_a_1059_, lean_object* v_a_1060_, lean_object* v_a_1061_, lean_object* v_a_1062_){
_start:
{
lean_object* v_res_1063_; 
{
struct lean_results_1 _res = l_Fin_reduceLast___redArg(v_e_1057_, v_a_1058_, v_a_1059_, v_a_1060_, v_a_1061_);
v_res_1063_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1063_, 0, _res.v0);
}
lean_dec(v_a_1061_);
lean_dec_ref(v_a_1060_);
lean_dec(v_a_1059_);
lean_dec_ref(v_a_1058_);
lean_dec_ref(v_e_1057_);
return v_res_1063_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceLast(lean_object* v_e_1064_, lean_object* v_a_1065_, lean_object* v_a_1066_, lean_object* v_a_1067_, lean_object* v_a_1068_, lean_object* v_a_1069_, lean_object* v_a_1070_, lean_object* v_a_1071_){
_start:
{
return l_Fin_reduceLast___redArg(v_e_1064_, v_a_1068_, v_a_1069_, v_a_1070_, v_a_1071_);
}
}
LEAN_EXPORT lean_object* l_Fin_reduceLast___boxed(lean_object* v_e_1075_, lean_object* v_a_1076_, lean_object* v_a_1077_, lean_object* v_a_1078_, lean_object* v_a_1079_, lean_object* v_a_1080_, lean_object* v_a_1081_, lean_object* v_a_1082_, lean_object* v_a_1083_){
_start:
{
lean_object* v_res_1084_; 
{
struct lean_results_1 _res = l_Fin_reduceLast(v_e_1075_, v_a_1076_, v_a_1077_, v_a_1078_, v_a_1079_, v_a_1080_, v_a_1081_, v_a_1082_);
v_res_1084_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1084_, 0, _res.v0);
}
lean_dec(v_a_1082_);
lean_dec_ref(v_a_1081_);
lean_dec(v_a_1080_);
lean_dec_ref(v_a_1079_);
lean_dec(v_a_1078_);
lean_dec_ref(v_a_1077_);
lean_dec(v_a_1076_);
lean_dec_ref(v_e_1075_);
return v_res_1084_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLast_declare__46_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2283357283____hygCtx___hyg_20_(){
_start:
{
lean_object* v___x_1099_; lean_object* v___x_1100_; lean_object* v___x_1101_; 
v___x_1099_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLast_declare__46___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2283357283____hygCtx___hyg_20_));
v___x_1100_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLast_declare__46___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2283357283____hygCtx___hyg_20_));
v___x_1101_ = lean_alloc_closure((void*)(l_Fin_reduceLast___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinDSimproc(v___x_1099_, v___x_1100_, v___x_1101_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLast_declare__46_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2283357283____hygCtx___hyg_20____boxed(lean_object* v_a_1104_){
_start:
{
lean_object* v_res_1105_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLast_declare__46_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2283357283____hygCtx___hyg_20_();
v_res_1105_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1105_, 0, _res.v0);
}
return v_res_1105_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLast___regBuiltin_Fin_reduceLast_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2283357283____hygCtx___hyg_22_(void){
_start:
{
lean_object* v___x_1106_; lean_object* v___x_1107_; 
v___x_1106_ = lean_alloc_closure((void*)(l_Fin_reduceLast___boxed), 9, 0);
v___x_1107_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1107_, 0, v___x_1106_);
return v___x_1107_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLast___regBuiltin_Fin_reduceLast_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2283357283____hygCtx___hyg_22_(){
_start:
{
lean_object* v___x_1109_; uint8_t v___x_1110_; lean_object* v___x_1111_; 
v___x_1109_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLast_declare__46___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2283357283____hygCtx___hyg_20_));
v___x_1110_ = 1;
v___x_1111_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLast___regBuiltin_Fin_reduceLast_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2283357283____hygCtx___hyg_22_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLast___regBuiltin_Fin_reduceLast_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2283357283____hygCtx___hyg_22__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLast___regBuiltin_Fin_reduceLast_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2283357283____hygCtx___hyg_22_);
return l_Lean_Meta_Simp_addSimprocBuiltinAttr(v___x_1109_, v___x_1110_, v___x_1111_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLast___regBuiltin_Fin_reduceLast_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2283357283____hygCtx___hyg_22____boxed(lean_object* v_a_1114_){
_start:
{
lean_object* v_res_1115_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLast___regBuiltin_Fin_reduceLast_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2283357283____hygCtx___hyg_22_();
v_res_1115_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1115_, 0, _res.v0);
}
return v_res_1115_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLast___regBuiltin_Fin_reduceLast_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2283357283____hygCtx___hyg_24_(){
_start:
{
lean_object* v___x_1117_; uint8_t v___x_1118_; lean_object* v___x_1119_; 
v___x_1117_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLast_declare__46___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2283357283____hygCtx___hyg_20_));
v___x_1118_ = 1;
v___x_1119_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLast___regBuiltin_Fin_reduceLast_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2283357283____hygCtx___hyg_22_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLast___regBuiltin_Fin_reduceLast_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2283357283____hygCtx___hyg_22__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLast___regBuiltin_Fin_reduceLast_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2283357283____hygCtx___hyg_22_);
return l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(v___x_1117_, v___x_1118_, v___x_1119_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLast___regBuiltin_Fin_reduceLast_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2283357283____hygCtx___hyg_24____boxed(lean_object* v_a_1122_){
_start:
{
lean_object* v_res_1123_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLast___regBuiltin_Fin_reduceLast_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2283357283____hygCtx___hyg_24_();
v_res_1123_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1123_, 0, _res.v0);
}
return v_res_1123_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceAdd___redArg(lean_object* v_e_1129_, lean_object* v_a_1130_, lean_object* v_a_1131_, lean_object* v_a_1132_, lean_object* v_a_1133_){
_start:
{
lean_object* v___x_1135_; lean_object* v___x_1136_; uint8_t v___x_1137_; 
v___x_1135_ = ((lean_object*)(l_Fin_reduceAdd___redArg___closed__2));
v___x_1136_ = lean_unsigned_to_nat(6u);
v___x_1137_ = l_Lean_Expr_isAppOfArity(v_e_1129_, v___x_1135_, v___x_1136_);
if (v___x_1137_ == 0)
{
lean_object* v___x_1138_; uint8_t v_tag_1139_; 
v___x_1138_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_1139_ = 0;
struct lean_results_1 _res = {v___x_1138_, v_tag_1139_};
return _res;
}
else
{
lean_object* v___x_1140_; lean_object* v___x_1141_; lean_object* v___y_1142_; uint8_t v___y_1143_; 
v___x_1140_ = l_Lean_Expr_appFn_x21(v_e_1129_);
v___x_1141_ = l_Lean_Expr_appArg_x21(v___x_1140_);
lean_dec_ref(v___x_1140_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_1141_, v_a_1130_, v_a_1131_, v_a_1132_, v_a_1133_);
v___y_1142_ = _res.v0;
v___y_1143_ = _res.v1;
}
if (v___y_1143_ == 0)
{
if (lean_obj_tag(v___y_1142_) == 1)
{
lean_object* v_val_1144_; lean_object* v___x_1145_; lean_object* v___y_1146_; uint8_t v___y_1147_; 
v_val_1144_ = lean_ctor_get(v___y_1142_, 0);
lean_inc(v_val_1144_);
lean_dec_ref_known(v___y_1142_, 1);
v___x_1145_ = l_Lean_Expr_appArg_x21(v_e_1129_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_1145_, v_a_1130_, v_a_1131_, v_a_1132_, v_a_1133_);
v___y_1146_ = _res.v0;
v___y_1147_ = _res.v1;
}
if (v___y_1147_ == 0)
{
if (lean_obj_tag(v___y_1146_) == 1)
{
lean_object* v_val_1148_; lean_object* v___x_1150_; uint8_t v_isShared_1151_; uint8_t v_isSharedCheck_1177_; 
v_val_1148_ = lean_ctor_get(v___y_1146_, 0);
v_isSharedCheck_1177_ = !lean_is_exclusive(v___y_1146_);
if (v_isSharedCheck_1177_ == 0)
{
v___x_1150_ = v___y_1146_;
v_isShared_1151_ = v_isSharedCheck_1177_;
goto v_resetjp_1149_;
}
else
{
lean_inc(v_val_1148_);
lean_dec(v___y_1146_);
v___x_1150_ = lean_box(0);
v_isShared_1151_ = v_isSharedCheck_1177_;
goto v_resetjp_1149_;
}
v_resetjp_1149_:
{
lean_object* v_n_1152_; lean_object* v_value_1153_; lean_object* v_n_1154_; lean_object* v_value_1155_; uint8_t v___x_1156_; 
v_n_1152_ = lean_ctor_get(v_val_1144_, 0);
lean_inc(v_n_1152_);
v_value_1153_ = lean_ctor_get(v_val_1144_, 1);
lean_inc(v_value_1153_);
lean_dec(v_val_1144_);
v_n_1154_ = lean_ctor_get(v_val_1148_, 0);
lean_inc(v_n_1154_);
v_value_1155_ = lean_ctor_get(v_val_1148_, 1);
lean_inc(v_value_1155_);
lean_dec(v_val_1148_);
v___x_1156_ = lean_nat_dec_eq(v_n_1152_, v_n_1154_);
lean_dec(v_n_1154_);
if (v___x_1156_ == 0)
{
lean_object* v___x_1157_; uint8_t v_tag_1158_; 
lean_dec(v_value_1155_);
lean_dec(v_value_1153_);
lean_dec(v_n_1152_);
lean_del_object(v___x_1150_);
v___x_1157_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_1158_ = 0;
struct lean_results_1 _res = {v___x_1157_, v_tag_1158_};
return _res;
}
else
{
lean_object* v___x_1159_; lean_object* v_r_1160_; lean_object* v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; lean_object* v___x_1164_; lean_object* v___x_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; lean_object* v___x_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1174_; 
v___x_1159_ = l_Fin_add(v_n_1152_, v_value_1153_, v_value_1155_);
lean_dec(v_value_1155_);
lean_dec(v_value_1153_);
v_r_1160_ = l_Lean_mkRawNatLit(v___x_1159_);
v___x_1161_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6);
v___x_1162_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9);
lean_inc(v_n_1152_);
v___x_1163_ = l_Lean_mkNatLit(v_n_1152_);
lean_inc_ref(v___x_1163_);
v___x_1164_ = l_Lean_Expr_app___override(v___x_1162_, v___x_1163_);
v___x_1165_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12);
v___x_1166_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16);
v___x_1167_ = lean_unsigned_to_nat(1u);
v___x_1168_ = lean_nat_sub(v_n_1152_, v___x_1167_);
lean_dec(v_n_1152_);
v___x_1169_ = l_Lean_mkNatLit(v___x_1168_);
v___x_1170_ = l_Lean_Expr_app___override(v___x_1166_, v___x_1169_);
lean_inc_ref(v_r_1160_);
v___x_1171_ = l_Lean_mkApp3(v___x_1165_, v___x_1163_, v___x_1170_, v_r_1160_);
v___x_1172_ = l_Lean_mkApp3(v___x_1161_, v___x_1164_, v_r_1160_, v___x_1171_);
if (v_isShared_1151_ == 0)
{
lean_ctor_set_tag(v___x_1150_, 0);
lean_ctor_set(v___x_1150_, 0, v___x_1172_);
v___x_1174_ = v___x_1150_;
goto v_reusejp_1173_;
}
else
{
lean_object* v_reuseFailAlloc_1176_; 
v_reuseFailAlloc_1176_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1176_, 0, v___x_1172_);
v___x_1174_ = v_reuseFailAlloc_1176_;
goto v_reusejp_1173_;
}
v_reusejp_1173_:
{
uint8_t v_tag_1175_; 
v_tag_1175_ = 0;
struct lean_results_1 _res = {v___x_1174_, v_tag_1175_};
return _res;
}
}
}
}
else
{
lean_object* v___x_1178_; uint8_t v_tag_1179_; 
lean_dec(v___y_1146_);
lean_dec(v_val_1144_);
v___x_1178_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_1179_ = 0;
struct lean_results_1 _res = {v___x_1178_, v_tag_1179_};
return _res;
}
}
else
{
uint8_t v_tag_1180_; 
lean_dec(v_val_1144_);
v_tag_1180_ = 1;
struct lean_results_1 _res = {v___y_1146_, v_tag_1180_};
return _res;
}
}
else
{
lean_object* v___x_1181_; uint8_t v_tag_1182_; 
lean_dec(v___y_1142_);
v___x_1181_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_1182_ = 0;
struct lean_results_1 _res = {v___x_1181_, v_tag_1182_};
return _res;
}
}
else
{
uint8_t v_tag_1183_; 
v_tag_1183_ = 1;
struct lean_results_1 _res = {v___y_1142_, v_tag_1183_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Fin_reduceAdd___redArg___boxed(lean_object* v_e_1184_, lean_object* v_a_1185_, lean_object* v_a_1186_, lean_object* v_a_1187_, lean_object* v_a_1188_, lean_object* v_a_1189_){
_start:
{
lean_object* v_res_1190_; 
{
struct lean_results_1 _res = l_Fin_reduceAdd___redArg(v_e_1184_, v_a_1185_, v_a_1186_, v_a_1187_, v_a_1188_);
v_res_1190_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1190_, 0, _res.v0);
}
lean_dec(v_a_1188_);
lean_dec_ref(v_a_1187_);
lean_dec(v_a_1186_);
lean_dec_ref(v_a_1185_);
lean_dec_ref(v_e_1184_);
return v_res_1190_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceAdd(lean_object* v_e_1191_, lean_object* v_a_1192_, lean_object* v_a_1193_, lean_object* v_a_1194_, lean_object* v_a_1195_, lean_object* v_a_1196_, lean_object* v_a_1197_, lean_object* v_a_1198_){
_start:
{
return l_Fin_reduceAdd___redArg(v_e_1191_, v_a_1195_, v_a_1196_, v_a_1197_, v_a_1198_);
}
}
LEAN_EXPORT lean_object* l_Fin_reduceAdd___boxed(lean_object* v_e_1202_, lean_object* v_a_1203_, lean_object* v_a_1204_, lean_object* v_a_1205_, lean_object* v_a_1206_, lean_object* v_a_1207_, lean_object* v_a_1208_, lean_object* v_a_1209_, lean_object* v_a_1210_){
_start:
{
lean_object* v_res_1211_; 
{
struct lean_results_1 _res = l_Fin_reduceAdd(v_e_1202_, v_a_1203_, v_a_1204_, v_a_1205_, v_a_1206_, v_a_1207_, v_a_1208_, v_a_1209_);
v_res_1211_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1211_, 0, _res.v0);
}
lean_dec(v_a_1209_);
lean_dec_ref(v_a_1208_);
lean_dec(v_a_1207_);
lean_dec_ref(v_a_1206_);
lean_dec(v_a_1205_);
lean_dec_ref(v_a_1204_);
lean_dec(v_a_1203_);
lean_dec_ref(v_e_1202_);
return v_res_1211_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27_(){
_start:
{
lean_object* v___x_1238_; lean_object* v___x_1239_; lean_object* v___x_1240_; 
v___x_1238_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27_));
v___x_1239_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__4_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27_));
v___x_1240_ = lean_alloc_closure((void*)(l_Fin_reduceAdd___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinDSimproc(v___x_1238_, v___x_1239_, v___x_1240_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27____boxed(lean_object* v_a_1243_){
_start:
{
lean_object* v_res_1244_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27_();
v_res_1244_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1244_, 0, _res.v0);
}
return v_res_1244_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAdd___regBuiltin_Fin_reduceAdd_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_29_(void){
_start:
{
lean_object* v___x_1245_; lean_object* v___x_1246_; 
v___x_1245_ = lean_alloc_closure((void*)(l_Fin_reduceAdd___boxed), 9, 0);
v___x_1246_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1246_, 0, v___x_1245_);
return v___x_1246_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAdd___regBuiltin_Fin_reduceAdd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_29_(){
_start:
{
lean_object* v___x_1248_; uint8_t v___x_1249_; lean_object* v___x_1250_; 
v___x_1248_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27_));
v___x_1249_ = 1;
v___x_1250_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAdd___regBuiltin_Fin_reduceAdd_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_29_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAdd___regBuiltin_Fin_reduceAdd_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_29__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAdd___regBuiltin_Fin_reduceAdd_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_29_);
return l_Lean_Meta_Simp_addSimprocBuiltinAttr(v___x_1248_, v___x_1249_, v___x_1250_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAdd___regBuiltin_Fin_reduceAdd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_29____boxed(lean_object* v_a_1253_){
_start:
{
lean_object* v_res_1254_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAdd___regBuiltin_Fin_reduceAdd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_29_();
v_res_1254_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1254_, 0, _res.v0);
}
return v_res_1254_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAdd___regBuiltin_Fin_reduceAdd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_31_(){
_start:
{
lean_object* v___x_1256_; uint8_t v___x_1257_; lean_object* v___x_1258_; 
v___x_1256_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27_));
v___x_1257_ = 1;
v___x_1258_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAdd___regBuiltin_Fin_reduceAdd_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_29_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAdd___regBuiltin_Fin_reduceAdd_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_29__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAdd___regBuiltin_Fin_reduceAdd_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_29_);
return l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(v___x_1256_, v___x_1257_, v___x_1258_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAdd___regBuiltin_Fin_reduceAdd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_31____boxed(lean_object* v_a_1261_){
_start:
{
lean_object* v_res_1262_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAdd___regBuiltin_Fin_reduceAdd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_31_();
v_res_1262_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1262_, 0, _res.v0);
}
return v_res_1262_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceMul___redArg(lean_object* v_e_1268_, lean_object* v_a_1269_, lean_object* v_a_1270_, lean_object* v_a_1271_, lean_object* v_a_1272_){
_start:
{
lean_object* v___x_1274_; lean_object* v___x_1275_; uint8_t v___x_1276_; 
v___x_1274_ = ((lean_object*)(l_Fin_reduceMul___redArg___closed__2));
v___x_1275_ = lean_unsigned_to_nat(6u);
v___x_1276_ = l_Lean_Expr_isAppOfArity(v_e_1268_, v___x_1274_, v___x_1275_);
if (v___x_1276_ == 0)
{
lean_object* v___x_1277_; uint8_t v_tag_1278_; 
v___x_1277_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_1278_ = 0;
struct lean_results_1 _res = {v___x_1277_, v_tag_1278_};
return _res;
}
else
{
lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___y_1281_; uint8_t v___y_1282_; 
v___x_1279_ = l_Lean_Expr_appFn_x21(v_e_1268_);
v___x_1280_ = l_Lean_Expr_appArg_x21(v___x_1279_);
lean_dec_ref(v___x_1279_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_1280_, v_a_1269_, v_a_1270_, v_a_1271_, v_a_1272_);
v___y_1281_ = _res.v0;
v___y_1282_ = _res.v1;
}
if (v___y_1282_ == 0)
{
if (lean_obj_tag(v___y_1281_) == 1)
{
lean_object* v_val_1283_; lean_object* v___x_1284_; lean_object* v___y_1285_; uint8_t v___y_1286_; 
v_val_1283_ = lean_ctor_get(v___y_1281_, 0);
lean_inc(v_val_1283_);
lean_dec_ref_known(v___y_1281_, 1);
v___x_1284_ = l_Lean_Expr_appArg_x21(v_e_1268_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_1284_, v_a_1269_, v_a_1270_, v_a_1271_, v_a_1272_);
v___y_1285_ = _res.v0;
v___y_1286_ = _res.v1;
}
if (v___y_1286_ == 0)
{
if (lean_obj_tag(v___y_1285_) == 1)
{
lean_object* v_val_1287_; lean_object* v___x_1289_; uint8_t v_isShared_1290_; uint8_t v_isSharedCheck_1316_; 
v_val_1287_ = lean_ctor_get(v___y_1285_, 0);
v_isSharedCheck_1316_ = !lean_is_exclusive(v___y_1285_);
if (v_isSharedCheck_1316_ == 0)
{
v___x_1289_ = v___y_1285_;
v_isShared_1290_ = v_isSharedCheck_1316_;
goto v_resetjp_1288_;
}
else
{
lean_inc(v_val_1287_);
lean_dec(v___y_1285_);
v___x_1289_ = lean_box(0);
v_isShared_1290_ = v_isSharedCheck_1316_;
goto v_resetjp_1288_;
}
v_resetjp_1288_:
{
lean_object* v_n_1291_; lean_object* v_value_1292_; lean_object* v_n_1293_; lean_object* v_value_1294_; uint8_t v___x_1295_; 
v_n_1291_ = lean_ctor_get(v_val_1283_, 0);
lean_inc(v_n_1291_);
v_value_1292_ = lean_ctor_get(v_val_1283_, 1);
lean_inc(v_value_1292_);
lean_dec(v_val_1283_);
v_n_1293_ = lean_ctor_get(v_val_1287_, 0);
lean_inc(v_n_1293_);
v_value_1294_ = lean_ctor_get(v_val_1287_, 1);
lean_inc(v_value_1294_);
lean_dec(v_val_1287_);
v___x_1295_ = lean_nat_dec_eq(v_n_1291_, v_n_1293_);
lean_dec(v_n_1293_);
if (v___x_1295_ == 0)
{
lean_object* v___x_1296_; uint8_t v_tag_1297_; 
lean_dec(v_value_1294_);
lean_dec(v_value_1292_);
lean_dec(v_n_1291_);
lean_del_object(v___x_1289_);
v___x_1296_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_1297_ = 0;
struct lean_results_1 _res = {v___x_1296_, v_tag_1297_};
return _res;
}
else
{
lean_object* v___x_1298_; lean_object* v_r_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; lean_object* v___x_1305_; lean_object* v___x_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___x_1310_; lean_object* v___x_1311_; lean_object* v___x_1313_; 
v___x_1298_ = l_Fin_mul(v_n_1291_, v_value_1292_, v_value_1294_);
lean_dec(v_value_1294_);
lean_dec(v_value_1292_);
v_r_1299_ = l_Lean_mkRawNatLit(v___x_1298_);
v___x_1300_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6);
v___x_1301_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9);
lean_inc(v_n_1291_);
v___x_1302_ = l_Lean_mkNatLit(v_n_1291_);
lean_inc_ref(v___x_1302_);
v___x_1303_ = l_Lean_Expr_app___override(v___x_1301_, v___x_1302_);
v___x_1304_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12);
v___x_1305_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16);
v___x_1306_ = lean_unsigned_to_nat(1u);
v___x_1307_ = lean_nat_sub(v_n_1291_, v___x_1306_);
lean_dec(v_n_1291_);
v___x_1308_ = l_Lean_mkNatLit(v___x_1307_);
v___x_1309_ = l_Lean_Expr_app___override(v___x_1305_, v___x_1308_);
lean_inc_ref(v_r_1299_);
v___x_1310_ = l_Lean_mkApp3(v___x_1304_, v___x_1302_, v___x_1309_, v_r_1299_);
v___x_1311_ = l_Lean_mkApp3(v___x_1300_, v___x_1303_, v_r_1299_, v___x_1310_);
if (v_isShared_1290_ == 0)
{
lean_ctor_set_tag(v___x_1289_, 0);
lean_ctor_set(v___x_1289_, 0, v___x_1311_);
v___x_1313_ = v___x_1289_;
goto v_reusejp_1312_;
}
else
{
lean_object* v_reuseFailAlloc_1315_; 
v_reuseFailAlloc_1315_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1315_, 0, v___x_1311_);
v___x_1313_ = v_reuseFailAlloc_1315_;
goto v_reusejp_1312_;
}
v_reusejp_1312_:
{
uint8_t v_tag_1314_; 
v_tag_1314_ = 0;
struct lean_results_1 _res = {v___x_1313_, v_tag_1314_};
return _res;
}
}
}
}
else
{
lean_object* v___x_1317_; uint8_t v_tag_1318_; 
lean_dec(v___y_1285_);
lean_dec(v_val_1283_);
v___x_1317_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_1318_ = 0;
struct lean_results_1 _res = {v___x_1317_, v_tag_1318_};
return _res;
}
}
else
{
uint8_t v_tag_1319_; 
lean_dec(v_val_1283_);
v_tag_1319_ = 1;
struct lean_results_1 _res = {v___y_1285_, v_tag_1319_};
return _res;
}
}
else
{
lean_object* v___x_1320_; uint8_t v_tag_1321_; 
lean_dec(v___y_1281_);
v___x_1320_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_1321_ = 0;
struct lean_results_1 _res = {v___x_1320_, v_tag_1321_};
return _res;
}
}
else
{
uint8_t v_tag_1322_; 
v_tag_1322_ = 1;
struct lean_results_1 _res = {v___y_1281_, v_tag_1322_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Fin_reduceMul___redArg___boxed(lean_object* v_e_1323_, lean_object* v_a_1324_, lean_object* v_a_1325_, lean_object* v_a_1326_, lean_object* v_a_1327_, lean_object* v_a_1328_){
_start:
{
lean_object* v_res_1329_; 
{
struct lean_results_1 _res = l_Fin_reduceMul___redArg(v_e_1323_, v_a_1324_, v_a_1325_, v_a_1326_, v_a_1327_);
v_res_1329_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1329_, 0, _res.v0);
}
lean_dec(v_a_1327_);
lean_dec_ref(v_a_1326_);
lean_dec(v_a_1325_);
lean_dec_ref(v_a_1324_);
lean_dec_ref(v_e_1323_);
return v_res_1329_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceMul(lean_object* v_e_1330_, lean_object* v_a_1331_, lean_object* v_a_1332_, lean_object* v_a_1333_, lean_object* v_a_1334_, lean_object* v_a_1335_, lean_object* v_a_1336_, lean_object* v_a_1337_){
_start:
{
return l_Fin_reduceMul___redArg(v_e_1330_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_);
}
}
LEAN_EXPORT lean_object* l_Fin_reduceMul___boxed(lean_object* v_e_1341_, lean_object* v_a_1342_, lean_object* v_a_1343_, lean_object* v_a_1344_, lean_object* v_a_1345_, lean_object* v_a_1346_, lean_object* v_a_1347_, lean_object* v_a_1348_, lean_object* v_a_1349_){
_start:
{
lean_object* v_res_1350_; 
{
struct lean_results_1 _res = l_Fin_reduceMul(v_e_1341_, v_a_1342_, v_a_1343_, v_a_1344_, v_a_1345_, v_a_1346_, v_a_1347_, v_a_1348_);
v_res_1350_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1350_, 0, _res.v0);
}
lean_dec(v_a_1348_);
lean_dec_ref(v_a_1347_);
lean_dec(v_a_1346_);
lean_dec_ref(v_a_1345_);
lean_dec(v_a_1344_);
lean_dec_ref(v_a_1343_);
lean_dec(v_a_1342_);
lean_dec_ref(v_e_1341_);
return v_res_1350_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMul_declare__56_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3294261355____hygCtx___hyg_27_(){
_start:
{
lean_object* v___x_1374_; lean_object* v___x_1375_; lean_object* v___x_1376_; 
v___x_1374_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMul_declare__56___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3294261355____hygCtx___hyg_27_));
v___x_1375_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMul_declare__56___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3294261355____hygCtx___hyg_27_));
v___x_1376_ = lean_alloc_closure((void*)(l_Fin_reduceMul___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinDSimproc(v___x_1374_, v___x_1375_, v___x_1376_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMul_declare__56_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3294261355____hygCtx___hyg_27____boxed(lean_object* v_a_1379_){
_start:
{
lean_object* v_res_1380_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMul_declare__56_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3294261355____hygCtx___hyg_27_();
v_res_1380_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1380_, 0, _res.v0);
}
return v_res_1380_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceMul___regBuiltin_Fin_reduceMul_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3294261355____hygCtx___hyg_29_(void){
_start:
{
lean_object* v___x_1381_; lean_object* v___x_1382_; 
v___x_1381_ = lean_alloc_closure((void*)(l_Fin_reduceMul___boxed), 9, 0);
v___x_1382_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1382_, 0, v___x_1381_);
return v___x_1382_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceMul___regBuiltin_Fin_reduceMul_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3294261355____hygCtx___hyg_29_(){
_start:
{
lean_object* v___x_1384_; uint8_t v___x_1385_; lean_object* v___x_1386_; 
v___x_1384_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMul_declare__56___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3294261355____hygCtx___hyg_27_));
v___x_1385_ = 1;
v___x_1386_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceMul___regBuiltin_Fin_reduceMul_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3294261355____hygCtx___hyg_29_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceMul___regBuiltin_Fin_reduceMul_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3294261355____hygCtx___hyg_29__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceMul___regBuiltin_Fin_reduceMul_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3294261355____hygCtx___hyg_29_);
return l_Lean_Meta_Simp_addSimprocBuiltinAttr(v___x_1384_, v___x_1385_, v___x_1386_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceMul___regBuiltin_Fin_reduceMul_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3294261355____hygCtx___hyg_29____boxed(lean_object* v_a_1389_){
_start:
{
lean_object* v_res_1390_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceMul___regBuiltin_Fin_reduceMul_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3294261355____hygCtx___hyg_29_();
v_res_1390_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1390_, 0, _res.v0);
}
return v_res_1390_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceMul___regBuiltin_Fin_reduceMul_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3294261355____hygCtx___hyg_31_(){
_start:
{
lean_object* v___x_1392_; uint8_t v___x_1393_; lean_object* v___x_1394_; 
v___x_1392_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMul_declare__56___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3294261355____hygCtx___hyg_27_));
v___x_1393_ = 1;
v___x_1394_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceMul___regBuiltin_Fin_reduceMul_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3294261355____hygCtx___hyg_29_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceMul___regBuiltin_Fin_reduceMul_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3294261355____hygCtx___hyg_29__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceMul___regBuiltin_Fin_reduceMul_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3294261355____hygCtx___hyg_29_);
return l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(v___x_1392_, v___x_1393_, v___x_1394_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceMul___regBuiltin_Fin_reduceMul_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3294261355____hygCtx___hyg_31____boxed(lean_object* v_a_1397_){
_start:
{
lean_object* v_res_1398_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceMul___regBuiltin_Fin_reduceMul_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3294261355____hygCtx___hyg_31_();
v_res_1398_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1398_, 0, _res.v0);
}
return v_res_1398_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceSub___redArg(lean_object* v_e_1404_, lean_object* v_a_1405_, lean_object* v_a_1406_, lean_object* v_a_1407_, lean_object* v_a_1408_){
_start:
{
lean_object* v___x_1410_; lean_object* v___x_1411_; uint8_t v___x_1412_; 
v___x_1410_ = ((lean_object*)(l_Fin_reduceSub___redArg___closed__2));
v___x_1411_ = lean_unsigned_to_nat(6u);
v___x_1412_ = l_Lean_Expr_isAppOfArity(v_e_1404_, v___x_1410_, v___x_1411_);
if (v___x_1412_ == 0)
{
lean_object* v___x_1413_; uint8_t v_tag_1414_; 
v___x_1413_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_1414_ = 0;
struct lean_results_1 _res = {v___x_1413_, v_tag_1414_};
return _res;
}
else
{
lean_object* v___x_1415_; lean_object* v___x_1416_; lean_object* v___y_1417_; uint8_t v___y_1418_; 
v___x_1415_ = l_Lean_Expr_appFn_x21(v_e_1404_);
v___x_1416_ = l_Lean_Expr_appArg_x21(v___x_1415_);
lean_dec_ref(v___x_1415_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_1416_, v_a_1405_, v_a_1406_, v_a_1407_, v_a_1408_);
v___y_1417_ = _res.v0;
v___y_1418_ = _res.v1;
}
if (v___y_1418_ == 0)
{
if (lean_obj_tag(v___y_1417_) == 1)
{
lean_object* v_val_1419_; lean_object* v___x_1420_; lean_object* v___y_1421_; uint8_t v___y_1422_; 
v_val_1419_ = lean_ctor_get(v___y_1417_, 0);
lean_inc(v_val_1419_);
lean_dec_ref_known(v___y_1417_, 1);
v___x_1420_ = l_Lean_Expr_appArg_x21(v_e_1404_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_1420_, v_a_1405_, v_a_1406_, v_a_1407_, v_a_1408_);
v___y_1421_ = _res.v0;
v___y_1422_ = _res.v1;
}
if (v___y_1422_ == 0)
{
if (lean_obj_tag(v___y_1421_) == 1)
{
lean_object* v_val_1423_; lean_object* v___x_1425_; uint8_t v_isShared_1426_; uint8_t v_isSharedCheck_1452_; 
v_val_1423_ = lean_ctor_get(v___y_1421_, 0);
v_isSharedCheck_1452_ = !lean_is_exclusive(v___y_1421_);
if (v_isSharedCheck_1452_ == 0)
{
v___x_1425_ = v___y_1421_;
v_isShared_1426_ = v_isSharedCheck_1452_;
goto v_resetjp_1424_;
}
else
{
lean_inc(v_val_1423_);
lean_dec(v___y_1421_);
v___x_1425_ = lean_box(0);
v_isShared_1426_ = v_isSharedCheck_1452_;
goto v_resetjp_1424_;
}
v_resetjp_1424_:
{
lean_object* v_n_1427_; lean_object* v_value_1428_; lean_object* v_n_1429_; lean_object* v_value_1430_; uint8_t v___x_1431_; 
v_n_1427_ = lean_ctor_get(v_val_1419_, 0);
lean_inc(v_n_1427_);
v_value_1428_ = lean_ctor_get(v_val_1419_, 1);
lean_inc(v_value_1428_);
lean_dec(v_val_1419_);
v_n_1429_ = lean_ctor_get(v_val_1423_, 0);
lean_inc(v_n_1429_);
v_value_1430_ = lean_ctor_get(v_val_1423_, 1);
lean_inc(v_value_1430_);
lean_dec(v_val_1423_);
v___x_1431_ = lean_nat_dec_eq(v_n_1427_, v_n_1429_);
lean_dec(v_n_1429_);
if (v___x_1431_ == 0)
{
lean_object* v___x_1432_; uint8_t v_tag_1433_; 
lean_dec(v_value_1430_);
lean_dec(v_value_1428_);
lean_dec(v_n_1427_);
lean_del_object(v___x_1425_);
v___x_1432_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_1433_ = 0;
struct lean_results_1 _res = {v___x_1432_, v_tag_1433_};
return _res;
}
else
{
lean_object* v___x_1434_; lean_object* v_r_1435_; lean_object* v___x_1436_; lean_object* v___x_1437_; lean_object* v___x_1438_; lean_object* v___x_1439_; lean_object* v___x_1440_; lean_object* v___x_1441_; lean_object* v___x_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; lean_object* v___x_1445_; lean_object* v___x_1446_; lean_object* v___x_1447_; lean_object* v___x_1449_; 
v___x_1434_ = l_Fin_sub(v_n_1427_, v_value_1428_, v_value_1430_);
lean_dec(v_value_1430_);
lean_dec(v_value_1428_);
v_r_1435_ = l_Lean_mkRawNatLit(v___x_1434_);
v___x_1436_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6);
v___x_1437_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9);
lean_inc(v_n_1427_);
v___x_1438_ = l_Lean_mkNatLit(v_n_1427_);
lean_inc_ref(v___x_1438_);
v___x_1439_ = l_Lean_Expr_app___override(v___x_1437_, v___x_1438_);
v___x_1440_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12);
v___x_1441_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16);
v___x_1442_ = lean_unsigned_to_nat(1u);
v___x_1443_ = lean_nat_sub(v_n_1427_, v___x_1442_);
lean_dec(v_n_1427_);
v___x_1444_ = l_Lean_mkNatLit(v___x_1443_);
v___x_1445_ = l_Lean_Expr_app___override(v___x_1441_, v___x_1444_);
lean_inc_ref(v_r_1435_);
v___x_1446_ = l_Lean_mkApp3(v___x_1440_, v___x_1438_, v___x_1445_, v_r_1435_);
v___x_1447_ = l_Lean_mkApp3(v___x_1436_, v___x_1439_, v_r_1435_, v___x_1446_);
if (v_isShared_1426_ == 0)
{
lean_ctor_set_tag(v___x_1425_, 0);
lean_ctor_set(v___x_1425_, 0, v___x_1447_);
v___x_1449_ = v___x_1425_;
goto v_reusejp_1448_;
}
else
{
lean_object* v_reuseFailAlloc_1451_; 
v_reuseFailAlloc_1451_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1451_, 0, v___x_1447_);
v___x_1449_ = v_reuseFailAlloc_1451_;
goto v_reusejp_1448_;
}
v_reusejp_1448_:
{
uint8_t v_tag_1450_; 
v_tag_1450_ = 0;
struct lean_results_1 _res = {v___x_1449_, v_tag_1450_};
return _res;
}
}
}
}
else
{
lean_object* v___x_1453_; uint8_t v_tag_1454_; 
lean_dec(v___y_1421_);
lean_dec(v_val_1419_);
v___x_1453_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_1454_ = 0;
struct lean_results_1 _res = {v___x_1453_, v_tag_1454_};
return _res;
}
}
else
{
uint8_t v_tag_1455_; 
lean_dec(v_val_1419_);
v_tag_1455_ = 1;
struct lean_results_1 _res = {v___y_1421_, v_tag_1455_};
return _res;
}
}
else
{
lean_object* v___x_1456_; uint8_t v_tag_1457_; 
lean_dec(v___y_1417_);
v___x_1456_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_1457_ = 0;
struct lean_results_1 _res = {v___x_1456_, v_tag_1457_};
return _res;
}
}
else
{
uint8_t v_tag_1458_; 
v_tag_1458_ = 1;
struct lean_results_1 _res = {v___y_1417_, v_tag_1458_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Fin_reduceSub___redArg___boxed(lean_object* v_e_1459_, lean_object* v_a_1460_, lean_object* v_a_1461_, lean_object* v_a_1462_, lean_object* v_a_1463_, lean_object* v_a_1464_){
_start:
{
lean_object* v_res_1465_; 
{
struct lean_results_1 _res = l_Fin_reduceSub___redArg(v_e_1459_, v_a_1460_, v_a_1461_, v_a_1462_, v_a_1463_);
v_res_1465_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1465_, 0, _res.v0);
}
lean_dec(v_a_1463_);
lean_dec_ref(v_a_1462_);
lean_dec(v_a_1461_);
lean_dec_ref(v_a_1460_);
lean_dec_ref(v_e_1459_);
return v_res_1465_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceSub(lean_object* v_e_1466_, lean_object* v_a_1467_, lean_object* v_a_1468_, lean_object* v_a_1469_, lean_object* v_a_1470_, lean_object* v_a_1471_, lean_object* v_a_1472_, lean_object* v_a_1473_){
_start:
{
return l_Fin_reduceSub___redArg(v_e_1466_, v_a_1470_, v_a_1471_, v_a_1472_, v_a_1473_);
}
}
LEAN_EXPORT lean_object* l_Fin_reduceSub___boxed(lean_object* v_e_1477_, lean_object* v_a_1478_, lean_object* v_a_1479_, lean_object* v_a_1480_, lean_object* v_a_1481_, lean_object* v_a_1482_, lean_object* v_a_1483_, lean_object* v_a_1484_, lean_object* v_a_1485_){
_start:
{
lean_object* v_res_1486_; 
{
struct lean_results_1 _res = l_Fin_reduceSub(v_e_1477_, v_a_1478_, v_a_1479_, v_a_1480_, v_a_1481_, v_a_1482_, v_a_1483_, v_a_1484_);
v_res_1486_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1486_, 0, _res.v0);
}
lean_dec(v_a_1484_);
lean_dec_ref(v_a_1483_);
lean_dec(v_a_1482_);
lean_dec_ref(v_a_1481_);
lean_dec(v_a_1480_);
lean_dec_ref(v_a_1479_);
lean_dec(v_a_1478_);
lean_dec_ref(v_e_1477_);
return v_res_1486_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSub_declare__61_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3249477966____hygCtx___hyg_27_(){
_start:
{
lean_object* v___x_1510_; lean_object* v___x_1511_; lean_object* v___x_1512_; 
v___x_1510_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSub_declare__61___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3249477966____hygCtx___hyg_27_));
v___x_1511_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSub_declare__61___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3249477966____hygCtx___hyg_27_));
v___x_1512_ = lean_alloc_closure((void*)(l_Fin_reduceSub___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinDSimproc(v___x_1510_, v___x_1511_, v___x_1512_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSub_declare__61_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3249477966____hygCtx___hyg_27____boxed(lean_object* v_a_1515_){
_start:
{
lean_object* v_res_1516_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSub_declare__61_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3249477966____hygCtx___hyg_27_();
v_res_1516_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1516_, 0, _res.v0);
}
return v_res_1516_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSub___regBuiltin_Fin_reduceSub_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3249477966____hygCtx___hyg_29_(void){
_start:
{
lean_object* v___x_1517_; lean_object* v___x_1518_; 
v___x_1517_ = lean_alloc_closure((void*)(l_Fin_reduceSub___boxed), 9, 0);
v___x_1518_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1518_, 0, v___x_1517_);
return v___x_1518_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSub___regBuiltin_Fin_reduceSub_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3249477966____hygCtx___hyg_29_(){
_start:
{
lean_object* v___x_1520_; uint8_t v___x_1521_; lean_object* v___x_1522_; 
v___x_1520_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSub_declare__61___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3249477966____hygCtx___hyg_27_));
v___x_1521_ = 1;
v___x_1522_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSub___regBuiltin_Fin_reduceSub_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3249477966____hygCtx___hyg_29_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSub___regBuiltin_Fin_reduceSub_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3249477966____hygCtx___hyg_29__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSub___regBuiltin_Fin_reduceSub_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3249477966____hygCtx___hyg_29_);
return l_Lean_Meta_Simp_addSimprocBuiltinAttr(v___x_1520_, v___x_1521_, v___x_1522_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSub___regBuiltin_Fin_reduceSub_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3249477966____hygCtx___hyg_29____boxed(lean_object* v_a_1525_){
_start:
{
lean_object* v_res_1526_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSub___regBuiltin_Fin_reduceSub_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3249477966____hygCtx___hyg_29_();
v_res_1526_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1526_, 0, _res.v0);
}
return v_res_1526_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSub___regBuiltin_Fin_reduceSub_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3249477966____hygCtx___hyg_31_(){
_start:
{
lean_object* v___x_1528_; uint8_t v___x_1529_; lean_object* v___x_1530_; 
v___x_1528_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSub_declare__61___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3249477966____hygCtx___hyg_27_));
v___x_1529_ = 1;
v___x_1530_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSub___regBuiltin_Fin_reduceSub_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3249477966____hygCtx___hyg_29_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSub___regBuiltin_Fin_reduceSub_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3249477966____hygCtx___hyg_29__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSub___regBuiltin_Fin_reduceSub_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3249477966____hygCtx___hyg_29_);
return l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(v___x_1528_, v___x_1529_, v___x_1530_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSub___regBuiltin_Fin_reduceSub_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3249477966____hygCtx___hyg_31____boxed(lean_object* v_a_1533_){
_start:
{
lean_object* v_res_1534_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSub___regBuiltin_Fin_reduceSub_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3249477966____hygCtx___hyg_31_();
v_res_1534_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1534_, 0, _res.v0);
}
return v_res_1534_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceDiv___redArg(lean_object* v_e_1540_, lean_object* v_a_1541_, lean_object* v_a_1542_, lean_object* v_a_1543_, lean_object* v_a_1544_){
_start:
{
lean_object* v___x_1546_; lean_object* v___x_1547_; uint8_t v___x_1548_; 
v___x_1546_ = ((lean_object*)(l_Fin_reduceDiv___redArg___closed__2));
v___x_1547_ = lean_unsigned_to_nat(6u);
v___x_1548_ = l_Lean_Expr_isAppOfArity(v_e_1540_, v___x_1546_, v___x_1547_);
if (v___x_1548_ == 0)
{
lean_object* v___x_1549_; uint8_t v_tag_1550_; 
v___x_1549_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_1550_ = 0;
struct lean_results_1 _res = {v___x_1549_, v_tag_1550_};
return _res;
}
else
{
lean_object* v___x_1551_; lean_object* v___x_1552_; lean_object* v___y_1553_; uint8_t v___y_1554_; 
v___x_1551_ = l_Lean_Expr_appFn_x21(v_e_1540_);
v___x_1552_ = l_Lean_Expr_appArg_x21(v___x_1551_);
lean_dec_ref(v___x_1551_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_1552_, v_a_1541_, v_a_1542_, v_a_1543_, v_a_1544_);
v___y_1553_ = _res.v0;
v___y_1554_ = _res.v1;
}
if (v___y_1554_ == 0)
{
if (lean_obj_tag(v___y_1553_) == 1)
{
lean_object* v_val_1555_; lean_object* v___x_1556_; lean_object* v___y_1557_; uint8_t v___y_1558_; 
v_val_1555_ = lean_ctor_get(v___y_1553_, 0);
lean_inc(v_val_1555_);
lean_dec_ref_known(v___y_1553_, 1);
v___x_1556_ = l_Lean_Expr_appArg_x21(v_e_1540_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_1556_, v_a_1541_, v_a_1542_, v_a_1543_, v_a_1544_);
v___y_1557_ = _res.v0;
v___y_1558_ = _res.v1;
}
if (v___y_1558_ == 0)
{
if (lean_obj_tag(v___y_1557_) == 1)
{
lean_object* v_val_1559_; lean_object* v___x_1561_; uint8_t v_isShared_1562_; uint8_t v_isSharedCheck_1588_; 
v_val_1559_ = lean_ctor_get(v___y_1557_, 0);
v_isSharedCheck_1588_ = !lean_is_exclusive(v___y_1557_);
if (v_isSharedCheck_1588_ == 0)
{
v___x_1561_ = v___y_1557_;
v_isShared_1562_ = v_isSharedCheck_1588_;
goto v_resetjp_1560_;
}
else
{
lean_inc(v_val_1559_);
lean_dec(v___y_1557_);
v___x_1561_ = lean_box(0);
v_isShared_1562_ = v_isSharedCheck_1588_;
goto v_resetjp_1560_;
}
v_resetjp_1560_:
{
lean_object* v_n_1563_; lean_object* v_value_1564_; lean_object* v_n_1565_; lean_object* v_value_1566_; uint8_t v___x_1567_; 
v_n_1563_ = lean_ctor_get(v_val_1555_, 0);
lean_inc(v_n_1563_);
v_value_1564_ = lean_ctor_get(v_val_1555_, 1);
lean_inc(v_value_1564_);
lean_dec(v_val_1555_);
v_n_1565_ = lean_ctor_get(v_val_1559_, 0);
lean_inc(v_n_1565_);
v_value_1566_ = lean_ctor_get(v_val_1559_, 1);
lean_inc(v_value_1566_);
lean_dec(v_val_1559_);
v___x_1567_ = lean_nat_dec_eq(v_n_1563_, v_n_1565_);
lean_dec(v_n_1565_);
if (v___x_1567_ == 0)
{
lean_object* v___x_1568_; uint8_t v_tag_1569_; 
lean_dec(v_value_1566_);
lean_dec(v_value_1564_);
lean_dec(v_n_1563_);
lean_del_object(v___x_1561_);
v___x_1568_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_1569_ = 0;
struct lean_results_1 _res = {v___x_1568_, v_tag_1569_};
return _res;
}
else
{
lean_object* v___x_1570_; lean_object* v_r_1571_; lean_object* v___x_1572_; lean_object* v___x_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; lean_object* v___x_1576_; lean_object* v___x_1577_; lean_object* v___x_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; lean_object* v___x_1581_; lean_object* v___x_1582_; lean_object* v___x_1583_; lean_object* v___x_1585_; 
v___x_1570_ = lean_nat_div(v_value_1564_, v_value_1566_);
lean_dec(v_value_1566_);
lean_dec(v_value_1564_);
v_r_1571_ = l_Lean_mkRawNatLit(v___x_1570_);
v___x_1572_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6);
v___x_1573_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9);
lean_inc(v_n_1563_);
v___x_1574_ = l_Lean_mkNatLit(v_n_1563_);
lean_inc_ref(v___x_1574_);
v___x_1575_ = l_Lean_Expr_app___override(v___x_1573_, v___x_1574_);
v___x_1576_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12);
v___x_1577_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16);
v___x_1578_ = lean_unsigned_to_nat(1u);
v___x_1579_ = lean_nat_sub(v_n_1563_, v___x_1578_);
lean_dec(v_n_1563_);
v___x_1580_ = l_Lean_mkNatLit(v___x_1579_);
v___x_1581_ = l_Lean_Expr_app___override(v___x_1577_, v___x_1580_);
lean_inc_ref(v_r_1571_);
v___x_1582_ = l_Lean_mkApp3(v___x_1576_, v___x_1574_, v___x_1581_, v_r_1571_);
v___x_1583_ = l_Lean_mkApp3(v___x_1572_, v___x_1575_, v_r_1571_, v___x_1582_);
if (v_isShared_1562_ == 0)
{
lean_ctor_set_tag(v___x_1561_, 0);
lean_ctor_set(v___x_1561_, 0, v___x_1583_);
v___x_1585_ = v___x_1561_;
goto v_reusejp_1584_;
}
else
{
lean_object* v_reuseFailAlloc_1587_; 
v_reuseFailAlloc_1587_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1587_, 0, v___x_1583_);
v___x_1585_ = v_reuseFailAlloc_1587_;
goto v_reusejp_1584_;
}
v_reusejp_1584_:
{
uint8_t v_tag_1586_; 
v_tag_1586_ = 0;
struct lean_results_1 _res = {v___x_1585_, v_tag_1586_};
return _res;
}
}
}
}
else
{
lean_object* v___x_1589_; uint8_t v_tag_1590_; 
lean_dec(v___y_1557_);
lean_dec(v_val_1555_);
v___x_1589_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_1590_ = 0;
struct lean_results_1 _res = {v___x_1589_, v_tag_1590_};
return _res;
}
}
else
{
uint8_t v_tag_1591_; 
lean_dec(v_val_1555_);
v_tag_1591_ = 1;
struct lean_results_1 _res = {v___y_1557_, v_tag_1591_};
return _res;
}
}
else
{
lean_object* v___x_1592_; uint8_t v_tag_1593_; 
lean_dec(v___y_1553_);
v___x_1592_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_1593_ = 0;
struct lean_results_1 _res = {v___x_1592_, v_tag_1593_};
return _res;
}
}
else
{
uint8_t v_tag_1594_; 
v_tag_1594_ = 1;
struct lean_results_1 _res = {v___y_1553_, v_tag_1594_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Fin_reduceDiv___redArg___boxed(lean_object* v_e_1595_, lean_object* v_a_1596_, lean_object* v_a_1597_, lean_object* v_a_1598_, lean_object* v_a_1599_, lean_object* v_a_1600_){
_start:
{
lean_object* v_res_1601_; 
{
struct lean_results_1 _res = l_Fin_reduceDiv___redArg(v_e_1595_, v_a_1596_, v_a_1597_, v_a_1598_, v_a_1599_);
v_res_1601_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1601_, 0, _res.v0);
}
lean_dec(v_a_1599_);
lean_dec_ref(v_a_1598_);
lean_dec(v_a_1597_);
lean_dec_ref(v_a_1596_);
lean_dec_ref(v_e_1595_);
return v_res_1601_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceDiv(lean_object* v_e_1602_, lean_object* v_a_1603_, lean_object* v_a_1604_, lean_object* v_a_1605_, lean_object* v_a_1606_, lean_object* v_a_1607_, lean_object* v_a_1608_, lean_object* v_a_1609_){
_start:
{
return l_Fin_reduceDiv___redArg(v_e_1602_, v_a_1606_, v_a_1607_, v_a_1608_, v_a_1609_);
}
}
LEAN_EXPORT lean_object* l_Fin_reduceDiv___boxed(lean_object* v_e_1613_, lean_object* v_a_1614_, lean_object* v_a_1615_, lean_object* v_a_1616_, lean_object* v_a_1617_, lean_object* v_a_1618_, lean_object* v_a_1619_, lean_object* v_a_1620_, lean_object* v_a_1621_){
_start:
{
lean_object* v_res_1622_; 
{
struct lean_results_1 _res = l_Fin_reduceDiv(v_e_1613_, v_a_1614_, v_a_1615_, v_a_1616_, v_a_1617_, v_a_1618_, v_a_1619_, v_a_1620_);
v_res_1622_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1622_, 0, _res.v0);
}
lean_dec(v_a_1620_);
lean_dec_ref(v_a_1619_);
lean_dec(v_a_1618_);
lean_dec_ref(v_a_1617_);
lean_dec(v_a_1616_);
lean_dec_ref(v_a_1615_);
lean_dec(v_a_1614_);
lean_dec_ref(v_e_1613_);
return v_res_1622_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceDiv_declare__66_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3177220161____hygCtx___hyg_27_(){
_start:
{
lean_object* v___x_1646_; lean_object* v___x_1647_; lean_object* v___x_1648_; 
v___x_1646_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceDiv_declare__66___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3177220161____hygCtx___hyg_27_));
v___x_1647_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceDiv_declare__66___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3177220161____hygCtx___hyg_27_));
v___x_1648_ = lean_alloc_closure((void*)(l_Fin_reduceDiv___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinDSimproc(v___x_1646_, v___x_1647_, v___x_1648_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceDiv_declare__66_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3177220161____hygCtx___hyg_27____boxed(lean_object* v_a_1651_){
_start:
{
lean_object* v_res_1652_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceDiv_declare__66_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3177220161____hygCtx___hyg_27_();
v_res_1652_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1652_, 0, _res.v0);
}
return v_res_1652_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceDiv___regBuiltin_Fin_reduceDiv_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3177220161____hygCtx___hyg_29_(void){
_start:
{
lean_object* v___x_1653_; lean_object* v___x_1654_; 
v___x_1653_ = lean_alloc_closure((void*)(l_Fin_reduceDiv___boxed), 9, 0);
v___x_1654_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1654_, 0, v___x_1653_);
return v___x_1654_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceDiv___regBuiltin_Fin_reduceDiv_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3177220161____hygCtx___hyg_29_(){
_start:
{
lean_object* v___x_1656_; uint8_t v___x_1657_; lean_object* v___x_1658_; 
v___x_1656_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceDiv_declare__66___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3177220161____hygCtx___hyg_27_));
v___x_1657_ = 1;
v___x_1658_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceDiv___regBuiltin_Fin_reduceDiv_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3177220161____hygCtx___hyg_29_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceDiv___regBuiltin_Fin_reduceDiv_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3177220161____hygCtx___hyg_29__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceDiv___regBuiltin_Fin_reduceDiv_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3177220161____hygCtx___hyg_29_);
return l_Lean_Meta_Simp_addSimprocBuiltinAttr(v___x_1656_, v___x_1657_, v___x_1658_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceDiv___regBuiltin_Fin_reduceDiv_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3177220161____hygCtx___hyg_29____boxed(lean_object* v_a_1661_){
_start:
{
lean_object* v_res_1662_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceDiv___regBuiltin_Fin_reduceDiv_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3177220161____hygCtx___hyg_29_();
v_res_1662_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1662_, 0, _res.v0);
}
return v_res_1662_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceDiv___regBuiltin_Fin_reduceDiv_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3177220161____hygCtx___hyg_31_(){
_start:
{
lean_object* v___x_1664_; uint8_t v___x_1665_; lean_object* v___x_1666_; 
v___x_1664_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceDiv_declare__66___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3177220161____hygCtx___hyg_27_));
v___x_1665_ = 1;
v___x_1666_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceDiv___regBuiltin_Fin_reduceDiv_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3177220161____hygCtx___hyg_29_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceDiv___regBuiltin_Fin_reduceDiv_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3177220161____hygCtx___hyg_29__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceDiv___regBuiltin_Fin_reduceDiv_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3177220161____hygCtx___hyg_29_);
return l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(v___x_1664_, v___x_1665_, v___x_1666_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceDiv___regBuiltin_Fin_reduceDiv_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3177220161____hygCtx___hyg_31____boxed(lean_object* v_a_1669_){
_start:
{
lean_object* v_res_1670_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceDiv___regBuiltin_Fin_reduceDiv_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3177220161____hygCtx___hyg_31_();
v_res_1670_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1670_, 0, _res.v0);
}
return v_res_1670_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceMod___redArg(lean_object* v_e_1676_, lean_object* v_a_1677_, lean_object* v_a_1678_, lean_object* v_a_1679_, lean_object* v_a_1680_){
_start:
{
lean_object* v___x_1682_; lean_object* v___x_1683_; uint8_t v___x_1684_; 
v___x_1682_ = ((lean_object*)(l_Fin_reduceMod___redArg___closed__2));
v___x_1683_ = lean_unsigned_to_nat(6u);
v___x_1684_ = l_Lean_Expr_isAppOfArity(v_e_1676_, v___x_1682_, v___x_1683_);
if (v___x_1684_ == 0)
{
lean_object* v___x_1685_; uint8_t v_tag_1686_; 
v___x_1685_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_1686_ = 0;
struct lean_results_1 _res = {v___x_1685_, v_tag_1686_};
return _res;
}
else
{
lean_object* v___x_1687_; lean_object* v___x_1688_; lean_object* v___y_1689_; uint8_t v___y_1690_; 
v___x_1687_ = l_Lean_Expr_appFn_x21(v_e_1676_);
v___x_1688_ = l_Lean_Expr_appArg_x21(v___x_1687_);
lean_dec_ref(v___x_1687_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_1688_, v_a_1677_, v_a_1678_, v_a_1679_, v_a_1680_);
v___y_1689_ = _res.v0;
v___y_1690_ = _res.v1;
}
if (v___y_1690_ == 0)
{
if (lean_obj_tag(v___y_1689_) == 1)
{
lean_object* v_val_1691_; lean_object* v___x_1692_; lean_object* v___y_1693_; uint8_t v___y_1694_; 
v_val_1691_ = lean_ctor_get(v___y_1689_, 0);
lean_inc(v_val_1691_);
lean_dec_ref_known(v___y_1689_, 1);
v___x_1692_ = l_Lean_Expr_appArg_x21(v_e_1676_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_1692_, v_a_1677_, v_a_1678_, v_a_1679_, v_a_1680_);
v___y_1693_ = _res.v0;
v___y_1694_ = _res.v1;
}
if (v___y_1694_ == 0)
{
if (lean_obj_tag(v___y_1693_) == 1)
{
lean_object* v_val_1695_; lean_object* v___x_1697_; uint8_t v_isShared_1698_; uint8_t v_isSharedCheck_1724_; 
v_val_1695_ = lean_ctor_get(v___y_1693_, 0);
v_isSharedCheck_1724_ = !lean_is_exclusive(v___y_1693_);
if (v_isSharedCheck_1724_ == 0)
{
v___x_1697_ = v___y_1693_;
v_isShared_1698_ = v_isSharedCheck_1724_;
goto v_resetjp_1696_;
}
else
{
lean_inc(v_val_1695_);
lean_dec(v___y_1693_);
v___x_1697_ = lean_box(0);
v_isShared_1698_ = v_isSharedCheck_1724_;
goto v_resetjp_1696_;
}
v_resetjp_1696_:
{
lean_object* v_n_1699_; lean_object* v_value_1700_; lean_object* v_n_1701_; lean_object* v_value_1702_; uint8_t v___x_1703_; 
v_n_1699_ = lean_ctor_get(v_val_1691_, 0);
lean_inc(v_n_1699_);
v_value_1700_ = lean_ctor_get(v_val_1691_, 1);
lean_inc(v_value_1700_);
lean_dec(v_val_1691_);
v_n_1701_ = lean_ctor_get(v_val_1695_, 0);
lean_inc(v_n_1701_);
v_value_1702_ = lean_ctor_get(v_val_1695_, 1);
lean_inc(v_value_1702_);
lean_dec(v_val_1695_);
v___x_1703_ = lean_nat_dec_eq(v_n_1699_, v_n_1701_);
lean_dec(v_n_1701_);
if (v___x_1703_ == 0)
{
lean_object* v___x_1704_; uint8_t v_tag_1705_; 
lean_dec(v_value_1702_);
lean_dec(v_value_1700_);
lean_dec(v_n_1699_);
lean_del_object(v___x_1697_);
v___x_1704_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_1705_ = 0;
struct lean_results_1 _res = {v___x_1704_, v_tag_1705_};
return _res;
}
else
{
lean_object* v___x_1706_; lean_object* v_r_1707_; lean_object* v___x_1708_; lean_object* v___x_1709_; lean_object* v___x_1710_; lean_object* v___x_1711_; lean_object* v___x_1712_; lean_object* v___x_1713_; lean_object* v___x_1714_; lean_object* v___x_1715_; lean_object* v___x_1716_; lean_object* v___x_1717_; lean_object* v___x_1718_; lean_object* v___x_1719_; lean_object* v___x_1721_; 
v___x_1706_ = lean_nat_mod(v_value_1700_, v_value_1702_);
lean_dec(v_value_1702_);
lean_dec(v_value_1700_);
v_r_1707_ = l_Lean_mkRawNatLit(v___x_1706_);
v___x_1708_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6);
v___x_1709_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9);
lean_inc(v_n_1699_);
v___x_1710_ = l_Lean_mkNatLit(v_n_1699_);
lean_inc_ref(v___x_1710_);
v___x_1711_ = l_Lean_Expr_app___override(v___x_1709_, v___x_1710_);
v___x_1712_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12);
v___x_1713_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16);
v___x_1714_ = lean_unsigned_to_nat(1u);
v___x_1715_ = lean_nat_sub(v_n_1699_, v___x_1714_);
lean_dec(v_n_1699_);
v___x_1716_ = l_Lean_mkNatLit(v___x_1715_);
v___x_1717_ = l_Lean_Expr_app___override(v___x_1713_, v___x_1716_);
lean_inc_ref(v_r_1707_);
v___x_1718_ = l_Lean_mkApp3(v___x_1712_, v___x_1710_, v___x_1717_, v_r_1707_);
v___x_1719_ = l_Lean_mkApp3(v___x_1708_, v___x_1711_, v_r_1707_, v___x_1718_);
if (v_isShared_1698_ == 0)
{
lean_ctor_set_tag(v___x_1697_, 0);
lean_ctor_set(v___x_1697_, 0, v___x_1719_);
v___x_1721_ = v___x_1697_;
goto v_reusejp_1720_;
}
else
{
lean_object* v_reuseFailAlloc_1723_; 
v_reuseFailAlloc_1723_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1723_, 0, v___x_1719_);
v___x_1721_ = v_reuseFailAlloc_1723_;
goto v_reusejp_1720_;
}
v_reusejp_1720_:
{
uint8_t v_tag_1722_; 
v_tag_1722_ = 0;
struct lean_results_1 _res = {v___x_1721_, v_tag_1722_};
return _res;
}
}
}
}
else
{
lean_object* v___x_1725_; uint8_t v_tag_1726_; 
lean_dec(v___y_1693_);
lean_dec(v_val_1691_);
v___x_1725_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_1726_ = 0;
struct lean_results_1 _res = {v___x_1725_, v_tag_1726_};
return _res;
}
}
else
{
uint8_t v_tag_1727_; 
lean_dec(v_val_1691_);
v_tag_1727_ = 1;
struct lean_results_1 _res = {v___y_1693_, v_tag_1727_};
return _res;
}
}
else
{
lean_object* v___x_1728_; uint8_t v_tag_1729_; 
lean_dec(v___y_1689_);
v___x_1728_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_1729_ = 0;
struct lean_results_1 _res = {v___x_1728_, v_tag_1729_};
return _res;
}
}
else
{
uint8_t v_tag_1730_; 
v_tag_1730_ = 1;
struct lean_results_1 _res = {v___y_1689_, v_tag_1730_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Fin_reduceMod___redArg___boxed(lean_object* v_e_1731_, lean_object* v_a_1732_, lean_object* v_a_1733_, lean_object* v_a_1734_, lean_object* v_a_1735_, lean_object* v_a_1736_){
_start:
{
lean_object* v_res_1737_; 
{
struct lean_results_1 _res = l_Fin_reduceMod___redArg(v_e_1731_, v_a_1732_, v_a_1733_, v_a_1734_, v_a_1735_);
v_res_1737_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1737_, 0, _res.v0);
}
lean_dec(v_a_1735_);
lean_dec_ref(v_a_1734_);
lean_dec(v_a_1733_);
lean_dec_ref(v_a_1732_);
lean_dec_ref(v_e_1731_);
return v_res_1737_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceMod(lean_object* v_e_1738_, lean_object* v_a_1739_, lean_object* v_a_1740_, lean_object* v_a_1741_, lean_object* v_a_1742_, lean_object* v_a_1743_, lean_object* v_a_1744_, lean_object* v_a_1745_){
_start:
{
return l_Fin_reduceMod___redArg(v_e_1738_, v_a_1742_, v_a_1743_, v_a_1744_, v_a_1745_);
}
}
LEAN_EXPORT lean_object* l_Fin_reduceMod___boxed(lean_object* v_e_1749_, lean_object* v_a_1750_, lean_object* v_a_1751_, lean_object* v_a_1752_, lean_object* v_a_1753_, lean_object* v_a_1754_, lean_object* v_a_1755_, lean_object* v_a_1756_, lean_object* v_a_1757_){
_start:
{
lean_object* v_res_1758_; 
{
struct lean_results_1 _res = l_Fin_reduceMod(v_e_1749_, v_a_1750_, v_a_1751_, v_a_1752_, v_a_1753_, v_a_1754_, v_a_1755_, v_a_1756_);
v_res_1758_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1758_, 0, _res.v0);
}
lean_dec(v_a_1756_);
lean_dec_ref(v_a_1755_);
lean_dec(v_a_1754_);
lean_dec_ref(v_a_1753_);
lean_dec(v_a_1752_);
lean_dec_ref(v_a_1751_);
lean_dec(v_a_1750_);
lean_dec_ref(v_e_1749_);
return v_res_1758_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMod_declare__71_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1376000905____hygCtx___hyg_27_(){
_start:
{
lean_object* v___x_1782_; lean_object* v___x_1783_; lean_object* v___x_1784_; 
v___x_1782_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMod_declare__71___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1376000905____hygCtx___hyg_27_));
v___x_1783_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMod_declare__71___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1376000905____hygCtx___hyg_27_));
v___x_1784_ = lean_alloc_closure((void*)(l_Fin_reduceMod___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinDSimproc(v___x_1782_, v___x_1783_, v___x_1784_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMod_declare__71_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1376000905____hygCtx___hyg_27____boxed(lean_object* v_a_1787_){
_start:
{
lean_object* v_res_1788_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMod_declare__71_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1376000905____hygCtx___hyg_27_();
v_res_1788_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1788_, 0, _res.v0);
}
return v_res_1788_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceMod___regBuiltin_Fin_reduceMod_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1376000905____hygCtx___hyg_29_(void){
_start:
{
lean_object* v___x_1789_; lean_object* v___x_1790_; 
v___x_1789_ = lean_alloc_closure((void*)(l_Fin_reduceMod___boxed), 9, 0);
v___x_1790_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1790_, 0, v___x_1789_);
return v___x_1790_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceMod___regBuiltin_Fin_reduceMod_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1376000905____hygCtx___hyg_29_(){
_start:
{
lean_object* v___x_1792_; uint8_t v___x_1793_; lean_object* v___x_1794_; 
v___x_1792_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMod_declare__71___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1376000905____hygCtx___hyg_27_));
v___x_1793_ = 1;
v___x_1794_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceMod___regBuiltin_Fin_reduceMod_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1376000905____hygCtx___hyg_29_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceMod___regBuiltin_Fin_reduceMod_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1376000905____hygCtx___hyg_29__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceMod___regBuiltin_Fin_reduceMod_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1376000905____hygCtx___hyg_29_);
return l_Lean_Meta_Simp_addSimprocBuiltinAttr(v___x_1792_, v___x_1793_, v___x_1794_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceMod___regBuiltin_Fin_reduceMod_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1376000905____hygCtx___hyg_29____boxed(lean_object* v_a_1797_){
_start:
{
lean_object* v_res_1798_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceMod___regBuiltin_Fin_reduceMod_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1376000905____hygCtx___hyg_29_();
v_res_1798_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1798_, 0, _res.v0);
}
return v_res_1798_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceMod___regBuiltin_Fin_reduceMod_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1376000905____hygCtx___hyg_31_(){
_start:
{
lean_object* v___x_1800_; uint8_t v___x_1801_; lean_object* v___x_1802_; 
v___x_1800_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMod_declare__71___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1376000905____hygCtx___hyg_27_));
v___x_1801_ = 1;
v___x_1802_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceMod___regBuiltin_Fin_reduceMod_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1376000905____hygCtx___hyg_29_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceMod___regBuiltin_Fin_reduceMod_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1376000905____hygCtx___hyg_29__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceMod___regBuiltin_Fin_reduceMod_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1376000905____hygCtx___hyg_29_);
return l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(v___x_1800_, v___x_1801_, v___x_1802_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceMod___regBuiltin_Fin_reduceMod_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1376000905____hygCtx___hyg_31____boxed(lean_object* v_a_1805_){
_start:
{
lean_object* v_res_1806_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceMod___regBuiltin_Fin_reduceMod_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1376000905____hygCtx___hyg_31_();
v_res_1806_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1806_, 0, _res.v0);
}
return v_res_1806_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reducePow___redArg(lean_object* v_e_1812_, lean_object* v_a_1813_, lean_object* v_a_1814_, lean_object* v_a_1815_, lean_object* v_a_1816_){
_start:
{
lean_object* v___x_1821_; uint8_t v___x_1822_; 
v___x_1821_ = l_Lean_Expr_cleanupAnnotations(v_e_1812_);
v___x_1822_ = l_Lean_Expr_isApp(v___x_1821_);
if (v___x_1822_ == 0)
{
lean_dec_ref(v___x_1821_);
goto v___jp_1818_;
}
else
{
lean_object* v___x_1823_; uint8_t v___x_1824_; 
v___x_1823_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1821_);
v___x_1824_ = l_Lean_Expr_isApp(v___x_1823_);
if (v___x_1824_ == 0)
{
lean_dec_ref(v___x_1823_);
lean_dec_ref(v___x_1821_);
goto v___jp_1818_;
}
else
{
lean_object* v___x_1825_; uint8_t v___x_1826_; 
v___x_1825_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1823_);
v___x_1826_ = l_Lean_Expr_isApp(v___x_1825_);
if (v___x_1826_ == 0)
{
lean_dec_ref(v___x_1825_);
lean_dec_ref(v___x_1823_);
lean_dec_ref(v___x_1821_);
goto v___jp_1818_;
}
else
{
lean_object* v___x_1827_; uint8_t v___x_1828_; 
v___x_1827_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1825_);
lean_dec_ref(v___x_1825_);
v___x_1828_ = l_Lean_Expr_isApp(v___x_1827_);
if (v___x_1828_ == 0)
{
lean_dec_ref(v___x_1827_);
lean_dec_ref(v___x_1823_);
lean_dec_ref(v___x_1821_);
goto v___jp_1818_;
}
else
{
lean_object* v___x_1829_; uint8_t v___x_1830_; 
v___x_1829_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1827_);
lean_dec_ref(v___x_1827_);
v___x_1830_ = l_Lean_Expr_isApp(v___x_1829_);
if (v___x_1830_ == 0)
{
lean_dec_ref(v___x_1829_);
lean_dec_ref(v___x_1823_);
lean_dec_ref(v___x_1821_);
goto v___jp_1818_;
}
else
{
lean_object* v___x_1831_; uint8_t v___x_1832_; 
v___x_1831_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1829_);
lean_dec_ref(v___x_1829_);
v___x_1832_ = l_Lean_Expr_isApp(v___x_1831_);
if (v___x_1832_ == 0)
{
lean_dec_ref(v___x_1831_);
lean_dec_ref(v___x_1823_);
lean_dec_ref(v___x_1821_);
goto v___jp_1818_;
}
else
{
lean_object* v___x_1833_; lean_object* v___x_1834_; uint8_t v___x_1835_; 
v___x_1833_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1831_);
lean_dec_ref(v___x_1831_);
v___x_1834_ = ((lean_object*)(l_Fin_reducePow___redArg___closed__2));
v___x_1835_ = l_Lean_Expr_isConstOf(v___x_1833_, v___x_1834_);
lean_dec_ref(v___x_1833_);
if (v___x_1835_ == 0)
{
lean_dec_ref(v___x_1823_);
lean_dec_ref(v___x_1821_);
goto v___jp_1818_;
}
else
{
lean_object* v_arg_1836_; lean_object* v_arg_1837_; lean_object* v___y_1838_; uint8_t v___y_1839_; 
v_arg_1836_ = lean_ctor_get(v___x_1821_, 1);
lean_inc_ref(v_arg_1836_);
lean_dec_ref(v___x_1821_);
v_arg_1837_ = lean_ctor_get(v___x_1823_, 1);
lean_inc_ref(v_arg_1837_);
lean_dec_ref(v___x_1823_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v_arg_1837_, v_a_1813_, v_a_1814_, v_a_1815_, v_a_1816_);
v___y_1838_ = _res.v0;
v___y_1839_ = _res.v1;
}
if (v___y_1839_ == 0)
{
if (lean_obj_tag(v___y_1838_) == 1)
{
lean_object* v_val_1840_; lean_object* v___y_1841_; uint8_t v___y_1842_; 
v_val_1840_ = lean_ctor_get(v___y_1838_, 0);
lean_inc(v_val_1840_);
lean_dec_ref_known(v___y_1838_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v_arg_1836_, v_a_1813_, v_a_1814_, v_a_1815_, v_a_1816_);
v___y_1841_ = _res.v0;
v___y_1842_ = _res.v1;
}
lean_dec_ref(v_arg_1836_);
if (v___y_1842_ == 0)
{
if (lean_obj_tag(v___y_1841_) == 1)
{
lean_object* v_val_1843_; lean_object* v___x_1845_; uint8_t v_isShared_1846_; uint8_t v_isSharedCheck_1867_; 
v_val_1843_ = lean_ctor_get(v___y_1841_, 0);
v_isSharedCheck_1867_ = !lean_is_exclusive(v___y_1841_);
if (v_isSharedCheck_1867_ == 0)
{
v___x_1845_ = v___y_1841_;
v_isShared_1846_ = v_isSharedCheck_1867_;
goto v_resetjp_1844_;
}
else
{
lean_inc(v_val_1843_);
lean_dec(v___y_1841_);
v___x_1845_ = lean_box(0);
v_isShared_1846_ = v_isSharedCheck_1867_;
goto v_resetjp_1844_;
}
v_resetjp_1844_:
{
lean_object* v_n_1847_; lean_object* v_value_1848_; lean_object* v___x_1849_; lean_object* v_r_1850_; lean_object* v___x_1851_; lean_object* v___x_1852_; lean_object* v___x_1853_; lean_object* v___x_1854_; lean_object* v___x_1855_; lean_object* v___x_1856_; lean_object* v___x_1857_; lean_object* v___x_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; lean_object* v___x_1861_; lean_object* v___x_1862_; lean_object* v___x_1864_; 
v_n_1847_ = lean_ctor_get(v_val_1840_, 0);
lean_inc_n(v_n_1847_, 2);
v_value_1848_ = lean_ctor_get(v_val_1840_, 1);
lean_inc(v_value_1848_);
lean_dec(v_val_1840_);
v___x_1849_ = lean_nat_powmod(v_value_1848_, v_val_1843_, v_n_1847_);
lean_dec(v_val_1843_);
lean_dec(v_value_1848_);
v_r_1850_ = l_Lean_mkRawNatLit(v___x_1849_);
v___x_1851_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6);
v___x_1852_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9);
v___x_1853_ = l_Lean_mkNatLit(v_n_1847_);
lean_inc_ref(v___x_1853_);
v___x_1854_ = l_Lean_Expr_app___override(v___x_1852_, v___x_1853_);
v___x_1855_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12);
v___x_1856_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16);
v___x_1857_ = lean_unsigned_to_nat(1u);
v___x_1858_ = lean_nat_sub(v_n_1847_, v___x_1857_);
lean_dec(v_n_1847_);
v___x_1859_ = l_Lean_mkNatLit(v___x_1858_);
v___x_1860_ = l_Lean_Expr_app___override(v___x_1856_, v___x_1859_);
lean_inc_ref(v_r_1850_);
v___x_1861_ = l_Lean_mkApp3(v___x_1855_, v___x_1853_, v___x_1860_, v_r_1850_);
v___x_1862_ = l_Lean_mkApp3(v___x_1851_, v___x_1854_, v_r_1850_, v___x_1861_);
if (v_isShared_1846_ == 0)
{
lean_ctor_set_tag(v___x_1845_, 0);
lean_ctor_set(v___x_1845_, 0, v___x_1862_);
v___x_1864_ = v___x_1845_;
goto v_reusejp_1863_;
}
else
{
lean_object* v_reuseFailAlloc_1866_; 
v_reuseFailAlloc_1866_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1866_, 0, v___x_1862_);
v___x_1864_ = v_reuseFailAlloc_1866_;
goto v_reusejp_1863_;
}
v_reusejp_1863_:
{
uint8_t v_tag_1865_; 
v_tag_1865_ = 0;
struct lean_results_1 _res = {v___x_1864_, v_tag_1865_};
return _res;
}
}
}
else
{
lean_object* v___x_1868_; uint8_t v_tag_1869_; 
lean_dec(v___y_1841_);
lean_dec(v_val_1840_);
v___x_1868_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_1869_ = 0;
struct lean_results_1 _res = {v___x_1868_, v_tag_1869_};
return _res;
}
}
else
{
uint8_t v_tag_1870_; 
lean_dec(v_val_1840_);
v_tag_1870_ = 1;
struct lean_results_1 _res = {v___y_1841_, v_tag_1870_};
return _res;
}
}
else
{
lean_object* v___x_1871_; uint8_t v_tag_1872_; 
lean_dec(v___y_1838_);
lean_dec_ref(v_arg_1836_);
v___x_1871_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_1872_ = 0;
struct lean_results_1 _res = {v___x_1871_, v_tag_1872_};
return _res;
}
}
else
{
uint8_t v_tag_1873_; 
lean_dec_ref(v_arg_1836_);
v_tag_1873_ = 1;
struct lean_results_1 _res = {v___y_1838_, v_tag_1873_};
return _res;
}
}
}
}
}
}
}
}
v___jp_1818_:
{
lean_object* v___x_1819_; uint8_t v_tag_1820_; 
v___x_1819_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_1820_ = 0;
struct lean_results_1 _res = {v___x_1819_, v_tag_1820_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Fin_reducePow___redArg___boxed(lean_object* v_e_1874_, lean_object* v_a_1875_, lean_object* v_a_1876_, lean_object* v_a_1877_, lean_object* v_a_1878_, lean_object* v_a_1879_){
_start:
{
lean_object* v_res_1880_; 
{
struct lean_results_1 _res = l_Fin_reducePow___redArg(v_e_1874_, v_a_1875_, v_a_1876_, v_a_1877_, v_a_1878_);
v_res_1880_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1880_, 0, _res.v0);
}
lean_dec(v_a_1878_);
lean_dec_ref(v_a_1877_);
lean_dec(v_a_1876_);
lean_dec_ref(v_a_1875_);
lean_dec_ref(v_e_1874_);
return v_res_1880_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reducePow(lean_object* v_e_1881_, lean_object* v_a_1882_, lean_object* v_a_1883_, lean_object* v_a_1884_, lean_object* v_a_1885_, lean_object* v_a_1886_, lean_object* v_a_1887_, lean_object* v_a_1888_){
_start:
{
return l_Fin_reducePow___redArg(v_e_1881_, v_a_1885_, v_a_1886_, v_a_1887_, v_a_1888_);
}
}
LEAN_EXPORT lean_object* l_Fin_reducePow___boxed(lean_object* v_e_1892_, lean_object* v_a_1893_, lean_object* v_a_1894_, lean_object* v_a_1895_, lean_object* v_a_1896_, lean_object* v_a_1897_, lean_object* v_a_1898_, lean_object* v_a_1899_, lean_object* v_a_1900_){
_start:
{
lean_object* v_res_1901_; 
{
struct lean_results_1 _res = l_Fin_reducePow(v_e_1892_, v_a_1893_, v_a_1894_, v_a_1895_, v_a_1896_, v_a_1897_, v_a_1898_, v_a_1899_);
v_res_1901_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1901_, 0, _res.v0);
}
lean_dec(v_a_1899_);
lean_dec_ref(v_a_1898_);
lean_dec(v_a_1897_);
lean_dec_ref(v_a_1896_);
lean_dec(v_a_1895_);
lean_dec_ref(v_a_1894_);
lean_dec(v_a_1893_);
lean_dec_ref(v_e_1892_);
return v_res_1901_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePow_declare__76_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_111440985____hygCtx___hyg_27_(){
_start:
{
lean_object* v___x_1924_; lean_object* v___x_1925_; lean_object* v___x_1926_; 
v___x_1924_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePow_declare__76___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_111440985____hygCtx___hyg_27_));
v___x_1925_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePow_declare__76___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_111440985____hygCtx___hyg_27_));
v___x_1926_ = lean_alloc_closure((void*)(l_Fin_reducePow___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinDSimproc(v___x_1924_, v___x_1925_, v___x_1926_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePow_declare__76_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_111440985____hygCtx___hyg_27____boxed(lean_object* v_a_1929_){
_start:
{
lean_object* v_res_1930_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePow_declare__76_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_111440985____hygCtx___hyg_27_();
v_res_1930_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1930_, 0, _res.v0);
}
return v_res_1930_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reducePow___regBuiltin_Fin_reducePow_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_111440985____hygCtx___hyg_29_(void){
_start:
{
lean_object* v___x_1931_; lean_object* v___x_1932_; 
v___x_1931_ = lean_alloc_closure((void*)(l_Fin_reducePow___boxed), 9, 0);
v___x_1932_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1932_, 0, v___x_1931_);
return v___x_1932_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reducePow___regBuiltin_Fin_reducePow_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_111440985____hygCtx___hyg_29_(){
_start:
{
lean_object* v___x_1934_; uint8_t v___x_1935_; lean_object* v___x_1936_; 
v___x_1934_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePow_declare__76___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_111440985____hygCtx___hyg_27_));
v___x_1935_ = 1;
v___x_1936_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reducePow___regBuiltin_Fin_reducePow_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_111440985____hygCtx___hyg_29_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reducePow___regBuiltin_Fin_reducePow_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_111440985____hygCtx___hyg_29__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reducePow___regBuiltin_Fin_reducePow_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_111440985____hygCtx___hyg_29_);
return l_Lean_Meta_Simp_addSimprocBuiltinAttr(v___x_1934_, v___x_1935_, v___x_1936_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reducePow___regBuiltin_Fin_reducePow_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_111440985____hygCtx___hyg_29____boxed(lean_object* v_a_1939_){
_start:
{
lean_object* v_res_1940_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reducePow___regBuiltin_Fin_reducePow_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_111440985____hygCtx___hyg_29_();
v_res_1940_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1940_, 0, _res.v0);
}
return v_res_1940_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reducePow___regBuiltin_Fin_reducePow_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_111440985____hygCtx___hyg_31_(){
_start:
{
lean_object* v___x_1942_; uint8_t v___x_1943_; lean_object* v___x_1944_; 
v___x_1942_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePow_declare__76___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_111440985____hygCtx___hyg_27_));
v___x_1943_ = 1;
v___x_1944_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reducePow___regBuiltin_Fin_reducePow_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_111440985____hygCtx___hyg_29_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reducePow___regBuiltin_Fin_reducePow_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_111440985____hygCtx___hyg_29__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reducePow___regBuiltin_Fin_reducePow_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_111440985____hygCtx___hyg_29_);
return l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(v___x_1942_, v___x_1943_, v___x_1944_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reducePow___regBuiltin_Fin_reducePow_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_111440985____hygCtx___hyg_31____boxed(lean_object* v_a_1947_){
_start:
{
lean_object* v_res_1948_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reducePow___regBuiltin_Fin_reducePow_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_111440985____hygCtx___hyg_31_();
v_res_1948_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1948_, 0, _res.v0);
}
return v_res_1948_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceAnd___redArg(lean_object* v_e_1954_, lean_object* v_a_1955_, lean_object* v_a_1956_, lean_object* v_a_1957_, lean_object* v_a_1958_){
_start:
{
lean_object* v___x_1960_; lean_object* v___x_1961_; uint8_t v___x_1962_; 
v___x_1960_ = ((lean_object*)(l_Fin_reduceAnd___redArg___closed__2));
v___x_1961_ = lean_unsigned_to_nat(6u);
v___x_1962_ = l_Lean_Expr_isAppOfArity(v_e_1954_, v___x_1960_, v___x_1961_);
if (v___x_1962_ == 0)
{
lean_object* v___x_1963_; uint8_t v_tag_1964_; 
v___x_1963_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_1964_ = 0;
struct lean_results_1 _res = {v___x_1963_, v_tag_1964_};
return _res;
}
else
{
lean_object* v___x_1965_; lean_object* v___x_1966_; lean_object* v___y_1967_; uint8_t v___y_1968_; 
v___x_1965_ = l_Lean_Expr_appFn_x21(v_e_1954_);
v___x_1966_ = l_Lean_Expr_appArg_x21(v___x_1965_);
lean_dec_ref(v___x_1965_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_1966_, v_a_1955_, v_a_1956_, v_a_1957_, v_a_1958_);
v___y_1967_ = _res.v0;
v___y_1968_ = _res.v1;
}
if (v___y_1968_ == 0)
{
if (lean_obj_tag(v___y_1967_) == 1)
{
lean_object* v_val_1969_; lean_object* v___x_1970_; lean_object* v___y_1971_; uint8_t v___y_1972_; 
v_val_1969_ = lean_ctor_get(v___y_1967_, 0);
lean_inc(v_val_1969_);
lean_dec_ref_known(v___y_1967_, 1);
v___x_1970_ = l_Lean_Expr_appArg_x21(v_e_1954_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_1970_, v_a_1955_, v_a_1956_, v_a_1957_, v_a_1958_);
v___y_1971_ = _res.v0;
v___y_1972_ = _res.v1;
}
if (v___y_1972_ == 0)
{
if (lean_obj_tag(v___y_1971_) == 1)
{
lean_object* v_val_1973_; lean_object* v___x_1975_; uint8_t v_isShared_1976_; uint8_t v_isSharedCheck_2002_; 
v_val_1973_ = lean_ctor_get(v___y_1971_, 0);
v_isSharedCheck_2002_ = !lean_is_exclusive(v___y_1971_);
if (v_isSharedCheck_2002_ == 0)
{
v___x_1975_ = v___y_1971_;
v_isShared_1976_ = v_isSharedCheck_2002_;
goto v_resetjp_1974_;
}
else
{
lean_inc(v_val_1973_);
lean_dec(v___y_1971_);
v___x_1975_ = lean_box(0);
v_isShared_1976_ = v_isSharedCheck_2002_;
goto v_resetjp_1974_;
}
v_resetjp_1974_:
{
lean_object* v_n_1977_; lean_object* v_value_1978_; lean_object* v_n_1979_; lean_object* v_value_1980_; uint8_t v___x_1981_; 
v_n_1977_ = lean_ctor_get(v_val_1969_, 0);
lean_inc(v_n_1977_);
v_value_1978_ = lean_ctor_get(v_val_1969_, 1);
lean_inc(v_value_1978_);
lean_dec(v_val_1969_);
v_n_1979_ = lean_ctor_get(v_val_1973_, 0);
lean_inc(v_n_1979_);
v_value_1980_ = lean_ctor_get(v_val_1973_, 1);
lean_inc(v_value_1980_);
lean_dec(v_val_1973_);
v___x_1981_ = lean_nat_dec_eq(v_n_1977_, v_n_1979_);
lean_dec(v_n_1979_);
if (v___x_1981_ == 0)
{
lean_object* v___x_1982_; uint8_t v_tag_1983_; 
lean_dec(v_value_1980_);
lean_dec(v_value_1978_);
lean_dec(v_n_1977_);
lean_del_object(v___x_1975_);
v___x_1982_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_1983_ = 0;
struct lean_results_1 _res = {v___x_1982_, v_tag_1983_};
return _res;
}
else
{
lean_object* v___x_1984_; lean_object* v_r_1985_; lean_object* v___x_1986_; lean_object* v___x_1987_; lean_object* v___x_1988_; lean_object* v___x_1989_; lean_object* v___x_1990_; lean_object* v___x_1991_; lean_object* v___x_1992_; lean_object* v___x_1993_; lean_object* v___x_1994_; lean_object* v___x_1995_; lean_object* v___x_1996_; lean_object* v___x_1997_; lean_object* v___x_1999_; 
v___x_1984_ = l_Fin_land(v_n_1977_, v_value_1978_, v_value_1980_);
lean_dec(v_value_1980_);
lean_dec(v_value_1978_);
v_r_1985_ = l_Lean_mkRawNatLit(v___x_1984_);
v___x_1986_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6);
v___x_1987_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9);
lean_inc(v_n_1977_);
v___x_1988_ = l_Lean_mkNatLit(v_n_1977_);
lean_inc_ref(v___x_1988_);
v___x_1989_ = l_Lean_Expr_app___override(v___x_1987_, v___x_1988_);
v___x_1990_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12);
v___x_1991_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16);
v___x_1992_ = lean_unsigned_to_nat(1u);
v___x_1993_ = lean_nat_sub(v_n_1977_, v___x_1992_);
lean_dec(v_n_1977_);
v___x_1994_ = l_Lean_mkNatLit(v___x_1993_);
v___x_1995_ = l_Lean_Expr_app___override(v___x_1991_, v___x_1994_);
lean_inc_ref(v_r_1985_);
v___x_1996_ = l_Lean_mkApp3(v___x_1990_, v___x_1988_, v___x_1995_, v_r_1985_);
v___x_1997_ = l_Lean_mkApp3(v___x_1986_, v___x_1989_, v_r_1985_, v___x_1996_);
if (v_isShared_1976_ == 0)
{
lean_ctor_set_tag(v___x_1975_, 0);
lean_ctor_set(v___x_1975_, 0, v___x_1997_);
v___x_1999_ = v___x_1975_;
goto v_reusejp_1998_;
}
else
{
lean_object* v_reuseFailAlloc_2001_; 
v_reuseFailAlloc_2001_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2001_, 0, v___x_1997_);
v___x_1999_ = v_reuseFailAlloc_2001_;
goto v_reusejp_1998_;
}
v_reusejp_1998_:
{
uint8_t v_tag_2000_; 
v_tag_2000_ = 0;
struct lean_results_1 _res = {v___x_1999_, v_tag_2000_};
return _res;
}
}
}
}
else
{
lean_object* v___x_2003_; uint8_t v_tag_2004_; 
lean_dec(v___y_1971_);
lean_dec(v_val_1969_);
v___x_2003_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_2004_ = 0;
struct lean_results_1 _res = {v___x_2003_, v_tag_2004_};
return _res;
}
}
else
{
uint8_t v_tag_2005_; 
lean_dec(v_val_1969_);
v_tag_2005_ = 1;
struct lean_results_1 _res = {v___y_1971_, v_tag_2005_};
return _res;
}
}
else
{
lean_object* v___x_2006_; uint8_t v_tag_2007_; 
lean_dec(v___y_1967_);
v___x_2006_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_2007_ = 0;
struct lean_results_1 _res = {v___x_2006_, v_tag_2007_};
return _res;
}
}
else
{
uint8_t v_tag_2008_; 
v_tag_2008_ = 1;
struct lean_results_1 _res = {v___y_1967_, v_tag_2008_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Fin_reduceAnd___redArg___boxed(lean_object* v_e_2009_, lean_object* v_a_2010_, lean_object* v_a_2011_, lean_object* v_a_2012_, lean_object* v_a_2013_, lean_object* v_a_2014_){
_start:
{
lean_object* v_res_2015_; 
{
struct lean_results_1 _res = l_Fin_reduceAnd___redArg(v_e_2009_, v_a_2010_, v_a_2011_, v_a_2012_, v_a_2013_);
v_res_2015_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2015_, 0, _res.v0);
}
lean_dec(v_a_2013_);
lean_dec_ref(v_a_2012_);
lean_dec(v_a_2011_);
lean_dec_ref(v_a_2010_);
lean_dec_ref(v_e_2009_);
return v_res_2015_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceAnd(lean_object* v_e_2016_, lean_object* v_a_2017_, lean_object* v_a_2018_, lean_object* v_a_2019_, lean_object* v_a_2020_, lean_object* v_a_2021_, lean_object* v_a_2022_, lean_object* v_a_2023_){
_start:
{
return l_Fin_reduceAnd___redArg(v_e_2016_, v_a_2020_, v_a_2021_, v_a_2022_, v_a_2023_);
}
}
LEAN_EXPORT lean_object* l_Fin_reduceAnd___boxed(lean_object* v_e_2027_, lean_object* v_a_2028_, lean_object* v_a_2029_, lean_object* v_a_2030_, lean_object* v_a_2031_, lean_object* v_a_2032_, lean_object* v_a_2033_, lean_object* v_a_2034_, lean_object* v_a_2035_){
_start:
{
lean_object* v_res_2036_; 
{
struct lean_results_1 _res = l_Fin_reduceAnd(v_e_2027_, v_a_2028_, v_a_2029_, v_a_2030_, v_a_2031_, v_a_2032_, v_a_2033_, v_a_2034_);
v_res_2036_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2036_, 0, _res.v0);
}
lean_dec(v_a_2034_);
lean_dec_ref(v_a_2033_);
lean_dec(v_a_2032_);
lean_dec_ref(v_a_2031_);
lean_dec(v_a_2030_);
lean_dec_ref(v_a_2029_);
lean_dec(v_a_2028_);
lean_dec_ref(v_e_2027_);
return v_res_2036_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAnd_declare__81_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_466245808____hygCtx___hyg_27_(){
_start:
{
lean_object* v___x_2060_; lean_object* v___x_2061_; lean_object* v___x_2062_; 
v___x_2060_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAnd_declare__81___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_466245808____hygCtx___hyg_27_));
v___x_2061_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAnd_declare__81___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_466245808____hygCtx___hyg_27_));
v___x_2062_ = lean_alloc_closure((void*)(l_Fin_reduceAnd___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinDSimproc(v___x_2060_, v___x_2061_, v___x_2062_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAnd_declare__81_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_466245808____hygCtx___hyg_27____boxed(lean_object* v_a_2065_){
_start:
{
lean_object* v_res_2066_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAnd_declare__81_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_466245808____hygCtx___hyg_27_();
v_res_2066_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2066_, 0, _res.v0);
}
return v_res_2066_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAnd___regBuiltin_Fin_reduceAnd_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_466245808____hygCtx___hyg_29_(void){
_start:
{
lean_object* v___x_2067_; lean_object* v___x_2068_; 
v___x_2067_ = lean_alloc_closure((void*)(l_Fin_reduceAnd___boxed), 9, 0);
v___x_2068_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2068_, 0, v___x_2067_);
return v___x_2068_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAnd___regBuiltin_Fin_reduceAnd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_466245808____hygCtx___hyg_29_(){
_start:
{
lean_object* v___x_2070_; uint8_t v___x_2071_; lean_object* v___x_2072_; 
v___x_2070_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAnd_declare__81___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_466245808____hygCtx___hyg_27_));
v___x_2071_ = 1;
v___x_2072_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAnd___regBuiltin_Fin_reduceAnd_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_466245808____hygCtx___hyg_29_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAnd___regBuiltin_Fin_reduceAnd_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_466245808____hygCtx___hyg_29__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAnd___regBuiltin_Fin_reduceAnd_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_466245808____hygCtx___hyg_29_);
return l_Lean_Meta_Simp_addSimprocBuiltinAttr(v___x_2070_, v___x_2071_, v___x_2072_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAnd___regBuiltin_Fin_reduceAnd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_466245808____hygCtx___hyg_29____boxed(lean_object* v_a_2075_){
_start:
{
lean_object* v_res_2076_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAnd___regBuiltin_Fin_reduceAnd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_466245808____hygCtx___hyg_29_();
v_res_2076_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2076_, 0, _res.v0);
}
return v_res_2076_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAnd___regBuiltin_Fin_reduceAnd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_466245808____hygCtx___hyg_31_(){
_start:
{
lean_object* v___x_2078_; uint8_t v___x_2079_; lean_object* v___x_2080_; 
v___x_2078_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAnd_declare__81___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_466245808____hygCtx___hyg_27_));
v___x_2079_ = 1;
v___x_2080_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAnd___regBuiltin_Fin_reduceAnd_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_466245808____hygCtx___hyg_29_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAnd___regBuiltin_Fin_reduceAnd_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_466245808____hygCtx___hyg_29__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAnd___regBuiltin_Fin_reduceAnd_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_466245808____hygCtx___hyg_29_);
return l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(v___x_2078_, v___x_2079_, v___x_2080_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAnd___regBuiltin_Fin_reduceAnd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_466245808____hygCtx___hyg_31____boxed(lean_object* v_a_2083_){
_start:
{
lean_object* v_res_2084_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAnd___regBuiltin_Fin_reduceAnd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_466245808____hygCtx___hyg_31_();
v_res_2084_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2084_, 0, _res.v0);
}
return v_res_2084_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceOr___redArg(lean_object* v_e_2090_, lean_object* v_a_2091_, lean_object* v_a_2092_, lean_object* v_a_2093_, lean_object* v_a_2094_){
_start:
{
lean_object* v___x_2096_; lean_object* v___x_2097_; uint8_t v___x_2098_; 
v___x_2096_ = ((lean_object*)(l_Fin_reduceOr___redArg___closed__2));
v___x_2097_ = lean_unsigned_to_nat(6u);
v___x_2098_ = l_Lean_Expr_isAppOfArity(v_e_2090_, v___x_2096_, v___x_2097_);
if (v___x_2098_ == 0)
{
lean_object* v___x_2099_; uint8_t v_tag_2100_; 
v___x_2099_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_2100_ = 0;
struct lean_results_1 _res = {v___x_2099_, v_tag_2100_};
return _res;
}
else
{
lean_object* v___x_2101_; lean_object* v___x_2102_; lean_object* v___y_2103_; uint8_t v___y_2104_; 
v___x_2101_ = l_Lean_Expr_appFn_x21(v_e_2090_);
v___x_2102_ = l_Lean_Expr_appArg_x21(v___x_2101_);
lean_dec_ref(v___x_2101_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_2102_, v_a_2091_, v_a_2092_, v_a_2093_, v_a_2094_);
v___y_2103_ = _res.v0;
v___y_2104_ = _res.v1;
}
if (v___y_2104_ == 0)
{
if (lean_obj_tag(v___y_2103_) == 1)
{
lean_object* v_val_2105_; lean_object* v___x_2106_; lean_object* v___y_2107_; uint8_t v___y_2108_; 
v_val_2105_ = lean_ctor_get(v___y_2103_, 0);
lean_inc(v_val_2105_);
lean_dec_ref_known(v___y_2103_, 1);
v___x_2106_ = l_Lean_Expr_appArg_x21(v_e_2090_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_2106_, v_a_2091_, v_a_2092_, v_a_2093_, v_a_2094_);
v___y_2107_ = _res.v0;
v___y_2108_ = _res.v1;
}
if (v___y_2108_ == 0)
{
if (lean_obj_tag(v___y_2107_) == 1)
{
lean_object* v_val_2109_; lean_object* v___x_2111_; uint8_t v_isShared_2112_; uint8_t v_isSharedCheck_2138_; 
v_val_2109_ = lean_ctor_get(v___y_2107_, 0);
v_isSharedCheck_2138_ = !lean_is_exclusive(v___y_2107_);
if (v_isSharedCheck_2138_ == 0)
{
v___x_2111_ = v___y_2107_;
v_isShared_2112_ = v_isSharedCheck_2138_;
goto v_resetjp_2110_;
}
else
{
lean_inc(v_val_2109_);
lean_dec(v___y_2107_);
v___x_2111_ = lean_box(0);
v_isShared_2112_ = v_isSharedCheck_2138_;
goto v_resetjp_2110_;
}
v_resetjp_2110_:
{
lean_object* v_n_2113_; lean_object* v_value_2114_; lean_object* v_n_2115_; lean_object* v_value_2116_; uint8_t v___x_2117_; 
v_n_2113_ = lean_ctor_get(v_val_2105_, 0);
lean_inc(v_n_2113_);
v_value_2114_ = lean_ctor_get(v_val_2105_, 1);
lean_inc(v_value_2114_);
lean_dec(v_val_2105_);
v_n_2115_ = lean_ctor_get(v_val_2109_, 0);
lean_inc(v_n_2115_);
v_value_2116_ = lean_ctor_get(v_val_2109_, 1);
lean_inc(v_value_2116_);
lean_dec(v_val_2109_);
v___x_2117_ = lean_nat_dec_eq(v_n_2113_, v_n_2115_);
lean_dec(v_n_2115_);
if (v___x_2117_ == 0)
{
lean_object* v___x_2118_; uint8_t v_tag_2119_; 
lean_dec(v_value_2116_);
lean_dec(v_value_2114_);
lean_dec(v_n_2113_);
lean_del_object(v___x_2111_);
v___x_2118_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_2119_ = 0;
struct lean_results_1 _res = {v___x_2118_, v_tag_2119_};
return _res;
}
else
{
lean_object* v___x_2120_; lean_object* v_r_2121_; lean_object* v___x_2122_; lean_object* v___x_2123_; lean_object* v___x_2124_; lean_object* v___x_2125_; lean_object* v___x_2126_; lean_object* v___x_2127_; lean_object* v___x_2128_; lean_object* v___x_2129_; lean_object* v___x_2130_; lean_object* v___x_2131_; lean_object* v___x_2132_; lean_object* v___x_2133_; lean_object* v___x_2135_; 
v___x_2120_ = l_Fin_lor(v_n_2113_, v_value_2114_, v_value_2116_);
lean_dec(v_value_2116_);
lean_dec(v_value_2114_);
v_r_2121_ = l_Lean_mkRawNatLit(v___x_2120_);
v___x_2122_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6);
v___x_2123_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9);
lean_inc(v_n_2113_);
v___x_2124_ = l_Lean_mkNatLit(v_n_2113_);
lean_inc_ref(v___x_2124_);
v___x_2125_ = l_Lean_Expr_app___override(v___x_2123_, v___x_2124_);
v___x_2126_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12);
v___x_2127_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16);
v___x_2128_ = lean_unsigned_to_nat(1u);
v___x_2129_ = lean_nat_sub(v_n_2113_, v___x_2128_);
lean_dec(v_n_2113_);
v___x_2130_ = l_Lean_mkNatLit(v___x_2129_);
v___x_2131_ = l_Lean_Expr_app___override(v___x_2127_, v___x_2130_);
lean_inc_ref(v_r_2121_);
v___x_2132_ = l_Lean_mkApp3(v___x_2126_, v___x_2124_, v___x_2131_, v_r_2121_);
v___x_2133_ = l_Lean_mkApp3(v___x_2122_, v___x_2125_, v_r_2121_, v___x_2132_);
if (v_isShared_2112_ == 0)
{
lean_ctor_set_tag(v___x_2111_, 0);
lean_ctor_set(v___x_2111_, 0, v___x_2133_);
v___x_2135_ = v___x_2111_;
goto v_reusejp_2134_;
}
else
{
lean_object* v_reuseFailAlloc_2137_; 
v_reuseFailAlloc_2137_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2137_, 0, v___x_2133_);
v___x_2135_ = v_reuseFailAlloc_2137_;
goto v_reusejp_2134_;
}
v_reusejp_2134_:
{
uint8_t v_tag_2136_; 
v_tag_2136_ = 0;
struct lean_results_1 _res = {v___x_2135_, v_tag_2136_};
return _res;
}
}
}
}
else
{
lean_object* v___x_2139_; uint8_t v_tag_2140_; 
lean_dec(v___y_2107_);
lean_dec(v_val_2105_);
v___x_2139_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_2140_ = 0;
struct lean_results_1 _res = {v___x_2139_, v_tag_2140_};
return _res;
}
}
else
{
uint8_t v_tag_2141_; 
lean_dec(v_val_2105_);
v_tag_2141_ = 1;
struct lean_results_1 _res = {v___y_2107_, v_tag_2141_};
return _res;
}
}
else
{
lean_object* v___x_2142_; uint8_t v_tag_2143_; 
lean_dec(v___y_2103_);
v___x_2142_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_2143_ = 0;
struct lean_results_1 _res = {v___x_2142_, v_tag_2143_};
return _res;
}
}
else
{
uint8_t v_tag_2144_; 
v_tag_2144_ = 1;
struct lean_results_1 _res = {v___y_2103_, v_tag_2144_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Fin_reduceOr___redArg___boxed(lean_object* v_e_2145_, lean_object* v_a_2146_, lean_object* v_a_2147_, lean_object* v_a_2148_, lean_object* v_a_2149_, lean_object* v_a_2150_){
_start:
{
lean_object* v_res_2151_; 
{
struct lean_results_1 _res = l_Fin_reduceOr___redArg(v_e_2145_, v_a_2146_, v_a_2147_, v_a_2148_, v_a_2149_);
v_res_2151_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2151_, 0, _res.v0);
}
lean_dec(v_a_2149_);
lean_dec_ref(v_a_2148_);
lean_dec(v_a_2147_);
lean_dec_ref(v_a_2146_);
lean_dec_ref(v_e_2145_);
return v_res_2151_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceOr(lean_object* v_e_2152_, lean_object* v_a_2153_, lean_object* v_a_2154_, lean_object* v_a_2155_, lean_object* v_a_2156_, lean_object* v_a_2157_, lean_object* v_a_2158_, lean_object* v_a_2159_){
_start:
{
return l_Fin_reduceOr___redArg(v_e_2152_, v_a_2156_, v_a_2157_, v_a_2158_, v_a_2159_);
}
}
LEAN_EXPORT lean_object* l_Fin_reduceOr___boxed(lean_object* v_e_2163_, lean_object* v_a_2164_, lean_object* v_a_2165_, lean_object* v_a_2166_, lean_object* v_a_2167_, lean_object* v_a_2168_, lean_object* v_a_2169_, lean_object* v_a_2170_, lean_object* v_a_2171_){
_start:
{
lean_object* v_res_2172_; 
{
struct lean_results_1 _res = l_Fin_reduceOr(v_e_2163_, v_a_2164_, v_a_2165_, v_a_2166_, v_a_2167_, v_a_2168_, v_a_2169_, v_a_2170_);
v_res_2172_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2172_, 0, _res.v0);
}
lean_dec(v_a_2170_);
lean_dec_ref(v_a_2169_);
lean_dec(v_a_2168_);
lean_dec_ref(v_a_2167_);
lean_dec(v_a_2166_);
lean_dec_ref(v_a_2165_);
lean_dec(v_a_2164_);
lean_dec_ref(v_e_2163_);
return v_res_2172_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOr_declare__86_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1854448451____hygCtx___hyg_27_(){
_start:
{
lean_object* v___x_2196_; lean_object* v___x_2197_; lean_object* v___x_2198_; 
v___x_2196_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOr_declare__86___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1854448451____hygCtx___hyg_27_));
v___x_2197_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOr_declare__86___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1854448451____hygCtx___hyg_27_));
v___x_2198_ = lean_alloc_closure((void*)(l_Fin_reduceOr___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinDSimproc(v___x_2196_, v___x_2197_, v___x_2198_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOr_declare__86_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1854448451____hygCtx___hyg_27____boxed(lean_object* v_a_2201_){
_start:
{
lean_object* v_res_2202_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOr_declare__86_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1854448451____hygCtx___hyg_27_();
v_res_2202_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2202_, 0, _res.v0);
}
return v_res_2202_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOr___regBuiltin_Fin_reduceOr_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1854448451____hygCtx___hyg_29_(void){
_start:
{
lean_object* v___x_2203_; lean_object* v___x_2204_; 
v___x_2203_ = lean_alloc_closure((void*)(l_Fin_reduceOr___boxed), 9, 0);
v___x_2204_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2204_, 0, v___x_2203_);
return v___x_2204_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOr___regBuiltin_Fin_reduceOr_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1854448451____hygCtx___hyg_29_(){
_start:
{
lean_object* v___x_2206_; uint8_t v___x_2207_; lean_object* v___x_2208_; 
v___x_2206_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOr_declare__86___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1854448451____hygCtx___hyg_27_));
v___x_2207_ = 1;
v___x_2208_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOr___regBuiltin_Fin_reduceOr_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1854448451____hygCtx___hyg_29_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOr___regBuiltin_Fin_reduceOr_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1854448451____hygCtx___hyg_29__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOr___regBuiltin_Fin_reduceOr_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1854448451____hygCtx___hyg_29_);
return l_Lean_Meta_Simp_addSimprocBuiltinAttr(v___x_2206_, v___x_2207_, v___x_2208_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOr___regBuiltin_Fin_reduceOr_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1854448451____hygCtx___hyg_29____boxed(lean_object* v_a_2211_){
_start:
{
lean_object* v_res_2212_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOr___regBuiltin_Fin_reduceOr_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1854448451____hygCtx___hyg_29_();
v_res_2212_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2212_, 0, _res.v0);
}
return v_res_2212_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOr___regBuiltin_Fin_reduceOr_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1854448451____hygCtx___hyg_31_(){
_start:
{
lean_object* v___x_2214_; uint8_t v___x_2215_; lean_object* v___x_2216_; 
v___x_2214_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOr_declare__86___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1854448451____hygCtx___hyg_27_));
v___x_2215_ = 1;
v___x_2216_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOr___regBuiltin_Fin_reduceOr_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1854448451____hygCtx___hyg_29_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOr___regBuiltin_Fin_reduceOr_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1854448451____hygCtx___hyg_29__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOr___regBuiltin_Fin_reduceOr_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1854448451____hygCtx___hyg_29_);
return l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(v___x_2214_, v___x_2215_, v___x_2216_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOr___regBuiltin_Fin_reduceOr_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1854448451____hygCtx___hyg_31____boxed(lean_object* v_a_2219_){
_start:
{
lean_object* v_res_2220_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOr___regBuiltin_Fin_reduceOr_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1854448451____hygCtx___hyg_31_();
v_res_2220_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2220_, 0, _res.v0);
}
return v_res_2220_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceXor___redArg(lean_object* v_e_2226_, lean_object* v_a_2227_, lean_object* v_a_2228_, lean_object* v_a_2229_, lean_object* v_a_2230_){
_start:
{
lean_object* v___x_2232_; lean_object* v___x_2233_; uint8_t v___x_2234_; 
v___x_2232_ = ((lean_object*)(l_Fin_reduceXor___redArg___closed__2));
v___x_2233_ = lean_unsigned_to_nat(6u);
v___x_2234_ = l_Lean_Expr_isAppOfArity(v_e_2226_, v___x_2232_, v___x_2233_);
if (v___x_2234_ == 0)
{
lean_object* v___x_2235_; uint8_t v_tag_2236_; 
v___x_2235_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_2236_ = 0;
struct lean_results_1 _res = {v___x_2235_, v_tag_2236_};
return _res;
}
else
{
lean_object* v___x_2237_; lean_object* v___x_2238_; lean_object* v___y_2239_; uint8_t v___y_2240_; 
v___x_2237_ = l_Lean_Expr_appFn_x21(v_e_2226_);
v___x_2238_ = l_Lean_Expr_appArg_x21(v___x_2237_);
lean_dec_ref(v___x_2237_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_2238_, v_a_2227_, v_a_2228_, v_a_2229_, v_a_2230_);
v___y_2239_ = _res.v0;
v___y_2240_ = _res.v1;
}
if (v___y_2240_ == 0)
{
if (lean_obj_tag(v___y_2239_) == 1)
{
lean_object* v_val_2241_; lean_object* v___x_2242_; lean_object* v___y_2243_; uint8_t v___y_2244_; 
v_val_2241_ = lean_ctor_get(v___y_2239_, 0);
lean_inc(v_val_2241_);
lean_dec_ref_known(v___y_2239_, 1);
v___x_2242_ = l_Lean_Expr_appArg_x21(v_e_2226_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_2242_, v_a_2227_, v_a_2228_, v_a_2229_, v_a_2230_);
v___y_2243_ = _res.v0;
v___y_2244_ = _res.v1;
}
if (v___y_2244_ == 0)
{
if (lean_obj_tag(v___y_2243_) == 1)
{
lean_object* v_val_2245_; lean_object* v___x_2247_; uint8_t v_isShared_2248_; uint8_t v_isSharedCheck_2274_; 
v_val_2245_ = lean_ctor_get(v___y_2243_, 0);
v_isSharedCheck_2274_ = !lean_is_exclusive(v___y_2243_);
if (v_isSharedCheck_2274_ == 0)
{
v___x_2247_ = v___y_2243_;
v_isShared_2248_ = v_isSharedCheck_2274_;
goto v_resetjp_2246_;
}
else
{
lean_inc(v_val_2245_);
lean_dec(v___y_2243_);
v___x_2247_ = lean_box(0);
v_isShared_2248_ = v_isSharedCheck_2274_;
goto v_resetjp_2246_;
}
v_resetjp_2246_:
{
lean_object* v_n_2249_; lean_object* v_value_2250_; lean_object* v_n_2251_; lean_object* v_value_2252_; uint8_t v___x_2253_; 
v_n_2249_ = lean_ctor_get(v_val_2241_, 0);
lean_inc(v_n_2249_);
v_value_2250_ = lean_ctor_get(v_val_2241_, 1);
lean_inc(v_value_2250_);
lean_dec(v_val_2241_);
v_n_2251_ = lean_ctor_get(v_val_2245_, 0);
lean_inc(v_n_2251_);
v_value_2252_ = lean_ctor_get(v_val_2245_, 1);
lean_inc(v_value_2252_);
lean_dec(v_val_2245_);
v___x_2253_ = lean_nat_dec_eq(v_n_2249_, v_n_2251_);
lean_dec(v_n_2251_);
if (v___x_2253_ == 0)
{
lean_object* v___x_2254_; uint8_t v_tag_2255_; 
lean_dec(v_value_2252_);
lean_dec(v_value_2250_);
lean_dec(v_n_2249_);
lean_del_object(v___x_2247_);
v___x_2254_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_2255_ = 0;
struct lean_results_1 _res = {v___x_2254_, v_tag_2255_};
return _res;
}
else
{
lean_object* v___x_2256_; lean_object* v_r_2257_; lean_object* v___x_2258_; lean_object* v___x_2259_; lean_object* v___x_2260_; lean_object* v___x_2261_; lean_object* v___x_2262_; lean_object* v___x_2263_; lean_object* v___x_2264_; lean_object* v___x_2265_; lean_object* v___x_2266_; lean_object* v___x_2267_; lean_object* v___x_2268_; lean_object* v___x_2269_; lean_object* v___x_2271_; 
v___x_2256_ = l_Fin_xor(v_n_2249_, v_value_2250_, v_value_2252_);
lean_dec(v_value_2252_);
lean_dec(v_value_2250_);
v_r_2257_ = l_Lean_mkRawNatLit(v___x_2256_);
v___x_2258_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6);
v___x_2259_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9);
lean_inc(v_n_2249_);
v___x_2260_ = l_Lean_mkNatLit(v_n_2249_);
lean_inc_ref(v___x_2260_);
v___x_2261_ = l_Lean_Expr_app___override(v___x_2259_, v___x_2260_);
v___x_2262_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12);
v___x_2263_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16);
v___x_2264_ = lean_unsigned_to_nat(1u);
v___x_2265_ = lean_nat_sub(v_n_2249_, v___x_2264_);
lean_dec(v_n_2249_);
v___x_2266_ = l_Lean_mkNatLit(v___x_2265_);
v___x_2267_ = l_Lean_Expr_app___override(v___x_2263_, v___x_2266_);
lean_inc_ref(v_r_2257_);
v___x_2268_ = l_Lean_mkApp3(v___x_2262_, v___x_2260_, v___x_2267_, v_r_2257_);
v___x_2269_ = l_Lean_mkApp3(v___x_2258_, v___x_2261_, v_r_2257_, v___x_2268_);
if (v_isShared_2248_ == 0)
{
lean_ctor_set_tag(v___x_2247_, 0);
lean_ctor_set(v___x_2247_, 0, v___x_2269_);
v___x_2271_ = v___x_2247_;
goto v_reusejp_2270_;
}
else
{
lean_object* v_reuseFailAlloc_2273_; 
v_reuseFailAlloc_2273_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2273_, 0, v___x_2269_);
v___x_2271_ = v_reuseFailAlloc_2273_;
goto v_reusejp_2270_;
}
v_reusejp_2270_:
{
uint8_t v_tag_2272_; 
v_tag_2272_ = 0;
struct lean_results_1 _res = {v___x_2271_, v_tag_2272_};
return _res;
}
}
}
}
else
{
lean_object* v___x_2275_; uint8_t v_tag_2276_; 
lean_dec(v___y_2243_);
lean_dec(v_val_2241_);
v___x_2275_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_2276_ = 0;
struct lean_results_1 _res = {v___x_2275_, v_tag_2276_};
return _res;
}
}
else
{
uint8_t v_tag_2277_; 
lean_dec(v_val_2241_);
v_tag_2277_ = 1;
struct lean_results_1 _res = {v___y_2243_, v_tag_2277_};
return _res;
}
}
else
{
lean_object* v___x_2278_; uint8_t v_tag_2279_; 
lean_dec(v___y_2239_);
v___x_2278_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_2279_ = 0;
struct lean_results_1 _res = {v___x_2278_, v_tag_2279_};
return _res;
}
}
else
{
uint8_t v_tag_2280_; 
v_tag_2280_ = 1;
struct lean_results_1 _res = {v___y_2239_, v_tag_2280_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Fin_reduceXor___redArg___boxed(lean_object* v_e_2281_, lean_object* v_a_2282_, lean_object* v_a_2283_, lean_object* v_a_2284_, lean_object* v_a_2285_, lean_object* v_a_2286_){
_start:
{
lean_object* v_res_2287_; 
{
struct lean_results_1 _res = l_Fin_reduceXor___redArg(v_e_2281_, v_a_2282_, v_a_2283_, v_a_2284_, v_a_2285_);
v_res_2287_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2287_, 0, _res.v0);
}
lean_dec(v_a_2285_);
lean_dec_ref(v_a_2284_);
lean_dec(v_a_2283_);
lean_dec_ref(v_a_2282_);
lean_dec_ref(v_e_2281_);
return v_res_2287_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceXor(lean_object* v_e_2288_, lean_object* v_a_2289_, lean_object* v_a_2290_, lean_object* v_a_2291_, lean_object* v_a_2292_, lean_object* v_a_2293_, lean_object* v_a_2294_, lean_object* v_a_2295_){
_start:
{
return l_Fin_reduceXor___redArg(v_e_2288_, v_a_2292_, v_a_2293_, v_a_2294_, v_a_2295_);
}
}
LEAN_EXPORT lean_object* l_Fin_reduceXor___boxed(lean_object* v_e_2299_, lean_object* v_a_2300_, lean_object* v_a_2301_, lean_object* v_a_2302_, lean_object* v_a_2303_, lean_object* v_a_2304_, lean_object* v_a_2305_, lean_object* v_a_2306_, lean_object* v_a_2307_){
_start:
{
lean_object* v_res_2308_; 
{
struct lean_results_1 _res = l_Fin_reduceXor(v_e_2299_, v_a_2300_, v_a_2301_, v_a_2302_, v_a_2303_, v_a_2304_, v_a_2305_, v_a_2306_);
v_res_2308_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2308_, 0, _res.v0);
}
lean_dec(v_a_2306_);
lean_dec_ref(v_a_2305_);
lean_dec(v_a_2304_);
lean_dec_ref(v_a_2303_);
lean_dec(v_a_2302_);
lean_dec_ref(v_a_2301_);
lean_dec(v_a_2300_);
lean_dec_ref(v_e_2299_);
return v_res_2308_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceXor_declare__91_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2860328996____hygCtx___hyg_27_(){
_start:
{
lean_object* v___x_2332_; lean_object* v___x_2333_; lean_object* v___x_2334_; 
v___x_2332_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceXor_declare__91___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2860328996____hygCtx___hyg_27_));
v___x_2333_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceXor_declare__91___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2860328996____hygCtx___hyg_27_));
v___x_2334_ = lean_alloc_closure((void*)(l_Fin_reduceXor___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinDSimproc(v___x_2332_, v___x_2333_, v___x_2334_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceXor_declare__91_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2860328996____hygCtx___hyg_27____boxed(lean_object* v_a_2337_){
_start:
{
lean_object* v_res_2338_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceXor_declare__91_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2860328996____hygCtx___hyg_27_();
v_res_2338_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2338_, 0, _res.v0);
}
return v_res_2338_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceXor___regBuiltin_Fin_reduceXor_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2860328996____hygCtx___hyg_29_(void){
_start:
{
lean_object* v___x_2339_; lean_object* v___x_2340_; 
v___x_2339_ = lean_alloc_closure((void*)(l_Fin_reduceXor___boxed), 9, 0);
v___x_2340_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2340_, 0, v___x_2339_);
return v___x_2340_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceXor___regBuiltin_Fin_reduceXor_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2860328996____hygCtx___hyg_29_(){
_start:
{
lean_object* v___x_2342_; uint8_t v___x_2343_; lean_object* v___x_2344_; 
v___x_2342_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceXor_declare__91___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2860328996____hygCtx___hyg_27_));
v___x_2343_ = 1;
v___x_2344_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceXor___regBuiltin_Fin_reduceXor_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2860328996____hygCtx___hyg_29_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceXor___regBuiltin_Fin_reduceXor_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2860328996____hygCtx___hyg_29__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceXor___regBuiltin_Fin_reduceXor_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2860328996____hygCtx___hyg_29_);
return l_Lean_Meta_Simp_addSimprocBuiltinAttr(v___x_2342_, v___x_2343_, v___x_2344_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceXor___regBuiltin_Fin_reduceXor_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2860328996____hygCtx___hyg_29____boxed(lean_object* v_a_2347_){
_start:
{
lean_object* v_res_2348_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceXor___regBuiltin_Fin_reduceXor_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2860328996____hygCtx___hyg_29_();
v_res_2348_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2348_, 0, _res.v0);
}
return v_res_2348_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceXor___regBuiltin_Fin_reduceXor_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2860328996____hygCtx___hyg_31_(){
_start:
{
lean_object* v___x_2350_; uint8_t v___x_2351_; lean_object* v___x_2352_; 
v___x_2350_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceXor_declare__91___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2860328996____hygCtx___hyg_27_));
v___x_2351_ = 1;
v___x_2352_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceXor___regBuiltin_Fin_reduceXor_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2860328996____hygCtx___hyg_29_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceXor___regBuiltin_Fin_reduceXor_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2860328996____hygCtx___hyg_29__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceXor___regBuiltin_Fin_reduceXor_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2860328996____hygCtx___hyg_29_);
return l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(v___x_2350_, v___x_2351_, v___x_2352_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceXor___regBuiltin_Fin_reduceXor_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2860328996____hygCtx___hyg_31____boxed(lean_object* v_a_2355_){
_start:
{
lean_object* v_res_2356_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceXor___regBuiltin_Fin_reduceXor_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2860328996____hygCtx___hyg_31_();
v_res_2356_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2356_, 0, _res.v0);
}
return v_res_2356_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceShiftLeft___redArg(lean_object* v_e_2362_, lean_object* v_a_2363_, lean_object* v_a_2364_, lean_object* v_a_2365_, lean_object* v_a_2366_, lean_object* v_a_2367_){
_start:
{
lean_object* v___x_2369_; lean_object* v___x_2370_; uint8_t v___x_2371_; 
v___x_2369_ = ((lean_object*)(l_Fin_reduceShiftLeft___redArg___closed__2));
v___x_2370_ = lean_unsigned_to_nat(6u);
v___x_2371_ = l_Lean_Expr_isAppOfArity(v_e_2362_, v___x_2369_, v___x_2370_);
if (v___x_2371_ == 0)
{
lean_object* v___x_2372_; uint8_t v_tag_2373_; 
v___x_2372_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_2373_ = 0;
struct lean_results_1 _res = {v___x_2372_, v_tag_2373_};
return _res;
}
else
{
lean_object* v___x_2374_; lean_object* v___x_2375_; lean_object* v___y_2376_; uint8_t v___y_2377_; 
v___x_2374_ = l_Lean_Expr_appFn_x21(v_e_2362_);
v___x_2375_ = l_Lean_Expr_appArg_x21(v___x_2374_);
lean_dec_ref(v___x_2374_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_2375_, v_a_2364_, v_a_2365_, v_a_2366_, v_a_2367_);
v___y_2376_ = _res.v0;
v___y_2377_ = _res.v1;
}
if (v___y_2377_ == 0)
{
if (lean_obj_tag(v___y_2376_) == 1)
{
lean_object* v_val_2378_; lean_object* v___x_2379_; lean_object* v___y_2380_; uint8_t v___y_2381_; 
v_val_2378_ = lean_ctor_get(v___y_2376_, 0);
lean_inc(v_val_2378_);
lean_dec_ref_known(v___y_2376_, 1);
v___x_2379_ = l_Lean_Expr_appArg_x21(v_e_2362_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_2379_, v_a_2364_, v_a_2365_, v_a_2366_, v_a_2367_);
v___y_2380_ = _res.v0;
v___y_2381_ = _res.v1;
}
if (v___y_2381_ == 0)
{
if (lean_obj_tag(v___y_2380_) == 1)
{
lean_object* v_val_2382_; lean_object* v___x_2384_; uint8_t v_isShared_2385_; uint8_t v_isSharedCheck_2419_; 
v_val_2382_ = lean_ctor_get(v___y_2380_, 0);
v_isSharedCheck_2419_ = !lean_is_exclusive(v___y_2380_);
if (v_isSharedCheck_2419_ == 0)
{
v___x_2384_ = v___y_2380_;
v_isShared_2385_ = v_isSharedCheck_2419_;
goto v_resetjp_2383_;
}
else
{
lean_inc(v_val_2382_);
lean_dec(v___y_2380_);
v___x_2384_ = lean_box(0);
v_isShared_2385_ = v_isSharedCheck_2419_;
goto v_resetjp_2383_;
}
v_resetjp_2383_:
{
lean_object* v_n_2386_; lean_object* v_value_2387_; lean_object* v_n_2388_; lean_object* v_value_2389_; uint8_t v___x_2390_; 
v_n_2386_ = lean_ctor_get(v_val_2378_, 0);
lean_inc(v_n_2386_);
v_value_2387_ = lean_ctor_get(v_val_2378_, 1);
lean_inc(v_value_2387_);
lean_dec(v_val_2378_);
v_n_2388_ = lean_ctor_get(v_val_2382_, 0);
lean_inc(v_n_2388_);
v_value_2389_ = lean_ctor_get(v_val_2382_, 1);
lean_inc(v_value_2389_);
lean_dec(v_val_2382_);
v___x_2390_ = lean_nat_dec_eq(v_n_2386_, v_n_2388_);
lean_dec(v_n_2388_);
if (v___x_2390_ == 0)
{
lean_object* v___x_2391_; uint8_t v_tag_2392_; 
lean_dec(v_value_2389_);
lean_dec(v_value_2387_);
lean_dec(v_n_2386_);
lean_del_object(v___x_2384_);
v___x_2391_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_2392_ = 0;
struct lean_results_1 _res = {v___x_2391_, v_tag_2392_};
return _res;
}
else
{
lean_object* v_config_2393_; uint8_t v_warnExponents_2394_; lean_object* v___y_2395_; uint8_t v___y_2396_; 
v_config_2393_ = lean_ctor_get(v_a_2363_, 0);
v_warnExponents_2394_ = lean_ctor_get_uint8(v_config_2393_, sizeof(void*)*3 + 25);
{
struct lean_results_1 _res = l_Lean_checkShiftLeft(v_value_2387_, v_value_2389_, v_warnExponents_2394_, v_a_2366_, v_a_2367_);
v___y_2395_ = _res.v0;
v___y_2396_ = _res.v1;
}
if (v___y_2396_ == 0)
{
uint8_t v___x_2397_; 
v___x_2397_ = lean_unbox(v___y_2395_);
lean_dec(v___y_2395_);
if (v___x_2397_ == 0)
{
lean_object* v___x_2398_; uint8_t v_tag_2399_; 
lean_dec(v_value_2389_);
lean_dec(v_value_2387_);
lean_dec(v_n_2386_);
lean_del_object(v___x_2384_);
v___x_2398_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_2399_ = 0;
struct lean_results_1 _res = {v___x_2398_, v_tag_2399_};
return _res;
}
else
{
lean_object* v___x_2400_; lean_object* v_r_2401_; lean_object* v___x_2402_; lean_object* v___x_2403_; lean_object* v___x_2404_; lean_object* v___x_2405_; lean_object* v___x_2406_; lean_object* v___x_2407_; lean_object* v___x_2408_; lean_object* v___x_2409_; lean_object* v___x_2410_; lean_object* v___x_2411_; lean_object* v___x_2412_; lean_object* v___x_2413_; lean_object* v___x_2415_; 
v___x_2400_ = l_Fin_shiftLeft(v_n_2386_, v_value_2387_, v_value_2389_);
lean_dec(v_value_2389_);
lean_dec(v_value_2387_);
v_r_2401_ = l_Lean_mkRawNatLit(v___x_2400_);
v___x_2402_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6);
v___x_2403_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9);
lean_inc(v_n_2386_);
v___x_2404_ = l_Lean_mkNatLit(v_n_2386_);
lean_inc_ref(v___x_2404_);
v___x_2405_ = l_Lean_Expr_app___override(v___x_2403_, v___x_2404_);
v___x_2406_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12);
v___x_2407_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16);
v___x_2408_ = lean_unsigned_to_nat(1u);
v___x_2409_ = lean_nat_sub(v_n_2386_, v___x_2408_);
lean_dec(v_n_2386_);
v___x_2410_ = l_Lean_mkNatLit(v___x_2409_);
v___x_2411_ = l_Lean_Expr_app___override(v___x_2407_, v___x_2410_);
lean_inc_ref(v_r_2401_);
v___x_2412_ = l_Lean_mkApp3(v___x_2406_, v___x_2404_, v___x_2411_, v_r_2401_);
v___x_2413_ = l_Lean_mkApp3(v___x_2402_, v___x_2405_, v_r_2401_, v___x_2412_);
if (v_isShared_2385_ == 0)
{
lean_ctor_set_tag(v___x_2384_, 0);
lean_ctor_set(v___x_2384_, 0, v___x_2413_);
v___x_2415_ = v___x_2384_;
goto v_reusejp_2414_;
}
else
{
lean_object* v_reuseFailAlloc_2417_; 
v_reuseFailAlloc_2417_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2417_, 0, v___x_2413_);
v___x_2415_ = v_reuseFailAlloc_2417_;
goto v_reusejp_2414_;
}
v_reusejp_2414_:
{
uint8_t v_tag_2416_; 
v_tag_2416_ = 0;
struct lean_results_1 _res = {v___x_2415_, v_tag_2416_};
return _res;
}
}
}
else
{
uint8_t v_tag_2418_; 
lean_dec(v_value_2389_);
lean_dec(v_value_2387_);
lean_dec(v_n_2386_);
lean_del_object(v___x_2384_);
v_tag_2418_ = 1;
struct lean_results_1 _res = {v___y_2395_, v_tag_2418_};
return _res;
}
}
}
}
else
{
lean_object* v___x_2420_; uint8_t v_tag_2421_; 
lean_dec(v___y_2380_);
lean_dec(v_val_2378_);
v___x_2420_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_2421_ = 0;
struct lean_results_1 _res = {v___x_2420_, v_tag_2421_};
return _res;
}
}
else
{
uint8_t v_tag_2422_; 
lean_dec(v_val_2378_);
v_tag_2422_ = 1;
struct lean_results_1 _res = {v___y_2380_, v_tag_2422_};
return _res;
}
}
else
{
lean_object* v___x_2423_; uint8_t v_tag_2424_; 
lean_dec(v___y_2376_);
v___x_2423_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_2424_ = 0;
struct lean_results_1 _res = {v___x_2423_, v_tag_2424_};
return _res;
}
}
else
{
uint8_t v_tag_2425_; 
v_tag_2425_ = 1;
struct lean_results_1 _res = {v___y_2376_, v_tag_2425_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Fin_reduceShiftLeft___redArg___boxed(lean_object* v_e_2426_, lean_object* v_a_2427_, lean_object* v_a_2428_, lean_object* v_a_2429_, lean_object* v_a_2430_, lean_object* v_a_2431_, lean_object* v_a_2432_){
_start:
{
lean_object* v_res_2433_; 
{
struct lean_results_1 _res = l_Fin_reduceShiftLeft___redArg(v_e_2426_, v_a_2427_, v_a_2428_, v_a_2429_, v_a_2430_, v_a_2431_);
v_res_2433_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2433_, 0, _res.v0);
}
lean_dec(v_a_2431_);
lean_dec_ref(v_a_2430_);
lean_dec(v_a_2429_);
lean_dec_ref(v_a_2428_);
lean_dec_ref(v_a_2427_);
lean_dec_ref(v_e_2426_);
return v_res_2433_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceShiftLeft(lean_object* v_e_2434_, lean_object* v_a_2435_, lean_object* v_a_2436_, lean_object* v_a_2437_, lean_object* v_a_2438_, lean_object* v_a_2439_, lean_object* v_a_2440_, lean_object* v_a_2441_){
_start:
{
return l_Fin_reduceShiftLeft___redArg(v_e_2434_, v_a_2436_, v_a_2438_, v_a_2439_, v_a_2440_, v_a_2441_);
}
}
LEAN_EXPORT lean_object* l_Fin_reduceShiftLeft___boxed(lean_object* v_e_2445_, lean_object* v_a_2446_, lean_object* v_a_2447_, lean_object* v_a_2448_, lean_object* v_a_2449_, lean_object* v_a_2450_, lean_object* v_a_2451_, lean_object* v_a_2452_, lean_object* v_a_2453_){
_start:
{
lean_object* v_res_2454_; 
{
struct lean_results_1 _res = l_Fin_reduceShiftLeft(v_e_2445_, v_a_2446_, v_a_2447_, v_a_2448_, v_a_2449_, v_a_2450_, v_a_2451_, v_a_2452_);
v_res_2454_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2454_, 0, _res.v0);
}
lean_dec(v_a_2452_);
lean_dec_ref(v_a_2451_);
lean_dec(v_a_2450_);
lean_dec_ref(v_a_2449_);
lean_dec(v_a_2448_);
lean_dec_ref(v_a_2447_);
lean_dec(v_a_2446_);
lean_dec_ref(v_e_2445_);
return v_res_2454_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftLeft_declare__96_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_750898588____hygCtx___hyg_27_(){
_start:
{
lean_object* v___x_2476_; lean_object* v___x_2477_; lean_object* v___x_2478_; 
v___x_2476_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftLeft_declare__96___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_750898588____hygCtx___hyg_27_));
v___x_2477_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftLeft_declare__96___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_750898588____hygCtx___hyg_27_));
v___x_2478_ = lean_alloc_closure((void*)(l_Fin_reduceShiftLeft___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinDSimproc(v___x_2476_, v___x_2477_, v___x_2478_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftLeft_declare__96_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_750898588____hygCtx___hyg_27____boxed(lean_object* v_a_2481_){
_start:
{
lean_object* v_res_2482_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftLeft_declare__96_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_750898588____hygCtx___hyg_27_();
v_res_2482_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2482_, 0, _res.v0);
}
return v_res_2482_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceShiftLeft___regBuiltin_Fin_reduceShiftLeft_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_750898588____hygCtx___hyg_29_(void){
_start:
{
lean_object* v___x_2483_; lean_object* v___x_2484_; 
v___x_2483_ = lean_alloc_closure((void*)(l_Fin_reduceShiftLeft___boxed), 9, 0);
v___x_2484_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2484_, 0, v___x_2483_);
return v___x_2484_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceShiftLeft___regBuiltin_Fin_reduceShiftLeft_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_750898588____hygCtx___hyg_29_(){
_start:
{
lean_object* v___x_2486_; uint8_t v___x_2487_; lean_object* v___x_2488_; 
v___x_2486_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftLeft_declare__96___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_750898588____hygCtx___hyg_27_));
v___x_2487_ = 1;
v___x_2488_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceShiftLeft___regBuiltin_Fin_reduceShiftLeft_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_750898588____hygCtx___hyg_29_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceShiftLeft___regBuiltin_Fin_reduceShiftLeft_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_750898588____hygCtx___hyg_29__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceShiftLeft___regBuiltin_Fin_reduceShiftLeft_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_750898588____hygCtx___hyg_29_);
return l_Lean_Meta_Simp_addSimprocBuiltinAttr(v___x_2486_, v___x_2487_, v___x_2488_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceShiftLeft___regBuiltin_Fin_reduceShiftLeft_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_750898588____hygCtx___hyg_29____boxed(lean_object* v_a_2491_){
_start:
{
lean_object* v_res_2492_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceShiftLeft___regBuiltin_Fin_reduceShiftLeft_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_750898588____hygCtx___hyg_29_();
v_res_2492_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2492_, 0, _res.v0);
}
return v_res_2492_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceShiftLeft___regBuiltin_Fin_reduceShiftLeft_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_750898588____hygCtx___hyg_31_(){
_start:
{
lean_object* v___x_2494_; uint8_t v___x_2495_; lean_object* v___x_2496_; 
v___x_2494_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftLeft_declare__96___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_750898588____hygCtx___hyg_27_));
v___x_2495_ = 1;
v___x_2496_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceShiftLeft___regBuiltin_Fin_reduceShiftLeft_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_750898588____hygCtx___hyg_29_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceShiftLeft___regBuiltin_Fin_reduceShiftLeft_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_750898588____hygCtx___hyg_29__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceShiftLeft___regBuiltin_Fin_reduceShiftLeft_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_750898588____hygCtx___hyg_29_);
return l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(v___x_2494_, v___x_2495_, v___x_2496_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceShiftLeft___regBuiltin_Fin_reduceShiftLeft_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_750898588____hygCtx___hyg_31____boxed(lean_object* v_a_2499_){
_start:
{
lean_object* v_res_2500_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceShiftLeft___regBuiltin_Fin_reduceShiftLeft_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_750898588____hygCtx___hyg_31_();
v_res_2500_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2500_, 0, _res.v0);
}
return v_res_2500_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceShiftRight___redArg(lean_object* v_e_2506_, lean_object* v_a_2507_, lean_object* v_a_2508_, lean_object* v_a_2509_, lean_object* v_a_2510_){
_start:
{
lean_object* v___x_2512_; lean_object* v___x_2513_; uint8_t v___x_2514_; 
v___x_2512_ = ((lean_object*)(l_Fin_reduceShiftRight___redArg___closed__2));
v___x_2513_ = lean_unsigned_to_nat(6u);
v___x_2514_ = l_Lean_Expr_isAppOfArity(v_e_2506_, v___x_2512_, v___x_2513_);
if (v___x_2514_ == 0)
{
lean_object* v___x_2515_; uint8_t v_tag_2516_; 
v___x_2515_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_2516_ = 0;
struct lean_results_1 _res = {v___x_2515_, v_tag_2516_};
return _res;
}
else
{
lean_object* v___x_2517_; lean_object* v___x_2518_; lean_object* v___y_2519_; uint8_t v___y_2520_; 
v___x_2517_ = l_Lean_Expr_appFn_x21(v_e_2506_);
v___x_2518_ = l_Lean_Expr_appArg_x21(v___x_2517_);
lean_dec_ref(v___x_2517_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_2518_, v_a_2507_, v_a_2508_, v_a_2509_, v_a_2510_);
v___y_2519_ = _res.v0;
v___y_2520_ = _res.v1;
}
if (v___y_2520_ == 0)
{
if (lean_obj_tag(v___y_2519_) == 1)
{
lean_object* v_val_2521_; lean_object* v___x_2522_; lean_object* v___y_2523_; uint8_t v___y_2524_; 
v_val_2521_ = lean_ctor_get(v___y_2519_, 0);
lean_inc(v_val_2521_);
lean_dec_ref_known(v___y_2519_, 1);
v___x_2522_ = l_Lean_Expr_appArg_x21(v_e_2506_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_2522_, v_a_2507_, v_a_2508_, v_a_2509_, v_a_2510_);
v___y_2523_ = _res.v0;
v___y_2524_ = _res.v1;
}
if (v___y_2524_ == 0)
{
if (lean_obj_tag(v___y_2523_) == 1)
{
lean_object* v_val_2525_; lean_object* v___x_2527_; uint8_t v_isShared_2528_; uint8_t v_isSharedCheck_2554_; 
v_val_2525_ = lean_ctor_get(v___y_2523_, 0);
v_isSharedCheck_2554_ = !lean_is_exclusive(v___y_2523_);
if (v_isSharedCheck_2554_ == 0)
{
v___x_2527_ = v___y_2523_;
v_isShared_2528_ = v_isSharedCheck_2554_;
goto v_resetjp_2526_;
}
else
{
lean_inc(v_val_2525_);
lean_dec(v___y_2523_);
v___x_2527_ = lean_box(0);
v_isShared_2528_ = v_isSharedCheck_2554_;
goto v_resetjp_2526_;
}
v_resetjp_2526_:
{
lean_object* v_n_2529_; lean_object* v_value_2530_; lean_object* v_n_2531_; lean_object* v_value_2532_; uint8_t v___x_2533_; 
v_n_2529_ = lean_ctor_get(v_val_2521_, 0);
lean_inc(v_n_2529_);
v_value_2530_ = lean_ctor_get(v_val_2521_, 1);
lean_inc(v_value_2530_);
lean_dec(v_val_2521_);
v_n_2531_ = lean_ctor_get(v_val_2525_, 0);
lean_inc(v_n_2531_);
v_value_2532_ = lean_ctor_get(v_val_2525_, 1);
lean_inc(v_value_2532_);
lean_dec(v_val_2525_);
v___x_2533_ = lean_nat_dec_eq(v_n_2529_, v_n_2531_);
lean_dec(v_n_2531_);
if (v___x_2533_ == 0)
{
lean_object* v___x_2534_; uint8_t v_tag_2535_; 
lean_dec(v_value_2532_);
lean_dec(v_value_2530_);
lean_dec(v_n_2529_);
lean_del_object(v___x_2527_);
v___x_2534_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_2535_ = 0;
struct lean_results_1 _res = {v___x_2534_, v_tag_2535_};
return _res;
}
else
{
lean_object* v___x_2536_; lean_object* v_r_2537_; lean_object* v___x_2538_; lean_object* v___x_2539_; lean_object* v___x_2540_; lean_object* v___x_2541_; lean_object* v___x_2542_; lean_object* v___x_2543_; lean_object* v___x_2544_; lean_object* v___x_2545_; lean_object* v___x_2546_; lean_object* v___x_2547_; lean_object* v___x_2548_; lean_object* v___x_2549_; lean_object* v___x_2551_; 
v___x_2536_ = l_Fin_shiftRight(v_n_2529_, v_value_2530_, v_value_2532_);
lean_dec(v_value_2532_);
lean_dec(v_value_2530_);
v_r_2537_ = l_Lean_mkRawNatLit(v___x_2536_);
v___x_2538_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6);
v___x_2539_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9);
lean_inc(v_n_2529_);
v___x_2540_ = l_Lean_mkNatLit(v_n_2529_);
lean_inc_ref(v___x_2540_);
v___x_2541_ = l_Lean_Expr_app___override(v___x_2539_, v___x_2540_);
v___x_2542_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12);
v___x_2543_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16);
v___x_2544_ = lean_unsigned_to_nat(1u);
v___x_2545_ = lean_nat_sub(v_n_2529_, v___x_2544_);
lean_dec(v_n_2529_);
v___x_2546_ = l_Lean_mkNatLit(v___x_2545_);
v___x_2547_ = l_Lean_Expr_app___override(v___x_2543_, v___x_2546_);
lean_inc_ref(v_r_2537_);
v___x_2548_ = l_Lean_mkApp3(v___x_2542_, v___x_2540_, v___x_2547_, v_r_2537_);
v___x_2549_ = l_Lean_mkApp3(v___x_2538_, v___x_2541_, v_r_2537_, v___x_2548_);
if (v_isShared_2528_ == 0)
{
lean_ctor_set_tag(v___x_2527_, 0);
lean_ctor_set(v___x_2527_, 0, v___x_2549_);
v___x_2551_ = v___x_2527_;
goto v_reusejp_2550_;
}
else
{
lean_object* v_reuseFailAlloc_2553_; 
v_reuseFailAlloc_2553_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2553_, 0, v___x_2549_);
v___x_2551_ = v_reuseFailAlloc_2553_;
goto v_reusejp_2550_;
}
v_reusejp_2550_:
{
uint8_t v_tag_2552_; 
v_tag_2552_ = 0;
struct lean_results_1 _res = {v___x_2551_, v_tag_2552_};
return _res;
}
}
}
}
else
{
lean_object* v___x_2555_; uint8_t v_tag_2556_; 
lean_dec(v___y_2523_);
lean_dec(v_val_2521_);
v___x_2555_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_2556_ = 0;
struct lean_results_1 _res = {v___x_2555_, v_tag_2556_};
return _res;
}
}
else
{
uint8_t v_tag_2557_; 
lean_dec(v_val_2521_);
v_tag_2557_ = 1;
struct lean_results_1 _res = {v___y_2523_, v_tag_2557_};
return _res;
}
}
else
{
lean_object* v___x_2558_; uint8_t v_tag_2559_; 
lean_dec(v___y_2519_);
v___x_2558_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_2559_ = 0;
struct lean_results_1 _res = {v___x_2558_, v_tag_2559_};
return _res;
}
}
else
{
uint8_t v_tag_2560_; 
v_tag_2560_ = 1;
struct lean_results_1 _res = {v___y_2519_, v_tag_2560_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Fin_reduceShiftRight___redArg___boxed(lean_object* v_e_2561_, lean_object* v_a_2562_, lean_object* v_a_2563_, lean_object* v_a_2564_, lean_object* v_a_2565_, lean_object* v_a_2566_){
_start:
{
lean_object* v_res_2567_; 
{
struct lean_results_1 _res = l_Fin_reduceShiftRight___redArg(v_e_2561_, v_a_2562_, v_a_2563_, v_a_2564_, v_a_2565_);
v_res_2567_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2567_, 0, _res.v0);
}
lean_dec(v_a_2565_);
lean_dec_ref(v_a_2564_);
lean_dec(v_a_2563_);
lean_dec_ref(v_a_2562_);
lean_dec_ref(v_e_2561_);
return v_res_2567_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceShiftRight(lean_object* v_e_2568_, lean_object* v_a_2569_, lean_object* v_a_2570_, lean_object* v_a_2571_, lean_object* v_a_2572_, lean_object* v_a_2573_, lean_object* v_a_2574_, lean_object* v_a_2575_){
_start:
{
return l_Fin_reduceShiftRight___redArg(v_e_2568_, v_a_2572_, v_a_2573_, v_a_2574_, v_a_2575_);
}
}
LEAN_EXPORT lean_object* l_Fin_reduceShiftRight___boxed(lean_object* v_e_2579_, lean_object* v_a_2580_, lean_object* v_a_2581_, lean_object* v_a_2582_, lean_object* v_a_2583_, lean_object* v_a_2584_, lean_object* v_a_2585_, lean_object* v_a_2586_, lean_object* v_a_2587_){
_start:
{
lean_object* v_res_2588_; 
{
struct lean_results_1 _res = l_Fin_reduceShiftRight(v_e_2579_, v_a_2580_, v_a_2581_, v_a_2582_, v_a_2583_, v_a_2584_, v_a_2585_, v_a_2586_);
v_res_2588_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2588_, 0, _res.v0);
}
lean_dec(v_a_2586_);
lean_dec_ref(v_a_2585_);
lean_dec(v_a_2584_);
lean_dec_ref(v_a_2583_);
lean_dec(v_a_2582_);
lean_dec_ref(v_a_2581_);
lean_dec(v_a_2580_);
lean_dec_ref(v_e_2579_);
return v_res_2588_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftRight_declare__101_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4137178727____hygCtx___hyg_27_(){
_start:
{
lean_object* v___x_2610_; lean_object* v___x_2611_; lean_object* v___x_2612_; 
v___x_2610_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftRight_declare__101___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4137178727____hygCtx___hyg_27_));
v___x_2611_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftRight_declare__101___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4137178727____hygCtx___hyg_27_));
v___x_2612_ = lean_alloc_closure((void*)(l_Fin_reduceShiftRight___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinDSimproc(v___x_2610_, v___x_2611_, v___x_2612_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftRight_declare__101_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4137178727____hygCtx___hyg_27____boxed(lean_object* v_a_2615_){
_start:
{
lean_object* v_res_2616_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftRight_declare__101_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4137178727____hygCtx___hyg_27_();
v_res_2616_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2616_, 0, _res.v0);
}
return v_res_2616_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceShiftRight___regBuiltin_Fin_reduceShiftRight_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4137178727____hygCtx___hyg_29_(void){
_start:
{
lean_object* v___x_2617_; lean_object* v___x_2618_; 
v___x_2617_ = lean_alloc_closure((void*)(l_Fin_reduceShiftRight___boxed), 9, 0);
v___x_2618_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2618_, 0, v___x_2617_);
return v___x_2618_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceShiftRight___regBuiltin_Fin_reduceShiftRight_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4137178727____hygCtx___hyg_29_(){
_start:
{
lean_object* v___x_2620_; uint8_t v___x_2621_; lean_object* v___x_2622_; 
v___x_2620_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftRight_declare__101___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4137178727____hygCtx___hyg_27_));
v___x_2621_ = 1;
v___x_2622_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceShiftRight___regBuiltin_Fin_reduceShiftRight_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4137178727____hygCtx___hyg_29_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceShiftRight___regBuiltin_Fin_reduceShiftRight_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4137178727____hygCtx___hyg_29__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceShiftRight___regBuiltin_Fin_reduceShiftRight_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4137178727____hygCtx___hyg_29_);
return l_Lean_Meta_Simp_addSimprocBuiltinAttr(v___x_2620_, v___x_2621_, v___x_2622_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceShiftRight___regBuiltin_Fin_reduceShiftRight_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4137178727____hygCtx___hyg_29____boxed(lean_object* v_a_2625_){
_start:
{
lean_object* v_res_2626_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceShiftRight___regBuiltin_Fin_reduceShiftRight_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4137178727____hygCtx___hyg_29_();
v_res_2626_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2626_, 0, _res.v0);
}
return v_res_2626_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceShiftRight___regBuiltin_Fin_reduceShiftRight_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4137178727____hygCtx___hyg_31_(){
_start:
{
lean_object* v___x_2628_; uint8_t v___x_2629_; lean_object* v___x_2630_; 
v___x_2628_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftRight_declare__101___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4137178727____hygCtx___hyg_27_));
v___x_2629_ = 1;
v___x_2630_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceShiftRight___regBuiltin_Fin_reduceShiftRight_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4137178727____hygCtx___hyg_29_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceShiftRight___regBuiltin_Fin_reduceShiftRight_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4137178727____hygCtx___hyg_29__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceShiftRight___regBuiltin_Fin_reduceShiftRight_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4137178727____hygCtx___hyg_29_);
return l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(v___x_2628_, v___x_2629_, v___x_2630_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceShiftRight___regBuiltin_Fin_reduceShiftRight_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4137178727____hygCtx___hyg_31____boxed(lean_object* v_a_2633_){
_start:
{
lean_object* v_res_2634_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceShiftRight___regBuiltin_Fin_reduceShiftRight_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4137178727____hygCtx___hyg_31_();
v_res_2634_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2634_, 0, _res.v0);
}
return v_res_2634_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceLT___redArg(lean_object* v_e_2640_, lean_object* v_a_2641_, lean_object* v_a_2642_, lean_object* v_a_2643_, lean_object* v_a_2644_){
_start:
{
lean_object* v___x_2646_; lean_object* v___x_2647_; uint8_t v___x_2648_; 
v___x_2646_ = ((lean_object*)(l_Fin_reduceLT___redArg___closed__2));
v___x_2647_ = lean_unsigned_to_nat(4u);
v___x_2648_ = l_Lean_Expr_isAppOfArity(v_e_2640_, v___x_2646_, v___x_2647_);
if (v___x_2648_ == 0)
{
lean_object* v___x_2649_; uint8_t v_tag_2650_; 
lean_dec_ref(v_e_2640_);
v___x_2649_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBinPred___redArg___closed__0));
v_tag_2650_ = 0;
struct lean_results_1 _res = {v___x_2649_, v_tag_2650_};
return _res;
}
else
{
lean_object* v___x_2651_; lean_object* v___x_2652_; lean_object* v___y_2653_; uint8_t v___y_2654_; 
v___x_2651_ = l_Lean_Expr_appFn_x21(v_e_2640_);
v___x_2652_ = l_Lean_Expr_appArg_x21(v___x_2651_);
lean_dec_ref(v___x_2651_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_2652_, v_a_2641_, v_a_2642_, v_a_2643_, v_a_2644_);
v___y_2653_ = _res.v0;
v___y_2654_ = _res.v1;
}
if (v___y_2654_ == 0)
{
if (lean_obj_tag(v___y_2653_) == 1)
{
lean_object* v_val_2655_; lean_object* v___x_2656_; lean_object* v___y_2657_; uint8_t v___y_2658_; 
v_val_2655_ = lean_ctor_get(v___y_2653_, 0);
lean_inc(v_val_2655_);
lean_dec_ref_known(v___y_2653_, 1);
v___x_2656_ = l_Lean_Expr_appArg_x21(v_e_2640_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_2656_, v_a_2641_, v_a_2642_, v_a_2643_, v_a_2644_);
v___y_2657_ = _res.v0;
v___y_2658_ = _res.v1;
}
if (v___y_2658_ == 0)
{
if (lean_obj_tag(v___y_2657_) == 1)
{
lean_object* v_val_2659_; lean_object* v_value_2660_; lean_object* v_value_2661_; uint8_t v___x_2662_; 
v_val_2659_ = lean_ctor_get(v___y_2657_, 0);
lean_inc(v_val_2659_);
lean_dec_ref_known(v___y_2657_, 1);
v_value_2660_ = lean_ctor_get(v_val_2655_, 1);
lean_inc(v_value_2660_);
lean_dec(v_val_2655_);
v_value_2661_ = lean_ctor_get(v_val_2659_, 1);
lean_inc(v_value_2661_);
lean_dec(v_val_2659_);
v___x_2662_ = lean_nat_dec_lt(v_value_2660_, v_value_2661_);
lean_dec(v_value_2661_);
lean_dec(v_value_2660_);
return l_Lean_Meta_Simp_evalPropStep___redArg(v_e_2640_, v___x_2662_, v_a_2641_, v_a_2642_, v_a_2643_, v_a_2644_);
}
else
{
lean_object* v___x_2665_; uint8_t v_tag_2666_; 
lean_dec(v___y_2657_);
lean_dec(v_val_2655_);
lean_dec_ref(v_e_2640_);
v___x_2665_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBinPred___redArg___closed__0));
v_tag_2666_ = 0;
struct lean_results_1 _res = {v___x_2665_, v_tag_2666_};
return _res;
}
}
else
{
uint8_t v_tag_2667_; 
lean_dec(v_val_2655_);
lean_dec_ref(v_e_2640_);
v_tag_2667_ = 1;
struct lean_results_1 _res = {v___y_2657_, v_tag_2667_};
return _res;
}
}
else
{
lean_object* v___x_2668_; uint8_t v_tag_2669_; 
lean_dec(v___y_2653_);
lean_dec_ref(v_e_2640_);
v___x_2668_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBinPred___redArg___closed__0));
v_tag_2669_ = 0;
struct lean_results_1 _res = {v___x_2668_, v_tag_2669_};
return _res;
}
}
else
{
uint8_t v_tag_2670_; 
lean_dec_ref(v_e_2640_);
v_tag_2670_ = 1;
struct lean_results_1 _res = {v___y_2653_, v_tag_2670_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Fin_reduceLT___redArg___boxed(lean_object* v_e_2671_, lean_object* v_a_2672_, lean_object* v_a_2673_, lean_object* v_a_2674_, lean_object* v_a_2675_, lean_object* v_a_2676_){
_start:
{
lean_object* v_res_2677_; 
{
struct lean_results_1 _res = l_Fin_reduceLT___redArg(v_e_2671_, v_a_2672_, v_a_2673_, v_a_2674_, v_a_2675_);
v_res_2677_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2677_, 0, _res.v0);
}
lean_dec(v_a_2675_);
lean_dec_ref(v_a_2674_);
lean_dec(v_a_2673_);
lean_dec_ref(v_a_2672_);
return v_res_2677_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceLT(lean_object* v_e_2678_, lean_object* v_a_2679_, lean_object* v_a_2680_, lean_object* v_a_2681_, lean_object* v_a_2682_, lean_object* v_a_2683_, lean_object* v_a_2684_, lean_object* v_a_2685_){
_start:
{
return l_Fin_reduceLT___redArg(v_e_2678_, v_a_2682_, v_a_2683_, v_a_2684_, v_a_2685_);
}
}
LEAN_EXPORT lean_object* l_Fin_reduceLT___boxed(lean_object* v_e_2689_, lean_object* v_a_2690_, lean_object* v_a_2691_, lean_object* v_a_2692_, lean_object* v_a_2693_, lean_object* v_a_2694_, lean_object* v_a_2695_, lean_object* v_a_2696_, lean_object* v_a_2697_){
_start:
{
lean_object* v_res_2698_; 
{
struct lean_results_1 _res = l_Fin_reduceLT(v_e_2689_, v_a_2690_, v_a_2691_, v_a_2692_, v_a_2693_, v_a_2694_, v_a_2695_, v_a_2696_);
v_res_2698_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2698_, 0, _res.v0);
}
lean_dec(v_a_2696_);
lean_dec_ref(v_a_2695_);
lean_dec(v_a_2694_);
lean_dec_ref(v_a_2693_);
lean_dec(v_a_2692_);
lean_dec_ref(v_a_2691_);
lean_dec(v_a_2690_);
return v_res_2698_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLT_declare__106_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_28_(){
_start:
{
lean_object* v___x_2718_; lean_object* v___x_2719_; lean_object* v___x_2720_; 
v___x_2718_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLT_declare__106___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_28_));
v___x_2719_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLT_declare__106___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_28_));
v___x_2720_ = lean_alloc_closure((void*)(l_Fin_reduceLT___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinSimproc(v___x_2718_, v___x_2719_, v___x_2720_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLT_declare__106_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_28____boxed(lean_object* v_a_2723_){
_start:
{
lean_object* v_res_2724_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLT_declare__106_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_28_();
v_res_2724_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2724_, 0, _res.v0);
}
return v_res_2724_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLT___regBuiltin_Fin_reduceLT_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_30_(void){
_start:
{
lean_object* v___x_2725_; lean_object* v___x_2726_; 
v___x_2725_ = lean_alloc_closure((void*)(l_Fin_reduceLT___boxed), 9, 0);
v___x_2726_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2726_, 0, v___x_2725_);
return v___x_2726_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLT___regBuiltin_Fin_reduceLT_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_30_(){
_start:
{
lean_object* v___x_2728_; uint8_t v___x_2729_; lean_object* v___x_2730_; 
v___x_2728_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLT_declare__106___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_28_));
v___x_2729_ = 1;
v___x_2730_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLT___regBuiltin_Fin_reduceLT_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_30_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLT___regBuiltin_Fin_reduceLT_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_30__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLT___regBuiltin_Fin_reduceLT_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_30_);
return l_Lean_Meta_Simp_addSimprocBuiltinAttr(v___x_2728_, v___x_2729_, v___x_2730_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLT___regBuiltin_Fin_reduceLT_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_30____boxed(lean_object* v_a_2733_){
_start:
{
lean_object* v_res_2734_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLT___regBuiltin_Fin_reduceLT_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_30_();
v_res_2734_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2734_, 0, _res.v0);
}
return v_res_2734_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLT___regBuiltin_Fin_reduceLT_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_32_(){
_start:
{
lean_object* v___x_2736_; uint8_t v___x_2737_; lean_object* v___x_2738_; 
v___x_2736_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLT_declare__106___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_28_));
v___x_2737_ = 1;
v___x_2738_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLT___regBuiltin_Fin_reduceLT_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_30_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLT___regBuiltin_Fin_reduceLT_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_30__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLT___regBuiltin_Fin_reduceLT_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_30_);
return l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(v___x_2736_, v___x_2737_, v___x_2738_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLT___regBuiltin_Fin_reduceLT_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_32____boxed(lean_object* v_a_2741_){
_start:
{
lean_object* v_res_2742_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLT___regBuiltin_Fin_reduceLT_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_32_();
v_res_2742_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2742_, 0, _res.v0);
}
return v_res_2742_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceLE___redArg(lean_object* v_e_2748_, lean_object* v_a_2749_, lean_object* v_a_2750_, lean_object* v_a_2751_, lean_object* v_a_2752_){
_start:
{
lean_object* v___x_2754_; lean_object* v___x_2755_; uint8_t v___x_2756_; 
v___x_2754_ = ((lean_object*)(l_Fin_reduceLE___redArg___closed__2));
v___x_2755_ = lean_unsigned_to_nat(4u);
v___x_2756_ = l_Lean_Expr_isAppOfArity(v_e_2748_, v___x_2754_, v___x_2755_);
if (v___x_2756_ == 0)
{
lean_object* v___x_2757_; uint8_t v_tag_2758_; 
lean_dec_ref(v_e_2748_);
v___x_2757_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBinPred___redArg___closed__0));
v_tag_2758_ = 0;
struct lean_results_1 _res = {v___x_2757_, v_tag_2758_};
return _res;
}
else
{
lean_object* v___x_2759_; lean_object* v___x_2760_; lean_object* v___y_2761_; uint8_t v___y_2762_; 
v___x_2759_ = l_Lean_Expr_appFn_x21(v_e_2748_);
v___x_2760_ = l_Lean_Expr_appArg_x21(v___x_2759_);
lean_dec_ref(v___x_2759_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_2760_, v_a_2749_, v_a_2750_, v_a_2751_, v_a_2752_);
v___y_2761_ = _res.v0;
v___y_2762_ = _res.v1;
}
if (v___y_2762_ == 0)
{
if (lean_obj_tag(v___y_2761_) == 1)
{
lean_object* v_val_2763_; lean_object* v___x_2764_; lean_object* v___y_2765_; uint8_t v___y_2766_; 
v_val_2763_ = lean_ctor_get(v___y_2761_, 0);
lean_inc(v_val_2763_);
lean_dec_ref_known(v___y_2761_, 1);
v___x_2764_ = l_Lean_Expr_appArg_x21(v_e_2748_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_2764_, v_a_2749_, v_a_2750_, v_a_2751_, v_a_2752_);
v___y_2765_ = _res.v0;
v___y_2766_ = _res.v1;
}
if (v___y_2766_ == 0)
{
if (lean_obj_tag(v___y_2765_) == 1)
{
lean_object* v_val_2767_; lean_object* v_value_2768_; lean_object* v_value_2769_; uint8_t v___x_2770_; 
v_val_2767_ = lean_ctor_get(v___y_2765_, 0);
lean_inc(v_val_2767_);
lean_dec_ref_known(v___y_2765_, 1);
v_value_2768_ = lean_ctor_get(v_val_2763_, 1);
lean_inc(v_value_2768_);
lean_dec(v_val_2763_);
v_value_2769_ = lean_ctor_get(v_val_2767_, 1);
lean_inc(v_value_2769_);
lean_dec(v_val_2767_);
v___x_2770_ = lean_nat_dec_le(v_value_2768_, v_value_2769_);
lean_dec(v_value_2769_);
lean_dec(v_value_2768_);
return l_Lean_Meta_Simp_evalPropStep___redArg(v_e_2748_, v___x_2770_, v_a_2749_, v_a_2750_, v_a_2751_, v_a_2752_);
}
else
{
lean_object* v___x_2773_; uint8_t v_tag_2774_; 
lean_dec(v___y_2765_);
lean_dec(v_val_2763_);
lean_dec_ref(v_e_2748_);
v___x_2773_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBinPred___redArg___closed__0));
v_tag_2774_ = 0;
struct lean_results_1 _res = {v___x_2773_, v_tag_2774_};
return _res;
}
}
else
{
uint8_t v_tag_2775_; 
lean_dec(v_val_2763_);
lean_dec_ref(v_e_2748_);
v_tag_2775_ = 1;
struct lean_results_1 _res = {v___y_2765_, v_tag_2775_};
return _res;
}
}
else
{
lean_object* v___x_2776_; uint8_t v_tag_2777_; 
lean_dec(v___y_2761_);
lean_dec_ref(v_e_2748_);
v___x_2776_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBinPred___redArg___closed__0));
v_tag_2777_ = 0;
struct lean_results_1 _res = {v___x_2776_, v_tag_2777_};
return _res;
}
}
else
{
uint8_t v_tag_2778_; 
lean_dec_ref(v_e_2748_);
v_tag_2778_ = 1;
struct lean_results_1 _res = {v___y_2761_, v_tag_2778_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Fin_reduceLE___redArg___boxed(lean_object* v_e_2779_, lean_object* v_a_2780_, lean_object* v_a_2781_, lean_object* v_a_2782_, lean_object* v_a_2783_, lean_object* v_a_2784_){
_start:
{
lean_object* v_res_2785_; 
{
struct lean_results_1 _res = l_Fin_reduceLE___redArg(v_e_2779_, v_a_2780_, v_a_2781_, v_a_2782_, v_a_2783_);
v_res_2785_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2785_, 0, _res.v0);
}
lean_dec(v_a_2783_);
lean_dec_ref(v_a_2782_);
lean_dec(v_a_2781_);
lean_dec_ref(v_a_2780_);
return v_res_2785_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceLE(lean_object* v_e_2786_, lean_object* v_a_2787_, lean_object* v_a_2788_, lean_object* v_a_2789_, lean_object* v_a_2790_, lean_object* v_a_2791_, lean_object* v_a_2792_, lean_object* v_a_2793_){
_start:
{
return l_Fin_reduceLE___redArg(v_e_2786_, v_a_2790_, v_a_2791_, v_a_2792_, v_a_2793_);
}
}
LEAN_EXPORT lean_object* l_Fin_reduceLE___boxed(lean_object* v_e_2797_, lean_object* v_a_2798_, lean_object* v_a_2799_, lean_object* v_a_2800_, lean_object* v_a_2801_, lean_object* v_a_2802_, lean_object* v_a_2803_, lean_object* v_a_2804_, lean_object* v_a_2805_){
_start:
{
lean_object* v_res_2806_; 
{
struct lean_results_1 _res = l_Fin_reduceLE(v_e_2797_, v_a_2798_, v_a_2799_, v_a_2800_, v_a_2801_, v_a_2802_, v_a_2803_, v_a_2804_);
v_res_2806_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2806_, 0, _res.v0);
}
lean_dec(v_a_2804_);
lean_dec_ref(v_a_2803_);
lean_dec(v_a_2802_);
lean_dec_ref(v_a_2801_);
lean_dec(v_a_2800_);
lean_dec_ref(v_a_2799_);
lean_dec(v_a_2798_);
return v_res_2806_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLE_declare__111_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_28_(){
_start:
{
lean_object* v___x_2826_; lean_object* v___x_2827_; lean_object* v___x_2828_; 
v___x_2826_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLE_declare__111___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_28_));
v___x_2827_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLE_declare__111___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_28_));
v___x_2828_ = lean_alloc_closure((void*)(l_Fin_reduceLE___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinSimproc(v___x_2826_, v___x_2827_, v___x_2828_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLE_declare__111_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_28____boxed(lean_object* v_a_2831_){
_start:
{
lean_object* v_res_2832_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLE_declare__111_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_28_();
v_res_2832_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2832_, 0, _res.v0);
}
return v_res_2832_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLE___regBuiltin_Fin_reduceLE_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_30_(void){
_start:
{
lean_object* v___x_2833_; lean_object* v___x_2834_; 
v___x_2833_ = lean_alloc_closure((void*)(l_Fin_reduceLE___boxed), 9, 0);
v___x_2834_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2834_, 0, v___x_2833_);
return v___x_2834_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLE___regBuiltin_Fin_reduceLE_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_30_(){
_start:
{
lean_object* v___x_2836_; uint8_t v___x_2837_; lean_object* v___x_2838_; 
v___x_2836_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLE_declare__111___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_28_));
v___x_2837_ = 1;
v___x_2838_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLE___regBuiltin_Fin_reduceLE_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_30_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLE___regBuiltin_Fin_reduceLE_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_30__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLE___regBuiltin_Fin_reduceLE_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_30_);
return l_Lean_Meta_Simp_addSimprocBuiltinAttr(v___x_2836_, v___x_2837_, v___x_2838_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLE___regBuiltin_Fin_reduceLE_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_30____boxed(lean_object* v_a_2841_){
_start:
{
lean_object* v_res_2842_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLE___regBuiltin_Fin_reduceLE_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_30_();
v_res_2842_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2842_, 0, _res.v0);
}
return v_res_2842_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLE___regBuiltin_Fin_reduceLE_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_32_(){
_start:
{
lean_object* v___x_2844_; uint8_t v___x_2845_; lean_object* v___x_2846_; 
v___x_2844_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLE_declare__111___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_28_));
v___x_2845_ = 1;
v___x_2846_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLE___regBuiltin_Fin_reduceLE_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_30_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLE___regBuiltin_Fin_reduceLE_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_30__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLE___regBuiltin_Fin_reduceLE_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_30_);
return l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(v___x_2844_, v___x_2845_, v___x_2846_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLE___regBuiltin_Fin_reduceLE_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_32____boxed(lean_object* v_a_2849_){
_start:
{
lean_object* v_res_2850_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLE___regBuiltin_Fin_reduceLE_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_32_();
v_res_2850_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2850_, 0, _res.v0);
}
return v_res_2850_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceGT___redArg(lean_object* v_e_2856_, lean_object* v_a_2857_, lean_object* v_a_2858_, lean_object* v_a_2859_, lean_object* v_a_2860_){
_start:
{
lean_object* v___x_2862_; lean_object* v___x_2863_; uint8_t v___x_2864_; 
v___x_2862_ = ((lean_object*)(l_Fin_reduceGT___redArg___closed__2));
v___x_2863_ = lean_unsigned_to_nat(4u);
v___x_2864_ = l_Lean_Expr_isAppOfArity(v_e_2856_, v___x_2862_, v___x_2863_);
if (v___x_2864_ == 0)
{
lean_object* v___x_2865_; uint8_t v_tag_2866_; 
lean_dec_ref(v_e_2856_);
v___x_2865_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBinPred___redArg___closed__0));
v_tag_2866_ = 0;
struct lean_results_1 _res = {v___x_2865_, v_tag_2866_};
return _res;
}
else
{
lean_object* v___x_2867_; lean_object* v___x_2868_; lean_object* v___y_2869_; uint8_t v___y_2870_; 
v___x_2867_ = l_Lean_Expr_appFn_x21(v_e_2856_);
v___x_2868_ = l_Lean_Expr_appArg_x21(v___x_2867_);
lean_dec_ref(v___x_2867_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_2868_, v_a_2857_, v_a_2858_, v_a_2859_, v_a_2860_);
v___y_2869_ = _res.v0;
v___y_2870_ = _res.v1;
}
if (v___y_2870_ == 0)
{
if (lean_obj_tag(v___y_2869_) == 1)
{
lean_object* v_val_2871_; lean_object* v___x_2872_; lean_object* v___y_2873_; uint8_t v___y_2874_; 
v_val_2871_ = lean_ctor_get(v___y_2869_, 0);
lean_inc(v_val_2871_);
lean_dec_ref_known(v___y_2869_, 1);
v___x_2872_ = l_Lean_Expr_appArg_x21(v_e_2856_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_2872_, v_a_2857_, v_a_2858_, v_a_2859_, v_a_2860_);
v___y_2873_ = _res.v0;
v___y_2874_ = _res.v1;
}
if (v___y_2874_ == 0)
{
if (lean_obj_tag(v___y_2873_) == 1)
{
lean_object* v_val_2875_; lean_object* v_value_2876_; lean_object* v_value_2877_; uint8_t v___x_2878_; 
v_val_2875_ = lean_ctor_get(v___y_2873_, 0);
lean_inc(v_val_2875_);
lean_dec_ref_known(v___y_2873_, 1);
v_value_2876_ = lean_ctor_get(v_val_2871_, 1);
lean_inc(v_value_2876_);
lean_dec(v_val_2871_);
v_value_2877_ = lean_ctor_get(v_val_2875_, 1);
lean_inc(v_value_2877_);
lean_dec(v_val_2875_);
v___x_2878_ = lean_nat_dec_lt(v_value_2877_, v_value_2876_);
lean_dec(v_value_2876_);
lean_dec(v_value_2877_);
return l_Lean_Meta_Simp_evalPropStep___redArg(v_e_2856_, v___x_2878_, v_a_2857_, v_a_2858_, v_a_2859_, v_a_2860_);
}
else
{
lean_object* v___x_2881_; uint8_t v_tag_2882_; 
lean_dec(v___y_2873_);
lean_dec(v_val_2871_);
lean_dec_ref(v_e_2856_);
v___x_2881_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBinPred___redArg___closed__0));
v_tag_2882_ = 0;
struct lean_results_1 _res = {v___x_2881_, v_tag_2882_};
return _res;
}
}
else
{
uint8_t v_tag_2883_; 
lean_dec(v_val_2871_);
lean_dec_ref(v_e_2856_);
v_tag_2883_ = 1;
struct lean_results_1 _res = {v___y_2873_, v_tag_2883_};
return _res;
}
}
else
{
lean_object* v___x_2884_; uint8_t v_tag_2885_; 
lean_dec(v___y_2869_);
lean_dec_ref(v_e_2856_);
v___x_2884_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBinPred___redArg___closed__0));
v_tag_2885_ = 0;
struct lean_results_1 _res = {v___x_2884_, v_tag_2885_};
return _res;
}
}
else
{
uint8_t v_tag_2886_; 
lean_dec_ref(v_e_2856_);
v_tag_2886_ = 1;
struct lean_results_1 _res = {v___y_2869_, v_tag_2886_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Fin_reduceGT___redArg___boxed(lean_object* v_e_2887_, lean_object* v_a_2888_, lean_object* v_a_2889_, lean_object* v_a_2890_, lean_object* v_a_2891_, lean_object* v_a_2892_){
_start:
{
lean_object* v_res_2893_; 
{
struct lean_results_1 _res = l_Fin_reduceGT___redArg(v_e_2887_, v_a_2888_, v_a_2889_, v_a_2890_, v_a_2891_);
v_res_2893_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2893_, 0, _res.v0);
}
lean_dec(v_a_2891_);
lean_dec_ref(v_a_2890_);
lean_dec(v_a_2889_);
lean_dec_ref(v_a_2888_);
return v_res_2893_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceGT(lean_object* v_e_2894_, lean_object* v_a_2895_, lean_object* v_a_2896_, lean_object* v_a_2897_, lean_object* v_a_2898_, lean_object* v_a_2899_, lean_object* v_a_2900_, lean_object* v_a_2901_){
_start:
{
return l_Fin_reduceGT___redArg(v_e_2894_, v_a_2898_, v_a_2899_, v_a_2900_, v_a_2901_);
}
}
LEAN_EXPORT lean_object* l_Fin_reduceGT___boxed(lean_object* v_e_2905_, lean_object* v_a_2906_, lean_object* v_a_2907_, lean_object* v_a_2908_, lean_object* v_a_2909_, lean_object* v_a_2910_, lean_object* v_a_2911_, lean_object* v_a_2912_, lean_object* v_a_2913_){
_start:
{
lean_object* v_res_2914_; 
{
struct lean_results_1 _res = l_Fin_reduceGT(v_e_2905_, v_a_2906_, v_a_2907_, v_a_2908_, v_a_2909_, v_a_2910_, v_a_2911_, v_a_2912_);
v_res_2914_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2914_, 0, _res.v0);
}
lean_dec(v_a_2912_);
lean_dec_ref(v_a_2911_);
lean_dec(v_a_2910_);
lean_dec_ref(v_a_2909_);
lean_dec(v_a_2908_);
lean_dec_ref(v_a_2907_);
lean_dec(v_a_2906_);
return v_res_2914_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceGT_declare__116_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3563392524____hygCtx___hyg_28_(){
_start:
{
lean_object* v___x_2920_; lean_object* v___x_2921_; lean_object* v___x_2922_; 
v___x_2920_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceGT_declare__116___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3563392524____hygCtx___hyg_28_));
v___x_2921_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLT_declare__106___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_28_));
v___x_2922_ = lean_alloc_closure((void*)(l_Fin_reduceGT___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinSimproc(v___x_2920_, v___x_2921_, v___x_2922_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceGT_declare__116_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3563392524____hygCtx___hyg_28____boxed(lean_object* v_a_2925_){
_start:
{
lean_object* v_res_2926_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceGT_declare__116_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3563392524____hygCtx___hyg_28_();
v_res_2926_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2926_, 0, _res.v0);
}
return v_res_2926_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceGT___regBuiltin_Fin_reduceGT_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3563392524____hygCtx___hyg_30_(void){
_start:
{
lean_object* v___x_2927_; lean_object* v___x_2928_; 
v___x_2927_ = lean_alloc_closure((void*)(l_Fin_reduceGT___boxed), 9, 0);
v___x_2928_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2928_, 0, v___x_2927_);
return v___x_2928_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceGT___regBuiltin_Fin_reduceGT_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3563392524____hygCtx___hyg_30_(){
_start:
{
lean_object* v___x_2930_; uint8_t v___x_2931_; lean_object* v___x_2932_; 
v___x_2930_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceGT_declare__116___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3563392524____hygCtx___hyg_28_));
v___x_2931_ = 1;
v___x_2932_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceGT___regBuiltin_Fin_reduceGT_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3563392524____hygCtx___hyg_30_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceGT___regBuiltin_Fin_reduceGT_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3563392524____hygCtx___hyg_30__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceGT___regBuiltin_Fin_reduceGT_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3563392524____hygCtx___hyg_30_);
return l_Lean_Meta_Simp_addSimprocBuiltinAttr(v___x_2930_, v___x_2931_, v___x_2932_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceGT___regBuiltin_Fin_reduceGT_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3563392524____hygCtx___hyg_30____boxed(lean_object* v_a_2935_){
_start:
{
lean_object* v_res_2936_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceGT___regBuiltin_Fin_reduceGT_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3563392524____hygCtx___hyg_30_();
v_res_2936_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2936_, 0, _res.v0);
}
return v_res_2936_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceGT___regBuiltin_Fin_reduceGT_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3563392524____hygCtx___hyg_32_(){
_start:
{
lean_object* v___x_2938_; uint8_t v___x_2939_; lean_object* v___x_2940_; 
v___x_2938_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceGT_declare__116___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3563392524____hygCtx___hyg_28_));
v___x_2939_ = 1;
v___x_2940_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceGT___regBuiltin_Fin_reduceGT_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3563392524____hygCtx___hyg_30_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceGT___regBuiltin_Fin_reduceGT_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3563392524____hygCtx___hyg_30__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceGT___regBuiltin_Fin_reduceGT_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3563392524____hygCtx___hyg_30_);
return l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(v___x_2938_, v___x_2939_, v___x_2940_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceGT___regBuiltin_Fin_reduceGT_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3563392524____hygCtx___hyg_32____boxed(lean_object* v_a_2943_){
_start:
{
lean_object* v_res_2944_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceGT___regBuiltin_Fin_reduceGT_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3563392524____hygCtx___hyg_32_();
v_res_2944_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2944_, 0, _res.v0);
}
return v_res_2944_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceGE___redArg(lean_object* v_e_2950_, lean_object* v_a_2951_, lean_object* v_a_2952_, lean_object* v_a_2953_, lean_object* v_a_2954_){
_start:
{
lean_object* v___x_2956_; lean_object* v___x_2957_; uint8_t v___x_2958_; 
v___x_2956_ = ((lean_object*)(l_Fin_reduceGE___redArg___closed__2));
v___x_2957_ = lean_unsigned_to_nat(4u);
v___x_2958_ = l_Lean_Expr_isAppOfArity(v_e_2950_, v___x_2956_, v___x_2957_);
if (v___x_2958_ == 0)
{
lean_object* v___x_2959_; uint8_t v_tag_2960_; 
lean_dec_ref(v_e_2950_);
v___x_2959_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBinPred___redArg___closed__0));
v_tag_2960_ = 0;
struct lean_results_1 _res = {v___x_2959_, v_tag_2960_};
return _res;
}
else
{
lean_object* v___x_2961_; lean_object* v___x_2962_; lean_object* v___y_2963_; uint8_t v___y_2964_; 
v___x_2961_ = l_Lean_Expr_appFn_x21(v_e_2950_);
v___x_2962_ = l_Lean_Expr_appArg_x21(v___x_2961_);
lean_dec_ref(v___x_2961_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_2962_, v_a_2951_, v_a_2952_, v_a_2953_, v_a_2954_);
v___y_2963_ = _res.v0;
v___y_2964_ = _res.v1;
}
if (v___y_2964_ == 0)
{
if (lean_obj_tag(v___y_2963_) == 1)
{
lean_object* v_val_2965_; lean_object* v___x_2966_; lean_object* v___y_2967_; uint8_t v___y_2968_; 
v_val_2965_ = lean_ctor_get(v___y_2963_, 0);
lean_inc(v_val_2965_);
lean_dec_ref_known(v___y_2963_, 1);
v___x_2966_ = l_Lean_Expr_appArg_x21(v_e_2950_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_2966_, v_a_2951_, v_a_2952_, v_a_2953_, v_a_2954_);
v___y_2967_ = _res.v0;
v___y_2968_ = _res.v1;
}
if (v___y_2968_ == 0)
{
if (lean_obj_tag(v___y_2967_) == 1)
{
lean_object* v_val_2969_; lean_object* v_value_2970_; lean_object* v_value_2971_; uint8_t v___x_2972_; 
v_val_2969_ = lean_ctor_get(v___y_2967_, 0);
lean_inc(v_val_2969_);
lean_dec_ref_known(v___y_2967_, 1);
v_value_2970_ = lean_ctor_get(v_val_2965_, 1);
lean_inc(v_value_2970_);
lean_dec(v_val_2965_);
v_value_2971_ = lean_ctor_get(v_val_2969_, 1);
lean_inc(v_value_2971_);
lean_dec(v_val_2969_);
v___x_2972_ = lean_nat_dec_le(v_value_2971_, v_value_2970_);
lean_dec(v_value_2970_);
lean_dec(v_value_2971_);
return l_Lean_Meta_Simp_evalPropStep___redArg(v_e_2950_, v___x_2972_, v_a_2951_, v_a_2952_, v_a_2953_, v_a_2954_);
}
else
{
lean_object* v___x_2975_; uint8_t v_tag_2976_; 
lean_dec(v___y_2967_);
lean_dec(v_val_2965_);
lean_dec_ref(v_e_2950_);
v___x_2975_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBinPred___redArg___closed__0));
v_tag_2976_ = 0;
struct lean_results_1 _res = {v___x_2975_, v_tag_2976_};
return _res;
}
}
else
{
uint8_t v_tag_2977_; 
lean_dec(v_val_2965_);
lean_dec_ref(v_e_2950_);
v_tag_2977_ = 1;
struct lean_results_1 _res = {v___y_2967_, v_tag_2977_};
return _res;
}
}
else
{
lean_object* v___x_2978_; uint8_t v_tag_2979_; 
lean_dec(v___y_2963_);
lean_dec_ref(v_e_2950_);
v___x_2978_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBinPred___redArg___closed__0));
v_tag_2979_ = 0;
struct lean_results_1 _res = {v___x_2978_, v_tag_2979_};
return _res;
}
}
else
{
uint8_t v_tag_2980_; 
lean_dec_ref(v_e_2950_);
v_tag_2980_ = 1;
struct lean_results_1 _res = {v___y_2963_, v_tag_2980_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Fin_reduceGE___redArg___boxed(lean_object* v_e_2981_, lean_object* v_a_2982_, lean_object* v_a_2983_, lean_object* v_a_2984_, lean_object* v_a_2985_, lean_object* v_a_2986_){
_start:
{
lean_object* v_res_2987_; 
{
struct lean_results_1 _res = l_Fin_reduceGE___redArg(v_e_2981_, v_a_2982_, v_a_2983_, v_a_2984_, v_a_2985_);
v_res_2987_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2987_, 0, _res.v0);
}
lean_dec(v_a_2985_);
lean_dec_ref(v_a_2984_);
lean_dec(v_a_2983_);
lean_dec_ref(v_a_2982_);
return v_res_2987_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceGE(lean_object* v_e_2988_, lean_object* v_a_2989_, lean_object* v_a_2990_, lean_object* v_a_2991_, lean_object* v_a_2992_, lean_object* v_a_2993_, lean_object* v_a_2994_, lean_object* v_a_2995_){
_start:
{
return l_Fin_reduceGE___redArg(v_e_2988_, v_a_2992_, v_a_2993_, v_a_2994_, v_a_2995_);
}
}
LEAN_EXPORT lean_object* l_Fin_reduceGE___boxed(lean_object* v_e_2999_, lean_object* v_a_3000_, lean_object* v_a_3001_, lean_object* v_a_3002_, lean_object* v_a_3003_, lean_object* v_a_3004_, lean_object* v_a_3005_, lean_object* v_a_3006_, lean_object* v_a_3007_){
_start:
{
lean_object* v_res_3008_; 
{
struct lean_results_1 _res = l_Fin_reduceGE(v_e_2999_, v_a_3000_, v_a_3001_, v_a_3002_, v_a_3003_, v_a_3004_, v_a_3005_, v_a_3006_);
v_res_3008_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3008_, 0, _res.v0);
}
lean_dec(v_a_3006_);
lean_dec_ref(v_a_3005_);
lean_dec(v_a_3004_);
lean_dec_ref(v_a_3003_);
lean_dec(v_a_3002_);
lean_dec_ref(v_a_3001_);
lean_dec(v_a_3000_);
return v_res_3008_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceGE_declare__121_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_915650657____hygCtx___hyg_28_(){
_start:
{
lean_object* v___x_3014_; lean_object* v___x_3015_; lean_object* v___x_3016_; 
v___x_3014_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceGE_declare__121___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_915650657____hygCtx___hyg_28_));
v___x_3015_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLE_declare__111___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_28_));
v___x_3016_ = lean_alloc_closure((void*)(l_Fin_reduceGE___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinSimproc(v___x_3014_, v___x_3015_, v___x_3016_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceGE_declare__121_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_915650657____hygCtx___hyg_28____boxed(lean_object* v_a_3019_){
_start:
{
lean_object* v_res_3020_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceGE_declare__121_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_915650657____hygCtx___hyg_28_();
v_res_3020_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3020_, 0, _res.v0);
}
return v_res_3020_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceGE___regBuiltin_Fin_reduceGE_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_915650657____hygCtx___hyg_30_(void){
_start:
{
lean_object* v___x_3021_; lean_object* v___x_3022_; 
v___x_3021_ = lean_alloc_closure((void*)(l_Fin_reduceGE___boxed), 9, 0);
v___x_3022_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3022_, 0, v___x_3021_);
return v___x_3022_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceGE___regBuiltin_Fin_reduceGE_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_915650657____hygCtx___hyg_30_(){
_start:
{
lean_object* v___x_3024_; uint8_t v___x_3025_; lean_object* v___x_3026_; 
v___x_3024_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceGE_declare__121___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_915650657____hygCtx___hyg_28_));
v___x_3025_ = 1;
v___x_3026_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceGE___regBuiltin_Fin_reduceGE_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_915650657____hygCtx___hyg_30_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceGE___regBuiltin_Fin_reduceGE_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_915650657____hygCtx___hyg_30__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceGE___regBuiltin_Fin_reduceGE_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_915650657____hygCtx___hyg_30_);
return l_Lean_Meta_Simp_addSimprocBuiltinAttr(v___x_3024_, v___x_3025_, v___x_3026_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceGE___regBuiltin_Fin_reduceGE_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_915650657____hygCtx___hyg_30____boxed(lean_object* v_a_3029_){
_start:
{
lean_object* v_res_3030_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceGE___regBuiltin_Fin_reduceGE_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_915650657____hygCtx___hyg_30_();
v_res_3030_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3030_, 0, _res.v0);
}
return v_res_3030_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceGE___regBuiltin_Fin_reduceGE_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_915650657____hygCtx___hyg_32_(){
_start:
{
lean_object* v___x_3032_; uint8_t v___x_3033_; lean_object* v___x_3034_; 
v___x_3032_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceGE_declare__121___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_915650657____hygCtx___hyg_28_));
v___x_3033_ = 1;
v___x_3034_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceGE___regBuiltin_Fin_reduceGE_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_915650657____hygCtx___hyg_30_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceGE___regBuiltin_Fin_reduceGE_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_915650657____hygCtx___hyg_30__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceGE___regBuiltin_Fin_reduceGE_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_915650657____hygCtx___hyg_30_);
return l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(v___x_3032_, v___x_3033_, v___x_3034_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceGE___regBuiltin_Fin_reduceGE_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_915650657____hygCtx___hyg_32____boxed(lean_object* v_a_3037_){
_start:
{
lean_object* v_res_3038_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceGE___regBuiltin_Fin_reduceGE_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_915650657____hygCtx___hyg_32_();
v_res_3038_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3038_, 0, _res.v0);
}
return v_res_3038_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceEq___redArg(lean_object* v_e_3042_, lean_object* v_a_3043_, lean_object* v_a_3044_, lean_object* v_a_3045_, lean_object* v_a_3046_){
_start:
{
lean_object* v___x_3048_; lean_object* v___x_3049_; uint8_t v___x_3050_; 
v___x_3048_ = ((lean_object*)(l_Fin_reduceEq___redArg___closed__1));
v___x_3049_ = lean_unsigned_to_nat(3u);
v___x_3050_ = l_Lean_Expr_isAppOfArity(v_e_3042_, v___x_3048_, v___x_3049_);
if (v___x_3050_ == 0)
{
lean_object* v___x_3051_; uint8_t v_tag_3052_; 
lean_dec_ref(v_e_3042_);
v___x_3051_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBinPred___redArg___closed__0));
v_tag_3052_ = 0;
struct lean_results_1 _res = {v___x_3051_, v_tag_3052_};
return _res;
}
else
{
lean_object* v___x_3053_; lean_object* v___x_3054_; lean_object* v___y_3055_; uint8_t v___y_3056_; 
v___x_3053_ = l_Lean_Expr_appFn_x21(v_e_3042_);
v___x_3054_ = l_Lean_Expr_appArg_x21(v___x_3053_);
lean_dec_ref(v___x_3053_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_3054_, v_a_3043_, v_a_3044_, v_a_3045_, v_a_3046_);
v___y_3055_ = _res.v0;
v___y_3056_ = _res.v1;
}
if (v___y_3056_ == 0)
{
if (lean_obj_tag(v___y_3055_) == 1)
{
lean_object* v_val_3057_; lean_object* v___x_3058_; lean_object* v___y_3059_; uint8_t v___y_3060_; 
v_val_3057_ = lean_ctor_get(v___y_3055_, 0);
lean_inc(v_val_3057_);
lean_dec_ref_known(v___y_3055_, 1);
v___x_3058_ = l_Lean_Expr_appArg_x21(v_e_3042_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_3058_, v_a_3043_, v_a_3044_, v_a_3045_, v_a_3046_);
v___y_3059_ = _res.v0;
v___y_3060_ = _res.v1;
}
if (v___y_3060_ == 0)
{
if (lean_obj_tag(v___y_3059_) == 1)
{
lean_object* v_val_3061_; lean_object* v_value_3062_; lean_object* v_value_3063_; uint8_t v___x_3064_; 
v_val_3061_ = lean_ctor_get(v___y_3059_, 0);
lean_inc(v_val_3061_);
lean_dec_ref_known(v___y_3059_, 1);
v_value_3062_ = lean_ctor_get(v_val_3057_, 1);
lean_inc(v_value_3062_);
lean_dec(v_val_3057_);
v_value_3063_ = lean_ctor_get(v_val_3061_, 1);
lean_inc(v_value_3063_);
lean_dec(v_val_3061_);
v___x_3064_ = lean_nat_dec_eq(v_value_3062_, v_value_3063_);
lean_dec(v_value_3063_);
lean_dec(v_value_3062_);
return l_Lean_Meta_Simp_evalPropStep___redArg(v_e_3042_, v___x_3064_, v_a_3043_, v_a_3044_, v_a_3045_, v_a_3046_);
}
else
{
lean_object* v___x_3067_; uint8_t v_tag_3068_; 
lean_dec(v___y_3059_);
lean_dec(v_val_3057_);
lean_dec_ref(v_e_3042_);
v___x_3067_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBinPred___redArg___closed__0));
v_tag_3068_ = 0;
struct lean_results_1 _res = {v___x_3067_, v_tag_3068_};
return _res;
}
}
else
{
uint8_t v_tag_3069_; 
lean_dec(v_val_3057_);
lean_dec_ref(v_e_3042_);
v_tag_3069_ = 1;
struct lean_results_1 _res = {v___y_3059_, v_tag_3069_};
return _res;
}
}
else
{
lean_object* v___x_3070_; uint8_t v_tag_3071_; 
lean_dec(v___y_3055_);
lean_dec_ref(v_e_3042_);
v___x_3070_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBinPred___redArg___closed__0));
v_tag_3071_ = 0;
struct lean_results_1 _res = {v___x_3070_, v_tag_3071_};
return _res;
}
}
else
{
uint8_t v_tag_3072_; 
lean_dec_ref(v_e_3042_);
v_tag_3072_ = 1;
struct lean_results_1 _res = {v___y_3055_, v_tag_3072_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Fin_reduceEq___redArg___boxed(lean_object* v_e_3073_, lean_object* v_a_3074_, lean_object* v_a_3075_, lean_object* v_a_3076_, lean_object* v_a_3077_, lean_object* v_a_3078_){
_start:
{
lean_object* v_res_3079_; 
{
struct lean_results_1 _res = l_Fin_reduceEq___redArg(v_e_3073_, v_a_3074_, v_a_3075_, v_a_3076_, v_a_3077_);
v_res_3079_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3079_, 0, _res.v0);
}
lean_dec(v_a_3077_);
lean_dec_ref(v_a_3076_);
lean_dec(v_a_3075_);
lean_dec_ref(v_a_3074_);
return v_res_3079_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceEq(lean_object* v_e_3080_, lean_object* v_a_3081_, lean_object* v_a_3082_, lean_object* v_a_3083_, lean_object* v_a_3084_, lean_object* v_a_3085_, lean_object* v_a_3086_, lean_object* v_a_3087_){
_start:
{
return l_Fin_reduceEq___redArg(v_e_3080_, v_a_3084_, v_a_3085_, v_a_3086_, v_a_3087_);
}
}
LEAN_EXPORT lean_object* l_Fin_reduceEq___boxed(lean_object* v_e_3091_, lean_object* v_a_3092_, lean_object* v_a_3093_, lean_object* v_a_3094_, lean_object* v_a_3095_, lean_object* v_a_3096_, lean_object* v_a_3097_, lean_object* v_a_3098_, lean_object* v_a_3099_){
_start:
{
lean_object* v_res_3100_; 
{
struct lean_results_1 _res = l_Fin_reduceEq(v_e_3091_, v_a_3092_, v_a_3093_, v_a_3094_, v_a_3095_, v_a_3096_, v_a_3097_, v_a_3098_);
v_res_3100_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3100_, 0, _res.v0);
}
lean_dec(v_a_3098_);
lean_dec_ref(v_a_3097_);
lean_dec(v_a_3096_);
lean_dec_ref(v_a_3095_);
lean_dec(v_a_3094_);
lean_dec_ref(v_a_3093_);
lean_dec(v_a_3092_);
return v_res_3100_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceEq_declare__126_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_28_(){
_start:
{
lean_object* v___x_3119_; lean_object* v___x_3120_; lean_object* v___x_3121_; 
v___x_3119_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceEq_declare__126___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_28_));
v___x_3120_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceEq_declare__126___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_28_));
v___x_3121_ = lean_alloc_closure((void*)(l_Fin_reduceEq___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinSimproc(v___x_3119_, v___x_3120_, v___x_3121_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceEq_declare__126_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_28____boxed(lean_object* v_a_3124_){
_start:
{
lean_object* v_res_3125_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceEq_declare__126_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_28_();
v_res_3125_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3125_, 0, _res.v0);
}
return v_res_3125_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceEq___regBuiltin_Fin_reduceEq_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_30_(void){
_start:
{
lean_object* v___x_3126_; lean_object* v___x_3127_; 
v___x_3126_ = lean_alloc_closure((void*)(l_Fin_reduceEq___boxed), 9, 0);
v___x_3127_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3127_, 0, v___x_3126_);
return v___x_3127_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceEq___regBuiltin_Fin_reduceEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_30_(){
_start:
{
lean_object* v___x_3129_; uint8_t v___x_3130_; lean_object* v___x_3131_; 
v___x_3129_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceEq_declare__126___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_28_));
v___x_3130_ = 1;
v___x_3131_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceEq___regBuiltin_Fin_reduceEq_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_30_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceEq___regBuiltin_Fin_reduceEq_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_30__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceEq___regBuiltin_Fin_reduceEq_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_30_);
return l_Lean_Meta_Simp_addSimprocBuiltinAttr(v___x_3129_, v___x_3130_, v___x_3131_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceEq___regBuiltin_Fin_reduceEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_30____boxed(lean_object* v_a_3134_){
_start:
{
lean_object* v_res_3135_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceEq___regBuiltin_Fin_reduceEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_30_();
v_res_3135_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3135_, 0, _res.v0);
}
return v_res_3135_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceEq___regBuiltin_Fin_reduceEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_32_(){
_start:
{
lean_object* v___x_3137_; uint8_t v___x_3138_; lean_object* v___x_3139_; 
v___x_3137_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceEq_declare__126___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_28_));
v___x_3138_ = 1;
v___x_3139_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceEq___regBuiltin_Fin_reduceEq_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_30_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceEq___regBuiltin_Fin_reduceEq_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_30__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceEq___regBuiltin_Fin_reduceEq_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_30_);
return l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(v___x_3137_, v___x_3138_, v___x_3139_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceEq___regBuiltin_Fin_reduceEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_32____boxed(lean_object* v_a_3142_){
_start:
{
lean_object* v_res_3143_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceEq___regBuiltin_Fin_reduceEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_32_();
v_res_3143_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3143_, 0, _res.v0);
}
return v_res_3143_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceNe___redArg(lean_object* v_e_3147_, lean_object* v_a_3148_, lean_object* v_a_3149_, lean_object* v_a_3150_, lean_object* v_a_3151_){
_start:
{
lean_object* v___x_3153_; lean_object* v___x_3154_; uint8_t v___x_3155_; 
v___x_3153_ = ((lean_object*)(l_Fin_reduceNe___redArg___closed__1));
v___x_3154_ = lean_unsigned_to_nat(3u);
v___x_3155_ = l_Lean_Expr_isAppOfArity(v_e_3147_, v___x_3153_, v___x_3154_);
if (v___x_3155_ == 0)
{
lean_object* v___x_3156_; uint8_t v_tag_3157_; 
lean_dec_ref(v_e_3147_);
v___x_3156_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBinPred___redArg___closed__0));
v_tag_3157_ = 0;
struct lean_results_1 _res = {v___x_3156_, v_tag_3157_};
return _res;
}
else
{
lean_object* v___x_3158_; lean_object* v___x_3159_; lean_object* v___y_3160_; uint8_t v___y_3161_; 
v___x_3158_ = l_Lean_Expr_appFn_x21(v_e_3147_);
v___x_3159_ = l_Lean_Expr_appArg_x21(v___x_3158_);
lean_dec_ref(v___x_3158_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_3159_, v_a_3148_, v_a_3149_, v_a_3150_, v_a_3151_);
v___y_3160_ = _res.v0;
v___y_3161_ = _res.v1;
}
if (v___y_3161_ == 0)
{
if (lean_obj_tag(v___y_3160_) == 1)
{
lean_object* v_val_3162_; lean_object* v___x_3163_; lean_object* v___y_3164_; uint8_t v___y_3165_; 
v_val_3162_ = lean_ctor_get(v___y_3160_, 0);
lean_inc(v_val_3162_);
lean_dec_ref_known(v___y_3160_, 1);
v___x_3163_ = l_Lean_Expr_appArg_x21(v_e_3147_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_3163_, v_a_3148_, v_a_3149_, v_a_3150_, v_a_3151_);
v___y_3164_ = _res.v0;
v___y_3165_ = _res.v1;
}
if (v___y_3165_ == 0)
{
if (lean_obj_tag(v___y_3164_) == 1)
{
lean_object* v_val_3166_; lean_object* v_value_3167_; lean_object* v_value_3168_; uint8_t v___x_3169_; 
v_val_3166_ = lean_ctor_get(v___y_3164_, 0);
lean_inc(v_val_3166_);
lean_dec_ref_known(v___y_3164_, 1);
v_value_3167_ = lean_ctor_get(v_val_3162_, 1);
lean_inc(v_value_3167_);
lean_dec(v_val_3162_);
v_value_3168_ = lean_ctor_get(v_val_3166_, 1);
lean_inc(v_value_3168_);
lean_dec(v_val_3166_);
v___x_3169_ = lean_nat_dec_eq(v_value_3167_, v_value_3168_);
lean_dec(v_value_3168_);
lean_dec(v_value_3167_);
if (v___x_3169_ == 0)
{
return l_Lean_Meta_Simp_evalPropStep___redArg(v_e_3147_, v___x_3155_, v_a_3148_, v_a_3149_, v_a_3150_, v_a_3151_);
}
else
{
uint8_t v___x_3172_; 
v___x_3172_ = 0;
return l_Lean_Meta_Simp_evalPropStep___redArg(v_e_3147_, v___x_3172_, v_a_3148_, v_a_3149_, v_a_3150_, v_a_3151_);
}
}
else
{
lean_object* v___x_3175_; uint8_t v_tag_3176_; 
lean_dec(v___y_3164_);
lean_dec(v_val_3162_);
lean_dec_ref(v_e_3147_);
v___x_3175_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBinPred___redArg___closed__0));
v_tag_3176_ = 0;
struct lean_results_1 _res = {v___x_3175_, v_tag_3176_};
return _res;
}
}
else
{
uint8_t v_tag_3177_; 
lean_dec(v_val_3162_);
lean_dec_ref(v_e_3147_);
v_tag_3177_ = 1;
struct lean_results_1 _res = {v___y_3164_, v_tag_3177_};
return _res;
}
}
else
{
lean_object* v___x_3178_; uint8_t v_tag_3179_; 
lean_dec(v___y_3160_);
lean_dec_ref(v_e_3147_);
v___x_3178_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBinPred___redArg___closed__0));
v_tag_3179_ = 0;
struct lean_results_1 _res = {v___x_3178_, v_tag_3179_};
return _res;
}
}
else
{
uint8_t v_tag_3180_; 
lean_dec_ref(v_e_3147_);
v_tag_3180_ = 1;
struct lean_results_1 _res = {v___y_3160_, v_tag_3180_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Fin_reduceNe___redArg___boxed(lean_object* v_e_3181_, lean_object* v_a_3182_, lean_object* v_a_3183_, lean_object* v_a_3184_, lean_object* v_a_3185_, lean_object* v_a_3186_){
_start:
{
lean_object* v_res_3187_; 
{
struct lean_results_1 _res = l_Fin_reduceNe___redArg(v_e_3181_, v_a_3182_, v_a_3183_, v_a_3184_, v_a_3185_);
v_res_3187_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3187_, 0, _res.v0);
}
lean_dec(v_a_3185_);
lean_dec_ref(v_a_3184_);
lean_dec(v_a_3183_);
lean_dec_ref(v_a_3182_);
return v_res_3187_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceNe(lean_object* v_e_3188_, lean_object* v_a_3189_, lean_object* v_a_3190_, lean_object* v_a_3191_, lean_object* v_a_3192_, lean_object* v_a_3193_, lean_object* v_a_3194_, lean_object* v_a_3195_){
_start:
{
return l_Fin_reduceNe___redArg(v_e_3188_, v_a_3192_, v_a_3193_, v_a_3194_, v_a_3195_);
}
}
LEAN_EXPORT lean_object* l_Fin_reduceNe___boxed(lean_object* v_e_3199_, lean_object* v_a_3200_, lean_object* v_a_3201_, lean_object* v_a_3202_, lean_object* v_a_3203_, lean_object* v_a_3204_, lean_object* v_a_3205_, lean_object* v_a_3206_, lean_object* v_a_3207_){
_start:
{
lean_object* v_res_3208_; 
{
struct lean_results_1 _res = l_Fin_reduceNe(v_e_3199_, v_a_3200_, v_a_3201_, v_a_3202_, v_a_3203_, v_a_3204_, v_a_3205_, v_a_3206_);
v_res_3208_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3208_, 0, _res.v0);
}
lean_dec(v_a_3206_);
lean_dec_ref(v_a_3205_);
lean_dec(v_a_3204_);
lean_dec_ref(v_a_3203_);
lean_dec(v_a_3202_);
lean_dec_ref(v_a_3201_);
lean_dec(v_a_3200_);
return v_res_3208_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNe_declare__131_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_28_(){
_start:
{
lean_object* v___x_3232_; lean_object* v___x_3233_; lean_object* v___x_3234_; 
v___x_3232_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNe_declare__131___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_28_));
v___x_3233_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNe_declare__131___closed__5_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_28_));
v___x_3234_ = lean_alloc_closure((void*)(l_Fin_reduceNe___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinSimproc(v___x_3232_, v___x_3233_, v___x_3234_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNe_declare__131_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_28____boxed(lean_object* v_a_3237_){
_start:
{
lean_object* v_res_3238_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNe_declare__131_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_28_();
v_res_3238_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3238_, 0, _res.v0);
}
return v_res_3238_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNe___regBuiltin_Fin_reduceNe_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_30_(void){
_start:
{
lean_object* v___x_3239_; lean_object* v___x_3240_; 
v___x_3239_ = lean_alloc_closure((void*)(l_Fin_reduceNe___boxed), 9, 0);
v___x_3240_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3240_, 0, v___x_3239_);
return v___x_3240_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNe___regBuiltin_Fin_reduceNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_30_(){
_start:
{
lean_object* v___x_3242_; uint8_t v___x_3243_; lean_object* v___x_3244_; 
v___x_3242_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNe_declare__131___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_28_));
v___x_3243_ = 1;
v___x_3244_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNe___regBuiltin_Fin_reduceNe_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_30_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNe___regBuiltin_Fin_reduceNe_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_30__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNe___regBuiltin_Fin_reduceNe_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_30_);
return l_Lean_Meta_Simp_addSimprocBuiltinAttr(v___x_3242_, v___x_3243_, v___x_3244_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNe___regBuiltin_Fin_reduceNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_30____boxed(lean_object* v_a_3247_){
_start:
{
lean_object* v_res_3248_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNe___regBuiltin_Fin_reduceNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_30_();
v_res_3248_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3248_, 0, _res.v0);
}
return v_res_3248_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNe___regBuiltin_Fin_reduceNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_32_(){
_start:
{
lean_object* v___x_3250_; uint8_t v___x_3251_; lean_object* v___x_3252_; 
v___x_3250_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNe_declare__131___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_28_));
v___x_3251_ = 1;
v___x_3252_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNe___regBuiltin_Fin_reduceNe_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_30_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNe___regBuiltin_Fin_reduceNe_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_30__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNe___regBuiltin_Fin_reduceNe_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_30_);
return l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(v___x_3250_, v___x_3251_, v___x_3252_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNe___regBuiltin_Fin_reduceNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_32____boxed(lean_object* v_a_3255_){
_start:
{
lean_object* v_res_3256_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNe___regBuiltin_Fin_reduceNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_32_();
v_res_3256_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3256_, 0, _res.v0);
}
return v_res_3256_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceBEq___redArg(lean_object* v_e_3262_, lean_object* v_a_3263_, lean_object* v_a_3264_, lean_object* v_a_3265_, lean_object* v_a_3266_){
_start:
{
lean_object* v___x_3268_; lean_object* v___x_3269_; uint8_t v___x_3270_; 
v___x_3268_ = ((lean_object*)(l_Fin_reduceBEq___redArg___closed__2));
v___x_3269_ = lean_unsigned_to_nat(4u);
v___x_3270_ = l_Lean_Expr_isAppOfArity(v_e_3262_, v___x_3268_, v___x_3269_);
if (v___x_3270_ == 0)
{
lean_object* v___x_3271_; uint8_t v_tag_3272_; 
v___x_3271_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_3272_ = 0;
struct lean_results_1 _res = {v___x_3271_, v_tag_3272_};
return _res;
}
else
{
lean_object* v___x_3273_; lean_object* v___x_3274_; lean_object* v___y_3275_; uint8_t v___y_3276_; 
v___x_3273_ = l_Lean_Expr_appFn_x21(v_e_3262_);
v___x_3274_ = l_Lean_Expr_appArg_x21(v___x_3273_);
lean_dec_ref(v___x_3273_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_3274_, v_a_3263_, v_a_3264_, v_a_3265_, v_a_3266_);
v___y_3275_ = _res.v0;
v___y_3276_ = _res.v1;
}
if (v___y_3276_ == 0)
{
if (lean_obj_tag(v___y_3275_) == 1)
{
lean_object* v_val_3277_; lean_object* v___x_3279_; uint8_t v_isShared_3280_; uint8_t v_isSharedCheck_3299_; 
v_val_3277_ = lean_ctor_get(v___y_3275_, 0);
v_isSharedCheck_3299_ = !lean_is_exclusive(v___y_3275_);
if (v_isSharedCheck_3299_ == 0)
{
v___x_3279_ = v___y_3275_;
v_isShared_3280_ = v_isSharedCheck_3299_;
goto v_resetjp_3278_;
}
else
{
lean_inc(v_val_3277_);
lean_dec(v___y_3275_);
v___x_3279_ = lean_box(0);
v_isShared_3280_ = v_isSharedCheck_3299_;
goto v_resetjp_3278_;
}
v_resetjp_3278_:
{
lean_object* v___x_3281_; lean_object* v___y_3282_; uint8_t v___y_3283_; 
v___x_3281_ = l_Lean_Expr_appArg_x21(v_e_3262_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_3281_, v_a_3263_, v_a_3264_, v_a_3265_, v_a_3266_);
v___y_3282_ = _res.v0;
v___y_3283_ = _res.v1;
}
if (v___y_3283_ == 0)
{
lean_object* v___y_3285_; 
if (lean_obj_tag(v___y_3282_) == 1)
{
lean_object* v_val_3290_; lean_object* v_value_3291_; lean_object* v_value_3292_; uint8_t v___x_3293_; 
v_val_3290_ = lean_ctor_get(v___y_3282_, 0);
lean_inc(v_val_3290_);
lean_dec_ref_known(v___y_3282_, 1);
v_value_3291_ = lean_ctor_get(v_val_3277_, 1);
lean_inc(v_value_3291_);
lean_dec(v_val_3277_);
v_value_3292_ = lean_ctor_get(v_val_3290_, 1);
lean_inc(v_value_3292_);
lean_dec(v_val_3290_);
v___x_3293_ = lean_nat_dec_eq(v_value_3291_, v_value_3292_);
lean_dec(v_value_3292_);
lean_dec(v_value_3291_);
if (v___x_3293_ == 0)
{
lean_object* v___x_3294_; 
v___x_3294_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__3, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__3_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__3);
v___y_3285_ = v___x_3294_;
goto v___jp_3284_;
}
else
{
lean_object* v___x_3295_; 
v___x_3295_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__6, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__6_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__6);
v___y_3285_ = v___x_3295_;
goto v___jp_3284_;
}
}
else
{
lean_object* v___x_3296_; uint8_t v_tag_3297_; 
lean_dec(v___y_3282_);
lean_del_object(v___x_3279_);
lean_dec(v_val_3277_);
v___x_3296_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_3297_ = 0;
struct lean_results_1 _res = {v___x_3296_, v_tag_3297_};
return _res;
}
v___jp_3284_:
{
lean_object* v___x_3287_; 
lean_inc_ref(v___y_3285_);
if (v_isShared_3280_ == 0)
{
lean_ctor_set_tag(v___x_3279_, 0);
lean_ctor_set(v___x_3279_, 0, v___y_3285_);
v___x_3287_ = v___x_3279_;
goto v_reusejp_3286_;
}
else
{
lean_object* v_reuseFailAlloc_3289_; 
v_reuseFailAlloc_3289_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3289_, 0, v___y_3285_);
v___x_3287_ = v_reuseFailAlloc_3289_;
goto v_reusejp_3286_;
}
v_reusejp_3286_:
{
uint8_t v_tag_3288_; 
v_tag_3288_ = 0;
struct lean_results_1 _res = {v___x_3287_, v_tag_3288_};
return _res;
}
}
}
else
{
uint8_t v_tag_3298_; 
lean_del_object(v___x_3279_);
lean_dec(v_val_3277_);
v_tag_3298_ = 1;
struct lean_results_1 _res = {v___y_3282_, v_tag_3298_};
return _res;
}
}
}
else
{
lean_object* v___x_3300_; uint8_t v_tag_3301_; 
lean_dec(v___y_3275_);
v___x_3300_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_3301_ = 0;
struct lean_results_1 _res = {v___x_3300_, v_tag_3301_};
return _res;
}
}
else
{
uint8_t v_tag_3302_; 
v_tag_3302_ = 1;
struct lean_results_1 _res = {v___y_3275_, v_tag_3302_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Fin_reduceBEq___redArg___boxed(lean_object* v_e_3303_, lean_object* v_a_3304_, lean_object* v_a_3305_, lean_object* v_a_3306_, lean_object* v_a_3307_, lean_object* v_a_3308_){
_start:
{
lean_object* v_res_3309_; 
{
struct lean_results_1 _res = l_Fin_reduceBEq___redArg(v_e_3303_, v_a_3304_, v_a_3305_, v_a_3306_, v_a_3307_);
v_res_3309_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3309_, 0, _res.v0);
}
lean_dec(v_a_3307_);
lean_dec_ref(v_a_3306_);
lean_dec(v_a_3305_);
lean_dec_ref(v_a_3304_);
lean_dec_ref(v_e_3303_);
return v_res_3309_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceBEq(lean_object* v_e_3310_, lean_object* v_a_3311_, lean_object* v_a_3312_, lean_object* v_a_3313_, lean_object* v_a_3314_, lean_object* v_a_3315_, lean_object* v_a_3316_, lean_object* v_a_3317_){
_start:
{
return l_Fin_reduceBEq___redArg(v_e_3310_, v_a_3314_, v_a_3315_, v_a_3316_, v_a_3317_);
}
}
LEAN_EXPORT lean_object* l_Fin_reduceBEq___boxed(lean_object* v_e_3321_, lean_object* v_a_3322_, lean_object* v_a_3323_, lean_object* v_a_3324_, lean_object* v_a_3325_, lean_object* v_a_3326_, lean_object* v_a_3327_, lean_object* v_a_3328_, lean_object* v_a_3329_){
_start:
{
lean_object* v_res_3330_; 
{
struct lean_results_1 _res = l_Fin_reduceBEq(v_e_3321_, v_a_3322_, v_a_3323_, v_a_3324_, v_a_3325_, v_a_3326_, v_a_3327_, v_a_3328_);
v_res_3330_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3330_, 0, _res.v0);
}
lean_dec(v_a_3328_);
lean_dec_ref(v_a_3327_);
lean_dec(v_a_3326_);
lean_dec_ref(v_a_3325_);
lean_dec(v_a_3324_);
lean_dec_ref(v_a_3323_);
lean_dec(v_a_3322_);
lean_dec_ref(v_e_3321_);
return v_res_3330_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBEq_declare__136_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1529655650____hygCtx___hyg_28_(){
_start:
{
lean_object* v___x_3350_; lean_object* v___x_3351_; lean_object* v___x_3352_; 
v___x_3350_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBEq_declare__136___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1529655650____hygCtx___hyg_28_));
v___x_3351_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBEq_declare__136___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1529655650____hygCtx___hyg_28_));
v___x_3352_ = lean_alloc_closure((void*)(l_Fin_reduceBEq___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinDSimproc(v___x_3350_, v___x_3351_, v___x_3352_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBEq_declare__136_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1529655650____hygCtx___hyg_28____boxed(lean_object* v_a_3355_){
_start:
{
lean_object* v_res_3356_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBEq_declare__136_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1529655650____hygCtx___hyg_28_();
v_res_3356_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3356_, 0, _res.v0);
}
return v_res_3356_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBEq___regBuiltin_Fin_reduceBEq_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1529655650____hygCtx___hyg_30_(void){
_start:
{
lean_object* v___x_3357_; lean_object* v___x_3358_; 
v___x_3357_ = lean_alloc_closure((void*)(l_Fin_reduceBEq___boxed), 9, 0);
v___x_3358_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3358_, 0, v___x_3357_);
return v___x_3358_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBEq___regBuiltin_Fin_reduceBEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1529655650____hygCtx___hyg_30_(){
_start:
{
lean_object* v___x_3360_; uint8_t v___x_3361_; lean_object* v___x_3362_; 
v___x_3360_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBEq_declare__136___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1529655650____hygCtx___hyg_28_));
v___x_3361_ = 1;
v___x_3362_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBEq___regBuiltin_Fin_reduceBEq_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1529655650____hygCtx___hyg_30_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBEq___regBuiltin_Fin_reduceBEq_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1529655650____hygCtx___hyg_30__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBEq___regBuiltin_Fin_reduceBEq_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1529655650____hygCtx___hyg_30_);
return l_Lean_Meta_Simp_addSimprocBuiltinAttr(v___x_3360_, v___x_3361_, v___x_3362_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBEq___regBuiltin_Fin_reduceBEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1529655650____hygCtx___hyg_30____boxed(lean_object* v_a_3365_){
_start:
{
lean_object* v_res_3366_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBEq___regBuiltin_Fin_reduceBEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1529655650____hygCtx___hyg_30_();
v_res_3366_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3366_, 0, _res.v0);
}
return v_res_3366_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBEq___regBuiltin_Fin_reduceBEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1529655650____hygCtx___hyg_32_(){
_start:
{
lean_object* v___x_3368_; uint8_t v___x_3369_; lean_object* v___x_3370_; 
v___x_3368_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBEq_declare__136___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1529655650____hygCtx___hyg_28_));
v___x_3369_ = 1;
v___x_3370_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBEq___regBuiltin_Fin_reduceBEq_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1529655650____hygCtx___hyg_30_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBEq___regBuiltin_Fin_reduceBEq_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1529655650____hygCtx___hyg_30__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBEq___regBuiltin_Fin_reduceBEq_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1529655650____hygCtx___hyg_30_);
return l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(v___x_3368_, v___x_3369_, v___x_3370_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBEq___regBuiltin_Fin_reduceBEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1529655650____hygCtx___hyg_32____boxed(lean_object* v_a_3373_){
_start:
{
lean_object* v_res_3374_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBEq___regBuiltin_Fin_reduceBEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1529655650____hygCtx___hyg_32_();
v_res_3374_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3374_, 0, _res.v0);
}
return v_res_3374_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceBNe___redArg(lean_object* v_e_3378_, lean_object* v_a_3379_, lean_object* v_a_3380_, lean_object* v_a_3381_, lean_object* v_a_3382_){
_start:
{
lean_object* v___x_3384_; lean_object* v___x_3385_; uint8_t v___x_3386_; 
v___x_3384_ = ((lean_object*)(l_Fin_reduceBNe___redArg___closed__1));
v___x_3385_ = lean_unsigned_to_nat(4u);
v___x_3386_ = l_Lean_Expr_isAppOfArity(v_e_3378_, v___x_3384_, v___x_3385_);
if (v___x_3386_ == 0)
{
lean_object* v___x_3387_; uint8_t v_tag_3388_; 
v___x_3387_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_3388_ = 0;
struct lean_results_1 _res = {v___x_3387_, v_tag_3388_};
return _res;
}
else
{
lean_object* v___x_3389_; lean_object* v___x_3390_; lean_object* v___y_3391_; uint8_t v___y_3392_; 
v___x_3389_ = l_Lean_Expr_appFn_x21(v_e_3378_);
v___x_3390_ = l_Lean_Expr_appArg_x21(v___x_3389_);
lean_dec_ref(v___x_3389_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_3390_, v_a_3379_, v_a_3380_, v_a_3381_, v_a_3382_);
v___y_3391_ = _res.v0;
v___y_3392_ = _res.v1;
}
if (v___y_3392_ == 0)
{
if (lean_obj_tag(v___y_3391_) == 1)
{
lean_object* v_val_3393_; lean_object* v___x_3395_; uint8_t v_isShared_3396_; uint8_t v_isSharedCheck_3415_; 
v_val_3393_ = lean_ctor_get(v___y_3391_, 0);
v_isSharedCheck_3415_ = !lean_is_exclusive(v___y_3391_);
if (v_isSharedCheck_3415_ == 0)
{
v___x_3395_ = v___y_3391_;
v_isShared_3396_ = v_isSharedCheck_3415_;
goto v_resetjp_3394_;
}
else
{
lean_inc(v_val_3393_);
lean_dec(v___y_3391_);
v___x_3395_ = lean_box(0);
v_isShared_3396_ = v_isSharedCheck_3415_;
goto v_resetjp_3394_;
}
v_resetjp_3394_:
{
lean_object* v___x_3397_; lean_object* v___y_3398_; uint8_t v___y_3399_; 
v___x_3397_ = l_Lean_Expr_appArg_x21(v_e_3378_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_3397_, v_a_3379_, v_a_3380_, v_a_3381_, v_a_3382_);
v___y_3398_ = _res.v0;
v___y_3399_ = _res.v1;
}
if (v___y_3399_ == 0)
{
lean_object* v___y_3401_; 
if (lean_obj_tag(v___y_3398_) == 1)
{
lean_object* v_val_3406_; lean_object* v_value_3407_; lean_object* v_value_3408_; uint8_t v___x_3409_; 
v_val_3406_ = lean_ctor_get(v___y_3398_, 0);
lean_inc(v_val_3406_);
lean_dec_ref_known(v___y_3398_, 1);
v_value_3407_ = lean_ctor_get(v_val_3393_, 1);
lean_inc(v_value_3407_);
lean_dec(v_val_3393_);
v_value_3408_ = lean_ctor_get(v_val_3406_, 1);
lean_inc(v_value_3408_);
lean_dec(v_val_3406_);
v___x_3409_ = lean_nat_dec_eq(v_value_3407_, v_value_3408_);
lean_dec(v_value_3408_);
lean_dec(v_value_3407_);
if (v___x_3409_ == 0)
{
lean_object* v___x_3410_; 
v___x_3410_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__6, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__6_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__6);
v___y_3401_ = v___x_3410_;
goto v___jp_3400_;
}
else
{
lean_object* v___x_3411_; 
v___x_3411_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__3, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__3_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBoolPred___redArg___closed__3);
v___y_3401_ = v___x_3411_;
goto v___jp_3400_;
}
}
else
{
lean_object* v___x_3412_; uint8_t v_tag_3413_; 
lean_dec(v___y_3398_);
lean_del_object(v___x_3395_);
lean_dec(v_val_3393_);
v___x_3412_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_3413_ = 0;
struct lean_results_1 _res = {v___x_3412_, v_tag_3413_};
return _res;
}
v___jp_3400_:
{
lean_object* v___x_3403_; 
lean_inc_ref(v___y_3401_);
if (v_isShared_3396_ == 0)
{
lean_ctor_set_tag(v___x_3395_, 0);
lean_ctor_set(v___x_3395_, 0, v___y_3401_);
v___x_3403_ = v___x_3395_;
goto v_reusejp_3402_;
}
else
{
lean_object* v_reuseFailAlloc_3405_; 
v_reuseFailAlloc_3405_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3405_, 0, v___y_3401_);
v___x_3403_ = v_reuseFailAlloc_3405_;
goto v_reusejp_3402_;
}
v_reusejp_3402_:
{
uint8_t v_tag_3404_; 
v_tag_3404_ = 0;
struct lean_results_1 _res = {v___x_3403_, v_tag_3404_};
return _res;
}
}
}
else
{
uint8_t v_tag_3414_; 
lean_del_object(v___x_3395_);
lean_dec(v_val_3393_);
v_tag_3414_ = 1;
struct lean_results_1 _res = {v___y_3398_, v_tag_3414_};
return _res;
}
}
}
else
{
lean_object* v___x_3416_; uint8_t v_tag_3417_; 
lean_dec(v___y_3391_);
v___x_3416_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_3417_ = 0;
struct lean_results_1 _res = {v___x_3416_, v_tag_3417_};
return _res;
}
}
else
{
uint8_t v_tag_3418_; 
v_tag_3418_ = 1;
struct lean_results_1 _res = {v___y_3391_, v_tag_3418_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Fin_reduceBNe___redArg___boxed(lean_object* v_e_3419_, lean_object* v_a_3420_, lean_object* v_a_3421_, lean_object* v_a_3422_, lean_object* v_a_3423_, lean_object* v_a_3424_){
_start:
{
lean_object* v_res_3425_; 
{
struct lean_results_1 _res = l_Fin_reduceBNe___redArg(v_e_3419_, v_a_3420_, v_a_3421_, v_a_3422_, v_a_3423_);
v_res_3425_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3425_, 0, _res.v0);
}
lean_dec(v_a_3423_);
lean_dec_ref(v_a_3422_);
lean_dec(v_a_3421_);
lean_dec_ref(v_a_3420_);
lean_dec_ref(v_e_3419_);
return v_res_3425_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceBNe(lean_object* v_e_3426_, lean_object* v_a_3427_, lean_object* v_a_3428_, lean_object* v_a_3429_, lean_object* v_a_3430_, lean_object* v_a_3431_, lean_object* v_a_3432_, lean_object* v_a_3433_){
_start:
{
return l_Fin_reduceBNe___redArg(v_e_3426_, v_a_3430_, v_a_3431_, v_a_3432_, v_a_3433_);
}
}
LEAN_EXPORT lean_object* l_Fin_reduceBNe___boxed(lean_object* v_e_3437_, lean_object* v_a_3438_, lean_object* v_a_3439_, lean_object* v_a_3440_, lean_object* v_a_3441_, lean_object* v_a_3442_, lean_object* v_a_3443_, lean_object* v_a_3444_, lean_object* v_a_3445_){
_start:
{
lean_object* v_res_3446_; 
{
struct lean_results_1 _res = l_Fin_reduceBNe(v_e_3437_, v_a_3438_, v_a_3439_, v_a_3440_, v_a_3441_, v_a_3442_, v_a_3443_, v_a_3444_);
v_res_3446_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3446_, 0, _res.v0);
}
lean_dec(v_a_3444_);
lean_dec_ref(v_a_3443_);
lean_dec(v_a_3442_);
lean_dec_ref(v_a_3441_);
lean_dec(v_a_3440_);
lean_dec_ref(v_a_3439_);
lean_dec(v_a_3438_);
lean_dec_ref(v_e_3437_);
return v_res_3446_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBNe_declare__141_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1962683155____hygCtx___hyg_28_(){
_start:
{
lean_object* v___x_3466_; lean_object* v___x_3467_; lean_object* v___x_3468_; 
v___x_3466_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBNe_declare__141___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1962683155____hygCtx___hyg_28_));
v___x_3467_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBNe_declare__141___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1962683155____hygCtx___hyg_28_));
v___x_3468_ = lean_alloc_closure((void*)(l_Fin_reduceBNe___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinDSimproc(v___x_3466_, v___x_3467_, v___x_3468_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBNe_declare__141_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1962683155____hygCtx___hyg_28____boxed(lean_object* v_a_3471_){
_start:
{
lean_object* v_res_3472_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBNe_declare__141_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1962683155____hygCtx___hyg_28_();
v_res_3472_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3472_, 0, _res.v0);
}
return v_res_3472_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBNe___regBuiltin_Fin_reduceBNe_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1962683155____hygCtx___hyg_30_(void){
_start:
{
lean_object* v___x_3473_; lean_object* v___x_3474_; 
v___x_3473_ = lean_alloc_closure((void*)(l_Fin_reduceBNe___boxed), 9, 0);
v___x_3474_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3474_, 0, v___x_3473_);
return v___x_3474_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBNe___regBuiltin_Fin_reduceBNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1962683155____hygCtx___hyg_30_(){
_start:
{
lean_object* v___x_3476_; uint8_t v___x_3477_; lean_object* v___x_3478_; 
v___x_3476_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBNe_declare__141___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1962683155____hygCtx___hyg_28_));
v___x_3477_ = 1;
v___x_3478_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBNe___regBuiltin_Fin_reduceBNe_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1962683155____hygCtx___hyg_30_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBNe___regBuiltin_Fin_reduceBNe_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1962683155____hygCtx___hyg_30__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBNe___regBuiltin_Fin_reduceBNe_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1962683155____hygCtx___hyg_30_);
return l_Lean_Meta_Simp_addSimprocBuiltinAttr(v___x_3476_, v___x_3477_, v___x_3478_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBNe___regBuiltin_Fin_reduceBNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1962683155____hygCtx___hyg_30____boxed(lean_object* v_a_3481_){
_start:
{
lean_object* v_res_3482_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBNe___regBuiltin_Fin_reduceBNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1962683155____hygCtx___hyg_30_();
v_res_3482_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3482_, 0, _res.v0);
}
return v_res_3482_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBNe___regBuiltin_Fin_reduceBNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1962683155____hygCtx___hyg_32_(){
_start:
{
lean_object* v___x_3484_; uint8_t v___x_3485_; lean_object* v___x_3486_; 
v___x_3484_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBNe_declare__141___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1962683155____hygCtx___hyg_28_));
v___x_3485_ = 1;
v___x_3486_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBNe___regBuiltin_Fin_reduceBNe_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1962683155____hygCtx___hyg_30_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBNe___regBuiltin_Fin_reduceBNe_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1962683155____hygCtx___hyg_30__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBNe___regBuiltin_Fin_reduceBNe_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1962683155____hygCtx___hyg_30_);
return l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(v___x_3484_, v___x_3485_, v___x_3486_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBNe___regBuiltin_Fin_reduceBNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1962683155____hygCtx___hyg_32____boxed(lean_object* v_a_3489_){
_start:
{
lean_object* v_res_3490_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBNe___regBuiltin_Fin_reduceBNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1962683155____hygCtx___hyg_32_();
v_res_3490_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3490_, 0, _res.v0);
}
return v_res_3490_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_isValue___redArg(lean_object* v_e_3491_, lean_object* v_a_3492_, lean_object* v_a_3493_, lean_object* v_a_3494_, lean_object* v_a_3495_){
_start:
{
lean_object* v___y_3500_; uint8_t v___y_3501_; 
lean_inc_ref(v_e_3491_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_3491_, v_a_3493_);
v___y_3500_ = _res.v0;
v___y_3501_ = _res.v1;
}
if (v___y_3501_ == 0)
{
lean_object* v___x_3502_; uint8_t v___x_3503_; 
v___x_3502_ = l_Lean_Expr_cleanupAnnotations(v___y_3500_);
lean_dec(v___y_3500_);
v___x_3503_ = l_Lean_Expr_isApp(v___x_3502_);
if (v___x_3503_ == 0)
{
lean_dec_ref(v___x_3502_);
lean_dec_ref(v_e_3491_);
goto v___jp_3497_;
}
else
{
lean_object* v___x_3504_; uint8_t v___x_3505_; 
v___x_3504_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3502_);
lean_dec_ref(v___x_3502_);
v___x_3505_ = l_Lean_Expr_isApp(v___x_3504_);
if (v___x_3505_ == 0)
{
lean_dec_ref(v___x_3504_);
lean_dec_ref(v_e_3491_);
goto v___jp_3497_;
}
else
{
lean_object* v___x_3506_; uint8_t v___x_3507_; 
v___x_3506_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3504_);
v___x_3507_ = l_Lean_Expr_isApp(v___x_3506_);
if (v___x_3507_ == 0)
{
lean_dec_ref(v___x_3506_);
lean_dec_ref(v___x_3504_);
lean_dec_ref(v_e_3491_);
goto v___jp_3497_;
}
else
{
lean_object* v___x_3508_; lean_object* v___x_3509_; uint8_t v___x_3510_; 
v___x_3508_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3506_);
lean_dec_ref(v___x_3506_);
v___x_3509_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__3));
v___x_3510_ = l_Lean_Expr_isConstOf(v___x_3508_, v___x_3509_);
lean_dec_ref(v___x_3508_);
if (v___x_3510_ == 0)
{
lean_dec_ref(v___x_3504_);
lean_dec_ref(v_e_3491_);
goto v___jp_3497_;
}
else
{
lean_object* v_arg_3511_; lean_object* v___y_3512_; uint8_t v___y_3513_; 
v_arg_3511_ = lean_ctor_get(v___x_3504_, 1);
lean_inc_ref(v_arg_3511_);
lean_dec_ref(v___x_3504_);
lean_inc_ref(v_e_3491_);
{
struct lean_results_1 _res = l_Lean_Meta_getFinValue_x3f(v_e_3491_, v_a_3492_, v_a_3493_, v_a_3494_, v_a_3495_);
v___y_3512_ = _res.v0;
v___y_3513_ = _res.v1;
}
if (v___y_3513_ == 0)
{
if (lean_obj_tag(v___y_3512_) == 1)
{
lean_object* v_val_3514_; lean_object* v_fst_3515_; lean_object* v_snd_3516_; lean_object* v___y_3517_; uint8_t v___y_3518_; 
v_val_3514_ = lean_ctor_get(v___y_3512_, 0);
lean_inc(v_val_3514_);
lean_dec_ref_known(v___y_3512_, 1);
v_fst_3515_ = lean_ctor_get(v_val_3514_, 0);
lean_inc(v_fst_3515_);
v_snd_3516_ = lean_ctor_get(v_val_3514_, 1);
lean_inc(v_snd_3516_);
lean_dec(v_val_3514_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v_arg_3511_, v_a_3492_, v_a_3493_, v_a_3494_, v_a_3495_);
v___y_3517_ = _res.v0;
v___y_3518_ = _res.v1;
}
lean_dec_ref(v_arg_3511_);
if (v___y_3518_ == 0)
{
if (lean_obj_tag(v___y_3517_) == 1)
{
lean_object* v_val_3519_; lean_object* v___x_3521_; uint8_t v_isShared_3522_; uint8_t v_isSharedCheck_3545_; 
v_val_3519_ = lean_ctor_get(v___y_3517_, 0);
v_isSharedCheck_3545_ = !lean_is_exclusive(v___y_3517_);
if (v_isSharedCheck_3545_ == 0)
{
v___x_3521_ = v___y_3517_;
v_isShared_3522_ = v_isSharedCheck_3545_;
goto v_resetjp_3520_;
}
else
{
lean_inc(v_val_3519_);
lean_dec(v___y_3517_);
v___x_3521_ = lean_box(0);
v_isShared_3522_ = v_isSharedCheck_3545_;
goto v_resetjp_3520_;
}
v_resetjp_3520_:
{
uint8_t v___x_3523_; 
v___x_3523_ = lean_nat_dec_lt(v_val_3519_, v_fst_3515_);
lean_dec(v_val_3519_);
if (v___x_3523_ == 0)
{
lean_object* v_r_3524_; lean_object* v___x_3525_; lean_object* v___x_3526_; lean_object* v___x_3527_; lean_object* v___x_3528_; lean_object* v___x_3529_; lean_object* v___x_3530_; lean_object* v___x_3531_; lean_object* v___x_3532_; lean_object* v___x_3533_; lean_object* v___x_3534_; lean_object* v___x_3535_; lean_object* v___x_3536_; lean_object* v___x_3538_; 
lean_dec_ref(v_e_3491_);
v_r_3524_ = l_Lean_mkRawNatLit(v_snd_3516_);
v___x_3525_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6);
v___x_3526_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9);
lean_inc(v_fst_3515_);
v___x_3527_ = l_Lean_mkNatLit(v_fst_3515_);
lean_inc_ref(v___x_3527_);
v___x_3528_ = l_Lean_Expr_app___override(v___x_3526_, v___x_3527_);
v___x_3529_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12);
v___x_3530_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16);
v___x_3531_ = lean_unsigned_to_nat(1u);
v___x_3532_ = lean_nat_sub(v_fst_3515_, v___x_3531_);
lean_dec(v_fst_3515_);
v___x_3533_ = l_Lean_mkNatLit(v___x_3532_);
v___x_3534_ = l_Lean_Expr_app___override(v___x_3530_, v___x_3533_);
lean_inc_ref(v_r_3524_);
v___x_3535_ = l_Lean_mkApp3(v___x_3529_, v___x_3527_, v___x_3534_, v_r_3524_);
v___x_3536_ = l_Lean_mkApp3(v___x_3525_, v___x_3528_, v_r_3524_, v___x_3535_);
if (v_isShared_3522_ == 0)
{
lean_ctor_set_tag(v___x_3521_, 0);
lean_ctor_set(v___x_3521_, 0, v___x_3536_);
v___x_3538_ = v___x_3521_;
goto v_reusejp_3537_;
}
else
{
lean_object* v_reuseFailAlloc_3540_; 
v_reuseFailAlloc_3540_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3540_, 0, v___x_3536_);
v___x_3538_ = v_reuseFailAlloc_3540_;
goto v_reusejp_3537_;
}
v_reusejp_3537_:
{
uint8_t v_tag_3539_; 
v_tag_3539_ = 0;
struct lean_results_1 _res = {v___x_3538_, v_tag_3539_};
return _res;
}
}
else
{
lean_object* v___x_3542_; 
lean_dec(v_snd_3516_);
lean_dec(v_fst_3515_);
if (v_isShared_3522_ == 0)
{
lean_ctor_set_tag(v___x_3521_, 0);
lean_ctor_set(v___x_3521_, 0, v_e_3491_);
v___x_3542_ = v___x_3521_;
goto v_reusejp_3541_;
}
else
{
lean_object* v_reuseFailAlloc_3544_; 
v_reuseFailAlloc_3544_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3544_, 0, v_e_3491_);
v___x_3542_ = v_reuseFailAlloc_3544_;
goto v_reusejp_3541_;
}
v_reusejp_3541_:
{
uint8_t v_tag_3543_; 
v_tag_3543_ = 0;
struct lean_results_1 _res = {v___x_3542_, v_tag_3543_};
return _res;
}
}
}
}
else
{
lean_object* v___x_3546_; uint8_t v_tag_3547_; 
lean_dec(v___y_3517_);
lean_dec(v_snd_3516_);
lean_dec(v_fst_3515_);
lean_dec_ref(v_e_3491_);
v___x_3546_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_3547_ = 0;
struct lean_results_1 _res = {v___x_3546_, v_tag_3547_};
return _res;
}
}
else
{
uint8_t v_tag_3548_; 
lean_dec(v_snd_3516_);
lean_dec(v_fst_3515_);
lean_dec_ref(v_e_3491_);
v_tag_3548_ = 1;
struct lean_results_1 _res = {v___y_3517_, v_tag_3548_};
return _res;
}
}
else
{
lean_object* v___x_3549_; uint8_t v_tag_3550_; 
lean_dec(v___y_3512_);
lean_dec_ref(v_arg_3511_);
lean_dec_ref(v_e_3491_);
v___x_3549_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_3550_ = 0;
struct lean_results_1 _res = {v___x_3549_, v_tag_3550_};
return _res;
}
}
else
{
uint8_t v_tag_3551_; 
lean_dec_ref(v_arg_3511_);
lean_dec_ref(v_e_3491_);
v_tag_3551_ = 1;
struct lean_results_1 _res = {v___y_3512_, v_tag_3551_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_3552_; 
lean_dec_ref(v_e_3491_);
v_tag_3552_ = 1;
struct lean_results_1 _res = {v___y_3500_, v_tag_3552_};
return _res;
}
v___jp_3497_:
{
lean_object* v___x_3498_; uint8_t v_tag_3499_; 
v___x_3498_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_3499_ = 0;
struct lean_results_1 _res = {v___x_3498_, v_tag_3499_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Fin_isValue___redArg___boxed(lean_object* v_e_3553_, lean_object* v_a_3554_, lean_object* v_a_3555_, lean_object* v_a_3556_, lean_object* v_a_3557_, lean_object* v_a_3558_){
_start:
{
lean_object* v_res_3559_; 
{
struct lean_results_1 _res = l_Fin_isValue___redArg(v_e_3553_, v_a_3554_, v_a_3555_, v_a_3556_, v_a_3557_);
v_res_3559_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3559_, 0, _res.v0);
}
lean_dec(v_a_3557_);
lean_dec_ref(v_a_3556_);
lean_dec(v_a_3555_);
lean_dec_ref(v_a_3554_);
return v_res_3559_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_isValue(lean_object* v_e_3560_, lean_object* v_a_3561_, lean_object* v_a_3562_, lean_object* v_a_3563_, lean_object* v_a_3564_, lean_object* v_a_3565_, lean_object* v_a_3566_, lean_object* v_a_3567_){
_start:
{
return l_Fin_isValue___redArg(v_e_3560_, v_a_3564_, v_a_3565_, v_a_3566_, v_a_3567_);
}
}
LEAN_EXPORT lean_object* l_Fin_isValue___boxed(lean_object* v_e_3571_, lean_object* v_a_3572_, lean_object* v_a_3573_, lean_object* v_a_3574_, lean_object* v_a_3575_, lean_object* v_a_3576_, lean_object* v_a_3577_, lean_object* v_a_3578_, lean_object* v_a_3579_){
_start:
{
lean_object* v_res_3580_; 
{
struct lean_results_1 _res = l_Fin_isValue(v_e_3571_, v_a_3572_, v_a_3573_, v_a_3574_, v_a_3575_, v_a_3576_, v_a_3577_, v_a_3578_);
v_res_3580_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3580_, 0, _res.v0);
}
lean_dec(v_a_3578_);
lean_dec_ref(v_a_3577_);
lean_dec(v_a_3576_);
lean_dec_ref(v_a_3575_);
lean_dec(v_a_3574_);
lean_dec_ref(v_a_3573_);
lean_dec(v_a_3572_);
return v_res_3580_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_isValue_declare__146_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2142250532____hygCtx___hyg_24_(){
_start:
{
lean_object* v___x_3599_; lean_object* v___x_3600_; lean_object* v___x_3601_; 
v___x_3599_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_isValue_declare__146___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2142250532____hygCtx___hyg_24_));
v___x_3600_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_isValue_declare__146___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2142250532____hygCtx___hyg_24_));
v___x_3601_ = lean_alloc_closure((void*)(l_Fin_isValue___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinDSimproc(v___x_3599_, v___x_3600_, v___x_3601_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_isValue_declare__146_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2142250532____hygCtx___hyg_24____boxed(lean_object* v_a_3604_){
_start:
{
lean_object* v_res_3605_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_isValue_declare__146_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2142250532____hygCtx___hyg_24_();
v_res_3605_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3605_, 0, _res.v0);
}
return v_res_3605_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_isValue___regBuiltin_Fin_isValue_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2142250532____hygCtx___hyg_26_(void){
_start:
{
lean_object* v___x_3606_; lean_object* v___x_3607_; 
v___x_3606_ = lean_alloc_closure((void*)(l_Fin_isValue___boxed), 9, 0);
v___x_3607_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3607_, 0, v___x_3606_);
return v___x_3607_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_isValue___regBuiltin_Fin_isValue_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2142250532____hygCtx___hyg_26_(){
_start:
{
lean_object* v___x_3609_; uint8_t v___x_3610_; lean_object* v___x_3611_; 
v___x_3609_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_isValue_declare__146___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2142250532____hygCtx___hyg_24_));
v___x_3610_ = 1;
v___x_3611_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_isValue___regBuiltin_Fin_isValue_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2142250532____hygCtx___hyg_26_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_isValue___regBuiltin_Fin_isValue_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2142250532____hygCtx___hyg_26__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_isValue___regBuiltin_Fin_isValue_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2142250532____hygCtx___hyg_26_);
return l_Lean_Meta_Simp_addSimprocBuiltinAttr(v___x_3609_, v___x_3610_, v___x_3611_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_isValue___regBuiltin_Fin_isValue_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2142250532____hygCtx___hyg_26____boxed(lean_object* v_a_3614_){
_start:
{
lean_object* v_res_3615_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_isValue___regBuiltin_Fin_isValue_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2142250532____hygCtx___hyg_26_();
v_res_3615_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3615_, 0, _res.v0);
}
return v_res_3615_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_isValue___regBuiltin_Fin_isValue_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2142250532____hygCtx___hyg_28_(){
_start:
{
lean_object* v___x_3617_; uint8_t v___x_3618_; lean_object* v___x_3619_; 
v___x_3617_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_isValue_declare__146___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2142250532____hygCtx___hyg_24_));
v___x_3618_ = 1;
v___x_3619_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_isValue___regBuiltin_Fin_isValue_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2142250532____hygCtx___hyg_26_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_isValue___regBuiltin_Fin_isValue_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2142250532____hygCtx___hyg_26__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_isValue___regBuiltin_Fin_isValue_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2142250532____hygCtx___hyg_26_);
return l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(v___x_3617_, v___x_3618_, v___x_3619_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_isValue___regBuiltin_Fin_isValue_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2142250532____hygCtx___hyg_28____boxed(lean_object* v_a_3622_){
_start:
{
lean_object* v_res_3623_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_isValue___regBuiltin_Fin_isValue_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2142250532____hygCtx___hyg_28_();
v_res_3623_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3623_, 0, _res.v0);
}
return v_res_3623_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceFinMk___redArg(lean_object* v_e_3628_, lean_object* v_a_3629_, lean_object* v_a_3630_, lean_object* v_a_3631_, lean_object* v_a_3632_){
_start:
{
lean_object* v___y_3637_; uint8_t v___y_3638_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_3628_, v_a_3630_);
v___y_3637_ = _res.v0;
v___y_3638_ = _res.v1;
}
if (v___y_3638_ == 0)
{
lean_object* v___x_3639_; uint8_t v___x_3640_; 
v___x_3639_ = l_Lean_Expr_cleanupAnnotations(v___y_3637_);
lean_dec(v___y_3637_);
v___x_3640_ = l_Lean_Expr_isApp(v___x_3639_);
if (v___x_3640_ == 0)
{
lean_dec_ref(v___x_3639_);
goto v___jp_3634_;
}
else
{
lean_object* v___x_3641_; uint8_t v___x_3642_; 
v___x_3641_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3639_);
lean_dec_ref(v___x_3639_);
v___x_3642_ = l_Lean_Expr_isApp(v___x_3641_);
if (v___x_3642_ == 0)
{
lean_dec_ref(v___x_3641_);
goto v___jp_3634_;
}
else
{
lean_object* v___x_3643_; uint8_t v___x_3644_; 
v___x_3643_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3641_);
v___x_3644_ = l_Lean_Expr_isApp(v___x_3643_);
if (v___x_3644_ == 0)
{
lean_dec_ref(v___x_3643_);
lean_dec_ref(v___x_3641_);
goto v___jp_3634_;
}
else
{
lean_object* v___x_3645_; lean_object* v___x_3646_; uint8_t v___x_3647_; 
v___x_3645_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3643_);
v___x_3646_ = ((lean_object*)(l_Fin_reduceFinMk___redArg___closed__1));
v___x_3647_ = l_Lean_Expr_isConstOf(v___x_3645_, v___x_3646_);
lean_dec_ref(v___x_3645_);
if (v___x_3647_ == 0)
{
lean_dec_ref(v___x_3643_);
lean_dec_ref(v___x_3641_);
goto v___jp_3634_;
}
else
{
lean_object* v_arg_3648_; lean_object* v_arg_3649_; lean_object* v___y_3650_; uint8_t v___y_3651_; 
v_arg_3648_ = lean_ctor_get(v___x_3641_, 1);
lean_inc_ref(v_arg_3648_);
lean_dec_ref(v___x_3641_);
v_arg_3649_ = lean_ctor_get(v___x_3643_, 1);
lean_inc_ref(v_arg_3649_);
lean_dec_ref(v___x_3643_);
{
struct lean_results_1 _res = l_Lean_Meta_evalNat(v_arg_3649_, v_a_3629_, v_a_3630_, v_a_3631_, v_a_3632_);
v___y_3650_ = _res.v0;
v___y_3651_ = _res.v1;
}
if (v___y_3651_ == 0)
{
if (lean_obj_tag(v___y_3650_) == 1)
{
lean_object* v_val_3652_; lean_object* v___y_3653_; uint8_t v___y_3654_; 
v_val_3652_ = lean_ctor_get(v___y_3650_, 0);
lean_inc(v_val_3652_);
lean_dec_ref_known(v___y_3650_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v_arg_3648_, v_a_3629_, v_a_3630_, v_a_3631_, v_a_3632_);
v___y_3653_ = _res.v0;
v___y_3654_ = _res.v1;
}
lean_dec_ref(v_arg_3648_);
if (v___y_3654_ == 0)
{
if (lean_obj_tag(v___y_3653_) == 1)
{
lean_object* v_val_3655_; lean_object* v___x_3657_; uint8_t v_isShared_3658_; uint8_t v_isSharedCheck_3681_; 
v_val_3655_ = lean_ctor_get(v___y_3653_, 0);
v_isSharedCheck_3681_ = !lean_is_exclusive(v___y_3653_);
if (v_isSharedCheck_3681_ == 0)
{
v___x_3657_ = v___y_3653_;
v_isShared_3658_ = v_isSharedCheck_3681_;
goto v_resetjp_3656_;
}
else
{
lean_inc(v_val_3655_);
lean_dec(v___y_3653_);
v___x_3657_ = lean_box(0);
v_isShared_3658_ = v_isSharedCheck_3681_;
goto v_resetjp_3656_;
}
v_resetjp_3656_:
{
lean_object* v___x_3659_; uint8_t v___x_3660_; 
v___x_3659_ = lean_unsigned_to_nat(0u);
v___x_3660_ = lean_nat_dec_eq(v_val_3652_, v___x_3659_);
if (v___x_3660_ == 0)
{
lean_object* v___x_3661_; lean_object* v_r_3662_; lean_object* v___x_3663_; lean_object* v___x_3664_; lean_object* v___x_3665_; lean_object* v___x_3666_; lean_object* v___x_3667_; lean_object* v___x_3668_; lean_object* v___x_3669_; lean_object* v___x_3670_; lean_object* v___x_3671_; lean_object* v___x_3672_; lean_object* v___x_3673_; lean_object* v___x_3674_; lean_object* v___x_3676_; 
v___x_3661_ = lean_nat_mod(v_val_3655_, v_val_3652_);
lean_dec(v_val_3655_);
v_r_3662_ = l_Lean_mkRawNatLit(v___x_3661_);
v___x_3663_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6);
v___x_3664_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9);
lean_inc(v_val_3652_);
v___x_3665_ = l_Lean_mkNatLit(v_val_3652_);
lean_inc_ref(v___x_3665_);
v___x_3666_ = l_Lean_Expr_app___override(v___x_3664_, v___x_3665_);
v___x_3667_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12);
v___x_3668_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16);
v___x_3669_ = lean_unsigned_to_nat(1u);
v___x_3670_ = lean_nat_sub(v_val_3652_, v___x_3669_);
lean_dec(v_val_3652_);
v___x_3671_ = l_Lean_mkNatLit(v___x_3670_);
v___x_3672_ = l_Lean_Expr_app___override(v___x_3668_, v___x_3671_);
lean_inc_ref(v_r_3662_);
v___x_3673_ = l_Lean_mkApp3(v___x_3667_, v___x_3665_, v___x_3672_, v_r_3662_);
v___x_3674_ = l_Lean_mkApp3(v___x_3663_, v___x_3666_, v_r_3662_, v___x_3673_);
if (v_isShared_3658_ == 0)
{
lean_ctor_set_tag(v___x_3657_, 0);
lean_ctor_set(v___x_3657_, 0, v___x_3674_);
v___x_3676_ = v___x_3657_;
goto v_reusejp_3675_;
}
else
{
lean_object* v_reuseFailAlloc_3678_; 
v_reuseFailAlloc_3678_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3678_, 0, v___x_3674_);
v___x_3676_ = v_reuseFailAlloc_3678_;
goto v_reusejp_3675_;
}
v_reusejp_3675_:
{
uint8_t v_tag_3677_; 
v_tag_3677_ = 0;
struct lean_results_1 _res = {v___x_3676_, v_tag_3677_};
return _res;
}
}
else
{
lean_object* v___x_3679_; uint8_t v_tag_3680_; 
lean_del_object(v___x_3657_);
lean_dec(v_val_3655_);
lean_dec(v_val_3652_);
v___x_3679_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_3680_ = 0;
struct lean_results_1 _res = {v___x_3679_, v_tag_3680_};
return _res;
}
}
}
else
{
lean_object* v___x_3682_; uint8_t v_tag_3683_; 
lean_dec(v___y_3653_);
lean_dec(v_val_3652_);
v___x_3682_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_3683_ = 0;
struct lean_results_1 _res = {v___x_3682_, v_tag_3683_};
return _res;
}
}
else
{
uint8_t v_tag_3684_; 
lean_dec(v_val_3652_);
v_tag_3684_ = 1;
struct lean_results_1 _res = {v___y_3653_, v_tag_3684_};
return _res;
}
}
else
{
lean_object* v___x_3685_; uint8_t v_tag_3686_; 
lean_dec(v___y_3650_);
lean_dec_ref(v_arg_3648_);
v___x_3685_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_3686_ = 0;
struct lean_results_1 _res = {v___x_3685_, v_tag_3686_};
return _res;
}
}
else
{
uint8_t v_tag_3687_; 
lean_dec_ref(v_arg_3648_);
v_tag_3687_ = 1;
struct lean_results_1 _res = {v___y_3650_, v_tag_3687_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_3688_; 
v_tag_3688_ = 1;
struct lean_results_1 _res = {v___y_3637_, v_tag_3688_};
return _res;
}
v___jp_3634_:
{
lean_object* v___x_3635_; uint8_t v_tag_3636_; 
v___x_3635_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_3636_ = 0;
struct lean_results_1 _res = {v___x_3635_, v_tag_3636_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Fin_reduceFinMk___redArg___boxed(lean_object* v_e_3689_, lean_object* v_a_3690_, lean_object* v_a_3691_, lean_object* v_a_3692_, lean_object* v_a_3693_, lean_object* v_a_3694_){
_start:
{
lean_object* v_res_3695_; 
{
struct lean_results_1 _res = l_Fin_reduceFinMk___redArg(v_e_3689_, v_a_3690_, v_a_3691_, v_a_3692_, v_a_3693_);
v_res_3695_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3695_, 0, _res.v0);
}
lean_dec(v_a_3693_);
lean_dec_ref(v_a_3692_);
lean_dec(v_a_3691_);
lean_dec_ref(v_a_3690_);
return v_res_3695_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceFinMk(lean_object* v_e_3696_, lean_object* v_a_3697_, lean_object* v_a_3698_, lean_object* v_a_3699_, lean_object* v_a_3700_, lean_object* v_a_3701_, lean_object* v_a_3702_, lean_object* v_a_3703_){
_start:
{
return l_Fin_reduceFinMk___redArg(v_e_3696_, v_a_3700_, v_a_3701_, v_a_3702_, v_a_3703_);
}
}
LEAN_EXPORT lean_object* l_Fin_reduceFinMk___boxed(lean_object* v_e_3707_, lean_object* v_a_3708_, lean_object* v_a_3709_, lean_object* v_a_3710_, lean_object* v_a_3711_, lean_object* v_a_3712_, lean_object* v_a_3713_, lean_object* v_a_3714_, lean_object* v_a_3715_){
_start:
{
lean_object* v_res_3716_; 
{
struct lean_results_1 _res = l_Fin_reduceFinMk(v_e_3707_, v_a_3708_, v_a_3709_, v_a_3710_, v_a_3711_, v_a_3712_, v_a_3713_, v_a_3714_);
v_res_3716_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3716_, 0, _res.v0);
}
lean_dec(v_a_3714_);
lean_dec_ref(v_a_3713_);
lean_dec(v_a_3712_);
lean_dec_ref(v_a_3711_);
lean_dec(v_a_3710_);
lean_dec_ref(v_a_3709_);
lean_dec(v_a_3708_);
return v_res_3716_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceFinMk_declare__151_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_949825538____hygCtx___hyg_21_(){
_start:
{
lean_object* v___x_3733_; lean_object* v___x_3734_; lean_object* v___x_3735_; 
v___x_3733_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceFinMk_declare__151___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_949825538____hygCtx___hyg_21_));
v___x_3734_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceFinMk_declare__151___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_949825538____hygCtx___hyg_21_));
v___x_3735_ = lean_alloc_closure((void*)(l_Fin_reduceFinMk___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinDSimproc(v___x_3733_, v___x_3734_, v___x_3735_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceFinMk_declare__151_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_949825538____hygCtx___hyg_21____boxed(lean_object* v_a_3738_){
_start:
{
lean_object* v_res_3739_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceFinMk_declare__151_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_949825538____hygCtx___hyg_21_();
v_res_3739_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3739_, 0, _res.v0);
}
return v_res_3739_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceFinMk___regBuiltin_Fin_reduceFinMk_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_949825538____hygCtx___hyg_23_(void){
_start:
{
lean_object* v___x_3740_; lean_object* v___x_3741_; 
v___x_3740_ = lean_alloc_closure((void*)(l_Fin_reduceFinMk___boxed), 9, 0);
v___x_3741_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3741_, 0, v___x_3740_);
return v___x_3741_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceFinMk___regBuiltin_Fin_reduceFinMk_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_949825538____hygCtx___hyg_23_(){
_start:
{
lean_object* v___x_3743_; uint8_t v___x_3744_; lean_object* v___x_3745_; 
v___x_3743_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceFinMk_declare__151___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_949825538____hygCtx___hyg_21_));
v___x_3744_ = 1;
v___x_3745_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceFinMk___regBuiltin_Fin_reduceFinMk_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_949825538____hygCtx___hyg_23_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceFinMk___regBuiltin_Fin_reduceFinMk_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_949825538____hygCtx___hyg_23__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceFinMk___regBuiltin_Fin_reduceFinMk_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_949825538____hygCtx___hyg_23_);
return l_Lean_Meta_Simp_addSimprocBuiltinAttr(v___x_3743_, v___x_3744_, v___x_3745_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceFinMk___regBuiltin_Fin_reduceFinMk_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_949825538____hygCtx___hyg_23____boxed(lean_object* v_a_3748_){
_start:
{
lean_object* v_res_3749_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceFinMk___regBuiltin_Fin_reduceFinMk_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_949825538____hygCtx___hyg_23_();
v_res_3749_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3749_, 0, _res.v0);
}
return v_res_3749_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceFinMk___regBuiltin_Fin_reduceFinMk_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_949825538____hygCtx___hyg_25_(){
_start:
{
lean_object* v___x_3751_; uint8_t v___x_3752_; lean_object* v___x_3753_; 
v___x_3751_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceFinMk_declare__151___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_949825538____hygCtx___hyg_21_));
v___x_3752_ = 1;
v___x_3753_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceFinMk___regBuiltin_Fin_reduceFinMk_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_949825538____hygCtx___hyg_23_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceFinMk___regBuiltin_Fin_reduceFinMk_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_949825538____hygCtx___hyg_23__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceFinMk___regBuiltin_Fin_reduceFinMk_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_949825538____hygCtx___hyg_23_);
return l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(v___x_3751_, v___x_3752_, v___x_3753_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceFinMk___regBuiltin_Fin_reduceFinMk_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_949825538____hygCtx___hyg_25____boxed(lean_object* v_a_3756_){
_start:
{
lean_object* v_res_3757_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceFinMk___regBuiltin_Fin_reduceFinMk_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_949825538____hygCtx___hyg_25_();
v_res_3757_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3757_, 0, _res.v0);
}
return v_res_3757_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceOfNat___redArg(lean_object* v_e_3761_, lean_object* v_a_3762_, lean_object* v_a_3763_, lean_object* v_a_3764_, lean_object* v_a_3765_){
_start:
{
lean_object* v___x_3770_; lean_object* v___x_3771_; uint8_t v___x_3772_; 
v___x_3770_ = ((lean_object*)(l_Fin_reduceOfNat___redArg___closed__0));
v___x_3771_ = lean_unsigned_to_nat(3u);
v___x_3772_ = l_Lean_Expr_isAppOfArity(v_e_3761_, v___x_3770_, v___x_3771_);
if (v___x_3772_ == 0)
{
lean_object* v___x_3773_; uint8_t v_tag_3774_; 
v___x_3773_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_3774_ = 0;
struct lean_results_1 _res = {v___x_3773_, v_tag_3774_};
return _res;
}
else
{
lean_object* v___x_3775_; lean_object* v___x_3776_; lean_object* v___x_3777_; lean_object* v___y_3778_; uint8_t v___y_3779_; 
v___x_3775_ = l_Lean_Expr_appFn_x21(v_e_3761_);
v___x_3776_ = l_Lean_Expr_appFn_x21(v___x_3775_);
lean_dec_ref(v___x_3775_);
v___x_3777_ = l_Lean_Expr_appArg_x21(v___x_3776_);
lean_dec_ref(v___x_3776_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v___x_3777_, v_a_3762_, v_a_3763_, v_a_3764_, v_a_3765_);
v___y_3778_ = _res.v0;
v___y_3779_ = _res.v1;
}
lean_dec_ref(v___x_3777_);
if (v___y_3779_ == 0)
{
if (lean_obj_tag(v___y_3778_) == 1)
{
lean_object* v_val_3780_; lean_object* v_zero_3781_; uint8_t v_isZero_3782_; 
v_val_3780_ = lean_ctor_get(v___y_3778_, 0);
lean_inc(v_val_3780_);
lean_dec_ref_known(v___y_3778_, 1);
v_zero_3781_ = lean_unsigned_to_nat(0u);
v_isZero_3782_ = lean_nat_dec_eq(v_val_3780_, v_zero_3781_);
if (v_isZero_3782_ == 0)
{
lean_object* v_one_3783_; lean_object* v_n_3784_; lean_object* v___x_3785_; lean_object* v___y_3786_; uint8_t v___y_3787_; 
v_one_3783_ = lean_unsigned_to_nat(1u);
v_n_3784_ = lean_nat_sub(v_val_3780_, v_one_3783_);
lean_dec(v_val_3780_);
v___x_3785_ = l_Lean_Expr_appArg_x21(v_e_3761_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v___x_3785_, v_a_3762_, v_a_3763_, v_a_3764_, v_a_3765_);
v___y_3786_ = _res.v0;
v___y_3787_ = _res.v1;
}
lean_dec_ref(v___x_3785_);
if (v___y_3787_ == 0)
{
if (lean_obj_tag(v___y_3786_) == 1)
{
lean_object* v_val_3788_; lean_object* v___x_3790_; uint8_t v_isShared_3791_; uint8_t v_isSharedCheck_3810_; 
v_val_3788_ = lean_ctor_get(v___y_3786_, 0);
v_isSharedCheck_3810_ = !lean_is_exclusive(v___y_3786_);
if (v_isSharedCheck_3810_ == 0)
{
v___x_3790_ = v___y_3786_;
v_isShared_3791_ = v_isSharedCheck_3810_;
goto v_resetjp_3789_;
}
else
{
lean_inc(v_val_3788_);
lean_dec(v___y_3786_);
v___x_3790_ = lean_box(0);
v_isShared_3791_ = v_isSharedCheck_3810_;
goto v_resetjp_3789_;
}
v_resetjp_3789_:
{
lean_object* v___x_3792_; lean_object* v___x_3793_; lean_object* v_r_3794_; lean_object* v___x_3795_; lean_object* v___x_3796_; lean_object* v___x_3797_; lean_object* v___x_3798_; lean_object* v___x_3799_; lean_object* v___x_3800_; lean_object* v___x_3801_; lean_object* v___x_3802_; lean_object* v___x_3803_; lean_object* v___x_3804_; lean_object* v___x_3805_; lean_object* v___x_3807_; 
v___x_3792_ = lean_nat_add(v_n_3784_, v_one_3783_);
lean_dec(v_n_3784_);
v___x_3793_ = lean_nat_mod(v_val_3788_, v___x_3792_);
lean_dec(v_val_3788_);
v_r_3794_ = l_Lean_mkRawNatLit(v___x_3793_);
v___x_3795_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6);
v___x_3796_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9);
lean_inc(v___x_3792_);
v___x_3797_ = l_Lean_mkNatLit(v___x_3792_);
lean_inc_ref(v___x_3797_);
v___x_3798_ = l_Lean_Expr_app___override(v___x_3796_, v___x_3797_);
v___x_3799_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12);
v___x_3800_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16);
v___x_3801_ = lean_nat_sub(v___x_3792_, v_one_3783_);
lean_dec(v___x_3792_);
v___x_3802_ = l_Lean_mkNatLit(v___x_3801_);
v___x_3803_ = l_Lean_Expr_app___override(v___x_3800_, v___x_3802_);
lean_inc_ref(v_r_3794_);
v___x_3804_ = l_Lean_mkApp3(v___x_3799_, v___x_3797_, v___x_3803_, v_r_3794_);
v___x_3805_ = l_Lean_mkApp3(v___x_3795_, v___x_3798_, v_r_3794_, v___x_3804_);
if (v_isShared_3791_ == 0)
{
lean_ctor_set_tag(v___x_3790_, 0);
lean_ctor_set(v___x_3790_, 0, v___x_3805_);
v___x_3807_ = v___x_3790_;
goto v_reusejp_3806_;
}
else
{
lean_object* v_reuseFailAlloc_3809_; 
v_reuseFailAlloc_3809_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3809_, 0, v___x_3805_);
v___x_3807_ = v_reuseFailAlloc_3809_;
goto v_reusejp_3806_;
}
v_reusejp_3806_:
{
uint8_t v_tag_3808_; 
v_tag_3808_ = 0;
struct lean_results_1 _res = {v___x_3807_, v_tag_3808_};
return _res;
}
}
}
else
{
lean_object* v___x_3811_; uint8_t v_tag_3812_; 
lean_dec(v___y_3786_);
lean_dec(v_n_3784_);
v___x_3811_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_3812_ = 0;
struct lean_results_1 _res = {v___x_3811_, v_tag_3812_};
return _res;
}
}
else
{
uint8_t v_tag_3813_; 
lean_dec(v_n_3784_);
v_tag_3813_ = 1;
struct lean_results_1 _res = {v___y_3786_, v_tag_3813_};
return _res;
}
}
else
{
lean_dec(v_val_3780_);
goto v___jp_3767_;
}
}
else
{
lean_dec(v___y_3778_);
goto v___jp_3767_;
}
}
else
{
uint8_t v_tag_3814_; 
v_tag_3814_ = 1;
struct lean_results_1 _res = {v___y_3778_, v_tag_3814_};
return _res;
}
}
v___jp_3767_:
{
lean_object* v___x_3768_; uint8_t v_tag_3769_; 
v___x_3768_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_3769_ = 0;
struct lean_results_1 _res = {v___x_3768_, v_tag_3769_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Fin_reduceOfNat___redArg___boxed(lean_object* v_e_3815_, lean_object* v_a_3816_, lean_object* v_a_3817_, lean_object* v_a_3818_, lean_object* v_a_3819_, lean_object* v_a_3820_){
_start:
{
lean_object* v_res_3821_; 
{
struct lean_results_1 _res = l_Fin_reduceOfNat___redArg(v_e_3815_, v_a_3816_, v_a_3817_, v_a_3818_, v_a_3819_);
v_res_3821_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3821_, 0, _res.v0);
}
lean_dec(v_a_3819_);
lean_dec_ref(v_a_3818_);
lean_dec(v_a_3817_);
lean_dec_ref(v_a_3816_);
lean_dec_ref(v_e_3815_);
return v_res_3821_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceOfNat(lean_object* v_e_3822_, lean_object* v_a_3823_, lean_object* v_a_3824_, lean_object* v_a_3825_, lean_object* v_a_3826_, lean_object* v_a_3827_, lean_object* v_a_3828_, lean_object* v_a_3829_){
_start:
{
return l_Fin_reduceOfNat___redArg(v_e_3822_, v_a_3826_, v_a_3827_, v_a_3828_, v_a_3829_);
}
}
LEAN_EXPORT lean_object* l_Fin_reduceOfNat___boxed(lean_object* v_e_3833_, lean_object* v_a_3834_, lean_object* v_a_3835_, lean_object* v_a_3836_, lean_object* v_a_3837_, lean_object* v_a_3838_, lean_object* v_a_3839_, lean_object* v_a_3840_, lean_object* v_a_3841_){
_start:
{
lean_object* v_res_3842_; 
{
struct lean_results_1 _res = l_Fin_reduceOfNat(v_e_3833_, v_a_3834_, v_a_3835_, v_a_3836_, v_a_3837_, v_a_3838_, v_a_3839_, v_a_3840_);
v_res_3842_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3842_, 0, _res.v0);
}
lean_dec(v_a_3840_);
lean_dec_ref(v_a_3839_);
lean_dec(v_a_3838_);
lean_dec_ref(v_a_3837_);
lean_dec(v_a_3836_);
lean_dec_ref(v_a_3835_);
lean_dec(v_a_3834_);
lean_dec_ref(v_e_3833_);
return v_res_3842_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOfNat_declare__156_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2648448030____hygCtx___hyg_21_(){
_start:
{
lean_object* v___x_3859_; lean_object* v___x_3860_; lean_object* v___x_3861_; 
v___x_3859_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOfNat_declare__156___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2648448030____hygCtx___hyg_21_));
v___x_3860_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOfNat_declare__156___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2648448030____hygCtx___hyg_21_));
v___x_3861_ = lean_alloc_closure((void*)(l_Fin_reduceOfNat___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinDSimproc(v___x_3859_, v___x_3860_, v___x_3861_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOfNat_declare__156_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2648448030____hygCtx___hyg_21____boxed(lean_object* v_a_3864_){
_start:
{
lean_object* v_res_3865_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOfNat_declare__156_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2648448030____hygCtx___hyg_21_();
v_res_3865_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3865_, 0, _res.v0);
}
return v_res_3865_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOfNat___regBuiltin_Fin_reduceOfNat_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2648448030____hygCtx___hyg_23_(void){
_start:
{
lean_object* v___x_3866_; lean_object* v___x_3867_; 
v___x_3866_ = lean_alloc_closure((void*)(l_Fin_reduceOfNat___boxed), 9, 0);
v___x_3867_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3867_, 0, v___x_3866_);
return v___x_3867_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOfNat___regBuiltin_Fin_reduceOfNat_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2648448030____hygCtx___hyg_23_(){
_start:
{
lean_object* v___x_3869_; uint8_t v___x_3870_; lean_object* v___x_3871_; 
v___x_3869_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOfNat_declare__156___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2648448030____hygCtx___hyg_21_));
v___x_3870_ = 1;
v___x_3871_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOfNat___regBuiltin_Fin_reduceOfNat_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2648448030____hygCtx___hyg_23_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOfNat___regBuiltin_Fin_reduceOfNat_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2648448030____hygCtx___hyg_23__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOfNat___regBuiltin_Fin_reduceOfNat_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2648448030____hygCtx___hyg_23_);
return l_Lean_Meta_Simp_addSimprocBuiltinAttr(v___x_3869_, v___x_3870_, v___x_3871_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOfNat___regBuiltin_Fin_reduceOfNat_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2648448030____hygCtx___hyg_23____boxed(lean_object* v_a_3874_){
_start:
{
lean_object* v_res_3875_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOfNat___regBuiltin_Fin_reduceOfNat_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2648448030____hygCtx___hyg_23_();
v_res_3875_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3875_, 0, _res.v0);
}
return v_res_3875_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOfNat___regBuiltin_Fin_reduceOfNat_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2648448030____hygCtx___hyg_25_(){
_start:
{
lean_object* v___x_3877_; uint8_t v___x_3878_; lean_object* v___x_3879_; 
v___x_3877_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOfNat_declare__156___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2648448030____hygCtx___hyg_21_));
v___x_3878_ = 1;
v___x_3879_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOfNat___regBuiltin_Fin_reduceOfNat_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2648448030____hygCtx___hyg_23_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOfNat___regBuiltin_Fin_reduceOfNat_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2648448030____hygCtx___hyg_23__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOfNat___regBuiltin_Fin_reduceOfNat_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2648448030____hygCtx___hyg_23_);
return l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(v___x_3877_, v___x_3878_, v___x_3879_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOfNat___regBuiltin_Fin_reduceOfNat_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2648448030____hygCtx___hyg_25____boxed(lean_object* v_a_3882_){
_start:
{
lean_object* v_res_3883_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOfNat___regBuiltin_Fin_reduceOfNat_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2648448030____hygCtx___hyg_25_();
v_res_3883_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3883_, 0, _res.v0);
}
return v_res_3883_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceCastSucc___redArg(lean_object* v_e_3888_, lean_object* v_a_3889_, lean_object* v_a_3890_, lean_object* v_a_3891_, lean_object* v_a_3892_){
_start:
{
lean_object* v___x_3894_; lean_object* v___x_3895_; uint8_t v___x_3896_; 
v___x_3894_ = ((lean_object*)(l_Fin_reduceCastSucc___redArg___closed__1));
v___x_3895_ = lean_unsigned_to_nat(2u);
v___x_3896_ = l_Lean_Expr_isAppOfArity(v_e_3888_, v___x_3894_, v___x_3895_);
if (v___x_3896_ == 0)
{
lean_object* v___x_3897_; uint8_t v_tag_3898_; 
v___x_3897_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_3898_ = 0;
struct lean_results_1 _res = {v___x_3897_, v_tag_3898_};
return _res;
}
else
{
lean_object* v___x_3899_; lean_object* v___y_3900_; uint8_t v___y_3901_; 
v___x_3899_ = l_Lean_Expr_appArg_x21(v_e_3888_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_3899_, v_a_3889_, v_a_3890_, v_a_3891_, v_a_3892_);
v___y_3900_ = _res.v0;
v___y_3901_ = _res.v1;
}
if (v___y_3901_ == 0)
{
if (lean_obj_tag(v___y_3900_) == 1)
{
lean_object* v_val_3902_; lean_object* v___x_3904_; uint8_t v_isShared_3905_; uint8_t v_isSharedCheck_3926_; 
v_val_3902_ = lean_ctor_get(v___y_3900_, 0);
v_isSharedCheck_3926_ = !lean_is_exclusive(v___y_3900_);
if (v_isSharedCheck_3926_ == 0)
{
v___x_3904_ = v___y_3900_;
v_isShared_3905_ = v_isSharedCheck_3926_;
goto v_resetjp_3903_;
}
else
{
lean_inc(v_val_3902_);
lean_dec(v___y_3900_);
v___x_3904_ = lean_box(0);
v_isShared_3905_ = v_isSharedCheck_3926_;
goto v_resetjp_3903_;
}
v_resetjp_3903_:
{
lean_object* v_n_3906_; lean_object* v_value_3907_; lean_object* v___x_3908_; lean_object* v___x_3909_; lean_object* v_r_3910_; lean_object* v___x_3911_; lean_object* v___x_3912_; lean_object* v___x_3913_; lean_object* v___x_3914_; lean_object* v___x_3915_; lean_object* v___x_3916_; lean_object* v___x_3917_; lean_object* v___x_3918_; lean_object* v___x_3919_; lean_object* v___x_3920_; lean_object* v___x_3921_; lean_object* v___x_3923_; 
v_n_3906_ = lean_ctor_get(v_val_3902_, 0);
lean_inc(v_n_3906_);
v_value_3907_ = lean_ctor_get(v_val_3902_, 1);
lean_inc(v_value_3907_);
lean_dec(v_val_3902_);
v___x_3908_ = lean_unsigned_to_nat(1u);
v___x_3909_ = lean_nat_add(v_n_3906_, v___x_3908_);
lean_dec(v_n_3906_);
v_r_3910_ = l_Lean_mkRawNatLit(v_value_3907_);
v___x_3911_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6);
v___x_3912_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9);
lean_inc(v___x_3909_);
v___x_3913_ = l_Lean_mkNatLit(v___x_3909_);
lean_inc_ref(v___x_3913_);
v___x_3914_ = l_Lean_Expr_app___override(v___x_3912_, v___x_3913_);
v___x_3915_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12);
v___x_3916_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16);
v___x_3917_ = lean_nat_sub(v___x_3909_, v___x_3908_);
lean_dec(v___x_3909_);
v___x_3918_ = l_Lean_mkNatLit(v___x_3917_);
v___x_3919_ = l_Lean_Expr_app___override(v___x_3916_, v___x_3918_);
lean_inc_ref(v_r_3910_);
v___x_3920_ = l_Lean_mkApp3(v___x_3915_, v___x_3913_, v___x_3919_, v_r_3910_);
v___x_3921_ = l_Lean_mkApp3(v___x_3911_, v___x_3914_, v_r_3910_, v___x_3920_);
if (v_isShared_3905_ == 0)
{
lean_ctor_set_tag(v___x_3904_, 0);
lean_ctor_set(v___x_3904_, 0, v___x_3921_);
v___x_3923_ = v___x_3904_;
goto v_reusejp_3922_;
}
else
{
lean_object* v_reuseFailAlloc_3925_; 
v_reuseFailAlloc_3925_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3925_, 0, v___x_3921_);
v___x_3923_ = v_reuseFailAlloc_3925_;
goto v_reusejp_3922_;
}
v_reusejp_3922_:
{
uint8_t v_tag_3924_; 
v_tag_3924_ = 0;
struct lean_results_1 _res = {v___x_3923_, v_tag_3924_};
return _res;
}
}
}
else
{
lean_object* v___x_3927_; uint8_t v_tag_3928_; 
lean_dec(v___y_3900_);
v___x_3927_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_3928_ = 0;
struct lean_results_1 _res = {v___x_3927_, v_tag_3928_};
return _res;
}
}
else
{
uint8_t v_tag_3929_; 
v_tag_3929_ = 1;
struct lean_results_1 _res = {v___y_3900_, v_tag_3929_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Fin_reduceCastSucc___redArg___boxed(lean_object* v_e_3930_, lean_object* v_a_3931_, lean_object* v_a_3932_, lean_object* v_a_3933_, lean_object* v_a_3934_, lean_object* v_a_3935_){
_start:
{
lean_object* v_res_3936_; 
{
struct lean_results_1 _res = l_Fin_reduceCastSucc___redArg(v_e_3930_, v_a_3931_, v_a_3932_, v_a_3933_, v_a_3934_);
v_res_3936_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3936_, 0, _res.v0);
}
lean_dec(v_a_3934_);
lean_dec_ref(v_a_3933_);
lean_dec(v_a_3932_);
lean_dec_ref(v_a_3931_);
lean_dec_ref(v_e_3930_);
return v_res_3936_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceCastSucc(lean_object* v_e_3937_, lean_object* v_a_3938_, lean_object* v_a_3939_, lean_object* v_a_3940_, lean_object* v_a_3941_, lean_object* v_a_3942_, lean_object* v_a_3943_, lean_object* v_a_3944_){
_start:
{
return l_Fin_reduceCastSucc___redArg(v_e_3937_, v_a_3941_, v_a_3942_, v_a_3943_, v_a_3944_);
}
}
LEAN_EXPORT lean_object* l_Fin_reduceCastSucc___boxed(lean_object* v_e_3948_, lean_object* v_a_3949_, lean_object* v_a_3950_, lean_object* v_a_3951_, lean_object* v_a_3952_, lean_object* v_a_3953_, lean_object* v_a_3954_, lean_object* v_a_3955_, lean_object* v_a_3956_){
_start:
{
lean_object* v_res_3957_; 
{
struct lean_results_1 _res = l_Fin_reduceCastSucc(v_e_3948_, v_a_3949_, v_a_3950_, v_a_3951_, v_a_3952_, v_a_3953_, v_a_3954_, v_a_3955_);
v_res_3957_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3957_, 0, _res.v0);
}
lean_dec(v_a_3955_);
lean_dec_ref(v_a_3954_);
lean_dec(v_a_3953_);
lean_dec_ref(v_a_3952_);
lean_dec(v_a_3951_);
lean_dec_ref(v_a_3950_);
lean_dec(v_a_3949_);
lean_dec_ref(v_e_3948_);
return v_res_3957_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastSucc_declare__161_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_51717081____hygCtx___hyg_20_(){
_start:
{
lean_object* v___x_3973_; lean_object* v___x_3974_; lean_object* v___x_3975_; 
v___x_3973_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastSucc_declare__161___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_51717081____hygCtx___hyg_20_));
v___x_3974_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastSucc_declare__161___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_51717081____hygCtx___hyg_20_));
v___x_3975_ = lean_alloc_closure((void*)(l_Fin_reduceCastSucc___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinDSimproc(v___x_3973_, v___x_3974_, v___x_3975_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastSucc_declare__161_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_51717081____hygCtx___hyg_20____boxed(lean_object* v_a_3978_){
_start:
{
lean_object* v_res_3979_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastSucc_declare__161_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_51717081____hygCtx___hyg_20_();
v_res_3979_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3979_, 0, _res.v0);
}
return v_res_3979_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastSucc___regBuiltin_Fin_reduceCastSucc_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_51717081____hygCtx___hyg_22_(void){
_start:
{
lean_object* v___x_3980_; lean_object* v___x_3981_; 
v___x_3980_ = lean_alloc_closure((void*)(l_Fin_reduceCastSucc___boxed), 9, 0);
v___x_3981_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3981_, 0, v___x_3980_);
return v___x_3981_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastSucc___regBuiltin_Fin_reduceCastSucc_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_51717081____hygCtx___hyg_22_(){
_start:
{
lean_object* v___x_3983_; uint8_t v___x_3984_; lean_object* v___x_3985_; 
v___x_3983_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastSucc_declare__161___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_51717081____hygCtx___hyg_20_));
v___x_3984_ = 1;
v___x_3985_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastSucc___regBuiltin_Fin_reduceCastSucc_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_51717081____hygCtx___hyg_22_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastSucc___regBuiltin_Fin_reduceCastSucc_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_51717081____hygCtx___hyg_22__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastSucc___regBuiltin_Fin_reduceCastSucc_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_51717081____hygCtx___hyg_22_);
return l_Lean_Meta_Simp_addSimprocBuiltinAttr(v___x_3983_, v___x_3984_, v___x_3985_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastSucc___regBuiltin_Fin_reduceCastSucc_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_51717081____hygCtx___hyg_22____boxed(lean_object* v_a_3988_){
_start:
{
lean_object* v_res_3989_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastSucc___regBuiltin_Fin_reduceCastSucc_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_51717081____hygCtx___hyg_22_();
v_res_3989_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3989_, 0, _res.v0);
}
return v_res_3989_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastSucc___regBuiltin_Fin_reduceCastSucc_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_51717081____hygCtx___hyg_24_(){
_start:
{
lean_object* v___x_3991_; uint8_t v___x_3992_; lean_object* v___x_3993_; 
v___x_3991_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastSucc_declare__161___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_51717081____hygCtx___hyg_20_));
v___x_3992_ = 1;
v___x_3993_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastSucc___regBuiltin_Fin_reduceCastSucc_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_51717081____hygCtx___hyg_22_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastSucc___regBuiltin_Fin_reduceCastSucc_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_51717081____hygCtx___hyg_22__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastSucc___regBuiltin_Fin_reduceCastSucc_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_51717081____hygCtx___hyg_22_);
return l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(v___x_3991_, v___x_3992_, v___x_3993_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastSucc___regBuiltin_Fin_reduceCastSucc_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_51717081____hygCtx___hyg_24____boxed(lean_object* v_a_3996_){
_start:
{
lean_object* v_res_3997_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastSucc___regBuiltin_Fin_reduceCastSucc_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_51717081____hygCtx___hyg_24_();
v_res_3997_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3997_, 0, _res.v0);
}
return v_res_3997_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceCastAdd___redArg(lean_object* v_e_4002_, lean_object* v_a_4003_, lean_object* v_a_4004_, lean_object* v_a_4005_, lean_object* v_a_4006_){
_start:
{
lean_object* v___x_4008_; lean_object* v___x_4009_; uint8_t v___x_4010_; 
v___x_4008_ = ((lean_object*)(l_Fin_reduceCastAdd___redArg___closed__1));
v___x_4009_ = lean_unsigned_to_nat(3u);
v___x_4010_ = l_Lean_Expr_isAppOfArity(v_e_4002_, v___x_4008_, v___x_4009_);
if (v___x_4010_ == 0)
{
lean_object* v___x_4011_; uint8_t v_tag_4012_; 
v___x_4011_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_4012_ = 0;
struct lean_results_1 _res = {v___x_4011_, v_tag_4012_};
return _res;
}
else
{
lean_object* v___x_4013_; lean_object* v___x_4014_; lean_object* v___y_4015_; uint8_t v___y_4016_; 
v___x_4013_ = l_Lean_Expr_appFn_x21(v_e_4002_);
v___x_4014_ = l_Lean_Expr_appArg_x21(v___x_4013_);
lean_dec_ref(v___x_4013_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v___x_4014_, v_a_4003_, v_a_4004_, v_a_4005_, v_a_4006_);
v___y_4015_ = _res.v0;
v___y_4016_ = _res.v1;
}
lean_dec_ref(v___x_4014_);
if (v___y_4016_ == 0)
{
if (lean_obj_tag(v___y_4015_) == 1)
{
lean_object* v_val_4017_; lean_object* v___x_4018_; lean_object* v___y_4019_; uint8_t v___y_4020_; 
v_val_4017_ = lean_ctor_get(v___y_4015_, 0);
lean_inc(v_val_4017_);
lean_dec_ref_known(v___y_4015_, 1);
v___x_4018_ = l_Lean_Expr_appArg_x21(v_e_4002_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_4018_, v_a_4003_, v_a_4004_, v_a_4005_, v_a_4006_);
v___y_4019_ = _res.v0;
v___y_4020_ = _res.v1;
}
if (v___y_4020_ == 0)
{
if (lean_obj_tag(v___y_4019_) == 1)
{
lean_object* v_val_4021_; lean_object* v___x_4023_; uint8_t v_isShared_4024_; uint8_t v_isSharedCheck_4045_; 
v_val_4021_ = lean_ctor_get(v___y_4019_, 0);
v_isSharedCheck_4045_ = !lean_is_exclusive(v___y_4019_);
if (v_isSharedCheck_4045_ == 0)
{
v___x_4023_ = v___y_4019_;
v_isShared_4024_ = v_isSharedCheck_4045_;
goto v_resetjp_4022_;
}
else
{
lean_inc(v_val_4021_);
lean_dec(v___y_4019_);
v___x_4023_ = lean_box(0);
v_isShared_4024_ = v_isSharedCheck_4045_;
goto v_resetjp_4022_;
}
v_resetjp_4022_:
{
lean_object* v_n_4025_; lean_object* v_value_4026_; lean_object* v___x_4027_; lean_object* v_r_4028_; lean_object* v___x_4029_; lean_object* v___x_4030_; lean_object* v___x_4031_; lean_object* v___x_4032_; lean_object* v___x_4033_; lean_object* v___x_4034_; lean_object* v___x_4035_; lean_object* v___x_4036_; lean_object* v___x_4037_; lean_object* v___x_4038_; lean_object* v___x_4039_; lean_object* v___x_4040_; lean_object* v___x_4042_; 
v_n_4025_ = lean_ctor_get(v_val_4021_, 0);
lean_inc(v_n_4025_);
v_value_4026_ = lean_ctor_get(v_val_4021_, 1);
lean_inc(v_value_4026_);
lean_dec(v_val_4021_);
v___x_4027_ = lean_nat_add(v_n_4025_, v_val_4017_);
lean_dec(v_val_4017_);
lean_dec(v_n_4025_);
v_r_4028_ = l_Lean_mkRawNatLit(v_value_4026_);
v___x_4029_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6);
v___x_4030_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9);
lean_inc(v___x_4027_);
v___x_4031_ = l_Lean_mkNatLit(v___x_4027_);
lean_inc_ref(v___x_4031_);
v___x_4032_ = l_Lean_Expr_app___override(v___x_4030_, v___x_4031_);
v___x_4033_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12);
v___x_4034_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16);
v___x_4035_ = lean_unsigned_to_nat(1u);
v___x_4036_ = lean_nat_sub(v___x_4027_, v___x_4035_);
lean_dec(v___x_4027_);
v___x_4037_ = l_Lean_mkNatLit(v___x_4036_);
v___x_4038_ = l_Lean_Expr_app___override(v___x_4034_, v___x_4037_);
lean_inc_ref(v_r_4028_);
v___x_4039_ = l_Lean_mkApp3(v___x_4033_, v___x_4031_, v___x_4038_, v_r_4028_);
v___x_4040_ = l_Lean_mkApp3(v___x_4029_, v___x_4032_, v_r_4028_, v___x_4039_);
if (v_isShared_4024_ == 0)
{
lean_ctor_set_tag(v___x_4023_, 0);
lean_ctor_set(v___x_4023_, 0, v___x_4040_);
v___x_4042_ = v___x_4023_;
goto v_reusejp_4041_;
}
else
{
lean_object* v_reuseFailAlloc_4044_; 
v_reuseFailAlloc_4044_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4044_, 0, v___x_4040_);
v___x_4042_ = v_reuseFailAlloc_4044_;
goto v_reusejp_4041_;
}
v_reusejp_4041_:
{
uint8_t v_tag_4043_; 
v_tag_4043_ = 0;
struct lean_results_1 _res = {v___x_4042_, v_tag_4043_};
return _res;
}
}
}
else
{
lean_object* v___x_4046_; uint8_t v_tag_4047_; 
lean_dec(v___y_4019_);
lean_dec(v_val_4017_);
v___x_4046_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_4047_ = 0;
struct lean_results_1 _res = {v___x_4046_, v_tag_4047_};
return _res;
}
}
else
{
uint8_t v_tag_4048_; 
lean_dec(v_val_4017_);
v_tag_4048_ = 1;
struct lean_results_1 _res = {v___y_4019_, v_tag_4048_};
return _res;
}
}
else
{
lean_object* v___x_4049_; uint8_t v_tag_4050_; 
lean_dec(v___y_4015_);
v___x_4049_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_4050_ = 0;
struct lean_results_1 _res = {v___x_4049_, v_tag_4050_};
return _res;
}
}
else
{
uint8_t v_tag_4051_; 
v_tag_4051_ = 1;
struct lean_results_1 _res = {v___y_4015_, v_tag_4051_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Fin_reduceCastAdd___redArg___boxed(lean_object* v_e_4052_, lean_object* v_a_4053_, lean_object* v_a_4054_, lean_object* v_a_4055_, lean_object* v_a_4056_, lean_object* v_a_4057_){
_start:
{
lean_object* v_res_4058_; 
{
struct lean_results_1 _res = l_Fin_reduceCastAdd___redArg(v_e_4052_, v_a_4053_, v_a_4054_, v_a_4055_, v_a_4056_);
v_res_4058_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4058_, 0, _res.v0);
}
lean_dec(v_a_4056_);
lean_dec_ref(v_a_4055_);
lean_dec(v_a_4054_);
lean_dec_ref(v_a_4053_);
lean_dec_ref(v_e_4052_);
return v_res_4058_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceCastAdd(lean_object* v_e_4059_, lean_object* v_a_4060_, lean_object* v_a_4061_, lean_object* v_a_4062_, lean_object* v_a_4063_, lean_object* v_a_4064_, lean_object* v_a_4065_, lean_object* v_a_4066_){
_start:
{
return l_Fin_reduceCastAdd___redArg(v_e_4059_, v_a_4063_, v_a_4064_, v_a_4065_, v_a_4066_);
}
}
LEAN_EXPORT lean_object* l_Fin_reduceCastAdd___boxed(lean_object* v_e_4070_, lean_object* v_a_4071_, lean_object* v_a_4072_, lean_object* v_a_4073_, lean_object* v_a_4074_, lean_object* v_a_4075_, lean_object* v_a_4076_, lean_object* v_a_4077_, lean_object* v_a_4078_){
_start:
{
lean_object* v_res_4079_; 
{
struct lean_results_1 _res = l_Fin_reduceCastAdd(v_e_4070_, v_a_4071_, v_a_4072_, v_a_4073_, v_a_4074_, v_a_4075_, v_a_4076_, v_a_4077_);
v_res_4079_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4079_, 0, _res.v0);
}
lean_dec(v_a_4077_);
lean_dec_ref(v_a_4076_);
lean_dec(v_a_4075_);
lean_dec_ref(v_a_4074_);
lean_dec(v_a_4073_);
lean_dec_ref(v_a_4072_);
lean_dec(v_a_4071_);
lean_dec_ref(v_e_4070_);
return v_res_4079_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastAdd_declare__166_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2707181694____hygCtx___hyg_21_(){
_start:
{
lean_object* v___x_4096_; lean_object* v___x_4097_; lean_object* v___x_4098_; 
v___x_4096_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastAdd_declare__166___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2707181694____hygCtx___hyg_21_));
v___x_4097_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastAdd_declare__166___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2707181694____hygCtx___hyg_21_));
v___x_4098_ = lean_alloc_closure((void*)(l_Fin_reduceCastAdd___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinDSimproc(v___x_4096_, v___x_4097_, v___x_4098_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastAdd_declare__166_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2707181694____hygCtx___hyg_21____boxed(lean_object* v_a_4101_){
_start:
{
lean_object* v_res_4102_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastAdd_declare__166_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2707181694____hygCtx___hyg_21_();
v_res_4102_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4102_, 0, _res.v0);
}
return v_res_4102_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastAdd___regBuiltin_Fin_reduceCastAdd_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2707181694____hygCtx___hyg_23_(void){
_start:
{
lean_object* v___x_4103_; lean_object* v___x_4104_; 
v___x_4103_ = lean_alloc_closure((void*)(l_Fin_reduceCastAdd___boxed), 9, 0);
v___x_4104_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4104_, 0, v___x_4103_);
return v___x_4104_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastAdd___regBuiltin_Fin_reduceCastAdd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2707181694____hygCtx___hyg_23_(){
_start:
{
lean_object* v___x_4106_; uint8_t v___x_4107_; lean_object* v___x_4108_; 
v___x_4106_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastAdd_declare__166___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2707181694____hygCtx___hyg_21_));
v___x_4107_ = 1;
v___x_4108_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastAdd___regBuiltin_Fin_reduceCastAdd_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2707181694____hygCtx___hyg_23_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastAdd___regBuiltin_Fin_reduceCastAdd_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2707181694____hygCtx___hyg_23__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastAdd___regBuiltin_Fin_reduceCastAdd_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2707181694____hygCtx___hyg_23_);
return l_Lean_Meta_Simp_addSimprocBuiltinAttr(v___x_4106_, v___x_4107_, v___x_4108_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastAdd___regBuiltin_Fin_reduceCastAdd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2707181694____hygCtx___hyg_23____boxed(lean_object* v_a_4111_){
_start:
{
lean_object* v_res_4112_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastAdd___regBuiltin_Fin_reduceCastAdd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2707181694____hygCtx___hyg_23_();
v_res_4112_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4112_, 0, _res.v0);
}
return v_res_4112_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastAdd___regBuiltin_Fin_reduceCastAdd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2707181694____hygCtx___hyg_25_(){
_start:
{
lean_object* v___x_4114_; uint8_t v___x_4115_; lean_object* v___x_4116_; 
v___x_4114_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastAdd_declare__166___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2707181694____hygCtx___hyg_21_));
v___x_4115_ = 1;
v___x_4116_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastAdd___regBuiltin_Fin_reduceCastAdd_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2707181694____hygCtx___hyg_23_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastAdd___regBuiltin_Fin_reduceCastAdd_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2707181694____hygCtx___hyg_23__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastAdd___regBuiltin_Fin_reduceCastAdd_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2707181694____hygCtx___hyg_23_);
return l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(v___x_4114_, v___x_4115_, v___x_4116_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastAdd___regBuiltin_Fin_reduceCastAdd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2707181694____hygCtx___hyg_25____boxed(lean_object* v_a_4119_){
_start:
{
lean_object* v_res_4120_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastAdd___regBuiltin_Fin_reduceCastAdd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2707181694____hygCtx___hyg_25_();
v_res_4120_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4120_, 0, _res.v0);
}
return v_res_4120_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceAddNat___redArg(lean_object* v_e_4125_, lean_object* v_a_4126_, lean_object* v_a_4127_, lean_object* v_a_4128_, lean_object* v_a_4129_){
_start:
{
lean_object* v___x_4131_; lean_object* v___x_4132_; uint8_t v___x_4133_; 
v___x_4131_ = ((lean_object*)(l_Fin_reduceAddNat___redArg___closed__1));
v___x_4132_ = lean_unsigned_to_nat(3u);
v___x_4133_ = l_Lean_Expr_isAppOfArity(v_e_4125_, v___x_4131_, v___x_4132_);
if (v___x_4133_ == 0)
{
lean_object* v___x_4134_; uint8_t v_tag_4135_; 
v___x_4134_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_4135_ = 0;
struct lean_results_1 _res = {v___x_4134_, v_tag_4135_};
return _res;
}
else
{
lean_object* v___x_4136_; lean_object* v___x_4137_; lean_object* v___y_4138_; uint8_t v___y_4139_; 
v___x_4136_ = l_Lean_Expr_appFn_x21(v_e_4125_);
v___x_4137_ = l_Lean_Expr_appArg_x21(v___x_4136_);
lean_dec_ref(v___x_4136_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_4137_, v_a_4126_, v_a_4127_, v_a_4128_, v_a_4129_);
v___y_4138_ = _res.v0;
v___y_4139_ = _res.v1;
}
if (v___y_4139_ == 0)
{
if (lean_obj_tag(v___y_4138_) == 1)
{
lean_object* v_val_4140_; lean_object* v___x_4141_; lean_object* v___y_4142_; uint8_t v___y_4143_; 
v_val_4140_ = lean_ctor_get(v___y_4138_, 0);
lean_inc(v_val_4140_);
lean_dec_ref_known(v___y_4138_, 1);
v___x_4141_ = l_Lean_Expr_appArg_x21(v_e_4125_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v___x_4141_, v_a_4126_, v_a_4127_, v_a_4128_, v_a_4129_);
v___y_4142_ = _res.v0;
v___y_4143_ = _res.v1;
}
lean_dec_ref(v___x_4141_);
if (v___y_4143_ == 0)
{
if (lean_obj_tag(v___y_4142_) == 1)
{
lean_object* v_val_4144_; lean_object* v___x_4146_; uint8_t v_isShared_4147_; uint8_t v_isSharedCheck_4169_; 
v_val_4144_ = lean_ctor_get(v___y_4142_, 0);
v_isSharedCheck_4169_ = !lean_is_exclusive(v___y_4142_);
if (v_isSharedCheck_4169_ == 0)
{
v___x_4146_ = v___y_4142_;
v_isShared_4147_ = v_isSharedCheck_4169_;
goto v_resetjp_4145_;
}
else
{
lean_inc(v_val_4144_);
lean_dec(v___y_4142_);
v___x_4146_ = lean_box(0);
v_isShared_4147_ = v_isSharedCheck_4169_;
goto v_resetjp_4145_;
}
v_resetjp_4145_:
{
lean_object* v_n_4148_; lean_object* v_value_4149_; lean_object* v___x_4150_; lean_object* v___x_4151_; lean_object* v_r_4152_; lean_object* v___x_4153_; lean_object* v___x_4154_; lean_object* v___x_4155_; lean_object* v___x_4156_; lean_object* v___x_4157_; lean_object* v___x_4158_; lean_object* v___x_4159_; lean_object* v___x_4160_; lean_object* v___x_4161_; lean_object* v___x_4162_; lean_object* v___x_4163_; lean_object* v___x_4164_; lean_object* v___x_4166_; 
v_n_4148_ = lean_ctor_get(v_val_4140_, 0);
lean_inc(v_n_4148_);
v_value_4149_ = lean_ctor_get(v_val_4140_, 1);
lean_inc(v_value_4149_);
lean_dec(v_val_4140_);
v___x_4150_ = lean_nat_add(v_n_4148_, v_val_4144_);
lean_dec(v_n_4148_);
v___x_4151_ = lean_nat_add(v_value_4149_, v_val_4144_);
lean_dec(v_val_4144_);
lean_dec(v_value_4149_);
v_r_4152_ = l_Lean_mkRawNatLit(v___x_4151_);
v___x_4153_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6);
v___x_4154_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9);
lean_inc(v___x_4150_);
v___x_4155_ = l_Lean_mkNatLit(v___x_4150_);
lean_inc_ref(v___x_4155_);
v___x_4156_ = l_Lean_Expr_app___override(v___x_4154_, v___x_4155_);
v___x_4157_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12);
v___x_4158_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16);
v___x_4159_ = lean_unsigned_to_nat(1u);
v___x_4160_ = lean_nat_sub(v___x_4150_, v___x_4159_);
lean_dec(v___x_4150_);
v___x_4161_ = l_Lean_mkNatLit(v___x_4160_);
v___x_4162_ = l_Lean_Expr_app___override(v___x_4158_, v___x_4161_);
lean_inc_ref(v_r_4152_);
v___x_4163_ = l_Lean_mkApp3(v___x_4157_, v___x_4155_, v___x_4162_, v_r_4152_);
v___x_4164_ = l_Lean_mkApp3(v___x_4153_, v___x_4156_, v_r_4152_, v___x_4163_);
if (v_isShared_4147_ == 0)
{
lean_ctor_set_tag(v___x_4146_, 0);
lean_ctor_set(v___x_4146_, 0, v___x_4164_);
v___x_4166_ = v___x_4146_;
goto v_reusejp_4165_;
}
else
{
lean_object* v_reuseFailAlloc_4168_; 
v_reuseFailAlloc_4168_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4168_, 0, v___x_4164_);
v___x_4166_ = v_reuseFailAlloc_4168_;
goto v_reusejp_4165_;
}
v_reusejp_4165_:
{
uint8_t v_tag_4167_; 
v_tag_4167_ = 0;
struct lean_results_1 _res = {v___x_4166_, v_tag_4167_};
return _res;
}
}
}
else
{
lean_object* v___x_4170_; uint8_t v_tag_4171_; 
lean_dec(v___y_4142_);
lean_dec(v_val_4140_);
v___x_4170_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_4171_ = 0;
struct lean_results_1 _res = {v___x_4170_, v_tag_4171_};
return _res;
}
}
else
{
uint8_t v_tag_4172_; 
lean_dec(v_val_4140_);
v_tag_4172_ = 1;
struct lean_results_1 _res = {v___y_4142_, v_tag_4172_};
return _res;
}
}
else
{
lean_object* v___x_4173_; uint8_t v_tag_4174_; 
lean_dec(v___y_4138_);
v___x_4173_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_4174_ = 0;
struct lean_results_1 _res = {v___x_4173_, v_tag_4174_};
return _res;
}
}
else
{
uint8_t v_tag_4175_; 
v_tag_4175_ = 1;
struct lean_results_1 _res = {v___y_4138_, v_tag_4175_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Fin_reduceAddNat___redArg___boxed(lean_object* v_e_4176_, lean_object* v_a_4177_, lean_object* v_a_4178_, lean_object* v_a_4179_, lean_object* v_a_4180_, lean_object* v_a_4181_){
_start:
{
lean_object* v_res_4182_; 
{
struct lean_results_1 _res = l_Fin_reduceAddNat___redArg(v_e_4176_, v_a_4177_, v_a_4178_, v_a_4179_, v_a_4180_);
v_res_4182_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4182_, 0, _res.v0);
}
lean_dec(v_a_4180_);
lean_dec_ref(v_a_4179_);
lean_dec(v_a_4178_);
lean_dec_ref(v_a_4177_);
lean_dec_ref(v_e_4176_);
return v_res_4182_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceAddNat(lean_object* v_e_4183_, lean_object* v_a_4184_, lean_object* v_a_4185_, lean_object* v_a_4186_, lean_object* v_a_4187_, lean_object* v_a_4188_, lean_object* v_a_4189_, lean_object* v_a_4190_){
_start:
{
return l_Fin_reduceAddNat___redArg(v_e_4183_, v_a_4187_, v_a_4188_, v_a_4189_, v_a_4190_);
}
}
LEAN_EXPORT lean_object* l_Fin_reduceAddNat___boxed(lean_object* v_e_4194_, lean_object* v_a_4195_, lean_object* v_a_4196_, lean_object* v_a_4197_, lean_object* v_a_4198_, lean_object* v_a_4199_, lean_object* v_a_4200_, lean_object* v_a_4201_, lean_object* v_a_4202_){
_start:
{
lean_object* v_res_4203_; 
{
struct lean_results_1 _res = l_Fin_reduceAddNat(v_e_4194_, v_a_4195_, v_a_4196_, v_a_4197_, v_a_4198_, v_a_4199_, v_a_4200_, v_a_4201_);
v_res_4203_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4203_, 0, _res.v0);
}
lean_dec(v_a_4201_);
lean_dec_ref(v_a_4200_);
lean_dec(v_a_4199_);
lean_dec_ref(v_a_4198_);
lean_dec(v_a_4197_);
lean_dec_ref(v_a_4196_);
lean_dec(v_a_4195_);
lean_dec_ref(v_e_4194_);
return v_res_4203_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAddNat_declare__171_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3460124049____hygCtx___hyg_21_(){
_start:
{
lean_object* v___x_4220_; lean_object* v___x_4221_; lean_object* v___x_4222_; 
v___x_4220_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAddNat_declare__171___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3460124049____hygCtx___hyg_21_));
v___x_4221_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAddNat_declare__171___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3460124049____hygCtx___hyg_21_));
v___x_4222_ = lean_alloc_closure((void*)(l_Fin_reduceAddNat___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinDSimproc(v___x_4220_, v___x_4221_, v___x_4222_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAddNat_declare__171_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3460124049____hygCtx___hyg_21____boxed(lean_object* v_a_4225_){
_start:
{
lean_object* v_res_4226_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAddNat_declare__171_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3460124049____hygCtx___hyg_21_();
v_res_4226_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4226_, 0, _res.v0);
}
return v_res_4226_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAddNat___regBuiltin_Fin_reduceAddNat_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3460124049____hygCtx___hyg_23_(void){
_start:
{
lean_object* v___x_4227_; lean_object* v___x_4228_; 
v___x_4227_ = lean_alloc_closure((void*)(l_Fin_reduceAddNat___boxed), 9, 0);
v___x_4228_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4228_, 0, v___x_4227_);
return v___x_4228_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAddNat___regBuiltin_Fin_reduceAddNat_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3460124049____hygCtx___hyg_23_(){
_start:
{
lean_object* v___x_4230_; uint8_t v___x_4231_; lean_object* v___x_4232_; 
v___x_4230_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAddNat_declare__171___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3460124049____hygCtx___hyg_21_));
v___x_4231_ = 1;
v___x_4232_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAddNat___regBuiltin_Fin_reduceAddNat_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3460124049____hygCtx___hyg_23_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAddNat___regBuiltin_Fin_reduceAddNat_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3460124049____hygCtx___hyg_23__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAddNat___regBuiltin_Fin_reduceAddNat_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3460124049____hygCtx___hyg_23_);
return l_Lean_Meta_Simp_addSimprocBuiltinAttr(v___x_4230_, v___x_4231_, v___x_4232_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAddNat___regBuiltin_Fin_reduceAddNat_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3460124049____hygCtx___hyg_23____boxed(lean_object* v_a_4235_){
_start:
{
lean_object* v_res_4236_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAddNat___regBuiltin_Fin_reduceAddNat_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3460124049____hygCtx___hyg_23_();
v_res_4236_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4236_, 0, _res.v0);
}
return v_res_4236_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAddNat___regBuiltin_Fin_reduceAddNat_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3460124049____hygCtx___hyg_25_(){
_start:
{
lean_object* v___x_4238_; uint8_t v___x_4239_; lean_object* v___x_4240_; 
v___x_4238_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAddNat_declare__171___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3460124049____hygCtx___hyg_21_));
v___x_4239_ = 1;
v___x_4240_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAddNat___regBuiltin_Fin_reduceAddNat_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3460124049____hygCtx___hyg_23_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAddNat___regBuiltin_Fin_reduceAddNat_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3460124049____hygCtx___hyg_23__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAddNat___regBuiltin_Fin_reduceAddNat_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3460124049____hygCtx___hyg_23_);
return l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(v___x_4238_, v___x_4239_, v___x_4240_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAddNat___regBuiltin_Fin_reduceAddNat_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3460124049____hygCtx___hyg_25____boxed(lean_object* v_a_4243_){
_start:
{
lean_object* v_res_4244_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAddNat___regBuiltin_Fin_reduceAddNat_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3460124049____hygCtx___hyg_25_();
v_res_4244_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4244_, 0, _res.v0);
}
return v_res_4244_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceNatAdd___redArg(lean_object* v_e_4249_, lean_object* v_a_4250_, lean_object* v_a_4251_, lean_object* v_a_4252_, lean_object* v_a_4253_){
_start:
{
lean_object* v___x_4255_; lean_object* v___x_4256_; uint8_t v___x_4257_; 
v___x_4255_ = ((lean_object*)(l_Fin_reduceNatAdd___redArg___closed__1));
v___x_4256_ = lean_unsigned_to_nat(3u);
v___x_4257_ = l_Lean_Expr_isAppOfArity(v_e_4249_, v___x_4255_, v___x_4256_);
if (v___x_4257_ == 0)
{
lean_object* v___x_4258_; uint8_t v_tag_4259_; 
v___x_4258_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_4259_ = 0;
struct lean_results_1 _res = {v___x_4258_, v_tag_4259_};
return _res;
}
else
{
lean_object* v___x_4260_; lean_object* v___x_4261_; lean_object* v___y_4262_; uint8_t v___y_4263_; 
v___x_4260_ = l_Lean_Expr_appFn_x21(v_e_4249_);
v___x_4261_ = l_Lean_Expr_appArg_x21(v___x_4260_);
lean_dec_ref(v___x_4260_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v___x_4261_, v_a_4250_, v_a_4251_, v_a_4252_, v_a_4253_);
v___y_4262_ = _res.v0;
v___y_4263_ = _res.v1;
}
lean_dec_ref(v___x_4261_);
if (v___y_4263_ == 0)
{
if (lean_obj_tag(v___y_4262_) == 1)
{
lean_object* v_val_4264_; lean_object* v___x_4265_; lean_object* v___y_4266_; uint8_t v___y_4267_; 
v_val_4264_ = lean_ctor_get(v___y_4262_, 0);
lean_inc(v_val_4264_);
lean_dec_ref_known(v___y_4262_, 1);
v___x_4265_ = l_Lean_Expr_appArg_x21(v_e_4249_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_4265_, v_a_4250_, v_a_4251_, v_a_4252_, v_a_4253_);
v___y_4266_ = _res.v0;
v___y_4267_ = _res.v1;
}
if (v___y_4267_ == 0)
{
if (lean_obj_tag(v___y_4266_) == 1)
{
lean_object* v_val_4268_; lean_object* v___x_4270_; uint8_t v_isShared_4271_; uint8_t v_isSharedCheck_4293_; 
v_val_4268_ = lean_ctor_get(v___y_4266_, 0);
v_isSharedCheck_4293_ = !lean_is_exclusive(v___y_4266_);
if (v_isSharedCheck_4293_ == 0)
{
v___x_4270_ = v___y_4266_;
v_isShared_4271_ = v_isSharedCheck_4293_;
goto v_resetjp_4269_;
}
else
{
lean_inc(v_val_4268_);
lean_dec(v___y_4266_);
v___x_4270_ = lean_box(0);
v_isShared_4271_ = v_isSharedCheck_4293_;
goto v_resetjp_4269_;
}
v_resetjp_4269_:
{
lean_object* v_n_4272_; lean_object* v_value_4273_; lean_object* v___x_4274_; lean_object* v___x_4275_; lean_object* v_r_4276_; lean_object* v___x_4277_; lean_object* v___x_4278_; lean_object* v___x_4279_; lean_object* v___x_4280_; lean_object* v___x_4281_; lean_object* v___x_4282_; lean_object* v___x_4283_; lean_object* v___x_4284_; lean_object* v___x_4285_; lean_object* v___x_4286_; lean_object* v___x_4287_; lean_object* v___x_4288_; lean_object* v___x_4290_; 
v_n_4272_ = lean_ctor_get(v_val_4268_, 0);
lean_inc(v_n_4272_);
v_value_4273_ = lean_ctor_get(v_val_4268_, 1);
lean_inc(v_value_4273_);
lean_dec(v_val_4268_);
v___x_4274_ = lean_nat_add(v_val_4264_, v_n_4272_);
lean_dec(v_n_4272_);
v___x_4275_ = lean_nat_add(v_val_4264_, v_value_4273_);
lean_dec(v_value_4273_);
lean_dec(v_val_4264_);
v_r_4276_ = l_Lean_mkRawNatLit(v___x_4275_);
v___x_4277_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6);
v___x_4278_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9);
lean_inc(v___x_4274_);
v___x_4279_ = l_Lean_mkNatLit(v___x_4274_);
lean_inc_ref(v___x_4279_);
v___x_4280_ = l_Lean_Expr_app___override(v___x_4278_, v___x_4279_);
v___x_4281_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12);
v___x_4282_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16);
v___x_4283_ = lean_unsigned_to_nat(1u);
v___x_4284_ = lean_nat_sub(v___x_4274_, v___x_4283_);
lean_dec(v___x_4274_);
v___x_4285_ = l_Lean_mkNatLit(v___x_4284_);
v___x_4286_ = l_Lean_Expr_app___override(v___x_4282_, v___x_4285_);
lean_inc_ref(v_r_4276_);
v___x_4287_ = l_Lean_mkApp3(v___x_4281_, v___x_4279_, v___x_4286_, v_r_4276_);
v___x_4288_ = l_Lean_mkApp3(v___x_4277_, v___x_4280_, v_r_4276_, v___x_4287_);
if (v_isShared_4271_ == 0)
{
lean_ctor_set_tag(v___x_4270_, 0);
lean_ctor_set(v___x_4270_, 0, v___x_4288_);
v___x_4290_ = v___x_4270_;
goto v_reusejp_4289_;
}
else
{
lean_object* v_reuseFailAlloc_4292_; 
v_reuseFailAlloc_4292_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4292_, 0, v___x_4288_);
v___x_4290_ = v_reuseFailAlloc_4292_;
goto v_reusejp_4289_;
}
v_reusejp_4289_:
{
uint8_t v_tag_4291_; 
v_tag_4291_ = 0;
struct lean_results_1 _res = {v___x_4290_, v_tag_4291_};
return _res;
}
}
}
else
{
lean_object* v___x_4294_; uint8_t v_tag_4295_; 
lean_dec(v___y_4266_);
lean_dec(v_val_4264_);
v___x_4294_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_4295_ = 0;
struct lean_results_1 _res = {v___x_4294_, v_tag_4295_};
return _res;
}
}
else
{
uint8_t v_tag_4296_; 
lean_dec(v_val_4264_);
v_tag_4296_ = 1;
struct lean_results_1 _res = {v___y_4266_, v_tag_4296_};
return _res;
}
}
else
{
lean_object* v___x_4297_; uint8_t v_tag_4298_; 
lean_dec(v___y_4262_);
v___x_4297_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_4298_ = 0;
struct lean_results_1 _res = {v___x_4297_, v_tag_4298_};
return _res;
}
}
else
{
uint8_t v_tag_4299_; 
v_tag_4299_ = 1;
struct lean_results_1 _res = {v___y_4262_, v_tag_4299_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Fin_reduceNatAdd___redArg___boxed(lean_object* v_e_4300_, lean_object* v_a_4301_, lean_object* v_a_4302_, lean_object* v_a_4303_, lean_object* v_a_4304_, lean_object* v_a_4305_){
_start:
{
lean_object* v_res_4306_; 
{
struct lean_results_1 _res = l_Fin_reduceNatAdd___redArg(v_e_4300_, v_a_4301_, v_a_4302_, v_a_4303_, v_a_4304_);
v_res_4306_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4306_, 0, _res.v0);
}
lean_dec(v_a_4304_);
lean_dec_ref(v_a_4303_);
lean_dec(v_a_4302_);
lean_dec_ref(v_a_4301_);
lean_dec_ref(v_e_4300_);
return v_res_4306_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceNatAdd(lean_object* v_e_4307_, lean_object* v_a_4308_, lean_object* v_a_4309_, lean_object* v_a_4310_, lean_object* v_a_4311_, lean_object* v_a_4312_, lean_object* v_a_4313_, lean_object* v_a_4314_){
_start:
{
return l_Fin_reduceNatAdd___redArg(v_e_4307_, v_a_4311_, v_a_4312_, v_a_4313_, v_a_4314_);
}
}
LEAN_EXPORT lean_object* l_Fin_reduceNatAdd___boxed(lean_object* v_e_4318_, lean_object* v_a_4319_, lean_object* v_a_4320_, lean_object* v_a_4321_, lean_object* v_a_4322_, lean_object* v_a_4323_, lean_object* v_a_4324_, lean_object* v_a_4325_, lean_object* v_a_4326_){
_start:
{
lean_object* v_res_4327_; 
{
struct lean_results_1 _res = l_Fin_reduceNatAdd(v_e_4318_, v_a_4319_, v_a_4320_, v_a_4321_, v_a_4322_, v_a_4323_, v_a_4324_, v_a_4325_);
v_res_4327_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4327_, 0, _res.v0);
}
lean_dec(v_a_4325_);
lean_dec_ref(v_a_4324_);
lean_dec(v_a_4323_);
lean_dec_ref(v_a_4322_);
lean_dec(v_a_4321_);
lean_dec_ref(v_a_4320_);
lean_dec(v_a_4319_);
lean_dec_ref(v_e_4318_);
return v_res_4327_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNatAdd_declare__176_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1282248690____hygCtx___hyg_21_(){
_start:
{
lean_object* v___x_4344_; lean_object* v___x_4345_; lean_object* v___x_4346_; 
v___x_4344_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNatAdd_declare__176___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1282248690____hygCtx___hyg_21_));
v___x_4345_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNatAdd_declare__176___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1282248690____hygCtx___hyg_21_));
v___x_4346_ = lean_alloc_closure((void*)(l_Fin_reduceNatAdd___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinDSimproc(v___x_4344_, v___x_4345_, v___x_4346_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNatAdd_declare__176_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1282248690____hygCtx___hyg_21____boxed(lean_object* v_a_4349_){
_start:
{
lean_object* v_res_4350_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNatAdd_declare__176_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1282248690____hygCtx___hyg_21_();
v_res_4350_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4350_, 0, _res.v0);
}
return v_res_4350_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNatAdd___regBuiltin_Fin_reduceNatAdd_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1282248690____hygCtx___hyg_23_(void){
_start:
{
lean_object* v___x_4351_; lean_object* v___x_4352_; 
v___x_4351_ = lean_alloc_closure((void*)(l_Fin_reduceNatAdd___boxed), 9, 0);
v___x_4352_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4352_, 0, v___x_4351_);
return v___x_4352_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNatAdd___regBuiltin_Fin_reduceNatAdd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1282248690____hygCtx___hyg_23_(){
_start:
{
lean_object* v___x_4354_; uint8_t v___x_4355_; lean_object* v___x_4356_; 
v___x_4354_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNatAdd_declare__176___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1282248690____hygCtx___hyg_21_));
v___x_4355_ = 1;
v___x_4356_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNatAdd___regBuiltin_Fin_reduceNatAdd_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1282248690____hygCtx___hyg_23_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNatAdd___regBuiltin_Fin_reduceNatAdd_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1282248690____hygCtx___hyg_23__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNatAdd___regBuiltin_Fin_reduceNatAdd_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1282248690____hygCtx___hyg_23_);
return l_Lean_Meta_Simp_addSimprocBuiltinAttr(v___x_4354_, v___x_4355_, v___x_4356_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNatAdd___regBuiltin_Fin_reduceNatAdd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1282248690____hygCtx___hyg_23____boxed(lean_object* v_a_4359_){
_start:
{
lean_object* v_res_4360_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNatAdd___regBuiltin_Fin_reduceNatAdd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1282248690____hygCtx___hyg_23_();
v_res_4360_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4360_, 0, _res.v0);
}
return v_res_4360_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNatAdd___regBuiltin_Fin_reduceNatAdd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1282248690____hygCtx___hyg_25_(){
_start:
{
lean_object* v___x_4362_; uint8_t v___x_4363_; lean_object* v___x_4364_; 
v___x_4362_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNatAdd_declare__176___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1282248690____hygCtx___hyg_21_));
v___x_4363_ = 1;
v___x_4364_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNatAdd___regBuiltin_Fin_reduceNatAdd_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1282248690____hygCtx___hyg_23_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNatAdd___regBuiltin_Fin_reduceNatAdd_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1282248690____hygCtx___hyg_23__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNatAdd___regBuiltin_Fin_reduceNatAdd_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1282248690____hygCtx___hyg_23_);
return l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(v___x_4362_, v___x_4363_, v___x_4364_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNatAdd___regBuiltin_Fin_reduceNatAdd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1282248690____hygCtx___hyg_25____boxed(lean_object* v_a_4367_){
_start:
{
lean_object* v_res_4368_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNatAdd___regBuiltin_Fin_reduceNatAdd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1282248690____hygCtx___hyg_25_();
v_res_4368_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4368_, 0, _res.v0);
}
return v_res_4368_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceCastLT___redArg(lean_object* v_e_4373_, lean_object* v_a_4374_, lean_object* v_a_4375_, lean_object* v_a_4376_, lean_object* v_a_4377_){
_start:
{
lean_object* v___x_4379_; lean_object* v___x_4380_; uint8_t v___x_4381_; 
v___x_4379_ = ((lean_object*)(l_Fin_reduceCastLT___redArg___closed__1));
v___x_4380_ = lean_unsigned_to_nat(4u);
v___x_4381_ = l_Lean_Expr_isAppOfArity(v_e_4373_, v___x_4379_, v___x_4380_);
if (v___x_4381_ == 0)
{
lean_object* v___x_4382_; uint8_t v_tag_4383_; 
v___x_4382_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_4383_ = 0;
struct lean_results_1 _res = {v___x_4382_, v_tag_4383_};
return _res;
}
else
{
lean_object* v___x_4384_; lean_object* v___x_4385_; lean_object* v___x_4386_; lean_object* v___x_4387_; lean_object* v___y_4388_; uint8_t v___y_4389_; 
v___x_4384_ = l_Lean_Expr_appFn_x21(v_e_4373_);
v___x_4385_ = l_Lean_Expr_appFn_x21(v___x_4384_);
v___x_4386_ = l_Lean_Expr_appFn_x21(v___x_4385_);
lean_dec_ref(v___x_4385_);
v___x_4387_ = l_Lean_Expr_appArg_x21(v___x_4386_);
lean_dec_ref(v___x_4386_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v___x_4387_, v_a_4374_, v_a_4375_, v_a_4376_, v_a_4377_);
v___y_4388_ = _res.v0;
v___y_4389_ = _res.v1;
}
lean_dec_ref(v___x_4387_);
if (v___y_4389_ == 0)
{
if (lean_obj_tag(v___y_4388_) == 1)
{
lean_object* v_val_4390_; lean_object* v___x_4391_; lean_object* v___y_4392_; uint8_t v___y_4393_; 
v_val_4390_ = lean_ctor_get(v___y_4388_, 0);
lean_inc(v_val_4390_);
lean_dec_ref_known(v___y_4388_, 1);
v___x_4391_ = l_Lean_Expr_appArg_x21(v___x_4384_);
lean_dec_ref(v___x_4384_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_4391_, v_a_4374_, v_a_4375_, v_a_4376_, v_a_4377_);
v___y_4392_ = _res.v0;
v___y_4393_ = _res.v1;
}
if (v___y_4393_ == 0)
{
if (lean_obj_tag(v___y_4392_) == 1)
{
lean_object* v_val_4394_; lean_object* v___x_4396_; uint8_t v_isShared_4397_; uint8_t v_isSharedCheck_4419_; 
v_val_4394_ = lean_ctor_get(v___y_4392_, 0);
v_isSharedCheck_4419_ = !lean_is_exclusive(v___y_4392_);
if (v_isSharedCheck_4419_ == 0)
{
v___x_4396_ = v___y_4392_;
v_isShared_4397_ = v_isSharedCheck_4419_;
goto v_resetjp_4395_;
}
else
{
lean_inc(v_val_4394_);
lean_dec(v___y_4392_);
v___x_4396_ = lean_box(0);
v_isShared_4397_ = v_isSharedCheck_4419_;
goto v_resetjp_4395_;
}
v_resetjp_4395_:
{
lean_object* v_value_4398_; uint8_t v___x_4399_; 
v_value_4398_ = lean_ctor_get(v_val_4394_, 1);
lean_inc(v_value_4398_);
lean_dec(v_val_4394_);
v___x_4399_ = lean_nat_dec_lt(v_value_4398_, v_val_4390_);
if (v___x_4399_ == 0)
{
lean_object* v___x_4400_; uint8_t v_tag_4401_; 
lean_dec(v_value_4398_);
lean_del_object(v___x_4396_);
lean_dec(v_val_4390_);
v___x_4400_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_4401_ = 0;
struct lean_results_1 _res = {v___x_4400_, v_tag_4401_};
return _res;
}
else
{
lean_object* v_r_4402_; lean_object* v___x_4403_; lean_object* v___x_4404_; lean_object* v___x_4405_; lean_object* v___x_4406_; lean_object* v___x_4407_; lean_object* v___x_4408_; lean_object* v___x_4409_; lean_object* v___x_4410_; lean_object* v___x_4411_; lean_object* v___x_4412_; lean_object* v___x_4413_; lean_object* v___x_4414_; lean_object* v___x_4416_; 
v_r_4402_ = l_Lean_mkRawNatLit(v_value_4398_);
v___x_4403_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6);
v___x_4404_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9);
lean_inc(v_val_4390_);
v___x_4405_ = l_Lean_mkNatLit(v_val_4390_);
lean_inc_ref(v___x_4405_);
v___x_4406_ = l_Lean_Expr_app___override(v___x_4404_, v___x_4405_);
v___x_4407_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12);
v___x_4408_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16);
v___x_4409_ = lean_unsigned_to_nat(1u);
v___x_4410_ = lean_nat_sub(v_val_4390_, v___x_4409_);
lean_dec(v_val_4390_);
v___x_4411_ = l_Lean_mkNatLit(v___x_4410_);
v___x_4412_ = l_Lean_Expr_app___override(v___x_4408_, v___x_4411_);
lean_inc_ref(v_r_4402_);
v___x_4413_ = l_Lean_mkApp3(v___x_4407_, v___x_4405_, v___x_4412_, v_r_4402_);
v___x_4414_ = l_Lean_mkApp3(v___x_4403_, v___x_4406_, v_r_4402_, v___x_4413_);
if (v_isShared_4397_ == 0)
{
lean_ctor_set_tag(v___x_4396_, 0);
lean_ctor_set(v___x_4396_, 0, v___x_4414_);
v___x_4416_ = v___x_4396_;
goto v_reusejp_4415_;
}
else
{
lean_object* v_reuseFailAlloc_4418_; 
v_reuseFailAlloc_4418_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4418_, 0, v___x_4414_);
v___x_4416_ = v_reuseFailAlloc_4418_;
goto v_reusejp_4415_;
}
v_reusejp_4415_:
{
uint8_t v_tag_4417_; 
v_tag_4417_ = 0;
struct lean_results_1 _res = {v___x_4416_, v_tag_4417_};
return _res;
}
}
}
}
else
{
lean_object* v___x_4420_; uint8_t v_tag_4421_; 
lean_dec(v___y_4392_);
lean_dec(v_val_4390_);
v___x_4420_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_4421_ = 0;
struct lean_results_1 _res = {v___x_4420_, v_tag_4421_};
return _res;
}
}
else
{
uint8_t v_tag_4422_; 
lean_dec(v_val_4390_);
v_tag_4422_ = 1;
struct lean_results_1 _res = {v___y_4392_, v_tag_4422_};
return _res;
}
}
else
{
lean_object* v___x_4423_; uint8_t v_tag_4424_; 
lean_dec(v___y_4388_);
lean_dec_ref(v___x_4384_);
v___x_4423_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_4424_ = 0;
struct lean_results_1 _res = {v___x_4423_, v_tag_4424_};
return _res;
}
}
else
{
uint8_t v_tag_4425_; 
lean_dec_ref(v___x_4384_);
v_tag_4425_ = 1;
struct lean_results_1 _res = {v___y_4388_, v_tag_4425_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Fin_reduceCastLT___redArg___boxed(lean_object* v_e_4426_, lean_object* v_a_4427_, lean_object* v_a_4428_, lean_object* v_a_4429_, lean_object* v_a_4430_, lean_object* v_a_4431_){
_start:
{
lean_object* v_res_4432_; 
{
struct lean_results_1 _res = l_Fin_reduceCastLT___redArg(v_e_4426_, v_a_4427_, v_a_4428_, v_a_4429_, v_a_4430_);
v_res_4432_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4432_, 0, _res.v0);
}
lean_dec(v_a_4430_);
lean_dec_ref(v_a_4429_);
lean_dec(v_a_4428_);
lean_dec_ref(v_a_4427_);
lean_dec_ref(v_e_4426_);
return v_res_4432_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceCastLT(lean_object* v_e_4433_, lean_object* v_a_4434_, lean_object* v_a_4435_, lean_object* v_a_4436_, lean_object* v_a_4437_, lean_object* v_a_4438_, lean_object* v_a_4439_, lean_object* v_a_4440_){
_start:
{
return l_Fin_reduceCastLT___redArg(v_e_4433_, v_a_4437_, v_a_4438_, v_a_4439_, v_a_4440_);
}
}
LEAN_EXPORT lean_object* l_Fin_reduceCastLT___boxed(lean_object* v_e_4444_, lean_object* v_a_4445_, lean_object* v_a_4446_, lean_object* v_a_4447_, lean_object* v_a_4448_, lean_object* v_a_4449_, lean_object* v_a_4450_, lean_object* v_a_4451_, lean_object* v_a_4452_){
_start:
{
lean_object* v_res_4453_; 
{
struct lean_results_1 _res = l_Fin_reduceCastLT(v_e_4444_, v_a_4445_, v_a_4446_, v_a_4447_, v_a_4448_, v_a_4449_, v_a_4450_, v_a_4451_);
v_res_4453_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4453_, 0, _res.v0);
}
lean_dec(v_a_4451_);
lean_dec_ref(v_a_4450_);
lean_dec(v_a_4449_);
lean_dec_ref(v_a_4448_);
lean_dec(v_a_4447_);
lean_dec_ref(v_a_4446_);
lean_dec(v_a_4445_);
lean_dec_ref(v_e_4444_);
return v_res_4453_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLT_declare__181_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3019290488____hygCtx___hyg_21_(){
_start:
{
lean_object* v___x_4471_; lean_object* v___x_4472_; lean_object* v___x_4473_; 
v___x_4471_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLT_declare__181___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3019290488____hygCtx___hyg_21_));
v___x_4472_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLT_declare__181___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3019290488____hygCtx___hyg_21_));
v___x_4473_ = lean_alloc_closure((void*)(l_Fin_reduceCastLT___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinDSimproc(v___x_4471_, v___x_4472_, v___x_4473_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLT_declare__181_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3019290488____hygCtx___hyg_21____boxed(lean_object* v_a_4476_){
_start:
{
lean_object* v_res_4477_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLT_declare__181_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3019290488____hygCtx___hyg_21_();
v_res_4477_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4477_, 0, _res.v0);
}
return v_res_4477_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastLT___regBuiltin_Fin_reduceCastLT_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3019290488____hygCtx___hyg_23_(void){
_start:
{
lean_object* v___x_4478_; lean_object* v___x_4479_; 
v___x_4478_ = lean_alloc_closure((void*)(l_Fin_reduceCastLT___boxed), 9, 0);
v___x_4479_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4479_, 0, v___x_4478_);
return v___x_4479_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastLT___regBuiltin_Fin_reduceCastLT_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3019290488____hygCtx___hyg_23_(){
_start:
{
lean_object* v___x_4481_; uint8_t v___x_4482_; lean_object* v___x_4483_; 
v___x_4481_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLT_declare__181___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3019290488____hygCtx___hyg_21_));
v___x_4482_ = 1;
v___x_4483_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastLT___regBuiltin_Fin_reduceCastLT_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3019290488____hygCtx___hyg_23_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastLT___regBuiltin_Fin_reduceCastLT_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3019290488____hygCtx___hyg_23__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastLT___regBuiltin_Fin_reduceCastLT_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3019290488____hygCtx___hyg_23_);
return l_Lean_Meta_Simp_addSimprocBuiltinAttr(v___x_4481_, v___x_4482_, v___x_4483_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastLT___regBuiltin_Fin_reduceCastLT_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3019290488____hygCtx___hyg_23____boxed(lean_object* v_a_4486_){
_start:
{
lean_object* v_res_4487_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastLT___regBuiltin_Fin_reduceCastLT_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3019290488____hygCtx___hyg_23_();
v_res_4487_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4487_, 0, _res.v0);
}
return v_res_4487_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastLT___regBuiltin_Fin_reduceCastLT_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3019290488____hygCtx___hyg_25_(){
_start:
{
lean_object* v___x_4489_; uint8_t v___x_4490_; lean_object* v___x_4491_; 
v___x_4489_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLT_declare__181___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3019290488____hygCtx___hyg_21_));
v___x_4490_ = 1;
v___x_4491_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastLT___regBuiltin_Fin_reduceCastLT_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3019290488____hygCtx___hyg_23_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastLT___regBuiltin_Fin_reduceCastLT_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3019290488____hygCtx___hyg_23__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastLT___regBuiltin_Fin_reduceCastLT_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3019290488____hygCtx___hyg_23_);
return l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(v___x_4489_, v___x_4490_, v___x_4491_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastLT___regBuiltin_Fin_reduceCastLT_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3019290488____hygCtx___hyg_25____boxed(lean_object* v_a_4494_){
_start:
{
lean_object* v_res_4495_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastLT___regBuiltin_Fin_reduceCastLT_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3019290488____hygCtx___hyg_25_();
v_res_4495_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4495_, 0, _res.v0);
}
return v_res_4495_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceCastLE___redArg(lean_object* v_e_4500_, lean_object* v_a_4501_, lean_object* v_a_4502_, lean_object* v_a_4503_, lean_object* v_a_4504_){
_start:
{
lean_object* v___x_4506_; lean_object* v___x_4507_; uint8_t v___x_4508_; 
v___x_4506_ = ((lean_object*)(l_Fin_reduceCastLE___redArg___closed__1));
v___x_4507_ = lean_unsigned_to_nat(4u);
v___x_4508_ = l_Lean_Expr_isAppOfArity(v_e_4500_, v___x_4506_, v___x_4507_);
if (v___x_4508_ == 0)
{
lean_object* v___x_4509_; uint8_t v_tag_4510_; 
v___x_4509_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_4510_ = 0;
struct lean_results_1 _res = {v___x_4509_, v_tag_4510_};
return _res;
}
else
{
lean_object* v___x_4511_; lean_object* v___x_4512_; lean_object* v___x_4513_; lean_object* v___y_4514_; uint8_t v___y_4515_; 
v___x_4511_ = l_Lean_Expr_appFn_x21(v_e_4500_);
v___x_4512_ = l_Lean_Expr_appFn_x21(v___x_4511_);
lean_dec_ref(v___x_4511_);
v___x_4513_ = l_Lean_Expr_appArg_x21(v___x_4512_);
lean_dec_ref(v___x_4512_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v___x_4513_, v_a_4501_, v_a_4502_, v_a_4503_, v_a_4504_);
v___y_4514_ = _res.v0;
v___y_4515_ = _res.v1;
}
lean_dec_ref(v___x_4513_);
if (v___y_4515_ == 0)
{
if (lean_obj_tag(v___y_4514_) == 1)
{
lean_object* v_val_4516_; lean_object* v___x_4517_; lean_object* v___y_4518_; uint8_t v___y_4519_; 
v_val_4516_ = lean_ctor_get(v___y_4514_, 0);
lean_inc(v_val_4516_);
lean_dec_ref_known(v___y_4514_, 1);
v___x_4517_ = l_Lean_Expr_appArg_x21(v_e_4500_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_4517_, v_a_4501_, v_a_4502_, v_a_4503_, v_a_4504_);
v___y_4518_ = _res.v0;
v___y_4519_ = _res.v1;
}
if (v___y_4519_ == 0)
{
if (lean_obj_tag(v___y_4518_) == 1)
{
lean_object* v_val_4520_; lean_object* v___x_4522_; uint8_t v_isShared_4523_; uint8_t v_isSharedCheck_4546_; 
v_val_4520_ = lean_ctor_get(v___y_4518_, 0);
v_isSharedCheck_4546_ = !lean_is_exclusive(v___y_4518_);
if (v_isSharedCheck_4546_ == 0)
{
v___x_4522_ = v___y_4518_;
v_isShared_4523_ = v_isSharedCheck_4546_;
goto v_resetjp_4521_;
}
else
{
lean_inc(v_val_4520_);
lean_dec(v___y_4518_);
v___x_4522_ = lean_box(0);
v_isShared_4523_ = v_isSharedCheck_4546_;
goto v_resetjp_4521_;
}
v_resetjp_4521_:
{
lean_object* v_n_4524_; lean_object* v_value_4525_; uint8_t v___x_4526_; 
v_n_4524_ = lean_ctor_get(v_val_4520_, 0);
lean_inc(v_n_4524_);
v_value_4525_ = lean_ctor_get(v_val_4520_, 1);
lean_inc(v_value_4525_);
lean_dec(v_val_4520_);
v___x_4526_ = lean_nat_dec_le(v_n_4524_, v_val_4516_);
lean_dec(v_n_4524_);
if (v___x_4526_ == 0)
{
lean_object* v___x_4527_; uint8_t v_tag_4528_; 
lean_dec(v_value_4525_);
lean_del_object(v___x_4522_);
lean_dec(v_val_4516_);
v___x_4527_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_4528_ = 0;
struct lean_results_1 _res = {v___x_4527_, v_tag_4528_};
return _res;
}
else
{
lean_object* v_r_4529_; lean_object* v___x_4530_; lean_object* v___x_4531_; lean_object* v___x_4532_; lean_object* v___x_4533_; lean_object* v___x_4534_; lean_object* v___x_4535_; lean_object* v___x_4536_; lean_object* v___x_4537_; lean_object* v___x_4538_; lean_object* v___x_4539_; lean_object* v___x_4540_; lean_object* v___x_4541_; lean_object* v___x_4543_; 
v_r_4529_ = l_Lean_mkRawNatLit(v_value_4525_);
v___x_4530_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6);
v___x_4531_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9);
lean_inc(v_val_4516_);
v___x_4532_ = l_Lean_mkNatLit(v_val_4516_);
lean_inc_ref(v___x_4532_);
v___x_4533_ = l_Lean_Expr_app___override(v___x_4531_, v___x_4532_);
v___x_4534_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12);
v___x_4535_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16);
v___x_4536_ = lean_unsigned_to_nat(1u);
v___x_4537_ = lean_nat_sub(v_val_4516_, v___x_4536_);
lean_dec(v_val_4516_);
v___x_4538_ = l_Lean_mkNatLit(v___x_4537_);
v___x_4539_ = l_Lean_Expr_app___override(v___x_4535_, v___x_4538_);
lean_inc_ref(v_r_4529_);
v___x_4540_ = l_Lean_mkApp3(v___x_4534_, v___x_4532_, v___x_4539_, v_r_4529_);
v___x_4541_ = l_Lean_mkApp3(v___x_4530_, v___x_4533_, v_r_4529_, v___x_4540_);
if (v_isShared_4523_ == 0)
{
lean_ctor_set_tag(v___x_4522_, 0);
lean_ctor_set(v___x_4522_, 0, v___x_4541_);
v___x_4543_ = v___x_4522_;
goto v_reusejp_4542_;
}
else
{
lean_object* v_reuseFailAlloc_4545_; 
v_reuseFailAlloc_4545_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4545_, 0, v___x_4541_);
v___x_4543_ = v_reuseFailAlloc_4545_;
goto v_reusejp_4542_;
}
v_reusejp_4542_:
{
uint8_t v_tag_4544_; 
v_tag_4544_ = 0;
struct lean_results_1 _res = {v___x_4543_, v_tag_4544_};
return _res;
}
}
}
}
else
{
lean_object* v___x_4547_; uint8_t v_tag_4548_; 
lean_dec(v___y_4518_);
lean_dec(v_val_4516_);
v___x_4547_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_4548_ = 0;
struct lean_results_1 _res = {v___x_4547_, v_tag_4548_};
return _res;
}
}
else
{
uint8_t v_tag_4549_; 
lean_dec(v_val_4516_);
v_tag_4549_ = 1;
struct lean_results_1 _res = {v___y_4518_, v_tag_4549_};
return _res;
}
}
else
{
lean_object* v___x_4550_; uint8_t v_tag_4551_; 
lean_dec(v___y_4514_);
v___x_4550_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_4551_ = 0;
struct lean_results_1 _res = {v___x_4550_, v_tag_4551_};
return _res;
}
}
else
{
uint8_t v_tag_4552_; 
v_tag_4552_ = 1;
struct lean_results_1 _res = {v___y_4514_, v_tag_4552_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Fin_reduceCastLE___redArg___boxed(lean_object* v_e_4553_, lean_object* v_a_4554_, lean_object* v_a_4555_, lean_object* v_a_4556_, lean_object* v_a_4557_, lean_object* v_a_4558_){
_start:
{
lean_object* v_res_4559_; 
{
struct lean_results_1 _res = l_Fin_reduceCastLE___redArg(v_e_4553_, v_a_4554_, v_a_4555_, v_a_4556_, v_a_4557_);
v_res_4559_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4559_, 0, _res.v0);
}
lean_dec(v_a_4557_);
lean_dec_ref(v_a_4556_);
lean_dec(v_a_4555_);
lean_dec_ref(v_a_4554_);
lean_dec_ref(v_e_4553_);
return v_res_4559_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceCastLE(lean_object* v_e_4560_, lean_object* v_a_4561_, lean_object* v_a_4562_, lean_object* v_a_4563_, lean_object* v_a_4564_, lean_object* v_a_4565_, lean_object* v_a_4566_, lean_object* v_a_4567_){
_start:
{
return l_Fin_reduceCastLE___redArg(v_e_4560_, v_a_4564_, v_a_4565_, v_a_4566_, v_a_4567_);
}
}
LEAN_EXPORT lean_object* l_Fin_reduceCastLE___boxed(lean_object* v_e_4571_, lean_object* v_a_4572_, lean_object* v_a_4573_, lean_object* v_a_4574_, lean_object* v_a_4575_, lean_object* v_a_4576_, lean_object* v_a_4577_, lean_object* v_a_4578_, lean_object* v_a_4579_){
_start:
{
lean_object* v_res_4580_; 
{
struct lean_results_1 _res = l_Fin_reduceCastLE(v_e_4571_, v_a_4572_, v_a_4573_, v_a_4574_, v_a_4575_, v_a_4576_, v_a_4577_, v_a_4578_);
v_res_4580_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4580_, 0, _res.v0);
}
lean_dec(v_a_4578_);
lean_dec_ref(v_a_4577_);
lean_dec(v_a_4576_);
lean_dec_ref(v_a_4575_);
lean_dec(v_a_4574_);
lean_dec_ref(v_a_4573_);
lean_dec(v_a_4572_);
lean_dec_ref(v_e_4571_);
return v_res_4580_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLE_declare__186_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4222132389____hygCtx___hyg_21_(){
_start:
{
lean_object* v___x_4598_; lean_object* v___x_4599_; lean_object* v___x_4600_; 
v___x_4598_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLE_declare__186___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4222132389____hygCtx___hyg_21_));
v___x_4599_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLE_declare__186___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4222132389____hygCtx___hyg_21_));
v___x_4600_ = lean_alloc_closure((void*)(l_Fin_reduceCastLE___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinDSimproc(v___x_4598_, v___x_4599_, v___x_4600_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLE_declare__186_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4222132389____hygCtx___hyg_21____boxed(lean_object* v_a_4603_){
_start:
{
lean_object* v_res_4604_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLE_declare__186_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4222132389____hygCtx___hyg_21_();
v_res_4604_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4604_, 0, _res.v0);
}
return v_res_4604_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastLE___regBuiltin_Fin_reduceCastLE_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4222132389____hygCtx___hyg_23_(void){
_start:
{
lean_object* v___x_4605_; lean_object* v___x_4606_; 
v___x_4605_ = lean_alloc_closure((void*)(l_Fin_reduceCastLE___boxed), 9, 0);
v___x_4606_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4606_, 0, v___x_4605_);
return v___x_4606_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastLE___regBuiltin_Fin_reduceCastLE_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4222132389____hygCtx___hyg_23_(){
_start:
{
lean_object* v___x_4608_; uint8_t v___x_4609_; lean_object* v___x_4610_; 
v___x_4608_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLE_declare__186___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4222132389____hygCtx___hyg_21_));
v___x_4609_ = 1;
v___x_4610_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastLE___regBuiltin_Fin_reduceCastLE_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4222132389____hygCtx___hyg_23_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastLE___regBuiltin_Fin_reduceCastLE_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4222132389____hygCtx___hyg_23__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastLE___regBuiltin_Fin_reduceCastLE_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4222132389____hygCtx___hyg_23_);
return l_Lean_Meta_Simp_addSimprocBuiltinAttr(v___x_4608_, v___x_4609_, v___x_4610_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastLE___regBuiltin_Fin_reduceCastLE_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4222132389____hygCtx___hyg_23____boxed(lean_object* v_a_4613_){
_start:
{
lean_object* v_res_4614_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastLE___regBuiltin_Fin_reduceCastLE_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4222132389____hygCtx___hyg_23_();
v_res_4614_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4614_, 0, _res.v0);
}
return v_res_4614_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastLE___regBuiltin_Fin_reduceCastLE_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4222132389____hygCtx___hyg_25_(){
_start:
{
lean_object* v___x_4616_; uint8_t v___x_4617_; lean_object* v___x_4618_; 
v___x_4616_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLE_declare__186___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4222132389____hygCtx___hyg_21_));
v___x_4617_ = 1;
v___x_4618_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastLE___regBuiltin_Fin_reduceCastLE_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4222132389____hygCtx___hyg_23_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastLE___regBuiltin_Fin_reduceCastLE_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4222132389____hygCtx___hyg_23__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastLE___regBuiltin_Fin_reduceCastLE_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4222132389____hygCtx___hyg_23_);
return l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(v___x_4616_, v___x_4617_, v___x_4618_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastLE___regBuiltin_Fin_reduceCastLE_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4222132389____hygCtx___hyg_25____boxed(lean_object* v_a_4621_){
_start:
{
lean_object* v_res_4622_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastLE___regBuiltin_Fin_reduceCastLE_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4222132389____hygCtx___hyg_25_();
v_res_4622_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4622_, 0, _res.v0);
}
return v_res_4622_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceSubNat___redArg(lean_object* v_e_4627_, lean_object* v_a_4628_, lean_object* v_a_4629_, lean_object* v_a_4630_, lean_object* v_a_4631_){
_start:
{
lean_object* v___x_4633_; lean_object* v___x_4634_; uint8_t v___x_4635_; 
v___x_4633_ = ((lean_object*)(l_Fin_reduceSubNat___redArg___closed__1));
v___x_4634_ = lean_unsigned_to_nat(4u);
v___x_4635_ = l_Lean_Expr_isAppOfArity(v_e_4627_, v___x_4633_, v___x_4634_);
if (v___x_4635_ == 0)
{
lean_object* v___x_4636_; uint8_t v_tag_4637_; 
v___x_4636_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_4637_ = 0;
struct lean_results_1 _res = {v___x_4636_, v_tag_4637_};
return _res;
}
else
{
lean_object* v___x_4638_; lean_object* v___x_4639_; lean_object* v___x_4640_; lean_object* v___y_4641_; uint8_t v___y_4642_; 
v___x_4638_ = l_Lean_Expr_appFn_x21(v_e_4627_);
v___x_4639_ = l_Lean_Expr_appFn_x21(v___x_4638_);
v___x_4640_ = l_Lean_Expr_appArg_x21(v___x_4639_);
lean_dec_ref(v___x_4639_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v___x_4640_, v_a_4628_, v_a_4629_, v_a_4630_, v_a_4631_);
v___y_4641_ = _res.v0;
v___y_4642_ = _res.v1;
}
lean_dec_ref(v___x_4640_);
if (v___y_4642_ == 0)
{
if (lean_obj_tag(v___y_4641_) == 1)
{
lean_object* v_val_4643_; lean_object* v___x_4644_; lean_object* v___y_4645_; uint8_t v___y_4646_; 
v_val_4643_ = lean_ctor_get(v___y_4641_, 0);
lean_inc(v_val_4643_);
lean_dec_ref_known(v___y_4641_, 1);
v___x_4644_ = l_Lean_Expr_appArg_x21(v___x_4638_);
lean_dec_ref(v___x_4638_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_4644_, v_a_4628_, v_a_4629_, v_a_4630_, v_a_4631_);
v___y_4645_ = _res.v0;
v___y_4646_ = _res.v1;
}
if (v___y_4646_ == 0)
{
if (lean_obj_tag(v___y_4645_) == 1)
{
lean_object* v_val_4647_; lean_object* v___x_4649_; uint8_t v_isShared_4650_; uint8_t v_isSharedCheck_4675_; 
v_val_4647_ = lean_ctor_get(v___y_4645_, 0);
v_isSharedCheck_4675_ = !lean_is_exclusive(v___y_4645_);
if (v_isSharedCheck_4675_ == 0)
{
v___x_4649_ = v___y_4645_;
v_isShared_4650_ = v_isSharedCheck_4675_;
goto v_resetjp_4648_;
}
else
{
lean_inc(v_val_4647_);
lean_dec(v___y_4645_);
v___x_4649_ = lean_box(0);
v_isShared_4650_ = v_isSharedCheck_4675_;
goto v_resetjp_4648_;
}
v_resetjp_4648_:
{
lean_object* v_n_4651_; lean_object* v_value_4652_; uint8_t v___x_4653_; 
v_n_4651_ = lean_ctor_get(v_val_4647_, 0);
lean_inc(v_n_4651_);
v_value_4652_ = lean_ctor_get(v_val_4647_, 1);
lean_inc(v_value_4652_);
lean_dec(v_val_4647_);
v___x_4653_ = lean_nat_dec_le(v_val_4643_, v_value_4652_);
if (v___x_4653_ == 0)
{
lean_object* v___x_4654_; uint8_t v_tag_4655_; 
lean_dec(v_value_4652_);
lean_dec(v_n_4651_);
lean_del_object(v___x_4649_);
lean_dec(v_val_4643_);
v___x_4654_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_4655_ = 0;
struct lean_results_1 _res = {v___x_4654_, v_tag_4655_};
return _res;
}
else
{
lean_object* v___x_4656_; lean_object* v___x_4657_; lean_object* v_r_4658_; lean_object* v___x_4659_; lean_object* v___x_4660_; lean_object* v___x_4661_; lean_object* v___x_4662_; lean_object* v___x_4663_; lean_object* v___x_4664_; lean_object* v___x_4665_; lean_object* v___x_4666_; lean_object* v___x_4667_; lean_object* v___x_4668_; lean_object* v___x_4669_; lean_object* v___x_4670_; lean_object* v___x_4672_; 
v___x_4656_ = lean_nat_sub(v_n_4651_, v_val_4643_);
lean_dec(v_n_4651_);
v___x_4657_ = lean_nat_sub(v_value_4652_, v_val_4643_);
lean_dec(v_val_4643_);
lean_dec(v_value_4652_);
v_r_4658_ = l_Lean_mkRawNatLit(v___x_4657_);
v___x_4659_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6);
v___x_4660_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9);
lean_inc(v___x_4656_);
v___x_4661_ = l_Lean_mkNatLit(v___x_4656_);
lean_inc_ref(v___x_4661_);
v___x_4662_ = l_Lean_Expr_app___override(v___x_4660_, v___x_4661_);
v___x_4663_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12);
v___x_4664_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16);
v___x_4665_ = lean_unsigned_to_nat(1u);
v___x_4666_ = lean_nat_sub(v___x_4656_, v___x_4665_);
lean_dec(v___x_4656_);
v___x_4667_ = l_Lean_mkNatLit(v___x_4666_);
v___x_4668_ = l_Lean_Expr_app___override(v___x_4664_, v___x_4667_);
lean_inc_ref(v_r_4658_);
v___x_4669_ = l_Lean_mkApp3(v___x_4663_, v___x_4661_, v___x_4668_, v_r_4658_);
v___x_4670_ = l_Lean_mkApp3(v___x_4659_, v___x_4662_, v_r_4658_, v___x_4669_);
if (v_isShared_4650_ == 0)
{
lean_ctor_set_tag(v___x_4649_, 0);
lean_ctor_set(v___x_4649_, 0, v___x_4670_);
v___x_4672_ = v___x_4649_;
goto v_reusejp_4671_;
}
else
{
lean_object* v_reuseFailAlloc_4674_; 
v_reuseFailAlloc_4674_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4674_, 0, v___x_4670_);
v___x_4672_ = v_reuseFailAlloc_4674_;
goto v_reusejp_4671_;
}
v_reusejp_4671_:
{
uint8_t v_tag_4673_; 
v_tag_4673_ = 0;
struct lean_results_1 _res = {v___x_4672_, v_tag_4673_};
return _res;
}
}
}
}
else
{
lean_object* v___x_4676_; uint8_t v_tag_4677_; 
lean_dec(v___y_4645_);
lean_dec(v_val_4643_);
v___x_4676_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_4677_ = 0;
struct lean_results_1 _res = {v___x_4676_, v_tag_4677_};
return _res;
}
}
else
{
uint8_t v_tag_4678_; 
lean_dec(v_val_4643_);
v_tag_4678_ = 1;
struct lean_results_1 _res = {v___y_4645_, v_tag_4678_};
return _res;
}
}
else
{
lean_object* v___x_4679_; uint8_t v_tag_4680_; 
lean_dec(v___y_4641_);
lean_dec_ref(v___x_4638_);
v___x_4679_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_4680_ = 0;
struct lean_results_1 _res = {v___x_4679_, v_tag_4680_};
return _res;
}
}
else
{
uint8_t v_tag_4681_; 
lean_dec_ref(v___x_4638_);
v_tag_4681_ = 1;
struct lean_results_1 _res = {v___y_4641_, v_tag_4681_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Fin_reduceSubNat___redArg___boxed(lean_object* v_e_4682_, lean_object* v_a_4683_, lean_object* v_a_4684_, lean_object* v_a_4685_, lean_object* v_a_4686_, lean_object* v_a_4687_){
_start:
{
lean_object* v_res_4688_; 
{
struct lean_results_1 _res = l_Fin_reduceSubNat___redArg(v_e_4682_, v_a_4683_, v_a_4684_, v_a_4685_, v_a_4686_);
v_res_4688_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4688_, 0, _res.v0);
}
lean_dec(v_a_4686_);
lean_dec_ref(v_a_4685_);
lean_dec(v_a_4684_);
lean_dec_ref(v_a_4683_);
lean_dec_ref(v_e_4682_);
return v_res_4688_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reduceSubNat(lean_object* v_e_4689_, lean_object* v_a_4690_, lean_object* v_a_4691_, lean_object* v_a_4692_, lean_object* v_a_4693_, lean_object* v_a_4694_, lean_object* v_a_4695_, lean_object* v_a_4696_){
_start:
{
return l_Fin_reduceSubNat___redArg(v_e_4689_, v_a_4693_, v_a_4694_, v_a_4695_, v_a_4696_);
}
}
LEAN_EXPORT lean_object* l_Fin_reduceSubNat___boxed(lean_object* v_e_4700_, lean_object* v_a_4701_, lean_object* v_a_4702_, lean_object* v_a_4703_, lean_object* v_a_4704_, lean_object* v_a_4705_, lean_object* v_a_4706_, lean_object* v_a_4707_, lean_object* v_a_4708_){
_start:
{
lean_object* v_res_4709_; 
{
struct lean_results_1 _res = l_Fin_reduceSubNat(v_e_4700_, v_a_4701_, v_a_4702_, v_a_4703_, v_a_4704_, v_a_4705_, v_a_4706_, v_a_4707_);
v_res_4709_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4709_, 0, _res.v0);
}
lean_dec(v_a_4707_);
lean_dec_ref(v_a_4706_);
lean_dec(v_a_4705_);
lean_dec_ref(v_a_4704_);
lean_dec(v_a_4703_);
lean_dec_ref(v_a_4702_);
lean_dec(v_a_4701_);
lean_dec_ref(v_e_4700_);
return v_res_4709_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSubNat_declare__191_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2103365366____hygCtx___hyg_22_(){
_start:
{
lean_object* v___x_4727_; lean_object* v___x_4728_; lean_object* v___x_4729_; 
v___x_4727_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSubNat_declare__191___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2103365366____hygCtx___hyg_22_));
v___x_4728_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSubNat_declare__191___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2103365366____hygCtx___hyg_22_));
v___x_4729_ = lean_alloc_closure((void*)(l_Fin_reduceSubNat___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinDSimproc(v___x_4727_, v___x_4728_, v___x_4729_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSubNat_declare__191_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2103365366____hygCtx___hyg_22____boxed(lean_object* v_a_4732_){
_start:
{
lean_object* v_res_4733_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSubNat_declare__191_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2103365366____hygCtx___hyg_22_();
v_res_4733_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4733_, 0, _res.v0);
}
return v_res_4733_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSubNat___regBuiltin_Fin_reduceSubNat_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2103365366____hygCtx___hyg_24_(void){
_start:
{
lean_object* v___x_4734_; lean_object* v___x_4735_; 
v___x_4734_ = lean_alloc_closure((void*)(l_Fin_reduceSubNat___boxed), 9, 0);
v___x_4735_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4735_, 0, v___x_4734_);
return v___x_4735_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSubNat___regBuiltin_Fin_reduceSubNat_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2103365366____hygCtx___hyg_24_(){
_start:
{
lean_object* v___x_4737_; uint8_t v___x_4738_; lean_object* v___x_4739_; 
v___x_4737_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSubNat_declare__191___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2103365366____hygCtx___hyg_22_));
v___x_4738_ = 1;
v___x_4739_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSubNat___regBuiltin_Fin_reduceSubNat_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2103365366____hygCtx___hyg_24_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSubNat___regBuiltin_Fin_reduceSubNat_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2103365366____hygCtx___hyg_24__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSubNat___regBuiltin_Fin_reduceSubNat_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2103365366____hygCtx___hyg_24_);
return l_Lean_Meta_Simp_addSimprocBuiltinAttr(v___x_4737_, v___x_4738_, v___x_4739_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSubNat___regBuiltin_Fin_reduceSubNat_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2103365366____hygCtx___hyg_24____boxed(lean_object* v_a_4742_){
_start:
{
lean_object* v_res_4743_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSubNat___regBuiltin_Fin_reduceSubNat_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2103365366____hygCtx___hyg_24_();
v_res_4743_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4743_, 0, _res.v0);
}
return v_res_4743_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSubNat___regBuiltin_Fin_reduceSubNat_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2103365366____hygCtx___hyg_26_(){
_start:
{
lean_object* v___x_4745_; uint8_t v___x_4746_; lean_object* v___x_4747_; 
v___x_4745_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSubNat_declare__191___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2103365366____hygCtx___hyg_22_));
v___x_4746_ = 1;
v___x_4747_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSubNat___regBuiltin_Fin_reduceSubNat_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2103365366____hygCtx___hyg_24_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSubNat___regBuiltin_Fin_reduceSubNat_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2103365366____hygCtx___hyg_24__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSubNat___regBuiltin_Fin_reduceSubNat_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2103365366____hygCtx___hyg_24_);
return l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(v___x_4745_, v___x_4746_, v___x_4747_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSubNat___regBuiltin_Fin_reduceSubNat_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2103365366____hygCtx___hyg_26____boxed(lean_object* v_a_4750_){
_start:
{
lean_object* v_res_4751_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSubNat___regBuiltin_Fin_reduceSubNat_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2103365366____hygCtx___hyg_26_();
v_res_4751_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4751_, 0, _res.v0);
}
return v_res_4751_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reducePred___redArg(lean_object* v_e_4756_, lean_object* v_a_4757_, lean_object* v_a_4758_, lean_object* v_a_4759_, lean_object* v_a_4760_){
_start:
{
lean_object* v___x_4765_; lean_object* v___x_4766_; uint8_t v___x_4767_; 
v___x_4765_ = ((lean_object*)(l_Fin_reducePred___redArg___closed__1));
v___x_4766_ = lean_unsigned_to_nat(3u);
v___x_4767_ = l_Lean_Expr_isAppOfArity(v_e_4756_, v___x_4765_, v___x_4766_);
if (v___x_4767_ == 0)
{
lean_object* v___x_4768_; uint8_t v_tag_4769_; 
v___x_4768_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_4769_ = 0;
struct lean_results_1 _res = {v___x_4768_, v_tag_4769_};
return _res;
}
else
{
lean_object* v___x_4770_; lean_object* v___x_4771_; lean_object* v___y_4772_; uint8_t v___y_4773_; 
v___x_4770_ = l_Lean_Expr_appFn_x21(v_e_4756_);
v___x_4771_ = l_Lean_Expr_appArg_x21(v___x_4770_);
lean_dec_ref(v___x_4770_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_fromExpr_x3f___redArg(v___x_4771_, v_a_4757_, v_a_4758_, v_a_4759_, v_a_4760_);
v___y_4772_ = _res.v0;
v___y_4773_ = _res.v1;
}
if (v___y_4773_ == 0)
{
if (lean_obj_tag(v___y_4772_) == 1)
{
lean_object* v_val_4774_; lean_object* v___x_4776_; uint8_t v_isShared_4777_; uint8_t v_isSharedCheck_4804_; 
v_val_4774_ = lean_ctor_get(v___y_4772_, 0);
v_isSharedCheck_4804_ = !lean_is_exclusive(v___y_4772_);
if (v_isSharedCheck_4804_ == 0)
{
v___x_4776_ = v___y_4772_;
v_isShared_4777_ = v_isSharedCheck_4804_;
goto v_resetjp_4775_;
}
else
{
lean_inc(v_val_4774_);
lean_dec(v___y_4772_);
v___x_4776_ = lean_box(0);
v_isShared_4777_ = v_isSharedCheck_4804_;
goto v_resetjp_4775_;
}
v_resetjp_4775_:
{
lean_object* v_n_4778_; lean_object* v_value_4779_; lean_object* v_zero_4780_; uint8_t v_isZero_4781_; 
v_n_4778_ = lean_ctor_get(v_val_4774_, 0);
lean_inc(v_n_4778_);
v_value_4779_ = lean_ctor_get(v_val_4774_, 1);
lean_inc(v_value_4779_);
lean_dec(v_val_4774_);
v_zero_4780_ = lean_unsigned_to_nat(0u);
v_isZero_4781_ = lean_nat_dec_eq(v_n_4778_, v_zero_4780_);
if (v_isZero_4781_ == 0)
{
uint8_t v___x_4782_; 
v___x_4782_ = lean_nat_dec_eq(v_value_4779_, v_zero_4780_);
if (v___x_4782_ == 0)
{
lean_object* v_one_4783_; lean_object* v_n_4784_; lean_object* v___x_4785_; lean_object* v_r_4786_; lean_object* v___x_4787_; lean_object* v___x_4788_; lean_object* v___x_4789_; lean_object* v___x_4790_; lean_object* v___x_4791_; lean_object* v___x_4792_; lean_object* v___x_4793_; lean_object* v___x_4794_; lean_object* v___x_4795_; lean_object* v___x_4796_; lean_object* v___x_4797_; lean_object* v___x_4799_; 
v_one_4783_ = lean_unsigned_to_nat(1u);
v_n_4784_ = lean_nat_sub(v_n_4778_, v_one_4783_);
lean_dec(v_n_4778_);
v___x_4785_ = lean_nat_sub(v_value_4779_, v_one_4783_);
lean_dec(v_value_4779_);
v_r_4786_ = l_Lean_mkRawNatLit(v___x_4785_);
v___x_4787_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__6);
v___x_4788_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__9);
lean_inc(v_n_4784_);
v___x_4789_ = l_Lean_mkNatLit(v_n_4784_);
lean_inc_ref(v___x_4789_);
v___x_4790_ = l_Lean_Expr_app___override(v___x_4788_, v___x_4789_);
v___x_4791_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__12);
v___x_4792_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16_once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__16);
v___x_4793_ = lean_nat_sub(v_n_4784_, v_one_4783_);
lean_dec(v_n_4784_);
v___x_4794_ = l_Lean_mkNatLit(v___x_4793_);
v___x_4795_ = l_Lean_Expr_app___override(v___x_4792_, v___x_4794_);
lean_inc_ref(v_r_4786_);
v___x_4796_ = l_Lean_mkApp3(v___x_4791_, v___x_4789_, v___x_4795_, v_r_4786_);
v___x_4797_ = l_Lean_mkApp3(v___x_4787_, v___x_4790_, v_r_4786_, v___x_4796_);
if (v_isShared_4777_ == 0)
{
lean_ctor_set_tag(v___x_4776_, 0);
lean_ctor_set(v___x_4776_, 0, v___x_4797_);
v___x_4799_ = v___x_4776_;
goto v_reusejp_4798_;
}
else
{
lean_object* v_reuseFailAlloc_4801_; 
v_reuseFailAlloc_4801_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4801_, 0, v___x_4797_);
v___x_4799_ = v_reuseFailAlloc_4801_;
goto v_reusejp_4798_;
}
v_reusejp_4798_:
{
uint8_t v_tag_4800_; 
v_tag_4800_ = 0;
struct lean_results_1 _res = {v___x_4799_, v_tag_4800_};
return _res;
}
}
else
{
lean_object* v___x_4802_; uint8_t v_tag_4803_; 
lean_dec(v_value_4779_);
lean_dec(v_n_4778_);
lean_del_object(v___x_4776_);
v___x_4802_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_4803_ = 0;
struct lean_results_1 _res = {v___x_4802_, v_tag_4803_};
return _res;
}
}
else
{
lean_dec(v_value_4779_);
lean_dec(v_n_4778_);
lean_del_object(v___x_4776_);
goto v___jp_4762_;
}
}
}
else
{
lean_dec(v___y_4772_);
goto v___jp_4762_;
}
}
else
{
uint8_t v_tag_4805_; 
v_tag_4805_ = 1;
struct lean_results_1 _res = {v___y_4772_, v_tag_4805_};
return _res;
}
}
v___jp_4762_:
{
lean_object* v___x_4763_; uint8_t v_tag_4764_; 
v___x_4763_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOp___redArg___closed__0));
v_tag_4764_ = 0;
struct lean_results_1 _res = {v___x_4763_, v_tag_4764_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Fin_reducePred___redArg___boxed(lean_object* v_e_4806_, lean_object* v_a_4807_, lean_object* v_a_4808_, lean_object* v_a_4809_, lean_object* v_a_4810_, lean_object* v_a_4811_){
_start:
{
lean_object* v_res_4812_; 
{
struct lean_results_1 _res = l_Fin_reducePred___redArg(v_e_4806_, v_a_4807_, v_a_4808_, v_a_4809_, v_a_4810_);
v_res_4812_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4812_, 0, _res.v0);
}
lean_dec(v_a_4810_);
lean_dec_ref(v_a_4809_);
lean_dec(v_a_4808_);
lean_dec_ref(v_a_4807_);
lean_dec_ref(v_e_4806_);
return v_res_4812_;
}
}
LEAN_EXPORT struct lean_results_1 l_Fin_reducePred(lean_object* v_e_4813_, lean_object* v_a_4814_, lean_object* v_a_4815_, lean_object* v_a_4816_, lean_object* v_a_4817_, lean_object* v_a_4818_, lean_object* v_a_4819_, lean_object* v_a_4820_){
_start:
{
return l_Fin_reducePred___redArg(v_e_4813_, v_a_4817_, v_a_4818_, v_a_4819_, v_a_4820_);
}
}
LEAN_EXPORT lean_object* l_Fin_reducePred___boxed(lean_object* v_e_4824_, lean_object* v_a_4825_, lean_object* v_a_4826_, lean_object* v_a_4827_, lean_object* v_a_4828_, lean_object* v_a_4829_, lean_object* v_a_4830_, lean_object* v_a_4831_, lean_object* v_a_4832_){
_start:
{
lean_object* v_res_4833_; 
{
struct lean_results_1 _res = l_Fin_reducePred(v_e_4824_, v_a_4825_, v_a_4826_, v_a_4827_, v_a_4828_, v_a_4829_, v_a_4830_, v_a_4831_);
v_res_4833_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4833_, 0, _res.v0);
}
lean_dec(v_a_4831_);
lean_dec_ref(v_a_4830_);
lean_dec(v_a_4829_);
lean_dec_ref(v_a_4828_);
lean_dec(v_a_4827_);
lean_dec_ref(v_a_4826_);
lean_dec(v_a_4825_);
lean_dec_ref(v_e_4824_);
return v_res_4833_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePred_declare__196_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4084980396____hygCtx___hyg_21_(){
_start:
{
lean_object* v___x_4850_; lean_object* v___x_4851_; lean_object* v___x_4852_; 
v___x_4850_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePred_declare__196___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4084980396____hygCtx___hyg_21_));
v___x_4851_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePred_declare__196___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4084980396____hygCtx___hyg_21_));
v___x_4852_ = lean_alloc_closure((void*)(l_Fin_reducePred___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinDSimproc(v___x_4850_, v___x_4851_, v___x_4852_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePred_declare__196_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4084980396____hygCtx___hyg_21____boxed(lean_object* v_a_4855_){
_start:
{
lean_object* v_res_4856_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePred_declare__196_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4084980396____hygCtx___hyg_21_();
v_res_4856_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4856_, 0, _res.v0);
}
return v_res_4856_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reducePred___regBuiltin_Fin_reducePred_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4084980396____hygCtx___hyg_23_(void){
_start:
{
lean_object* v___x_4857_; lean_object* v___x_4858_; 
v___x_4857_ = lean_alloc_closure((void*)(l_Fin_reducePred___boxed), 9, 0);
v___x_4858_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4858_, 0, v___x_4857_);
return v___x_4858_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reducePred___regBuiltin_Fin_reducePred_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4084980396____hygCtx___hyg_23_(){
_start:
{
lean_object* v___x_4860_; uint8_t v___x_4861_; lean_object* v___x_4862_; 
v___x_4860_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePred_declare__196___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4084980396____hygCtx___hyg_21_));
v___x_4861_ = 1;
v___x_4862_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reducePred___regBuiltin_Fin_reducePred_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4084980396____hygCtx___hyg_23_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reducePred___regBuiltin_Fin_reducePred_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4084980396____hygCtx___hyg_23__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reducePred___regBuiltin_Fin_reducePred_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4084980396____hygCtx___hyg_23_);
return l_Lean_Meta_Simp_addSimprocBuiltinAttr(v___x_4860_, v___x_4861_, v___x_4862_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reducePred___regBuiltin_Fin_reducePred_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4084980396____hygCtx___hyg_23____boxed(lean_object* v_a_4865_){
_start:
{
lean_object* v_res_4866_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reducePred___regBuiltin_Fin_reducePred_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4084980396____hygCtx___hyg_23_();
v_res_4866_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4866_, 0, _res.v0);
}
return v_res_4866_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reducePred___regBuiltin_Fin_reducePred_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4084980396____hygCtx___hyg_25_(){
_start:
{
lean_object* v___x_4868_; uint8_t v___x_4869_; lean_object* v___x_4870_; 
v___x_4868_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePred_declare__196___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4084980396____hygCtx___hyg_21_));
v___x_4869_ = 1;
v___x_4870_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reducePred___regBuiltin_Fin_reducePred_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4084980396____hygCtx___hyg_23_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reducePred___regBuiltin_Fin_reducePred_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4084980396____hygCtx___hyg_23__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reducePred___regBuiltin_Fin_reducePred_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4084980396____hygCtx___hyg_23_);
return l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(v___x_4868_, v___x_4869_, v___x_4870_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reducePred___regBuiltin_Fin_reducePred_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4084980396____hygCtx___hyg_25____boxed(lean_object* v_a_4873_){
_start:
{
lean_object* v_res_4874_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reducePred___regBuiltin_Fin_reducePred_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4084980396____hygCtx___hyg_25_();
v_res_4874_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4874_, 0, _res.v0);
}
return v_res_4874_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Nat(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
lean_object* runtime_initialize_Lean_Util_SafeExponentiation(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Nat(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_SafeExponentiation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSucc_declare__36_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_791383148____hygCtx___hyg_20____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSucc___regBuiltin_Fin_reduceSucc_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_791383148____hygCtx___hyg_22____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSucc___regBuiltin_Fin_reduceSucc_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_791383148____hygCtx___hyg_24____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceRev_declare__41_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1908203373____hygCtx___hyg_20____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceRev___regBuiltin_Fin_reduceRev_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1908203373____hygCtx___hyg_22____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceRev___regBuiltin_Fin_reduceRev_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1908203373____hygCtx___hyg_24____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLast_declare__46_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2283357283____hygCtx___hyg_20____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLast___regBuiltin_Fin_reduceLast_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2283357283____hygCtx___hyg_22____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLast___regBuiltin_Fin_reduceLast_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2283357283____hygCtx___hyg_24____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAdd_declare__51_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_27____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAdd___regBuiltin_Fin_reduceAdd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_29____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAdd___regBuiltin_Fin_reduceAdd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2030378594____hygCtx___hyg_31____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMul_declare__56_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3294261355____hygCtx___hyg_27____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceMul___regBuiltin_Fin_reduceMul_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3294261355____hygCtx___hyg_29____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceMul___regBuiltin_Fin_reduceMul_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3294261355____hygCtx___hyg_31____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSub_declare__61_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3249477966____hygCtx___hyg_27____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSub___regBuiltin_Fin_reduceSub_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3249477966____hygCtx___hyg_29____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSub___regBuiltin_Fin_reduceSub_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3249477966____hygCtx___hyg_31____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceDiv_declare__66_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3177220161____hygCtx___hyg_27____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceDiv___regBuiltin_Fin_reduceDiv_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3177220161____hygCtx___hyg_29____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceDiv___regBuiltin_Fin_reduceDiv_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3177220161____hygCtx___hyg_31____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceMod_declare__71_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1376000905____hygCtx___hyg_27____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceMod___regBuiltin_Fin_reduceMod_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1376000905____hygCtx___hyg_29____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceMod___regBuiltin_Fin_reduceMod_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1376000905____hygCtx___hyg_31____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePow_declare__76_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_111440985____hygCtx___hyg_27____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reducePow___regBuiltin_Fin_reducePow_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_111440985____hygCtx___hyg_29____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reducePow___regBuiltin_Fin_reducePow_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_111440985____hygCtx___hyg_31____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAnd_declare__81_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_466245808____hygCtx___hyg_27____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAnd___regBuiltin_Fin_reduceAnd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_466245808____hygCtx___hyg_29____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAnd___regBuiltin_Fin_reduceAnd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_466245808____hygCtx___hyg_31____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOr_declare__86_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1854448451____hygCtx___hyg_27____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOr___regBuiltin_Fin_reduceOr_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1854448451____hygCtx___hyg_29____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOr___regBuiltin_Fin_reduceOr_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1854448451____hygCtx___hyg_31____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceXor_declare__91_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2860328996____hygCtx___hyg_27____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceXor___regBuiltin_Fin_reduceXor_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2860328996____hygCtx___hyg_29____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceXor___regBuiltin_Fin_reduceXor_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2860328996____hygCtx___hyg_31____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftLeft_declare__96_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_750898588____hygCtx___hyg_27____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceShiftLeft___regBuiltin_Fin_reduceShiftLeft_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_750898588____hygCtx___hyg_29____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceShiftLeft___regBuiltin_Fin_reduceShiftLeft_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_750898588____hygCtx___hyg_31____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceShiftRight_declare__101_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4137178727____hygCtx___hyg_27____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceShiftRight___regBuiltin_Fin_reduceShiftRight_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4137178727____hygCtx___hyg_29____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceShiftRight___regBuiltin_Fin_reduceShiftRight_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4137178727____hygCtx___hyg_31____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLT_declare__106_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_28____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLT___regBuiltin_Fin_reduceLT_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_30____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLT___regBuiltin_Fin_reduceLT_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_183701247____hygCtx___hyg_32____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceLE_declare__111_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_28____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLE___regBuiltin_Fin_reduceLE_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_30____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceLE___regBuiltin_Fin_reduceLE_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4077095358____hygCtx___hyg_32____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceGT_declare__116_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3563392524____hygCtx___hyg_28____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceGT___regBuiltin_Fin_reduceGT_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3563392524____hygCtx___hyg_30____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceGT___regBuiltin_Fin_reduceGT_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3563392524____hygCtx___hyg_32____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceGE_declare__121_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_915650657____hygCtx___hyg_28____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceGE___regBuiltin_Fin_reduceGE_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_915650657____hygCtx___hyg_30____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceGE___regBuiltin_Fin_reduceGE_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_915650657____hygCtx___hyg_32____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceEq_declare__126_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_28____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceEq___regBuiltin_Fin_reduceEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_30____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceEq___regBuiltin_Fin_reduceEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3625872295____hygCtx___hyg_32____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNe_declare__131_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_28____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNe___regBuiltin_Fin_reduceNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_30____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNe___regBuiltin_Fin_reduceNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_989699173____hygCtx___hyg_32____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBEq_declare__136_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1529655650____hygCtx___hyg_28____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBEq___regBuiltin_Fin_reduceBEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1529655650____hygCtx___hyg_30____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBEq___regBuiltin_Fin_reduceBEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1529655650____hygCtx___hyg_32____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceBNe_declare__141_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1962683155____hygCtx___hyg_28____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBNe___regBuiltin_Fin_reduceBNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1962683155____hygCtx___hyg_30____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceBNe___regBuiltin_Fin_reduceBNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1962683155____hygCtx___hyg_32____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_isValue_declare__146_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2142250532____hygCtx___hyg_24____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_isValue___regBuiltin_Fin_isValue_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2142250532____hygCtx___hyg_26____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_isValue___regBuiltin_Fin_isValue_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2142250532____hygCtx___hyg_28____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceFinMk_declare__151_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_949825538____hygCtx___hyg_21____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceFinMk___regBuiltin_Fin_reduceFinMk_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_949825538____hygCtx___hyg_23____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceFinMk___regBuiltin_Fin_reduceFinMk_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_949825538____hygCtx___hyg_25____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceOfNat_declare__156_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2648448030____hygCtx___hyg_21____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOfNat___regBuiltin_Fin_reduceOfNat_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2648448030____hygCtx___hyg_23____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceOfNat___regBuiltin_Fin_reduceOfNat_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2648448030____hygCtx___hyg_25____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastSucc_declare__161_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_51717081____hygCtx___hyg_20____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastSucc___regBuiltin_Fin_reduceCastSucc_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_51717081____hygCtx___hyg_22____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastSucc___regBuiltin_Fin_reduceCastSucc_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_51717081____hygCtx___hyg_24____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastAdd_declare__166_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2707181694____hygCtx___hyg_21____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastAdd___regBuiltin_Fin_reduceCastAdd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2707181694____hygCtx___hyg_23____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastAdd___regBuiltin_Fin_reduceCastAdd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2707181694____hygCtx___hyg_25____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceAddNat_declare__171_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3460124049____hygCtx___hyg_21____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAddNat___regBuiltin_Fin_reduceAddNat_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3460124049____hygCtx___hyg_23____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceAddNat___regBuiltin_Fin_reduceAddNat_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3460124049____hygCtx___hyg_25____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceNatAdd_declare__176_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1282248690____hygCtx___hyg_21____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNatAdd___regBuiltin_Fin_reduceNatAdd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1282248690____hygCtx___hyg_23____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceNatAdd___regBuiltin_Fin_reduceNatAdd_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_1282248690____hygCtx___hyg_25____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLT_declare__181_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3019290488____hygCtx___hyg_21____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastLT___regBuiltin_Fin_reduceCastLT_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3019290488____hygCtx___hyg_23____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastLT___regBuiltin_Fin_reduceCastLT_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_3019290488____hygCtx___hyg_25____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceCastLE_declare__186_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4222132389____hygCtx___hyg_21____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastLE___regBuiltin_Fin_reduceCastLE_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4222132389____hygCtx___hyg_23____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceCastLE___regBuiltin_Fin_reduceCastLE_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4222132389____hygCtx___hyg_25____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reduceSubNat_declare__191_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2103365366____hygCtx___hyg_22____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSubNat___regBuiltin_Fin_reduceSubNat_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2103365366____hygCtx___hyg_24____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reduceSubNat___regBuiltin_Fin_reduceSubNat_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_2103365366____hygCtx___hyg_26____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0____regBuiltin_Fin_reducePred_declare__196_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4084980396____hygCtx___hyg_21____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reducePred___regBuiltin_Fin_reducePred_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4084980396____hygCtx___hyg_23____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_0__Fin_reducePred___regBuiltin_Fin_reducePred_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin_4084980396____hygCtx___hyg_25____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Nat(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
lean_object* initialize_Lean_Util_SafeExponentiation(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Nat(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Util_SafeExponentiation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Fin(builtin);
}
#ifdef __cplusplus
}
#endif
