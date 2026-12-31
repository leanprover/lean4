// Lean compiler output
// Module: Lean.Meta.Sym.Arith.EvalNum
// Imports: public import Lean.Meta.Sym.Arith.Types import Lean.Meta.Sym.LitValues import Lean.Meta.IntInstTesters import Lean.Meta.NatInstTesters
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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstHAddNat___redArg(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstHMulNat___redArg(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstHSubNat___redArg(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstHDivNat___redArg(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstHModNat___redArg(lean_object*, lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstHPowNat___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Arith_getExpThreshold___redArg(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getConfig___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_reportIssue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_pow(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_getNatValue_x3f(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_nat_to_int(lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstHAddInt___redArg(lean_object*, lean_object*);
lean_object* lean_int_add(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstHSubInt___redArg(lean_object*, lean_object*);
lean_object* lean_int_sub(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstHMulInt___redArg(lean_object*, lean_object*);
lean_object* lean_int_mul(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstHDivInt___redArg(lean_object*, lean_object*);
lean_object* lean_int_ediv(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstHModInt___redArg(lean_object*, lean_object*);
lean_object* lean_int_emod(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstHPowInt___redArg(lean_object*, lean_object*);
lean_object* l_Int_pow(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstNegInt___redArg(lean_object*, lean_object*);
lean_object* lean_int_neg(lean_object*);
lean_object* l_Lean_Meta_Sym_getIntValue_x3f(lean_object*);
lean_object* l_Int_toNat(lean_object*);
lean_object* lean_nat_abs(lean_object*);
static const lean_ctor_object l_Lean_Meta_Sym_Arith_checkExp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Sym_Arith_checkExp___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_checkExp___closed__0_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_checkExp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "exponent "};
static const lean_object* l_Lean_Meta_Sym_Arith_checkExp___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Arith_checkExp___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Sym_Arith_checkExp___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Arith_checkExp___closed__2;
static const lean_string_object l_Lean_Meta_Sym_Arith_checkExp___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 48, .m_capacity = 48, .m_length = 47, .m_data = " exceeds threshold for exponentiation `(exp := "};
static const lean_object* l_Lean_Meta_Sym_Arith_checkExp___closed__3 = (const lean_object*)&l_Lean_Meta_Sym_Arith_checkExp___closed__3_value;
static lean_once_cell_t l_Lean_Meta_Sym_Arith_checkExp___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Arith_checkExp___closed__4;
static const lean_string_object l_Lean_Meta_Sym_Arith_checkExp___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ")`"};
static const lean_object* l_Lean_Meta_Sym_Arith_checkExp___closed__5 = (const lean_object*)&l_Lean_Meta_Sym_Arith_checkExp___closed__5_value;
static lean_once_cell_t l_Lean_Meta_Sym_Arith_checkExp___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Arith_checkExp___closed__6;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_checkExp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_checkExp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "zero"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__1_value),LEAN_SCALAR_PTR_LITERAL(51, 81, 163, 94, 71, 156, 90, 186)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Int"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__3 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "natAbs"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__4 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__3_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__4_value),LEAN_SCALAR_PTR_LITERAL(255, 186, 174, 182, 213, 167, 94, 168)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__5 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__5_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "toNat"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__6 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__3_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__7_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__6_value),LEAN_SCALAR_PTR_LITERAL(147, 74, 209, 32, 95, 50, 220, 192)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__7 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__7_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "succ"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__8 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__8_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__9_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__8_value),LEAN_SCALAR_PTR_LITERAL(93, 165, 73, 246, 125, 40, 156, 223)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__9 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__9_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "OfNat"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__10 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__10_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ofNat"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__11 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__11_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__10_value),LEAN_SCALAR_PTR_LITERAL(135, 241, 166, 108, 243, 216, 193, 244)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__12_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__11_value),LEAN_SCALAR_PTR_LITERAL(2, 108, 58, 34, 100, 49, 50, 216)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__12 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__12_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HPow"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__13 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__13_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hPow"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__14 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__14_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__15_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__13_value),LEAN_SCALAR_PTR_LITERAL(155, 188, 136, 200, 106, 253, 76, 178)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__15_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__14_value),LEAN_SCALAR_PTR_LITERAL(32, 63, 208, 57, 56, 184, 164, 144)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__15 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__15_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HMod"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__16 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__16_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hMod"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__17 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__17_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__18_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__16_value),LEAN_SCALAR_PTR_LITERAL(93, 4, 3, 35, 188, 254, 191, 190)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__18_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__17_value),LEAN_SCALAR_PTR_LITERAL(120, 199, 142, 238, 9, 44, 94, 134)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__18 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__18_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HDiv"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__19 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__19_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hDiv"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__20 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__20_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__21_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__19_value),LEAN_SCALAR_PTR_LITERAL(74, 223, 78, 88, 255, 236, 144, 164)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__21_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__20_value),LEAN_SCALAR_PTR_LITERAL(26, 183, 188, 240, 156, 118, 170, 84)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__21 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__21_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HSub"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__22 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__22_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hSub"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__23 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__23_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__24_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__22_value),LEAN_SCALAR_PTR_LITERAL(121, 130, 45, 212, 110, 237, 236, 233)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__24_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__23_value),LEAN_SCALAR_PTR_LITERAL(231, 253, 204, 163, 168, 77, 27, 58)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__24 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__24_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HMul"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__25 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__25_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hMul"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__26 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__26_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__27_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__25_value),LEAN_SCALAR_PTR_LITERAL(254, 113, 255, 140, 142, 9, 169, 40)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__27_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__26_value),LEAN_SCALAR_PTR_LITERAL(248, 227, 200, 215, 229, 255, 92, 22)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__27 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__27_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HAdd"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__28 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__28_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hAdd"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__29 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__29_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__30_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__28_value),LEAN_SCALAR_PTR_LITERAL(221, 239, 47, 196, 170, 166, 59, 144)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__30_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__29_value),LEAN_SCALAR_PTR_LITERAL(134, 172, 115, 219, 189, 252, 56, 148)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__30 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__30_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__31 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__31_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "instNatCastInt"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(116, 224, 75, 57, 255, 108, 159, 197)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "cast"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___closed__2_value),LEAN_SCALAR_PTR_LITERAL(19, 237, 167, 212, 100, 179, 19, 112)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___closed__3 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "natCast"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___closed__5 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___closed__5_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "NatCast"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___closed__4 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___closed__4_value),LEAN_SCALAR_PTR_LITERAL(65, 128, 63, 191, 243, 154, 52, 80)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___closed__5_value),LEAN_SCALAR_PTR_LITERAL(47, 224, 192, 179, 253, 143, 7, 98)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___closed__6 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___closed__6_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "neg"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___closed__8 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___closed__8_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Neg"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___closed__7 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___closed__7_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___closed__7_value),LEAN_SCALAR_PTR_LITERAL(94, 4, 109, 108, 64, 81, 153, 133)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___closed__9_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___closed__8_value),LEAN_SCALAR_PTR_LITERAL(105, 26, 70, 221, 245, 238, 127, 238)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___closed__9 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___closed__9_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore_spec__1(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_evalNat_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_evalNat_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_evalInt_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_evalInt_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_isOffset_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_getOffset(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_getOffset___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_isOffset_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_Lean_Meta_Sym_Arith_checkExp___closed__2(void){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; 
v___x_4_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_checkExp___closed__1));
v___x_5_ = l_Lean_stringToMessageData(v___x_4_);
return v___x_5_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_checkExp___closed__4(void){
_start:
{
lean_object* v___x_7_; lean_object* v___x_8_; 
v___x_7_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_checkExp___closed__3));
v___x_8_ = l_Lean_stringToMessageData(v___x_7_);
return v___x_8_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_checkExp___closed__6(void){
_start:
{
lean_object* v___x_10_; lean_object* v___x_11_; 
v___x_10_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_checkExp___closed__5));
v___x_11_ = l_Lean_stringToMessageData(v___x_10_);
return v___x_11_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_checkExp(lean_object* v_k_12_, lean_object* v_a_13_, lean_object* v_a_14_, lean_object* v_a_15_, lean_object* v_a_16_, lean_object* v_a_17_, lean_object* v_a_18_){
_start:
{
lean_object* v___y_23_; uint8_t v___y_24_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getExpThreshold___redArg(v_a_14_, v_a_17_);
v___y_23_ = _res.v0;
v___y_24_ = _res.v1;
}
if (v___y_24_ == 0)
{
uint8_t v___x_25_; 
v___x_25_ = lean_nat_dec_lt(v___y_23_, v_k_12_);
if (v___x_25_ == 0)
{
lean_object* v___x_26_; uint8_t v_tag_27_; 
lean_dec(v___y_23_);
v___x_26_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_checkExp___closed__0));
v_tag_27_ = 0;
struct lean_results_1 _res = {v___x_26_, v_tag_27_};
return _res;
}
else
{
lean_object* v___x_28_; lean_object* v___x_29_; lean_object* v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; lean_object* v___y_41_; uint8_t v___y_42_; 
v___x_28_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_checkExp___closed__2, &l_Lean_Meta_Sym_Arith_checkExp___closed__2_once, _init_l_Lean_Meta_Sym_Arith_checkExp___closed__2);
v___x_29_ = l_Nat_reprFast(v_k_12_);
v___x_30_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_30_, 0, v___x_29_);
v___x_31_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_31_, 0, v___x_30_);
v___x_32_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_32_, 0, v___x_28_);
lean_ctor_set(v___x_32_, 1, v___x_31_);
v___x_33_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_checkExp___closed__4, &l_Lean_Meta_Sym_Arith_checkExp___closed__4_once, _init_l_Lean_Meta_Sym_Arith_checkExp___closed__4);
v___x_34_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_34_, 0, v___x_32_);
lean_ctor_set(v___x_34_, 1, v___x_33_);
v___x_35_ = l_Nat_reprFast(v___y_23_);
lean_dec(v___y_23_);
v___x_36_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_36_, 0, v___x_35_);
v___x_37_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_37_, 0, v___x_36_);
v___x_38_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_38_, 0, v___x_34_);
lean_ctor_set(v___x_38_, 1, v___x_37_);
v___x_39_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_checkExp___closed__6, &l_Lean_Meta_Sym_Arith_checkExp___closed__6_once, _init_l_Lean_Meta_Sym_Arith_checkExp___closed__6);
v___x_40_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_40_, 0, v___x_38_);
lean_ctor_set(v___x_40_, 1, v___x_39_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getConfig___redArg(v_a_13_);
v___y_41_ = _res.v0;
v___y_42_ = _res.v1;
}
if (v___y_42_ == 0)
{
uint8_t v_verbose_43_; 
v_verbose_43_ = lean_ctor_get_uint8(v___y_41_, 0);
lean_dec(v___y_41_);
if (v_verbose_43_ == 0)
{
lean_dec_ref_known(v___x_40_, 2);
goto v___jp_20_;
}
else
{
lean_object* v___y_44_; uint8_t v___y_45_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reportIssue(v___x_40_, v_a_13_, v_a_14_, v_a_15_, v_a_16_, v_a_17_, v_a_18_);
v___y_44_ = _res.v0;
v___y_45_ = _res.v1;
}
if (v___y_45_ == 0)
{
lean_dec(v___y_44_);
goto v___jp_20_;
}
else
{
uint8_t v_tag_46_; 
v_tag_46_ = 1;
struct lean_results_1 _res = {v___y_44_, v_tag_46_};
return _res;
}
}
}
else
{
uint8_t v_tag_47_; 
lean_dec_ref_known(v___x_40_, 2);
v_tag_47_ = 1;
struct lean_results_1 _res = {v___y_41_, v_tag_47_};
return _res;
}
}
}
else
{
uint8_t v_tag_48_; 
v_tag_48_ = 1;
struct lean_results_1 _res = {v___y_23_, v_tag_48_};
return _res;
}
v___jp_20_:
{
lean_object* v___x_21_; uint8_t v_tag_22_; 
v___x_21_ = lean_box(0);
v_tag_22_ = 0;
struct lean_results_1 _res = {v___x_21_, v_tag_22_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_checkExp___boxed(lean_object* v_k_49_, lean_object* v_a_50_, lean_object* v_a_51_, lean_object* v_a_52_, lean_object* v_a_53_, lean_object* v_a_54_, lean_object* v_a_55_, lean_object* v_a_56_){
_start:
{
lean_object* v_res_57_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_checkExp(v_k_49_, v_a_50_, v_a_51_, v_a_52_, v_a_53_, v_a_54_, v_a_55_);
v_res_57_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_57_, 0, _res.v0);
}
lean_dec(v_a_55_);
lean_dec_ref(v_a_54_);
lean_dec(v_a_53_);
lean_dec_ref(v_a_52_);
lean_dec(v_a_51_);
lean_dec_ref(v_a_50_);
lean_dec(v_k_49_);
return v_res_57_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore(lean_object* v_e_130_, lean_object* v_a_131_, lean_object* v_a_132_, lean_object* v_a_133_, lean_object* v_a_134_, lean_object* v_a_135_, lean_object* v_a_136_){
_start:
{
lean_object* v_i_142_; lean_object* v_a_143_; lean_object* v___y_144_; lean_object* v___y_145_; lean_object* v___y_146_; lean_object* v___y_147_; lean_object* v___y_148_; lean_object* v___y_149_; lean_object* v___y_173_; uint8_t v___y_174_; 
lean_inc_ref(v_e_130_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_130_, v_a_134_);
v___y_173_ = _res.v0;
v___y_174_ = _res.v1;
}
if (v___y_174_ == 0)
{
lean_object* v___x_175_; uint8_t v___x_176_; 
v___x_175_ = l_Lean_Expr_cleanupAnnotations(v___y_173_);
lean_dec(v___y_173_);
v___x_176_ = l_Lean_Expr_isApp(v___x_175_);
if (v___x_176_ == 0)
{
lean_dec_ref(v___x_175_);
lean_dec_ref(v_e_130_);
goto v___jp_138_;
}
else
{
lean_object* v___x_177_; uint8_t v___x_178_; 
v___x_177_ = l_Lean_Expr_appFnCleanup___redArg(v___x_175_);
v___x_178_ = l_Lean_Expr_isApp(v___x_177_);
if (v___x_178_ == 0)
{
lean_dec_ref(v___x_177_);
lean_dec_ref(v___x_175_);
lean_dec_ref(v_e_130_);
goto v___jp_138_;
}
else
{
lean_object* v___x_179_; uint8_t v___x_180_; 
v___x_179_ = l_Lean_Expr_appFnCleanup___redArg(v___x_177_);
v___x_180_ = l_Lean_Expr_isApp(v___x_179_);
if (v___x_180_ == 0)
{
lean_dec_ref(v___x_179_);
lean_dec_ref(v___x_177_);
lean_dec_ref(v___x_175_);
lean_dec_ref(v_e_130_);
goto v___jp_138_;
}
else
{
lean_object* v_arg_181_; lean_object* v_arg_182_; lean_object* v___x_183_; lean_object* v___x_184_; uint8_t v___x_185_; 
v_arg_181_ = lean_ctor_get(v___x_175_, 1);
lean_inc_ref(v_arg_181_);
lean_dec_ref(v___x_175_);
v_arg_182_ = lean_ctor_get(v___x_177_, 1);
lean_inc_ref(v_arg_182_);
lean_dec_ref(v___x_177_);
v___x_183_ = l_Lean_Expr_appFnCleanup___redArg(v___x_179_);
v___x_184_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___closed__3));
v___x_185_ = l_Lean_Expr_isConstOf(v___x_183_, v___x_184_);
if (v___x_185_ == 0)
{
lean_object* v___x_186_; uint8_t v___x_187_; 
v___x_186_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___closed__6));
v___x_187_ = l_Lean_Expr_isConstOf(v___x_183_, v___x_186_);
if (v___x_187_ == 0)
{
lean_object* v___x_188_; uint8_t v___x_189_; 
v___x_188_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__12));
v___x_189_ = l_Lean_Expr_isConstOf(v___x_183_, v___x_188_);
if (v___x_189_ == 0)
{
lean_object* v___x_190_; uint8_t v___x_191_; 
lean_dec_ref(v_e_130_);
v___x_190_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___closed__9));
v___x_191_ = l_Lean_Expr_isConstOf(v___x_183_, v___x_190_);
if (v___x_191_ == 0)
{
uint8_t v___x_192_; 
v___x_192_ = l_Lean_Expr_isApp(v___x_183_);
if (v___x_192_ == 0)
{
lean_dec_ref(v___x_183_);
lean_dec_ref(v_arg_182_);
lean_dec_ref(v_arg_181_);
lean_dec_ref(v___x_179_);
goto v___jp_138_;
}
else
{
lean_object* v___x_193_; uint8_t v___x_194_; 
v___x_193_ = l_Lean_Expr_appFnCleanup___redArg(v___x_183_);
lean_dec_ref(v___x_183_);
v___x_194_ = l_Lean_Expr_isApp(v___x_193_);
if (v___x_194_ == 0)
{
lean_dec_ref(v___x_193_);
lean_dec_ref(v_arg_182_);
lean_dec_ref(v_arg_181_);
lean_dec_ref(v___x_179_);
goto v___jp_138_;
}
else
{
lean_object* v___x_195_; uint8_t v___x_196_; 
v___x_195_ = l_Lean_Expr_appFnCleanup___redArg(v___x_193_);
lean_dec_ref(v___x_193_);
v___x_196_ = l_Lean_Expr_isApp(v___x_195_);
if (v___x_196_ == 0)
{
lean_dec_ref(v___x_195_);
lean_dec_ref(v_arg_182_);
lean_dec_ref(v_arg_181_);
lean_dec_ref(v___x_179_);
goto v___jp_138_;
}
else
{
lean_object* v_arg_197_; lean_object* v___x_198_; lean_object* v___x_199_; uint8_t v___x_200_; 
v_arg_197_ = lean_ctor_get(v___x_179_, 1);
lean_inc_ref(v_arg_197_);
lean_dec_ref(v___x_179_);
v___x_198_ = l_Lean_Expr_appFnCleanup___redArg(v___x_195_);
lean_dec_ref(v___x_195_);
v___x_199_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__15));
v___x_200_ = l_Lean_Expr_isConstOf(v___x_198_, v___x_199_);
if (v___x_200_ == 0)
{
lean_object* v___x_201_; uint8_t v___x_202_; 
v___x_201_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__18));
v___x_202_ = l_Lean_Expr_isConstOf(v___x_198_, v___x_201_);
if (v___x_202_ == 0)
{
lean_object* v___x_203_; uint8_t v___x_204_; 
v___x_203_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__21));
v___x_204_ = l_Lean_Expr_isConstOf(v___x_198_, v___x_203_);
if (v___x_204_ == 0)
{
lean_object* v___x_205_; uint8_t v___x_206_; 
v___x_205_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__27));
v___x_206_ = l_Lean_Expr_isConstOf(v___x_198_, v___x_205_);
if (v___x_206_ == 0)
{
lean_object* v___x_207_; uint8_t v___x_208_; 
v___x_207_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__24));
v___x_208_ = l_Lean_Expr_isConstOf(v___x_198_, v___x_207_);
if (v___x_208_ == 0)
{
lean_object* v___x_209_; uint8_t v___x_210_; 
v___x_209_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__30));
v___x_210_ = l_Lean_Expr_isConstOf(v___x_198_, v___x_209_);
lean_dec_ref(v___x_198_);
if (v___x_210_ == 0)
{
lean_dec_ref(v_arg_197_);
lean_dec_ref(v_arg_182_);
lean_dec_ref(v_arg_181_);
goto v___jp_138_;
}
else
{
lean_object* v___y_211_; uint8_t v___y_212_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHAddInt___redArg(v_arg_197_, v_a_134_);
v___y_211_ = _res.v0;
v___y_212_ = _res.v1;
}
if (v___y_212_ == 0)
{
uint8_t v___x_213_; 
v___x_213_ = lean_unbox(v___y_211_);
lean_dec(v___y_211_);
if (v___x_213_ == 0)
{
lean_object* v___x_214_; uint8_t v_tag_215_; 
lean_dec_ref(v_arg_182_);
lean_dec_ref(v_arg_181_);
v___x_214_ = lean_box(0);
v_tag_215_ = 0;
struct lean_results_1 _res = {v___x_214_, v_tag_215_};
return _res;
}
else
{
lean_object* v___y_216_; uint8_t v___y_217_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore(v_arg_182_, v_a_131_, v_a_132_, v_a_133_, v_a_134_, v_a_135_, v_a_136_);
v___y_216_ = _res.v0;
v___y_217_ = _res.v1;
}
if (v___y_217_ == 0)
{
if (!lean_is_scalar(v___y_216_))
{
lean_object* v_val_218_; lean_object* v___y_219_; uint8_t v___y_220_; 
v_val_218_ = lean_ctor_get(v___y_216_, 0);
lean_inc(v_val_218_);
lean_dec_ref_known(v___y_216_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore(v_arg_181_, v_a_131_, v_a_132_, v_a_133_, v_a_134_, v_a_135_, v_a_136_);
v___y_219_ = _res.v0;
v___y_220_ = _res.v1;
}
if (v___y_220_ == 0)
{
if (!lean_is_scalar(v___y_219_))
{
lean_object* v_val_221_; lean_object* v___x_223_; uint8_t v_isShared_224_; uint8_t v_isSharedCheck_230_; 
v_val_221_ = lean_ctor_get(v___y_219_, 0);
v_isSharedCheck_230_ = !lean_is_exclusive(v___y_219_);
if (v_isSharedCheck_230_ == 0)
{
v___x_223_ = v___y_219_;
v_isShared_224_ = v_isSharedCheck_230_;
goto v_resetjp_222_;
}
else
{
lean_inc(v_val_221_);
lean_dec(v___y_219_);
v___x_223_ = lean_box(0);
v_isShared_224_ = v_isSharedCheck_230_;
goto v_resetjp_222_;
}
v_resetjp_222_:
{
lean_object* v___x_225_; lean_object* v___x_227_; 
v___x_225_ = lean_int_add(v_val_218_, v_val_221_);
lean_dec(v_val_221_);
lean_dec(v_val_218_);
if (v_isShared_224_ == 0)
{
lean_ctor_set(v___x_223_, 0, v___x_225_);
v___x_227_ = v___x_223_;
goto v_reusejp_226_;
}
else
{
lean_object* v_reuseFailAlloc_229_; 
v_reuseFailAlloc_229_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_229_, 0, v___x_225_);
v___x_227_ = v_reuseFailAlloc_229_;
goto v_reusejp_226_;
}
v_reusejp_226_:
{
uint8_t v_tag_228_; 
v_tag_228_ = 0;
struct lean_results_1 _res = {v___x_227_, v_tag_228_};
return _res;
}
}
}
else
{
lean_dec(v_val_218_);
struct lean_results_1 _res = {v___y_219_, v___y_220_};
return _res;
}
}
else
{
lean_dec(v_val_218_);
struct lean_results_1 _res = {v___y_219_, v___y_220_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_181_);
struct lean_results_1 _res = {v___y_216_, v___y_217_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_181_);
struct lean_results_1 _res = {v___y_216_, v___y_217_};
return _res;
}
}
}
else
{
uint8_t v_tag_231_; 
lean_dec_ref(v_arg_182_);
lean_dec_ref(v_arg_181_);
v_tag_231_ = 1;
struct lean_results_1 _res = {v___y_211_, v_tag_231_};
return _res;
}
}
}
else
{
lean_object* v___y_232_; uint8_t v___y_233_; 
lean_dec_ref(v___x_198_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHSubInt___redArg(v_arg_197_, v_a_134_);
v___y_232_ = _res.v0;
v___y_233_ = _res.v1;
}
if (v___y_233_ == 0)
{
uint8_t v___x_234_; 
v___x_234_ = lean_unbox(v___y_232_);
lean_dec(v___y_232_);
if (v___x_234_ == 0)
{
lean_object* v___x_235_; uint8_t v_tag_236_; 
lean_dec_ref(v_arg_182_);
lean_dec_ref(v_arg_181_);
v___x_235_ = lean_box(0);
v_tag_236_ = 0;
struct lean_results_1 _res = {v___x_235_, v_tag_236_};
return _res;
}
else
{
lean_object* v___y_237_; uint8_t v___y_238_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore(v_arg_182_, v_a_131_, v_a_132_, v_a_133_, v_a_134_, v_a_135_, v_a_136_);
v___y_237_ = _res.v0;
v___y_238_ = _res.v1;
}
if (v___y_238_ == 0)
{
if (!lean_is_scalar(v___y_237_))
{
lean_object* v_val_239_; lean_object* v___y_240_; uint8_t v___y_241_; 
v_val_239_ = lean_ctor_get(v___y_237_, 0);
lean_inc(v_val_239_);
lean_dec_ref_known(v___y_237_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore(v_arg_181_, v_a_131_, v_a_132_, v_a_133_, v_a_134_, v_a_135_, v_a_136_);
v___y_240_ = _res.v0;
v___y_241_ = _res.v1;
}
if (v___y_241_ == 0)
{
if (!lean_is_scalar(v___y_240_))
{
lean_object* v_val_242_; lean_object* v___x_244_; uint8_t v_isShared_245_; uint8_t v_isSharedCheck_251_; 
v_val_242_ = lean_ctor_get(v___y_240_, 0);
v_isSharedCheck_251_ = !lean_is_exclusive(v___y_240_);
if (v_isSharedCheck_251_ == 0)
{
v___x_244_ = v___y_240_;
v_isShared_245_ = v_isSharedCheck_251_;
goto v_resetjp_243_;
}
else
{
lean_inc(v_val_242_);
lean_dec(v___y_240_);
v___x_244_ = lean_box(0);
v_isShared_245_ = v_isSharedCheck_251_;
goto v_resetjp_243_;
}
v_resetjp_243_:
{
lean_object* v___x_246_; lean_object* v___x_248_; 
v___x_246_ = lean_int_sub(v_val_239_, v_val_242_);
lean_dec(v_val_242_);
lean_dec(v_val_239_);
if (v_isShared_245_ == 0)
{
lean_ctor_set(v___x_244_, 0, v___x_246_);
v___x_248_ = v___x_244_;
goto v_reusejp_247_;
}
else
{
lean_object* v_reuseFailAlloc_250_; 
v_reuseFailAlloc_250_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_250_, 0, v___x_246_);
v___x_248_ = v_reuseFailAlloc_250_;
goto v_reusejp_247_;
}
v_reusejp_247_:
{
uint8_t v_tag_249_; 
v_tag_249_ = 0;
struct lean_results_1 _res = {v___x_248_, v_tag_249_};
return _res;
}
}
}
else
{
lean_dec(v_val_239_);
struct lean_results_1 _res = {v___y_240_, v___y_241_};
return _res;
}
}
else
{
lean_dec(v_val_239_);
struct lean_results_1 _res = {v___y_240_, v___y_241_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_181_);
struct lean_results_1 _res = {v___y_237_, v___y_238_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_181_);
struct lean_results_1 _res = {v___y_237_, v___y_238_};
return _res;
}
}
}
else
{
uint8_t v_tag_252_; 
lean_dec_ref(v_arg_182_);
lean_dec_ref(v_arg_181_);
v_tag_252_ = 1;
struct lean_results_1 _res = {v___y_232_, v_tag_252_};
return _res;
}
}
}
else
{
lean_object* v___y_253_; uint8_t v___y_254_; 
lean_dec_ref(v___x_198_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHMulInt___redArg(v_arg_197_, v_a_134_);
v___y_253_ = _res.v0;
v___y_254_ = _res.v1;
}
if (v___y_254_ == 0)
{
uint8_t v___x_255_; 
v___x_255_ = lean_unbox(v___y_253_);
lean_dec(v___y_253_);
if (v___x_255_ == 0)
{
lean_object* v___x_256_; uint8_t v_tag_257_; 
lean_dec_ref(v_arg_182_);
lean_dec_ref(v_arg_181_);
v___x_256_ = lean_box(0);
v_tag_257_ = 0;
struct lean_results_1 _res = {v___x_256_, v_tag_257_};
return _res;
}
else
{
lean_object* v___y_258_; uint8_t v___y_259_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore(v_arg_182_, v_a_131_, v_a_132_, v_a_133_, v_a_134_, v_a_135_, v_a_136_);
v___y_258_ = _res.v0;
v___y_259_ = _res.v1;
}
if (v___y_259_ == 0)
{
if (!lean_is_scalar(v___y_258_))
{
lean_object* v_val_260_; lean_object* v___y_261_; uint8_t v___y_262_; 
v_val_260_ = lean_ctor_get(v___y_258_, 0);
lean_inc(v_val_260_);
lean_dec_ref_known(v___y_258_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore(v_arg_181_, v_a_131_, v_a_132_, v_a_133_, v_a_134_, v_a_135_, v_a_136_);
v___y_261_ = _res.v0;
v___y_262_ = _res.v1;
}
if (v___y_262_ == 0)
{
if (!lean_is_scalar(v___y_261_))
{
lean_object* v_val_263_; lean_object* v___x_265_; uint8_t v_isShared_266_; uint8_t v_isSharedCheck_272_; 
v_val_263_ = lean_ctor_get(v___y_261_, 0);
v_isSharedCheck_272_ = !lean_is_exclusive(v___y_261_);
if (v_isSharedCheck_272_ == 0)
{
v___x_265_ = v___y_261_;
v_isShared_266_ = v_isSharedCheck_272_;
goto v_resetjp_264_;
}
else
{
lean_inc(v_val_263_);
lean_dec(v___y_261_);
v___x_265_ = lean_box(0);
v_isShared_266_ = v_isSharedCheck_272_;
goto v_resetjp_264_;
}
v_resetjp_264_:
{
lean_object* v___x_267_; lean_object* v___x_269_; 
v___x_267_ = lean_int_mul(v_val_260_, v_val_263_);
lean_dec(v_val_263_);
lean_dec(v_val_260_);
if (v_isShared_266_ == 0)
{
lean_ctor_set(v___x_265_, 0, v___x_267_);
v___x_269_ = v___x_265_;
goto v_reusejp_268_;
}
else
{
lean_object* v_reuseFailAlloc_271_; 
v_reuseFailAlloc_271_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_271_, 0, v___x_267_);
v___x_269_ = v_reuseFailAlloc_271_;
goto v_reusejp_268_;
}
v_reusejp_268_:
{
uint8_t v_tag_270_; 
v_tag_270_ = 0;
struct lean_results_1 _res = {v___x_269_, v_tag_270_};
return _res;
}
}
}
else
{
lean_dec(v_val_260_);
struct lean_results_1 _res = {v___y_261_, v___y_262_};
return _res;
}
}
else
{
lean_dec(v_val_260_);
struct lean_results_1 _res = {v___y_261_, v___y_262_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_181_);
struct lean_results_1 _res = {v___y_258_, v___y_259_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_181_);
struct lean_results_1 _res = {v___y_258_, v___y_259_};
return _res;
}
}
}
else
{
uint8_t v_tag_273_; 
lean_dec_ref(v_arg_182_);
lean_dec_ref(v_arg_181_);
v_tag_273_ = 1;
struct lean_results_1 _res = {v___y_253_, v_tag_273_};
return _res;
}
}
}
else
{
lean_object* v___y_274_; uint8_t v___y_275_; 
lean_dec_ref(v___x_198_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHDivInt___redArg(v_arg_197_, v_a_134_);
v___y_274_ = _res.v0;
v___y_275_ = _res.v1;
}
if (v___y_275_ == 0)
{
uint8_t v___x_276_; 
v___x_276_ = lean_unbox(v___y_274_);
lean_dec(v___y_274_);
if (v___x_276_ == 0)
{
lean_object* v___x_277_; uint8_t v_tag_278_; 
lean_dec_ref(v_arg_182_);
lean_dec_ref(v_arg_181_);
v___x_277_ = lean_box(0);
v_tag_278_ = 0;
struct lean_results_1 _res = {v___x_277_, v_tag_278_};
return _res;
}
else
{
lean_object* v___y_279_; uint8_t v___y_280_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore(v_arg_182_, v_a_131_, v_a_132_, v_a_133_, v_a_134_, v_a_135_, v_a_136_);
v___y_279_ = _res.v0;
v___y_280_ = _res.v1;
}
if (v___y_280_ == 0)
{
if (!lean_is_scalar(v___y_279_))
{
lean_object* v_val_281_; lean_object* v___y_282_; uint8_t v___y_283_; 
v_val_281_ = lean_ctor_get(v___y_279_, 0);
lean_inc(v_val_281_);
lean_dec_ref_known(v___y_279_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore(v_arg_181_, v_a_131_, v_a_132_, v_a_133_, v_a_134_, v_a_135_, v_a_136_);
v___y_282_ = _res.v0;
v___y_283_ = _res.v1;
}
if (v___y_283_ == 0)
{
if (!lean_is_scalar(v___y_282_))
{
lean_object* v_val_284_; lean_object* v___x_286_; uint8_t v_isShared_287_; uint8_t v_isSharedCheck_293_; 
v_val_284_ = lean_ctor_get(v___y_282_, 0);
v_isSharedCheck_293_ = !lean_is_exclusive(v___y_282_);
if (v_isSharedCheck_293_ == 0)
{
v___x_286_ = v___y_282_;
v_isShared_287_ = v_isSharedCheck_293_;
goto v_resetjp_285_;
}
else
{
lean_inc(v_val_284_);
lean_dec(v___y_282_);
v___x_286_ = lean_box(0);
v_isShared_287_ = v_isSharedCheck_293_;
goto v_resetjp_285_;
}
v_resetjp_285_:
{
lean_object* v___x_288_; lean_object* v___x_290_; 
v___x_288_ = lean_int_ediv(v_val_281_, v_val_284_);
lean_dec(v_val_284_);
lean_dec(v_val_281_);
if (v_isShared_287_ == 0)
{
lean_ctor_set(v___x_286_, 0, v___x_288_);
v___x_290_ = v___x_286_;
goto v_reusejp_289_;
}
else
{
lean_object* v_reuseFailAlloc_292_; 
v_reuseFailAlloc_292_ = lean_alloc_ctor(1, 1, 0);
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
lean_dec(v_val_281_);
struct lean_results_1 _res = {v___y_282_, v___y_283_};
return _res;
}
}
else
{
lean_dec(v_val_281_);
struct lean_results_1 _res = {v___y_282_, v___y_283_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_181_);
struct lean_results_1 _res = {v___y_279_, v___y_280_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_181_);
struct lean_results_1 _res = {v___y_279_, v___y_280_};
return _res;
}
}
}
else
{
uint8_t v_tag_294_; 
lean_dec_ref(v_arg_182_);
lean_dec_ref(v_arg_181_);
v_tag_294_ = 1;
struct lean_results_1 _res = {v___y_274_, v_tag_294_};
return _res;
}
}
}
else
{
lean_object* v___y_295_; uint8_t v___y_296_; 
lean_dec_ref(v___x_198_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHModInt___redArg(v_arg_197_, v_a_134_);
v___y_295_ = _res.v0;
v___y_296_ = _res.v1;
}
if (v___y_296_ == 0)
{
uint8_t v___x_297_; 
v___x_297_ = lean_unbox(v___y_295_);
lean_dec(v___y_295_);
if (v___x_297_ == 0)
{
lean_object* v___x_298_; uint8_t v_tag_299_; 
lean_dec_ref(v_arg_182_);
lean_dec_ref(v_arg_181_);
v___x_298_ = lean_box(0);
v_tag_299_ = 0;
struct lean_results_1 _res = {v___x_298_, v_tag_299_};
return _res;
}
else
{
lean_object* v___y_300_; uint8_t v___y_301_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore(v_arg_182_, v_a_131_, v_a_132_, v_a_133_, v_a_134_, v_a_135_, v_a_136_);
v___y_300_ = _res.v0;
v___y_301_ = _res.v1;
}
if (v___y_301_ == 0)
{
if (!lean_is_scalar(v___y_300_))
{
lean_object* v_val_302_; lean_object* v___y_303_; uint8_t v___y_304_; 
v_val_302_ = lean_ctor_get(v___y_300_, 0);
lean_inc(v_val_302_);
lean_dec_ref_known(v___y_300_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore(v_arg_181_, v_a_131_, v_a_132_, v_a_133_, v_a_134_, v_a_135_, v_a_136_);
v___y_303_ = _res.v0;
v___y_304_ = _res.v1;
}
if (v___y_304_ == 0)
{
if (!lean_is_scalar(v___y_303_))
{
lean_object* v_val_305_; lean_object* v___x_307_; uint8_t v_isShared_308_; uint8_t v_isSharedCheck_314_; 
v_val_305_ = lean_ctor_get(v___y_303_, 0);
v_isSharedCheck_314_ = !lean_is_exclusive(v___y_303_);
if (v_isSharedCheck_314_ == 0)
{
v___x_307_ = v___y_303_;
v_isShared_308_ = v_isSharedCheck_314_;
goto v_resetjp_306_;
}
else
{
lean_inc(v_val_305_);
lean_dec(v___y_303_);
v___x_307_ = lean_box(0);
v_isShared_308_ = v_isSharedCheck_314_;
goto v_resetjp_306_;
}
v_resetjp_306_:
{
lean_object* v___x_309_; lean_object* v___x_311_; 
v___x_309_ = lean_int_emod(v_val_302_, v_val_305_);
lean_dec(v_val_305_);
lean_dec(v_val_302_);
if (v_isShared_308_ == 0)
{
lean_ctor_set(v___x_307_, 0, v___x_309_);
v___x_311_ = v___x_307_;
goto v_reusejp_310_;
}
else
{
lean_object* v_reuseFailAlloc_313_; 
v_reuseFailAlloc_313_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_313_, 0, v___x_309_);
v___x_311_ = v_reuseFailAlloc_313_;
goto v_reusejp_310_;
}
v_reusejp_310_:
{
uint8_t v_tag_312_; 
v_tag_312_ = 0;
struct lean_results_1 _res = {v___x_311_, v_tag_312_};
return _res;
}
}
}
else
{
lean_dec(v_val_302_);
struct lean_results_1 _res = {v___y_303_, v___y_304_};
return _res;
}
}
else
{
lean_dec(v_val_302_);
struct lean_results_1 _res = {v___y_303_, v___y_304_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_181_);
struct lean_results_1 _res = {v___y_300_, v___y_301_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_181_);
struct lean_results_1 _res = {v___y_300_, v___y_301_};
return _res;
}
}
}
else
{
uint8_t v_tag_315_; 
lean_dec_ref(v_arg_182_);
lean_dec_ref(v_arg_181_);
v_tag_315_ = 1;
struct lean_results_1 _res = {v___y_295_, v_tag_315_};
return _res;
}
}
}
else
{
lean_object* v___y_316_; uint8_t v___y_317_; 
lean_dec_ref(v___x_198_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHPowInt___redArg(v_arg_197_, v_a_134_);
v___y_316_ = _res.v0;
v___y_317_ = _res.v1;
}
if (v___y_317_ == 0)
{
uint8_t v___x_318_; 
v___x_318_ = lean_unbox(v___y_316_);
lean_dec(v___y_316_);
if (v___x_318_ == 0)
{
lean_object* v___x_319_; uint8_t v_tag_320_; 
lean_dec_ref(v_arg_182_);
lean_dec_ref(v_arg_181_);
v___x_319_ = lean_box(0);
v_tag_320_ = 0;
struct lean_results_1 _res = {v___x_319_, v_tag_320_};
return _res;
}
else
{
lean_object* v___y_321_; uint8_t v___y_322_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore(v_arg_182_, v_a_131_, v_a_132_, v_a_133_, v_a_134_, v_a_135_, v_a_136_);
v___y_321_ = _res.v0;
v___y_322_ = _res.v1;
}
if (v___y_322_ == 0)
{
if (!lean_is_scalar(v___y_321_))
{
lean_object* v_val_323_; lean_object* v___y_324_; uint8_t v___y_325_; 
v_val_323_ = lean_ctor_get(v___y_321_, 0);
lean_inc(v_val_323_);
lean_dec_ref_known(v___y_321_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore(v_arg_181_, v_a_131_, v_a_132_, v_a_133_, v_a_134_, v_a_135_, v_a_136_);
v___y_324_ = _res.v0;
v___y_325_ = _res.v1;
}
if (v___y_325_ == 0)
{
if (!lean_is_scalar(v___y_324_))
{
lean_object* v_val_328_; lean_object* v___y_329_; uint8_t v___y_330_; 
v_val_328_ = lean_ctor_get(v___y_324_, 0);
lean_inc(v_val_328_);
lean_dec_ref_known(v___y_324_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_checkExp(v_val_328_, v_a_131_, v_a_132_, v_a_133_, v_a_134_, v_a_135_, v_a_136_);
v___y_329_ = _res.v0;
v___y_330_ = _res.v1;
}
if (v___y_330_ == 0)
{
if (!lean_is_scalar(v___y_329_))
{
lean_object* v___x_334_; uint8_t v_isShared_335_; uint8_t v_isSharedCheck_341_; 
v_isSharedCheck_341_ = !lean_is_exclusive(v___y_329_);
if (v_isSharedCheck_341_ == 0)
{
lean_object* v_unused_342_; 
v_unused_342_ = lean_ctor_get(v___y_329_, 0);
lean_dec(v_unused_342_);
v___x_334_ = v___y_329_;
v_isShared_335_ = v_isSharedCheck_341_;
goto v_resetjp_333_;
}
else
{
lean_dec(v___y_329_);
v___x_334_ = lean_box(0);
v_isShared_335_ = v_isSharedCheck_341_;
goto v_resetjp_333_;
}
v_resetjp_333_:
{
lean_object* v___x_336_; lean_object* v___x_338_; 
v___x_336_ = l_Int_pow(v_val_323_, v_val_328_);
lean_dec(v_val_328_);
lean_dec(v_val_323_);
if (v_isShared_335_ == 0)
{
lean_ctor_set(v___x_334_, 0, v___x_336_);
v___x_338_ = v___x_334_;
goto v_reusejp_337_;
}
else
{
lean_object* v_reuseFailAlloc_340_; 
v_reuseFailAlloc_340_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_340_, 0, v___x_336_);
v___x_338_ = v_reuseFailAlloc_340_;
goto v_reusejp_337_;
}
v_reusejp_337_:
{
uint8_t v_tag_339_; 
v_tag_339_ = 0;
struct lean_results_1 _res = {v___x_338_, v_tag_339_};
return _res;
}
}
}
else
{
lean_object* v___x_331_; uint8_t v_tag_332_; 
lean_dec(v_val_328_);
lean_dec(v_val_323_);
v___x_331_ = lean_box(0);
v_tag_332_ = 0;
struct lean_results_1 _res = {v___x_331_, v_tag_332_};
return _res;
}
}
else
{
uint8_t v_tag_343_; 
lean_dec(v_val_328_);
lean_dec(v_val_323_);
v_tag_343_ = 1;
struct lean_results_1 _res = {v___y_329_, v_tag_343_};
return _res;
}
}
else
{
lean_object* v___x_326_; uint8_t v_tag_327_; 
lean_dec(v_val_323_);
v___x_326_ = lean_box(0);
v_tag_327_ = 0;
struct lean_results_1 _res = {v___x_326_, v_tag_327_};
return _res;
}
}
else
{
uint8_t v_tag_344_; 
lean_dec(v_val_323_);
v_tag_344_ = 1;
struct lean_results_1 _res = {v___y_324_, v_tag_344_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_181_);
struct lean_results_1 _res = {v___y_321_, v___y_322_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_181_);
struct lean_results_1 _res = {v___y_321_, v___y_322_};
return _res;
}
}
}
else
{
uint8_t v_tag_345_; 
lean_dec_ref(v_arg_182_);
lean_dec_ref(v_arg_181_);
v_tag_345_ = 1;
struct lean_results_1 _res = {v___y_316_, v_tag_345_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v___y_346_; uint8_t v___y_347_; 
lean_dec_ref(v___x_183_);
lean_dec_ref(v___x_179_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstNegInt___redArg(v_arg_182_, v_a_134_);
v___y_346_ = _res.v0;
v___y_347_ = _res.v1;
}
if (v___y_347_ == 0)
{
uint8_t v___x_348_; 
v___x_348_ = lean_unbox(v___y_346_);
lean_dec(v___y_346_);
if (v___x_348_ == 0)
{
lean_object* v___x_349_; uint8_t v_tag_350_; 
lean_dec_ref(v_arg_181_);
v___x_349_ = lean_box(0);
v_tag_350_ = 0;
struct lean_results_1 _res = {v___x_349_, v_tag_350_};
return _res;
}
else
{
lean_object* v___y_351_; uint8_t v___y_352_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore(v_arg_181_, v_a_131_, v_a_132_, v_a_133_, v_a_134_, v_a_135_, v_a_136_);
v___y_351_ = _res.v0;
v___y_352_ = _res.v1;
}
if (v___y_352_ == 0)
{
if (!lean_is_scalar(v___y_351_))
{
lean_object* v_val_353_; lean_object* v___x_355_; uint8_t v_isShared_356_; uint8_t v_isSharedCheck_362_; 
v_val_353_ = lean_ctor_get(v___y_351_, 0);
v_isSharedCheck_362_ = !lean_is_exclusive(v___y_351_);
if (v_isSharedCheck_362_ == 0)
{
v___x_355_ = v___y_351_;
v_isShared_356_ = v_isSharedCheck_362_;
goto v_resetjp_354_;
}
else
{
lean_inc(v_val_353_);
lean_dec(v___y_351_);
v___x_355_ = lean_box(0);
v_isShared_356_ = v_isSharedCheck_362_;
goto v_resetjp_354_;
}
v_resetjp_354_:
{
lean_object* v___x_357_; lean_object* v___x_359_; 
v___x_357_ = lean_int_neg(v_val_353_);
lean_dec(v_val_353_);
if (v_isShared_356_ == 0)
{
lean_ctor_set(v___x_355_, 0, v___x_357_);
v___x_359_ = v___x_355_;
goto v_reusejp_358_;
}
else
{
lean_object* v_reuseFailAlloc_361_; 
v_reuseFailAlloc_361_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_361_, 0, v___x_357_);
v___x_359_ = v_reuseFailAlloc_361_;
goto v_reusejp_358_;
}
v_reusejp_358_:
{
uint8_t v_tag_360_; 
v_tag_360_ = 0;
struct lean_results_1 _res = {v___x_359_, v_tag_360_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_351_, v___y_352_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_351_, v___y_352_};
return _res;
}
}
}
else
{
uint8_t v_tag_363_; 
lean_dec_ref(v_arg_181_);
v_tag_363_ = 1;
struct lean_results_1 _res = {v___y_346_, v_tag_363_};
return _res;
}
}
}
else
{
lean_object* v___x_364_; 
lean_dec_ref(v___x_183_);
lean_dec_ref(v_arg_182_);
lean_dec_ref(v_arg_181_);
lean_dec_ref(v___x_179_);
v___x_364_ = l_Lean_Meta_Sym_getIntValue_x3f(v_e_130_);
lean_dec_ref(v_e_130_);
if (lean_obj_tag(v___x_364_) == 1)
{
uint8_t v_tag_365_; 
v_tag_365_ = 0;
struct lean_results_1 _res = {v___x_364_, v_tag_365_};
return _res;
}
else
{
lean_object* v___x_366_; uint8_t v_tag_367_; 
lean_dec(v___x_364_);
v___x_366_ = lean_box(0);
v_tag_367_ = 0;
struct lean_results_1 _res = {v___x_366_, v_tag_367_};
return _res;
}
}
}
else
{
lean_dec_ref(v___x_183_);
lean_dec_ref(v___x_179_);
lean_dec_ref(v_e_130_);
v_i_142_ = v_arg_182_;
v_a_143_ = v_arg_181_;
v___y_144_ = v_a_131_;
v___y_145_ = v_a_132_;
v___y_146_ = v_a_133_;
v___y_147_ = v_a_134_;
v___y_148_ = v_a_135_;
v___y_149_ = v_a_136_;
goto v___jp_141_;
}
}
else
{
lean_dec_ref(v___x_183_);
lean_dec_ref(v___x_179_);
lean_dec_ref(v_e_130_);
v_i_142_ = v_arg_182_;
v_a_143_ = v_arg_181_;
v___y_144_ = v_a_131_;
v___y_145_ = v_a_132_;
v___y_146_ = v_a_133_;
v___y_147_ = v_a_134_;
v___y_148_ = v_a_135_;
v___y_149_ = v_a_136_;
goto v___jp_141_;
}
}
}
}
}
else
{
uint8_t v_tag_368_; 
lean_dec_ref(v_e_130_);
v_tag_368_ = 1;
struct lean_results_1 _res = {v___y_173_, v_tag_368_};
return _res;
}
v___jp_138_:
{
lean_object* v___x_139_; uint8_t v_tag_140_; 
v___x_139_ = lean_box(0);
v_tag_140_ = 0;
struct lean_results_1 _res = {v___x_139_, v_tag_140_};
return _res;
}
v___jp_141_:
{
lean_object* v___y_150_; uint8_t v___y_151_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_i_142_, v___y_147_);
v___y_150_ = _res.v0;
v___y_151_ = _res.v1;
}
if (v___y_151_ == 0)
{
lean_object* v___x_152_; lean_object* v___x_153_; uint8_t v___x_154_; 
v___x_152_ = l_Lean_Expr_cleanupAnnotations(v___y_150_);
lean_dec(v___y_150_);
v___x_153_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___closed__1));
v___x_154_ = l_Lean_Expr_isConstOf(v___x_152_, v___x_153_);
lean_dec_ref(v___x_152_);
if (v___x_154_ == 0)
{
lean_object* v___x_155_; uint8_t v_tag_156_; 
lean_dec_ref(v_a_143_);
v___x_155_ = lean_box(0);
v_tag_156_ = 0;
struct lean_results_1 _res = {v___x_155_, v_tag_156_};
return _res;
}
else
{
lean_object* v___y_157_; uint8_t v___y_158_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore(v_a_143_, v___y_144_, v___y_145_, v___y_146_, v___y_147_, v___y_148_, v___y_149_);
v___y_157_ = _res.v0;
v___y_158_ = _res.v1;
}
if (v___y_158_ == 0)
{
if (!lean_is_scalar(v___y_157_))
{
lean_object* v_val_161_; lean_object* v___x_163_; uint8_t v_isShared_164_; uint8_t v_isSharedCheck_170_; 
v_val_161_ = lean_ctor_get(v___y_157_, 0);
v_isSharedCheck_170_ = !lean_is_exclusive(v___y_157_);
if (v_isSharedCheck_170_ == 0)
{
v___x_163_ = v___y_157_;
v_isShared_164_ = v_isSharedCheck_170_;
goto v_resetjp_162_;
}
else
{
lean_inc(v_val_161_);
lean_dec(v___y_157_);
v___x_163_ = lean_box(0);
v_isShared_164_ = v_isSharedCheck_170_;
goto v_resetjp_162_;
}
v_resetjp_162_:
{
lean_object* v___x_165_; lean_object* v___x_167_; 
v___x_165_ = lean_nat_to_int(v_val_161_);
if (v_isShared_164_ == 0)
{
lean_ctor_set(v___x_163_, 0, v___x_165_);
v___x_167_ = v___x_163_;
goto v_reusejp_166_;
}
else
{
lean_object* v_reuseFailAlloc_169_; 
v_reuseFailAlloc_169_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_169_, 0, v___x_165_);
v___x_167_ = v_reuseFailAlloc_169_;
goto v_reusejp_166_;
}
v_reusejp_166_:
{
uint8_t v_tag_168_; 
v_tag_168_ = 0;
struct lean_results_1 _res = {v___x_167_, v_tag_168_};
return _res;
}
}
}
else
{
lean_object* v___x_159_; uint8_t v_tag_160_; 
v___x_159_ = lean_box(0);
v_tag_160_ = 0;
struct lean_results_1 _res = {v___x_159_, v_tag_160_};
return _res;
}
}
else
{
uint8_t v_tag_171_; 
v_tag_171_ = 1;
struct lean_results_1 _res = {v___y_157_, v_tag_171_};
return _res;
}
}
}
else
{
uint8_t v_tag_172_; 
lean_dec_ref(v_a_143_);
v_tag_172_ = 1;
struct lean_results_1 _res = {v___y_150_, v_tag_172_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore(lean_object* v_e_369_, lean_object* v_a_370_, lean_object* v_a_371_, lean_object* v_a_372_, lean_object* v_a_373_, lean_object* v_a_374_, lean_object* v_a_375_){
_start:
{
lean_object* v___y_380_; uint8_t v___y_381_; 
lean_inc_ref(v_e_369_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_369_, v_a_373_);
v___y_380_ = _res.v0;
v___y_381_ = _res.v1;
}
if (v___y_381_ == 0)
{
lean_object* v___x_382_; lean_object* v___x_383_; uint8_t v___x_384_; 
v___x_382_ = l_Lean_Expr_cleanupAnnotations(v___y_380_);
lean_dec(v___y_380_);
v___x_383_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__2));
v___x_384_ = l_Lean_Expr_isConstOf(v___x_382_, v___x_383_);
if (v___x_384_ == 0)
{
uint8_t v___x_385_; 
v___x_385_ = l_Lean_Expr_isApp(v___x_382_);
if (v___x_385_ == 0)
{
lean_dec_ref(v___x_382_);
lean_dec_ref(v_e_369_);
goto v___jp_377_;
}
else
{
lean_object* v_arg_386_; lean_object* v___x_387_; lean_object* v___x_388_; uint8_t v___x_389_; 
v_arg_386_ = lean_ctor_get(v___x_382_, 1);
lean_inc_ref(v_arg_386_);
v___x_387_ = l_Lean_Expr_appFnCleanup___redArg(v___x_382_);
lean_dec_ref(v___x_382_);
v___x_388_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__5));
v___x_389_ = l_Lean_Expr_isConstOf(v___x_387_, v___x_388_);
if (v___x_389_ == 0)
{
lean_object* v___x_390_; uint8_t v___x_391_; 
v___x_390_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__7));
v___x_391_ = l_Lean_Expr_isConstOf(v___x_387_, v___x_390_);
if (v___x_391_ == 0)
{
lean_object* v___x_392_; uint8_t v___x_393_; 
v___x_392_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__9));
v___x_393_ = l_Lean_Expr_isConstOf(v___x_387_, v___x_392_);
if (v___x_393_ == 0)
{
uint8_t v___x_394_; 
v___x_394_ = l_Lean_Expr_isApp(v___x_387_);
if (v___x_394_ == 0)
{
lean_dec_ref(v___x_387_);
lean_dec_ref(v_arg_386_);
lean_dec_ref(v_e_369_);
goto v___jp_377_;
}
else
{
lean_object* v___x_395_; uint8_t v___x_396_; 
v___x_395_ = l_Lean_Expr_appFnCleanup___redArg(v___x_387_);
v___x_396_ = l_Lean_Expr_isApp(v___x_395_);
if (v___x_396_ == 0)
{
lean_dec_ref(v___x_395_);
lean_dec_ref(v___x_387_);
lean_dec_ref(v_arg_386_);
lean_dec_ref(v_e_369_);
goto v___jp_377_;
}
else
{
lean_object* v___x_397_; lean_object* v___x_398_; uint8_t v___x_399_; 
v___x_397_ = l_Lean_Expr_appFnCleanup___redArg(v___x_395_);
v___x_398_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__12));
v___x_399_ = l_Lean_Expr_isConstOf(v___x_397_, v___x_398_);
if (v___x_399_ == 0)
{
uint8_t v___x_400_; 
lean_dec_ref(v_e_369_);
v___x_400_ = l_Lean_Expr_isApp(v___x_397_);
if (v___x_400_ == 0)
{
lean_dec_ref(v___x_397_);
lean_dec_ref(v___x_395_);
lean_dec_ref(v___x_387_);
lean_dec_ref(v_arg_386_);
goto v___jp_377_;
}
else
{
lean_object* v___x_401_; uint8_t v___x_402_; 
v___x_401_ = l_Lean_Expr_appFnCleanup___redArg(v___x_397_);
lean_dec_ref(v___x_397_);
v___x_402_ = l_Lean_Expr_isApp(v___x_401_);
if (v___x_402_ == 0)
{
lean_dec_ref(v___x_401_);
lean_dec_ref(v___x_395_);
lean_dec_ref(v___x_387_);
lean_dec_ref(v_arg_386_);
goto v___jp_377_;
}
else
{
lean_object* v___x_403_; uint8_t v___x_404_; 
v___x_403_ = l_Lean_Expr_appFnCleanup___redArg(v___x_401_);
lean_dec_ref(v___x_401_);
v___x_404_ = l_Lean_Expr_isApp(v___x_403_);
if (v___x_404_ == 0)
{
lean_dec_ref(v___x_403_);
lean_dec_ref(v___x_395_);
lean_dec_ref(v___x_387_);
lean_dec_ref(v_arg_386_);
goto v___jp_377_;
}
else
{
lean_object* v_arg_405_; lean_object* v_arg_406_; lean_object* v___x_407_; lean_object* v___x_408_; uint8_t v___x_409_; 
v_arg_405_ = lean_ctor_get(v___x_387_, 1);
lean_inc_ref(v_arg_405_);
lean_dec_ref(v___x_387_);
v_arg_406_ = lean_ctor_get(v___x_395_, 1);
lean_inc_ref(v_arg_406_);
lean_dec_ref(v___x_395_);
v___x_407_ = l_Lean_Expr_appFnCleanup___redArg(v___x_403_);
lean_dec_ref(v___x_403_);
v___x_408_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__15));
v___x_409_ = l_Lean_Expr_isConstOf(v___x_407_, v___x_408_);
if (v___x_409_ == 0)
{
lean_object* v___x_410_; uint8_t v___x_411_; 
v___x_410_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__18));
v___x_411_ = l_Lean_Expr_isConstOf(v___x_407_, v___x_410_);
if (v___x_411_ == 0)
{
lean_object* v___x_412_; uint8_t v___x_413_; 
v___x_412_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__21));
v___x_413_ = l_Lean_Expr_isConstOf(v___x_407_, v___x_412_);
if (v___x_413_ == 0)
{
lean_object* v___x_414_; uint8_t v___x_415_; 
v___x_414_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__24));
v___x_415_ = l_Lean_Expr_isConstOf(v___x_407_, v___x_414_);
if (v___x_415_ == 0)
{
lean_object* v___x_416_; uint8_t v___x_417_; 
v___x_416_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__27));
v___x_417_ = l_Lean_Expr_isConstOf(v___x_407_, v___x_416_);
if (v___x_417_ == 0)
{
lean_object* v___x_418_; uint8_t v___x_419_; 
v___x_418_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__30));
v___x_419_ = l_Lean_Expr_isConstOf(v___x_407_, v___x_418_);
lean_dec_ref(v___x_407_);
if (v___x_419_ == 0)
{
lean_dec_ref(v_arg_406_);
lean_dec_ref(v_arg_405_);
lean_dec_ref(v_arg_386_);
goto v___jp_377_;
}
else
{
lean_object* v___y_420_; uint8_t v___y_421_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHAddNat___redArg(v_arg_406_, v_a_373_);
v___y_420_ = _res.v0;
v___y_421_ = _res.v1;
}
if (v___y_421_ == 0)
{
uint8_t v___x_422_; 
v___x_422_ = lean_unbox(v___y_420_);
lean_dec(v___y_420_);
if (v___x_422_ == 0)
{
lean_object* v___x_423_; uint8_t v_tag_424_; 
lean_dec_ref(v_arg_405_);
lean_dec_ref(v_arg_386_);
v___x_423_ = lean_box(0);
v_tag_424_ = 0;
struct lean_results_1 _res = {v___x_423_, v_tag_424_};
return _res;
}
else
{
lean_object* v___y_425_; uint8_t v___y_426_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore(v_arg_405_, v_a_370_, v_a_371_, v_a_372_, v_a_373_, v_a_374_, v_a_375_);
v___y_425_ = _res.v0;
v___y_426_ = _res.v1;
}
if (v___y_426_ == 0)
{
if (!lean_is_scalar(v___y_425_))
{
lean_object* v_val_427_; lean_object* v___y_428_; uint8_t v___y_429_; 
v_val_427_ = lean_ctor_get(v___y_425_, 0);
lean_inc(v_val_427_);
lean_dec_ref_known(v___y_425_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore(v_arg_386_, v_a_370_, v_a_371_, v_a_372_, v_a_373_, v_a_374_, v_a_375_);
v___y_428_ = _res.v0;
v___y_429_ = _res.v1;
}
if (v___y_429_ == 0)
{
if (!lean_is_scalar(v___y_428_))
{
lean_object* v_val_430_; lean_object* v___x_432_; uint8_t v_isShared_433_; uint8_t v_isSharedCheck_439_; 
v_val_430_ = lean_ctor_get(v___y_428_, 0);
v_isSharedCheck_439_ = !lean_is_exclusive(v___y_428_);
if (v_isSharedCheck_439_ == 0)
{
v___x_432_ = v___y_428_;
v_isShared_433_ = v_isSharedCheck_439_;
goto v_resetjp_431_;
}
else
{
lean_inc(v_val_430_);
lean_dec(v___y_428_);
v___x_432_ = lean_box(0);
v_isShared_433_ = v_isSharedCheck_439_;
goto v_resetjp_431_;
}
v_resetjp_431_:
{
lean_object* v___x_434_; lean_object* v___x_436_; 
v___x_434_ = lean_nat_add(v_val_427_, v_val_430_);
lean_dec(v_val_430_);
lean_dec(v_val_427_);
if (v_isShared_433_ == 0)
{
lean_ctor_set(v___x_432_, 0, v___x_434_);
v___x_436_ = v___x_432_;
goto v_reusejp_435_;
}
else
{
lean_object* v_reuseFailAlloc_438_; 
v_reuseFailAlloc_438_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_438_, 0, v___x_434_);
v___x_436_ = v_reuseFailAlloc_438_;
goto v_reusejp_435_;
}
v_reusejp_435_:
{
uint8_t v_tag_437_; 
v_tag_437_ = 0;
struct lean_results_1 _res = {v___x_436_, v_tag_437_};
return _res;
}
}
}
else
{
lean_dec(v_val_427_);
struct lean_results_1 _res = {v___y_428_, v___y_429_};
return _res;
}
}
else
{
lean_dec(v_val_427_);
struct lean_results_1 _res = {v___y_428_, v___y_429_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_386_);
struct lean_results_1 _res = {v___y_425_, v___y_426_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_386_);
struct lean_results_1 _res = {v___y_425_, v___y_426_};
return _res;
}
}
}
else
{
uint8_t v_tag_440_; 
lean_dec_ref(v_arg_405_);
lean_dec_ref(v_arg_386_);
v_tag_440_ = 1;
struct lean_results_1 _res = {v___y_420_, v_tag_440_};
return _res;
}
}
}
else
{
lean_object* v___y_441_; uint8_t v___y_442_; 
lean_dec_ref(v___x_407_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHMulNat___redArg(v_arg_406_, v_a_373_);
v___y_441_ = _res.v0;
v___y_442_ = _res.v1;
}
if (v___y_442_ == 0)
{
uint8_t v___x_443_; 
v___x_443_ = lean_unbox(v___y_441_);
lean_dec(v___y_441_);
if (v___x_443_ == 0)
{
lean_object* v___x_444_; uint8_t v_tag_445_; 
lean_dec_ref(v_arg_405_);
lean_dec_ref(v_arg_386_);
v___x_444_ = lean_box(0);
v_tag_445_ = 0;
struct lean_results_1 _res = {v___x_444_, v_tag_445_};
return _res;
}
else
{
lean_object* v___y_446_; uint8_t v___y_447_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore(v_arg_405_, v_a_370_, v_a_371_, v_a_372_, v_a_373_, v_a_374_, v_a_375_);
v___y_446_ = _res.v0;
v___y_447_ = _res.v1;
}
if (v___y_447_ == 0)
{
if (!lean_is_scalar(v___y_446_))
{
lean_object* v_val_448_; lean_object* v___y_449_; uint8_t v___y_450_; 
v_val_448_ = lean_ctor_get(v___y_446_, 0);
lean_inc(v_val_448_);
lean_dec_ref_known(v___y_446_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore(v_arg_386_, v_a_370_, v_a_371_, v_a_372_, v_a_373_, v_a_374_, v_a_375_);
v___y_449_ = _res.v0;
v___y_450_ = _res.v1;
}
if (v___y_450_ == 0)
{
if (!lean_is_scalar(v___y_449_))
{
lean_object* v_val_451_; lean_object* v___x_453_; uint8_t v_isShared_454_; uint8_t v_isSharedCheck_460_; 
v_val_451_ = lean_ctor_get(v___y_449_, 0);
v_isSharedCheck_460_ = !lean_is_exclusive(v___y_449_);
if (v_isSharedCheck_460_ == 0)
{
v___x_453_ = v___y_449_;
v_isShared_454_ = v_isSharedCheck_460_;
goto v_resetjp_452_;
}
else
{
lean_inc(v_val_451_);
lean_dec(v___y_449_);
v___x_453_ = lean_box(0);
v_isShared_454_ = v_isSharedCheck_460_;
goto v_resetjp_452_;
}
v_resetjp_452_:
{
lean_object* v___x_455_; lean_object* v___x_457_; 
v___x_455_ = lean_nat_mul(v_val_448_, v_val_451_);
lean_dec(v_val_451_);
lean_dec(v_val_448_);
if (v_isShared_454_ == 0)
{
lean_ctor_set(v___x_453_, 0, v___x_455_);
v___x_457_ = v___x_453_;
goto v_reusejp_456_;
}
else
{
lean_object* v_reuseFailAlloc_459_; 
v_reuseFailAlloc_459_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_459_, 0, v___x_455_);
v___x_457_ = v_reuseFailAlloc_459_;
goto v_reusejp_456_;
}
v_reusejp_456_:
{
uint8_t v_tag_458_; 
v_tag_458_ = 0;
struct lean_results_1 _res = {v___x_457_, v_tag_458_};
return _res;
}
}
}
else
{
lean_dec(v_val_448_);
struct lean_results_1 _res = {v___y_449_, v___y_450_};
return _res;
}
}
else
{
lean_dec(v_val_448_);
struct lean_results_1 _res = {v___y_449_, v___y_450_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_386_);
struct lean_results_1 _res = {v___y_446_, v___y_447_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_386_);
struct lean_results_1 _res = {v___y_446_, v___y_447_};
return _res;
}
}
}
else
{
uint8_t v_tag_461_; 
lean_dec_ref(v_arg_405_);
lean_dec_ref(v_arg_386_);
v_tag_461_ = 1;
struct lean_results_1 _res = {v___y_441_, v_tag_461_};
return _res;
}
}
}
else
{
lean_object* v___y_462_; uint8_t v___y_463_; 
lean_dec_ref(v___x_407_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHSubNat___redArg(v_arg_406_, v_a_373_);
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
lean_object* v___x_465_; uint8_t v_tag_466_; 
lean_dec_ref(v_arg_405_);
lean_dec_ref(v_arg_386_);
v___x_465_ = lean_box(0);
v_tag_466_ = 0;
struct lean_results_1 _res = {v___x_465_, v_tag_466_};
return _res;
}
else
{
lean_object* v___y_467_; uint8_t v___y_468_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore(v_arg_405_, v_a_370_, v_a_371_, v_a_372_, v_a_373_, v_a_374_, v_a_375_);
v___y_467_ = _res.v0;
v___y_468_ = _res.v1;
}
if (v___y_468_ == 0)
{
if (!lean_is_scalar(v___y_467_))
{
lean_object* v_val_469_; lean_object* v___y_470_; uint8_t v___y_471_; 
v_val_469_ = lean_ctor_get(v___y_467_, 0);
lean_inc(v_val_469_);
lean_dec_ref_known(v___y_467_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore(v_arg_386_, v_a_370_, v_a_371_, v_a_372_, v_a_373_, v_a_374_, v_a_375_);
v___y_470_ = _res.v0;
v___y_471_ = _res.v1;
}
if (v___y_471_ == 0)
{
if (!lean_is_scalar(v___y_470_))
{
lean_object* v_val_472_; lean_object* v___x_474_; uint8_t v_isShared_475_; uint8_t v_isSharedCheck_481_; 
v_val_472_ = lean_ctor_get(v___y_470_, 0);
v_isSharedCheck_481_ = !lean_is_exclusive(v___y_470_);
if (v_isSharedCheck_481_ == 0)
{
v___x_474_ = v___y_470_;
v_isShared_475_ = v_isSharedCheck_481_;
goto v_resetjp_473_;
}
else
{
lean_inc(v_val_472_);
lean_dec(v___y_470_);
v___x_474_ = lean_box(0);
v_isShared_475_ = v_isSharedCheck_481_;
goto v_resetjp_473_;
}
v_resetjp_473_:
{
lean_object* v___x_476_; lean_object* v___x_478_; 
v___x_476_ = lean_nat_sub(v_val_469_, v_val_472_);
lean_dec(v_val_472_);
lean_dec(v_val_469_);
if (v_isShared_475_ == 0)
{
lean_ctor_set(v___x_474_, 0, v___x_476_);
v___x_478_ = v___x_474_;
goto v_reusejp_477_;
}
else
{
lean_object* v_reuseFailAlloc_480_; 
v_reuseFailAlloc_480_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_480_, 0, v___x_476_);
v___x_478_ = v_reuseFailAlloc_480_;
goto v_reusejp_477_;
}
v_reusejp_477_:
{
uint8_t v_tag_479_; 
v_tag_479_ = 0;
struct lean_results_1 _res = {v___x_478_, v_tag_479_};
return _res;
}
}
}
else
{
lean_dec(v_val_469_);
struct lean_results_1 _res = {v___y_470_, v___y_471_};
return _res;
}
}
else
{
lean_dec(v_val_469_);
struct lean_results_1 _res = {v___y_470_, v___y_471_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_386_);
struct lean_results_1 _res = {v___y_467_, v___y_468_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_386_);
struct lean_results_1 _res = {v___y_467_, v___y_468_};
return _res;
}
}
}
else
{
uint8_t v_tag_482_; 
lean_dec_ref(v_arg_405_);
lean_dec_ref(v_arg_386_);
v_tag_482_ = 1;
struct lean_results_1 _res = {v___y_462_, v_tag_482_};
return _res;
}
}
}
else
{
lean_object* v___y_483_; uint8_t v___y_484_; 
lean_dec_ref(v___x_407_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHDivNat___redArg(v_arg_406_, v_a_373_);
v___y_483_ = _res.v0;
v___y_484_ = _res.v1;
}
if (v___y_484_ == 0)
{
uint8_t v___x_485_; 
v___x_485_ = lean_unbox(v___y_483_);
lean_dec(v___y_483_);
if (v___x_485_ == 0)
{
lean_object* v___x_486_; uint8_t v_tag_487_; 
lean_dec_ref(v_arg_405_);
lean_dec_ref(v_arg_386_);
v___x_486_ = lean_box(0);
v_tag_487_ = 0;
struct lean_results_1 _res = {v___x_486_, v_tag_487_};
return _res;
}
else
{
lean_object* v___y_488_; uint8_t v___y_489_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore(v_arg_405_, v_a_370_, v_a_371_, v_a_372_, v_a_373_, v_a_374_, v_a_375_);
v___y_488_ = _res.v0;
v___y_489_ = _res.v1;
}
if (v___y_489_ == 0)
{
if (!lean_is_scalar(v___y_488_))
{
lean_object* v_val_490_; lean_object* v___y_491_; uint8_t v___y_492_; 
v_val_490_ = lean_ctor_get(v___y_488_, 0);
lean_inc(v_val_490_);
lean_dec_ref_known(v___y_488_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore(v_arg_386_, v_a_370_, v_a_371_, v_a_372_, v_a_373_, v_a_374_, v_a_375_);
v___y_491_ = _res.v0;
v___y_492_ = _res.v1;
}
if (v___y_492_ == 0)
{
if (!lean_is_scalar(v___y_491_))
{
lean_object* v_val_493_; lean_object* v___x_495_; uint8_t v_isShared_496_; uint8_t v_isSharedCheck_502_; 
v_val_493_ = lean_ctor_get(v___y_491_, 0);
v_isSharedCheck_502_ = !lean_is_exclusive(v___y_491_);
if (v_isSharedCheck_502_ == 0)
{
v___x_495_ = v___y_491_;
v_isShared_496_ = v_isSharedCheck_502_;
goto v_resetjp_494_;
}
else
{
lean_inc(v_val_493_);
lean_dec(v___y_491_);
v___x_495_ = lean_box(0);
v_isShared_496_ = v_isSharedCheck_502_;
goto v_resetjp_494_;
}
v_resetjp_494_:
{
lean_object* v___x_497_; lean_object* v___x_499_; 
v___x_497_ = lean_nat_div(v_val_490_, v_val_493_);
lean_dec(v_val_493_);
lean_dec(v_val_490_);
if (v_isShared_496_ == 0)
{
lean_ctor_set(v___x_495_, 0, v___x_497_);
v___x_499_ = v___x_495_;
goto v_reusejp_498_;
}
else
{
lean_object* v_reuseFailAlloc_501_; 
v_reuseFailAlloc_501_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_501_, 0, v___x_497_);
v___x_499_ = v_reuseFailAlloc_501_;
goto v_reusejp_498_;
}
v_reusejp_498_:
{
uint8_t v_tag_500_; 
v_tag_500_ = 0;
struct lean_results_1 _res = {v___x_499_, v_tag_500_};
return _res;
}
}
}
else
{
lean_dec(v_val_490_);
struct lean_results_1 _res = {v___y_491_, v___y_492_};
return _res;
}
}
else
{
lean_dec(v_val_490_);
struct lean_results_1 _res = {v___y_491_, v___y_492_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_386_);
struct lean_results_1 _res = {v___y_488_, v___y_489_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_386_);
struct lean_results_1 _res = {v___y_488_, v___y_489_};
return _res;
}
}
}
else
{
uint8_t v_tag_503_; 
lean_dec_ref(v_arg_405_);
lean_dec_ref(v_arg_386_);
v_tag_503_ = 1;
struct lean_results_1 _res = {v___y_483_, v_tag_503_};
return _res;
}
}
}
else
{
lean_object* v___y_504_; uint8_t v___y_505_; 
lean_dec_ref(v___x_407_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHModNat___redArg(v_arg_406_, v_a_373_);
v___y_504_ = _res.v0;
v___y_505_ = _res.v1;
}
if (v___y_505_ == 0)
{
uint8_t v___x_506_; 
v___x_506_ = lean_unbox(v___y_504_);
lean_dec(v___y_504_);
if (v___x_506_ == 0)
{
lean_object* v___x_507_; uint8_t v_tag_508_; 
lean_dec_ref(v_arg_405_);
lean_dec_ref(v_arg_386_);
v___x_507_ = lean_box(0);
v_tag_508_ = 0;
struct lean_results_1 _res = {v___x_507_, v_tag_508_};
return _res;
}
else
{
lean_object* v___y_509_; uint8_t v___y_510_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore(v_arg_405_, v_a_370_, v_a_371_, v_a_372_, v_a_373_, v_a_374_, v_a_375_);
v___y_509_ = _res.v0;
v___y_510_ = _res.v1;
}
if (v___y_510_ == 0)
{
if (!lean_is_scalar(v___y_509_))
{
lean_object* v_val_511_; lean_object* v___y_512_; uint8_t v___y_513_; 
v_val_511_ = lean_ctor_get(v___y_509_, 0);
lean_inc(v_val_511_);
lean_dec_ref_known(v___y_509_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore(v_arg_386_, v_a_370_, v_a_371_, v_a_372_, v_a_373_, v_a_374_, v_a_375_);
v___y_512_ = _res.v0;
v___y_513_ = _res.v1;
}
if (v___y_513_ == 0)
{
if (!lean_is_scalar(v___y_512_))
{
lean_object* v_val_514_; lean_object* v___x_516_; uint8_t v_isShared_517_; uint8_t v_isSharedCheck_523_; 
v_val_514_ = lean_ctor_get(v___y_512_, 0);
v_isSharedCheck_523_ = !lean_is_exclusive(v___y_512_);
if (v_isSharedCheck_523_ == 0)
{
v___x_516_ = v___y_512_;
v_isShared_517_ = v_isSharedCheck_523_;
goto v_resetjp_515_;
}
else
{
lean_inc(v_val_514_);
lean_dec(v___y_512_);
v___x_516_ = lean_box(0);
v_isShared_517_ = v_isSharedCheck_523_;
goto v_resetjp_515_;
}
v_resetjp_515_:
{
lean_object* v___x_518_; lean_object* v___x_520_; 
v___x_518_ = lean_nat_mod(v_val_511_, v_val_514_);
lean_dec(v_val_514_);
lean_dec(v_val_511_);
if (v_isShared_517_ == 0)
{
lean_ctor_set(v___x_516_, 0, v___x_518_);
v___x_520_ = v___x_516_;
goto v_reusejp_519_;
}
else
{
lean_object* v_reuseFailAlloc_522_; 
v_reuseFailAlloc_522_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_522_, 0, v___x_518_);
v___x_520_ = v_reuseFailAlloc_522_;
goto v_reusejp_519_;
}
v_reusejp_519_:
{
uint8_t v_tag_521_; 
v_tag_521_ = 0;
struct lean_results_1 _res = {v___x_520_, v_tag_521_};
return _res;
}
}
}
else
{
lean_dec(v_val_511_);
struct lean_results_1 _res = {v___y_512_, v___y_513_};
return _res;
}
}
else
{
lean_dec(v_val_511_);
struct lean_results_1 _res = {v___y_512_, v___y_513_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_386_);
struct lean_results_1 _res = {v___y_509_, v___y_510_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_386_);
struct lean_results_1 _res = {v___y_509_, v___y_510_};
return _res;
}
}
}
else
{
uint8_t v_tag_524_; 
lean_dec_ref(v_arg_405_);
lean_dec_ref(v_arg_386_);
v_tag_524_ = 1;
struct lean_results_1 _res = {v___y_504_, v_tag_524_};
return _res;
}
}
}
else
{
lean_object* v___y_525_; uint8_t v___y_526_; 
lean_dec_ref(v___x_407_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHPowNat___redArg(v_arg_406_, v_a_373_);
v___y_525_ = _res.v0;
v___y_526_ = _res.v1;
}
if (v___y_526_ == 0)
{
uint8_t v___x_527_; 
v___x_527_ = lean_unbox(v___y_525_);
lean_dec(v___y_525_);
if (v___x_527_ == 0)
{
lean_object* v___x_528_; uint8_t v_tag_529_; 
lean_dec_ref(v_arg_405_);
lean_dec_ref(v_arg_386_);
v___x_528_ = lean_box(0);
v_tag_529_ = 0;
struct lean_results_1 _res = {v___x_528_, v_tag_529_};
return _res;
}
else
{
lean_object* v___y_530_; uint8_t v___y_531_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore(v_arg_386_, v_a_370_, v_a_371_, v_a_372_, v_a_373_, v_a_374_, v_a_375_);
v___y_530_ = _res.v0;
v___y_531_ = _res.v1;
}
if (v___y_531_ == 0)
{
if (!lean_is_scalar(v___y_530_))
{
lean_object* v_val_532_; lean_object* v___y_533_; uint8_t v___y_534_; 
v_val_532_ = lean_ctor_get(v___y_530_, 0);
lean_inc(v_val_532_);
lean_dec_ref_known(v___y_530_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_checkExp(v_val_532_, v_a_370_, v_a_371_, v_a_372_, v_a_373_, v_a_374_, v_a_375_);
v___y_533_ = _res.v0;
v___y_534_ = _res.v1;
}
if (v___y_534_ == 0)
{
if (!lean_is_scalar(v___y_533_))
{
lean_object* v___y_537_; uint8_t v___y_538_; 
lean_dec_ref_known(v___y_533_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore(v_arg_405_, v_a_370_, v_a_371_, v_a_372_, v_a_373_, v_a_374_, v_a_375_);
v___y_537_ = _res.v0;
v___y_538_ = _res.v1;
}
if (v___y_538_ == 0)
{
if (!lean_is_scalar(v___y_537_))
{
lean_object* v_val_539_; lean_object* v___x_541_; uint8_t v_isShared_542_; uint8_t v_isSharedCheck_548_; 
v_val_539_ = lean_ctor_get(v___y_537_, 0);
v_isSharedCheck_548_ = !lean_is_exclusive(v___y_537_);
if (v_isSharedCheck_548_ == 0)
{
v___x_541_ = v___y_537_;
v_isShared_542_ = v_isSharedCheck_548_;
goto v_resetjp_540_;
}
else
{
lean_inc(v_val_539_);
lean_dec(v___y_537_);
v___x_541_ = lean_box(0);
v_isShared_542_ = v_isSharedCheck_548_;
goto v_resetjp_540_;
}
v_resetjp_540_:
{
lean_object* v___x_543_; lean_object* v___x_545_; 
v___x_543_ = lean_nat_pow(v_val_539_, v_val_532_);
lean_dec(v_val_532_);
lean_dec(v_val_539_);
if (v_isShared_542_ == 0)
{
lean_ctor_set(v___x_541_, 0, v___x_543_);
v___x_545_ = v___x_541_;
goto v_reusejp_544_;
}
else
{
lean_object* v_reuseFailAlloc_547_; 
v_reuseFailAlloc_547_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_547_, 0, v___x_543_);
v___x_545_ = v_reuseFailAlloc_547_;
goto v_reusejp_544_;
}
v_reusejp_544_:
{
uint8_t v_tag_546_; 
v_tag_546_ = 0;
struct lean_results_1 _res = {v___x_545_, v_tag_546_};
return _res;
}
}
}
else
{
lean_dec(v_val_532_);
struct lean_results_1 _res = {v___y_537_, v___y_538_};
return _res;
}
}
else
{
lean_dec(v_val_532_);
struct lean_results_1 _res = {v___y_537_, v___y_538_};
return _res;
}
}
else
{
lean_object* v___x_535_; uint8_t v_tag_536_; 
lean_dec(v_val_532_);
lean_dec_ref(v_arg_405_);
v___x_535_ = lean_box(0);
v_tag_536_ = 0;
struct lean_results_1 _res = {v___x_535_, v_tag_536_};
return _res;
}
}
else
{
uint8_t v_tag_549_; 
lean_dec(v_val_532_);
lean_dec_ref(v_arg_405_);
v_tag_549_ = 1;
struct lean_results_1 _res = {v___y_533_, v_tag_549_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_405_);
struct lean_results_1 _res = {v___y_530_, v___y_531_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_405_);
struct lean_results_1 _res = {v___y_530_, v___y_531_};
return _res;
}
}
}
else
{
uint8_t v_tag_550_; 
lean_dec_ref(v_arg_405_);
lean_dec_ref(v_arg_386_);
v_tag_550_ = 1;
struct lean_results_1 _res = {v___y_525_, v_tag_550_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v___x_551_; 
lean_dec_ref(v___x_397_);
lean_dec_ref(v___x_395_);
lean_dec_ref(v___x_387_);
lean_dec_ref(v_arg_386_);
v___x_551_ = l_Lean_Meta_Sym_getNatValue_x3f(v_e_369_);
lean_dec_ref(v_e_369_);
if (lean_obj_tag(v___x_551_) == 1)
{
uint8_t v_tag_552_; 
v_tag_552_ = 0;
struct lean_results_1 _res = {v___x_551_, v_tag_552_};
return _res;
}
else
{
lean_object* v___x_553_; uint8_t v_tag_554_; 
lean_dec(v___x_551_);
v___x_553_ = lean_box(0);
v_tag_554_ = 0;
struct lean_results_1 _res = {v___x_553_, v_tag_554_};
return _res;
}
}
}
}
}
else
{
lean_object* v___y_555_; uint8_t v___y_556_; 
lean_dec_ref(v___x_387_);
lean_dec_ref(v_e_369_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore(v_arg_386_, v_a_370_, v_a_371_, v_a_372_, v_a_373_, v_a_374_, v_a_375_);
v___y_555_ = _res.v0;
v___y_556_ = _res.v1;
}
if (v___y_556_ == 0)
{
if (!lean_is_scalar(v___y_555_))
{
lean_object* v_val_557_; lean_object* v___x_559_; uint8_t v_isShared_560_; uint8_t v_isSharedCheck_567_; 
v_val_557_ = lean_ctor_get(v___y_555_, 0);
v_isSharedCheck_567_ = !lean_is_exclusive(v___y_555_);
if (v_isSharedCheck_567_ == 0)
{
v___x_559_ = v___y_555_;
v_isShared_560_ = v_isSharedCheck_567_;
goto v_resetjp_558_;
}
else
{
lean_inc(v_val_557_);
lean_dec(v___y_555_);
v___x_559_ = lean_box(0);
v_isShared_560_ = v_isSharedCheck_567_;
goto v_resetjp_558_;
}
v_resetjp_558_:
{
lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_564_; 
v___x_561_ = lean_unsigned_to_nat(1u);
v___x_562_ = lean_nat_add(v_val_557_, v___x_561_);
lean_dec(v_val_557_);
if (v_isShared_560_ == 0)
{
lean_ctor_set(v___x_559_, 0, v___x_562_);
v___x_564_ = v___x_559_;
goto v_reusejp_563_;
}
else
{
lean_object* v_reuseFailAlloc_566_; 
v_reuseFailAlloc_566_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_566_, 0, v___x_562_);
v___x_564_ = v_reuseFailAlloc_566_;
goto v_reusejp_563_;
}
v_reusejp_563_:
{
uint8_t v_tag_565_; 
v_tag_565_ = 0;
struct lean_results_1 _res = {v___x_564_, v_tag_565_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_555_, v___y_556_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_555_, v___y_556_};
return _res;
}
}
}
else
{
lean_object* v___y_568_; uint8_t v___y_569_; 
lean_dec_ref(v___x_387_);
lean_dec_ref(v_e_369_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore(v_arg_386_, v_a_370_, v_a_371_, v_a_372_, v_a_373_, v_a_374_, v_a_375_);
v___y_568_ = _res.v0;
v___y_569_ = _res.v1;
}
if (v___y_569_ == 0)
{
if (!lean_is_scalar(v___y_568_))
{
lean_object* v_val_572_; lean_object* v___x_574_; uint8_t v_isShared_575_; uint8_t v_isSharedCheck_581_; 
v_val_572_ = lean_ctor_get(v___y_568_, 0);
v_isSharedCheck_581_ = !lean_is_exclusive(v___y_568_);
if (v_isSharedCheck_581_ == 0)
{
v___x_574_ = v___y_568_;
v_isShared_575_ = v_isSharedCheck_581_;
goto v_resetjp_573_;
}
else
{
lean_inc(v_val_572_);
lean_dec(v___y_568_);
v___x_574_ = lean_box(0);
v_isShared_575_ = v_isSharedCheck_581_;
goto v_resetjp_573_;
}
v_resetjp_573_:
{
lean_object* v___x_576_; lean_object* v___x_578_; 
v___x_576_ = l_Int_toNat(v_val_572_);
lean_dec(v_val_572_);
if (v_isShared_575_ == 0)
{
lean_ctor_set(v___x_574_, 0, v___x_576_);
v___x_578_ = v___x_574_;
goto v_reusejp_577_;
}
else
{
lean_object* v_reuseFailAlloc_580_; 
v_reuseFailAlloc_580_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_580_, 0, v___x_576_);
v___x_578_ = v_reuseFailAlloc_580_;
goto v_reusejp_577_;
}
v_reusejp_577_:
{
uint8_t v_tag_579_; 
v_tag_579_ = 0;
struct lean_results_1 _res = {v___x_578_, v_tag_579_};
return _res;
}
}
}
else
{
lean_object* v___x_570_; uint8_t v_tag_571_; 
v___x_570_ = lean_box(0);
v_tag_571_ = 0;
struct lean_results_1 _res = {v___x_570_, v_tag_571_};
return _res;
}
}
else
{
uint8_t v_tag_582_; 
v_tag_582_ = 1;
struct lean_results_1 _res = {v___y_568_, v_tag_582_};
return _res;
}
}
}
else
{
lean_object* v___y_583_; uint8_t v___y_584_; 
lean_dec_ref(v___x_387_);
lean_dec_ref(v_e_369_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore(v_arg_386_, v_a_370_, v_a_371_, v_a_372_, v_a_373_, v_a_374_, v_a_375_);
v___y_583_ = _res.v0;
v___y_584_ = _res.v1;
}
if (v___y_584_ == 0)
{
if (!lean_is_scalar(v___y_583_))
{
lean_object* v_val_587_; lean_object* v___x_589_; uint8_t v_isShared_590_; uint8_t v_isSharedCheck_596_; 
v_val_587_ = lean_ctor_get(v___y_583_, 0);
v_isSharedCheck_596_ = !lean_is_exclusive(v___y_583_);
if (v_isSharedCheck_596_ == 0)
{
v___x_589_ = v___y_583_;
v_isShared_590_ = v_isSharedCheck_596_;
goto v_resetjp_588_;
}
else
{
lean_inc(v_val_587_);
lean_dec(v___y_583_);
v___x_589_ = lean_box(0);
v_isShared_590_ = v_isSharedCheck_596_;
goto v_resetjp_588_;
}
v_resetjp_588_:
{
lean_object* v___x_591_; lean_object* v___x_593_; 
v___x_591_ = lean_nat_abs(v_val_587_);
lean_dec(v_val_587_);
if (v_isShared_590_ == 0)
{
lean_ctor_set(v___x_589_, 0, v___x_591_);
v___x_593_ = v___x_589_;
goto v_reusejp_592_;
}
else
{
lean_object* v_reuseFailAlloc_595_; 
v_reuseFailAlloc_595_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_595_, 0, v___x_591_);
v___x_593_ = v_reuseFailAlloc_595_;
goto v_reusejp_592_;
}
v_reusejp_592_:
{
uint8_t v_tag_594_; 
v_tag_594_ = 0;
struct lean_results_1 _res = {v___x_593_, v_tag_594_};
return _res;
}
}
}
else
{
lean_object* v___x_585_; uint8_t v_tag_586_; 
v___x_585_ = lean_box(0);
v_tag_586_ = 0;
struct lean_results_1 _res = {v___x_585_, v_tag_586_};
return _res;
}
}
else
{
uint8_t v_tag_597_; 
v_tag_597_ = 1;
struct lean_results_1 _res = {v___y_583_, v_tag_597_};
return _res;
}
}
}
}
else
{
lean_object* v___x_598_; uint8_t v_tag_599_; 
lean_dec_ref(v___x_382_);
lean_dec_ref(v_e_369_);
v___x_598_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__31));
v_tag_599_ = 0;
struct lean_results_1 _res = {v___x_598_, v_tag_599_};
return _res;
}
}
else
{
uint8_t v_tag_600_; 
lean_dec_ref(v_e_369_);
v_tag_600_ = 1;
struct lean_results_1 _res = {v___y_380_, v_tag_600_};
return _res;
}
v___jp_377_:
{
lean_object* v___x_378_; uint8_t v_tag_379_; 
v___x_378_ = lean_box(0);
v_tag_379_ = 0;
struct lean_results_1 _res = {v___x_378_, v_tag_379_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___boxed(lean_object* v_e_601_, lean_object* v_a_602_, lean_object* v_a_603_, lean_object* v_a_604_, lean_object* v_a_605_, lean_object* v_a_606_, lean_object* v_a_607_, lean_object* v_a_608_){
_start:
{
lean_object* v_res_609_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore(v_e_601_, v_a_602_, v_a_603_, v_a_604_, v_a_605_, v_a_606_, v_a_607_);
v_res_609_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_609_, 0, _res.v0);
}
lean_dec(v_a_607_);
lean_dec_ref(v_a_606_);
lean_dec(v_a_605_);
lean_dec_ref(v_a_604_);
lean_dec(v_a_603_);
lean_dec_ref(v_a_602_);
return v_res_609_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore___boxed(lean_object* v_e_610_, lean_object* v_a_611_, lean_object* v_a_612_, lean_object* v_a_613_, lean_object* v_a_614_, lean_object* v_a_615_, lean_object* v_a_616_, lean_object* v_a_617_){
_start:
{
lean_object* v_res_618_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore(v_e_610_, v_a_611_, v_a_612_, v_a_613_, v_a_614_, v_a_615_, v_a_616_);
v_res_618_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_618_, 0, _res.v0);
}
lean_dec(v_a_616_);
lean_dec_ref(v_a_615_);
lean_dec(v_a_614_);
lean_dec_ref(v_a_613_);
lean_dec(v_a_612_);
lean_dec_ref(v_a_611_);
return v_res_618_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore_spec__1(lean_object* v_a_619_){
_start:
{
lean_object* v___x_620_; 
v___x_620_ = lean_nat_to_int(v_a_619_);
return v___x_620_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_evalNat_x3f(lean_object* v_e_621_, lean_object* v_a_622_, lean_object* v_a_623_, lean_object* v_a_624_, lean_object* v_a_625_, lean_object* v_a_626_, lean_object* v_a_627_){
_start:
{
return l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore(v_e_621_, v_a_622_, v_a_623_, v_a_624_, v_a_625_, v_a_626_, v_a_627_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_evalNat_x3f___boxed(lean_object* v_e_631_, lean_object* v_a_632_, lean_object* v_a_633_, lean_object* v_a_634_, lean_object* v_a_635_, lean_object* v_a_636_, lean_object* v_a_637_, lean_object* v_a_638_){
_start:
{
lean_object* v_res_639_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_evalNat_x3f(v_e_631_, v_a_632_, v_a_633_, v_a_634_, v_a_635_, v_a_636_, v_a_637_);
v_res_639_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_639_, 0, _res.v0);
}
lean_dec(v_a_637_);
lean_dec_ref(v_a_636_);
lean_dec(v_a_635_);
lean_dec_ref(v_a_634_);
lean_dec(v_a_633_);
lean_dec_ref(v_a_632_);
return v_res_639_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_evalInt_x3f(lean_object* v_e_640_, lean_object* v_a_641_, lean_object* v_a_642_, lean_object* v_a_643_, lean_object* v_a_644_, lean_object* v_a_645_, lean_object* v_a_646_){
_start:
{
return l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalIntCore(v_e_640_, v_a_641_, v_a_642_, v_a_643_, v_a_644_, v_a_645_, v_a_646_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_evalInt_x3f___boxed(lean_object* v_e_650_, lean_object* v_a_651_, lean_object* v_a_652_, lean_object* v_a_653_, lean_object* v_a_654_, lean_object* v_a_655_, lean_object* v_a_656_, lean_object* v_a_657_){
_start:
{
lean_object* v_res_658_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_evalInt_x3f(v_e_650_, v_a_651_, v_a_652_, v_a_653_, v_a_654_, v_a_655_, v_a_656_);
v_res_658_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_658_, 0, _res.v0);
}
lean_dec(v_a_656_);
lean_dec_ref(v_a_655_);
lean_dec(v_a_654_);
lean_dec_ref(v_a_653_);
lean_dec(v_a_652_);
lean_dec_ref(v_a_651_);
return v_res_658_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_isOffset_x3f(lean_object* v_e_659_, lean_object* v_a_660_, lean_object* v_a_661_, lean_object* v_a_662_, lean_object* v_a_663_, lean_object* v_a_664_, lean_object* v_a_665_){
_start:
{
lean_object* v___y_670_; uint8_t v___y_671_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_659_, v_a_663_);
v___y_670_ = _res.v0;
v___y_671_ = _res.v1;
}
if (v___y_671_ == 0)
{
lean_object* v___x_672_; uint8_t v___x_673_; 
v___x_672_ = l_Lean_Expr_cleanupAnnotations(v___y_670_);
lean_dec(v___y_670_);
v___x_673_ = l_Lean_Expr_isApp(v___x_672_);
if (v___x_673_ == 0)
{
lean_dec_ref(v___x_672_);
goto v___jp_667_;
}
else
{
lean_object* v_arg_674_; lean_object* v___x_675_; lean_object* v___x_676_; uint8_t v___x_677_; 
v_arg_674_ = lean_ctor_get(v___x_672_, 1);
lean_inc_ref(v_arg_674_);
v___x_675_ = l_Lean_Expr_appFnCleanup___redArg(v___x_672_);
lean_dec_ref(v___x_672_);
v___x_676_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__9));
v___x_677_ = l_Lean_Expr_isConstOf(v___x_675_, v___x_676_);
if (v___x_677_ == 0)
{
uint8_t v___x_678_; 
v___x_678_ = l_Lean_Expr_isApp(v___x_675_);
if (v___x_678_ == 0)
{
lean_dec_ref(v___x_675_);
lean_dec_ref(v_arg_674_);
goto v___jp_667_;
}
else
{
lean_object* v___x_679_; uint8_t v___x_680_; 
v___x_679_ = l_Lean_Expr_appFnCleanup___redArg(v___x_675_);
v___x_680_ = l_Lean_Expr_isApp(v___x_679_);
if (v___x_680_ == 0)
{
lean_dec_ref(v___x_679_);
lean_dec_ref(v___x_675_);
lean_dec_ref(v_arg_674_);
goto v___jp_667_;
}
else
{
lean_object* v___x_681_; uint8_t v___x_682_; 
v___x_681_ = l_Lean_Expr_appFnCleanup___redArg(v___x_679_);
v___x_682_ = l_Lean_Expr_isApp(v___x_681_);
if (v___x_682_ == 0)
{
lean_dec_ref(v___x_681_);
lean_dec_ref(v___x_679_);
lean_dec_ref(v___x_675_);
lean_dec_ref(v_arg_674_);
goto v___jp_667_;
}
else
{
lean_object* v___x_683_; uint8_t v___x_684_; 
v___x_683_ = l_Lean_Expr_appFnCleanup___redArg(v___x_681_);
lean_dec_ref(v___x_681_);
v___x_684_ = l_Lean_Expr_isApp(v___x_683_);
if (v___x_684_ == 0)
{
lean_dec_ref(v___x_683_);
lean_dec_ref(v___x_679_);
lean_dec_ref(v___x_675_);
lean_dec_ref(v_arg_674_);
goto v___jp_667_;
}
else
{
lean_object* v___x_685_; uint8_t v___x_686_; 
v___x_685_ = l_Lean_Expr_appFnCleanup___redArg(v___x_683_);
lean_dec_ref(v___x_683_);
v___x_686_ = l_Lean_Expr_isApp(v___x_685_);
if (v___x_686_ == 0)
{
lean_dec_ref(v___x_685_);
lean_dec_ref(v___x_679_);
lean_dec_ref(v___x_675_);
lean_dec_ref(v_arg_674_);
goto v___jp_667_;
}
else
{
lean_object* v___x_687_; lean_object* v___x_688_; uint8_t v___x_689_; 
v___x_687_ = l_Lean_Expr_appFnCleanup___redArg(v___x_685_);
lean_dec_ref(v___x_685_);
v___x_688_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore___closed__30));
v___x_689_ = l_Lean_Expr_isConstOf(v___x_687_, v___x_688_);
lean_dec_ref(v___x_687_);
if (v___x_689_ == 0)
{
lean_dec_ref(v___x_679_);
lean_dec_ref(v___x_675_);
lean_dec_ref(v_arg_674_);
goto v___jp_667_;
}
else
{
lean_object* v_arg_690_; lean_object* v_arg_691_; lean_object* v___y_692_; uint8_t v___y_693_; 
v_arg_690_ = lean_ctor_get(v___x_675_, 1);
lean_inc_ref(v_arg_690_);
lean_dec_ref(v___x_675_);
v_arg_691_ = lean_ctor_get(v___x_679_, 1);
lean_inc_ref(v_arg_691_);
lean_dec_ref(v___x_679_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHAddNat___redArg(v_arg_691_, v_a_663_);
v___y_692_ = _res.v0;
v___y_693_ = _res.v1;
}
if (v___y_693_ == 0)
{
uint8_t v___x_694_; 
v___x_694_ = lean_unbox(v___y_692_);
lean_dec(v___y_692_);
if (v___x_694_ == 0)
{
lean_object* v___x_695_; uint8_t v_tag_696_; 
lean_dec_ref(v_arg_690_);
lean_dec_ref(v_arg_674_);
v___x_695_ = lean_box(0);
v_tag_696_ = 0;
struct lean_results_1 _res = {v___x_695_, v_tag_696_};
return _res;
}
else
{
lean_object* v___y_697_; uint8_t v___y_698_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_evalNatCore(v_arg_674_, v_a_660_, v_a_661_, v_a_662_, v_a_663_, v_a_664_, v_a_665_);
v___y_697_ = _res.v0;
v___y_698_ = _res.v1;
}
if (v___y_698_ == 0)
{
if (!lean_is_scalar(v___y_697_))
{
lean_object* v_val_701_; lean_object* v___x_703_; uint8_t v_isShared_704_; uint8_t v_isSharedCheck_722_; 
v_val_701_ = lean_ctor_get(v___y_697_, 0);
v_isSharedCheck_722_ = !lean_is_exclusive(v___y_697_);
if (v_isSharedCheck_722_ == 0)
{
v___x_703_ = v___y_697_;
v_isShared_704_ = v_isSharedCheck_722_;
goto v_resetjp_702_;
}
else
{
lean_inc(v_val_701_);
lean_dec(v___y_697_);
v___x_703_ = lean_box(0);
v_isShared_704_ = v_isSharedCheck_722_;
goto v_resetjp_702_;
}
v_resetjp_702_:
{
lean_object* v___y_705_; uint8_t v___y_706_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_getOffset(v_arg_690_, v_a_660_, v_a_661_, v_a_662_, v_a_663_, v_a_664_, v_a_665_);
v___y_705_ = _res.v0;
v___y_706_ = _res.v1;
}
if (v___y_706_ == 0)
{
lean_object* v_fst_707_; lean_object* v_snd_708_; lean_object* v___x_710_; uint8_t v_isShared_711_; uint8_t v_isSharedCheck_720_; 
v_fst_707_ = lean_ctor_get(v___y_705_, 0);
v_snd_708_ = lean_ctor_get(v___y_705_, 1);
v_isSharedCheck_720_ = !lean_is_exclusive(v___y_705_);
if (v_isSharedCheck_720_ == 0)
{
v___x_710_ = v___y_705_;
v_isShared_711_ = v_isSharedCheck_720_;
goto v_resetjp_709_;
}
else
{
lean_inc(v_snd_708_);
lean_inc(v_fst_707_);
lean_dec(v___y_705_);
v___x_710_ = lean_box(0);
v_isShared_711_ = v_isSharedCheck_720_;
goto v_resetjp_709_;
}
v_resetjp_709_:
{
lean_object* v___x_712_; lean_object* v___x_714_; 
v___x_712_ = lean_nat_add(v_snd_708_, v_val_701_);
lean_dec(v_val_701_);
lean_dec(v_snd_708_);
if (v_isShared_711_ == 0)
{
lean_ctor_set(v___x_710_, 1, v___x_712_);
v___x_714_ = v___x_710_;
goto v_reusejp_713_;
}
else
{
lean_object* v_reuseFailAlloc_719_; 
v_reuseFailAlloc_719_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_719_, 0, v_fst_707_);
lean_ctor_set(v_reuseFailAlloc_719_, 1, v___x_712_);
v___x_714_ = v_reuseFailAlloc_719_;
goto v_reusejp_713_;
}
v_reusejp_713_:
{
lean_object* v___x_716_; 
if (v_isShared_704_ == 0)
{
lean_ctor_set(v___x_703_, 0, v___x_714_);
v___x_716_ = v___x_703_;
goto v_reusejp_715_;
}
else
{
lean_object* v_reuseFailAlloc_718_; 
v_reuseFailAlloc_718_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_718_, 0, v___x_714_);
v___x_716_ = v_reuseFailAlloc_718_;
goto v_reusejp_715_;
}
v_reusejp_715_:
{
uint8_t v_tag_717_; 
v_tag_717_ = 0;
struct lean_results_1 _res = {v___x_716_, v_tag_717_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_721_; 
lean_del_object(v___x_703_);
lean_dec(v_val_701_);
v_tag_721_ = 1;
struct lean_results_1 _res = {v___y_705_, v_tag_721_};
return _res;
}
}
}
else
{
lean_object* v___x_699_; uint8_t v_tag_700_; 
lean_dec_ref(v_arg_690_);
v___x_699_ = lean_box(0);
v_tag_700_ = 0;
struct lean_results_1 _res = {v___x_699_, v_tag_700_};
return _res;
}
}
else
{
uint8_t v_tag_723_; 
lean_dec_ref(v_arg_690_);
v_tag_723_ = 1;
struct lean_results_1 _res = {v___y_697_, v_tag_723_};
return _res;
}
}
}
else
{
uint8_t v_tag_724_; 
lean_dec_ref(v_arg_690_);
lean_dec_ref(v_arg_674_);
v_tag_724_ = 1;
struct lean_results_1 _res = {v___y_692_, v_tag_724_};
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
lean_object* v___y_725_; uint8_t v___y_726_; 
lean_dec_ref(v___x_675_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_getOffset(v_arg_674_, v_a_660_, v_a_661_, v_a_662_, v_a_663_, v_a_664_, v_a_665_);
v___y_725_ = _res.v0;
v___y_726_ = _res.v1;
}
if (v___y_726_ == 0)
{
lean_object* v_fst_727_; lean_object* v_snd_728_; lean_object* v___x_730_; uint8_t v_isShared_731_; uint8_t v_isSharedCheck_739_; 
v_fst_727_ = lean_ctor_get(v___y_725_, 0);
v_snd_728_ = lean_ctor_get(v___y_725_, 1);
v_isSharedCheck_739_ = !lean_is_exclusive(v___y_725_);
if (v_isSharedCheck_739_ == 0)
{
v___x_730_ = v___y_725_;
v_isShared_731_ = v_isSharedCheck_739_;
goto v_resetjp_729_;
}
else
{
lean_inc(v_snd_728_);
lean_inc(v_fst_727_);
lean_dec(v___y_725_);
v___x_730_ = lean_box(0);
v_isShared_731_ = v_isSharedCheck_739_;
goto v_resetjp_729_;
}
v_resetjp_729_:
{
lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_735_; 
v___x_732_ = lean_unsigned_to_nat(1u);
v___x_733_ = lean_nat_add(v_snd_728_, v___x_732_);
lean_dec(v_snd_728_);
if (v_isShared_731_ == 0)
{
lean_ctor_set(v___x_730_, 1, v___x_733_);
v___x_735_ = v___x_730_;
goto v_reusejp_734_;
}
else
{
lean_object* v_reuseFailAlloc_738_; 
v_reuseFailAlloc_738_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_738_, 0, v_fst_727_);
lean_ctor_set(v_reuseFailAlloc_738_, 1, v___x_733_);
v___x_735_ = v_reuseFailAlloc_738_;
goto v_reusejp_734_;
}
v_reusejp_734_:
{
lean_object* v___x_736_; uint8_t v_tag_737_; 
v___x_736_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_736_, 0, v___x_735_);
v_tag_737_ = 0;
struct lean_results_1 _res = {v___x_736_, v_tag_737_};
return _res;
}
}
}
else
{
uint8_t v_tag_740_; 
v_tag_740_ = 1;
struct lean_results_1 _res = {v___y_725_, v_tag_740_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_741_; 
v_tag_741_ = 1;
struct lean_results_1 _res = {v___y_670_, v_tag_741_};
return _res;
}
v___jp_667_:
{
lean_object* v___x_668_; uint8_t v_tag_669_; 
v___x_668_ = lean_box(0);
v_tag_669_ = 0;
struct lean_results_1 _res = {v___x_668_, v_tag_669_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_getOffset(lean_object* v_e_742_, lean_object* v_a_743_, lean_object* v_a_744_, lean_object* v_a_745_, lean_object* v_a_746_, lean_object* v_a_747_, lean_object* v_a_748_){
_start:
{
lean_object* v___y_750_; uint8_t v___y_751_; 
lean_inc_ref(v_e_742_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_isOffset_x3f(v_e_742_, v_a_743_, v_a_744_, v_a_745_, v_a_746_, v_a_747_, v_a_748_);
v___y_750_ = _res.v0;
v___y_751_ = _res.v1;
}
if (v___y_751_ == 0)
{
if (!lean_is_scalar(v___y_750_))
{
lean_object* v_val_755_; uint8_t v_tag_756_; 
lean_dec_ref(v_e_742_);
v_val_755_ = lean_ctor_get(v___y_750_, 0);
lean_inc(v_val_755_);
lean_dec_ref_known(v___y_750_, 1);
v_tag_756_ = 0;
struct lean_results_1 _res = {v_val_755_, v_tag_756_};
return _res;
}
else
{
lean_object* v___x_752_; lean_object* v___x_753_; uint8_t v_tag_754_; 
v___x_752_ = lean_unsigned_to_nat(0u);
v___x_753_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_753_, 0, v_e_742_);
lean_ctor_set(v___x_753_, 1, v___x_752_);
v_tag_754_ = 0;
struct lean_results_1 _res = {v___x_753_, v_tag_754_};
return _res;
}
}
else
{
uint8_t v_tag_757_; 
lean_dec_ref(v_e_742_);
v_tag_757_ = 1;
struct lean_results_1 _res = {v___y_750_, v_tag_757_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_getOffset___boxed(lean_object* v_e_758_, lean_object* v_a_759_, lean_object* v_a_760_, lean_object* v_a_761_, lean_object* v_a_762_, lean_object* v_a_763_, lean_object* v_a_764_, lean_object* v_a_765_){
_start:
{
lean_object* v_res_766_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_EvalNum_0__Lean_Meta_Sym_Arith_getOffset(v_e_758_, v_a_759_, v_a_760_, v_a_761_, v_a_762_, v_a_763_, v_a_764_);
v_res_766_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_766_, 0, _res.v0);
}
lean_dec(v_a_764_);
lean_dec_ref(v_a_763_);
lean_dec(v_a_762_);
lean_dec_ref(v_a_761_);
lean_dec(v_a_760_);
lean_dec_ref(v_a_759_);
return v_res_766_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_isOffset_x3f___boxed(lean_object* v_e_767_, lean_object* v_a_768_, lean_object* v_a_769_, lean_object* v_a_770_, lean_object* v_a_771_, lean_object* v_a_772_, lean_object* v_a_773_, lean_object* v_a_774_){
_start:
{
lean_object* v_res_775_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_isOffset_x3f(v_e_767_, v_a_768_, v_a_769_, v_a_770_, v_a_771_, v_a_772_, v_a_773_);
v_res_775_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_775_, 0, _res.v0);
}
lean_dec(v_a_773_);
lean_dec_ref(v_a_772_);
lean_dec(v_a_771_);
lean_dec_ref(v_a_770_);
lean_dec(v_a_769_);
lean_dec_ref(v_a_768_);
return v_res_775_;
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_Arith_Types(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_LitValues(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_IntInstTesters(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_NatInstTesters(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Sym_Arith_EvalNum(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Sym_Arith_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_LitValues(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_IntInstTesters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_NatInstTesters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Sym_Arith_EvalNum(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_Arith_Types(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_LitValues(uint8_t builtin);
lean_object* initialize_Lean_Meta_IntInstTesters(uint8_t builtin);
lean_object* initialize_Lean_Meta_NatInstTesters(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Sym_Arith_EvalNum(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sym_Arith_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_LitValues(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_IntInstTesters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_NatInstTesters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Arith_EvalNum(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Sym_Arith_EvalNum(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Sym_Arith_EvalNum(builtin);
}
#ifdef __cplusplus
}
#endif
