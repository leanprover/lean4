// Lean compiler output
// Module: Lean.Meta.Sym.Arith.SafePoly
// Imports: public import Lean.Meta.Sym.Arith.Types public import Lean.Meta.Sym.Arith.Poly public import Lean.Meta.Sym.SymM import Lean.Meta.Sym.Arith.EvalNum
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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Sym_Arith_checkExp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Int_pow(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_int_emod(lean_object*, lean_object*);
lean_object* lean_nat_abs(lean_object*);
lean_object* l_Lean_Grind_CommRing_Poly_ofMon(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getConfig___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_reportIssue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_Grind_CommRing_Poly_mulConstC(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Grind_CommRing_Poly_mulConst(lean_object*, lean_object*);
lean_object* lean_int_add(lean_object*, lean_object*);
lean_object* l_Lean_Grind_CommRing_Poly_addConstC(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Grind_CommRing_Poly_addConst(lean_object*, lean_object*);
uint8_t l_Lean_Grind_CommRing_Mon_grevlex(lean_object*, lean_object*);
uint8_t lean_int_dec_eq(lean_object*, lean_object*);
extern lean_object* l_Lean_maxRecDepthErrorMessage;
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Grind_CommRing_Poly_degree(lean_object*);
lean_object* l_Lean_Grind_CommRing_Poly_numTerms(lean_object*);
struct lean_results_1 l_Lean_Core_checkSystem(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Grind_CommRing_Poly_mulMon__nc(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Grind_CommRing_Poly_mulMonC__nc(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Grind_CommRing_Poly_mulMon(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Grind_CommRing_Poly_mulMonC(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_int_neg(lean_object*);
lean_object* l_Lean_Grind_CommRing_Poly_ofVar(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_PolyM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_PolyM_run___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_PolyM_run(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_PolyM_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_applyChar_spec__0(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_applyChar___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_applyChar___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_applyChar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_applyChar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "polynomial of degree "};
static const lean_object* l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__2;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 45, .m_capacity = 45, .m_length = 44, .m_data = " exceeds threshold `(sym.arith.maxDegree := "};
static const lean_object* l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__3 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__3_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__4;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ")`"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__5 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__5_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__6;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "polynomial with "};
static const lean_object* l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__7 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__7_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__8;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = " monomials exceeds threshold `(sym.arith.maxTerms := "};
static const lean_object* l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__9 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__9_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__10;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_SafePoly_addConst___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_SafePoly_addConst___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_SafePoly_addConst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_SafePoly_addConst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_SafePoly_mulConst___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_SafePoly_mulConst___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_SafePoly_mulConst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_SafePoly_mulConst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_SafePoly_mulMon___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_SafePoly_mulMon___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_SafePoly_mulMon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_SafePoly_mulMon___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "runtime"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore_spec__0___redArg___closed__0_value;
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "maxRecDepth"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore_spec__0___redArg___closed__1 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore_spec__0___redArg___closed__1_value;
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore_spec__0___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(2, 128, 123, 132, 117, 90, 116, 101)}};
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore_spec__0___redArg___closed__2_value_aux_0),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore_spec__0___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(88, 230, 219, 180, 63, 89, 202, 3)}};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore_spec__0___redArg___closed__2 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore_spec__0___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore_spec__0___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore_spec__0___redArg___closed__3;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore_spec__0___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore_spec__0___redArg___closed__4;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore_spec__0___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore_spec__0___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore___closed__0;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_SafePoly_combine(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_SafePoly_combine___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_mul_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "sym arith poly"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_mul_go___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_mul_go___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_mul_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_mul_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Sym_Arith_SafePoly_mul___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Arith_SafePoly_mul___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_SafePoly_mul(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_SafePoly_mul___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powComm___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powComm___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powComm___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powComm___closed__1;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powComm___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powComm___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powComm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powComm___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powNC(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powNC___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_SafePoly_pow(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_SafePoly_pow___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkExp_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkExp_x27___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkExp_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkExp_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_mkPowVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_mkPowVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_SafePoly_numNode___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_SafePoly_numNode___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_SafePoly_numNode(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_SafePoly_numNode___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powNode_numPow(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powNode_numPow___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_SafePoly_powNode(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_SafePoly_powNode___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_toPolyRing___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_toPolyRing___closed__0;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_toPolyRing(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_toPolyRing___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_toPolySemiring___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_toPolySemiring___closed__0;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_toPolySemiring(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_toPolySemiring___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_toPoly_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_toPoly_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_PolyM_run___redArg(lean_object* v_x_1_, lean_object* v_cfg_2_, lean_object* v_a_3_, lean_object* v_a_4_, lean_object* v_a_5_, lean_object* v_a_6_, lean_object* v_a_7_, lean_object* v_a_8_){
_start:
{
lean_object* v___x_10_; 
lean_inc(v_a_8_);
lean_inc_ref(v_a_7_);
lean_inc(v_a_6_);
lean_inc_ref(v_a_5_);
lean_inc(v_a_4_);
lean_inc_ref(v_a_3_);
v___x_10_ = lean_apply_8(v_x_1_, v_cfg_2_, v_a_3_, v_a_4_, v_a_5_, v_a_6_, v_a_7_, v_a_8_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_10_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_10_);
lean_dec_ref(v___x_10_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_PolyM_run___redArg___boxed(lean_object* v_x_11_, lean_object* v_cfg_12_, lean_object* v_a_13_, lean_object* v_a_14_, lean_object* v_a_15_, lean_object* v_a_16_, lean_object* v_a_17_, lean_object* v_a_18_, lean_object* v_a_19_){
_start:
{
lean_object* v_res_20_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_PolyM_run___redArg(v_x_11_, v_cfg_12_, v_a_13_, v_a_14_, v_a_15_, v_a_16_, v_a_17_, v_a_18_);
v_res_20_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_20_, 0, _res.v0);
}
lean_dec(v_a_18_);
lean_dec_ref(v_a_17_);
lean_dec(v_a_16_);
lean_dec_ref(v_a_15_);
lean_dec(v_a_14_);
lean_dec_ref(v_a_13_);
return v_res_20_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_PolyM_run(lean_object* v_00_u03b1_21_, lean_object* v_x_22_, lean_object* v_cfg_23_, lean_object* v_a_24_, lean_object* v_a_25_, lean_object* v_a_26_, lean_object* v_a_27_, lean_object* v_a_28_, lean_object* v_a_29_){
_start:
{
lean_object* v___x_31_; 
lean_inc(v_a_29_);
lean_inc_ref(v_a_28_);
lean_inc(v_a_27_);
lean_inc_ref(v_a_26_);
lean_inc(v_a_25_);
lean_inc_ref(v_a_24_);
v___x_31_ = lean_apply_8(v_x_22_, v_cfg_23_, v_a_24_, v_a_25_, v_a_26_, v_a_27_, v_a_28_, v_a_29_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_31_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_31_);
lean_dec_ref(v___x_31_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_PolyM_run___boxed(lean_object* v_00_u03b1_32_, lean_object* v_x_33_, lean_object* v_cfg_34_, lean_object* v_a_35_, lean_object* v_a_36_, lean_object* v_a_37_, lean_object* v_a_38_, lean_object* v_a_39_, lean_object* v_a_40_, lean_object* v_a_41_){
_start:
{
lean_object* v_res_42_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_PolyM_run(v_00_u03b1_32_, v_x_33_, v_cfg_34_, v_a_35_, v_a_36_, v_a_37_, v_a_38_, v_a_39_, v_a_40_);
v_res_42_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_42_, 0, _res.v0);
}
lean_dec(v_a_40_);
lean_dec_ref(v_a_39_);
lean_dec(v_a_38_);
lean_dec_ref(v_a_37_);
lean_dec(v_a_36_);
lean_dec_ref(v_a_35_);
return v_res_42_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_applyChar_spec__0(lean_object* v_a_43_){
_start:
{
lean_object* v___x_44_; 
v___x_44_ = lean_nat_to_int(v_a_43_);
return v___x_44_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_applyChar___redArg(lean_object* v_a_45_, lean_object* v_a_46_){
_start:
{
lean_object* v_char_x3f_48_; 
v_char_x3f_48_ = lean_ctor_get(v_a_46_, 0);
if (lean_obj_tag(v_char_x3f_48_) == 1)
{
lean_object* v_val_49_; lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_52_; uint8_t v_tag_53_; 
v_val_49_ = lean_ctor_get(v_char_x3f_48_, 0);
lean_inc(v_val_49_);
v___x_50_ = lean_nat_to_int(v_val_49_);
v___x_51_ = lean_int_emod(v_a_45_, v___x_50_);
lean_dec(v___x_50_);
lean_dec(v_a_45_);
v___x_52_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_52_, 0, v___x_51_);
v_tag_53_ = 0;
struct lean_results_1 _res = {v___x_52_, v_tag_53_};
return _res;
}
else
{
lean_object* v___x_54_; uint8_t v_tag_55_; 
v___x_54_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_54_, 0, v_a_45_);
v_tag_55_ = 0;
struct lean_results_1 _res = {v___x_54_, v_tag_55_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_applyChar___redArg___boxed(lean_object* v_a_56_, lean_object* v_a_57_, lean_object* v_a_58_){
_start:
{
lean_object* v_res_59_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_applyChar___redArg(v_a_56_, v_a_57_);
v_res_59_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_59_, 0, _res.v0);
}
lean_dec_ref(v_a_57_);
return v_res_59_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_applyChar(lean_object* v_a_60_, lean_object* v_a_61_, lean_object* v_a_62_, lean_object* v_a_63_, lean_object* v_a_64_, lean_object* v_a_65_, lean_object* v_a_66_, lean_object* v_a_67_){
_start:
{
return l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_applyChar___redArg(v_a_60_, v_a_61_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_applyChar___boxed(lean_object* v_a_71_, lean_object* v_a_72_, lean_object* v_a_73_, lean_object* v_a_74_, lean_object* v_a_75_, lean_object* v_a_76_, lean_object* v_a_77_, lean_object* v_a_78_, lean_object* v_a_79_){
_start:
{
lean_object* v_res_80_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_applyChar(v_a_71_, v_a_72_, v_a_73_, v_a_74_, v_a_75_, v_a_76_, v_a_77_, v_a_78_);
v_res_80_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_80_, 0, _res.v0);
}
lean_dec(v_a_78_);
lean_dec_ref(v_a_77_);
lean_dec(v_a_76_);
lean_dec_ref(v_a_75_);
lean_dec(v_a_74_);
lean_dec_ref(v_a_73_);
lean_dec_ref(v_a_72_);
return v_res_80_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__2(void){
_start:
{
lean_object* v___x_84_; lean_object* v___x_85_; 
v___x_84_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__1));
v___x_85_ = l_Lean_stringToMessageData(v___x_84_);
return v___x_85_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__4(void){
_start:
{
lean_object* v___x_87_; lean_object* v___x_88_; 
v___x_87_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__3));
v___x_88_ = l_Lean_stringToMessageData(v___x_87_);
return v___x_88_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__6(void){
_start:
{
lean_object* v___x_90_; lean_object* v___x_91_; 
v___x_90_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__5));
v___x_91_ = l_Lean_stringToMessageData(v___x_90_);
return v___x_91_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__8(void){
_start:
{
lean_object* v___x_93_; lean_object* v___x_94_; 
v___x_93_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__7));
v___x_94_ = l_Lean_stringToMessageData(v___x_93_);
return v___x_94_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__10(void){
_start:
{
lean_object* v___x_96_; lean_object* v___x_97_; 
v___x_96_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__9));
v___x_97_ = l_Lean_stringToMessageData(v___x_96_);
return v___x_97_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget(lean_object* v_p_98_, lean_object* v_a_99_, lean_object* v_a_100_, lean_object* v_a_101_, lean_object* v_a_102_, lean_object* v_a_103_, lean_object* v_a_104_, lean_object* v_a_105_){
_start:
{
lean_object* v_maxTerms_x3f_113_; lean_object* v_maxDegree_x3f_114_; lean_object* v___y_116_; lean_object* v___y_117_; lean_object* v___y_118_; lean_object* v___y_119_; lean_object* v___y_120_; lean_object* v___y_121_; 
v_maxTerms_x3f_113_ = lean_ctor_get(v_a_99_, 1);
v_maxDegree_x3f_114_ = lean_ctor_get(v_a_99_, 2);
if (lean_obj_tag(v_maxTerms_x3f_113_) == 1)
{
lean_object* v_val_149_; lean_object* v___x_150_; uint8_t v___x_151_; 
v_val_149_ = lean_ctor_get(v_maxTerms_x3f_113_, 0);
v___x_150_ = l_Lean_Grind_CommRing_Poly_numTerms(v_p_98_);
v___x_151_ = lean_nat_dec_lt(v_val_149_, v___x_150_);
if (v___x_151_ == 0)
{
lean_dec(v___x_150_);
v___y_116_ = v_a_100_;
v___y_117_ = v_a_101_;
v___y_118_ = v_a_102_;
v___y_119_ = v_a_103_;
v___y_120_ = v_a_104_;
v___y_121_ = v_a_105_;
goto v___jp_115_;
}
else
{
lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___y_165_; uint8_t v___y_166_; 
v___x_152_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__8, &l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__8_once, _init_l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__8);
v___x_153_ = l_Nat_reprFast(v___x_150_);
lean_dec(v___x_150_);
v___x_154_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_154_, 0, v___x_153_);
v___x_155_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_155_, 0, v___x_154_);
v___x_156_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_156_, 0, v___x_152_);
lean_ctor_set(v___x_156_, 1, v___x_155_);
v___x_157_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__10, &l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__10_once, _init_l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__10);
v___x_158_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_158_, 0, v___x_156_);
lean_ctor_set(v___x_158_, 1, v___x_157_);
v___x_159_ = l_Nat_reprFast(v_val_149_);
v___x_160_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_160_, 0, v___x_159_);
v___x_161_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_161_, 0, v___x_160_);
v___x_162_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_162_, 0, v___x_158_);
lean_ctor_set(v___x_162_, 1, v___x_161_);
v___x_163_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__6, &l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__6_once, _init_l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__6);
v___x_164_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_164_, 0, v___x_162_);
lean_ctor_set(v___x_164_, 1, v___x_163_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getConfig___redArg(v_a_100_);
v___y_165_ = _res.v0;
v___y_166_ = _res.v1;
}
if (v___y_166_ == 0)
{
uint8_t v_verbose_167_; 
v_verbose_167_ = lean_ctor_get_uint8(v___y_165_, 0);
lean_dec(v___y_165_);
if (v_verbose_167_ == 0)
{
lean_dec_ref_known(v___x_164_, 2);
goto v___jp_107_;
}
else
{
lean_object* v___y_168_; uint8_t v___y_169_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reportIssue(v___x_164_, v_a_100_, v_a_101_, v_a_102_, v_a_103_, v_a_104_, v_a_105_);
v___y_168_ = _res.v0;
v___y_169_ = _res.v1;
}
if (v___y_169_ == 0)
{
lean_dec(v___y_168_);
goto v___jp_107_;
}
else
{
uint8_t v_tag_170_; 
v_tag_170_ = 1;
struct lean_results_1 _res = {v___y_168_, v_tag_170_};
return _res;
}
}
}
else
{
uint8_t v_tag_171_; 
lean_dec_ref_known(v___x_164_, 2);
v_tag_171_ = 1;
struct lean_results_1 _res = {v___y_165_, v_tag_171_};
return _res;
}
}
}
else
{
v___y_116_ = v_a_100_;
v___y_117_ = v_a_101_;
v___y_118_ = v_a_102_;
v___y_119_ = v_a_103_;
v___y_120_ = v_a_104_;
v___y_121_ = v_a_105_;
goto v___jp_115_;
}
v___jp_107_:
{
lean_object* v___x_108_; uint8_t v_tag_109_; 
v___x_108_ = lean_box(0);
v_tag_109_ = 0;
struct lean_results_1 _res = {v___x_108_, v_tag_109_};
return _res;
}
v___jp_110_:
{
lean_object* v___x_111_; uint8_t v_tag_112_; 
v___x_111_ = lean_box(0);
v_tag_112_ = 0;
struct lean_results_1 _res = {v___x_111_, v_tag_112_};
return _res;
}
v___jp_115_:
{
if (lean_obj_tag(v_maxDegree_x3f_114_) == 1)
{
lean_object* v_val_122_; lean_object* v___x_123_; uint8_t v___x_124_; 
v_val_122_ = lean_ctor_get(v_maxDegree_x3f_114_, 0);
v___x_123_ = l_Lean_Grind_CommRing_Poly_degree(v_p_98_);
v___x_124_ = lean_nat_dec_lt(v_val_122_, v___x_123_);
if (v___x_124_ == 0)
{
lean_object* v___x_125_; uint8_t v_tag_126_; 
lean_dec(v___x_123_);
v___x_125_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__0));
v_tag_126_ = 0;
struct lean_results_1 _res = {v___x_125_, v_tag_126_};
return _res;
}
else
{
lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; lean_object* v___x_131_; lean_object* v___x_132_; lean_object* v___x_133_; lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v___x_136_; lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___y_140_; uint8_t v___y_141_; 
v___x_127_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__2, &l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__2_once, _init_l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__2);
v___x_128_ = l_Nat_reprFast(v___x_123_);
lean_dec(v___x_123_);
v___x_129_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_129_, 0, v___x_128_);
v___x_130_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_130_, 0, v___x_129_);
v___x_131_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_131_, 0, v___x_127_);
lean_ctor_set(v___x_131_, 1, v___x_130_);
v___x_132_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__4, &l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__4_once, _init_l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__4);
v___x_133_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_133_, 0, v___x_131_);
lean_ctor_set(v___x_133_, 1, v___x_132_);
v___x_134_ = l_Nat_reprFast(v_val_122_);
v___x_135_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_135_, 0, v___x_134_);
v___x_136_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_136_, 0, v___x_135_);
v___x_137_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_137_, 0, v___x_133_);
lean_ctor_set(v___x_137_, 1, v___x_136_);
v___x_138_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__6, &l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__6_once, _init_l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__6);
v___x_139_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_139_, 0, v___x_137_);
lean_ctor_set(v___x_139_, 1, v___x_138_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getConfig___redArg(v___y_116_);
v___y_140_ = _res.v0;
v___y_141_ = _res.v1;
}
if (v___y_141_ == 0)
{
uint8_t v_verbose_142_; 
v_verbose_142_ = lean_ctor_get_uint8(v___y_140_, 0);
lean_dec(v___y_140_);
if (v_verbose_142_ == 0)
{
lean_dec_ref_known(v___x_139_, 2);
goto v___jp_110_;
}
else
{
lean_object* v___y_143_; uint8_t v___y_144_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reportIssue(v___x_139_, v___y_116_, v___y_117_, v___y_118_, v___y_119_, v___y_120_, v___y_121_);
v___y_143_ = _res.v0;
v___y_144_ = _res.v1;
}
if (v___y_144_ == 0)
{
lean_dec(v___y_143_);
goto v___jp_110_;
}
else
{
uint8_t v_tag_145_; 
v_tag_145_ = 1;
struct lean_results_1 _res = {v___y_143_, v_tag_145_};
return _res;
}
}
}
else
{
uint8_t v_tag_146_; 
lean_dec_ref_known(v___x_139_, 2);
v_tag_146_ = 1;
struct lean_results_1 _res = {v___y_140_, v_tag_146_};
return _res;
}
}
}
else
{
lean_object* v___x_147_; uint8_t v_tag_148_; 
v___x_147_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__0));
v_tag_148_ = 0;
struct lean_results_1 _res = {v___x_147_, v_tag_148_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___boxed(lean_object* v_p_172_, lean_object* v_a_173_, lean_object* v_a_174_, lean_object* v_a_175_, lean_object* v_a_176_, lean_object* v_a_177_, lean_object* v_a_178_, lean_object* v_a_179_, lean_object* v_a_180_){
_start:
{
lean_object* v_res_181_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget(v_p_172_, v_a_173_, v_a_174_, v_a_175_, v_a_176_, v_a_177_, v_a_178_, v_a_179_);
v_res_181_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_181_, 0, _res.v0);
}
lean_dec(v_a_179_);
lean_dec_ref(v_a_178_);
lean_dec(v_a_177_);
lean_dec_ref(v_a_176_);
lean_dec(v_a_175_);
lean_dec_ref(v_a_174_);
lean_dec_ref(v_a_173_);
lean_dec_ref(v_p_172_);
return v_res_181_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_SafePoly_addConst___redArg(lean_object* v_p_182_, lean_object* v_k_183_, lean_object* v_a_184_){
_start:
{
lean_object* v_char_x3f_186_; 
v_char_x3f_186_ = lean_ctor_get(v_a_184_, 0);
if (lean_obj_tag(v_char_x3f_186_) == 1)
{
lean_object* v_val_187_; lean_object* v___x_188_; lean_object* v___x_189_; uint8_t v_tag_190_; 
v_val_187_ = lean_ctor_get(v_char_x3f_186_, 0);
lean_inc(v_val_187_);
v___x_188_ = l_Lean_Grind_CommRing_Poly_addConstC(v_p_182_, v_k_183_, v_val_187_);
v___x_189_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_189_, 0, v___x_188_);
v_tag_190_ = 0;
struct lean_results_1 _res = {v___x_189_, v_tag_190_};
return _res;
}
else
{
lean_object* v___x_191_; lean_object* v___x_192_; uint8_t v_tag_193_; 
v___x_191_ = l_Lean_Grind_CommRing_Poly_addConst(v_p_182_, v_k_183_);
v___x_192_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_192_, 0, v___x_191_);
v_tag_193_ = 0;
struct lean_results_1 _res = {v___x_192_, v_tag_193_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_SafePoly_addConst___redArg___boxed(lean_object* v_p_194_, lean_object* v_k_195_, lean_object* v_a_196_, lean_object* v_a_197_){
_start:
{
lean_object* v_res_198_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_SafePoly_addConst___redArg(v_p_194_, v_k_195_, v_a_196_);
v_res_198_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_198_, 0, _res.v0);
}
lean_dec_ref(v_a_196_);
lean_dec(v_k_195_);
return v_res_198_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_SafePoly_addConst(lean_object* v_p_199_, lean_object* v_k_200_, lean_object* v_a_201_, lean_object* v_a_202_, lean_object* v_a_203_, lean_object* v_a_204_, lean_object* v_a_205_, lean_object* v_a_206_, lean_object* v_a_207_){
_start:
{
return l_Lean_Meta_Sym_Arith_SafePoly_addConst___redArg(v_p_199_, v_k_200_, v_a_201_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_SafePoly_addConst___boxed(lean_object* v_p_211_, lean_object* v_k_212_, lean_object* v_a_213_, lean_object* v_a_214_, lean_object* v_a_215_, lean_object* v_a_216_, lean_object* v_a_217_, lean_object* v_a_218_, lean_object* v_a_219_, lean_object* v_a_220_){
_start:
{
lean_object* v_res_221_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_SafePoly_addConst(v_p_211_, v_k_212_, v_a_213_, v_a_214_, v_a_215_, v_a_216_, v_a_217_, v_a_218_, v_a_219_);
v_res_221_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_221_, 0, _res.v0);
}
lean_dec(v_a_219_);
lean_dec_ref(v_a_218_);
lean_dec(v_a_217_);
lean_dec_ref(v_a_216_);
lean_dec(v_a_215_);
lean_dec_ref(v_a_214_);
lean_dec_ref(v_a_213_);
lean_dec(v_k_212_);
return v_res_221_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_SafePoly_mulConst___redArg(lean_object* v_k_222_, lean_object* v_p_223_, lean_object* v_a_224_){
_start:
{
lean_object* v_char_x3f_226_; 
v_char_x3f_226_ = lean_ctor_get(v_a_224_, 0);
if (lean_obj_tag(v_char_x3f_226_) == 1)
{
lean_object* v_val_227_; lean_object* v___x_228_; lean_object* v___x_229_; uint8_t v_tag_230_; 
v_val_227_ = lean_ctor_get(v_char_x3f_226_, 0);
lean_inc(v_val_227_);
v___x_228_ = l_Lean_Grind_CommRing_Poly_mulConstC(v_k_222_, v_p_223_, v_val_227_);
v___x_229_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_229_, 0, v___x_228_);
v_tag_230_ = 0;
struct lean_results_1 _res = {v___x_229_, v_tag_230_};
return _res;
}
else
{
lean_object* v___x_231_; lean_object* v___x_232_; uint8_t v_tag_233_; 
v___x_231_ = l_Lean_Grind_CommRing_Poly_mulConst(v_k_222_, v_p_223_);
v___x_232_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_232_, 0, v___x_231_);
v_tag_233_ = 0;
struct lean_results_1 _res = {v___x_232_, v_tag_233_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_SafePoly_mulConst___redArg___boxed(lean_object* v_k_234_, lean_object* v_p_235_, lean_object* v_a_236_, lean_object* v_a_237_){
_start:
{
lean_object* v_res_238_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_SafePoly_mulConst___redArg(v_k_234_, v_p_235_, v_a_236_);
v_res_238_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_238_, 0, _res.v0);
}
lean_dec_ref(v_a_236_);
lean_dec(v_k_234_);
return v_res_238_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_SafePoly_mulConst(lean_object* v_k_239_, lean_object* v_p_240_, lean_object* v_a_241_, lean_object* v_a_242_, lean_object* v_a_243_, lean_object* v_a_244_, lean_object* v_a_245_, lean_object* v_a_246_, lean_object* v_a_247_){
_start:
{
return l_Lean_Meta_Sym_Arith_SafePoly_mulConst___redArg(v_k_239_, v_p_240_, v_a_241_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_SafePoly_mulConst___boxed(lean_object* v_k_251_, lean_object* v_p_252_, lean_object* v_a_253_, lean_object* v_a_254_, lean_object* v_a_255_, lean_object* v_a_256_, lean_object* v_a_257_, lean_object* v_a_258_, lean_object* v_a_259_, lean_object* v_a_260_){
_start:
{
lean_object* v_res_261_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_SafePoly_mulConst(v_k_251_, v_p_252_, v_a_253_, v_a_254_, v_a_255_, v_a_256_, v_a_257_, v_a_258_, v_a_259_);
v_res_261_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_261_, 0, _res.v0);
}
lean_dec(v_a_259_);
lean_dec_ref(v_a_258_);
lean_dec(v_a_257_);
lean_dec_ref(v_a_256_);
lean_dec(v_a_255_);
lean_dec_ref(v_a_254_);
lean_dec_ref(v_a_253_);
lean_dec(v_k_251_);
return v_res_261_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_SafePoly_mulMon___redArg(lean_object* v_k_262_, lean_object* v_m_263_, lean_object* v_p_264_, lean_object* v_a_265_){
_start:
{
uint8_t v_commutative_267_; 
v_commutative_267_ = lean_ctor_get_uint8(v_a_265_, sizeof(void*)*3 + 1);
if (v_commutative_267_ == 0)
{
lean_object* v_char_x3f_268_; 
v_char_x3f_268_ = lean_ctor_get(v_a_265_, 0);
if (!lean_is_scalar(v_char_x3f_268_))
{
lean_object* v_val_272_; lean_object* v___x_273_; lean_object* v___x_274_; uint8_t v_tag_275_; 
v_val_272_ = lean_ctor_get(v_char_x3f_268_, 0);
lean_inc(v_val_272_);
v___x_273_ = l_Lean_Grind_CommRing_Poly_mulMonC__nc(v_k_262_, v_m_263_, v_p_264_, v_val_272_);
v___x_274_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_274_, 0, v___x_273_);
v_tag_275_ = 0;
struct lean_results_1 _res = {v___x_274_, v_tag_275_};
return _res;
}
else
{
lean_object* v___x_269_; lean_object* v___x_270_; uint8_t v_tag_271_; 
v___x_269_ = l_Lean_Grind_CommRing_Poly_mulMon__nc(v_k_262_, v_m_263_, v_p_264_);
v___x_270_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_270_, 0, v___x_269_);
v_tag_271_ = 0;
struct lean_results_1 _res = {v___x_270_, v_tag_271_};
return _res;
}
}
else
{
lean_object* v_char_x3f_276_; 
v_char_x3f_276_ = lean_ctor_get(v_a_265_, 0);
if (!lean_is_scalar(v_char_x3f_276_))
{
lean_object* v_val_280_; lean_object* v___x_281_; lean_object* v___x_282_; uint8_t v_tag_283_; 
v_val_280_ = lean_ctor_get(v_char_x3f_276_, 0);
lean_inc(v_val_280_);
v___x_281_ = l_Lean_Grind_CommRing_Poly_mulMonC(v_k_262_, v_m_263_, v_p_264_, v_val_280_);
v___x_282_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_282_, 0, v___x_281_);
v_tag_283_ = 0;
struct lean_results_1 _res = {v___x_282_, v_tag_283_};
return _res;
}
else
{
lean_object* v___x_277_; lean_object* v___x_278_; uint8_t v_tag_279_; 
v___x_277_ = l_Lean_Grind_CommRing_Poly_mulMon(v_k_262_, v_m_263_, v_p_264_);
v___x_278_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_278_, 0, v___x_277_);
v_tag_279_ = 0;
struct lean_results_1 _res = {v___x_278_, v_tag_279_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_SafePoly_mulMon___redArg___boxed(lean_object* v_k_284_, lean_object* v_m_285_, lean_object* v_p_286_, lean_object* v_a_287_, lean_object* v_a_288_){
_start:
{
lean_object* v_res_289_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_SafePoly_mulMon___redArg(v_k_284_, v_m_285_, v_p_286_, v_a_287_);
v_res_289_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_289_, 0, _res.v0);
}
lean_dec_ref(v_a_287_);
lean_dec(v_k_284_);
return v_res_289_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_SafePoly_mulMon(lean_object* v_k_290_, lean_object* v_m_291_, lean_object* v_p_292_, lean_object* v_a_293_, lean_object* v_a_294_, lean_object* v_a_295_, lean_object* v_a_296_, lean_object* v_a_297_, lean_object* v_a_298_, lean_object* v_a_299_){
_start:
{
return l_Lean_Meta_Sym_Arith_SafePoly_mulMon___redArg(v_k_290_, v_m_291_, v_p_292_, v_a_293_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_SafePoly_mulMon___boxed(lean_object* v_k_303_, lean_object* v_m_304_, lean_object* v_p_305_, lean_object* v_a_306_, lean_object* v_a_307_, lean_object* v_a_308_, lean_object* v_a_309_, lean_object* v_a_310_, lean_object* v_a_311_, lean_object* v_a_312_, lean_object* v_a_313_){
_start:
{
lean_object* v_res_314_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_SafePoly_mulMon(v_k_303_, v_m_304_, v_p_305_, v_a_306_, v_a_307_, v_a_308_, v_a_309_, v_a_310_, v_a_311_, v_a_312_);
v_res_314_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_314_, 0, _res.v0);
}
lean_dec(v_a_312_);
lean_dec_ref(v_a_311_);
lean_dec(v_a_310_);
lean_dec_ref(v_a_309_);
lean_dec(v_a_308_);
lean_dec_ref(v_a_307_);
lean_dec_ref(v_a_306_);
lean_dec(v_k_303_);
return v_res_314_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_320_; lean_object* v___x_321_; 
v___x_320_ = l_Lean_maxRecDepthErrorMessage;
v___x_321_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_321_, 0, v___x_320_);
return v___x_321_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore_spec__0___redArg___closed__4(void){
_start:
{
lean_object* v___x_322_; lean_object* v___x_323_; 
v___x_322_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore_spec__0___redArg___closed__3, &l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore_spec__0___redArg___closed__3_once, _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore_spec__0___redArg___closed__3);
v___x_323_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_323_, 0, v___x_322_);
return v___x_323_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore_spec__0___redArg___closed__5(void){
_start:
{
lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_326_; 
v___x_324_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore_spec__0___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore_spec__0___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore_spec__0___redArg___closed__4);
v___x_325_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore_spec__0___redArg___closed__2));
v___x_326_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_326_, 0, v___x_325_);
lean_ctor_set(v___x_326_, 1, v___x_324_);
return v___x_326_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore_spec__0___redArg(lean_object* v_ref_327_){
_start:
{
lean_object* v___x_329_; lean_object* v___x_330_; uint8_t v_tag_331_; 
v___x_329_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore_spec__0___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore_spec__0___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore_spec__0___redArg___closed__5);
v___x_330_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_330_, 0, v_ref_327_);
lean_ctor_set(v___x_330_, 1, v___x_329_);
v_tag_331_ = 1;
struct lean_results_1 _res = {v___x_330_, v_tag_331_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore_spec__0___redArg___boxed(lean_object* v_ref_332_, lean_object* v___y_333_){
_start:
{
lean_object* v_res_334_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore_spec__0___redArg(v_ref_332_);
v_res_334_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_334_, 0, _res.v0);
}
return v_res_334_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore_spec__0(lean_object* v_00_u03b1_335_, lean_object* v_ref_336_, lean_object* v___y_337_, lean_object* v___y_338_, lean_object* v___y_339_, lean_object* v___y_340_, lean_object* v___y_341_, lean_object* v___y_342_, lean_object* v___y_343_){
_start:
{
return l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore_spec__0___redArg(v_ref_336_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore_spec__0___boxed(lean_object* v_00_u03b1_347_, lean_object* v_ref_348_, lean_object* v___y_349_, lean_object* v___y_350_, lean_object* v___y_351_, lean_object* v___y_352_, lean_object* v___y_353_, lean_object* v___y_354_, lean_object* v___y_355_, lean_object* v___y_356_){
_start:
{
lean_object* v_res_357_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore_spec__0(v_00_u03b1_347_, v_ref_348_, v___y_349_, v___y_350_, v___y_351_, v___y_352_, v___y_353_, v___y_354_, v___y_355_);
v_res_357_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_357_, 0, _res.v0);
}
lean_dec(v___y_355_);
lean_dec_ref(v___y_354_);
lean_dec(v___y_353_);
lean_dec_ref(v___y_352_);
lean_dec(v___y_351_);
lean_dec_ref(v___y_350_);
lean_dec_ref(v___y_349_);
return v_res_357_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore___closed__0(void){
_start:
{
lean_object* v___x_358_; lean_object* v___x_359_; 
v___x_358_ = lean_unsigned_to_nat(0u);
v___x_359_ = lean_nat_to_int(v___x_358_);
return v___x_359_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore(lean_object* v_p_u2081_360_, lean_object* v_p_u2082_361_, lean_object* v_a_362_, lean_object* v_a_363_, lean_object* v_a_364_, lean_object* v_a_365_, lean_object* v_a_366_, lean_object* v_a_367_, lean_object* v_a_368_){
_start:
{
lean_object* v_toCold_370_; lean_object* v_currRecDepth_371_; lean_object* v_ref_372_; uint16_t v_optionFlags_373_; uint8_t v_suppressElabErrors_374_; uint8_t v_checkDeprecated_375_; uint8_t v_isRecordingDeps_376_; lean_object* v_maxRecDepth_492_; lean_object* v___x_493_; uint8_t v___x_494_; 
v_toCold_370_ = lean_ctor_get(v_a_367_, 0);
lean_inc_ref(v_toCold_370_);
v_currRecDepth_371_ = lean_ctor_get(v_a_367_, 1);
lean_inc(v_currRecDepth_371_);
v_ref_372_ = lean_ctor_get(v_a_367_, 2);
lean_inc(v_ref_372_);
v_optionFlags_373_ = lean_ctor_get_uint16(v_a_367_, sizeof(void*)*3);
v_suppressElabErrors_374_ = lean_ctor_get_uint8(v_a_367_, sizeof(void*)*3 + 2);
v_checkDeprecated_375_ = lean_ctor_get_uint8(v_a_367_, sizeof(void*)*3 + 3);
v_isRecordingDeps_376_ = lean_ctor_get_uint8(v_a_367_, sizeof(void*)*3 + 4);
lean_dec_ref(v_a_367_);
v_maxRecDepth_492_ = lean_ctor_get(v_toCold_370_, 3);
v___x_493_ = lean_unsigned_to_nat(0u);
v___x_494_ = lean_nat_dec_eq(v_maxRecDepth_492_, v___x_493_);
if (v___x_494_ == 0)
{
uint8_t v___x_495_; 
v___x_495_ = lean_nat_dec_eq(v_currRecDepth_371_, v_maxRecDepth_492_);
if (v___x_495_ == 0)
{
goto v___jp_377_;
}
else
{
lean_dec(v_currRecDepth_371_);
lean_dec_ref(v_toCold_370_);
lean_dec_ref(v_p_u2082_361_);
lean_dec_ref(v_p_u2081_360_);
return l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore_spec__0___redArg(v_ref_372_);
}
}
else
{
goto v___jp_377_;
}
v___jp_377_:
{
if (lean_ptr_tag(v_p_u2081_360_) == 0)
{
lean_dec(v_ref_372_);
lean_dec(v_currRecDepth_371_);
lean_dec_ref(v_toCold_370_);
if (lean_ptr_tag(v_p_u2082_361_) == 0)
{
lean_object* v_k_378_; lean_object* v_k_379_; lean_object* v___x_381_; uint8_t v_isShared_382_; uint8_t v_isSharedCheck_401_; 
v_k_378_ = lean_ctor_get(v_p_u2081_360_, 0);
lean_inc(v_k_378_);
lean_dec_ref_known(v_p_u2081_360_, 1);
v_k_379_ = lean_ctor_get(v_p_u2082_361_, 0);
v_isSharedCheck_401_ = !lean_is_exclusive(v_p_u2082_361_);
if (v_isSharedCheck_401_ == 0)
{
v___x_381_ = v_p_u2082_361_;
v_isShared_382_ = v_isSharedCheck_401_;
goto v_resetjp_380_;
}
else
{
lean_inc(v_k_379_);
lean_dec(v_p_u2082_361_);
v___x_381_ = lean_box(0);
v_isShared_382_ = v_isSharedCheck_401_;
goto v_resetjp_380_;
}
v_resetjp_380_:
{
lean_object* v___x_383_; lean_object* v___y_384_; uint8_t v___y_385_; 
v___x_383_ = lean_int_add(v_k_378_, v_k_379_);
lean_dec(v_k_379_);
lean_dec(v_k_378_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_applyChar___redArg(v___x_383_, v_a_362_);
v___y_384_ = _res.v0;
v___y_385_ = _res.v1;
}
if (v___y_385_ == 0)
{
if (!lean_is_scalar(v___y_384_))
{
lean_object* v_val_388_; lean_object* v___x_390_; uint8_t v_isShared_391_; uint8_t v_isSharedCheck_399_; 
v_val_388_ = lean_ctor_get(v___y_384_, 0);
v_isSharedCheck_399_ = !lean_is_exclusive(v___y_384_);
if (v_isSharedCheck_399_ == 0)
{
v___x_390_ = v___y_384_;
v_isShared_391_ = v_isSharedCheck_399_;
goto v_resetjp_389_;
}
else
{
lean_inc(v_val_388_);
lean_dec(v___y_384_);
v___x_390_ = lean_box(0);
v_isShared_391_ = v_isSharedCheck_399_;
goto v_resetjp_389_;
}
v_resetjp_389_:
{
lean_object* v___x_393_; 
if (v_isShared_382_ == 0)
{
lean_ctor_set(v___x_381_, 0, v_val_388_);
v___x_393_ = v___x_381_;
goto v_reusejp_392_;
}
else
{
lean_object* v_reuseFailAlloc_398_; 
v_reuseFailAlloc_398_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_398_, 0, v_val_388_);
v___x_393_ = v_reuseFailAlloc_398_;
goto v_reusejp_392_;
}
v_reusejp_392_:
{
lean_object* v___x_395_; 
if (v_isShared_391_ == 0)
{
lean_ctor_set(v___x_390_, 0, v___x_393_);
v___x_395_ = v___x_390_;
goto v_reusejp_394_;
}
else
{
lean_object* v_reuseFailAlloc_397_; 
v_reuseFailAlloc_397_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_397_, 0, v___x_393_);
v___x_395_ = v_reuseFailAlloc_397_;
goto v_reusejp_394_;
}
v_reusejp_394_:
{
uint8_t v_tag_396_; 
v_tag_396_ = 0;
struct lean_results_1 _res = {v___x_395_, v_tag_396_};
return _res;
}
}
}
}
else
{
lean_object* v___x_386_; uint8_t v_tag_387_; 
lean_del_object(v___x_381_);
v___x_386_ = lean_box(0);
v_tag_387_ = 0;
struct lean_results_1 _res = {v___x_386_, v_tag_387_};
return _res;
}
}
else
{
uint8_t v_tag_400_; 
lean_del_object(v___x_381_);
v_tag_400_ = 1;
struct lean_results_1 _res = {v___y_384_, v_tag_400_};
return _res;
}
}
}
else
{
lean_object* v_k_402_; lean_object* v___y_403_; uint8_t v___y_404_; 
v_k_402_ = lean_ctor_get(v_p_u2081_360_, 0);
lean_inc(v_k_402_);
lean_dec_ref_known(v_p_u2081_360_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_SafePoly_addConst___redArg(v_p_u2082_361_, v_k_402_, v_a_362_);
v___y_403_ = _res.v0;
v___y_404_ = _res.v1;
}
lean_dec(v_k_402_);
struct lean_results_1 _res = {v___y_403_, v___y_404_};
return _res;
}
}
else
{
if (lean_ptr_tag(v_p_u2082_361_) == 0)
{
lean_object* v_k_405_; lean_object* v___y_406_; uint8_t v___y_407_; 
lean_dec(v_ref_372_);
lean_dec(v_currRecDepth_371_);
lean_dec_ref(v_toCold_370_);
v_k_405_ = lean_ctor_get(v_p_u2082_361_, 0);
lean_inc(v_k_405_);
lean_dec_ref_known(v_p_u2082_361_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_SafePoly_addConst___redArg(v_p_u2081_360_, v_k_405_, v_a_362_);
v___y_406_ = _res.v0;
v___y_407_ = _res.v1;
}
lean_dec(v_k_405_);
struct lean_results_1 _res = {v___y_406_, v___y_407_};
return _res;
}
else
{
lean_object* v_k_408_; lean_object* v_v_409_; lean_object* v_p_410_; lean_object* v_k_411_; lean_object* v_v_412_; lean_object* v_p_413_; lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; uint8_t v___x_417_; 
v_k_408_ = lean_ctor_get(v_p_u2081_360_, 0);
v_v_409_ = lean_ctor_get(v_p_u2081_360_, 1);
v_p_410_ = lean_ctor_get(v_p_u2081_360_, 2);
v_k_411_ = lean_ctor_get(v_p_u2082_361_, 0);
v_v_412_ = lean_ctor_get(v_p_u2082_361_, 1);
v_p_413_ = lean_ctor_get(v_p_u2082_361_, 2);
v___x_414_ = lean_unsigned_to_nat(1u);
v___x_415_ = lean_nat_add(v_currRecDepth_371_, v___x_414_);
lean_dec(v_currRecDepth_371_);
v___x_416_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_416_, 0, v_toCold_370_);
lean_ctor_set(v___x_416_, 1, v___x_415_);
lean_ctor_set(v___x_416_, 2, v_ref_372_);
lean_ctor_set_uint16(v___x_416_, sizeof(void*)*3, v_optionFlags_373_);
lean_ctor_set_uint8(v___x_416_, sizeof(void*)*3 + 2, v_suppressElabErrors_374_);
lean_ctor_set_uint8(v___x_416_, sizeof(void*)*3 + 3, v_checkDeprecated_375_);
lean_ctor_set_uint8(v___x_416_, sizeof(void*)*3 + 4, v_isRecordingDeps_376_);
v___x_417_ = l_Lean_Grind_CommRing_Mon_grevlex(v_v_409_, v_v_412_);
switch(v___x_417_)
{
case 0:
{
lean_object* v___x_419_; uint8_t v_isShared_420_; uint8_t v_isSharedCheck_435_; 
lean_inc_ref(v_p_413_);
lean_inc(v_v_412_);
lean_inc(v_k_411_);
v_isSharedCheck_435_ = !lean_is_exclusive(v_p_u2082_361_);
if (v_isSharedCheck_435_ == 0)
{
lean_object* v_unused_436_; lean_object* v_unused_437_; lean_object* v_unused_438_; 
v_unused_436_ = lean_ctor_get(v_p_u2082_361_, 2);
lean_dec(v_unused_436_);
v_unused_437_ = lean_ctor_get(v_p_u2082_361_, 1);
lean_dec(v_unused_437_);
v_unused_438_ = lean_ctor_get(v_p_u2082_361_, 0);
lean_dec(v_unused_438_);
v___x_419_ = v_p_u2082_361_;
v_isShared_420_ = v_isSharedCheck_435_;
goto v_resetjp_418_;
}
else
{
lean_dec(v_p_u2082_361_);
v___x_419_ = lean_box(0);
v_isShared_420_ = v_isSharedCheck_435_;
goto v_resetjp_418_;
}
v_resetjp_418_:
{
lean_object* v___y_421_; uint8_t v___y_422_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore(v_p_u2081_360_, v_p_413_, v_a_362_, v_a_363_, v_a_364_, v_a_365_, v_a_366_, v___x_416_, v_a_368_);
v___y_421_ = _res.v0;
v___y_422_ = _res.v1;
}
if (v___y_422_ == 0)
{
if (!lean_is_scalar(v___y_421_))
{
lean_object* v_val_423_; lean_object* v___x_425_; uint8_t v_isShared_426_; uint8_t v_isSharedCheck_434_; 
v_val_423_ = lean_ctor_get(v___y_421_, 0);
v_isSharedCheck_434_ = !lean_is_exclusive(v___y_421_);
if (v_isSharedCheck_434_ == 0)
{
v___x_425_ = v___y_421_;
v_isShared_426_ = v_isSharedCheck_434_;
goto v_resetjp_424_;
}
else
{
lean_inc(v_val_423_);
lean_dec(v___y_421_);
v___x_425_ = lean_box(0);
v_isShared_426_ = v_isSharedCheck_434_;
goto v_resetjp_424_;
}
v_resetjp_424_:
{
lean_object* v___x_428_; 
if (v_isShared_420_ == 0)
{
lean_ctor_set(v___x_419_, 2, v_val_423_);
v___x_428_ = v___x_419_;
goto v_reusejp_427_;
}
else
{
lean_object* v_reuseFailAlloc_433_; 
v_reuseFailAlloc_433_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_433_, 0, v_k_411_);
lean_ctor_set(v_reuseFailAlloc_433_, 1, v_v_412_);
lean_ctor_set(v_reuseFailAlloc_433_, 2, v_val_423_);
v___x_428_ = v_reuseFailAlloc_433_;
goto v_reusejp_427_;
}
v_reusejp_427_:
{
lean_object* v___x_430_; 
if (v_isShared_426_ == 0)
{
lean_ctor_set(v___x_425_, 0, v___x_428_);
v___x_430_ = v___x_425_;
goto v_reusejp_429_;
}
else
{
lean_object* v_reuseFailAlloc_432_; 
v_reuseFailAlloc_432_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_432_, 0, v___x_428_);
v___x_430_ = v_reuseFailAlloc_432_;
goto v_reusejp_429_;
}
v_reusejp_429_:
{
uint8_t v_tag_431_; 
v_tag_431_ = 0;
struct lean_results_1 _res = {v___x_430_, v_tag_431_};
return _res;
}
}
}
}
else
{
lean_del_object(v___x_419_);
lean_dec(v_v_412_);
lean_dec(v_k_411_);
struct lean_results_1 _res = {v___y_421_, v___y_422_};
return _res;
}
}
else
{
lean_del_object(v___x_419_);
lean_dec(v_v_412_);
lean_dec(v_k_411_);
struct lean_results_1 _res = {v___y_421_, v___y_422_};
return _res;
}
}
}
case 1:
{
lean_object* v___x_440_; uint8_t v_isShared_441_; uint8_t v_isSharedCheck_467_; 
lean_inc_ref(v_p_413_);
lean_inc(v_k_411_);
lean_inc_ref(v_p_410_);
lean_inc(v_v_409_);
lean_inc(v_k_408_);
lean_dec_ref_known(v_p_u2081_360_, 3);
v_isSharedCheck_467_ = !lean_is_exclusive(v_p_u2082_361_);
if (v_isSharedCheck_467_ == 0)
{
lean_object* v_unused_468_; lean_object* v_unused_469_; lean_object* v_unused_470_; 
v_unused_468_ = lean_ctor_get(v_p_u2082_361_, 2);
lean_dec(v_unused_468_);
v_unused_469_ = lean_ctor_get(v_p_u2082_361_, 1);
lean_dec(v_unused_469_);
v_unused_470_ = lean_ctor_get(v_p_u2082_361_, 0);
lean_dec(v_unused_470_);
v___x_440_ = v_p_u2082_361_;
v_isShared_441_ = v_isSharedCheck_467_;
goto v_resetjp_439_;
}
else
{
lean_dec(v_p_u2082_361_);
v___x_440_ = lean_box(0);
v_isShared_441_ = v_isSharedCheck_467_;
goto v_resetjp_439_;
}
v_resetjp_439_:
{
lean_object* v___x_442_; lean_object* v___y_443_; uint8_t v___y_444_; 
v___x_442_ = lean_int_add(v_k_408_, v_k_411_);
lean_dec(v_k_411_);
lean_dec(v_k_408_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_applyChar___redArg(v___x_442_, v_a_362_);
v___y_443_ = _res.v0;
v___y_444_ = _res.v1;
}
if (v___y_444_ == 0)
{
if (!lean_is_scalar(v___y_443_))
{
lean_object* v_val_447_; lean_object* v___x_448_; uint8_t v___x_449_; 
v_val_447_ = lean_ctor_get(v___y_443_, 0);
lean_inc(v_val_447_);
lean_dec_ref_known(v___y_443_, 1);
v___x_448_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore___closed__0, &l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore___closed__0);
v___x_449_ = lean_int_dec_eq(v_val_447_, v___x_448_);
if (v___x_449_ == 0)
{
lean_object* v___y_450_; uint8_t v___y_451_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore(v_p_410_, v_p_413_, v_a_362_, v_a_363_, v_a_364_, v_a_365_, v_a_366_, v___x_416_, v_a_368_);
v___y_450_ = _res.v0;
v___y_451_ = _res.v1;
}
if (v___y_451_ == 0)
{
if (!lean_is_scalar(v___y_450_))
{
lean_object* v_val_452_; lean_object* v___x_454_; uint8_t v_isShared_455_; uint8_t v_isSharedCheck_463_; 
v_val_452_ = lean_ctor_get(v___y_450_, 0);
v_isSharedCheck_463_ = !lean_is_exclusive(v___y_450_);
if (v_isSharedCheck_463_ == 0)
{
v___x_454_ = v___y_450_;
v_isShared_455_ = v_isSharedCheck_463_;
goto v_resetjp_453_;
}
else
{
lean_inc(v_val_452_);
lean_dec(v___y_450_);
v___x_454_ = lean_box(0);
v_isShared_455_ = v_isSharedCheck_463_;
goto v_resetjp_453_;
}
v_resetjp_453_:
{
lean_object* v___x_457_; 
if (v_isShared_441_ == 0)
{
lean_ctor_set(v___x_440_, 2, v_val_452_);
lean_ctor_set(v___x_440_, 1, v_v_409_);
lean_ctor_set(v___x_440_, 0, v_val_447_);
v___x_457_ = v___x_440_;
goto v_reusejp_456_;
}
else
{
lean_object* v_reuseFailAlloc_462_; 
v_reuseFailAlloc_462_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_462_, 0, v_val_447_);
lean_ctor_set(v_reuseFailAlloc_462_, 1, v_v_409_);
lean_ctor_set(v_reuseFailAlloc_462_, 2, v_val_452_);
v___x_457_ = v_reuseFailAlloc_462_;
goto v_reusejp_456_;
}
v_reusejp_456_:
{
lean_object* v___x_459_; 
if (v_isShared_455_ == 0)
{
lean_ctor_set(v___x_454_, 0, v___x_457_);
v___x_459_ = v___x_454_;
goto v_reusejp_458_;
}
else
{
lean_object* v_reuseFailAlloc_461_; 
v_reuseFailAlloc_461_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_461_, 0, v___x_457_);
v___x_459_ = v_reuseFailAlloc_461_;
goto v_reusejp_458_;
}
v_reusejp_458_:
{
uint8_t v_tag_460_; 
v_tag_460_ = 0;
struct lean_results_1 _res = {v___x_459_, v_tag_460_};
return _res;
}
}
}
}
else
{
lean_dec(v_val_447_);
lean_del_object(v___x_440_);
lean_dec(v_v_409_);
struct lean_results_1 _res = {v___y_450_, v___y_451_};
return _res;
}
}
else
{
lean_dec(v_val_447_);
lean_del_object(v___x_440_);
lean_dec(v_v_409_);
struct lean_results_1 _res = {v___y_450_, v___y_451_};
return _res;
}
}
else
{
lean_dec(v_val_447_);
lean_del_object(v___x_440_);
lean_dec(v_v_409_);
v_p_u2081_360_ = v_p_410_;
v_p_u2082_361_ = v_p_413_;
v_a_367_ = v___x_416_;
goto _start;
}
}
else
{
lean_object* v___x_445_; uint8_t v_tag_446_; 
lean_del_object(v___x_440_);
lean_dec_ref_known(v___x_416_, 3);
lean_dec_ref(v_p_413_);
lean_dec_ref(v_p_410_);
lean_dec(v_v_409_);
v___x_445_ = lean_box(0);
v_tag_446_ = 0;
struct lean_results_1 _res = {v___x_445_, v_tag_446_};
return _res;
}
}
else
{
uint8_t v_tag_466_; 
lean_del_object(v___x_440_);
lean_dec_ref_known(v___x_416_, 3);
lean_dec_ref(v_p_413_);
lean_dec_ref(v_p_410_);
lean_dec(v_v_409_);
v_tag_466_ = 1;
struct lean_results_1 _res = {v___y_443_, v_tag_466_};
return _res;
}
}
}
case 2:
{
lean_object* v___x_472_; uint8_t v_isShared_473_; uint8_t v_isSharedCheck_488_; 
lean_inc_ref(v_p_410_);
lean_inc(v_v_409_);
lean_inc(v_k_408_);
v_isSharedCheck_488_ = !lean_is_exclusive(v_p_u2081_360_);
if (v_isSharedCheck_488_ == 0)
{
lean_object* v_unused_489_; lean_object* v_unused_490_; lean_object* v_unused_491_; 
v_unused_489_ = lean_ctor_get(v_p_u2081_360_, 2);
lean_dec(v_unused_489_);
v_unused_490_ = lean_ctor_get(v_p_u2081_360_, 1);
lean_dec(v_unused_490_);
v_unused_491_ = lean_ctor_get(v_p_u2081_360_, 0);
lean_dec(v_unused_491_);
v___x_472_ = v_p_u2081_360_;
v_isShared_473_ = v_isSharedCheck_488_;
goto v_resetjp_471_;
}
else
{
lean_dec(v_p_u2081_360_);
v___x_472_ = lean_box(0);
v_isShared_473_ = v_isSharedCheck_488_;
goto v_resetjp_471_;
}
v_resetjp_471_:
{
lean_object* v___y_474_; uint8_t v___y_475_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore(v_p_410_, v_p_u2082_361_, v_a_362_, v_a_363_, v_a_364_, v_a_365_, v_a_366_, v___x_416_, v_a_368_);
v___y_474_ = _res.v0;
v___y_475_ = _res.v1;
}
if (v___y_475_ == 0)
{
if (!lean_is_scalar(v___y_474_))
{
lean_object* v_val_476_; lean_object* v___x_478_; uint8_t v_isShared_479_; uint8_t v_isSharedCheck_487_; 
v_val_476_ = lean_ctor_get(v___y_474_, 0);
v_isSharedCheck_487_ = !lean_is_exclusive(v___y_474_);
if (v_isSharedCheck_487_ == 0)
{
v___x_478_ = v___y_474_;
v_isShared_479_ = v_isSharedCheck_487_;
goto v_resetjp_477_;
}
else
{
lean_inc(v_val_476_);
lean_dec(v___y_474_);
v___x_478_ = lean_box(0);
v_isShared_479_ = v_isSharedCheck_487_;
goto v_resetjp_477_;
}
v_resetjp_477_:
{
lean_object* v___x_481_; 
if (v_isShared_473_ == 0)
{
lean_ctor_set(v___x_472_, 2, v_val_476_);
v___x_481_ = v___x_472_;
goto v_reusejp_480_;
}
else
{
lean_object* v_reuseFailAlloc_486_; 
v_reuseFailAlloc_486_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_486_, 0, v_k_408_);
lean_ctor_set(v_reuseFailAlloc_486_, 1, v_v_409_);
lean_ctor_set(v_reuseFailAlloc_486_, 2, v_val_476_);
v___x_481_ = v_reuseFailAlloc_486_;
goto v_reusejp_480_;
}
v_reusejp_480_:
{
lean_object* v___x_483_; 
if (v_isShared_479_ == 0)
{
lean_ctor_set(v___x_478_, 0, v___x_481_);
v___x_483_ = v___x_478_;
goto v_reusejp_482_;
}
else
{
lean_object* v_reuseFailAlloc_485_; 
v_reuseFailAlloc_485_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_485_, 0, v___x_481_);
v___x_483_ = v_reuseFailAlloc_485_;
goto v_reusejp_482_;
}
v_reusejp_482_:
{
uint8_t v_tag_484_; 
v_tag_484_ = 0;
struct lean_results_1 _res = {v___x_483_, v_tag_484_};
return _res;
}
}
}
}
else
{
lean_del_object(v___x_472_);
lean_dec(v_v_409_);
lean_dec(v_k_408_);
struct lean_results_1 _res = {v___y_474_, v___y_475_};
return _res;
}
}
else
{
lean_del_object(v___x_472_);
lean_dec(v_v_409_);
lean_dec(v_k_408_);
struct lean_results_1 _res = {v___y_474_, v___y_475_};
return _res;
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore___boxed(lean_object* v_p_u2081_498_, lean_object* v_p_u2082_499_, lean_object* v_a_500_, lean_object* v_a_501_, lean_object* v_a_502_, lean_object* v_a_503_, lean_object* v_a_504_, lean_object* v_a_505_, lean_object* v_a_506_, lean_object* v_a_507_){
_start:
{
lean_object* v_res_508_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore(v_p_u2081_498_, v_p_u2082_499_, v_a_500_, v_a_501_, v_a_502_, v_a_503_, v_a_504_, v_a_505_, v_a_506_);
v_res_508_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_508_, 0, _res.v0);
}
lean_dec(v_a_506_);
lean_dec(v_a_504_);
lean_dec_ref(v_a_503_);
lean_dec(v_a_502_);
lean_dec_ref(v_a_501_);
lean_dec_ref(v_a_500_);
return v_res_508_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_SafePoly_combine(lean_object* v_p_u2081_509_, lean_object* v_p_u2082_510_, lean_object* v_a_511_, lean_object* v_a_512_, lean_object* v_a_513_, lean_object* v_a_514_, lean_object* v_a_515_, lean_object* v_a_516_, lean_object* v_a_517_){
_start:
{
lean_object* v___y_519_; uint8_t v___y_520_; 
lean_inc_ref(v_a_516_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore(v_p_u2081_509_, v_p_u2082_510_, v_a_511_, v_a_512_, v_a_513_, v_a_514_, v_a_515_, v_a_516_, v_a_517_);
v___y_519_ = _res.v0;
v___y_520_ = _res.v1;
}
if (v___y_520_ == 0)
{
if (!lean_is_scalar(v___y_519_))
{
lean_object* v_val_521_; lean_object* v___y_522_; uint8_t v___y_523_; 
v_val_521_ = lean_ctor_get(v___y_519_, 0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget(v_val_521_, v_a_511_, v_a_512_, v_a_513_, v_a_514_, v_a_515_, v_a_516_, v_a_517_);
v___y_522_ = _res.v0;
v___y_523_ = _res.v1;
}
if (v___y_523_ == 0)
{
if (!lean_is_scalar(v___y_522_))
{
uint8_t v_tag_526_; 
lean_dec_ref_known(v___y_522_, 1);
v_tag_526_ = 0;
struct lean_results_1 _res = {v___y_519_, v_tag_526_};
return _res;
}
else
{
lean_object* v___x_524_; uint8_t v_tag_525_; 
lean_dec_ref_known(v___y_519_, 1);
v___x_524_ = lean_box(0);
v_tag_525_ = 0;
struct lean_results_1 _res = {v___x_524_, v_tag_525_};
return _res;
}
}
else
{
uint8_t v_tag_527_; 
lean_dec_ref_known(v___y_519_, 1);
v_tag_527_ = 1;
struct lean_results_1 _res = {v___y_522_, v_tag_527_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_519_, v___y_520_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_519_, v___y_520_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_SafePoly_combine___boxed(lean_object* v_p_u2081_528_, lean_object* v_p_u2082_529_, lean_object* v_a_530_, lean_object* v_a_531_, lean_object* v_a_532_, lean_object* v_a_533_, lean_object* v_a_534_, lean_object* v_a_535_, lean_object* v_a_536_, lean_object* v_a_537_){
_start:
{
lean_object* v_res_538_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_SafePoly_combine(v_p_u2081_528_, v_p_u2082_529_, v_a_530_, v_a_531_, v_a_532_, v_a_533_, v_a_534_, v_a_535_, v_a_536_);
v_res_538_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_538_, 0, _res.v0);
}
lean_dec(v_a_536_);
lean_dec_ref(v_a_535_);
lean_dec(v_a_534_);
lean_dec_ref(v_a_533_);
lean_dec(v_a_532_);
lean_dec_ref(v_a_531_);
lean_dec_ref(v_a_530_);
return v_res_538_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_mul_go(lean_object* v_p_u2082_540_, lean_object* v_p_u2081_541_, lean_object* v_acc_542_, lean_object* v_a_543_, lean_object* v_a_544_, lean_object* v_a_545_, lean_object* v_a_546_, lean_object* v_a_547_, lean_object* v_a_548_, lean_object* v_a_549_){
_start:
{
lean_object* v_toCold_551_; lean_object* v_currRecDepth_552_; lean_object* v_ref_553_; uint16_t v_optionFlags_554_; uint8_t v_suppressElabErrors_555_; uint8_t v_checkDeprecated_556_; uint8_t v_isRecordingDeps_557_; lean_object* v_maxRecDepth_583_; lean_object* v___x_584_; uint8_t v___x_585_; 
v_toCold_551_ = lean_ctor_get(v_a_548_, 0);
lean_inc_ref(v_toCold_551_);
v_currRecDepth_552_ = lean_ctor_get(v_a_548_, 1);
lean_inc(v_currRecDepth_552_);
v_ref_553_ = lean_ctor_get(v_a_548_, 2);
lean_inc(v_ref_553_);
v_optionFlags_554_ = lean_ctor_get_uint16(v_a_548_, sizeof(void*)*3);
v_suppressElabErrors_555_ = lean_ctor_get_uint8(v_a_548_, sizeof(void*)*3 + 2);
v_checkDeprecated_556_ = lean_ctor_get_uint8(v_a_548_, sizeof(void*)*3 + 3);
v_isRecordingDeps_557_ = lean_ctor_get_uint8(v_a_548_, sizeof(void*)*3 + 4);
lean_dec_ref(v_a_548_);
v_maxRecDepth_583_ = lean_ctor_get(v_toCold_551_, 3);
v___x_584_ = lean_unsigned_to_nat(0u);
v___x_585_ = lean_nat_dec_eq(v_maxRecDepth_583_, v___x_584_);
if (v___x_585_ == 0)
{
uint8_t v___x_586_; 
v___x_586_ = lean_nat_dec_eq(v_currRecDepth_552_, v_maxRecDepth_583_);
if (v___x_586_ == 0)
{
goto v___jp_558_;
}
else
{
lean_dec(v_currRecDepth_552_);
lean_dec_ref(v_toCold_551_);
lean_dec_ref(v_acc_542_);
lean_dec_ref(v_p_u2081_541_);
lean_dec_ref(v_p_u2082_540_);
return l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore_spec__0___redArg(v_ref_553_);
}
}
else
{
goto v___jp_558_;
}
v___jp_558_:
{
lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; 
v___x_559_ = lean_unsigned_to_nat(1u);
v___x_560_ = lean_nat_add(v_currRecDepth_552_, v___x_559_);
lean_dec(v_currRecDepth_552_);
v___x_561_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_561_, 0, v_toCold_551_);
lean_ctor_set(v___x_561_, 1, v___x_560_);
lean_ctor_set(v___x_561_, 2, v_ref_553_);
lean_ctor_set_uint16(v___x_561_, sizeof(void*)*3, v_optionFlags_554_);
lean_ctor_set_uint8(v___x_561_, sizeof(void*)*3 + 2, v_suppressElabErrors_555_);
lean_ctor_set_uint8(v___x_561_, sizeof(void*)*3 + 3, v_checkDeprecated_556_);
lean_ctor_set_uint8(v___x_561_, sizeof(void*)*3 + 4, v_isRecordingDeps_557_);
if (lean_ptr_tag(v_p_u2081_541_) == 0)
{
lean_object* v_k_562_; lean_object* v___y_563_; uint8_t v___y_564_; lean_object* v_val_565_; lean_object* v___y_566_; uint8_t v___y_567_; 
v_k_562_ = lean_ctor_get(v_p_u2081_541_, 0);
lean_inc(v_k_562_);
lean_dec_ref_known(v_p_u2081_541_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_SafePoly_mulConst___redArg(v_k_562_, v_p_u2082_540_, v_a_543_);
v___y_563_ = _res.v0;
v___y_564_ = _res.v1;
}
lean_dec(v_k_562_);
v_val_565_ = lean_ctor_get(v___y_563_, 0);
lean_inc(v_val_565_);
lean_dec(v___y_563_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_SafePoly_combine(v_acc_542_, v_val_565_, v_a_543_, v_a_544_, v_a_545_, v_a_546_, v_a_547_, v___x_561_, v_a_549_);
v___y_566_ = _res.v0;
v___y_567_ = _res.v1;
}
lean_dec_ref_known(v___x_561_, 3);
struct lean_results_1 _res = {v___y_566_, v___y_567_};
return _res;
}
else
{
lean_object* v_k_568_; lean_object* v_v_569_; lean_object* v_p_570_; lean_object* v___x_571_; lean_object* v___y_572_; uint8_t v___y_573_; 
v_k_568_ = lean_ctor_get(v_p_u2081_541_, 0);
lean_inc(v_k_568_);
v_v_569_ = lean_ctor_get(v_p_u2081_541_, 1);
lean_inc(v_v_569_);
v_p_570_ = lean_ctor_get(v_p_u2081_541_, 2);
lean_inc_ref(v_p_570_);
lean_dec_ref_known(v_p_u2081_541_, 3);
v___x_571_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_mul_go___closed__0));
{
struct lean_results_1 _res = l_Lean_Core_checkSystem(v___x_571_, v___x_561_, v_a_549_);
v___y_572_ = _res.v0;
v___y_573_ = _res.v1;
}
if (v___y_573_ == 0)
{
lean_object* v___y_574_; uint8_t v___y_575_; lean_object* v_val_576_; lean_object* v___y_577_; uint8_t v___y_578_; 
lean_dec(v___y_572_);
lean_inc_ref(v_p_u2082_540_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_SafePoly_mulMon___redArg(v_k_568_, v_v_569_, v_p_u2082_540_, v_a_543_);
v___y_574_ = _res.v0;
v___y_575_ = _res.v1;
}
lean_dec(v_k_568_);
v_val_576_ = lean_ctor_get(v___y_574_, 0);
lean_inc(v_val_576_);
lean_dec(v___y_574_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_SafePoly_combine(v_acc_542_, v_val_576_, v_a_543_, v_a_544_, v_a_545_, v_a_546_, v_a_547_, v___x_561_, v_a_549_);
v___y_577_ = _res.v0;
v___y_578_ = _res.v1;
}
if (v___y_578_ == 0)
{
if (!lean_is_scalar(v___y_577_))
{
lean_object* v_val_579_; 
v_val_579_ = lean_ctor_get(v___y_577_, 0);
lean_inc(v_val_579_);
lean_dec_ref_known(v___y_577_, 1);
v_p_u2081_541_ = v_p_570_;
v_acc_542_ = v_val_579_;
v_a_548_ = v___x_561_;
goto _start;
}
else
{
lean_dec_ref(v_p_570_);
lean_dec_ref_known(v___x_561_, 3);
lean_dec_ref(v_p_u2082_540_);
struct lean_results_1 _res = {v___y_577_, v___y_578_};
return _res;
}
}
else
{
lean_dec_ref(v_p_570_);
lean_dec_ref_known(v___x_561_, 3);
lean_dec_ref(v_p_u2082_540_);
struct lean_results_1 _res = {v___y_577_, v___y_578_};
return _res;
}
}
else
{
uint8_t v_tag_582_; 
lean_dec_ref(v_p_570_);
lean_dec(v_v_569_);
lean_dec(v_k_568_);
lean_dec_ref_known(v___x_561_, 3);
lean_dec_ref(v_acc_542_);
lean_dec_ref(v_p_u2082_540_);
v_tag_582_ = 1;
struct lean_results_1 _res = {v___y_572_, v_tag_582_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_mul_go___boxed(lean_object* v_p_u2082_589_, lean_object* v_p_u2081_590_, lean_object* v_acc_591_, lean_object* v_a_592_, lean_object* v_a_593_, lean_object* v_a_594_, lean_object* v_a_595_, lean_object* v_a_596_, lean_object* v_a_597_, lean_object* v_a_598_, lean_object* v_a_599_){
_start:
{
lean_object* v_res_600_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_mul_go(v_p_u2082_589_, v_p_u2081_590_, v_acc_591_, v_a_592_, v_a_593_, v_a_594_, v_a_595_, v_a_596_, v_a_597_, v_a_598_);
v_res_600_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_600_, 0, _res.v0);
}
lean_dec(v_a_598_);
lean_dec(v_a_596_);
lean_dec_ref(v_a_595_);
lean_dec(v_a_594_);
lean_dec_ref(v_a_593_);
lean_dec_ref(v_a_592_);
return v_res_600_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_SafePoly_mul___closed__0(void){
_start:
{
lean_object* v___x_601_; lean_object* v___x_602_; 
v___x_601_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore___closed__0, &l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore___closed__0);
v___x_602_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_602_, 0, v___x_601_);
return v___x_602_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_SafePoly_mul(lean_object* v_p_u2081_603_, lean_object* v_p_u2082_604_, lean_object* v_a_605_, lean_object* v_a_606_, lean_object* v_a_607_, lean_object* v_a_608_, lean_object* v_a_609_, lean_object* v_a_610_, lean_object* v_a_611_){
_start:
{
lean_object* v___x_613_; 
v___x_613_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_SafePoly_mul___closed__0, &l_Lean_Meta_Sym_Arith_SafePoly_mul___closed__0_once, _init_l_Lean_Meta_Sym_Arith_SafePoly_mul___closed__0);
lean_inc_ref(v_a_610_);
return l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_mul_go(v_p_u2082_604_, v_p_u2081_603_, v___x_613_, v_a_605_, v_a_606_, v_a_607_, v_a_608_, v_a_609_, v_a_610_, v_a_611_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_SafePoly_mul___boxed(lean_object* v_p_u2081_616_, lean_object* v_p_u2082_617_, lean_object* v_a_618_, lean_object* v_a_619_, lean_object* v_a_620_, lean_object* v_a_621_, lean_object* v_a_622_, lean_object* v_a_623_, lean_object* v_a_624_, lean_object* v_a_625_){
_start:
{
lean_object* v_res_626_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_SafePoly_mul(v_p_u2081_616_, v_p_u2082_617_, v_a_618_, v_a_619_, v_a_620_, v_a_621_, v_a_622_, v_a_623_, v_a_624_);
v_res_626_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_626_, 0, _res.v0);
}
lean_dec(v_a_624_);
lean_dec_ref(v_a_623_);
lean_dec(v_a_622_);
lean_dec_ref(v_a_621_);
lean_dec(v_a_620_);
lean_dec_ref(v_a_619_);
lean_dec_ref(v_a_618_);
return v_res_626_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powComm___closed__0(void){
_start:
{
lean_object* v___x_627_; lean_object* v___x_628_; 
v___x_627_ = lean_unsigned_to_nat(1u);
v___x_628_ = lean_nat_to_int(v___x_627_);
return v___x_628_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powComm___closed__1(void){
_start:
{
lean_object* v___x_629_; lean_object* v___x_630_; 
v___x_629_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powComm___closed__0, &l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powComm___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powComm___closed__0);
v___x_630_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_630_, 0, v___x_629_);
return v___x_630_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powComm___closed__2(void){
_start:
{
lean_object* v___x_631_; lean_object* v___x_632_; 
v___x_631_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powComm___closed__1, &l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powComm___closed__1_once, _init_l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powComm___closed__1);
v___x_632_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_632_, 0, v___x_631_);
return v___x_632_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powComm(lean_object* v_p_633_, lean_object* v_k_634_, lean_object* v_a_635_, lean_object* v_a_636_, lean_object* v_a_637_, lean_object* v_a_638_, lean_object* v_a_639_, lean_object* v_a_640_, lean_object* v_a_641_){
_start:
{
lean_object* v_toCold_643_; lean_object* v_currRecDepth_644_; lean_object* v_ref_645_; uint16_t v_optionFlags_646_; uint8_t v_suppressElabErrors_647_; uint8_t v_checkDeprecated_648_; uint8_t v_isRecordingDeps_649_; lean_object* v_maxRecDepth_674_; lean_object* v___x_675_; uint8_t v___x_676_; 
v_toCold_643_ = lean_ctor_get(v_a_640_, 0);
v_currRecDepth_644_ = lean_ctor_get(v_a_640_, 1);
v_ref_645_ = lean_ctor_get(v_a_640_, 2);
v_optionFlags_646_ = lean_ctor_get_uint16(v_a_640_, sizeof(void*)*3);
v_suppressElabErrors_647_ = lean_ctor_get_uint8(v_a_640_, sizeof(void*)*3 + 2);
v_checkDeprecated_648_ = lean_ctor_get_uint8(v_a_640_, sizeof(void*)*3 + 3);
v_isRecordingDeps_649_ = lean_ctor_get_uint8(v_a_640_, sizeof(void*)*3 + 4);
v_maxRecDepth_674_ = lean_ctor_get(v_toCold_643_, 3);
v___x_675_ = lean_unsigned_to_nat(0u);
v___x_676_ = lean_nat_dec_eq(v_maxRecDepth_674_, v___x_675_);
if (v___x_676_ == 0)
{
uint8_t v___x_677_; 
v___x_677_ = lean_nat_dec_eq(v_currRecDepth_644_, v_maxRecDepth_674_);
if (v___x_677_ == 0)
{
goto v___jp_650_;
}
else
{
lean_dec_ref(v_p_633_);
lean_inc(v_ref_645_);
return l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore_spec__0___redArg(v_ref_645_);
}
}
else
{
goto v___jp_650_;
}
v___jp_650_:
{
lean_object* v_zero_651_; uint8_t v_isZero_652_; 
v_zero_651_ = lean_unsigned_to_nat(0u);
v_isZero_652_ = lean_nat_dec_eq(v_k_634_, v_zero_651_);
if (v_isZero_652_ == 1)
{
lean_object* v___x_653_; uint8_t v_tag_654_; 
lean_dec_ref(v_p_633_);
v___x_653_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powComm___closed__2, &l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powComm___closed__2_once, _init_l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powComm___closed__2);
v_tag_654_ = 0;
struct lean_results_1 _res = {v___x_653_, v_tag_654_};
return _res;
}
else
{
lean_object* v_one_655_; lean_object* v_n_656_; uint8_t v_isZero_657_; 
v_one_655_ = lean_unsigned_to_nat(1u);
v_n_656_ = lean_nat_sub(v_k_634_, v_one_655_);
v_isZero_657_ = lean_nat_dec_eq(v_n_656_, v_zero_651_);
if (v_isZero_657_ == 1)
{
lean_object* v___x_658_; uint8_t v_tag_659_; 
lean_dec(v_n_656_);
v___x_658_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_658_, 0, v_p_633_);
v_tag_659_ = 0;
struct lean_results_1 _res = {v___x_658_, v_tag_659_};
return _res;
}
else
{
lean_object* v_n_660_; lean_object* v___x_661_; lean_object* v___x_662_; uint8_t v_isZero_663_; 
v_n_660_ = lean_nat_sub(v_n_656_, v_one_655_);
lean_dec(v_n_656_);
v___x_661_ = lean_nat_add(v_currRecDepth_644_, v_one_655_);
lean_inc(v_ref_645_);
lean_inc_ref(v_toCold_643_);
v___x_662_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_662_, 0, v_toCold_643_);
lean_ctor_set(v___x_662_, 1, v___x_661_);
lean_ctor_set(v___x_662_, 2, v_ref_645_);
lean_ctor_set_uint16(v___x_662_, sizeof(void*)*3, v_optionFlags_646_);
lean_ctor_set_uint8(v___x_662_, sizeof(void*)*3 + 2, v_suppressElabErrors_647_);
lean_ctor_set_uint8(v___x_662_, sizeof(void*)*3 + 3, v_checkDeprecated_648_);
lean_ctor_set_uint8(v___x_662_, sizeof(void*)*3 + 4, v_isRecordingDeps_649_);
v_isZero_663_ = lean_nat_dec_eq(v_n_660_, v_zero_651_);
if (v_isZero_663_ == 1)
{
lean_object* v___y_664_; uint8_t v___y_665_; 
lean_dec(v_n_660_);
lean_inc_ref(v_p_633_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_SafePoly_mul(v_p_633_, v_p_633_, v_a_635_, v_a_636_, v_a_637_, v_a_638_, v_a_639_, v___x_662_, v_a_641_);
v___y_664_ = _res.v0;
v___y_665_ = _res.v1;
}
lean_dec_ref_known(v___x_662_, 3);
struct lean_results_1 _res = {v___y_664_, v___y_665_};
return _res;
}
else
{
lean_object* v_n_666_; lean_object* v___x_667_; lean_object* v___x_668_; lean_object* v___y_669_; uint8_t v___y_670_; 
v_n_666_ = lean_nat_sub(v_n_660_, v_one_655_);
lean_dec(v_n_660_);
v___x_667_ = lean_unsigned_to_nat(2u);
v___x_668_ = lean_nat_add(v_n_666_, v___x_667_);
lean_dec(v_n_666_);
lean_inc_ref(v_p_633_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powComm(v_p_633_, v___x_668_, v_a_635_, v_a_636_, v_a_637_, v_a_638_, v_a_639_, v___x_662_, v_a_641_);
v___y_669_ = _res.v0;
v___y_670_ = _res.v1;
}
lean_dec(v___x_668_);
if (v___y_670_ == 0)
{
if (!lean_is_scalar(v___y_669_))
{
lean_object* v_val_671_; lean_object* v___y_672_; uint8_t v___y_673_; 
v_val_671_ = lean_ctor_get(v___y_669_, 0);
lean_inc(v_val_671_);
lean_dec_ref_known(v___y_669_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_SafePoly_mul(v_p_633_, v_val_671_, v_a_635_, v_a_636_, v_a_637_, v_a_638_, v_a_639_, v___x_662_, v_a_641_);
v___y_672_ = _res.v0;
v___y_673_ = _res.v1;
}
lean_dec_ref_known(v___x_662_, 3);
struct lean_results_1 _res = {v___y_672_, v___y_673_};
return _res;
}
else
{
lean_dec_ref_known(v___x_662_, 3);
lean_dec_ref(v_p_633_);
struct lean_results_1 _res = {v___y_669_, v___y_670_};
return _res;
}
}
else
{
lean_dec_ref_known(v___x_662_, 3);
lean_dec_ref(v_p_633_);
struct lean_results_1 _res = {v___y_669_, v___y_670_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powComm___boxed(lean_object* v_p_680_, lean_object* v_k_681_, lean_object* v_a_682_, lean_object* v_a_683_, lean_object* v_a_684_, lean_object* v_a_685_, lean_object* v_a_686_, lean_object* v_a_687_, lean_object* v_a_688_, lean_object* v_a_689_){
_start:
{
lean_object* v_res_690_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powComm(v_p_680_, v_k_681_, v_a_682_, v_a_683_, v_a_684_, v_a_685_, v_a_686_, v_a_687_, v_a_688_);
v_res_690_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_690_, 0, _res.v0);
}
lean_dec(v_a_688_);
lean_dec_ref(v_a_687_);
lean_dec(v_a_686_);
lean_dec_ref(v_a_685_);
lean_dec(v_a_684_);
lean_dec_ref(v_a_683_);
lean_dec_ref(v_a_682_);
lean_dec(v_k_681_);
return v_res_690_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powNC(lean_object* v_p_691_, lean_object* v_k_692_, lean_object* v_a_693_, lean_object* v_a_694_, lean_object* v_a_695_, lean_object* v_a_696_, lean_object* v_a_697_, lean_object* v_a_698_, lean_object* v_a_699_){
_start:
{
lean_object* v_toCold_701_; lean_object* v_currRecDepth_702_; lean_object* v_ref_703_; uint16_t v_optionFlags_704_; uint8_t v_suppressElabErrors_705_; uint8_t v_checkDeprecated_706_; uint8_t v_isRecordingDeps_707_; lean_object* v_maxRecDepth_727_; lean_object* v___x_728_; uint8_t v___x_729_; 
v_toCold_701_ = lean_ctor_get(v_a_698_, 0);
v_currRecDepth_702_ = lean_ctor_get(v_a_698_, 1);
v_ref_703_ = lean_ctor_get(v_a_698_, 2);
v_optionFlags_704_ = lean_ctor_get_uint16(v_a_698_, sizeof(void*)*3);
v_suppressElabErrors_705_ = lean_ctor_get_uint8(v_a_698_, sizeof(void*)*3 + 2);
v_checkDeprecated_706_ = lean_ctor_get_uint8(v_a_698_, sizeof(void*)*3 + 3);
v_isRecordingDeps_707_ = lean_ctor_get_uint8(v_a_698_, sizeof(void*)*3 + 4);
v_maxRecDepth_727_ = lean_ctor_get(v_toCold_701_, 3);
v___x_728_ = lean_unsigned_to_nat(0u);
v___x_729_ = lean_nat_dec_eq(v_maxRecDepth_727_, v___x_728_);
if (v___x_729_ == 0)
{
uint8_t v___x_730_; 
v___x_730_ = lean_nat_dec_eq(v_currRecDepth_702_, v_maxRecDepth_727_);
if (v___x_730_ == 0)
{
goto v___jp_708_;
}
else
{
lean_dec_ref(v_p_691_);
lean_inc(v_ref_703_);
return l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_combineCore_spec__0___redArg(v_ref_703_);
}
}
else
{
goto v___jp_708_;
}
v___jp_708_:
{
lean_object* v_zero_709_; uint8_t v_isZero_710_; 
v_zero_709_ = lean_unsigned_to_nat(0u);
v_isZero_710_ = lean_nat_dec_eq(v_k_692_, v_zero_709_);
if (v_isZero_710_ == 1)
{
lean_object* v___x_711_; uint8_t v_tag_712_; 
lean_dec_ref(v_p_691_);
v___x_711_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powComm___closed__2, &l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powComm___closed__2_once, _init_l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powComm___closed__2);
v_tag_712_ = 0;
struct lean_results_1 _res = {v___x_711_, v_tag_712_};
return _res;
}
else
{
lean_object* v_one_713_; lean_object* v_n_714_; uint8_t v_isZero_715_; 
v_one_713_ = lean_unsigned_to_nat(1u);
v_n_714_ = lean_nat_sub(v_k_692_, v_one_713_);
v_isZero_715_ = lean_nat_dec_eq(v_n_714_, v_zero_709_);
if (v_isZero_715_ == 1)
{
lean_object* v___x_716_; uint8_t v_tag_717_; 
lean_dec(v_n_714_);
v___x_716_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_716_, 0, v_p_691_);
v_tag_717_ = 0;
struct lean_results_1 _res = {v___x_716_, v_tag_717_};
return _res;
}
else
{
lean_object* v_n_718_; lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___x_721_; lean_object* v___y_722_; uint8_t v___y_723_; 
v_n_718_ = lean_nat_sub(v_n_714_, v_one_713_);
lean_dec(v_n_714_);
v___x_719_ = lean_nat_add(v_currRecDepth_702_, v_one_713_);
lean_inc(v_ref_703_);
lean_inc_ref(v_toCold_701_);
v___x_720_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_720_, 0, v_toCold_701_);
lean_ctor_set(v___x_720_, 1, v___x_719_);
lean_ctor_set(v___x_720_, 2, v_ref_703_);
lean_ctor_set_uint16(v___x_720_, sizeof(void*)*3, v_optionFlags_704_);
lean_ctor_set_uint8(v___x_720_, sizeof(void*)*3 + 2, v_suppressElabErrors_705_);
lean_ctor_set_uint8(v___x_720_, sizeof(void*)*3 + 3, v_checkDeprecated_706_);
lean_ctor_set_uint8(v___x_720_, sizeof(void*)*3 + 4, v_isRecordingDeps_707_);
v___x_721_ = lean_nat_add(v_n_718_, v_one_713_);
lean_dec(v_n_718_);
lean_inc_ref(v_p_691_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powNC(v_p_691_, v___x_721_, v_a_693_, v_a_694_, v_a_695_, v_a_696_, v_a_697_, v___x_720_, v_a_699_);
v___y_722_ = _res.v0;
v___y_723_ = _res.v1;
}
lean_dec(v___x_721_);
if (v___y_723_ == 0)
{
if (!lean_is_scalar(v___y_722_))
{
lean_object* v_val_724_; lean_object* v___y_725_; uint8_t v___y_726_; 
v_val_724_ = lean_ctor_get(v___y_722_, 0);
lean_inc(v_val_724_);
lean_dec_ref_known(v___y_722_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_SafePoly_mul(v_val_724_, v_p_691_, v_a_693_, v_a_694_, v_a_695_, v_a_696_, v_a_697_, v___x_720_, v_a_699_);
v___y_725_ = _res.v0;
v___y_726_ = _res.v1;
}
lean_dec_ref_known(v___x_720_, 3);
struct lean_results_1 _res = {v___y_725_, v___y_726_};
return _res;
}
else
{
lean_dec_ref_known(v___x_720_, 3);
lean_dec_ref(v_p_691_);
struct lean_results_1 _res = {v___y_722_, v___y_723_};
return _res;
}
}
else
{
lean_dec_ref_known(v___x_720_, 3);
lean_dec_ref(v_p_691_);
struct lean_results_1 _res = {v___y_722_, v___y_723_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powNC___boxed(lean_object* v_p_733_, lean_object* v_k_734_, lean_object* v_a_735_, lean_object* v_a_736_, lean_object* v_a_737_, lean_object* v_a_738_, lean_object* v_a_739_, lean_object* v_a_740_, lean_object* v_a_741_, lean_object* v_a_742_){
_start:
{
lean_object* v_res_743_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powNC(v_p_733_, v_k_734_, v_a_735_, v_a_736_, v_a_737_, v_a_738_, v_a_739_, v_a_740_, v_a_741_);
v_res_743_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_743_, 0, _res.v0);
}
lean_dec(v_a_741_);
lean_dec_ref(v_a_740_);
lean_dec(v_a_739_);
lean_dec_ref(v_a_738_);
lean_dec(v_a_737_);
lean_dec_ref(v_a_736_);
lean_dec_ref(v_a_735_);
lean_dec(v_k_734_);
return v_res_743_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_SafePoly_pow(lean_object* v_p_744_, lean_object* v_k_745_, lean_object* v_a_746_, lean_object* v_a_747_, lean_object* v_a_748_, lean_object* v_a_749_, lean_object* v_a_750_, lean_object* v_a_751_, lean_object* v_a_752_){
_start:
{
uint8_t v_commutative_754_; 
v_commutative_754_ = lean_ctor_get_uint8(v_a_746_, sizeof(void*)*3 + 1);
if (v_commutative_754_ == 0)
{
return l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powNC(v_p_744_, v_k_745_, v_a_746_, v_a_747_, v_a_748_, v_a_749_, v_a_750_, v_a_751_, v_a_752_);
}
else
{
return l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powComm(v_p_744_, v_k_745_, v_a_746_, v_a_747_, v_a_748_, v_a_749_, v_a_750_, v_a_751_, v_a_752_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_SafePoly_pow___boxed(lean_object* v_p_759_, lean_object* v_k_760_, lean_object* v_a_761_, lean_object* v_a_762_, lean_object* v_a_763_, lean_object* v_a_764_, lean_object* v_a_765_, lean_object* v_a_766_, lean_object* v_a_767_, lean_object* v_a_768_){
_start:
{
lean_object* v_res_769_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_SafePoly_pow(v_p_759_, v_k_760_, v_a_761_, v_a_762_, v_a_763_, v_a_764_, v_a_765_, v_a_766_, v_a_767_);
v_res_769_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_769_, 0, _res.v0);
}
lean_dec(v_a_767_);
lean_dec_ref(v_a_766_);
lean_dec(v_a_765_);
lean_dec_ref(v_a_764_);
lean_dec(v_a_763_);
lean_dec_ref(v_a_762_);
lean_dec_ref(v_a_761_);
lean_dec(v_k_760_);
return v_res_769_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkExp_x27___redArg(lean_object* v_k_770_, lean_object* v_a_771_, lean_object* v_a_772_, lean_object* v_a_773_, lean_object* v_a_774_, lean_object* v_a_775_, lean_object* v_a_776_){
_start:
{
return l_Lean_Meta_Sym_Arith_checkExp(v_k_770_, v_a_771_, v_a_772_, v_a_773_, v_a_774_, v_a_775_, v_a_776_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkExp_x27___redArg___boxed(lean_object* v_k_780_, lean_object* v_a_781_, lean_object* v_a_782_, lean_object* v_a_783_, lean_object* v_a_784_, lean_object* v_a_785_, lean_object* v_a_786_, lean_object* v_a_787_){
_start:
{
lean_object* v_res_788_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkExp_x27___redArg(v_k_780_, v_a_781_, v_a_782_, v_a_783_, v_a_784_, v_a_785_, v_a_786_);
v_res_788_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_788_, 0, _res.v0);
}
lean_dec(v_a_786_);
lean_dec_ref(v_a_785_);
lean_dec(v_a_784_);
lean_dec_ref(v_a_783_);
lean_dec(v_a_782_);
lean_dec_ref(v_a_781_);
lean_dec(v_k_780_);
return v_res_788_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkExp_x27(lean_object* v_k_789_, lean_object* v_x_790_, lean_object* v_a_791_, lean_object* v_a_792_, lean_object* v_a_793_, lean_object* v_a_794_, lean_object* v_a_795_, lean_object* v_a_796_){
_start:
{
return l_Lean_Meta_Sym_Arith_checkExp(v_k_789_, v_a_791_, v_a_792_, v_a_793_, v_a_794_, v_a_795_, v_a_796_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkExp_x27___boxed(lean_object* v_k_800_, lean_object* v_x_801_, lean_object* v_a_802_, lean_object* v_a_803_, lean_object* v_a_804_, lean_object* v_a_805_, lean_object* v_a_806_, lean_object* v_a_807_, lean_object* v_a_808_){
_start:
{
lean_object* v_res_809_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkExp_x27(v_k_800_, v_x_801_, v_a_802_, v_a_803_, v_a_804_, v_a_805_, v_a_806_, v_a_807_);
v_res_809_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_809_, 0, _res.v0);
}
lean_dec(v_a_807_);
lean_dec_ref(v_a_806_);
lean_dec(v_a_805_);
lean_dec_ref(v_a_804_);
lean_dec(v_a_803_);
lean_dec_ref(v_a_802_);
lean_dec_ref(v_x_801_);
lean_dec(v_k_800_);
return v_res_809_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_mkPowVar(lean_object* v_x_810_, lean_object* v_k_811_, lean_object* v_a_812_, lean_object* v_a_813_, lean_object* v_a_814_, lean_object* v_a_815_, lean_object* v_a_816_, lean_object* v_a_817_, lean_object* v_a_818_){
_start:
{
lean_object* v_maxDegree_x3f_830_; 
v_maxDegree_x3f_830_ = lean_ctor_get(v_a_812_, 2);
if (lean_obj_tag(v_maxDegree_x3f_830_) == 1)
{
lean_object* v_val_831_; uint8_t v___x_832_; 
v_val_831_ = lean_ctor_get(v_maxDegree_x3f_830_, 0);
v___x_832_ = lean_nat_dec_lt(v_val_831_, v_k_811_);
if (v___x_832_ == 0)
{
goto v___jp_820_;
}
else
{
lean_object* v___x_833_; lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v___x_836_; lean_object* v___x_837_; lean_object* v___x_838_; lean_object* v___x_839_; lean_object* v___x_840_; lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v___x_843_; lean_object* v___x_844_; lean_object* v___x_845_; lean_object* v___y_846_; uint8_t v___y_847_; 
lean_dec(v_x_810_);
v___x_833_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__2, &l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__2_once, _init_l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__2);
v___x_834_ = l_Nat_reprFast(v_k_811_);
lean_dec(v_k_811_);
v___x_835_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_835_, 0, v___x_834_);
v___x_836_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_836_, 0, v___x_835_);
v___x_837_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_837_, 0, v___x_833_);
lean_ctor_set(v___x_837_, 1, v___x_836_);
v___x_838_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__4, &l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__4_once, _init_l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__4);
v___x_839_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_839_, 0, v___x_837_);
lean_ctor_set(v___x_839_, 1, v___x_838_);
v___x_840_ = l_Nat_reprFast(v_val_831_);
v___x_841_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_841_, 0, v___x_840_);
v___x_842_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_842_, 0, v___x_841_);
v___x_843_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_843_, 0, v___x_839_);
lean_ctor_set(v___x_843_, 1, v___x_842_);
v___x_844_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__6, &l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__6_once, _init_l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_checkBudget___closed__6);
v___x_845_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_845_, 0, v___x_843_);
lean_ctor_set(v___x_845_, 1, v___x_844_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getConfig___redArg(v_a_813_);
v___y_846_ = _res.v0;
v___y_847_ = _res.v1;
}
if (v___y_847_ == 0)
{
uint8_t v_verbose_848_; 
v_verbose_848_ = lean_ctor_get_uint8(v___y_846_, 0);
lean_dec(v___y_846_);
if (v_verbose_848_ == 0)
{
lean_dec_ref_known(v___x_845_, 2);
goto v___jp_827_;
}
else
{
lean_object* v___y_849_; uint8_t v___y_850_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reportIssue(v___x_845_, v_a_813_, v_a_814_, v_a_815_, v_a_816_, v_a_817_, v_a_818_);
v___y_849_ = _res.v0;
v___y_850_ = _res.v1;
}
if (v___y_850_ == 0)
{
lean_dec(v___y_849_);
goto v___jp_827_;
}
else
{
uint8_t v_tag_851_; 
v_tag_851_ = 1;
struct lean_results_1 _res = {v___y_849_, v_tag_851_};
return _res;
}
}
}
else
{
uint8_t v_tag_852_; 
lean_dec_ref_known(v___x_845_, 2);
v_tag_852_ = 1;
struct lean_results_1 _res = {v___y_846_, v_tag_852_};
return _res;
}
}
}
else
{
goto v___jp_820_;
}
v___jp_820_:
{
lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; uint8_t v_tag_826_; 
v___x_821_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_821_, 0, v_x_810_);
lean_ctor_set(v___x_821_, 1, v_k_811_);
v___x_822_ = lean_box(0);
v___x_823_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_823_, 0, v___x_821_);
lean_ctor_set(v___x_823_, 1, v___x_822_);
v___x_824_ = l_Lean_Grind_CommRing_Poly_ofMon(v___x_823_);
v___x_825_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_825_, 0, v___x_824_);
v_tag_826_ = 0;
struct lean_results_1 _res = {v___x_825_, v_tag_826_};
return _res;
}
v___jp_827_:
{
lean_object* v___x_828_; uint8_t v_tag_829_; 
v___x_828_ = lean_box(0);
v_tag_829_ = 0;
struct lean_results_1 _res = {v___x_828_, v_tag_829_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_mkPowVar___boxed(lean_object* v_x_853_, lean_object* v_k_854_, lean_object* v_a_855_, lean_object* v_a_856_, lean_object* v_a_857_, lean_object* v_a_858_, lean_object* v_a_859_, lean_object* v_a_860_, lean_object* v_a_861_, lean_object* v_a_862_){
_start:
{
lean_object* v_res_863_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_mkPowVar(v_x_853_, v_k_854_, v_a_855_, v_a_856_, v_a_857_, v_a_858_, v_a_859_, v_a_860_, v_a_861_);
v_res_863_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_863_, 0, _res.v0);
}
lean_dec(v_a_861_);
lean_dec_ref(v_a_860_);
lean_dec(v_a_859_);
lean_dec_ref(v_a_858_);
lean_dec(v_a_857_);
lean_dec_ref(v_a_856_);
lean_dec_ref(v_a_855_);
return v_res_863_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_SafePoly_numNode___redArg(lean_object* v_n_864_, lean_object* v_a_865_){
_start:
{
uint8_t v_semiring_867_; 
v_semiring_867_ = lean_ctor_get_uint8(v_a_865_, sizeof(void*)*3);
if (v_semiring_867_ == 0)
{
lean_object* v___y_868_; uint8_t v___y_869_; lean_object* v_val_870_; lean_object* v___x_872_; uint8_t v_isShared_873_; uint8_t v_isSharedCheck_879_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_applyChar___redArg(v_n_864_, v_a_865_);
v___y_868_ = _res.v0;
v___y_869_ = _res.v1;
}
v_val_870_ = lean_ctor_get(v___y_868_, 0);
v_isSharedCheck_879_ = !lean_is_exclusive(v___y_868_);
if (v_isSharedCheck_879_ == 0)
{
v___x_872_ = v___y_868_;
v_isShared_873_ = v_isSharedCheck_879_;
goto v_resetjp_871_;
}
else
{
lean_inc(v_val_870_);
lean_dec(v___y_868_);
v___x_872_ = lean_box(0);
v_isShared_873_ = v_isSharedCheck_879_;
goto v_resetjp_871_;
}
v_resetjp_871_:
{
lean_object* v___x_874_; lean_object* v___x_876_; 
v___x_874_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_874_, 0, v_val_870_);
if (v_isShared_873_ == 0)
{
lean_ctor_set(v___x_872_, 0, v___x_874_);
v___x_876_ = v___x_872_;
goto v_reusejp_875_;
}
else
{
lean_object* v_reuseFailAlloc_878_; 
v_reuseFailAlloc_878_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_878_, 0, v___x_874_);
v___x_876_ = v_reuseFailAlloc_878_;
goto v_reusejp_875_;
}
v_reusejp_875_:
{
uint8_t v_tag_877_; 
v_tag_877_ = 0;
struct lean_results_1 _res = {v___x_876_, v_tag_877_};
return _res;
}
}
}
else
{
lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v___x_882_; lean_object* v___x_883_; uint8_t v_tag_884_; 
v___x_880_ = lean_nat_abs(v_n_864_);
lean_dec(v_n_864_);
v___x_881_ = lean_nat_to_int(v___x_880_);
v___x_882_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_882_, 0, v___x_881_);
v___x_883_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_883_, 0, v___x_882_);
v_tag_884_ = 0;
struct lean_results_1 _res = {v___x_883_, v_tag_884_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_SafePoly_numNode___redArg___boxed(lean_object* v_n_885_, lean_object* v_a_886_, lean_object* v_a_887_){
_start:
{
lean_object* v_res_888_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_SafePoly_numNode___redArg(v_n_885_, v_a_886_);
v_res_888_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_888_, 0, _res.v0);
}
lean_dec_ref(v_a_886_);
return v_res_888_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_SafePoly_numNode(lean_object* v_n_889_, lean_object* v_a_890_, lean_object* v_a_891_, lean_object* v_a_892_, lean_object* v_a_893_, lean_object* v_a_894_, lean_object* v_a_895_, lean_object* v_a_896_){
_start:
{
return l_Lean_Meta_Sym_Arith_SafePoly_numNode___redArg(v_n_889_, v_a_890_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_SafePoly_numNode___boxed(lean_object* v_n_900_, lean_object* v_a_901_, lean_object* v_a_902_, lean_object* v_a_903_, lean_object* v_a_904_, lean_object* v_a_905_, lean_object* v_a_906_, lean_object* v_a_907_, lean_object* v_a_908_){
_start:
{
lean_object* v_res_909_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_SafePoly_numNode(v_n_900_, v_a_901_, v_a_902_, v_a_903_, v_a_904_, v_a_905_, v_a_906_, v_a_907_);
v_res_909_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_909_, 0, _res.v0);
}
lean_dec(v_a_907_);
lean_dec_ref(v_a_906_);
lean_dec(v_a_905_);
lean_dec_ref(v_a_904_);
lean_dec(v_a_903_);
lean_dec_ref(v_a_902_);
lean_dec_ref(v_a_901_);
return v_res_909_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powNode_numPow(lean_object* v_k_910_, lean_object* v_n_911_, lean_object* v_a_912_, lean_object* v_a_913_, lean_object* v_a_914_, lean_object* v_a_915_, lean_object* v_a_916_, lean_object* v_a_917_, lean_object* v_a_918_){
_start:
{
lean_object* v___y_920_; uint8_t v___y_921_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_checkExp(v_k_910_, v_a_913_, v_a_914_, v_a_915_, v_a_916_, v_a_917_, v_a_918_);
v___y_920_ = _res.v0;
v___y_921_ = _res.v1;
}
if (v___y_921_ == 0)
{
if (!lean_is_scalar(v___y_920_))
{
lean_object* v___x_925_; uint8_t v_isShared_926_; uint8_t v_isSharedCheck_949_; 
v_isSharedCheck_949_ = !lean_is_exclusive(v___y_920_);
if (v_isSharedCheck_949_ == 0)
{
lean_object* v_unused_950_; 
v_unused_950_ = lean_ctor_get(v___y_920_, 0);
lean_dec(v_unused_950_);
v___x_925_ = v___y_920_;
v_isShared_926_ = v_isSharedCheck_949_;
goto v_resetjp_924_;
}
else
{
lean_dec(v___y_920_);
v___x_925_ = lean_box(0);
v_isShared_926_ = v_isSharedCheck_949_;
goto v_resetjp_924_;
}
v_resetjp_924_:
{
uint8_t v_semiring_927_; 
v_semiring_927_ = lean_ctor_get_uint8(v_a_912_, sizeof(void*)*3);
if (v_semiring_927_ == 0)
{
lean_object* v___x_928_; lean_object* v___y_929_; uint8_t v___y_930_; lean_object* v_val_931_; lean_object* v___x_933_; uint8_t v_isShared_934_; uint8_t v_isSharedCheck_940_; 
lean_del_object(v___x_925_);
v___x_928_ = l_Int_pow(v_n_911_, v_k_910_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_applyChar___redArg(v___x_928_, v_a_912_);
v___y_929_ = _res.v0;
v___y_930_ = _res.v1;
}
v_val_931_ = lean_ctor_get(v___y_929_, 0);
v_isSharedCheck_940_ = !lean_is_exclusive(v___y_929_);
if (v_isSharedCheck_940_ == 0)
{
v___x_933_ = v___y_929_;
v_isShared_934_ = v_isSharedCheck_940_;
goto v_resetjp_932_;
}
else
{
lean_inc(v_val_931_);
lean_dec(v___y_929_);
v___x_933_ = lean_box(0);
v_isShared_934_ = v_isSharedCheck_940_;
goto v_resetjp_932_;
}
v_resetjp_932_:
{
lean_object* v___x_935_; lean_object* v___x_937_; 
v___x_935_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_935_, 0, v_val_931_);
if (v_isShared_934_ == 0)
{
lean_ctor_set(v___x_933_, 0, v___x_935_);
v___x_937_ = v___x_933_;
goto v_reusejp_936_;
}
else
{
lean_object* v_reuseFailAlloc_939_; 
v_reuseFailAlloc_939_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_939_, 0, v___x_935_);
v___x_937_ = v_reuseFailAlloc_939_;
goto v_reusejp_936_;
}
v_reusejp_936_:
{
uint8_t v_tag_938_; 
v_tag_938_ = 0;
struct lean_results_1 _res = {v___x_937_, v_tag_938_};
return _res;
}
}
}
else
{
lean_object* v___x_941_; lean_object* v___x_942_; lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___x_946_; 
v___x_941_ = lean_nat_abs(v_n_911_);
v___x_942_ = lean_nat_to_int(v___x_941_);
v___x_943_ = l_Int_pow(v___x_942_, v_k_910_);
lean_dec(v___x_942_);
v___x_944_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_944_, 0, v___x_943_);
if (v_isShared_926_ == 0)
{
lean_ctor_set(v___x_925_, 0, v___x_944_);
v___x_946_ = v___x_925_;
goto v_reusejp_945_;
}
else
{
lean_object* v_reuseFailAlloc_948_; 
v_reuseFailAlloc_948_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_948_, 0, v___x_944_);
v___x_946_ = v_reuseFailAlloc_948_;
goto v_reusejp_945_;
}
v_reusejp_945_:
{
uint8_t v_tag_947_; 
v_tag_947_ = 0;
struct lean_results_1 _res = {v___x_946_, v_tag_947_};
return _res;
}
}
}
}
else
{
lean_object* v___x_922_; uint8_t v_tag_923_; 
v___x_922_ = lean_box(0);
v_tag_923_ = 0;
struct lean_results_1 _res = {v___x_922_, v_tag_923_};
return _res;
}
}
else
{
uint8_t v_tag_951_; 
v_tag_951_ = 1;
struct lean_results_1 _res = {v___y_920_, v_tag_951_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powNode_numPow___boxed(lean_object* v_k_952_, lean_object* v_n_953_, lean_object* v_a_954_, lean_object* v_a_955_, lean_object* v_a_956_, lean_object* v_a_957_, lean_object* v_a_958_, lean_object* v_a_959_, lean_object* v_a_960_, lean_object* v_a_961_){
_start:
{
lean_object* v_res_962_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powNode_numPow(v_k_952_, v_n_953_, v_a_954_, v_a_955_, v_a_956_, v_a_957_, v_a_958_, v_a_959_, v_a_960_);
v_res_962_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_962_, 0, _res.v0);
}
lean_dec(v_a_960_);
lean_dec_ref(v_a_959_);
lean_dec(v_a_958_);
lean_dec_ref(v_a_957_);
lean_dec(v_a_956_);
lean_dec_ref(v_a_955_);
lean_dec_ref(v_a_954_);
lean_dec(v_n_953_);
lean_dec(v_k_952_);
return v_res_962_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_SafePoly_powNode(lean_object* v_a_963_, lean_object* v_pa_964_, lean_object* v_k_965_, lean_object* v_a_966_, lean_object* v_a_967_, lean_object* v_a_968_, lean_object* v_a_969_, lean_object* v_a_970_, lean_object* v_a_971_, lean_object* v_a_972_){
_start:
{
lean_object* v___x_974_; uint8_t v___x_975_; 
v___x_974_ = lean_unsigned_to_nat(0u);
v___x_975_ = lean_nat_dec_eq(v_k_965_, v___x_974_);
if (v___x_975_ == 0)
{
switch(lean_ptr_tag(v_a_963_))
{
case 0:
{
lean_object* v_k_976_; lean_object* v___y_977_; uint8_t v___y_978_; 
lean_dec_ref(v_pa_964_);
v_k_976_ = lean_ctor_get(v_a_963_, 0);
lean_inc(v_k_976_);
lean_dec_ref_known(v_a_963_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powNode_numPow(v_k_965_, v_k_976_, v_a_966_, v_a_967_, v_a_968_, v_a_969_, v_a_970_, v_a_971_, v_a_972_);
v___y_977_ = _res.v0;
v___y_978_ = _res.v1;
}
lean_dec(v_k_976_);
lean_dec(v_k_965_);
struct lean_results_1 _res = {v___y_977_, v___y_978_};
return _res;
}
case 2:
{
lean_object* v_k_979_; lean_object* v___y_980_; uint8_t v___y_981_; 
lean_dec_ref(v_pa_964_);
v_k_979_ = lean_ctor_get(v_a_963_, 0);
lean_inc(v_k_979_);
lean_dec_ref_known(v_a_963_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powNode_numPow(v_k_965_, v_k_979_, v_a_966_, v_a_967_, v_a_968_, v_a_969_, v_a_970_, v_a_971_, v_a_972_);
v___y_980_ = _res.v0;
v___y_981_ = _res.v1;
}
lean_dec(v_k_979_);
lean_dec(v_k_965_);
struct lean_results_1 _res = {v___y_980_, v___y_981_};
return _res;
}
case 1:
{
lean_object* v_k_982_; lean_object* v___x_983_; lean_object* v___y_984_; uint8_t v___y_985_; 
lean_dec_ref(v_pa_964_);
v_k_982_ = lean_ctor_get(v_a_963_, 0);
lean_inc(v_k_982_);
lean_dec_ref_known(v_a_963_, 1);
v___x_983_ = lean_nat_to_int(v_k_982_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powNode_numPow(v_k_965_, v___x_983_, v_a_966_, v_a_967_, v_a_968_, v_a_969_, v_a_970_, v_a_971_, v_a_972_);
v___y_984_ = _res.v0;
v___y_985_ = _res.v1;
}
lean_dec(v___x_983_);
lean_dec(v_k_965_);
struct lean_results_1 _res = {v___y_984_, v___y_985_};
return _res;
}
case 3:
{
lean_object* v_i_986_; 
lean_dec_ref(v_pa_964_);
v_i_986_ = lean_ctor_get(v_a_963_, 0);
lean_inc(v_i_986_);
lean_dec_ref_known(v_a_963_, 1);
return l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_mkPowVar(v_i_986_, v_k_965_, v_a_966_, v_a_967_, v_a_968_, v_a_969_, v_a_970_, v_a_971_, v_a_972_);
}
default: 
{
lean_object* v___y_989_; uint8_t v___y_990_; 
lean_dec_ref(v_a_963_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_SafePoly_pow(v_pa_964_, v_k_965_, v_a_966_, v_a_967_, v_a_968_, v_a_969_, v_a_970_, v_a_971_, v_a_972_);
v___y_989_ = _res.v0;
v___y_990_ = _res.v1;
}
lean_dec(v_k_965_);
struct lean_results_1 _res = {v___y_989_, v___y_990_};
return _res;
}
}
}
else
{
lean_object* v___x_991_; uint8_t v_tag_992_; 
lean_dec(v_k_965_);
lean_dec_ref(v_pa_964_);
lean_dec_ref(v_a_963_);
v___x_991_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powComm___closed__2, &l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powComm___closed__2_once, _init_l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powComm___closed__2);
v_tag_992_ = 0;
struct lean_results_1 _res = {v___x_991_, v_tag_992_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_SafePoly_powNode___boxed(lean_object* v_a_993_, lean_object* v_pa_994_, lean_object* v_k_995_, lean_object* v_a_996_, lean_object* v_a_997_, lean_object* v_a_998_, lean_object* v_a_999_, lean_object* v_a_1000_, lean_object* v_a_1001_, lean_object* v_a_1002_, lean_object* v_a_1003_){
_start:
{
lean_object* v_res_1004_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_SafePoly_powNode(v_a_993_, v_pa_994_, v_k_995_, v_a_996_, v_a_997_, v_a_998_, v_a_999_, v_a_1000_, v_a_1001_, v_a_1002_);
v_res_1004_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1004_, 0, _res.v0);
}
lean_dec(v_a_1002_);
lean_dec_ref(v_a_1001_);
lean_dec(v_a_1000_);
lean_dec_ref(v_a_999_);
lean_dec(v_a_998_);
lean_dec_ref(v_a_997_);
lean_dec_ref(v_a_996_);
return v_res_1004_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_toPolyRing___closed__0(void){
_start:
{
lean_object* v___x_1005_; lean_object* v___x_1006_; 
v___x_1005_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powComm___closed__0, &l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powComm___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powComm___closed__0);
v___x_1006_ = lean_int_neg(v___x_1005_);
return v___x_1006_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_toPolyRing(lean_object* v_e_1007_, lean_object* v_a_1008_, lean_object* v_a_1009_, lean_object* v_a_1010_, lean_object* v_a_1011_, lean_object* v_a_1012_, lean_object* v_a_1013_, lean_object* v_a_1014_){
_start:
{
lean_object* v_n_1017_; lean_object* v___y_1018_; 
switch(lean_ptr_tag(v_e_1007_))
{
case 1:
{
lean_object* v_k_1034_; lean_object* v___x_1036_; uint8_t v_isShared_1037_; uint8_t v_isSharedCheck_1056_; 
v_k_1034_ = lean_ctor_get(v_e_1007_, 0);
v_isSharedCheck_1056_ = !lean_is_exclusive(v_e_1007_);
if (v_isSharedCheck_1056_ == 0)
{
v___x_1036_ = v_e_1007_;
v_isShared_1037_ = v_isSharedCheck_1056_;
goto v_resetjp_1035_;
}
else
{
lean_inc(v_k_1034_);
lean_dec(v_e_1007_);
v___x_1036_ = lean_box(0);
v_isShared_1037_ = v_isSharedCheck_1056_;
goto v_resetjp_1035_;
}
v_resetjp_1035_:
{
lean_object* v___x_1038_; lean_object* v___y_1039_; uint8_t v___y_1040_; 
v___x_1038_ = lean_nat_to_int(v_k_1034_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_applyChar___redArg(v___x_1038_, v_a_1008_);
v___y_1039_ = _res.v0;
v___y_1040_ = _res.v1;
}
if (v___y_1040_ == 0)
{
if (!lean_is_scalar(v___y_1039_))
{
lean_object* v_val_1043_; lean_object* v___x_1045_; uint8_t v_isShared_1046_; uint8_t v_isSharedCheck_1054_; 
v_val_1043_ = lean_ctor_get(v___y_1039_, 0);
v_isSharedCheck_1054_ = !lean_is_exclusive(v___y_1039_);
if (v_isSharedCheck_1054_ == 0)
{
v___x_1045_ = v___y_1039_;
v_isShared_1046_ = v_isSharedCheck_1054_;
goto v_resetjp_1044_;
}
else
{
lean_inc(v_val_1043_);
lean_dec(v___y_1039_);
v___x_1045_ = lean_box(0);
v_isShared_1046_ = v_isSharedCheck_1054_;
goto v_resetjp_1044_;
}
v_resetjp_1044_:
{
lean_object* v___x_1048_; 
if (v_isShared_1037_ == 0)
{
lean_ctor_set_tag(v___x_1036_, 0);
lean_ctor_set(v___x_1036_, 0, v_val_1043_);
v___x_1048_ = v___x_1036_;
goto v_reusejp_1047_;
}
else
{
lean_object* v_reuseFailAlloc_1053_; 
v_reuseFailAlloc_1053_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1053_, 0, v_val_1043_);
v___x_1048_ = v_reuseFailAlloc_1053_;
goto v_reusejp_1047_;
}
v_reusejp_1047_:
{
lean_object* v___x_1050_; 
if (v_isShared_1046_ == 0)
{
lean_ctor_set(v___x_1045_, 0, v___x_1048_);
v___x_1050_ = v___x_1045_;
goto v_reusejp_1049_;
}
else
{
lean_object* v_reuseFailAlloc_1052_; 
v_reuseFailAlloc_1052_ = lean_alloc_ctor(1, 1, 0);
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
}
else
{
lean_object* v___x_1041_; uint8_t v_tag_1042_; 
lean_del_object(v___x_1036_);
v___x_1041_ = lean_box(0);
v_tag_1042_ = 0;
struct lean_results_1 _res = {v___x_1041_, v_tag_1042_};
return _res;
}
}
else
{
uint8_t v_tag_1055_; 
lean_del_object(v___x_1036_);
v_tag_1055_ = 1;
struct lean_results_1 _res = {v___y_1039_, v_tag_1055_};
return _res;
}
}
}
case 3:
{
lean_object* v_i_1057_; lean_object* v___x_1059_; uint8_t v_isShared_1060_; uint8_t v_isSharedCheck_1066_; 
v_i_1057_ = lean_ctor_get(v_e_1007_, 0);
v_isSharedCheck_1066_ = !lean_is_exclusive(v_e_1007_);
if (v_isSharedCheck_1066_ == 0)
{
v___x_1059_ = v_e_1007_;
v_isShared_1060_ = v_isSharedCheck_1066_;
goto v_resetjp_1058_;
}
else
{
lean_inc(v_i_1057_);
lean_dec(v_e_1007_);
v___x_1059_ = lean_box(0);
v_isShared_1060_ = v_isSharedCheck_1066_;
goto v_resetjp_1058_;
}
v_resetjp_1058_:
{
lean_object* v___x_1061_; lean_object* v___x_1063_; 
v___x_1061_ = l_Lean_Grind_CommRing_Poly_ofVar(v_i_1057_);
if (v_isShared_1060_ == 0)
{
lean_ctor_set_tag(v___x_1059_, 1);
lean_ctor_set(v___x_1059_, 0, v___x_1061_);
v___x_1063_ = v___x_1059_;
goto v_reusejp_1062_;
}
else
{
lean_object* v_reuseFailAlloc_1065_; 
v_reuseFailAlloc_1065_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1065_, 0, v___x_1061_);
v___x_1063_ = v_reuseFailAlloc_1065_;
goto v_reusejp_1062_;
}
v_reusejp_1062_:
{
uint8_t v_tag_1064_; 
v_tag_1064_ = 0;
struct lean_results_1 _res = {v___x_1063_, v_tag_1064_};
return _res;
}
}
}
case 4:
{
lean_object* v_a_1067_; lean_object* v___y_1068_; uint8_t v___y_1069_; 
v_a_1067_ = lean_ctor_get(v_e_1007_, 0);
lean_inc_ref(v_a_1067_);
lean_dec_ref_known(v_e_1007_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_toPolyRing(v_a_1067_, v_a_1008_, v_a_1009_, v_a_1010_, v_a_1011_, v_a_1012_, v_a_1013_, v_a_1014_);
v___y_1068_ = _res.v0;
v___y_1069_ = _res.v1;
}
if (v___y_1069_ == 0)
{
if (!lean_is_scalar(v___y_1068_))
{
lean_object* v_val_1070_; lean_object* v___x_1071_; 
v_val_1070_ = lean_ctor_get(v___y_1068_, 0);
lean_inc(v_val_1070_);
lean_dec_ref_known(v___y_1068_, 1);
v___x_1071_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_toPolyRing___closed__0, &l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_toPolyRing___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_toPolyRing___closed__0);
return l_Lean_Meta_Sym_Arith_SafePoly_mulConst___redArg(v___x_1071_, v_val_1070_, v_a_1008_);
}
else
{
struct lean_results_1 _res = {v___y_1068_, v___y_1069_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_1068_, v___y_1069_};
return _res;
}
}
case 5:
{
lean_object* v_a_1074_; lean_object* v_b_1075_; lean_object* v___y_1076_; uint8_t v___y_1077_; 
v_a_1074_ = lean_ctor_get(v_e_1007_, 0);
lean_inc_ref(v_a_1074_);
v_b_1075_ = lean_ctor_get(v_e_1007_, 1);
lean_inc_ref(v_b_1075_);
lean_dec_ref_known(v_e_1007_, 2);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_toPolyRing(v_a_1074_, v_a_1008_, v_a_1009_, v_a_1010_, v_a_1011_, v_a_1012_, v_a_1013_, v_a_1014_);
v___y_1076_ = _res.v0;
v___y_1077_ = _res.v1;
}
if (v___y_1077_ == 0)
{
if (!lean_is_scalar(v___y_1076_))
{
lean_object* v_val_1078_; lean_object* v___y_1079_; uint8_t v___y_1080_; 
v_val_1078_ = lean_ctor_get(v___y_1076_, 0);
lean_inc(v_val_1078_);
lean_dec_ref_known(v___y_1076_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_toPolyRing(v_b_1075_, v_a_1008_, v_a_1009_, v_a_1010_, v_a_1011_, v_a_1012_, v_a_1013_, v_a_1014_);
v___y_1079_ = _res.v0;
v___y_1080_ = _res.v1;
}
if (v___y_1080_ == 0)
{
if (!lean_is_scalar(v___y_1079_))
{
lean_object* v_val_1081_; 
v_val_1081_ = lean_ctor_get(v___y_1079_, 0);
lean_inc(v_val_1081_);
lean_dec_ref_known(v___y_1079_, 1);
return l_Lean_Meta_Sym_Arith_SafePoly_combine(v_val_1078_, v_val_1081_, v_a_1008_, v_a_1009_, v_a_1010_, v_a_1011_, v_a_1012_, v_a_1013_, v_a_1014_);
}
else
{
lean_dec(v_val_1078_);
struct lean_results_1 _res = {v___y_1079_, v___y_1080_};
return _res;
}
}
else
{
lean_dec(v_val_1078_);
struct lean_results_1 _res = {v___y_1079_, v___y_1080_};
return _res;
}
}
else
{
lean_dec_ref(v_b_1075_);
struct lean_results_1 _res = {v___y_1076_, v___y_1077_};
return _res;
}
}
else
{
lean_dec_ref(v_b_1075_);
struct lean_results_1 _res = {v___y_1076_, v___y_1077_};
return _res;
}
}
case 6:
{
lean_object* v_a_1084_; lean_object* v_b_1085_; lean_object* v___y_1086_; uint8_t v___y_1087_; 
v_a_1084_ = lean_ctor_get(v_e_1007_, 0);
lean_inc_ref(v_a_1084_);
v_b_1085_ = lean_ctor_get(v_e_1007_, 1);
lean_inc_ref(v_b_1085_);
lean_dec_ref_known(v_e_1007_, 2);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_toPolyRing(v_a_1084_, v_a_1008_, v_a_1009_, v_a_1010_, v_a_1011_, v_a_1012_, v_a_1013_, v_a_1014_);
v___y_1086_ = _res.v0;
v___y_1087_ = _res.v1;
}
if (v___y_1087_ == 0)
{
if (!lean_is_scalar(v___y_1086_))
{
lean_object* v_val_1088_; lean_object* v___y_1089_; uint8_t v___y_1090_; 
v_val_1088_ = lean_ctor_get(v___y_1086_, 0);
lean_inc(v_val_1088_);
lean_dec_ref_known(v___y_1086_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_toPolyRing(v_b_1085_, v_a_1008_, v_a_1009_, v_a_1010_, v_a_1011_, v_a_1012_, v_a_1013_, v_a_1014_);
v___y_1089_ = _res.v0;
v___y_1090_ = _res.v1;
}
if (v___y_1090_ == 0)
{
if (!lean_is_scalar(v___y_1089_))
{
lean_object* v_val_1091_; lean_object* v___x_1092_; lean_object* v___y_1093_; uint8_t v___y_1094_; 
v_val_1091_ = lean_ctor_get(v___y_1089_, 0);
lean_inc(v_val_1091_);
lean_dec_ref_known(v___y_1089_, 1);
v___x_1092_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_toPolyRing___closed__0, &l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_toPolyRing___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_toPolyRing___closed__0);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_SafePoly_mulConst___redArg(v___x_1092_, v_val_1091_, v_a_1008_);
v___y_1093_ = _res.v0;
v___y_1094_ = _res.v1;
}
if (v___y_1094_ == 0)
{
if (!lean_is_scalar(v___y_1093_))
{
lean_object* v_val_1095_; 
v_val_1095_ = lean_ctor_get(v___y_1093_, 0);
lean_inc(v_val_1095_);
lean_dec_ref_known(v___y_1093_, 1);
return l_Lean_Meta_Sym_Arith_SafePoly_combine(v_val_1088_, v_val_1095_, v_a_1008_, v_a_1009_, v_a_1010_, v_a_1011_, v_a_1012_, v_a_1013_, v_a_1014_);
}
else
{
lean_dec(v_val_1088_);
struct lean_results_1 _res = {v___y_1093_, v___y_1094_};
return _res;
}
}
else
{
lean_dec(v_val_1088_);
struct lean_results_1 _res = {v___y_1093_, v___y_1094_};
return _res;
}
}
else
{
lean_dec(v_val_1088_);
struct lean_results_1 _res = {v___y_1089_, v___y_1090_};
return _res;
}
}
else
{
lean_dec(v_val_1088_);
struct lean_results_1 _res = {v___y_1089_, v___y_1090_};
return _res;
}
}
else
{
lean_dec_ref(v_b_1085_);
struct lean_results_1 _res = {v___y_1086_, v___y_1087_};
return _res;
}
}
else
{
lean_dec_ref(v_b_1085_);
struct lean_results_1 _res = {v___y_1086_, v___y_1087_};
return _res;
}
}
case 7:
{
lean_object* v_a_1098_; lean_object* v_b_1099_; lean_object* v___y_1100_; uint8_t v___y_1101_; 
v_a_1098_ = lean_ctor_get(v_e_1007_, 0);
lean_inc_ref(v_a_1098_);
v_b_1099_ = lean_ctor_get(v_e_1007_, 1);
lean_inc_ref(v_b_1099_);
lean_dec_ref_known(v_e_1007_, 2);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_toPolyRing(v_a_1098_, v_a_1008_, v_a_1009_, v_a_1010_, v_a_1011_, v_a_1012_, v_a_1013_, v_a_1014_);
v___y_1100_ = _res.v0;
v___y_1101_ = _res.v1;
}
if (v___y_1101_ == 0)
{
if (!lean_is_scalar(v___y_1100_))
{
lean_object* v_val_1102_; lean_object* v___y_1103_; uint8_t v___y_1104_; 
v_val_1102_ = lean_ctor_get(v___y_1100_, 0);
lean_inc(v_val_1102_);
lean_dec_ref_known(v___y_1100_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_toPolyRing(v_b_1099_, v_a_1008_, v_a_1009_, v_a_1010_, v_a_1011_, v_a_1012_, v_a_1013_, v_a_1014_);
v___y_1103_ = _res.v0;
v___y_1104_ = _res.v1;
}
if (v___y_1104_ == 0)
{
if (!lean_is_scalar(v___y_1103_))
{
lean_object* v_val_1105_; 
v_val_1105_ = lean_ctor_get(v___y_1103_, 0);
lean_inc(v_val_1105_);
lean_dec_ref_known(v___y_1103_, 1);
return l_Lean_Meta_Sym_Arith_SafePoly_mul(v_val_1102_, v_val_1105_, v_a_1008_, v_a_1009_, v_a_1010_, v_a_1011_, v_a_1012_, v_a_1013_, v_a_1014_);
}
else
{
lean_dec(v_val_1102_);
struct lean_results_1 _res = {v___y_1103_, v___y_1104_};
return _res;
}
}
else
{
lean_dec(v_val_1102_);
struct lean_results_1 _res = {v___y_1103_, v___y_1104_};
return _res;
}
}
else
{
lean_dec_ref(v_b_1099_);
struct lean_results_1 _res = {v___y_1100_, v___y_1101_};
return _res;
}
}
else
{
lean_dec_ref(v_b_1099_);
struct lean_results_1 _res = {v___y_1100_, v___y_1101_};
return _res;
}
}
case 8:
{
lean_object* v_a_1108_; lean_object* v_k_1109_; lean_object* v___x_1110_; uint8_t v___x_1111_; 
v_a_1108_ = lean_ctor_get(v_e_1007_, 0);
lean_inc_ref(v_a_1108_);
v_k_1109_ = lean_ctor_get(v_e_1007_, 1);
lean_inc(v_k_1109_);
lean_dec_ref_known(v_e_1007_, 2);
v___x_1110_ = lean_unsigned_to_nat(0u);
v___x_1111_ = lean_nat_dec_eq(v_k_1109_, v___x_1110_);
if (v___x_1111_ == 0)
{
switch(lean_ptr_tag(v_a_1108_))
{
case 0:
{
lean_object* v_k_1112_; lean_object* v___y_1113_; uint8_t v___y_1114_; 
v_k_1112_ = lean_ctor_get(v_a_1108_, 0);
lean_inc(v_k_1112_);
lean_dec_ref_known(v_a_1108_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_checkExp(v_k_1109_, v_a_1009_, v_a_1010_, v_a_1011_, v_a_1012_, v_a_1013_, v_a_1014_);
v___y_1113_ = _res.v0;
v___y_1114_ = _res.v1;
}
if (v___y_1114_ == 0)
{
if (!lean_is_scalar(v___y_1113_))
{
lean_object* v___x_1118_; uint8_t v_isShared_1119_; uint8_t v_isSharedCheck_1138_; 
v_isSharedCheck_1138_ = !lean_is_exclusive(v___y_1113_);
if (v_isSharedCheck_1138_ == 0)
{
lean_object* v_unused_1139_; 
v_unused_1139_ = lean_ctor_get(v___y_1113_, 0);
lean_dec(v_unused_1139_);
v___x_1118_ = v___y_1113_;
v_isShared_1119_ = v_isSharedCheck_1138_;
goto v_resetjp_1117_;
}
else
{
lean_dec(v___y_1113_);
v___x_1118_ = lean_box(0);
v_isShared_1119_ = v_isSharedCheck_1138_;
goto v_resetjp_1117_;
}
v_resetjp_1117_:
{
lean_object* v___x_1120_; lean_object* v___y_1121_; uint8_t v___y_1122_; 
v___x_1120_ = l_Int_pow(v_k_1112_, v_k_1109_);
lean_dec(v_k_1109_);
lean_dec(v_k_1112_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_applyChar___redArg(v___x_1120_, v_a_1008_);
v___y_1121_ = _res.v0;
v___y_1122_ = _res.v1;
}
if (v___y_1122_ == 0)
{
if (!lean_is_scalar(v___y_1121_))
{
lean_object* v_val_1125_; lean_object* v___x_1127_; uint8_t v_isShared_1128_; uint8_t v_isSharedCheck_1136_; 
v_val_1125_ = lean_ctor_get(v___y_1121_, 0);
v_isSharedCheck_1136_ = !lean_is_exclusive(v___y_1121_);
if (v_isSharedCheck_1136_ == 0)
{
v___x_1127_ = v___y_1121_;
v_isShared_1128_ = v_isSharedCheck_1136_;
goto v_resetjp_1126_;
}
else
{
lean_inc(v_val_1125_);
lean_dec(v___y_1121_);
v___x_1127_ = lean_box(0);
v_isShared_1128_ = v_isSharedCheck_1136_;
goto v_resetjp_1126_;
}
v_resetjp_1126_:
{
lean_object* v___x_1130_; 
if (v_isShared_1119_ == 0)
{
lean_ctor_set_tag(v___x_1118_, 0);
lean_ctor_set(v___x_1118_, 0, v_val_1125_);
v___x_1130_ = v___x_1118_;
goto v_reusejp_1129_;
}
else
{
lean_object* v_reuseFailAlloc_1135_; 
v_reuseFailAlloc_1135_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1135_, 0, v_val_1125_);
v___x_1130_ = v_reuseFailAlloc_1135_;
goto v_reusejp_1129_;
}
v_reusejp_1129_:
{
lean_object* v___x_1132_; 
if (v_isShared_1128_ == 0)
{
lean_ctor_set(v___x_1127_, 0, v___x_1130_);
v___x_1132_ = v___x_1127_;
goto v_reusejp_1131_;
}
else
{
lean_object* v_reuseFailAlloc_1134_; 
v_reuseFailAlloc_1134_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1134_, 0, v___x_1130_);
v___x_1132_ = v_reuseFailAlloc_1134_;
goto v_reusejp_1131_;
}
v_reusejp_1131_:
{
uint8_t v_tag_1133_; 
v_tag_1133_ = 0;
struct lean_results_1 _res = {v___x_1132_, v_tag_1133_};
return _res;
}
}
}
}
else
{
lean_object* v___x_1123_; uint8_t v_tag_1124_; 
lean_del_object(v___x_1118_);
v___x_1123_ = lean_box(0);
v_tag_1124_ = 0;
struct lean_results_1 _res = {v___x_1123_, v_tag_1124_};
return _res;
}
}
else
{
uint8_t v_tag_1137_; 
lean_del_object(v___x_1118_);
v_tag_1137_ = 1;
struct lean_results_1 _res = {v___y_1121_, v_tag_1137_};
return _res;
}
}
}
else
{
lean_object* v___x_1115_; uint8_t v_tag_1116_; 
lean_dec(v_k_1112_);
lean_dec(v_k_1109_);
v___x_1115_ = lean_box(0);
v_tag_1116_ = 0;
struct lean_results_1 _res = {v___x_1115_, v_tag_1116_};
return _res;
}
}
else
{
uint8_t v_tag_1140_; 
lean_dec(v_k_1112_);
lean_dec(v_k_1109_);
v_tag_1140_ = 1;
struct lean_results_1 _res = {v___y_1113_, v_tag_1140_};
return _res;
}
}
case 3:
{
lean_object* v_i_1141_; 
v_i_1141_ = lean_ctor_get(v_a_1108_, 0);
lean_inc(v_i_1141_);
lean_dec_ref_known(v_a_1108_, 1);
return l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_mkPowVar(v_i_1141_, v_k_1109_, v_a_1008_, v_a_1009_, v_a_1010_, v_a_1011_, v_a_1012_, v_a_1013_, v_a_1014_);
}
default: 
{
lean_object* v___y_1144_; uint8_t v___y_1145_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_toPolyRing(v_a_1108_, v_a_1008_, v_a_1009_, v_a_1010_, v_a_1011_, v_a_1012_, v_a_1013_, v_a_1014_);
v___y_1144_ = _res.v0;
v___y_1145_ = _res.v1;
}
if (v___y_1145_ == 0)
{
if (!lean_is_scalar(v___y_1144_))
{
lean_object* v_val_1146_; lean_object* v___y_1147_; uint8_t v___y_1148_; 
v_val_1146_ = lean_ctor_get(v___y_1144_, 0);
lean_inc(v_val_1146_);
lean_dec_ref_known(v___y_1144_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_SafePoly_pow(v_val_1146_, v_k_1109_, v_a_1008_, v_a_1009_, v_a_1010_, v_a_1011_, v_a_1012_, v_a_1013_, v_a_1014_);
v___y_1147_ = _res.v0;
v___y_1148_ = _res.v1;
}
lean_dec(v_k_1109_);
struct lean_results_1 _res = {v___y_1147_, v___y_1148_};
return _res;
}
else
{
lean_dec(v_k_1109_);
struct lean_results_1 _res = {v___y_1144_, v___y_1145_};
return _res;
}
}
else
{
lean_dec(v_k_1109_);
struct lean_results_1 _res = {v___y_1144_, v___y_1145_};
return _res;
}
}
}
}
else
{
lean_object* v___x_1149_; uint8_t v_tag_1150_; 
lean_dec(v_k_1109_);
lean_dec_ref(v_a_1108_);
v___x_1149_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powComm___closed__2, &l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powComm___closed__2_once, _init_l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powComm___closed__2);
v_tag_1150_ = 0;
struct lean_results_1 _res = {v___x_1149_, v_tag_1150_};
return _res;
}
}
default: 
{
lean_object* v_k_1151_; 
v_k_1151_ = lean_ctor_get(v_e_1007_, 0);
lean_inc(v_k_1151_);
lean_dec_ref(v_e_1007_);
v_n_1017_ = v_k_1151_;
v___y_1018_ = v_a_1008_;
goto v___jp_1016_;
}
}
v___jp_1016_:
{
lean_object* v___y_1019_; uint8_t v___y_1020_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_applyChar___redArg(v_n_1017_, v___y_1018_);
v___y_1019_ = _res.v0;
v___y_1020_ = _res.v1;
}
if (v___y_1020_ == 0)
{
if (!lean_is_scalar(v___y_1019_))
{
lean_object* v_val_1023_; lean_object* v___x_1025_; uint8_t v_isShared_1026_; uint8_t v_isSharedCheck_1032_; 
v_val_1023_ = lean_ctor_get(v___y_1019_, 0);
v_isSharedCheck_1032_ = !lean_is_exclusive(v___y_1019_);
if (v_isSharedCheck_1032_ == 0)
{
v___x_1025_ = v___y_1019_;
v_isShared_1026_ = v_isSharedCheck_1032_;
goto v_resetjp_1024_;
}
else
{
lean_inc(v_val_1023_);
lean_dec(v___y_1019_);
v___x_1025_ = lean_box(0);
v_isShared_1026_ = v_isSharedCheck_1032_;
goto v_resetjp_1024_;
}
v_resetjp_1024_:
{
lean_object* v___x_1027_; lean_object* v___x_1029_; 
v___x_1027_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1027_, 0, v_val_1023_);
if (v_isShared_1026_ == 0)
{
lean_ctor_set(v___x_1025_, 0, v___x_1027_);
v___x_1029_ = v___x_1025_;
goto v_reusejp_1028_;
}
else
{
lean_object* v_reuseFailAlloc_1031_; 
v_reuseFailAlloc_1031_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1031_, 0, v___x_1027_);
v___x_1029_ = v_reuseFailAlloc_1031_;
goto v_reusejp_1028_;
}
v_reusejp_1028_:
{
uint8_t v_tag_1030_; 
v_tag_1030_ = 0;
struct lean_results_1 _res = {v___x_1029_, v_tag_1030_};
return _res;
}
}
}
else
{
lean_object* v___x_1021_; uint8_t v_tag_1022_; 
v___x_1021_ = lean_box(0);
v_tag_1022_ = 0;
struct lean_results_1 _res = {v___x_1021_, v_tag_1022_};
return _res;
}
}
else
{
uint8_t v_tag_1033_; 
v_tag_1033_ = 1;
struct lean_results_1 _res = {v___y_1019_, v_tag_1033_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_toPolyRing___boxed(lean_object* v_e_1152_, lean_object* v_a_1153_, lean_object* v_a_1154_, lean_object* v_a_1155_, lean_object* v_a_1156_, lean_object* v_a_1157_, lean_object* v_a_1158_, lean_object* v_a_1159_, lean_object* v_a_1160_){
_start:
{
lean_object* v_res_1161_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_toPolyRing(v_e_1152_, v_a_1153_, v_a_1154_, v_a_1155_, v_a_1156_, v_a_1157_, v_a_1158_, v_a_1159_);
v_res_1161_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1161_, 0, _res.v0);
}
lean_dec(v_a_1159_);
lean_dec_ref(v_a_1158_);
lean_dec(v_a_1157_);
lean_dec_ref(v_a_1156_);
lean_dec(v_a_1155_);
lean_dec_ref(v_a_1154_);
lean_dec_ref(v_a_1153_);
return v_res_1161_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_toPolySemiring___closed__0(void){
_start:
{
lean_object* v___x_1162_; lean_object* v___x_1163_; 
v___x_1162_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_SafePoly_mul___closed__0, &l_Lean_Meta_Sym_Arith_SafePoly_mul___closed__0_once, _init_l_Lean_Meta_Sym_Arith_SafePoly_mul___closed__0);
v___x_1163_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1163_, 0, v___x_1162_);
return v___x_1163_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_toPolySemiring(lean_object* v_e_1164_, lean_object* v_a_1165_, lean_object* v_a_1166_, lean_object* v_a_1167_, lean_object* v_a_1168_, lean_object* v_a_1169_, lean_object* v_a_1170_, lean_object* v_a_1171_){
_start:
{
switch(lean_ptr_tag(v_e_1164_))
{
case 0:
{
lean_object* v_k_1173_; lean_object* v___x_1175_; uint8_t v_isShared_1176_; uint8_t v_isSharedCheck_1184_; 
v_k_1173_ = lean_ctor_get(v_e_1164_, 0);
v_isSharedCheck_1184_ = !lean_is_exclusive(v_e_1164_);
if (v_isSharedCheck_1184_ == 0)
{
v___x_1175_ = v_e_1164_;
v_isShared_1176_ = v_isSharedCheck_1184_;
goto v_resetjp_1174_;
}
else
{
lean_inc(v_k_1173_);
lean_dec(v_e_1164_);
v___x_1175_ = lean_box(0);
v_isShared_1176_ = v_isSharedCheck_1184_;
goto v_resetjp_1174_;
}
v_resetjp_1174_:
{
lean_object* v___x_1177_; lean_object* v___x_1178_; lean_object* v___x_1180_; 
v___x_1177_ = lean_nat_abs(v_k_1173_);
lean_dec(v_k_1173_);
v___x_1178_ = lean_nat_to_int(v___x_1177_);
if (v_isShared_1176_ == 0)
{
lean_ctor_set(v___x_1175_, 0, v___x_1178_);
v___x_1180_ = v___x_1175_;
goto v_reusejp_1179_;
}
else
{
lean_object* v_reuseFailAlloc_1183_; 
v_reuseFailAlloc_1183_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1183_, 0, v___x_1178_);
v___x_1180_ = v_reuseFailAlloc_1183_;
goto v_reusejp_1179_;
}
v_reusejp_1179_:
{
lean_object* v___x_1181_; uint8_t v_tag_1182_; 
v___x_1181_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1181_, 0, v___x_1180_);
v_tag_1182_ = 0;
struct lean_results_1 _res = {v___x_1181_, v_tag_1182_};
return _res;
}
}
}
case 1:
{
lean_object* v_k_1185_; lean_object* v___x_1187_; uint8_t v_isShared_1188_; uint8_t v_isSharedCheck_1195_; 
v_k_1185_ = lean_ctor_get(v_e_1164_, 0);
v_isSharedCheck_1195_ = !lean_is_exclusive(v_e_1164_);
if (v_isSharedCheck_1195_ == 0)
{
v___x_1187_ = v_e_1164_;
v_isShared_1188_ = v_isSharedCheck_1195_;
goto v_resetjp_1186_;
}
else
{
lean_inc(v_k_1185_);
lean_dec(v_e_1164_);
v___x_1187_ = lean_box(0);
v_isShared_1188_ = v_isSharedCheck_1195_;
goto v_resetjp_1186_;
}
v_resetjp_1186_:
{
lean_object* v___x_1189_; lean_object* v___x_1191_; 
v___x_1189_ = lean_nat_to_int(v_k_1185_);
if (v_isShared_1188_ == 0)
{
lean_ctor_set_tag(v___x_1187_, 0);
lean_ctor_set(v___x_1187_, 0, v___x_1189_);
v___x_1191_ = v___x_1187_;
goto v_reusejp_1190_;
}
else
{
lean_object* v_reuseFailAlloc_1194_; 
v_reuseFailAlloc_1194_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1194_, 0, v___x_1189_);
v___x_1191_ = v_reuseFailAlloc_1194_;
goto v_reusejp_1190_;
}
v_reusejp_1190_:
{
lean_object* v___x_1192_; uint8_t v_tag_1193_; 
v___x_1192_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1192_, 0, v___x_1191_);
v_tag_1193_ = 0;
struct lean_results_1 _res = {v___x_1192_, v_tag_1193_};
return _res;
}
}
}
case 3:
{
lean_object* v_i_1196_; lean_object* v___x_1198_; uint8_t v_isShared_1199_; uint8_t v_isSharedCheck_1205_; 
v_i_1196_ = lean_ctor_get(v_e_1164_, 0);
v_isSharedCheck_1205_ = !lean_is_exclusive(v_e_1164_);
if (v_isSharedCheck_1205_ == 0)
{
v___x_1198_ = v_e_1164_;
v_isShared_1199_ = v_isSharedCheck_1205_;
goto v_resetjp_1197_;
}
else
{
lean_inc(v_i_1196_);
lean_dec(v_e_1164_);
v___x_1198_ = lean_box(0);
v_isShared_1199_ = v_isSharedCheck_1205_;
goto v_resetjp_1197_;
}
v_resetjp_1197_:
{
lean_object* v___x_1200_; lean_object* v___x_1202_; 
v___x_1200_ = l_Lean_Grind_CommRing_Poly_ofVar(v_i_1196_);
if (v_isShared_1199_ == 0)
{
lean_ctor_set_tag(v___x_1198_, 1);
lean_ctor_set(v___x_1198_, 0, v___x_1200_);
v___x_1202_ = v___x_1198_;
goto v_reusejp_1201_;
}
else
{
lean_object* v_reuseFailAlloc_1204_; 
v_reuseFailAlloc_1204_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1204_, 0, v___x_1200_);
v___x_1202_ = v_reuseFailAlloc_1204_;
goto v_reusejp_1201_;
}
v_reusejp_1201_:
{
uint8_t v_tag_1203_; 
v_tag_1203_ = 0;
struct lean_results_1 _res = {v___x_1202_, v_tag_1203_};
return _res;
}
}
}
case 5:
{
lean_object* v_a_1206_; lean_object* v_b_1207_; lean_object* v___y_1208_; uint8_t v___y_1209_; 
v_a_1206_ = lean_ctor_get(v_e_1164_, 0);
lean_inc_ref(v_a_1206_);
v_b_1207_ = lean_ctor_get(v_e_1164_, 1);
lean_inc_ref(v_b_1207_);
lean_dec_ref_known(v_e_1164_, 2);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_toPolySemiring(v_a_1206_, v_a_1165_, v_a_1166_, v_a_1167_, v_a_1168_, v_a_1169_, v_a_1170_, v_a_1171_);
v___y_1208_ = _res.v0;
v___y_1209_ = _res.v1;
}
if (v___y_1209_ == 0)
{
if (!lean_is_scalar(v___y_1208_))
{
lean_object* v_val_1210_; lean_object* v___y_1211_; uint8_t v___y_1212_; 
v_val_1210_ = lean_ctor_get(v___y_1208_, 0);
lean_inc(v_val_1210_);
lean_dec_ref_known(v___y_1208_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_toPolySemiring(v_b_1207_, v_a_1165_, v_a_1166_, v_a_1167_, v_a_1168_, v_a_1169_, v_a_1170_, v_a_1171_);
v___y_1211_ = _res.v0;
v___y_1212_ = _res.v1;
}
if (v___y_1212_ == 0)
{
if (!lean_is_scalar(v___y_1211_))
{
lean_object* v_val_1213_; 
v_val_1213_ = lean_ctor_get(v___y_1211_, 0);
lean_inc(v_val_1213_);
lean_dec_ref_known(v___y_1211_, 1);
return l_Lean_Meta_Sym_Arith_SafePoly_combine(v_val_1210_, v_val_1213_, v_a_1165_, v_a_1166_, v_a_1167_, v_a_1168_, v_a_1169_, v_a_1170_, v_a_1171_);
}
else
{
lean_dec(v_val_1210_);
struct lean_results_1 _res = {v___y_1211_, v___y_1212_};
return _res;
}
}
else
{
lean_dec(v_val_1210_);
struct lean_results_1 _res = {v___y_1211_, v___y_1212_};
return _res;
}
}
else
{
lean_dec_ref(v_b_1207_);
struct lean_results_1 _res = {v___y_1208_, v___y_1209_};
return _res;
}
}
else
{
lean_dec_ref(v_b_1207_);
struct lean_results_1 _res = {v___y_1208_, v___y_1209_};
return _res;
}
}
case 7:
{
lean_object* v_a_1216_; lean_object* v_b_1217_; lean_object* v___y_1218_; uint8_t v___y_1219_; 
v_a_1216_ = lean_ctor_get(v_e_1164_, 0);
lean_inc_ref(v_a_1216_);
v_b_1217_ = lean_ctor_get(v_e_1164_, 1);
lean_inc_ref(v_b_1217_);
lean_dec_ref_known(v_e_1164_, 2);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_toPolySemiring(v_a_1216_, v_a_1165_, v_a_1166_, v_a_1167_, v_a_1168_, v_a_1169_, v_a_1170_, v_a_1171_);
v___y_1218_ = _res.v0;
v___y_1219_ = _res.v1;
}
if (v___y_1219_ == 0)
{
if (!lean_is_scalar(v___y_1218_))
{
lean_object* v_val_1220_; lean_object* v___y_1221_; uint8_t v___y_1222_; 
v_val_1220_ = lean_ctor_get(v___y_1218_, 0);
lean_inc(v_val_1220_);
lean_dec_ref_known(v___y_1218_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_toPolySemiring(v_b_1217_, v_a_1165_, v_a_1166_, v_a_1167_, v_a_1168_, v_a_1169_, v_a_1170_, v_a_1171_);
v___y_1221_ = _res.v0;
v___y_1222_ = _res.v1;
}
if (v___y_1222_ == 0)
{
if (!lean_is_scalar(v___y_1221_))
{
lean_object* v_val_1223_; 
v_val_1223_ = lean_ctor_get(v___y_1221_, 0);
lean_inc(v_val_1223_);
lean_dec_ref_known(v___y_1221_, 1);
return l_Lean_Meta_Sym_Arith_SafePoly_mul(v_val_1220_, v_val_1223_, v_a_1165_, v_a_1166_, v_a_1167_, v_a_1168_, v_a_1169_, v_a_1170_, v_a_1171_);
}
else
{
lean_dec(v_val_1220_);
struct lean_results_1 _res = {v___y_1221_, v___y_1222_};
return _res;
}
}
else
{
lean_dec(v_val_1220_);
struct lean_results_1 _res = {v___y_1221_, v___y_1222_};
return _res;
}
}
else
{
lean_dec_ref(v_b_1217_);
struct lean_results_1 _res = {v___y_1218_, v___y_1219_};
return _res;
}
}
else
{
lean_dec_ref(v_b_1217_);
struct lean_results_1 _res = {v___y_1218_, v___y_1219_};
return _res;
}
}
case 8:
{
lean_object* v_a_1226_; lean_object* v_k_1227_; lean_object* v___x_1228_; uint8_t v___x_1229_; 
v_a_1226_ = lean_ctor_get(v_e_1164_, 0);
lean_inc_ref(v_a_1226_);
v_k_1227_ = lean_ctor_get(v_e_1164_, 1);
lean_inc(v_k_1227_);
lean_dec_ref_known(v_e_1164_, 2);
v___x_1228_ = lean_unsigned_to_nat(0u);
v___x_1229_ = lean_nat_dec_eq(v_k_1227_, v___x_1228_);
if (v___x_1229_ == 0)
{
switch(lean_ptr_tag(v_a_1226_))
{
case 0:
{
lean_object* v_k_1230_; lean_object* v___x_1232_; uint8_t v_isShared_1233_; uint8_t v_isSharedCheck_1254_; 
v_k_1230_ = lean_ctor_get(v_a_1226_, 0);
v_isSharedCheck_1254_ = !lean_is_exclusive(v_a_1226_);
if (v_isSharedCheck_1254_ == 0)
{
v___x_1232_ = v_a_1226_;
v_isShared_1233_ = v_isSharedCheck_1254_;
goto v_resetjp_1231_;
}
else
{
lean_inc(v_k_1230_);
lean_dec(v_a_1226_);
v___x_1232_ = lean_box(0);
v_isShared_1233_ = v_isSharedCheck_1254_;
goto v_resetjp_1231_;
}
v_resetjp_1231_:
{
lean_object* v___y_1234_; uint8_t v___y_1235_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_checkExp(v_k_1227_, v_a_1166_, v_a_1167_, v_a_1168_, v_a_1169_, v_a_1170_, v_a_1171_);
v___y_1234_ = _res.v0;
v___y_1235_ = _res.v1;
}
if (v___y_1235_ == 0)
{
if (!lean_is_scalar(v___y_1234_))
{
lean_object* v___x_1239_; uint8_t v_isShared_1240_; uint8_t v_isSharedCheck_1251_; 
v_isSharedCheck_1251_ = !lean_is_exclusive(v___y_1234_);
if (v_isSharedCheck_1251_ == 0)
{
lean_object* v_unused_1252_; 
v_unused_1252_ = lean_ctor_get(v___y_1234_, 0);
lean_dec(v_unused_1252_);
v___x_1239_ = v___y_1234_;
v_isShared_1240_ = v_isSharedCheck_1251_;
goto v_resetjp_1238_;
}
else
{
lean_dec(v___y_1234_);
v___x_1239_ = lean_box(0);
v_isShared_1240_ = v_isSharedCheck_1251_;
goto v_resetjp_1238_;
}
v_resetjp_1238_:
{
lean_object* v___x_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; lean_object* v___x_1245_; 
v___x_1241_ = lean_nat_abs(v_k_1230_);
lean_dec(v_k_1230_);
v___x_1242_ = lean_nat_to_int(v___x_1241_);
v___x_1243_ = l_Int_pow(v___x_1242_, v_k_1227_);
lean_dec(v_k_1227_);
lean_dec(v___x_1242_);
if (v_isShared_1233_ == 0)
{
lean_ctor_set(v___x_1232_, 0, v___x_1243_);
v___x_1245_ = v___x_1232_;
goto v_reusejp_1244_;
}
else
{
lean_object* v_reuseFailAlloc_1250_; 
v_reuseFailAlloc_1250_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1250_, 0, v___x_1243_);
v___x_1245_ = v_reuseFailAlloc_1250_;
goto v_reusejp_1244_;
}
v_reusejp_1244_:
{
lean_object* v___x_1247_; 
if (v_isShared_1240_ == 0)
{
lean_ctor_set(v___x_1239_, 0, v___x_1245_);
v___x_1247_ = v___x_1239_;
goto v_reusejp_1246_;
}
else
{
lean_object* v_reuseFailAlloc_1249_; 
v_reuseFailAlloc_1249_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1249_, 0, v___x_1245_);
v___x_1247_ = v_reuseFailAlloc_1249_;
goto v_reusejp_1246_;
}
v_reusejp_1246_:
{
uint8_t v_tag_1248_; 
v_tag_1248_ = 0;
struct lean_results_1 _res = {v___x_1247_, v_tag_1248_};
return _res;
}
}
}
}
else
{
lean_object* v___x_1236_; uint8_t v_tag_1237_; 
lean_del_object(v___x_1232_);
lean_dec(v_k_1230_);
lean_dec(v_k_1227_);
v___x_1236_ = lean_box(0);
v_tag_1237_ = 0;
struct lean_results_1 _res = {v___x_1236_, v_tag_1237_};
return _res;
}
}
else
{
uint8_t v_tag_1253_; 
lean_del_object(v___x_1232_);
lean_dec(v_k_1230_);
lean_dec(v_k_1227_);
v_tag_1253_ = 1;
struct lean_results_1 _res = {v___y_1234_, v_tag_1253_};
return _res;
}
}
}
case 3:
{
lean_object* v_i_1255_; 
v_i_1255_ = lean_ctor_get(v_a_1226_, 0);
lean_inc(v_i_1255_);
lean_dec_ref_known(v_a_1226_, 1);
return l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_mkPowVar(v_i_1255_, v_k_1227_, v_a_1165_, v_a_1166_, v_a_1167_, v_a_1168_, v_a_1169_, v_a_1170_, v_a_1171_);
}
default: 
{
lean_object* v___y_1258_; uint8_t v___y_1259_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_toPolySemiring(v_a_1226_, v_a_1165_, v_a_1166_, v_a_1167_, v_a_1168_, v_a_1169_, v_a_1170_, v_a_1171_);
v___y_1258_ = _res.v0;
v___y_1259_ = _res.v1;
}
if (v___y_1259_ == 0)
{
if (!lean_is_scalar(v___y_1258_))
{
lean_object* v_val_1260_; lean_object* v___y_1261_; uint8_t v___y_1262_; 
v_val_1260_ = lean_ctor_get(v___y_1258_, 0);
lean_inc(v_val_1260_);
lean_dec_ref_known(v___y_1258_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_SafePoly_pow(v_val_1260_, v_k_1227_, v_a_1165_, v_a_1166_, v_a_1167_, v_a_1168_, v_a_1169_, v_a_1170_, v_a_1171_);
v___y_1261_ = _res.v0;
v___y_1262_ = _res.v1;
}
lean_dec(v_k_1227_);
struct lean_results_1 _res = {v___y_1261_, v___y_1262_};
return _res;
}
else
{
lean_dec(v_k_1227_);
struct lean_results_1 _res = {v___y_1258_, v___y_1259_};
return _res;
}
}
else
{
lean_dec(v_k_1227_);
struct lean_results_1 _res = {v___y_1258_, v___y_1259_};
return _res;
}
}
}
}
else
{
lean_object* v___x_1263_; uint8_t v_tag_1264_; 
lean_dec(v_k_1227_);
lean_dec_ref(v_a_1226_);
v___x_1263_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powComm___closed__2, &l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powComm___closed__2_once, _init_l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_powComm___closed__2);
v_tag_1264_ = 0;
struct lean_results_1 _res = {v___x_1263_, v_tag_1264_};
return _res;
}
}
default: 
{
lean_object* v___x_1265_; uint8_t v_tag_1266_; 
lean_dec_ref(v_e_1164_);
v___x_1265_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_toPolySemiring___closed__0, &l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_toPolySemiring___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_toPolySemiring___closed__0);
v_tag_1266_ = 0;
struct lean_results_1 _res = {v___x_1265_, v_tag_1266_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_toPolySemiring___boxed(lean_object* v_e_1267_, lean_object* v_a_1268_, lean_object* v_a_1269_, lean_object* v_a_1270_, lean_object* v_a_1271_, lean_object* v_a_1272_, lean_object* v_a_1273_, lean_object* v_a_1274_, lean_object* v_a_1275_){
_start:
{
lean_object* v_res_1276_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_toPolySemiring(v_e_1267_, v_a_1268_, v_a_1269_, v_a_1270_, v_a_1271_, v_a_1272_, v_a_1273_, v_a_1274_);
v_res_1276_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1276_, 0, _res.v0);
}
lean_dec(v_a_1274_);
lean_dec_ref(v_a_1273_);
lean_dec(v_a_1272_);
lean_dec_ref(v_a_1271_);
lean_dec(v_a_1270_);
lean_dec_ref(v_a_1269_);
lean_dec_ref(v_a_1268_);
return v_res_1276_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_toPoly_x3f(lean_object* v_e_1277_, lean_object* v_a_1278_, lean_object* v_a_1279_, lean_object* v_a_1280_, lean_object* v_a_1281_, lean_object* v_a_1282_, lean_object* v_a_1283_, lean_object* v_a_1284_){
_start:
{
uint8_t v_semiring_1286_; 
v_semiring_1286_ = lean_ctor_get_uint8(v_a_1278_, sizeof(void*)*3);
if (v_semiring_1286_ == 0)
{
return l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_toPolyRing(v_e_1277_, v_a_1278_, v_a_1279_, v_a_1280_, v_a_1281_, v_a_1282_, v_a_1283_, v_a_1284_);
}
else
{
return l___private_Lean_Meta_Sym_Arith_SafePoly_0__Lean_Meta_Sym_Arith_SafePoly_toPolySemiring(v_e_1277_, v_a_1278_, v_a_1279_, v_a_1280_, v_a_1281_, v_a_1282_, v_a_1283_, v_a_1284_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_toPoly_x3f___boxed(lean_object* v_e_1291_, lean_object* v_a_1292_, lean_object* v_a_1293_, lean_object* v_a_1294_, lean_object* v_a_1295_, lean_object* v_a_1296_, lean_object* v_a_1297_, lean_object* v_a_1298_, lean_object* v_a_1299_){
_start:
{
lean_object* v_res_1300_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_toPoly_x3f(v_e_1291_, v_a_1292_, v_a_1293_, v_a_1294_, v_a_1295_, v_a_1296_, v_a_1297_, v_a_1298_);
v_res_1300_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1300_, 0, _res.v0);
}
lean_dec(v_a_1298_);
lean_dec_ref(v_a_1297_);
lean_dec(v_a_1296_);
lean_dec_ref(v_a_1295_);
lean_dec(v_a_1294_);
lean_dec_ref(v_a_1293_);
lean_dec_ref(v_a_1292_);
return v_res_1300_;
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_Arith_Types(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Arith_Poly(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_SymM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Arith_EvalNum(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Sym_Arith_SafePoly(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Sym_Arith_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Arith_Poly(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_SymM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Arith_EvalNum(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Sym_Arith_SafePoly(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_Arith_Types(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Arith_Poly(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_SymM(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Arith_EvalNum(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Sym_Arith_SafePoly(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sym_Arith_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Arith_Poly(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_SymM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Arith_EvalNum(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Arith_SafePoly(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Sym_Arith_SafePoly(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Sym_Arith_SafePoly(builtin);
}
#ifdef __cplusplus
}
#endif
