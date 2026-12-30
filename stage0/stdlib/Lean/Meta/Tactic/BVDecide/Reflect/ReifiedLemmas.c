// Lean compiler output
// Module: Lean.Meta.Tactic.BVDecide.Reflect.ReifiedLemmas
// Imports: public import Lean.Meta.Tactic.BVDecide.Reflect.Basic import Lean.Meta.Tactic.BVDecide.Reflect.ReifiedBVLogical import Lean.Meta.Tactic.BVDecide.Reflect.ReifiedBVPred import Lean.Meta.AppBuilder import Std.Tactic.BVDecide.Reflect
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
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Sym_shareCommonInc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_ReifiedBVLogical_mkNot___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkAppM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_ReifiedBVPred_mkBinPred___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_ReifiedBVLogical_ofPred___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_ReifiedBVLogical_mkGate___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_ReifiedBVLogical_mkEvalExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_ReifiedBVLogical_evalsAtAtoms(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkNatLit(lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_ReifiedBVLogical_mkRefl(lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_LemmaM_addLemma___redArg(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "lemma_congr"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___lam__0___boxed(lean_object**);
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Std"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "BVDecide"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Reflect"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "BitVec"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__4_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "cond_true"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__5_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(77, 161, 28, 104, 237, 118, 82, 71)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__6_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(160, 152, 89, 246, 197, 180, 246, 240)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__6_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__6_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(32, 92, 17, 213, 68, 211, 219, 250)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__6_value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__6_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(179, 160, 70, 158, 0, 14, 153, 5)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__6_value_aux_4),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__5_value),LEAN_SCALAR_PTR_LITERAL(71, 253, 9, 241, 22, 101, 244, 64)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__6_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Bool"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__7_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "not"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__8_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__9_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__8_value),LEAN_SCALAR_PTR_LITERAL(208, 215, 171, 150, 192, 180, 249, 22)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__9_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__10;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "BEq"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__11 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__11_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "beq"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__12 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__12_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__13_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__11_value),LEAN_SCALAR_PTR_LITERAL(195, 188, 39, 55, 57, 152, 88, 223)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__13_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__12_value),LEAN_SCALAR_PTR_LITERAL(82, 52, 243, 194, 7, 226, 90, 135)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__13 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__13_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "or"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__14 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__14_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__15_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__15_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__14_value),LEAN_SCALAR_PTR_LITERAL(90, 191, 239, 225, 113, 224, 109, 182)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__15 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__15_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__16;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondFalseLemma___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondFalseLemma___redArg___lam__0___boxed(lean_object**);
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondFalseLemma___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "cond_false"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondFalseLemma___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondFalseLemma___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondFalseLemma___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondFalseLemma___redArg___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondFalseLemma___redArg___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(77, 161, 28, 104, 237, 118, 82, 71)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondFalseLemma___redArg___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondFalseLemma___redArg___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(160, 152, 89, 246, 197, 180, 246, 240)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondFalseLemma___redArg___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondFalseLemma___redArg___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(32, 92, 17, 213, 68, 211, 219, 250)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondFalseLemma___redArg___closed__1_value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondFalseLemma___redArg___closed__1_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(179, 160, 70, 158, 0, 14, 153, 5)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondFalseLemma___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondFalseLemma___redArg___closed__1_value_aux_4),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondFalseLemma___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(186, 177, 250, 0, 252, 101, 138, 220)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondFalseLemma___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondFalseLemma___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondFalseLemma___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondFalseLemma___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondFalseLemma(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondFalseLemma___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_addCondLemmas___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_addCondLemmas___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_addCondLemmas(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_addCondLemmas___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___lam__0(lean_object* v_expr_2_, lean_object* v_a_3_, lean_object* v_lhs_4_, lean_object* v_lemmaName_5_, lean_object* v___x_6_, lean_object* v_discrExpr_7_, lean_object* v_lhsExpr_8_, lean_object* v_rhsExpr_9_, lean_object* v___x_10_, lean_object* v___x_11_, lean_object* v___x_12_, lean_object* v___x_13_, lean_object* v___x_14_, lean_object* v___x_15_, lean_object* v___y_16_, lean_object* v___y_17_, lean_object* v___y_18_, lean_object* v___y_19_, lean_object* v___y_20_, lean_object* v___y_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v___y_25_, lean_object* v___y_26_){
_start:
{
lean_object* v___y_28_; uint8_t v___y_29_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_ReifiedBVLogical_mkEvalExpr(v_expr_2_, v___y_16_, v___y_17_, v___y_18_, v___y_19_, v___y_20_, v___y_21_, v___y_22_, v___y_23_, v___y_24_, v___y_25_, v___y_26_);
v___y_28_ = _res.v0;
v___y_29_ = _res.v1;
}
if (v___y_29_ == 0)
{
lean_object* v___y_30_; uint8_t v___y_31_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_ReifiedBVLogical_evalsAtAtoms(v_a_3_, v___y_16_, v___y_17_, v___y_18_, v___y_19_, v___y_20_, v___y_21_, v___y_22_, v___y_23_, v___y_24_, v___y_25_, v___y_26_);
v___y_30_ = _res.v0;
v___y_31_ = _res.v1;
}
if (v___y_31_ == 0)
{
lean_object* v___y_33_; 
if (!lean_is_scalar(v___y_30_))
{
lean_object* v_val_44_; 
v_val_44_ = lean_ctor_get(v___y_30_, 0);
lean_inc(v_val_44_);
lean_dec_ref_known(v___y_30_, 1);
v___y_33_ = v_val_44_;
goto v___jp_32_;
}
else
{
lean_object* v___x_43_; 
lean_inc(v___y_28_);
v___x_43_ = l_Lean_Meta_Tactic_BVDecide_ReifiedBVLogical_mkRefl(v___y_28_);
v___y_33_ = v___x_43_;
goto v___jp_32_;
}
v___jp_32_:
{
lean_object* v_width_34_; lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; lean_object* v___x_41_; uint8_t v_tag_42_; 
v_width_34_ = lean_ctor_get(v_lhs_4_, 0);
lean_inc(v_width_34_);
lean_dec_ref(v_lhs_4_);
lean_inc(v___x_6_);
v___x_35_ = l_Lean_mkConst(v_lemmaName_5_, v___x_6_);
v___x_36_ = l_Lean_mkNatLit(v_width_34_);
v___x_37_ = l_Lean_mkApp4(v___x_35_, v___x_36_, v_discrExpr_7_, v_lhsExpr_8_, v_rhsExpr_9_);
v___x_38_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___lam__0___closed__0));
v___x_39_ = l_Lean_Name_mkStr6(v___x_10_, v___x_11_, v___x_12_, v___x_13_, v___x_14_, v___x_38_);
v___x_40_ = l_Lean_mkConst(v___x_39_, v___x_6_);
v___x_41_ = l_Lean_mkApp4(v___x_40_, v___x_15_, v___y_28_, v___y_33_, v___x_37_);
v_tag_42_ = 0;
struct lean_results_1 _res = {v___x_41_, v_tag_42_};
return _res;
}
}
else
{
uint8_t v_tag_45_; 
lean_dec(v___y_28_);
lean_dec_ref(v___x_15_);
lean_dec_ref(v___x_14_);
lean_dec_ref(v___x_13_);
lean_dec_ref(v___x_12_);
lean_dec_ref(v___x_11_);
lean_dec_ref(v___x_10_);
lean_dec_ref(v_rhsExpr_9_);
lean_dec_ref(v_lhsExpr_8_);
lean_dec_ref(v_discrExpr_7_);
lean_dec(v___x_6_);
lean_dec(v_lemmaName_5_);
lean_dec_ref(v_lhs_4_);
v_tag_45_ = 1;
struct lean_results_1 _res = {v___y_30_, v_tag_45_};
return _res;
}
}
else
{
lean_dec_ref(v___x_15_);
lean_dec_ref(v___x_14_);
lean_dec_ref(v___x_13_);
lean_dec_ref(v___x_12_);
lean_dec_ref(v___x_11_);
lean_dec_ref(v___x_10_);
lean_dec_ref(v_rhsExpr_9_);
lean_dec_ref(v_lhsExpr_8_);
lean_dec_ref(v_discrExpr_7_);
lean_dec(v___x_6_);
lean_dec(v_lemmaName_5_);
lean_dec_ref(v_lhs_4_);
lean_dec_ref(v_a_3_);
struct lean_results_1 _res = {v___y_28_, v___y_29_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___lam__0___boxed(lean_object** _args){
lean_object* v_expr_46_ = _args[0];
lean_object* v_a_47_ = _args[1];
lean_object* v_lhs_48_ = _args[2];
lean_object* v_lemmaName_49_ = _args[3];
lean_object* v___x_50_ = _args[4];
lean_object* v_discrExpr_51_ = _args[5];
lean_object* v_lhsExpr_52_ = _args[6];
lean_object* v_rhsExpr_53_ = _args[7];
lean_object* v___x_54_ = _args[8];
lean_object* v___x_55_ = _args[9];
lean_object* v___x_56_ = _args[10];
lean_object* v___x_57_ = _args[11];
lean_object* v___x_58_ = _args[12];
lean_object* v___x_59_ = _args[13];
lean_object* v___y_60_ = _args[14];
lean_object* v___y_61_ = _args[15];
lean_object* v___y_62_ = _args[16];
lean_object* v___y_63_ = _args[17];
lean_object* v___y_64_ = _args[18];
lean_object* v___y_65_ = _args[19];
lean_object* v___y_66_ = _args[20];
lean_object* v___y_67_ = _args[21];
lean_object* v___y_68_ = _args[22];
lean_object* v___y_69_ = _args[23];
lean_object* v___y_70_ = _args[24];
lean_object* v___y_71_ = _args[25];
_start:
{
lean_object* v_res_72_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___lam__0(v_expr_46_, v_a_47_, v_lhs_48_, v_lemmaName_49_, v___x_50_, v_discrExpr_51_, v_lhsExpr_52_, v_rhsExpr_53_, v___x_54_, v___x_55_, v___x_56_, v___x_57_, v___x_58_, v___x_59_, v___y_60_, v___y_61_, v___y_62_, v___y_63_, v___y_64_, v___y_65_, v___y_66_, v___y_67_, v___y_68_, v___y_69_, v___y_70_);
v_res_72_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_72_, 0, _res.v0);
}
lean_dec(v___y_70_);
lean_dec_ref(v___y_69_);
lean_dec(v___y_68_);
lean_dec_ref(v___y_67_);
lean_dec(v___y_66_);
lean_dec_ref(v___y_65_);
lean_dec(v___y_64_);
lean_dec_ref(v___y_63_);
lean_dec(v___y_62_);
lean_dec(v___y_61_);
lean_dec_ref(v___y_60_);
return v_res_72_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__10(void){
_start:
{
lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; 
v___x_91_ = lean_box(0);
v___x_92_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__9));
v___x_93_ = l_Lean_mkConst(v___x_92_, v___x_91_);
return v___x_93_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__16(void){
_start:
{
lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; 
v___x_103_ = lean_box(0);
v___x_104_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__15));
v___x_105_ = l_Lean_mkConst(v___x_104_, v___x_103_);
return v___x_105_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg(lean_object* v_discr_106_, lean_object* v_atom_107_, lean_object* v_lhs_108_, lean_object* v_discrExpr_109_, lean_object* v_atomExpr_110_, lean_object* v_lhsExpr_111_, lean_object* v_rhsExpr_112_, lean_object* v_a_113_, lean_object* v_a_114_, lean_object* v_a_115_, lean_object* v_a_116_, lean_object* v_a_117_, lean_object* v_a_118_){
_start:
{
lean_object* v___x_120_; lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; lean_object* v_lemmaName_124_; lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___y_129_; uint8_t v___y_130_; 
v___x_120_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__0));
v___x_121_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__1));
v___x_122_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__2));
v___x_123_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__3));
v_lemmaName_124_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__6));
v___x_125_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__7));
v___x_126_ = lean_box(0);
v___x_127_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__10, &l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__10_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__10);
lean_inc_ref(v_discrExpr_109_);
v___x_128_ = l_Lean_Expr_app___override(v___x_127_, v_discrExpr_109_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___x_128_, v_a_113_, v_a_114_, v_a_115_, v_a_116_, v_a_117_, v_a_118_);
v___y_129_ = _res.v0;
v___y_130_ = _res.v1;
}
if (v___y_130_ == 0)
{
lean_object* v___y_131_; uint8_t v___y_132_; 
lean_inc(v___y_129_);
lean_inc_ref(v_discrExpr_109_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_ReifiedBVLogical_mkNot___redArg(v_discr_106_, v_discrExpr_109_, v___y_129_, v_a_113_, v_a_114_, v_a_115_, v_a_116_, v_a_117_, v_a_118_);
v___y_131_ = _res.v0;
v___y_132_ = _res.v1;
}
if (v___y_132_ == 0)
{
lean_object* v___x_133_; lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v___x_136_; lean_object* v___x_137_; lean_object* v___y_138_; uint8_t v___y_139_; 
v___x_133_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__13));
v___x_134_ = lean_unsigned_to_nat(2u);
v___x_135_ = lean_mk_empty_array_with_capacity(v___x_134_);
lean_inc_ref(v_atomExpr_110_);
v___x_136_ = lean_array_push(v___x_135_, v_atomExpr_110_);
lean_inc_ref(v_lhsExpr_111_);
v___x_137_ = lean_array_push(v___x_136_, v_lhsExpr_111_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAppM(v___x_133_, v___x_137_, v_a_115_, v_a_116_, v_a_117_, v_a_118_);
v___y_138_ = _res.v0;
v___y_139_ = _res.v1;
}
if (v___y_139_ == 0)
{
lean_object* v___y_140_; uint8_t v___y_141_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___y_138_, v_a_113_, v_a_114_, v_a_115_, v_a_116_, v_a_117_, v_a_118_);
v___y_140_ = _res.v0;
v___y_141_ = _res.v1;
}
if (v___y_141_ == 0)
{
uint8_t v___x_142_; lean_object* v___y_143_; uint8_t v___y_144_; 
v___x_142_ = 0;
lean_inc(v___y_140_);
lean_inc_ref(v_lhsExpr_111_);
lean_inc_ref(v_lhs_108_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_ReifiedBVPred_mkBinPred___redArg(v_atom_107_, v_lhs_108_, v_atomExpr_110_, v_lhsExpr_111_, v___x_142_, v___y_140_, v_a_113_, v_a_114_, v_a_115_, v_a_116_, v_a_117_, v_a_118_);
v___y_143_ = _res.v0;
v___y_144_ = _res.v1;
}
if (v___y_144_ == 0)
{
if (lean_obj_tag(v___y_143_) == 1)
{
lean_object* v_val_145_; lean_object* v___x_147_; uint8_t v_isShared_148_; uint8_t v_isSharedCheck_169_; 
v_val_145_ = lean_ctor_get(v___y_143_, 0);
v_isSharedCheck_169_ = !lean_is_exclusive(v___y_143_);
if (v_isSharedCheck_169_ == 0)
{
v___x_147_ = v___y_143_;
v_isShared_148_ = v_isSharedCheck_169_;
goto v_resetjp_146_;
}
else
{
lean_inc(v_val_145_);
lean_dec(v___y_143_);
v___x_147_ = lean_box(0);
v_isShared_148_ = v_isSharedCheck_169_;
goto v_resetjp_146_;
}
v_resetjp_146_:
{
lean_object* v___y_149_; uint8_t v___y_150_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_ReifiedBVLogical_ofPred___redArg(v_val_145_, v_a_113_, v_a_114_, v_a_115_, v_a_116_, v_a_117_, v_a_118_);
v___y_149_ = _res.v0;
v___y_150_ = _res.v1;
}
if (v___y_150_ == 0)
{
lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v___y_153_; uint8_t v___y_154_; 
v___x_151_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__16, &l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__16_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__16);
lean_inc(v___y_140_);
lean_inc(v___y_129_);
v___x_152_ = l_Lean_mkAppB(v___x_151_, v___y_129_, v___y_140_);
lean_inc_ref(v___x_152_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___x_152_, v_a_113_, v_a_114_, v_a_115_, v_a_116_, v_a_117_, v_a_118_);
v___y_153_ = _res.v0;
v___y_154_ = _res.v1;
}
if (v___y_154_ == 0)
{
uint8_t v___x_155_; lean_object* v___y_156_; uint8_t v___y_157_; 
v___x_155_ = 3;
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_ReifiedBVLogical_mkGate___redArg(v___y_131_, v___y_149_, v___y_129_, v___y_140_, v___x_155_, v___y_153_, v_a_113_, v_a_114_, v_a_115_, v_a_116_, v_a_117_, v_a_118_);
v___y_156_ = _res.v0;
v___y_157_ = _res.v1;
}
if (v___y_157_ == 0)
{
lean_object* v_bvExpr_158_; lean_object* v_expr_159_; lean_object* v___f_160_; lean_object* v___x_161_; lean_object* v___x_163_; 
v_bvExpr_158_ = lean_ctor_get(v___y_156_, 0);
lean_inc_ref(v_bvExpr_158_);
v_expr_159_ = lean_ctor_get(v___y_156_, 3);
lean_inc_ref_n(v_expr_159_, 2);
v___f_160_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___lam__0___boxed), 26, 14);
lean_closure_set(v___f_160_, 0, v_expr_159_);
lean_closure_set(v___f_160_, 1, v___y_156_);
lean_closure_set(v___f_160_, 2, v_lhs_108_);
lean_closure_set(v___f_160_, 3, v_lemmaName_124_);
lean_closure_set(v___f_160_, 4, v___x_126_);
lean_closure_set(v___f_160_, 5, v_discrExpr_109_);
lean_closure_set(v___f_160_, 6, v_lhsExpr_111_);
lean_closure_set(v___f_160_, 7, v_rhsExpr_112_);
lean_closure_set(v___f_160_, 8, v___x_120_);
lean_closure_set(v___f_160_, 9, v___x_121_);
lean_closure_set(v___f_160_, 10, v___x_122_);
lean_closure_set(v___f_160_, 11, v___x_123_);
lean_closure_set(v___f_160_, 12, v___x_125_);
lean_closure_set(v___f_160_, 13, v___x_152_);
v___x_161_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_161_, 0, v_bvExpr_158_);
lean_ctor_set(v___x_161_, 1, v___f_160_);
lean_ctor_set(v___x_161_, 2, v_expr_159_);
if (v_isShared_148_ == 0)
{
lean_ctor_set(v___x_147_, 0, v___x_161_);
v___x_163_ = v___x_147_;
goto v_reusejp_162_;
}
else
{
lean_object* v_reuseFailAlloc_165_; 
v_reuseFailAlloc_165_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_165_, 0, v___x_161_);
v___x_163_ = v_reuseFailAlloc_165_;
goto v_reusejp_162_;
}
v_reusejp_162_:
{
uint8_t v_tag_164_; 
v_tag_164_ = 0;
struct lean_results_1 _res = {v___x_163_, v_tag_164_};
return _res;
}
}
else
{
uint8_t v_tag_166_; 
lean_dec_ref(v___x_152_);
lean_del_object(v___x_147_);
lean_dec_ref(v_rhsExpr_112_);
lean_dec_ref(v_lhsExpr_111_);
lean_dec_ref(v_discrExpr_109_);
lean_dec_ref(v_lhs_108_);
v_tag_166_ = 1;
struct lean_results_1 _res = {v___y_156_, v_tag_166_};
return _res;
}
}
else
{
uint8_t v_tag_167_; 
lean_dec_ref(v___x_152_);
lean_dec(v___y_149_);
lean_del_object(v___x_147_);
lean_dec(v___y_140_);
lean_dec(v___y_131_);
lean_dec(v___y_129_);
lean_dec_ref(v_rhsExpr_112_);
lean_dec_ref(v_lhsExpr_111_);
lean_dec_ref(v_discrExpr_109_);
lean_dec_ref(v_lhs_108_);
v_tag_167_ = 1;
struct lean_results_1 _res = {v___y_153_, v_tag_167_};
return _res;
}
}
else
{
uint8_t v_tag_168_; 
lean_del_object(v___x_147_);
lean_dec(v___y_140_);
lean_dec(v___y_131_);
lean_dec(v___y_129_);
lean_dec_ref(v_rhsExpr_112_);
lean_dec_ref(v_lhsExpr_111_);
lean_dec_ref(v_discrExpr_109_);
lean_dec_ref(v_lhs_108_);
v_tag_168_ = 1;
struct lean_results_1 _res = {v___y_149_, v_tag_168_};
return _res;
}
}
}
else
{
lean_object* v___x_170_; uint8_t v_tag_171_; 
lean_dec(v___y_143_);
lean_dec(v___y_140_);
lean_dec(v___y_131_);
lean_dec(v___y_129_);
lean_dec_ref(v_rhsExpr_112_);
lean_dec_ref(v_lhsExpr_111_);
lean_dec_ref(v_discrExpr_109_);
lean_dec_ref(v_lhs_108_);
v___x_170_ = lean_box(0);
v_tag_171_ = 0;
struct lean_results_1 _res = {v___x_170_, v_tag_171_};
return _res;
}
}
else
{
uint8_t v_tag_172_; 
lean_dec(v___y_140_);
lean_dec(v___y_131_);
lean_dec(v___y_129_);
lean_dec_ref(v_rhsExpr_112_);
lean_dec_ref(v_lhsExpr_111_);
lean_dec_ref(v_discrExpr_109_);
lean_dec_ref(v_lhs_108_);
v_tag_172_ = 1;
struct lean_results_1 _res = {v___y_143_, v_tag_172_};
return _res;
}
}
else
{
uint8_t v_tag_173_; 
lean_dec(v___y_131_);
lean_dec(v___y_129_);
lean_dec_ref(v_rhsExpr_112_);
lean_dec_ref(v_lhsExpr_111_);
lean_dec_ref(v_atomExpr_110_);
lean_dec_ref(v_discrExpr_109_);
lean_dec_ref(v_lhs_108_);
lean_dec_ref(v_atom_107_);
v_tag_173_ = 1;
struct lean_results_1 _res = {v___y_140_, v_tag_173_};
return _res;
}
}
else
{
uint8_t v_tag_174_; 
lean_dec(v___y_131_);
lean_dec(v___y_129_);
lean_dec_ref(v_rhsExpr_112_);
lean_dec_ref(v_lhsExpr_111_);
lean_dec_ref(v_atomExpr_110_);
lean_dec_ref(v_discrExpr_109_);
lean_dec_ref(v_lhs_108_);
lean_dec_ref(v_atom_107_);
v_tag_174_ = 1;
struct lean_results_1 _res = {v___y_138_, v_tag_174_};
return _res;
}
}
else
{
uint8_t v_tag_175_; 
lean_dec(v___y_129_);
lean_dec_ref(v_rhsExpr_112_);
lean_dec_ref(v_lhsExpr_111_);
lean_dec_ref(v_atomExpr_110_);
lean_dec_ref(v_discrExpr_109_);
lean_dec_ref(v_lhs_108_);
lean_dec_ref(v_atom_107_);
v_tag_175_ = 1;
struct lean_results_1 _res = {v___y_131_, v_tag_175_};
return _res;
}
}
else
{
uint8_t v_tag_176_; 
lean_dec_ref(v_rhsExpr_112_);
lean_dec_ref(v_lhsExpr_111_);
lean_dec_ref(v_atomExpr_110_);
lean_dec_ref(v_discrExpr_109_);
lean_dec_ref(v_lhs_108_);
lean_dec_ref(v_atom_107_);
lean_dec_ref(v_discr_106_);
v_tag_176_ = 1;
struct lean_results_1 _res = {v___y_129_, v_tag_176_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___boxed(lean_object* v_discr_177_, lean_object* v_atom_178_, lean_object* v_lhs_179_, lean_object* v_discrExpr_180_, lean_object* v_atomExpr_181_, lean_object* v_lhsExpr_182_, lean_object* v_rhsExpr_183_, lean_object* v_a_184_, lean_object* v_a_185_, lean_object* v_a_186_, lean_object* v_a_187_, lean_object* v_a_188_, lean_object* v_a_189_, lean_object* v_a_190_){
_start:
{
lean_object* v_res_191_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg(v_discr_177_, v_atom_178_, v_lhs_179_, v_discrExpr_180_, v_atomExpr_181_, v_lhsExpr_182_, v_rhsExpr_183_, v_a_184_, v_a_185_, v_a_186_, v_a_187_, v_a_188_, v_a_189_);
v_res_191_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_191_, 0, _res.v0);
}
lean_dec(v_a_189_);
lean_dec_ref(v_a_188_);
lean_dec(v_a_187_);
lean_dec_ref(v_a_186_);
lean_dec(v_a_185_);
lean_dec_ref(v_a_184_);
return v_res_191_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma(lean_object* v_discr_192_, lean_object* v_atom_193_, lean_object* v_lhs_194_, lean_object* v_discrExpr_195_, lean_object* v_atomExpr_196_, lean_object* v_lhsExpr_197_, lean_object* v_rhsExpr_198_, lean_object* v_a_199_, lean_object* v_a_200_, lean_object* v_a_201_, lean_object* v_a_202_, lean_object* v_a_203_, lean_object* v_a_204_, lean_object* v_a_205_, lean_object* v_a_206_, lean_object* v_a_207_, lean_object* v_a_208_, lean_object* v_a_209_){
_start:
{
return l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg(v_discr_192_, v_atom_193_, v_lhs_194_, v_discrExpr_195_, v_atomExpr_196_, v_lhsExpr_197_, v_rhsExpr_198_, v_a_204_, v_a_205_, v_a_206_, v_a_207_, v_a_208_, v_a_209_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___boxed(lean_object** _args){
lean_object* v_discr_213_ = _args[0];
lean_object* v_atom_214_ = _args[1];
lean_object* v_lhs_215_ = _args[2];
lean_object* v_discrExpr_216_ = _args[3];
lean_object* v_atomExpr_217_ = _args[4];
lean_object* v_lhsExpr_218_ = _args[5];
lean_object* v_rhsExpr_219_ = _args[6];
lean_object* v_a_220_ = _args[7];
lean_object* v_a_221_ = _args[8];
lean_object* v_a_222_ = _args[9];
lean_object* v_a_223_ = _args[10];
lean_object* v_a_224_ = _args[11];
lean_object* v_a_225_ = _args[12];
lean_object* v_a_226_ = _args[13];
lean_object* v_a_227_ = _args[14];
lean_object* v_a_228_ = _args[15];
lean_object* v_a_229_ = _args[16];
lean_object* v_a_230_ = _args[17];
lean_object* v_a_231_ = _args[18];
_start:
{
lean_object* v_res_232_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma(v_discr_213_, v_atom_214_, v_lhs_215_, v_discrExpr_216_, v_atomExpr_217_, v_lhsExpr_218_, v_rhsExpr_219_, v_a_220_, v_a_221_, v_a_222_, v_a_223_, v_a_224_, v_a_225_, v_a_226_, v_a_227_, v_a_228_, v_a_229_, v_a_230_);
v_res_232_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_232_, 0, _res.v0);
}
lean_dec(v_a_230_);
lean_dec_ref(v_a_229_);
lean_dec(v_a_228_);
lean_dec_ref(v_a_227_);
lean_dec(v_a_226_);
lean_dec_ref(v_a_225_);
lean_dec(v_a_224_);
lean_dec_ref(v_a_223_);
lean_dec(v_a_222_);
lean_dec(v_a_221_);
lean_dec_ref(v_a_220_);
return v_res_232_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondFalseLemma___redArg___lam__0(lean_object* v_expr_233_, lean_object* v_a_234_, lean_object* v_rhs_235_, lean_object* v_lemmaName_236_, lean_object* v___x_237_, lean_object* v_discrExpr_238_, lean_object* v_lhsExpr_239_, lean_object* v_rhsExpr_240_, lean_object* v___x_241_, lean_object* v___x_242_, lean_object* v___x_243_, lean_object* v___x_244_, lean_object* v___x_245_, lean_object* v___x_246_, lean_object* v___y_247_, lean_object* v___y_248_, lean_object* v___y_249_, lean_object* v___y_250_, lean_object* v___y_251_, lean_object* v___y_252_, lean_object* v___y_253_, lean_object* v___y_254_, lean_object* v___y_255_, lean_object* v___y_256_, lean_object* v___y_257_){
_start:
{
lean_object* v___y_259_; uint8_t v___y_260_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_ReifiedBVLogical_mkEvalExpr(v_expr_233_, v___y_247_, v___y_248_, v___y_249_, v___y_250_, v___y_251_, v___y_252_, v___y_253_, v___y_254_, v___y_255_, v___y_256_, v___y_257_);
v___y_259_ = _res.v0;
v___y_260_ = _res.v1;
}
if (v___y_260_ == 0)
{
lean_object* v___y_261_; uint8_t v___y_262_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_ReifiedBVLogical_evalsAtAtoms(v_a_234_, v___y_247_, v___y_248_, v___y_249_, v___y_250_, v___y_251_, v___y_252_, v___y_253_, v___y_254_, v___y_255_, v___y_256_, v___y_257_);
v___y_261_ = _res.v0;
v___y_262_ = _res.v1;
}
if (v___y_262_ == 0)
{
lean_object* v___y_264_; 
if (!lean_is_scalar(v___y_261_))
{
lean_object* v_val_275_; 
v_val_275_ = lean_ctor_get(v___y_261_, 0);
lean_inc(v_val_275_);
lean_dec_ref_known(v___y_261_, 1);
v___y_264_ = v_val_275_;
goto v___jp_263_;
}
else
{
lean_object* v___x_274_; 
lean_inc(v___y_259_);
v___x_274_ = l_Lean_Meta_Tactic_BVDecide_ReifiedBVLogical_mkRefl(v___y_259_);
v___y_264_ = v___x_274_;
goto v___jp_263_;
}
v___jp_263_:
{
lean_object* v_width_265_; lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; uint8_t v_tag_273_; 
v_width_265_ = lean_ctor_get(v_rhs_235_, 0);
lean_inc(v_width_265_);
lean_dec_ref(v_rhs_235_);
lean_inc(v___x_237_);
v___x_266_ = l_Lean_mkConst(v_lemmaName_236_, v___x_237_);
v___x_267_ = l_Lean_mkNatLit(v_width_265_);
v___x_268_ = l_Lean_mkApp4(v___x_266_, v___x_267_, v_discrExpr_238_, v_lhsExpr_239_, v_rhsExpr_240_);
v___x_269_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___lam__0___closed__0));
v___x_270_ = l_Lean_Name_mkStr6(v___x_241_, v___x_242_, v___x_243_, v___x_244_, v___x_245_, v___x_269_);
v___x_271_ = l_Lean_mkConst(v___x_270_, v___x_237_);
v___x_272_ = l_Lean_mkApp4(v___x_271_, v___x_246_, v___y_259_, v___y_264_, v___x_268_);
v_tag_273_ = 0;
struct lean_results_1 _res = {v___x_272_, v_tag_273_};
return _res;
}
}
else
{
uint8_t v_tag_276_; 
lean_dec(v___y_259_);
lean_dec_ref(v___x_246_);
lean_dec_ref(v___x_245_);
lean_dec_ref(v___x_244_);
lean_dec_ref(v___x_243_);
lean_dec_ref(v___x_242_);
lean_dec_ref(v___x_241_);
lean_dec_ref(v_rhsExpr_240_);
lean_dec_ref(v_lhsExpr_239_);
lean_dec_ref(v_discrExpr_238_);
lean_dec(v___x_237_);
lean_dec(v_lemmaName_236_);
lean_dec_ref(v_rhs_235_);
v_tag_276_ = 1;
struct lean_results_1 _res = {v___y_261_, v_tag_276_};
return _res;
}
}
else
{
lean_dec_ref(v___x_246_);
lean_dec_ref(v___x_245_);
lean_dec_ref(v___x_244_);
lean_dec_ref(v___x_243_);
lean_dec_ref(v___x_242_);
lean_dec_ref(v___x_241_);
lean_dec_ref(v_rhsExpr_240_);
lean_dec_ref(v_lhsExpr_239_);
lean_dec_ref(v_discrExpr_238_);
lean_dec(v___x_237_);
lean_dec(v_lemmaName_236_);
lean_dec_ref(v_rhs_235_);
lean_dec_ref(v_a_234_);
struct lean_results_1 _res = {v___y_259_, v___y_260_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondFalseLemma___redArg___lam__0___boxed(lean_object** _args){
lean_object* v_expr_277_ = _args[0];
lean_object* v_a_278_ = _args[1];
lean_object* v_rhs_279_ = _args[2];
lean_object* v_lemmaName_280_ = _args[3];
lean_object* v___x_281_ = _args[4];
lean_object* v_discrExpr_282_ = _args[5];
lean_object* v_lhsExpr_283_ = _args[6];
lean_object* v_rhsExpr_284_ = _args[7];
lean_object* v___x_285_ = _args[8];
lean_object* v___x_286_ = _args[9];
lean_object* v___x_287_ = _args[10];
lean_object* v___x_288_ = _args[11];
lean_object* v___x_289_ = _args[12];
lean_object* v___x_290_ = _args[13];
lean_object* v___y_291_ = _args[14];
lean_object* v___y_292_ = _args[15];
lean_object* v___y_293_ = _args[16];
lean_object* v___y_294_ = _args[17];
lean_object* v___y_295_ = _args[18];
lean_object* v___y_296_ = _args[19];
lean_object* v___y_297_ = _args[20];
lean_object* v___y_298_ = _args[21];
lean_object* v___y_299_ = _args[22];
lean_object* v___y_300_ = _args[23];
lean_object* v___y_301_ = _args[24];
lean_object* v___y_302_ = _args[25];
_start:
{
lean_object* v_res_303_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondFalseLemma___redArg___lam__0(v_expr_277_, v_a_278_, v_rhs_279_, v_lemmaName_280_, v___x_281_, v_discrExpr_282_, v_lhsExpr_283_, v_rhsExpr_284_, v___x_285_, v___x_286_, v___x_287_, v___x_288_, v___x_289_, v___x_290_, v___y_291_, v___y_292_, v___y_293_, v___y_294_, v___y_295_, v___y_296_, v___y_297_, v___y_298_, v___y_299_, v___y_300_, v___y_301_);
v_res_303_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_303_, 0, _res.v0);
}
lean_dec(v___y_301_);
lean_dec_ref(v___y_300_);
lean_dec(v___y_299_);
lean_dec_ref(v___y_298_);
lean_dec(v___y_297_);
lean_dec_ref(v___y_296_);
lean_dec(v___y_295_);
lean_dec_ref(v___y_294_);
lean_dec(v___y_293_);
lean_dec(v___y_292_);
lean_dec_ref(v___y_291_);
return v_res_303_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondFalseLemma___redArg(lean_object* v_discr_312_, lean_object* v_atom_313_, lean_object* v_rhs_314_, lean_object* v_discrExpr_315_, lean_object* v_atomExpr_316_, lean_object* v_lhsExpr_317_, lean_object* v_rhsExpr_318_, lean_object* v_a_319_, lean_object* v_a_320_, lean_object* v_a_321_, lean_object* v_a_322_, lean_object* v_a_323_, lean_object* v_a_324_){
_start:
{
lean_object* v___x_326_; lean_object* v___x_327_; lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v_lemmaName_330_; lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v___x_335_; lean_object* v___y_336_; uint8_t v___y_337_; 
v___x_326_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__0));
v___x_327_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__1));
v___x_328_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__2));
v___x_329_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__3));
v_lemmaName_330_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondFalseLemma___redArg___closed__1));
v___x_331_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__13));
v___x_332_ = lean_unsigned_to_nat(2u);
v___x_333_ = lean_mk_empty_array_with_capacity(v___x_332_);
lean_inc_ref(v_atomExpr_316_);
v___x_334_ = lean_array_push(v___x_333_, v_atomExpr_316_);
lean_inc_ref(v_rhsExpr_318_);
v___x_335_ = lean_array_push(v___x_334_, v_rhsExpr_318_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAppM(v___x_331_, v___x_335_, v_a_321_, v_a_322_, v_a_323_, v_a_324_);
v___y_336_ = _res.v0;
v___y_337_ = _res.v1;
}
if (v___y_337_ == 0)
{
lean_object* v___y_338_; uint8_t v___y_339_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___y_336_, v_a_319_, v_a_320_, v_a_321_, v_a_322_, v_a_323_, v_a_324_);
v___y_338_ = _res.v0;
v___y_339_ = _res.v1;
}
if (v___y_339_ == 0)
{
uint8_t v___x_340_; lean_object* v___y_341_; uint8_t v___y_342_; 
v___x_340_ = 0;
lean_inc(v___y_338_);
lean_inc_ref(v_rhsExpr_318_);
lean_inc_ref(v_rhs_314_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_ReifiedBVPred_mkBinPred___redArg(v_atom_313_, v_rhs_314_, v_atomExpr_316_, v_rhsExpr_318_, v___x_340_, v___y_338_, v_a_319_, v_a_320_, v_a_321_, v_a_322_, v_a_323_, v_a_324_);
v___y_341_ = _res.v0;
v___y_342_ = _res.v1;
}
if (v___y_342_ == 0)
{
if (lean_obj_tag(v___y_341_) == 1)
{
lean_object* v_val_343_; lean_object* v___x_345_; uint8_t v_isShared_346_; uint8_t v_isSharedCheck_369_; 
v_val_343_ = lean_ctor_get(v___y_341_, 0);
v_isSharedCheck_369_ = !lean_is_exclusive(v___y_341_);
if (v_isSharedCheck_369_ == 0)
{
v___x_345_ = v___y_341_;
v_isShared_346_ = v_isSharedCheck_369_;
goto v_resetjp_344_;
}
else
{
lean_inc(v_val_343_);
lean_dec(v___y_341_);
v___x_345_ = lean_box(0);
v_isShared_346_ = v_isSharedCheck_369_;
goto v_resetjp_344_;
}
v_resetjp_344_:
{
lean_object* v___y_347_; uint8_t v___y_348_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_ReifiedBVLogical_ofPred___redArg(v_val_343_, v_a_319_, v_a_320_, v_a_321_, v_a_322_, v_a_323_, v_a_324_);
v___y_347_ = _res.v0;
v___y_348_ = _res.v1;
}
if (v___y_348_ == 0)
{
lean_object* v___x_349_; lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v___y_353_; uint8_t v___y_354_; 
v___x_349_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__7));
v___x_350_ = lean_box(0);
v___x_351_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__16, &l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__16_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg___closed__16);
lean_inc(v___y_338_);
lean_inc_ref(v_discrExpr_315_);
v___x_352_ = l_Lean_mkAppB(v___x_351_, v_discrExpr_315_, v___y_338_);
lean_inc_ref(v___x_352_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___x_352_, v_a_319_, v_a_320_, v_a_321_, v_a_322_, v_a_323_, v_a_324_);
v___y_353_ = _res.v0;
v___y_354_ = _res.v1;
}
if (v___y_354_ == 0)
{
uint8_t v___x_355_; lean_object* v___y_356_; uint8_t v___y_357_; 
v___x_355_ = 3;
lean_inc_ref(v_discrExpr_315_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_ReifiedBVLogical_mkGate___redArg(v_discr_312_, v___y_347_, v_discrExpr_315_, v___y_338_, v___x_355_, v___y_353_, v_a_319_, v_a_320_, v_a_321_, v_a_322_, v_a_323_, v_a_324_);
v___y_356_ = _res.v0;
v___y_357_ = _res.v1;
}
if (v___y_357_ == 0)
{
lean_object* v_bvExpr_358_; lean_object* v_expr_359_; lean_object* v___f_360_; lean_object* v___x_361_; lean_object* v___x_363_; 
v_bvExpr_358_ = lean_ctor_get(v___y_356_, 0);
lean_inc_ref(v_bvExpr_358_);
v_expr_359_ = lean_ctor_get(v___y_356_, 3);
lean_inc_ref_n(v_expr_359_, 2);
v___f_360_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondFalseLemma___redArg___lam__0___boxed), 26, 14);
lean_closure_set(v___f_360_, 0, v_expr_359_);
lean_closure_set(v___f_360_, 1, v___y_356_);
lean_closure_set(v___f_360_, 2, v_rhs_314_);
lean_closure_set(v___f_360_, 3, v_lemmaName_330_);
lean_closure_set(v___f_360_, 4, v___x_350_);
lean_closure_set(v___f_360_, 5, v_discrExpr_315_);
lean_closure_set(v___f_360_, 6, v_lhsExpr_317_);
lean_closure_set(v___f_360_, 7, v_rhsExpr_318_);
lean_closure_set(v___f_360_, 8, v___x_326_);
lean_closure_set(v___f_360_, 9, v___x_327_);
lean_closure_set(v___f_360_, 10, v___x_328_);
lean_closure_set(v___f_360_, 11, v___x_329_);
lean_closure_set(v___f_360_, 12, v___x_349_);
lean_closure_set(v___f_360_, 13, v___x_352_);
v___x_361_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_361_, 0, v_bvExpr_358_);
lean_ctor_set(v___x_361_, 1, v___f_360_);
lean_ctor_set(v___x_361_, 2, v_expr_359_);
if (v_isShared_346_ == 0)
{
lean_ctor_set(v___x_345_, 0, v___x_361_);
v___x_363_ = v___x_345_;
goto v_reusejp_362_;
}
else
{
lean_object* v_reuseFailAlloc_365_; 
v_reuseFailAlloc_365_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_365_, 0, v___x_361_);
v___x_363_ = v_reuseFailAlloc_365_;
goto v_reusejp_362_;
}
v_reusejp_362_:
{
uint8_t v_tag_364_; 
v_tag_364_ = 0;
struct lean_results_1 _res = {v___x_363_, v_tag_364_};
return _res;
}
}
else
{
uint8_t v_tag_366_; 
lean_dec_ref(v___x_352_);
lean_del_object(v___x_345_);
lean_dec_ref(v_rhsExpr_318_);
lean_dec_ref(v_lhsExpr_317_);
lean_dec_ref(v_discrExpr_315_);
lean_dec_ref(v_rhs_314_);
v_tag_366_ = 1;
struct lean_results_1 _res = {v___y_356_, v_tag_366_};
return _res;
}
}
else
{
uint8_t v_tag_367_; 
lean_dec_ref(v___x_352_);
lean_dec(v___y_347_);
lean_del_object(v___x_345_);
lean_dec(v___y_338_);
lean_dec_ref(v_rhsExpr_318_);
lean_dec_ref(v_lhsExpr_317_);
lean_dec_ref(v_discrExpr_315_);
lean_dec_ref(v_rhs_314_);
lean_dec_ref(v_discr_312_);
v_tag_367_ = 1;
struct lean_results_1 _res = {v___y_353_, v_tag_367_};
return _res;
}
}
else
{
uint8_t v_tag_368_; 
lean_del_object(v___x_345_);
lean_dec(v___y_338_);
lean_dec_ref(v_rhsExpr_318_);
lean_dec_ref(v_lhsExpr_317_);
lean_dec_ref(v_discrExpr_315_);
lean_dec_ref(v_rhs_314_);
lean_dec_ref(v_discr_312_);
v_tag_368_ = 1;
struct lean_results_1 _res = {v___y_347_, v_tag_368_};
return _res;
}
}
}
else
{
lean_object* v___x_370_; uint8_t v_tag_371_; 
lean_dec(v___y_341_);
lean_dec(v___y_338_);
lean_dec_ref(v_rhsExpr_318_);
lean_dec_ref(v_lhsExpr_317_);
lean_dec_ref(v_discrExpr_315_);
lean_dec_ref(v_rhs_314_);
lean_dec_ref(v_discr_312_);
v___x_370_ = lean_box(0);
v_tag_371_ = 0;
struct lean_results_1 _res = {v___x_370_, v_tag_371_};
return _res;
}
}
else
{
uint8_t v_tag_372_; 
lean_dec(v___y_338_);
lean_dec_ref(v_rhsExpr_318_);
lean_dec_ref(v_lhsExpr_317_);
lean_dec_ref(v_discrExpr_315_);
lean_dec_ref(v_rhs_314_);
lean_dec_ref(v_discr_312_);
v_tag_372_ = 1;
struct lean_results_1 _res = {v___y_341_, v_tag_372_};
return _res;
}
}
else
{
uint8_t v_tag_373_; 
lean_dec_ref(v_rhsExpr_318_);
lean_dec_ref(v_lhsExpr_317_);
lean_dec_ref(v_atomExpr_316_);
lean_dec_ref(v_discrExpr_315_);
lean_dec_ref(v_rhs_314_);
lean_dec_ref(v_atom_313_);
lean_dec_ref(v_discr_312_);
v_tag_373_ = 1;
struct lean_results_1 _res = {v___y_338_, v_tag_373_};
return _res;
}
}
else
{
uint8_t v_tag_374_; 
lean_dec_ref(v_rhsExpr_318_);
lean_dec_ref(v_lhsExpr_317_);
lean_dec_ref(v_atomExpr_316_);
lean_dec_ref(v_discrExpr_315_);
lean_dec_ref(v_rhs_314_);
lean_dec_ref(v_atom_313_);
lean_dec_ref(v_discr_312_);
v_tag_374_ = 1;
struct lean_results_1 _res = {v___y_336_, v_tag_374_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondFalseLemma___redArg___boxed(lean_object* v_discr_375_, lean_object* v_atom_376_, lean_object* v_rhs_377_, lean_object* v_discrExpr_378_, lean_object* v_atomExpr_379_, lean_object* v_lhsExpr_380_, lean_object* v_rhsExpr_381_, lean_object* v_a_382_, lean_object* v_a_383_, lean_object* v_a_384_, lean_object* v_a_385_, lean_object* v_a_386_, lean_object* v_a_387_, lean_object* v_a_388_){
_start:
{
lean_object* v_res_389_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondFalseLemma___redArg(v_discr_375_, v_atom_376_, v_rhs_377_, v_discrExpr_378_, v_atomExpr_379_, v_lhsExpr_380_, v_rhsExpr_381_, v_a_382_, v_a_383_, v_a_384_, v_a_385_, v_a_386_, v_a_387_);
v_res_389_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_389_, 0, _res.v0);
}
lean_dec(v_a_387_);
lean_dec_ref(v_a_386_);
lean_dec(v_a_385_);
lean_dec_ref(v_a_384_);
lean_dec(v_a_383_);
lean_dec_ref(v_a_382_);
return v_res_389_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondFalseLemma(lean_object* v_discr_390_, lean_object* v_atom_391_, lean_object* v_rhs_392_, lean_object* v_discrExpr_393_, lean_object* v_atomExpr_394_, lean_object* v_lhsExpr_395_, lean_object* v_rhsExpr_396_, lean_object* v_a_397_, lean_object* v_a_398_, lean_object* v_a_399_, lean_object* v_a_400_, lean_object* v_a_401_, lean_object* v_a_402_, lean_object* v_a_403_, lean_object* v_a_404_, lean_object* v_a_405_, lean_object* v_a_406_, lean_object* v_a_407_){
_start:
{
return l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondFalseLemma___redArg(v_discr_390_, v_atom_391_, v_rhs_392_, v_discrExpr_393_, v_atomExpr_394_, v_lhsExpr_395_, v_rhsExpr_396_, v_a_402_, v_a_403_, v_a_404_, v_a_405_, v_a_406_, v_a_407_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondFalseLemma___boxed(lean_object** _args){
lean_object* v_discr_411_ = _args[0];
lean_object* v_atom_412_ = _args[1];
lean_object* v_rhs_413_ = _args[2];
lean_object* v_discrExpr_414_ = _args[3];
lean_object* v_atomExpr_415_ = _args[4];
lean_object* v_lhsExpr_416_ = _args[5];
lean_object* v_rhsExpr_417_ = _args[6];
lean_object* v_a_418_ = _args[7];
lean_object* v_a_419_ = _args[8];
lean_object* v_a_420_ = _args[9];
lean_object* v_a_421_ = _args[10];
lean_object* v_a_422_ = _args[11];
lean_object* v_a_423_ = _args[12];
lean_object* v_a_424_ = _args[13];
lean_object* v_a_425_ = _args[14];
lean_object* v_a_426_ = _args[15];
lean_object* v_a_427_ = _args[16];
lean_object* v_a_428_ = _args[17];
lean_object* v_a_429_ = _args[18];
_start:
{
lean_object* v_res_430_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondFalseLemma(v_discr_411_, v_atom_412_, v_rhs_413_, v_discrExpr_414_, v_atomExpr_415_, v_lhsExpr_416_, v_rhsExpr_417_, v_a_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_, v_a_424_, v_a_425_, v_a_426_, v_a_427_, v_a_428_);
v_res_430_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_430_, 0, _res.v0);
}
lean_dec(v_a_428_);
lean_dec_ref(v_a_427_);
lean_dec(v_a_426_);
lean_dec_ref(v_a_425_);
lean_dec(v_a_424_);
lean_dec_ref(v_a_423_);
lean_dec(v_a_422_);
lean_dec_ref(v_a_421_);
lean_dec(v_a_420_);
lean_dec(v_a_419_);
lean_dec_ref(v_a_418_);
return v_res_430_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_addCondLemmas___redArg(lean_object* v_discr_431_, lean_object* v_atom_432_, lean_object* v_lhs_433_, lean_object* v_rhs_434_, lean_object* v_discrExpr_435_, lean_object* v_atomExpr_436_, lean_object* v_lhsExpr_437_, lean_object* v_rhsExpr_438_, lean_object* v_a_439_, lean_object* v_a_440_, lean_object* v_a_441_, lean_object* v_a_442_, lean_object* v_a_443_, lean_object* v_a_444_, lean_object* v_a_445_){
_start:
{
lean_object* v___y_447_; uint8_t v___y_448_; 
lean_inc_ref(v_rhsExpr_438_);
lean_inc_ref(v_lhsExpr_437_);
lean_inc_ref(v_atomExpr_436_);
lean_inc_ref(v_discrExpr_435_);
lean_inc_ref(v_atom_432_);
lean_inc_ref(v_discr_431_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondTrueLemma___redArg(v_discr_431_, v_atom_432_, v_lhs_433_, v_discrExpr_435_, v_atomExpr_436_, v_lhsExpr_437_, v_rhsExpr_438_, v_a_440_, v_a_441_, v_a_442_, v_a_443_, v_a_444_, v_a_445_);
v___y_447_ = _res.v0;
v___y_448_ = _res.v1;
}
if (v___y_448_ == 0)
{
if (lean_obj_tag(v___y_447_) == 1)
{
lean_object* v_val_449_; lean_object* v___y_450_; uint8_t v___y_451_; 
v_val_449_ = lean_ctor_get(v___y_447_, 0);
lean_inc(v_val_449_);
lean_dec_ref_known(v___y_447_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_LemmaM_addLemma___redArg(v_val_449_, v_a_439_);
v___y_450_ = _res.v0;
v___y_451_ = _res.v1;
}
if (v___y_451_ == 0)
{
lean_object* v___y_452_; uint8_t v___y_453_; 
lean_dec(v___y_450_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas_0__Lean_Meta_Tactic_BVDecide_addCondLemmas_mkCondFalseLemma___redArg(v_discr_431_, v_atom_432_, v_rhs_434_, v_discrExpr_435_, v_atomExpr_436_, v_lhsExpr_437_, v_rhsExpr_438_, v_a_440_, v_a_441_, v_a_442_, v_a_443_, v_a_444_, v_a_445_);
v___y_452_ = _res.v0;
v___y_453_ = _res.v1;
}
if (v___y_453_ == 0)
{
if (lean_obj_tag(v___y_452_) == 1)
{
lean_object* v_val_454_; 
v_val_454_ = lean_ctor_get(v___y_452_, 0);
lean_inc(v_val_454_);
lean_dec_ref_known(v___y_452_, 1);
return l_Lean_Meta_Tactic_BVDecide_LemmaM_addLemma___redArg(v_val_454_, v_a_439_);
}
else
{
lean_object* v___x_457_; uint8_t v_tag_458_; 
lean_dec(v___y_452_);
v___x_457_ = lean_box(0);
v_tag_458_ = 0;
struct lean_results_1 _res = {v___x_457_, v_tag_458_};
return _res;
}
}
else
{
uint8_t v_tag_459_; 
v_tag_459_ = 1;
struct lean_results_1 _res = {v___y_452_, v_tag_459_};
return _res;
}
}
else
{
lean_dec_ref(v_rhsExpr_438_);
lean_dec_ref(v_lhsExpr_437_);
lean_dec_ref(v_atomExpr_436_);
lean_dec_ref(v_discrExpr_435_);
lean_dec_ref(v_rhs_434_);
lean_dec_ref(v_atom_432_);
lean_dec_ref(v_discr_431_);
struct lean_results_1 _res = {v___y_450_, v___y_451_};
return _res;
}
}
else
{
lean_object* v___x_460_; uint8_t v_tag_461_; 
lean_dec(v___y_447_);
lean_dec_ref(v_rhsExpr_438_);
lean_dec_ref(v_lhsExpr_437_);
lean_dec_ref(v_atomExpr_436_);
lean_dec_ref(v_discrExpr_435_);
lean_dec_ref(v_rhs_434_);
lean_dec_ref(v_atom_432_);
lean_dec_ref(v_discr_431_);
v___x_460_ = lean_box(0);
v_tag_461_ = 0;
struct lean_results_1 _res = {v___x_460_, v_tag_461_};
return _res;
}
}
else
{
uint8_t v_tag_462_; 
lean_dec_ref(v_rhsExpr_438_);
lean_dec_ref(v_lhsExpr_437_);
lean_dec_ref(v_atomExpr_436_);
lean_dec_ref(v_discrExpr_435_);
lean_dec_ref(v_rhs_434_);
lean_dec_ref(v_atom_432_);
lean_dec_ref(v_discr_431_);
v_tag_462_ = 1;
struct lean_results_1 _res = {v___y_447_, v_tag_462_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_addCondLemmas___redArg___boxed(lean_object* v_discr_463_, lean_object* v_atom_464_, lean_object* v_lhs_465_, lean_object* v_rhs_466_, lean_object* v_discrExpr_467_, lean_object* v_atomExpr_468_, lean_object* v_lhsExpr_469_, lean_object* v_rhsExpr_470_, lean_object* v_a_471_, lean_object* v_a_472_, lean_object* v_a_473_, lean_object* v_a_474_, lean_object* v_a_475_, lean_object* v_a_476_, lean_object* v_a_477_, lean_object* v_a_478_){
_start:
{
lean_object* v_res_479_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_addCondLemmas___redArg(v_discr_463_, v_atom_464_, v_lhs_465_, v_rhs_466_, v_discrExpr_467_, v_atomExpr_468_, v_lhsExpr_469_, v_rhsExpr_470_, v_a_471_, v_a_472_, v_a_473_, v_a_474_, v_a_475_, v_a_476_, v_a_477_);
v_res_479_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_479_, 0, _res.v0);
}
lean_dec(v_a_477_);
lean_dec_ref(v_a_476_);
lean_dec(v_a_475_);
lean_dec_ref(v_a_474_);
lean_dec(v_a_473_);
lean_dec_ref(v_a_472_);
lean_dec(v_a_471_);
return v_res_479_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_addCondLemmas(lean_object* v_discr_480_, lean_object* v_atom_481_, lean_object* v_lhs_482_, lean_object* v_rhs_483_, lean_object* v_discrExpr_484_, lean_object* v_atomExpr_485_, lean_object* v_lhsExpr_486_, lean_object* v_rhsExpr_487_, lean_object* v_a_488_, lean_object* v_a_489_, lean_object* v_a_490_, lean_object* v_a_491_, lean_object* v_a_492_, lean_object* v_a_493_, lean_object* v_a_494_, lean_object* v_a_495_, lean_object* v_a_496_, lean_object* v_a_497_, lean_object* v_a_498_, lean_object* v_a_499_){
_start:
{
return l_Lean_Meta_Tactic_BVDecide_addCondLemmas___redArg(v_discr_480_, v_atom_481_, v_lhs_482_, v_rhs_483_, v_discrExpr_484_, v_atomExpr_485_, v_lhsExpr_486_, v_rhsExpr_487_, v_a_488_, v_a_494_, v_a_495_, v_a_496_, v_a_497_, v_a_498_, v_a_499_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_addCondLemmas___boxed(lean_object** _args){
lean_object* v_discr_503_ = _args[0];
lean_object* v_atom_504_ = _args[1];
lean_object* v_lhs_505_ = _args[2];
lean_object* v_rhs_506_ = _args[3];
lean_object* v_discrExpr_507_ = _args[4];
lean_object* v_atomExpr_508_ = _args[5];
lean_object* v_lhsExpr_509_ = _args[6];
lean_object* v_rhsExpr_510_ = _args[7];
lean_object* v_a_511_ = _args[8];
lean_object* v_a_512_ = _args[9];
lean_object* v_a_513_ = _args[10];
lean_object* v_a_514_ = _args[11];
lean_object* v_a_515_ = _args[12];
lean_object* v_a_516_ = _args[13];
lean_object* v_a_517_ = _args[14];
lean_object* v_a_518_ = _args[15];
lean_object* v_a_519_ = _args[16];
lean_object* v_a_520_ = _args[17];
lean_object* v_a_521_ = _args[18];
lean_object* v_a_522_ = _args[19];
lean_object* v_a_523_ = _args[20];
_start:
{
lean_object* v_res_524_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_addCondLemmas(v_discr_503_, v_atom_504_, v_lhs_505_, v_rhs_506_, v_discrExpr_507_, v_atomExpr_508_, v_lhsExpr_509_, v_rhsExpr_510_, v_a_511_, v_a_512_, v_a_513_, v_a_514_, v_a_515_, v_a_516_, v_a_517_, v_a_518_, v_a_519_, v_a_520_, v_a_521_, v_a_522_);
v_res_524_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_524_, 0, _res.v0);
}
lean_dec(v_a_522_);
lean_dec_ref(v_a_521_);
lean_dec(v_a_520_);
lean_dec_ref(v_a_519_);
lean_dec(v_a_518_);
lean_dec_ref(v_a_517_);
lean_dec(v_a_516_);
lean_dec_ref(v_a_515_);
lean_dec(v_a_514_);
lean_dec(v_a_513_);
lean_dec_ref(v_a_512_);
lean_dec(v_a_511_);
return v_res_524_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Reflect_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedBVLogical(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedBVPred(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_AppBuilder(uint8_t builtin);
lean_object* runtime_initialize_Std_Tactic_BVDecide_Reflect(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Reflect_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedBVLogical(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedBVPred(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Tactic_BVDecide_Reflect(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_BVDecide_Reflect_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedBVLogical(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedBVPred(uint8_t builtin);
lean_object* initialize_Lean_Meta_AppBuilder(uint8_t builtin);
lean_object* initialize_Std_Tactic_BVDecide_Reflect(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_BVDecide_Reflect_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedBVLogical(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedBVPred(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Tactic_BVDecide_Reflect(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_BVDecide_Reflect_ReifiedLemmas(builtin);
}
#ifdef __cplusplus
}
#endif
