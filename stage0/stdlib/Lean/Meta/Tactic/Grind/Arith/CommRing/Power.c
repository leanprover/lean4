// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.Arith.CommRing.Power
// Imports: import Init.Grind import Lean.Meta.Tactic.Grind.Arith.Simproc import Lean.Meta.NatInstTesters public import Lean.Meta.Tactic.Grind.PropagatorAttr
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
lean_object* lean_st_ref_get(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Grind_Goal_getENode(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
struct lean_results_1 l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstHAddNat___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkMul(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_grind_preprocess(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getGeneration___redArg(lean_object*, lean_object*);
lean_object* lean_grind_internalize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_mkSemiringThm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_grind_mk_eq_proof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_Result_getProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_pushEqCore___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___closed__0_value;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HAdd"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___closed__1 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___closed__1_value;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hAdd"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___closed__2 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___closed__2_value;
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(221, 239, 47, 196, 170, 166, 59, 144)}};
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___closed__3_value_aux_0),((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(134, 172, 115, 219, 189, 252, 56, 148)}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___closed__3 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___closed__3_value;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___closed__4 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___closed__4_value;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Grind"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___closed__5 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___closed__5_value;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Semiring"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___closed__6 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___closed__6_value;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "pow_add_congr"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___closed__7 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___closed__7_value;
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___closed__8_value_aux_0),((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___closed__5_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___closed__8_value_aux_1),((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___closed__6_value),LEAN_SCALAR_PTR_LITERAL(246, 150, 10, 46, 185, 54, 59, 167)}};
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___closed__8_value_aux_2),((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(66, 167, 3, 17, 68, 5, 224, 21)}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___closed__8 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___closed__8_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___boxed(lean_object**);
static const lean_string_object l_Lean_Meta_Grind_Arith_CommRing_propagatePower___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HPow"};
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_propagatePower___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_propagatePower___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_CommRing_propagatePower___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hPow"};
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_propagatePower___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_propagatePower___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_CommRing_propagatePower___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_propagatePower___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 188, 136, 200, 106, 253, 76, 178)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_CommRing_propagatePower___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_propagatePower___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_propagatePower___closed__1_value),LEAN_SCALAR_PTR_LITERAL(32, 63, 208, 57, 56, 184, 164, 144)}};
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_propagatePower___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_propagatePower___closed__2_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_CommRing_propagatePower___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_propagatePower___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_propagatePower___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_CommRing_propagatePower___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_propagatePower___closed__3_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_propagatePower___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_propagatePower___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_propagatePower(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_propagatePower___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Power_0__Lean_Meta_Grind_Arith_CommRing_propagatePower___regBuiltin_Lean_Meta_Grind_Arith_CommRing_propagatePower_declare__1_00___x40_Lean_Meta_Tactic_Grind_Arith_CommRing_Power_905482453____hygCtx___hyg_15_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Power_0__Lean_Meta_Grind_Arith_CommRing_propagatePower___regBuiltin_Lean_Meta_Grind_Arith_CommRing_propagatePower_declare__1_00___x40_Lean_Meta_Tactic_Grind_Arith_CommRing_Power_905482453____hygCtx___hyg_15____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___lam__0(lean_object* v_x_1_, lean_object* v___y_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_, lean_object* v___y_7_, lean_object* v___y_8_, lean_object* v___y_9_, lean_object* v___y_10_, lean_object* v___y_11_){
_start:
{
lean_object* v___x_13_; uint8_t v_tag_14_; 
v___x_13_ = lean_box(0);
v_tag_14_ = 0;
struct lean_results_1 _res = {v___x_13_, v_tag_14_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___lam__0___boxed(lean_object* v_x_15_, lean_object* v___y_16_, lean_object* v___y_17_, lean_object* v___y_18_, lean_object* v___y_19_, lean_object* v___y_20_, lean_object* v___y_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v___y_25_, lean_object* v___y_26_){
_start:
{
lean_object* v_res_27_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___lam__0(v_x_15_, v___y_16_, v___y_17_, v___y_18_, v___y_19_, v___y_20_, v___y_21_, v___y_22_, v___y_23_, v___y_24_, v___y_25_);
v_res_27_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_27_, 0, _res.v0);
}
lean_dec(v___y_25_);
lean_dec_ref(v___y_24_);
lean_dec(v___y_23_);
lean_dec_ref(v___y_22_);
lean_dec(v___y_21_);
lean_dec_ref(v___y_20_);
lean_dec(v___y_19_);
lean_dec_ref(v___y_18_);
lean_dec(v___y_17_);
lean_dec(v___y_16_);
return v_res_27_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg(lean_object* v_a_44_, lean_object* v_a_45_, lean_object* v_e_46_, lean_object* v_a_47_, lean_object* v_a_48_, lean_object* v_a_49_, lean_object* v___y_50_, lean_object* v___y_51_, lean_object* v___y_52_, lean_object* v___y_53_, lean_object* v___y_54_, lean_object* v___y_55_, lean_object* v___y_56_, lean_object* v___y_57_, lean_object* v___y_58_, lean_object* v___y_59_){
_start:
{
lean_object* v_snd_61_; lean_object* v___x_63_; uint8_t v_isShared_64_; uint8_t v_isSharedCheck_174_; 
v_snd_61_ = lean_ctor_get(v_a_49_, 1);
v_isSharedCheck_174_ = !lean_is_exclusive(v_a_49_);
if (v_isSharedCheck_174_ == 0)
{
lean_object* v_unused_175_; 
v_unused_175_ = lean_ctor_get(v_a_49_, 0);
lean_dec(v_unused_175_);
v___x_63_ = v_a_49_;
v_isShared_64_ = v_isSharedCheck_174_;
goto v_resetjp_62_;
}
else
{
lean_inc(v_snd_61_);
lean_dec(v_a_49_);
v___x_63_ = lean_box(0);
v_isShared_64_ = v_isSharedCheck_174_;
goto v_resetjp_62_;
}
v_resetjp_62_:
{
lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___y_67_; uint8_t v___y_68_; 
v___x_65_ = lean_box(0);
v___x_66_ = lean_st_ref_get(v___y_50_);
lean_inc(v_snd_61_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v___x_66_, v_snd_61_, v___y_56_, v___y_57_, v___y_58_, v___y_59_);
v___y_67_ = _res.v0;
v___y_68_ = _res.v1;
}
lean_dec(v___x_66_);
if (v___y_68_ == 0)
{
lean_object* v_self_69_; lean_object* v_next_70_; lean_object* v___y_86_; lean_object* v___y_89_; uint8_t v___y_90_; 
v_self_69_ = lean_ctor_get(v___y_67_, 0);
lean_inc_ref_n(v_self_69_, 2);
v_next_70_ = lean_ctor_get(v___y_67_, 1);
lean_inc_ref(v_next_70_);
lean_dec(v___y_67_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_self_69_, v___y_57_);
v___y_89_ = _res.v0;
v___y_90_ = _res.v1;
}
if (v___y_90_ == 0)
{
lean_object* v___x_91_; uint8_t v___x_92_; 
v___x_91_ = l_Lean_Expr_cleanupAnnotations(v___y_89_);
lean_dec(v___y_89_);
v___x_92_ = l_Lean_Expr_isApp(v___x_91_);
if (v___x_92_ == 0)
{
lean_object* v___x_93_; lean_object* v___x_94_; 
lean_dec_ref(v___x_91_);
lean_dec_ref(v_self_69_);
v___x_93_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___lam__0(v___x_93_, v___y_50_, v___y_51_, v___y_52_, v___y_53_, v___y_54_, v___y_55_, v___y_56_, v___y_57_, v___y_58_, v___y_59_);
v___x_94_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_94_, 0, _res.v0);
}
v___y_86_ = v___x_94_;
goto v___jp_85_;
}
else
{
lean_object* v___x_95_; uint8_t v___x_96_; 
v___x_95_ = l_Lean_Expr_appFnCleanup___redArg(v___x_91_);
v___x_96_ = l_Lean_Expr_isApp(v___x_95_);
if (v___x_96_ == 0)
{
lean_object* v___x_97_; lean_object* v___x_98_; 
lean_dec_ref(v___x_95_);
lean_dec_ref(v___x_91_);
lean_dec_ref(v_self_69_);
v___x_97_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___lam__0(v___x_97_, v___y_50_, v___y_51_, v___y_52_, v___y_53_, v___y_54_, v___y_55_, v___y_56_, v___y_57_, v___y_58_, v___y_59_);
v___x_98_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_98_, 0, _res.v0);
}
v___y_86_ = v___x_98_;
goto v___jp_85_;
}
else
{
lean_object* v___x_99_; uint8_t v___x_100_; 
v___x_99_ = l_Lean_Expr_appFnCleanup___redArg(v___x_95_);
v___x_100_ = l_Lean_Expr_isApp(v___x_99_);
if (v___x_100_ == 0)
{
lean_object* v___x_101_; lean_object* v___x_102_; 
lean_dec_ref(v___x_99_);
lean_dec_ref(v___x_95_);
lean_dec_ref(v___x_91_);
lean_dec_ref(v_self_69_);
v___x_101_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___lam__0(v___x_101_, v___y_50_, v___y_51_, v___y_52_, v___y_53_, v___y_54_, v___y_55_, v___y_56_, v___y_57_, v___y_58_, v___y_59_);
v___x_102_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_102_, 0, _res.v0);
}
v___y_86_ = v___x_102_;
goto v___jp_85_;
}
else
{
lean_object* v___x_103_; uint8_t v___x_104_; 
v___x_103_ = l_Lean_Expr_appFnCleanup___redArg(v___x_99_);
v___x_104_ = l_Lean_Expr_isApp(v___x_103_);
if (v___x_104_ == 0)
{
lean_object* v___x_105_; lean_object* v___x_106_; 
lean_dec_ref(v___x_103_);
lean_dec_ref(v___x_99_);
lean_dec_ref(v___x_95_);
lean_dec_ref(v___x_91_);
lean_dec_ref(v_self_69_);
v___x_105_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___lam__0(v___x_105_, v___y_50_, v___y_51_, v___y_52_, v___y_53_, v___y_54_, v___y_55_, v___y_56_, v___y_57_, v___y_58_, v___y_59_);
v___x_106_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_106_, 0, _res.v0);
}
v___y_86_ = v___x_106_;
goto v___jp_85_;
}
else
{
lean_object* v___x_107_; uint8_t v___x_108_; 
v___x_107_ = l_Lean_Expr_appFnCleanup___redArg(v___x_103_);
v___x_108_ = l_Lean_Expr_isApp(v___x_107_);
if (v___x_108_ == 0)
{
lean_object* v___x_109_; lean_object* v___x_110_; 
lean_dec_ref(v___x_107_);
lean_dec_ref(v___x_103_);
lean_dec_ref(v___x_99_);
lean_dec_ref(v___x_95_);
lean_dec_ref(v___x_91_);
lean_dec_ref(v_self_69_);
v___x_109_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___lam__0(v___x_109_, v___y_50_, v___y_51_, v___y_52_, v___y_53_, v___y_54_, v___y_55_, v___y_56_, v___y_57_, v___y_58_, v___y_59_);
v___x_110_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_110_, 0, _res.v0);
}
v___y_86_ = v___x_110_;
goto v___jp_85_;
}
else
{
lean_object* v___x_111_; uint8_t v___x_112_; 
v___x_111_ = l_Lean_Expr_appFnCleanup___redArg(v___x_107_);
v___x_112_ = l_Lean_Expr_isApp(v___x_111_);
if (v___x_112_ == 0)
{
lean_object* v___x_113_; lean_object* v___x_114_; 
lean_dec_ref(v___x_111_);
lean_dec_ref(v___x_107_);
lean_dec_ref(v___x_103_);
lean_dec_ref(v___x_99_);
lean_dec_ref(v___x_95_);
lean_dec_ref(v___x_91_);
lean_dec_ref(v_self_69_);
v___x_113_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___lam__0(v___x_113_, v___y_50_, v___y_51_, v___y_52_, v___y_53_, v___y_54_, v___y_55_, v___y_56_, v___y_57_, v___y_58_, v___y_59_);
v___x_114_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_114_, 0, _res.v0);
}
v___y_86_ = v___x_114_;
goto v___jp_85_;
}
else
{
lean_object* v___x_115_; lean_object* v___x_116_; uint8_t v___x_117_; 
v___x_115_ = l_Lean_Expr_appFnCleanup___redArg(v___x_111_);
v___x_116_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___closed__3));
v___x_117_ = l_Lean_Expr_isConstOf(v___x_115_, v___x_116_);
lean_dec_ref(v___x_115_);
if (v___x_117_ == 0)
{
lean_object* v___x_118_; lean_object* v___x_119_; 
lean_dec_ref(v___x_111_);
lean_dec_ref(v___x_107_);
lean_dec_ref(v___x_103_);
lean_dec_ref(v___x_99_);
lean_dec_ref(v___x_95_);
lean_dec_ref(v___x_91_);
lean_dec_ref(v_self_69_);
v___x_118_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___lam__0(v___x_118_, v___y_50_, v___y_51_, v___y_52_, v___y_53_, v___y_54_, v___y_55_, v___y_56_, v___y_57_, v___y_58_, v___y_59_);
v___x_119_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_119_, 0, _res.v0);
}
v___y_86_ = v___x_119_;
goto v___jp_85_;
}
else
{
lean_object* v_arg_120_; size_t v___x_121_; size_t v___x_122_; uint8_t v___x_123_; 
v_arg_120_ = lean_ctor_get(v___x_111_, 1);
lean_inc_ref(v_arg_120_);
lean_dec_ref(v___x_111_);
v___x_121_ = lean_ptr_addr(v_a_45_);
v___x_122_ = lean_ptr_addr(v_arg_120_);
lean_dec_ref(v_arg_120_);
v___x_123_ = lean_usize_dec_eq(v___x_121_, v___x_122_);
if (v___x_123_ == 0)
{
lean_dec_ref(v___x_107_);
lean_dec_ref(v___x_103_);
lean_dec_ref(v___x_99_);
lean_dec_ref(v___x_95_);
lean_dec_ref(v___x_91_);
lean_dec_ref(v_self_69_);
goto v___jp_71_;
}
else
{
lean_object* v_arg_124_; size_t v___x_125_; size_t v___x_126_; uint8_t v___x_127_; 
v_arg_124_ = lean_ctor_get(v___x_107_, 1);
lean_inc_ref(v_arg_124_);
lean_dec_ref(v___x_107_);
v___x_125_ = lean_ptr_addr(v_a_45_);
v___x_126_ = lean_ptr_addr(v_arg_124_);
lean_dec_ref(v_arg_124_);
v___x_127_ = lean_usize_dec_eq(v___x_125_, v___x_126_);
if (v___x_127_ == 0)
{
lean_dec_ref(v___x_103_);
lean_dec_ref(v___x_99_);
lean_dec_ref(v___x_95_);
lean_dec_ref(v___x_91_);
lean_dec_ref(v_self_69_);
goto v___jp_71_;
}
else
{
lean_object* v_arg_128_; size_t v___x_129_; size_t v___x_130_; uint8_t v___x_131_; 
v_arg_128_ = lean_ctor_get(v___x_103_, 1);
lean_inc_ref(v_arg_128_);
lean_dec_ref(v___x_103_);
v___x_129_ = lean_ptr_addr(v_a_45_);
v___x_130_ = lean_ptr_addr(v_arg_128_);
lean_dec_ref(v_arg_128_);
v___x_131_ = lean_usize_dec_eq(v___x_129_, v___x_130_);
if (v___x_131_ == 0)
{
lean_dec_ref(v___x_99_);
lean_dec_ref(v___x_95_);
lean_dec_ref(v___x_91_);
lean_dec_ref(v_self_69_);
goto v___jp_71_;
}
else
{
lean_object* v_arg_132_; lean_object* v_arg_133_; lean_object* v_arg_134_; lean_object* v___y_135_; uint8_t v___y_136_; 
v_arg_132_ = lean_ctor_get(v___x_91_, 1);
lean_inc_ref(v_arg_132_);
lean_dec_ref(v___x_91_);
v_arg_133_ = lean_ctor_get(v___x_95_, 1);
lean_inc_ref(v_arg_133_);
lean_dec_ref(v___x_95_);
v_arg_134_ = lean_ctor_get(v___x_99_, 1);
lean_inc_ref(v_arg_134_);
lean_dec_ref(v___x_99_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHAddNat___redArg(v_arg_134_, v___y_57_);
v___y_135_ = _res.v0;
v___y_136_ = _res.v1;
}
if (v___y_136_ == 0)
{
uint8_t v___x_137_; 
v___x_137_ = lean_unbox(v___y_135_);
lean_dec(v___y_135_);
if (v___x_137_ == 0)
{
lean_dec_ref(v_arg_133_);
lean_dec_ref(v_arg_132_);
lean_dec_ref(v_self_69_);
goto v___jp_71_;
}
else
{
lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; lean_object* v___y_142_; uint8_t v___y_143_; 
v___x_138_ = l_Lean_Expr_appFn_x21(v_e_46_);
v___x_139_ = l_Lean_Expr_appFn_x21(v___x_138_);
lean_dec_ref(v___x_138_);
lean_inc_ref(v_arg_133_);
lean_inc_ref_n(v_a_47_, 2);
lean_inc_ref(v___x_139_);
v___x_140_ = l_Lean_mkAppB(v___x_139_, v_a_47_, v_arg_133_);
lean_inc_ref(v_arg_132_);
v___x_141_ = l_Lean_mkAppB(v___x_139_, v_a_47_, v_arg_132_);
{
struct lean_results_1 _res = l_Lean_Meta_mkMul(v___x_140_, v___x_141_, v___y_56_, v___y_57_, v___y_58_, v___y_59_);
v___y_142_ = _res.v0;
v___y_143_ = _res.v1;
}
if (v___y_143_ == 0)
{
lean_object* v___x_144_; 
v___x_144_ = lean_grind_preprocess(v___y_142_, v___y_50_, v___y_51_, v___y_52_, v___y_53_, v___y_54_, v___y_55_, v___y_56_, v___y_57_, v___y_58_, v___y_59_);
if (lean_ptr_tag(v___x_144_) == 0)
{
lean_object* v_a_145_; lean_object* v___y_146_; uint8_t v___y_147_; 
v_a_145_ = lean_ctor_get(v___x_144_, 0);
lean_inc(v_a_145_);
lean_dec_ref_known(v___x_144_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v_e_46_, v___y_50_);
v___y_146_ = _res.v0;
v___y_147_ = _res.v1;
}
if (v___y_147_ == 0)
{
lean_object* v_expr_148_; lean_object* v___x_149_; 
v_expr_148_ = lean_ctor_get(v_a_145_, 0);
lean_inc_ref_n(v_expr_148_, 2);
v___x_149_ = lean_grind_internalize(v_expr_148_, v___y_146_, v___x_65_, v___y_50_, v___y_51_, v___y_52_, v___y_53_, v___y_54_, v___y_55_, v___y_56_, v___y_57_, v___y_58_, v___y_59_);
if (lean_ptr_tag(v___x_149_) == 0)
{
lean_object* v___x_150_; lean_object* v___y_151_; uint8_t v___y_152_; 
lean_dec_ref_known(v___x_149_, 1);
v___x_150_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___closed__8));
lean_inc_ref(v_a_48_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_mkSemiringThm(v___x_150_, v_a_48_, v___y_56_, v___y_57_, v___y_58_, v___y_59_);
v___y_151_ = _res.v0;
v___y_152_ = _res.v1;
}
if (v___y_152_ == 0)
{
if (lean_obj_tag(v___y_151_) == 1)
{
lean_object* v_val_153_; lean_object* v___x_154_; 
v_val_153_ = lean_ctor_get(v___y_151_, 0);
lean_inc(v_val_153_);
lean_dec_ref_known(v___y_151_, 1);
lean_inc_ref(v_a_44_);
v___x_154_ = lean_grind_mk_eq_proof(v_a_44_, v_self_69_, v___y_50_, v___y_51_, v___y_52_, v___y_53_, v___y_54_, v___y_55_, v___y_56_, v___y_57_, v___y_58_, v___y_59_);
if (lean_ptr_tag(v___x_154_) == 0)
{
lean_object* v_a_155_; lean_object* v___y_156_; uint8_t v___y_157_; 
v_a_155_ = lean_ctor_get(v___x_154_, 0);
lean_inc(v_a_155_);
lean_dec_ref_known(v___x_154_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Result_getProof(v_a_145_, v___y_56_, v___y_57_, v___y_58_, v___y_59_);
v___y_156_ = _res.v0;
v___y_157_ = _res.v1;
}
if (v___y_157_ == 0)
{
lean_object* v___x_158_; uint8_t v___x_159_; lean_object* v___x_160_; 
lean_inc_ref(v_a_44_);
lean_inc_ref(v_expr_148_);
lean_inc_ref(v_a_47_);
v___x_158_ = l_Lean_mkApp7(v_val_153_, v_a_47_, v_expr_148_, v_a_44_, v_arg_133_, v_arg_132_, v_a_155_, v___y_156_);
v___x_159_ = 0;
lean_inc_ref(v_e_46_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_pushEqCore___redArg(v_e_46_, v_expr_148_, v___x_158_, v___x_159_, v___y_50_, v___y_52_, v___y_56_, v___y_57_, v___y_58_, v___y_59_);
v___x_160_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_160_, 0, _res.v0);
}
v___y_86_ = v___x_160_;
goto v___jp_85_;
}
else
{
uint8_t v_tag_161_; 
lean_dec(v_a_155_);
lean_dec(v_val_153_);
lean_dec_ref(v_expr_148_);
lean_dec_ref(v_arg_133_);
lean_dec_ref(v_arg_132_);
lean_dec_ref(v_next_70_);
lean_del_object(v___x_63_);
lean_dec(v_snd_61_);
lean_dec_ref(v_a_48_);
lean_dec_ref(v_a_47_);
lean_dec_ref(v_e_46_);
lean_dec_ref(v_a_44_);
v_tag_161_ = 1;
struct lean_results_1 _res = {v___y_156_, v_tag_161_};
return _res;
}
}
else
{
lean_object* v_a_162_; uint8_t v_tag_163_; 
lean_dec(v_val_153_);
lean_dec_ref(v_expr_148_);
lean_dec(v_a_145_);
lean_dec_ref(v_arg_133_);
lean_dec_ref(v_arg_132_);
lean_dec_ref(v_next_70_);
lean_del_object(v___x_63_);
lean_dec(v_snd_61_);
lean_dec_ref(v_a_48_);
lean_dec_ref(v_a_47_);
lean_dec_ref(v_e_46_);
lean_dec_ref(v_a_44_);
v_a_162_ = lean_ctor_get(v___x_154_, 0);
lean_inc(v_a_162_);
lean_dec_ref_known(v___x_154_, 1);
v_tag_163_ = 1;
struct lean_results_1 _res = {v_a_162_, v_tag_163_};
return _res;
}
}
else
{
lean_dec(v___y_151_);
lean_dec_ref(v_expr_148_);
lean_dec(v_a_145_);
lean_dec_ref(v_arg_133_);
lean_dec_ref(v_arg_132_);
lean_dec_ref(v_self_69_);
goto v___jp_71_;
}
}
else
{
uint8_t v_tag_164_; 
lean_dec_ref(v_expr_148_);
lean_dec(v_a_145_);
lean_dec_ref(v_arg_133_);
lean_dec_ref(v_arg_132_);
lean_dec_ref(v_next_70_);
lean_dec_ref(v_self_69_);
lean_del_object(v___x_63_);
lean_dec(v_snd_61_);
lean_dec_ref(v_a_48_);
lean_dec_ref(v_a_47_);
lean_dec_ref(v_e_46_);
lean_dec_ref(v_a_44_);
v_tag_164_ = 1;
struct lean_results_1 _res = {v___y_151_, v_tag_164_};
return _res;
}
}
else
{
lean_object* v_a_165_; uint8_t v_tag_166_; 
lean_dec_ref(v_expr_148_);
lean_dec(v_a_145_);
lean_dec_ref(v_arg_133_);
lean_dec_ref(v_arg_132_);
lean_dec_ref(v_next_70_);
lean_dec_ref(v_self_69_);
lean_del_object(v___x_63_);
lean_dec(v_snd_61_);
lean_dec_ref(v_a_48_);
lean_dec_ref(v_a_47_);
lean_dec_ref(v_e_46_);
lean_dec_ref(v_a_44_);
v_a_165_ = lean_ctor_get(v___x_149_, 0);
lean_inc(v_a_165_);
lean_dec_ref_known(v___x_149_, 1);
v_tag_166_ = 1;
struct lean_results_1 _res = {v_a_165_, v_tag_166_};
return _res;
}
}
else
{
uint8_t v_tag_167_; 
lean_dec(v_a_145_);
lean_dec_ref(v_arg_133_);
lean_dec_ref(v_arg_132_);
lean_dec_ref(v_next_70_);
lean_dec_ref(v_self_69_);
lean_del_object(v___x_63_);
lean_dec(v_snd_61_);
lean_dec_ref(v_a_48_);
lean_dec_ref(v_a_47_);
lean_dec_ref(v_e_46_);
lean_dec_ref(v_a_44_);
v_tag_167_ = 1;
struct lean_results_1 _res = {v___y_146_, v_tag_167_};
return _res;
}
}
else
{
lean_object* v_a_168_; uint8_t v_tag_169_; 
lean_dec_ref(v_arg_133_);
lean_dec_ref(v_arg_132_);
lean_dec_ref(v_next_70_);
lean_dec_ref(v_self_69_);
lean_del_object(v___x_63_);
lean_dec(v_snd_61_);
lean_dec_ref(v_a_48_);
lean_dec_ref(v_a_47_);
lean_dec_ref(v_e_46_);
lean_dec_ref(v_a_44_);
v_a_168_ = lean_ctor_get(v___x_144_, 0);
lean_inc(v_a_168_);
lean_dec_ref_known(v___x_144_, 1);
v_tag_169_ = 1;
struct lean_results_1 _res = {v_a_168_, v_tag_169_};
return _res;
}
}
else
{
uint8_t v_tag_170_; 
lean_dec_ref(v_arg_133_);
lean_dec_ref(v_arg_132_);
lean_dec_ref(v_next_70_);
lean_dec_ref(v_self_69_);
lean_del_object(v___x_63_);
lean_dec(v_snd_61_);
lean_dec_ref(v_a_48_);
lean_dec_ref(v_a_47_);
lean_dec_ref(v_e_46_);
lean_dec_ref(v_a_44_);
v_tag_170_ = 1;
struct lean_results_1 _res = {v___y_142_, v_tag_170_};
return _res;
}
}
}
else
{
uint8_t v_tag_171_; 
lean_dec_ref(v_arg_133_);
lean_dec_ref(v_arg_132_);
lean_dec_ref(v_next_70_);
lean_dec_ref(v_self_69_);
lean_del_object(v___x_63_);
lean_dec(v_snd_61_);
lean_dec_ref(v_a_48_);
lean_dec_ref(v_a_47_);
lean_dec_ref(v_e_46_);
lean_dec_ref(v_a_44_);
v_tag_171_ = 1;
struct lean_results_1 _res = {v___y_135_, v_tag_171_};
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
}
else
{
uint8_t v_tag_172_; 
lean_dec_ref(v_next_70_);
lean_dec_ref(v_self_69_);
lean_del_object(v___x_63_);
lean_dec(v_snd_61_);
lean_dec_ref(v_a_48_);
lean_dec_ref(v_a_47_);
lean_dec_ref(v_e_46_);
lean_dec_ref(v_a_44_);
v_tag_172_ = 1;
struct lean_results_1 _res = {v___y_89_, v_tag_172_};
return _res;
}
v___jp_71_:
{
size_t v___x_72_; size_t v___x_73_; uint8_t v___x_74_; 
v___x_72_ = lean_ptr_addr(v_next_70_);
v___x_73_ = lean_ptr_addr(v_a_44_);
v___x_74_ = lean_usize_dec_eq(v___x_72_, v___x_73_);
if (v___x_74_ == 0)
{
lean_object* v___x_76_; 
lean_dec(v_snd_61_);
if (v_isShared_64_ == 0)
{
lean_ctor_set(v___x_63_, 1, v_next_70_);
lean_ctor_set(v___x_63_, 0, v___x_65_);
v___x_76_ = v___x_63_;
goto v_reusejp_75_;
}
else
{
lean_object* v_reuseFailAlloc_79_; 
v_reuseFailAlloc_79_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_79_, 0, v___x_65_);
lean_ctor_set(v_reuseFailAlloc_79_, 1, v_next_70_);
v___x_76_ = v_reuseFailAlloc_79_;
goto v_reusejp_75_;
}
v_reusejp_75_:
{
v_a_49_ = v___x_76_;
goto _start;
}
}
else
{
lean_object* v___x_80_; lean_object* v___x_82_; 
lean_dec_ref(v_next_70_);
lean_dec_ref(v_a_48_);
lean_dec_ref(v_a_47_);
lean_dec_ref(v_e_46_);
lean_dec_ref(v_a_44_);
v___x_80_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___closed__0));
if (v_isShared_64_ == 0)
{
lean_ctor_set(v___x_63_, 0, v___x_80_);
v___x_82_ = v___x_63_;
goto v_reusejp_81_;
}
else
{
lean_object* v_reuseFailAlloc_84_; 
v_reuseFailAlloc_84_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_84_, 0, v___x_80_);
lean_ctor_set(v_reuseFailAlloc_84_, 1, v_snd_61_);
v___x_82_ = v_reuseFailAlloc_84_;
goto v_reusejp_81_;
}
v_reusejp_81_:
{
uint8_t v_tag_83_; 
v_tag_83_ = 0;
struct lean_results_1 _res = {v___x_82_, v_tag_83_};
return _res;
}
}
}
v___jp_85_:
{
if (lean_ptr_tag(v___y_86_) == 0)
{
lean_dec_ref_known(v___y_86_, 1);
goto v___jp_71_;
}
else
{
lean_object* v_a_87_; uint8_t v_tag_88_; 
lean_dec_ref(v_next_70_);
lean_del_object(v___x_63_);
lean_dec(v_snd_61_);
lean_dec_ref(v_a_48_);
lean_dec_ref(v_a_47_);
lean_dec_ref(v_e_46_);
lean_dec_ref(v_a_44_);
v_a_87_ = lean_ctor_get(v___y_86_, 0);
lean_inc(v_a_87_);
lean_dec_ref_known(v___y_86_, 1);
v_tag_88_ = 1;
struct lean_results_1 _res = {v_a_87_, v_tag_88_};
return _res;
}
}
}
else
{
uint8_t v_tag_173_; 
lean_del_object(v___x_63_);
lean_dec(v_snd_61_);
lean_dec_ref(v_a_48_);
lean_dec_ref(v_a_47_);
lean_dec_ref(v_e_46_);
lean_dec_ref(v_a_44_);
v_tag_173_ = 1;
struct lean_results_1 _res = {v___y_67_, v_tag_173_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg___boxed(lean_object** _args){
lean_object* v_a_176_ = _args[0];
lean_object* v_a_177_ = _args[1];
lean_object* v_e_178_ = _args[2];
lean_object* v_a_179_ = _args[3];
lean_object* v_a_180_ = _args[4];
lean_object* v_a_181_ = _args[5];
lean_object* v___y_182_ = _args[6];
lean_object* v___y_183_ = _args[7];
lean_object* v___y_184_ = _args[8];
lean_object* v___y_185_ = _args[9];
lean_object* v___y_186_ = _args[10];
lean_object* v___y_187_ = _args[11];
lean_object* v___y_188_ = _args[12];
lean_object* v___y_189_ = _args[13];
lean_object* v___y_190_ = _args[14];
lean_object* v___y_191_ = _args[15];
lean_object* v___y_192_ = _args[16];
_start:
{
lean_object* v_res_193_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg(v_a_176_, v_a_177_, v_e_178_, v_a_179_, v_a_180_, v_a_181_, v___y_182_, v___y_183_, v___y_184_, v___y_185_, v___y_186_, v___y_187_, v___y_188_, v___y_189_, v___y_190_, v___y_191_);
v_res_193_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_193_, 0, _res.v0);
}
lean_dec(v___y_191_);
lean_dec_ref(v___y_190_);
lean_dec(v___y_189_);
lean_dec_ref(v___y_188_);
lean_dec(v___y_187_);
lean_dec_ref(v___y_186_);
lean_dec(v___y_185_);
lean_dec_ref(v___y_184_);
lean_dec(v___y_183_);
lean_dec(v___y_182_);
lean_dec_ref(v_a_177_);
return v_res_193_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_propagatePower(lean_object* v_e_202_, lean_object* v_a_203_, lean_object* v_a_204_, lean_object* v_a_205_, lean_object* v_a_206_, lean_object* v_a_207_, lean_object* v_a_208_, lean_object* v_a_209_, lean_object* v_a_210_, lean_object* v_a_211_, lean_object* v_a_212_){
_start:
{
lean_object* v___x_217_; uint8_t v___x_218_; 
v___x_217_ = l_Lean_Expr_cleanupAnnotations(v_e_202_);
v___x_218_ = l_Lean_Expr_isApp(v___x_217_);
if (v___x_218_ == 0)
{
lean_dec_ref(v___x_217_);
lean_dec_ref(v_e_202_);
goto v___jp_214_;
}
else
{
lean_object* v___x_219_; uint8_t v___x_220_; 
v___x_219_ = l_Lean_Expr_appFnCleanup___redArg(v___x_217_);
v___x_220_ = l_Lean_Expr_isApp(v___x_219_);
if (v___x_220_ == 0)
{
lean_dec_ref(v___x_219_);
lean_dec_ref(v___x_217_);
lean_dec_ref(v_e_202_);
goto v___jp_214_;
}
else
{
lean_object* v___x_221_; uint8_t v___x_222_; 
v___x_221_ = l_Lean_Expr_appFnCleanup___redArg(v___x_219_);
v___x_222_ = l_Lean_Expr_isApp(v___x_221_);
if (v___x_222_ == 0)
{
lean_dec_ref(v___x_221_);
lean_dec_ref(v___x_219_);
lean_dec_ref(v___x_217_);
lean_dec_ref(v_e_202_);
goto v___jp_214_;
}
else
{
lean_object* v___x_223_; uint8_t v___x_224_; 
v___x_223_ = l_Lean_Expr_appFnCleanup___redArg(v___x_221_);
lean_dec_ref(v___x_221_);
v___x_224_ = l_Lean_Expr_isApp(v___x_223_);
if (v___x_224_ == 0)
{
lean_dec_ref(v___x_223_);
lean_dec_ref(v___x_219_);
lean_dec_ref(v___x_217_);
lean_dec_ref(v_e_202_);
goto v___jp_214_;
}
else
{
lean_object* v___x_225_; uint8_t v___x_226_; 
v___x_225_ = l_Lean_Expr_appFnCleanup___redArg(v___x_223_);
v___x_226_ = l_Lean_Expr_isApp(v___x_225_);
if (v___x_226_ == 0)
{
lean_dec_ref(v___x_225_);
lean_dec_ref(v___x_223_);
lean_dec_ref(v___x_219_);
lean_dec_ref(v___x_217_);
lean_dec_ref(v_e_202_);
goto v___jp_214_;
}
else
{
lean_object* v___x_227_; uint8_t v___x_228_; 
v___x_227_ = l_Lean_Expr_appFnCleanup___redArg(v___x_225_);
v___x_228_ = l_Lean_Expr_isApp(v___x_227_);
if (v___x_228_ == 0)
{
lean_dec_ref(v___x_227_);
lean_dec_ref(v___x_225_);
lean_dec_ref(v___x_223_);
lean_dec_ref(v___x_219_);
lean_dec_ref(v___x_217_);
lean_dec_ref(v_e_202_);
goto v___jp_214_;
}
else
{
lean_object* v___x_229_; lean_object* v___x_230_; uint8_t v___x_231_; 
v___x_229_ = l_Lean_Expr_appFnCleanup___redArg(v___x_227_);
v___x_230_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_propagatePower___closed__2));
v___x_231_ = l_Lean_Expr_isConstOf(v___x_229_, v___x_230_);
lean_dec_ref(v___x_229_);
if (v___x_231_ == 0)
{
lean_dec_ref(v___x_227_);
lean_dec_ref(v___x_225_);
lean_dec_ref(v___x_223_);
lean_dec_ref(v___x_219_);
lean_dec_ref(v___x_217_);
lean_dec_ref(v_e_202_);
goto v___jp_214_;
}
else
{
lean_object* v_arg_232_; lean_object* v___x_233_; lean_object* v___x_234_; uint8_t v___x_235_; 
v_arg_232_ = lean_ctor_get(v___x_225_, 1);
lean_inc_ref(v_arg_232_);
lean_dec_ref(v___x_225_);
v___x_233_ = l_Lean_Expr_cleanupAnnotations(v_arg_232_);
v___x_234_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_propagatePower___closed__4));
v___x_235_ = l_Lean_Expr_isConstOf(v___x_233_, v___x_234_);
lean_dec_ref(v___x_233_);
if (v___x_235_ == 0)
{
lean_object* v___x_236_; uint8_t v_tag_237_; 
lean_dec_ref(v_arg_232_);
lean_dec_ref(v___x_227_);
lean_dec_ref(v___x_223_);
lean_dec_ref(v___x_219_);
lean_dec_ref(v___x_217_);
lean_dec_ref(v_e_202_);
v___x_236_ = lean_box(0);
v_tag_237_ = 0;
struct lean_results_1 _res = {v___x_236_, v_tag_237_};
return _res;
}
else
{
lean_object* v_arg_238_; lean_object* v_arg_239_; size_t v___x_240_; size_t v___x_241_; uint8_t v___x_242_; 
v_arg_238_ = lean_ctor_get(v___x_223_, 1);
lean_inc_ref(v_arg_238_);
lean_dec_ref(v___x_223_);
v_arg_239_ = lean_ctor_get(v___x_227_, 1);
lean_inc_ref(v_arg_239_);
lean_dec_ref(v___x_227_);
v___x_240_ = lean_ptr_addr(v_arg_239_);
v___x_241_ = lean_ptr_addr(v_arg_238_);
lean_dec_ref(v_arg_238_);
v___x_242_ = lean_usize_dec_eq(v___x_240_, v___x_241_);
if (v___x_242_ == 0)
{
lean_object* v___x_243_; uint8_t v_tag_244_; 
lean_dec_ref(v_arg_239_);
lean_dec_ref(v_arg_232_);
lean_dec_ref(v___x_219_);
lean_dec_ref(v___x_217_);
lean_dec_ref(v_e_202_);
v___x_243_ = lean_box(0);
v_tag_244_ = 0;
struct lean_results_1 _res = {v___x_243_, v_tag_244_};
return _res;
}
else
{
lean_object* v_arg_245_; lean_object* v_arg_246_; lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v___y_249_; uint8_t v___y_250_; 
v_arg_245_ = lean_ctor_get(v___x_217_, 1);
lean_inc_ref_n(v_arg_245_, 2);
lean_dec_ref(v___x_217_);
v_arg_246_ = lean_ctor_get(v___x_219_, 1);
lean_inc_ref(v_arg_246_);
lean_dec_ref(v___x_219_);
v___x_247_ = lean_box(0);
v___x_248_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_248_, 0, v___x_247_);
lean_ctor_set(v___x_248_, 1, v_arg_245_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg(v_arg_245_, v_arg_232_, v_e_202_, v_arg_246_, v_arg_239_, v___x_248_, v_a_203_, v_a_204_, v_a_205_, v_a_206_, v_a_207_, v_a_208_, v_a_209_, v_a_210_, v_a_211_, v_a_212_);
v___y_249_ = _res.v0;
v___y_250_ = _res.v1;
}
lean_dec_ref(v_arg_232_);
if (v___y_250_ == 0)
{
lean_object* v_fst_251_; 
v_fst_251_ = lean_ctor_get(v___y_249_, 0);
lean_inc(v_fst_251_);
lean_dec(v___y_249_);
if (!lean_is_scalar(v_fst_251_))
{
lean_object* v_val_254_; uint8_t v_tag_255_; 
v_val_254_ = lean_ctor_get(v_fst_251_, 0);
lean_inc(v_val_254_);
lean_dec_ref_known(v_fst_251_, 1);
v_tag_255_ = 0;
struct lean_results_1 _res = {v_val_254_, v_tag_255_};
return _res;
}
else
{
lean_object* v___x_252_; uint8_t v_tag_253_; 
v___x_252_ = lean_box(0);
v_tag_253_ = 0;
struct lean_results_1 _res = {v___x_252_, v_tag_253_};
return _res;
}
}
else
{
uint8_t v_tag_256_; 
v_tag_256_ = 1;
struct lean_results_1 _res = {v___y_249_, v_tag_256_};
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
v___jp_214_:
{
lean_object* v___x_215_; uint8_t v_tag_216_; 
v___x_215_ = lean_box(0);
v_tag_216_ = 0;
struct lean_results_1 _res = {v___x_215_, v_tag_216_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_propagatePower___boxed(lean_object* v_e_257_, lean_object* v_a_258_, lean_object* v_a_259_, lean_object* v_a_260_, lean_object* v_a_261_, lean_object* v_a_262_, lean_object* v_a_263_, lean_object* v_a_264_, lean_object* v_a_265_, lean_object* v_a_266_, lean_object* v_a_267_, lean_object* v_a_268_){
_start:
{
lean_object* v_res_269_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_propagatePower(v_e_257_, v_a_258_, v_a_259_, v_a_260_, v_a_261_, v_a_262_, v_a_263_, v_a_264_, v_a_265_, v_a_266_, v_a_267_);
v_res_269_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_269_, 0, _res.v0);
}
lean_dec(v_a_267_);
lean_dec_ref(v_a_266_);
lean_dec(v_a_265_);
lean_dec_ref(v_a_264_);
lean_dec(v_a_263_);
lean_dec_ref(v_a_262_);
lean_dec(v_a_261_);
lean_dec_ref(v_a_260_);
lean_dec(v_a_259_);
lean_dec(v_a_258_);
return v_res_269_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0(lean_object* v_a_270_, lean_object* v_a_271_, lean_object* v_e_272_, lean_object* v_a_273_, lean_object* v_a_274_, lean_object* v_inst_275_, lean_object* v_a_276_, lean_object* v___y_277_, lean_object* v___y_278_, lean_object* v___y_279_, lean_object* v___y_280_, lean_object* v___y_281_, lean_object* v___y_282_, lean_object* v___y_283_, lean_object* v___y_284_, lean_object* v___y_285_, lean_object* v___y_286_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___redArg(v_a_270_, v_a_271_, v_e_272_, v_a_273_, v_a_274_, v_a_276_, v___y_277_, v___y_278_, v___y_279_, v___y_280_, v___y_281_, v___y_282_, v___y_283_, v___y_284_, v___y_285_, v___y_286_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0___boxed(lean_object** _args){
lean_object* v_a_290_ = _args[0];
lean_object* v_a_291_ = _args[1];
lean_object* v_e_292_ = _args[2];
lean_object* v_a_293_ = _args[3];
lean_object* v_a_294_ = _args[4];
lean_object* v_inst_295_ = _args[5];
lean_object* v_a_296_ = _args[6];
lean_object* v___y_297_ = _args[7];
lean_object* v___y_298_ = _args[8];
lean_object* v___y_299_ = _args[9];
lean_object* v___y_300_ = _args[10];
lean_object* v___y_301_ = _args[11];
lean_object* v___y_302_ = _args[12];
lean_object* v___y_303_ = _args[13];
lean_object* v___y_304_ = _args[14];
lean_object* v___y_305_ = _args[15];
lean_object* v___y_306_ = _args[16];
lean_object* v___y_307_ = _args[17];
_start:
{
lean_object* v_res_308_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_Arith_CommRing_propagatePower_spec__0(v_a_290_, v_a_291_, v_e_292_, v_a_293_, v_a_294_, v_inst_295_, v_a_296_, v___y_297_, v___y_298_, v___y_299_, v___y_300_, v___y_301_, v___y_302_, v___y_303_, v___y_304_, v___y_305_, v___y_306_);
v_res_308_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_308_, 0, _res.v0);
}
lean_dec(v___y_306_);
lean_dec_ref(v___y_305_);
lean_dec(v___y_304_);
lean_dec_ref(v___y_303_);
lean_dec(v___y_302_);
lean_dec_ref(v___y_301_);
lean_dec(v___y_300_);
lean_dec_ref(v___y_299_);
lean_dec(v___y_298_);
lean_dec(v___y_297_);
lean_dec_ref(v_a_291_);
return v_res_308_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Power_0__Lean_Meta_Grind_Arith_CommRing_propagatePower___regBuiltin_Lean_Meta_Grind_Arith_CommRing_propagatePower_declare__1_00___x40_Lean_Meta_Tactic_Grind_Arith_CommRing_Power_905482453____hygCtx___hyg_15_(){
_start:
{
lean_object* v___x_310_; lean_object* v___x_311_; 
v___x_310_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_propagatePower___closed__2));
v___x_311_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_propagatePower___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(v___x_310_, v___x_311_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Power_0__Lean_Meta_Grind_Arith_CommRing_propagatePower___regBuiltin_Lean_Meta_Grind_Arith_CommRing_propagatePower_declare__1_00___x40_Lean_Meta_Tactic_Grind_Arith_CommRing_Power_905482453____hygCtx___hyg_15____boxed(lean_object* v_a_314_){
_start:
{
lean_object* v_res_315_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Power_0__Lean_Meta_Grind_Arith_CommRing_propagatePower___regBuiltin_Lean_Meta_Grind_Arith_CommRing_propagatePower_declare__1_00___x40_Lean_Meta_Tactic_Grind_Arith_CommRing_Power_905482453____hygCtx___hyg_15_();
v_res_315_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_315_, 0, _res.v0);
}
return v_res_315_;
}
}
lean_object* runtime_initialize_Init_Grind(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Simproc(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_NatInstTesters(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_PropagatorAttr(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_Power(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Grind(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Simproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_NatInstTesters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_PropagatorAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Power_0__Lean_Meta_Grind_Arith_CommRing_propagatePower___regBuiltin_Lean_Meta_Grind_Arith_CommRing_propagatePower_declare__1_00___x40_Lean_Meta_Tactic_Grind_Arith_CommRing_Power_905482453____hygCtx___hyg_15____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_Power(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Grind(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Simproc(uint8_t builtin);
lean_object* initialize_Lean_Meta_NatInstTesters(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_PropagatorAttr(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_Power(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Grind(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_Simproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_NatInstTesters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_PropagatorAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_Power(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_Power(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_Power(builtin);
}
#ifdef __cplusplus
}
#endif
