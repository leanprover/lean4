// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.ForallAnd
// Imports: public import Lean.Meta.Basic import Init.Grind.Norm import Lean.Meta.InferType import Lean.Meta.AppBuilder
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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
lean_object* l_Lean_mkForall(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkLambda(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Lean_mkAnd(lean_object*, lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkEqTransCoreProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
uint8_t lean_expr_has_loose_bvar(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isForall(lean_object*);
lean_object* l_Lean_Expr_getForallBody(lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_hasDepBinder(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_hasDepBinder___boxed(lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_isCandidate___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "And"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_isCandidate___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_isCandidate___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_isCandidate___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_isCandidate___closed__0_value),LEAN_SCALAR_PTR_LITERAL(49, 220, 212, 156, 122, 214, 55, 135)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_isCandidate___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_isCandidate___closed__1_value;
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_isCandidate(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_isCandidate___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Grind"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "forall_and"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(81, 10, 210, 75, 235, 208, 8, 129)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "pi_congr"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___closed__4_value),LEAN_SCALAR_PTR_LITERAL(34, 59, 165, 47, 128, 36, 68, 242)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___closed__5_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___closed__6_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "implies_congr_right"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___closed__0_value),LEAN_SCALAR_PTR_LITERAL(135, 214, 41, 106, 32, 244, 82, 54)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___closed__2;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_forallImpAnd_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_forallImpAnd_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_hasDepBinder(lean_object* v_a_1_){
_start:
{
if (lean_ptr_tag(v_a_1_) == 7)
{
lean_object* v_body_2_; lean_object* v___x_3_; uint8_t v___x_4_; 
v_body_2_ = lean_ctor_get(v_a_1_, 2);
v___x_3_ = lean_unsigned_to_nat(0u);
v___x_4_ = lean_expr_has_loose_bvar(v_body_2_, v___x_3_);
if (v___x_4_ == 0)
{
v_a_1_ = v_body_2_;
goto _start;
}
else
{
return v___x_4_;
}
}
else
{
uint8_t v___x_6_; 
v___x_6_ = 0;
return v___x_6_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_hasDepBinder___boxed(lean_object* v_a_7_){
_start:
{
uint8_t v_res_8_; lean_object* v_r_9_; 
v_res_8_ = l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_hasDepBinder(v_a_7_);
lean_dec_ref(v_a_7_);
v_r_9_ = lean_box(v_res_8_);
return v_r_9_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_isCandidate(lean_object* v_e_13_){
_start:
{
uint8_t v___x_14_; 
v___x_14_ = l_Lean_Expr_isForall(v_e_13_);
if (v___x_14_ == 0)
{
return v___x_14_;
}
else
{
lean_object* v___x_15_; lean_object* v___x_16_; lean_object* v___x_17_; uint8_t v___x_18_; 
v___x_15_ = l_Lean_Expr_getForallBody(v_e_13_);
v___x_16_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_isCandidate___closed__1));
v___x_17_ = lean_unsigned_to_nat(2u);
v___x_18_ = l_Lean_Expr_isAppOfArity(v___x_15_, v___x_16_, v___x_17_);
lean_dec_ref(v___x_15_);
if (v___x_18_ == 0)
{
return v___x_18_;
}
else
{
uint8_t v___x_19_; 
v___x_19_ = l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_hasDepBinder(v_e_13_);
return v___x_19_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_isCandidate___boxed(lean_object* v_e_20_){
_start:
{
uint8_t v_res_21_; lean_object* v_r_22_; 
v_res_21_ = l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_isCandidate(v_e_20_);
lean_dec_ref(v_e_20_);
v_r_22_ = lean_box(v_res_21_);
return v_r_22_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go_spec__0___redArg___lam__0(lean_object* v_k_23_, lean_object* v_b_24_, lean_object* v___y_25_, lean_object* v___y_26_, lean_object* v___y_27_, lean_object* v___y_28_){
_start:
{
lean_object* v___x_30_; 
lean_inc(v___y_28_);
lean_inc_ref(v___y_27_);
lean_inc(v___y_26_);
lean_inc_ref(v___y_25_);
v___x_30_ = lean_apply_6(v_k_23_, v_b_24_, v___y_25_, v___y_26_, v___y_27_, v___y_28_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_30_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_30_);
lean_dec_ref(v___x_30_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go_spec__0___redArg___lam__0___boxed(lean_object* v_k_31_, lean_object* v_b_32_, lean_object* v___y_33_, lean_object* v___y_34_, lean_object* v___y_35_, lean_object* v___y_36_, lean_object* v___y_37_){
_start:
{
lean_object* v_res_38_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go_spec__0___redArg___lam__0(v_k_31_, v_b_32_, v___y_33_, v___y_34_, v___y_35_, v___y_36_);
v_res_38_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_38_, 0, _res.v0);
}
lean_dec(v___y_36_);
lean_dec_ref(v___y_35_);
lean_dec(v___y_34_);
lean_dec_ref(v___y_33_);
return v_res_38_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go_spec__0___redArg(lean_object* v_name_39_, uint8_t v_bi_40_, lean_object* v_type_41_, lean_object* v_k_42_, uint8_t v_kind_43_, lean_object* v___y_44_, lean_object* v___y_45_, lean_object* v___y_46_, lean_object* v___y_47_){
_start:
{
lean_object* v___f_49_; lean_object* v___y_50_; uint8_t v___y_51_; 
v___f_49_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go_spec__0___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_49_, 0, v_k_42_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_39_, v_bi_40_, v_type_41_, v___f_49_, v_kind_43_, v___y_44_, v___y_45_, v___y_46_, v___y_47_);
v___y_50_ = _res.v0;
v___y_51_ = _res.v1;
}
if (v___y_51_ == 0)
{
uint8_t v_tag_52_; 
v_tag_52_ = 0;
struct lean_results_1 _res = {v___y_50_, v_tag_52_};
return _res;
}
else
{
uint8_t v_tag_53_; 
v_tag_53_ = 1;
struct lean_results_1 _res = {v___y_50_, v_tag_53_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go_spec__0___redArg___boxed(lean_object* v_name_54_, lean_object* v_bi_55_, lean_object* v_type_56_, lean_object* v_k_57_, lean_object* v_kind_58_, lean_object* v___y_59_, lean_object* v___y_60_, lean_object* v___y_61_, lean_object* v___y_62_, lean_object* v___y_63_){
_start:
{
uint8_t v_bi_boxed_64_; uint8_t v_kind_boxed_65_; lean_object* v_res_66_; 
v_bi_boxed_64_ = lean_unbox(v_bi_55_);
v_kind_boxed_65_ = lean_unbox(v_kind_58_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go_spec__0___redArg(v_name_54_, v_bi_boxed_64_, v_type_56_, v_k_57_, v_kind_boxed_65_, v___y_59_, v___y_60_, v___y_61_, v___y_62_);
v_res_66_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_66_, 0, _res.v0);
}
lean_dec(v___y_62_);
lean_dec_ref(v___y_61_);
lean_dec(v___y_60_);
lean_dec_ref(v___y_59_);
return v_res_66_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go_spec__0(lean_object* v_00_u03b1_67_, lean_object* v_name_68_, uint8_t v_bi_69_, lean_object* v_type_70_, lean_object* v_k_71_, uint8_t v_kind_72_, lean_object* v___y_73_, lean_object* v___y_74_, lean_object* v___y_75_, lean_object* v___y_76_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go_spec__0___redArg(v_name_68_, v_bi_69_, v_type_70_, v_k_71_, v_kind_72_, v___y_73_, v___y_74_, v___y_75_, v___y_76_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go_spec__0___boxed(lean_object* v_00_u03b1_80_, lean_object* v_name_81_, lean_object* v_bi_82_, lean_object* v_type_83_, lean_object* v_k_84_, lean_object* v_kind_85_, lean_object* v___y_86_, lean_object* v___y_87_, lean_object* v___y_88_, lean_object* v___y_89_, lean_object* v___y_90_){
_start:
{
uint8_t v_bi_boxed_91_; uint8_t v_kind_boxed_92_; lean_object* v_res_93_; 
v_bi_boxed_91_ = lean_unbox(v_bi_82_);
v_kind_boxed_92_ = lean_unbox(v_kind_85_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go_spec__0(v_00_u03b1_80_, v_name_81_, v_bi_boxed_91_, v_type_83_, v_k_84_, v_kind_boxed_92_, v___y_86_, v___y_87_, v___y_88_, v___y_89_);
v_res_93_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_93_, 0, _res.v0);
}
lean_dec(v___y_89_);
lean_dec_ref(v___y_88_);
lean_dec(v___y_87_);
lean_dec_ref(v___y_86_);
return v_res_93_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___closed__2(void){
_start:
{
lean_object* v___x_110_; lean_object* v___x_111_; 
v___x_110_ = lean_unsigned_to_nat(0u);
v___x_111_ = l_Lean_Level_ofNat(v___x_110_);
return v___x_111_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___closed__3(void){
_start:
{
lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; 
v___x_112_ = lean_box(0);
v___x_113_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___closed__2, &l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___closed__2);
v___x_114_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_114_, 0, v___x_113_);
lean_ctor_set(v___x_114_, 1, v___x_112_);
return v___x_114_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___boxed(lean_object* v_body_115_, lean_object* v___x_116_, lean_object* v_a_117_, lean_object* v_binderType_118_, lean_object* v_t_119_, lean_object* v_x_120_, lean_object* v___y_121_, lean_object* v___y_122_, lean_object* v___y_123_, lean_object* v___y_124_, lean_object* v___y_125_){
_start:
{
uint8_t v___x_3632__boxed_126_; lean_object* v_res_127_; 
v___x_3632__boxed_126_ = lean_unbox(v___x_116_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0(v_body_115_, v___x_3632__boxed_126_, v_a_117_, v_binderType_118_, v_t_119_, v_x_120_, v___y_121_, v___y_122_, v___y_123_, v___y_124_);
v_res_127_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_127_, 0, _res.v0);
}
lean_dec(v___y_124_);
lean_dec_ref(v___y_123_);
lean_dec(v___y_122_);
lean_dec_ref(v___y_121_);
lean_dec_ref(v_body_115_);
return v_res_127_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go(lean_object* v_t_132_, lean_object* v_a_133_, lean_object* v_a_134_, lean_object* v_a_135_, lean_object* v_a_136_){
_start:
{
lean_object* v___y_139_; lean_object* v___y_140_; lean_object* v___y_141_; lean_object* v___y_142_; lean_object* v___y_240_; uint8_t v___y_241_; 
lean_inc_ref(v_t_132_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_t_132_, v_a_134_);
v___y_240_ = _res.v0;
v___y_241_ = _res.v1;
}
if (v___y_241_ == 0)
{
lean_object* v___x_242_; uint8_t v___x_243_; 
v___x_242_ = l_Lean_Expr_cleanupAnnotations(v___y_240_);
lean_dec(v___y_240_);
v___x_243_ = l_Lean_Expr_isApp(v___x_242_);
if (v___x_243_ == 0)
{
lean_dec_ref(v___x_242_);
v___y_139_ = v_a_133_;
v___y_140_ = v_a_134_;
v___y_141_ = v_a_135_;
v___y_142_ = v_a_136_;
goto v___jp_138_;
}
else
{
lean_object* v___x_244_; uint8_t v___x_245_; 
v___x_244_ = l_Lean_Expr_appFnCleanup___redArg(v___x_242_);
v___x_245_ = l_Lean_Expr_isApp(v___x_244_);
if (v___x_245_ == 0)
{
lean_dec_ref(v___x_244_);
lean_dec_ref(v___x_242_);
v___y_139_ = v_a_133_;
v___y_140_ = v_a_134_;
v___y_141_ = v_a_135_;
v___y_142_ = v_a_136_;
goto v___jp_138_;
}
else
{
lean_object* v___x_246_; lean_object* v___x_247_; uint8_t v___x_248_; 
v___x_246_ = l_Lean_Expr_appFnCleanup___redArg(v___x_244_);
v___x_247_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_isCandidate___closed__1));
v___x_248_ = l_Lean_Expr_isConstOf(v___x_246_, v___x_247_);
lean_dec_ref(v___x_246_);
if (v___x_248_ == 0)
{
lean_dec_ref(v___x_244_);
lean_dec_ref(v___x_242_);
v___y_139_ = v_a_133_;
v___y_140_ = v_a_134_;
v___y_141_ = v_a_135_;
v___y_142_ = v_a_136_;
goto v___jp_138_;
}
else
{
lean_object* v_arg_249_; lean_object* v_arg_250_; lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; lean_object* v___x_254_; uint8_t v_tag_255_; 
lean_dec_ref(v_t_132_);
v_arg_249_ = lean_ctor_get(v___x_242_, 1);
lean_inc_ref(v_arg_249_);
lean_dec_ref(v___x_242_);
v_arg_250_ = lean_ctor_get(v___x_244_, 1);
lean_inc_ref(v_arg_250_);
lean_dec_ref(v___x_244_);
v___x_251_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___closed__4));
v___x_252_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_252_, 0, v_arg_249_);
lean_ctor_set(v___x_252_, 1, v___x_251_);
v___x_253_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_253_, 0, v_arg_250_);
lean_ctor_set(v___x_253_, 1, v___x_252_);
v___x_254_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_254_, 0, v___x_253_);
v_tag_255_ = 0;
struct lean_results_1 _res = {v___x_254_, v_tag_255_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_256_; 
lean_dec_ref(v_t_132_);
v_tag_256_ = 1;
struct lean_results_1 _res = {v___y_240_, v_tag_256_};
return _res;
}
v___jp_138_:
{
if (lean_ptr_tag(v_t_132_) == 7)
{
lean_object* v_binderName_143_; lean_object* v_binderType_144_; lean_object* v_body_145_; uint8_t v_binderInfo_146_; lean_object* v___y_147_; uint8_t v___y_148_; 
v_binderName_143_ = lean_ctor_get(v_t_132_, 0);
v_binderType_144_ = lean_ctor_get(v_t_132_, 1);
v_body_145_ = lean_ctor_get(v_t_132_, 2);
v_binderInfo_146_ = lean_ctor_get_uint8(v_t_132_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_144_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_binderType_144_, v___y_139_, v___y_140_, v___y_141_, v___y_142_);
v___y_147_ = _res.v0;
v___y_148_ = _res.v1;
}
if (v___y_148_ == 0)
{
uint8_t v___x_149_; 
v___x_149_ = l_Lean_Expr_hasLooseBVars(v_body_145_);
if (v___x_149_ == 0)
{
lean_object* v___y_150_; uint8_t v___y_151_; 
lean_inc_ref(v_body_145_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go(v_body_145_, v___y_139_, v___y_140_, v___y_141_, v___y_142_);
v___y_150_ = _res.v0;
v___y_151_ = _res.v1;
}
if (v___y_151_ == 0)
{
if (lean_obj_tag(v___y_150_) == 1)
{
lean_object* v_val_152_; lean_object* v___x_154_; uint8_t v_isShared_155_; uint8_t v_isSharedCheck_229_; 
v_val_152_ = lean_ctor_get(v___y_150_, 0);
v_isSharedCheck_229_ = !lean_is_exclusive(v___y_150_);
if (v_isSharedCheck_229_ == 0)
{
v___x_154_ = v___y_150_;
v_isShared_155_ = v_isSharedCheck_229_;
goto v_resetjp_153_;
}
else
{
lean_inc(v_val_152_);
lean_dec(v___y_150_);
v___x_154_ = lean_box(0);
v_isShared_155_ = v_isSharedCheck_229_;
goto v_resetjp_153_;
}
v_resetjp_153_:
{
lean_object* v_snd_156_; lean_object* v_snd_157_; lean_object* v_fst_158_; lean_object* v___x_160_; uint8_t v_isShared_161_; uint8_t v_isSharedCheck_227_; 
v_snd_156_ = lean_ctor_get(v_val_152_, 1);
lean_inc(v_snd_156_);
v_snd_157_ = lean_ctor_get(v_snd_156_, 1);
lean_inc(v_snd_157_);
v_fst_158_ = lean_ctor_get(v_val_152_, 0);
v_isSharedCheck_227_ = !lean_is_exclusive(v_val_152_);
if (v_isSharedCheck_227_ == 0)
{
lean_object* v_unused_228_; 
v_unused_228_ = lean_ctor_get(v_val_152_, 1);
lean_dec(v_unused_228_);
v___x_160_ = v_val_152_;
v_isShared_161_ = v_isSharedCheck_227_;
goto v_resetjp_159_;
}
else
{
lean_inc(v_fst_158_);
lean_dec(v_val_152_);
v___x_160_ = lean_box(0);
v_isShared_161_ = v_isSharedCheck_227_;
goto v_resetjp_159_;
}
v_resetjp_159_:
{
lean_object* v_fst_162_; lean_object* v___x_164_; uint8_t v_isShared_165_; uint8_t v_isSharedCheck_225_; 
v_fst_162_ = lean_ctor_get(v_snd_156_, 0);
v_isSharedCheck_225_ = !lean_is_exclusive(v_snd_156_);
if (v_isSharedCheck_225_ == 0)
{
lean_object* v_unused_226_; 
v_unused_226_ = lean_ctor_get(v_snd_156_, 1);
lean_dec(v_unused_226_);
v___x_164_ = v_snd_156_;
v_isShared_165_ = v_isSharedCheck_225_;
goto v_resetjp_163_;
}
else
{
lean_inc(v_fst_162_);
lean_dec(v_snd_156_);
v___x_164_ = lean_box(0);
v_isShared_165_ = v_isSharedCheck_225_;
goto v_resetjp_163_;
}
v_resetjp_163_:
{
lean_object* v_fst_166_; lean_object* v_snd_167_; lean_object* v___x_169_; uint8_t v_isShared_170_; uint8_t v_isSharedCheck_224_; 
v_fst_166_ = lean_ctor_get(v_snd_157_, 0);
v_snd_167_ = lean_ctor_get(v_snd_157_, 1);
v_isSharedCheck_224_ = !lean_is_exclusive(v_snd_157_);
if (v_isSharedCheck_224_ == 0)
{
v___x_169_ = v_snd_157_;
v_isShared_170_ = v_isSharedCheck_224_;
goto v_resetjp_168_;
}
else
{
lean_inc(v_snd_167_);
lean_inc(v_fst_166_);
lean_dec(v_snd_157_);
v___x_169_ = lean_box(0);
v_isShared_170_ = v_isSharedCheck_224_;
goto v_resetjp_168_;
}
v_resetjp_168_:
{
lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; 
lean_inc_n(v_fst_158_, 2);
lean_inc_ref_n(v_binderType_144_, 5);
lean_inc_n(v_binderName_143_, 4);
v___x_171_ = l_Lean_mkForall(v_binderName_143_, v_binderInfo_146_, v_binderType_144_, v_fst_158_);
lean_inc_n(v_fst_162_, 2);
v___x_172_ = l_Lean_mkForall(v_binderName_143_, v_binderInfo_146_, v_binderType_144_, v_fst_162_);
v___x_173_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___closed__3));
v___x_174_ = lean_box(0);
lean_inc(v___y_147_);
v___x_175_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_175_, 0, v___y_147_);
lean_ctor_set(v___x_175_, 1, v___x_174_);
v___x_176_ = l_Lean_mkConst(v___x_173_, v___x_175_);
v___x_177_ = l_Lean_mkLambda(v_binderName_143_, v_binderInfo_146_, v_binderType_144_, v_fst_158_);
v___x_178_ = l_Lean_mkLambda(v_binderName_143_, v_binderInfo_146_, v_binderType_144_, v_fst_162_);
v___x_179_ = l_Lean_mkApp3(v___x_176_, v_binderType_144_, v___x_177_, v___x_178_);
if (lean_obj_tag(v_fst_166_) == 1)
{
lean_object* v_val_180_; lean_object* v___x_182_; uint8_t v_isShared_183_; uint8_t v_isSharedCheck_209_; 
v_val_180_ = lean_ctor_get(v_fst_166_, 0);
v_isSharedCheck_209_ = !lean_is_exclusive(v_fst_166_);
if (v_isSharedCheck_209_ == 0)
{
v___x_182_ = v_fst_166_;
v_isShared_183_ = v_isSharedCheck_209_;
goto v_resetjp_181_;
}
else
{
lean_inc(v_val_180_);
lean_dec(v_fst_166_);
v___x_182_ = lean_box(0);
v_isShared_183_ = v_isSharedCheck_209_;
goto v_resetjp_181_;
}
v_resetjp_181_:
{
lean_object* v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v___x_194_; 
v___x_184_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___closed__1));
v___x_185_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___closed__3, &l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___closed__3);
v___x_186_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_186_, 0, v___y_147_);
lean_ctor_set(v___x_186_, 1, v___x_185_);
v___x_187_ = l_Lean_mkConst(v___x_184_, v___x_186_);
v___x_188_ = l_Lean_mkAnd(v_fst_158_, v_fst_162_);
lean_inc_ref(v___x_188_);
lean_inc_ref(v_body_145_);
lean_inc_ref_n(v_binderType_144_, 2);
v___x_189_ = l_Lean_mkApp4(v___x_187_, v_binderType_144_, v_body_145_, v___x_188_, v_val_180_);
lean_inc(v_binderName_143_);
v___x_190_ = l_Lean_mkForall(v_binderName_143_, v_binderInfo_146_, v_binderType_144_, v___x_188_);
lean_inc_ref(v___x_172_);
lean_inc_ref(v___x_171_);
v___x_191_ = l_Lean_mkAnd(v___x_171_, v___x_172_);
v___x_192_ = l_Lean_Meta_mkEqTransCoreProp(v_t_132_, v___x_190_, v___x_191_, v___x_189_, v___x_179_);
if (v_isShared_183_ == 0)
{
lean_ctor_set(v___x_182_, 0, v___x_192_);
v___x_194_ = v___x_182_;
goto v_reusejp_193_;
}
else
{
lean_object* v_reuseFailAlloc_208_; 
v_reuseFailAlloc_208_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_208_, 0, v___x_192_);
v___x_194_ = v_reuseFailAlloc_208_;
goto v_reusejp_193_;
}
v_reusejp_193_:
{
lean_object* v___x_196_; 
if (v_isShared_170_ == 0)
{
lean_ctor_set(v___x_169_, 0, v___x_194_);
v___x_196_ = v___x_169_;
goto v_reusejp_195_;
}
else
{
lean_object* v_reuseFailAlloc_207_; 
v_reuseFailAlloc_207_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_207_, 0, v___x_194_);
lean_ctor_set(v_reuseFailAlloc_207_, 1, v_snd_167_);
v___x_196_ = v_reuseFailAlloc_207_;
goto v_reusejp_195_;
}
v_reusejp_195_:
{
lean_object* v___x_198_; 
if (v_isShared_165_ == 0)
{
lean_ctor_set(v___x_164_, 1, v___x_196_);
lean_ctor_set(v___x_164_, 0, v___x_172_);
v___x_198_ = v___x_164_;
goto v_reusejp_197_;
}
else
{
lean_object* v_reuseFailAlloc_206_; 
v_reuseFailAlloc_206_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_206_, 0, v___x_172_);
lean_ctor_set(v_reuseFailAlloc_206_, 1, v___x_196_);
v___x_198_ = v_reuseFailAlloc_206_;
goto v_reusejp_197_;
}
v_reusejp_197_:
{
lean_object* v___x_200_; 
if (v_isShared_161_ == 0)
{
lean_ctor_set(v___x_160_, 1, v___x_198_);
lean_ctor_set(v___x_160_, 0, v___x_171_);
v___x_200_ = v___x_160_;
goto v_reusejp_199_;
}
else
{
lean_object* v_reuseFailAlloc_205_; 
v_reuseFailAlloc_205_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_205_, 0, v___x_171_);
lean_ctor_set(v_reuseFailAlloc_205_, 1, v___x_198_);
v___x_200_ = v_reuseFailAlloc_205_;
goto v_reusejp_199_;
}
v_reusejp_199_:
{
lean_object* v___x_202_; 
if (v_isShared_155_ == 0)
{
lean_ctor_set(v___x_154_, 0, v___x_200_);
v___x_202_ = v___x_154_;
goto v_reusejp_201_;
}
else
{
lean_object* v_reuseFailAlloc_204_; 
v_reuseFailAlloc_204_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_204_, 0, v___x_200_);
v___x_202_ = v_reuseFailAlloc_204_;
goto v_reusejp_201_;
}
v_reusejp_201_:
{
uint8_t v_tag_203_; 
v_tag_203_ = 0;
struct lean_results_1 _res = {v___x_202_, v_tag_203_};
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
lean_object* v___x_211_; 
lean_dec(v_fst_166_);
lean_dec(v_fst_162_);
lean_dec(v_fst_158_);
lean_dec(v___y_147_);
lean_dec_ref_known(v_t_132_, 3);
if (v_isShared_155_ == 0)
{
lean_ctor_set(v___x_154_, 0, v___x_179_);
v___x_211_ = v___x_154_;
goto v_reusejp_210_;
}
else
{
lean_object* v_reuseFailAlloc_223_; 
v_reuseFailAlloc_223_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_223_, 0, v___x_179_);
v___x_211_ = v_reuseFailAlloc_223_;
goto v_reusejp_210_;
}
v_reusejp_210_:
{
lean_object* v___x_213_; 
if (v_isShared_170_ == 0)
{
lean_ctor_set(v___x_169_, 0, v___x_211_);
v___x_213_ = v___x_169_;
goto v_reusejp_212_;
}
else
{
lean_object* v_reuseFailAlloc_222_; 
v_reuseFailAlloc_222_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_222_, 0, v___x_211_);
lean_ctor_set(v_reuseFailAlloc_222_, 1, v_snd_167_);
v___x_213_ = v_reuseFailAlloc_222_;
goto v_reusejp_212_;
}
v_reusejp_212_:
{
lean_object* v___x_215_; 
if (v_isShared_165_ == 0)
{
lean_ctor_set(v___x_164_, 1, v___x_213_);
lean_ctor_set(v___x_164_, 0, v___x_172_);
v___x_215_ = v___x_164_;
goto v_reusejp_214_;
}
else
{
lean_object* v_reuseFailAlloc_221_; 
v_reuseFailAlloc_221_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_221_, 0, v___x_172_);
lean_ctor_set(v_reuseFailAlloc_221_, 1, v___x_213_);
v___x_215_ = v_reuseFailAlloc_221_;
goto v_reusejp_214_;
}
v_reusejp_214_:
{
lean_object* v___x_217_; 
if (v_isShared_161_ == 0)
{
lean_ctor_set(v___x_160_, 1, v___x_215_);
lean_ctor_set(v___x_160_, 0, v___x_171_);
v___x_217_ = v___x_160_;
goto v_reusejp_216_;
}
else
{
lean_object* v_reuseFailAlloc_220_; 
v_reuseFailAlloc_220_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_220_, 0, v___x_171_);
lean_ctor_set(v_reuseFailAlloc_220_, 1, v___x_215_);
v___x_217_ = v_reuseFailAlloc_220_;
goto v_reusejp_216_;
}
v_reusejp_216_:
{
lean_object* v___x_218_; uint8_t v_tag_219_; 
v___x_218_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_218_, 0, v___x_217_);
v_tag_219_ = 0;
struct lean_results_1 _res = {v___x_218_, v_tag_219_};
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
else
{
lean_object* v___x_230_; uint8_t v_tag_231_; 
lean_dec(v___y_150_);
lean_dec(v___y_147_);
lean_dec_ref_known(v_t_132_, 3);
v___x_230_ = lean_box(0);
v_tag_231_ = 0;
struct lean_results_1 _res = {v___x_230_, v_tag_231_};
return _res;
}
}
else
{
lean_dec(v___y_147_);
lean_dec_ref_known(v_t_132_, 3);
struct lean_results_1 _res = {v___y_150_, v___y_151_};
return _res;
}
}
else
{
lean_object* v___x_232_; lean_object* v___f_233_; uint8_t v___x_234_; 
lean_inc_ref(v_body_145_);
lean_inc_ref_n(v_binderType_144_, 2);
lean_inc(v_binderName_143_);
v___x_232_ = lean_box(v___x_149_);
v___f_233_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___boxed), 11, 5);
lean_closure_set(v___f_233_, 0, v_body_145_);
lean_closure_set(v___f_233_, 1, v___x_232_);
lean_closure_set(v___f_233_, 2, v___y_147_);
lean_closure_set(v___f_233_, 3, v_binderType_144_);
lean_closure_set(v___f_233_, 4, v_t_132_);
v___x_234_ = 0;
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go_spec__0___redArg(v_binderName_143_, v_binderInfo_146_, v_binderType_144_, v___f_233_, v___x_234_, v___y_139_, v___y_140_, v___y_141_, v___y_142_);
}
}
else
{
uint8_t v_tag_237_; 
lean_dec_ref_known(v_t_132_, 3);
v_tag_237_ = 1;
struct lean_results_1 _res = {v___y_147_, v_tag_237_};
return _res;
}
}
else
{
lean_object* v___x_238_; uint8_t v_tag_239_; 
lean_dec_ref(v_t_132_);
v___x_238_ = lean_box(0);
v_tag_239_ = 0;
struct lean_results_1 _res = {v___x_238_, v_tag_239_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0(lean_object* v_body_257_, uint8_t v___x_258_, lean_object* v_a_259_, lean_object* v_binderType_260_, lean_object* v_t_261_, lean_object* v_x_262_, lean_object* v___y_263_, lean_object* v___y_264_, lean_object* v___y_265_, lean_object* v___y_266_){
_start:
{
lean_object* v___x_268_; lean_object* v___y_269_; uint8_t v___y_270_; 
v___x_268_ = lean_expr_instantiate1(v_body_257_, v_x_262_);
lean_inc_ref(v___x_268_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go(v___x_268_, v___y_263_, v___y_264_, v___y_265_, v___y_266_);
v___y_269_ = _res.v0;
v___y_270_ = _res.v1;
}
if (v___y_270_ == 0)
{
if (lean_obj_tag(v___y_269_) == 1)
{
lean_object* v_val_271_; lean_object* v___x_273_; uint8_t v_isShared_274_; uint8_t v_isSharedCheck_374_; 
v_val_271_ = lean_ctor_get(v___y_269_, 0);
v_isSharedCheck_374_ = !lean_is_exclusive(v___y_269_);
if (v_isSharedCheck_374_ == 0)
{
v___x_273_ = v___y_269_;
v_isShared_274_ = v_isSharedCheck_374_;
goto v_resetjp_272_;
}
else
{
lean_inc(v_val_271_);
lean_dec(v___y_269_);
v___x_273_ = lean_box(0);
v_isShared_274_ = v_isSharedCheck_374_;
goto v_resetjp_272_;
}
v_resetjp_272_:
{
lean_object* v_snd_275_; lean_object* v_snd_276_; lean_object* v_fst_277_; lean_object* v___x_279_; uint8_t v_isShared_280_; uint8_t v_isSharedCheck_372_; 
v_snd_275_ = lean_ctor_get(v_val_271_, 1);
lean_inc(v_snd_275_);
v_snd_276_ = lean_ctor_get(v_snd_275_, 1);
lean_inc(v_snd_276_);
v_fst_277_ = lean_ctor_get(v_val_271_, 0);
v_isSharedCheck_372_ = !lean_is_exclusive(v_val_271_);
if (v_isSharedCheck_372_ == 0)
{
lean_object* v_unused_373_; 
v_unused_373_ = lean_ctor_get(v_val_271_, 1);
lean_dec(v_unused_373_);
v___x_279_ = v_val_271_;
v_isShared_280_ = v_isSharedCheck_372_;
goto v_resetjp_278_;
}
else
{
lean_inc(v_fst_277_);
lean_dec(v_val_271_);
v___x_279_ = lean_box(0);
v_isShared_280_ = v_isSharedCheck_372_;
goto v_resetjp_278_;
}
v_resetjp_278_:
{
lean_object* v_fst_281_; lean_object* v___x_283_; uint8_t v_isShared_284_; uint8_t v_isSharedCheck_370_; 
v_fst_281_ = lean_ctor_get(v_snd_275_, 0);
v_isSharedCheck_370_ = !lean_is_exclusive(v_snd_275_);
if (v_isSharedCheck_370_ == 0)
{
lean_object* v_unused_371_; 
v_unused_371_ = lean_ctor_get(v_snd_275_, 1);
lean_dec(v_unused_371_);
v___x_283_ = v_snd_275_;
v_isShared_284_ = v_isSharedCheck_370_;
goto v_resetjp_282_;
}
else
{
lean_inc(v_fst_281_);
lean_dec(v_snd_275_);
v___x_283_ = lean_box(0);
v_isShared_284_ = v_isSharedCheck_370_;
goto v_resetjp_282_;
}
v_resetjp_282_:
{
lean_object* v_fst_285_; lean_object* v___x_287_; uint8_t v_isShared_288_; uint8_t v_isSharedCheck_368_; 
v_fst_285_ = lean_ctor_get(v_snd_276_, 0);
v_isSharedCheck_368_ = !lean_is_exclusive(v_snd_276_);
if (v_isSharedCheck_368_ == 0)
{
lean_object* v_unused_369_; 
v_unused_369_ = lean_ctor_get(v_snd_276_, 1);
lean_dec(v_unused_369_);
v___x_287_ = v_snd_276_;
v_isShared_288_ = v_isSharedCheck_368_;
goto v_resetjp_286_;
}
else
{
lean_inc(v_fst_285_);
lean_dec(v_snd_276_);
v___x_287_ = lean_box(0);
v_isShared_288_ = v_isSharedCheck_368_;
goto v_resetjp_286_;
}
v_resetjp_286_:
{
lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; uint8_t v___x_292_; uint8_t v___x_293_; lean_object* v___y_294_; uint8_t v___y_295_; 
v___x_289_ = lean_unsigned_to_nat(1u);
v___x_290_ = lean_mk_empty_array_with_capacity(v___x_289_);
v___x_291_ = lean_array_push(v___x_290_, v_x_262_);
v___x_292_ = 0;
v___x_293_ = 1;
lean_inc(v_fst_277_);
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v___x_291_, v_fst_277_, v___x_292_, v___x_258_, v___x_258_, v___x_293_, v___y_263_, v___y_264_, v___y_265_, v___y_266_);
v___y_294_ = _res.v0;
v___y_295_ = _res.v1;
}
if (v___y_295_ == 0)
{
lean_object* v___y_296_; uint8_t v___y_297_; 
lean_inc(v_fst_281_);
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v___x_291_, v_fst_281_, v___x_292_, v___x_258_, v___x_258_, v___x_293_, v___y_263_, v___y_264_, v___y_265_, v___y_266_);
v___y_296_ = _res.v0;
v___y_297_ = _res.v1;
}
if (v___y_297_ == 0)
{
lean_object* v___y_298_; uint8_t v___y_299_; 
lean_inc(v_fst_277_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_291_, v_fst_277_, v___x_292_, v___x_258_, v___x_292_, v___x_258_, v___x_293_, v___y_263_, v___y_264_, v___y_265_, v___y_266_);
v___y_298_ = _res.v0;
v___y_299_ = _res.v1;
}
if (v___y_299_ == 0)
{
lean_object* v___y_300_; uint8_t v___y_301_; 
lean_inc(v_fst_281_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_291_, v_fst_281_, v___x_292_, v___x_258_, v___x_292_, v___x_258_, v___x_293_, v___y_263_, v___y_264_, v___y_265_, v___y_266_);
v___y_300_ = _res.v0;
v___y_301_ = _res.v1;
}
if (v___y_301_ == 0)
{
lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; 
v___x_302_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___closed__3));
v___x_303_ = lean_box(0);
lean_inc(v_a_259_);
v___x_304_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_304_, 0, v_a_259_);
lean_ctor_set(v___x_304_, 1, v___x_303_);
v___x_305_ = l_Lean_mkConst(v___x_302_, v___x_304_);
lean_inc_ref(v_binderType_260_);
v___x_306_ = l_Lean_mkApp3(v___x_305_, v_binderType_260_, v___y_298_, v___y_300_);
if (lean_obj_tag(v_fst_285_) == 1)
{
lean_object* v_val_307_; lean_object* v___x_309_; uint8_t v_isShared_310_; uint8_t v_isSharedCheck_348_; 
v_val_307_ = lean_ctor_get(v_fst_285_, 0);
v_isSharedCheck_348_ = !lean_is_exclusive(v_fst_285_);
if (v_isSharedCheck_348_ == 0)
{
v___x_309_ = v_fst_285_;
v_isShared_310_ = v_isSharedCheck_348_;
goto v_resetjp_308_;
}
else
{
lean_inc(v_val_307_);
lean_dec(v_fst_285_);
v___x_309_ = lean_box(0);
v_isShared_310_ = v_isSharedCheck_348_;
goto v_resetjp_308_;
}
v_resetjp_308_:
{
lean_object* v___y_311_; uint8_t v___y_312_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_291_, v___x_268_, v___x_292_, v___x_258_, v___x_292_, v___x_258_, v___x_293_, v___y_263_, v___y_264_, v___y_265_, v___y_266_);
v___y_311_ = _res.v0;
v___y_312_ = _res.v1;
}
if (v___y_312_ == 0)
{
lean_object* v___x_313_; lean_object* v___y_314_; uint8_t v___y_315_; 
v___x_313_ = l_Lean_mkAnd(v_fst_277_, v_fst_281_);
lean_inc_ref(v___x_313_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_291_, v___x_313_, v___x_292_, v___x_258_, v___x_292_, v___x_258_, v___x_293_, v___y_263_, v___y_264_, v___y_265_, v___y_266_);
v___y_314_ = _res.v0;
v___y_315_ = _res.v1;
}
if (v___y_315_ == 0)
{
lean_object* v___y_316_; uint8_t v___y_317_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_291_, v_val_307_, v___x_292_, v___x_258_, v___x_292_, v___x_258_, v___x_293_, v___y_263_, v___y_264_, v___y_265_, v___y_266_);
v___y_316_ = _res.v0;
v___y_317_ = _res.v1;
}
if (v___y_317_ == 0)
{
lean_object* v___x_318_; lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___x_322_; lean_object* v___y_323_; uint8_t v___y_324_; 
v___x_318_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___closed__5));
v___x_319_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___closed__6));
v___x_320_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_320_, 0, v_a_259_);
lean_ctor_set(v___x_320_, 1, v___x_319_);
v___x_321_ = l_Lean_mkConst(v___x_318_, v___x_320_);
v___x_322_ = l_Lean_mkApp4(v___x_321_, v_binderType_260_, v___y_311_, v___y_314_, v___y_316_);
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v___x_291_, v___x_313_, v___x_292_, v___x_258_, v___x_258_, v___x_293_, v___y_263_, v___y_264_, v___y_265_, v___y_266_);
v___y_323_ = _res.v0;
v___y_324_ = _res.v1;
}
lean_dec_ref(v___x_291_);
if (v___y_324_ == 0)
{
lean_object* v___x_325_; lean_object* v___x_326_; lean_object* v___x_328_; 
lean_inc(v___y_296_);
lean_inc(v___y_294_);
v___x_325_ = l_Lean_mkAnd(v___y_294_, v___y_296_);
v___x_326_ = l_Lean_Meta_mkEqTransCoreProp(v_t_261_, v___y_323_, v___x_325_, v___x_322_, v___x_306_);
if (v_isShared_310_ == 0)
{
lean_ctor_set(v___x_309_, 0, v___x_326_);
v___x_328_ = v___x_309_;
goto v_reusejp_327_;
}
else
{
lean_object* v_reuseFailAlloc_343_; 
v_reuseFailAlloc_343_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_343_, 0, v___x_326_);
v___x_328_ = v_reuseFailAlloc_343_;
goto v_reusejp_327_;
}
v_reusejp_327_:
{
lean_object* v___x_329_; lean_object* v___x_331_; 
v___x_329_ = lean_box(v___x_258_);
if (v_isShared_288_ == 0)
{
lean_ctor_set(v___x_287_, 1, v___x_329_);
lean_ctor_set(v___x_287_, 0, v___x_328_);
v___x_331_ = v___x_287_;
goto v_reusejp_330_;
}
else
{
lean_object* v_reuseFailAlloc_342_; 
v_reuseFailAlloc_342_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_342_, 0, v___x_328_);
lean_ctor_set(v_reuseFailAlloc_342_, 1, v___x_329_);
v___x_331_ = v_reuseFailAlloc_342_;
goto v_reusejp_330_;
}
v_reusejp_330_:
{
lean_object* v___x_333_; 
if (v_isShared_284_ == 0)
{
lean_ctor_set(v___x_283_, 1, v___x_331_);
lean_ctor_set(v___x_283_, 0, v___y_296_);
v___x_333_ = v___x_283_;
goto v_reusejp_332_;
}
else
{
lean_object* v_reuseFailAlloc_341_; 
v_reuseFailAlloc_341_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_341_, 0, v___y_296_);
lean_ctor_set(v_reuseFailAlloc_341_, 1, v___x_331_);
v___x_333_ = v_reuseFailAlloc_341_;
goto v_reusejp_332_;
}
v_reusejp_332_:
{
lean_object* v___x_335_; 
if (v_isShared_280_ == 0)
{
lean_ctor_set(v___x_279_, 1, v___x_333_);
lean_ctor_set(v___x_279_, 0, v___y_294_);
v___x_335_ = v___x_279_;
goto v_reusejp_334_;
}
else
{
lean_object* v_reuseFailAlloc_340_; 
v_reuseFailAlloc_340_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_340_, 0, v___y_294_);
lean_ctor_set(v_reuseFailAlloc_340_, 1, v___x_333_);
v___x_335_ = v_reuseFailAlloc_340_;
goto v_reusejp_334_;
}
v_reusejp_334_:
{
lean_object* v___x_337_; 
if (v_isShared_274_ == 0)
{
lean_ctor_set(v___x_273_, 0, v___x_335_);
v___x_337_ = v___x_273_;
goto v_reusejp_336_;
}
else
{
lean_object* v_reuseFailAlloc_339_; 
v_reuseFailAlloc_339_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_339_, 0, v___x_335_);
v___x_337_ = v_reuseFailAlloc_339_;
goto v_reusejp_336_;
}
v_reusejp_336_:
{
uint8_t v_tag_338_; 
v_tag_338_ = 0;
struct lean_results_1 _res = {v___x_337_, v_tag_338_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_344_; 
lean_dec_ref(v___x_322_);
lean_del_object(v___x_309_);
lean_dec_ref(v___x_306_);
lean_dec(v___y_296_);
lean_dec(v___y_294_);
lean_del_object(v___x_287_);
lean_del_object(v___x_283_);
lean_del_object(v___x_279_);
lean_del_object(v___x_273_);
lean_dec_ref(v_t_261_);
v_tag_344_ = 1;
struct lean_results_1 _res = {v___y_323_, v_tag_344_};
return _res;
}
}
else
{
uint8_t v_tag_345_; 
lean_dec(v___y_314_);
lean_dec_ref(v___x_313_);
lean_dec(v___y_311_);
lean_del_object(v___x_309_);
lean_dec_ref(v___x_306_);
lean_dec(v___y_296_);
lean_dec(v___y_294_);
lean_dec_ref(v___x_291_);
lean_del_object(v___x_287_);
lean_del_object(v___x_283_);
lean_del_object(v___x_279_);
lean_del_object(v___x_273_);
lean_dec_ref(v_t_261_);
lean_dec_ref(v_binderType_260_);
lean_dec(v_a_259_);
v_tag_345_ = 1;
struct lean_results_1 _res = {v___y_316_, v_tag_345_};
return _res;
}
}
else
{
uint8_t v_tag_346_; 
lean_dec_ref(v___x_313_);
lean_dec(v___y_311_);
lean_del_object(v___x_309_);
lean_dec(v_val_307_);
lean_dec_ref(v___x_306_);
lean_dec(v___y_296_);
lean_dec(v___y_294_);
lean_dec_ref(v___x_291_);
lean_del_object(v___x_287_);
lean_del_object(v___x_283_);
lean_del_object(v___x_279_);
lean_del_object(v___x_273_);
lean_dec_ref(v_t_261_);
lean_dec_ref(v_binderType_260_);
lean_dec(v_a_259_);
v_tag_346_ = 1;
struct lean_results_1 _res = {v___y_314_, v_tag_346_};
return _res;
}
}
else
{
uint8_t v_tag_347_; 
lean_del_object(v___x_309_);
lean_dec(v_val_307_);
lean_dec_ref(v___x_306_);
lean_dec(v___y_296_);
lean_dec(v___y_294_);
lean_dec_ref(v___x_291_);
lean_del_object(v___x_287_);
lean_del_object(v___x_283_);
lean_dec(v_fst_281_);
lean_del_object(v___x_279_);
lean_dec(v_fst_277_);
lean_del_object(v___x_273_);
lean_dec_ref(v_t_261_);
lean_dec_ref(v_binderType_260_);
lean_dec(v_a_259_);
v_tag_347_ = 1;
struct lean_results_1 _res = {v___y_311_, v_tag_347_};
return _res;
}
}
}
else
{
lean_object* v___x_350_; 
lean_dec_ref(v___x_291_);
lean_dec(v_fst_285_);
lean_dec(v_fst_281_);
lean_dec(v_fst_277_);
lean_dec_ref(v___x_268_);
lean_dec_ref(v_t_261_);
lean_dec_ref(v_binderType_260_);
lean_dec(v_a_259_);
if (v_isShared_274_ == 0)
{
lean_ctor_set(v___x_273_, 0, v___x_306_);
v___x_350_ = v___x_273_;
goto v_reusejp_349_;
}
else
{
lean_object* v_reuseFailAlloc_363_; 
v_reuseFailAlloc_363_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_363_, 0, v___x_306_);
v___x_350_ = v_reuseFailAlloc_363_;
goto v_reusejp_349_;
}
v_reusejp_349_:
{
lean_object* v___x_351_; lean_object* v___x_353_; 
v___x_351_ = lean_box(v___x_258_);
if (v_isShared_288_ == 0)
{
lean_ctor_set(v___x_287_, 1, v___x_351_);
lean_ctor_set(v___x_287_, 0, v___x_350_);
v___x_353_ = v___x_287_;
goto v_reusejp_352_;
}
else
{
lean_object* v_reuseFailAlloc_362_; 
v_reuseFailAlloc_362_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_362_, 0, v___x_350_);
lean_ctor_set(v_reuseFailAlloc_362_, 1, v___x_351_);
v___x_353_ = v_reuseFailAlloc_362_;
goto v_reusejp_352_;
}
v_reusejp_352_:
{
lean_object* v___x_355_; 
if (v_isShared_284_ == 0)
{
lean_ctor_set(v___x_283_, 1, v___x_353_);
lean_ctor_set(v___x_283_, 0, v___y_296_);
v___x_355_ = v___x_283_;
goto v_reusejp_354_;
}
else
{
lean_object* v_reuseFailAlloc_361_; 
v_reuseFailAlloc_361_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_361_, 0, v___y_296_);
lean_ctor_set(v_reuseFailAlloc_361_, 1, v___x_353_);
v___x_355_ = v_reuseFailAlloc_361_;
goto v_reusejp_354_;
}
v_reusejp_354_:
{
lean_object* v___x_357_; 
if (v_isShared_280_ == 0)
{
lean_ctor_set(v___x_279_, 1, v___x_355_);
lean_ctor_set(v___x_279_, 0, v___y_294_);
v___x_357_ = v___x_279_;
goto v_reusejp_356_;
}
else
{
lean_object* v_reuseFailAlloc_360_; 
v_reuseFailAlloc_360_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_360_, 0, v___y_294_);
lean_ctor_set(v_reuseFailAlloc_360_, 1, v___x_355_);
v___x_357_ = v_reuseFailAlloc_360_;
goto v_reusejp_356_;
}
v_reusejp_356_:
{
lean_object* v___x_358_; uint8_t v_tag_359_; 
v___x_358_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_358_, 0, v___x_357_);
v_tag_359_ = 0;
struct lean_results_1 _res = {v___x_358_, v_tag_359_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_364_; 
lean_dec(v___y_298_);
lean_dec(v___y_296_);
lean_dec(v___y_294_);
lean_dec_ref(v___x_291_);
lean_del_object(v___x_287_);
lean_dec(v_fst_285_);
lean_del_object(v___x_283_);
lean_dec(v_fst_281_);
lean_del_object(v___x_279_);
lean_dec(v_fst_277_);
lean_del_object(v___x_273_);
lean_dec_ref(v___x_268_);
lean_dec_ref(v_t_261_);
lean_dec_ref(v_binderType_260_);
lean_dec(v_a_259_);
v_tag_364_ = 1;
struct lean_results_1 _res = {v___y_300_, v_tag_364_};
return _res;
}
}
else
{
uint8_t v_tag_365_; 
lean_dec(v___y_296_);
lean_dec(v___y_294_);
lean_dec_ref(v___x_291_);
lean_del_object(v___x_287_);
lean_dec(v_fst_285_);
lean_del_object(v___x_283_);
lean_dec(v_fst_281_);
lean_del_object(v___x_279_);
lean_dec(v_fst_277_);
lean_del_object(v___x_273_);
lean_dec_ref(v___x_268_);
lean_dec_ref(v_t_261_);
lean_dec_ref(v_binderType_260_);
lean_dec(v_a_259_);
v_tag_365_ = 1;
struct lean_results_1 _res = {v___y_298_, v_tag_365_};
return _res;
}
}
else
{
uint8_t v_tag_366_; 
lean_dec(v___y_294_);
lean_dec_ref(v___x_291_);
lean_del_object(v___x_287_);
lean_dec(v_fst_285_);
lean_del_object(v___x_283_);
lean_dec(v_fst_281_);
lean_del_object(v___x_279_);
lean_dec(v_fst_277_);
lean_del_object(v___x_273_);
lean_dec_ref(v___x_268_);
lean_dec_ref(v_t_261_);
lean_dec_ref(v_binderType_260_);
lean_dec(v_a_259_);
v_tag_366_ = 1;
struct lean_results_1 _res = {v___y_296_, v_tag_366_};
return _res;
}
}
else
{
uint8_t v_tag_367_; 
lean_dec_ref(v___x_291_);
lean_del_object(v___x_287_);
lean_dec(v_fst_285_);
lean_del_object(v___x_283_);
lean_dec(v_fst_281_);
lean_del_object(v___x_279_);
lean_dec(v_fst_277_);
lean_del_object(v___x_273_);
lean_dec_ref(v___x_268_);
lean_dec_ref(v_t_261_);
lean_dec_ref(v_binderType_260_);
lean_dec(v_a_259_);
v_tag_367_ = 1;
struct lean_results_1 _res = {v___y_294_, v_tag_367_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v___x_375_; uint8_t v_tag_376_; 
lean_dec(v___y_269_);
lean_dec_ref(v___x_268_);
lean_dec_ref(v_x_262_);
lean_dec_ref(v_t_261_);
lean_dec_ref(v_binderType_260_);
lean_dec(v_a_259_);
v___x_375_ = lean_box(0);
v_tag_376_ = 0;
struct lean_results_1 _res = {v___x_375_, v_tag_376_};
return _res;
}
}
else
{
lean_dec_ref(v___x_268_);
lean_dec_ref(v_x_262_);
lean_dec_ref(v_t_261_);
lean_dec_ref(v_binderType_260_);
lean_dec(v_a_259_);
struct lean_results_1 _res = {v___y_269_, v___y_270_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___boxed(lean_object* v_t_377_, lean_object* v_a_378_, lean_object* v_a_379_, lean_object* v_a_380_, lean_object* v_a_381_, lean_object* v_a_382_){
_start:
{
lean_object* v_res_383_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go(v_t_377_, v_a_378_, v_a_379_, v_a_380_, v_a_381_);
v_res_383_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_383_, 0, _res.v0);
}
lean_dec(v_a_381_);
lean_dec_ref(v_a_380_);
lean_dec(v_a_379_);
lean_dec_ref(v_a_378_);
return v_res_383_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_forallImpAnd_x3f(lean_object* v_e_384_, lean_object* v_a_385_, lean_object* v_a_386_, lean_object* v_a_387_, lean_object* v_a_388_){
_start:
{
uint8_t v___x_393_; 
v___x_393_ = l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_isCandidate(v_e_384_);
if (v___x_393_ == 0)
{
lean_object* v___x_394_; uint8_t v_tag_395_; 
lean_dec_ref(v_e_384_);
v___x_394_ = lean_box(0);
v_tag_395_ = 0;
struct lean_results_1 _res = {v___x_394_, v_tag_395_};
return _res;
}
else
{
lean_object* v___y_396_; uint8_t v___y_397_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go(v_e_384_, v_a_385_, v_a_386_, v_a_387_, v_a_388_);
v___y_396_ = _res.v0;
v___y_397_ = _res.v1;
}
if (v___y_397_ == 0)
{
if (lean_obj_tag(v___y_396_) == 1)
{
lean_object* v_val_398_; lean_object* v_snd_399_; lean_object* v_snd_400_; lean_object* v_snd_401_; uint8_t v___x_402_; 
v_val_398_ = lean_ctor_get(v___y_396_, 0);
lean_inc(v_val_398_);
lean_dec_ref_known(v___y_396_, 1);
v_snd_399_ = lean_ctor_get(v_val_398_, 1);
lean_inc(v_snd_399_);
v_snd_400_ = lean_ctor_get(v_snd_399_, 1);
lean_inc(v_snd_400_);
v_snd_401_ = lean_ctor_get(v_snd_400_, 1);
v___x_402_ = lean_unbox(v_snd_401_);
if (v___x_402_ == 1)
{
lean_object* v_fst_403_; lean_object* v___x_405_; uint8_t v_isShared_406_; uint8_t v_isSharedCheck_431_; 
v_fst_403_ = lean_ctor_get(v_snd_400_, 0);
v_isSharedCheck_431_ = !lean_is_exclusive(v_snd_400_);
if (v_isSharedCheck_431_ == 0)
{
lean_object* v_unused_432_; 
v_unused_432_ = lean_ctor_get(v_snd_400_, 1);
lean_dec(v_unused_432_);
v___x_405_ = v_snd_400_;
v_isShared_406_ = v_isSharedCheck_431_;
goto v_resetjp_404_;
}
else
{
lean_inc(v_fst_403_);
lean_dec(v_snd_400_);
v___x_405_ = lean_box(0);
v_isShared_406_ = v_isSharedCheck_431_;
goto v_resetjp_404_;
}
v_resetjp_404_:
{
if (lean_obj_tag(v_fst_403_) == 1)
{
lean_object* v_fst_407_; lean_object* v_fst_408_; lean_object* v___x_410_; uint8_t v_isShared_411_; uint8_t v_isSharedCheck_427_; 
v_fst_407_ = lean_ctor_get(v_val_398_, 0);
lean_inc(v_fst_407_);
lean_dec(v_val_398_);
v_fst_408_ = lean_ctor_get(v_snd_399_, 0);
v_isSharedCheck_427_ = !lean_is_exclusive(v_snd_399_);
if (v_isSharedCheck_427_ == 0)
{
lean_object* v_unused_428_; 
v_unused_428_ = lean_ctor_get(v_snd_399_, 1);
lean_dec(v_unused_428_);
v___x_410_ = v_snd_399_;
v_isShared_411_ = v_isSharedCheck_427_;
goto v_resetjp_409_;
}
else
{
lean_inc(v_fst_408_);
lean_dec(v_snd_399_);
v___x_410_ = lean_box(0);
v_isShared_411_ = v_isSharedCheck_427_;
goto v_resetjp_409_;
}
v_resetjp_409_:
{
lean_object* v_val_412_; lean_object* v___x_414_; uint8_t v_isShared_415_; uint8_t v_isSharedCheck_426_; 
v_val_412_ = lean_ctor_get(v_fst_403_, 0);
v_isSharedCheck_426_ = !lean_is_exclusive(v_fst_403_);
if (v_isSharedCheck_426_ == 0)
{
v___x_414_ = v_fst_403_;
v_isShared_415_ = v_isSharedCheck_426_;
goto v_resetjp_413_;
}
else
{
lean_inc(v_val_412_);
lean_dec(v_fst_403_);
v___x_414_ = lean_box(0);
v_isShared_415_ = v_isSharedCheck_426_;
goto v_resetjp_413_;
}
v_resetjp_413_:
{
lean_object* v___x_417_; 
if (v_isShared_406_ == 0)
{
lean_ctor_set(v___x_405_, 1, v_val_412_);
lean_ctor_set(v___x_405_, 0, v_fst_408_);
v___x_417_ = v___x_405_;
goto v_reusejp_416_;
}
else
{
lean_object* v_reuseFailAlloc_425_; 
v_reuseFailAlloc_425_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_425_, 0, v_fst_408_);
lean_ctor_set(v_reuseFailAlloc_425_, 1, v_val_412_);
v___x_417_ = v_reuseFailAlloc_425_;
goto v_reusejp_416_;
}
v_reusejp_416_:
{
lean_object* v___x_419_; 
if (v_isShared_411_ == 0)
{
lean_ctor_set(v___x_410_, 1, v___x_417_);
lean_ctor_set(v___x_410_, 0, v_fst_407_);
v___x_419_ = v___x_410_;
goto v_reusejp_418_;
}
else
{
lean_object* v_reuseFailAlloc_424_; 
v_reuseFailAlloc_424_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_424_, 0, v_fst_407_);
lean_ctor_set(v_reuseFailAlloc_424_, 1, v___x_417_);
v___x_419_ = v_reuseFailAlloc_424_;
goto v_reusejp_418_;
}
v_reusejp_418_:
{
lean_object* v___x_421_; 
if (v_isShared_415_ == 0)
{
lean_ctor_set(v___x_414_, 0, v___x_419_);
v___x_421_ = v___x_414_;
goto v_reusejp_420_;
}
else
{
lean_object* v_reuseFailAlloc_423_; 
v_reuseFailAlloc_423_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_423_, 0, v___x_419_);
v___x_421_ = v_reuseFailAlloc_423_;
goto v_reusejp_420_;
}
v_reusejp_420_:
{
uint8_t v_tag_422_; 
v_tag_422_ = 0;
struct lean_results_1 _res = {v___x_421_, v_tag_422_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v___x_429_; uint8_t v_tag_430_; 
lean_del_object(v___x_405_);
lean_dec(v_fst_403_);
lean_dec(v_snd_399_);
lean_dec(v_val_398_);
v___x_429_ = lean_box(0);
v_tag_430_ = 0;
struct lean_results_1 _res = {v___x_429_, v_tag_430_};
return _res;
}
}
}
else
{
lean_dec(v_snd_400_);
lean_dec(v_snd_399_);
lean_dec(v_val_398_);
goto v___jp_390_;
}
}
else
{
lean_dec(v___y_396_);
goto v___jp_390_;
}
}
else
{
uint8_t v_tag_433_; 
v_tag_433_ = 1;
struct lean_results_1 _res = {v___y_396_, v_tag_433_};
return _res;
}
}
v___jp_390_:
{
lean_object* v___x_391_; uint8_t v_tag_392_; 
v___x_391_ = lean_box(0);
v_tag_392_ = 0;
struct lean_results_1 _res = {v___x_391_, v_tag_392_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_forallImpAnd_x3f___boxed(lean_object* v_e_434_, lean_object* v_a_435_, lean_object* v_a_436_, lean_object* v_a_437_, lean_object* v_a_438_, lean_object* v_a_439_){
_start:
{
lean_object* v_res_440_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_forallImpAnd_x3f(v_e_434_, v_a_435_, v_a_436_, v_a_437_, v_a_438_);
v_res_440_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_440_, 0, _res.v0);
}
lean_dec(v_a_438_);
lean_dec_ref(v_a_437_);
lean_dec(v_a_436_);
lean_dec_ref(v_a_435_);
return v_res_440_;
}
}
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Norm(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_InferType(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_AppBuilder(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_ForallAnd(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Norm(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_ForallAnd(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* initialize_Init_Grind_Norm(uint8_t builtin);
lean_object* initialize_Lean_Meta_InferType(uint8_t builtin);
lean_object* initialize_Lean_Meta_AppBuilder(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_ForallAnd(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Norm(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_ForallAnd(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_ForallAnd(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_ForallAnd(builtin);
}
#ifdef __cplusplus
}
#endif
