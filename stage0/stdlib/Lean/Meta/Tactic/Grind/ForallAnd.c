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
lean_object* l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "forall_congr"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___closed__4_value),LEAN_SCALAR_PTR_LITERAL(213, 145, 235, 56, 9, 236, 160, 253)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___closed__5_value;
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_forallImpAnd_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_forallImpAnd_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_hasDepBinder(lean_object* v_a_1_){
_start:
{
if (lean_obj_tag(v_a_1_) == 7)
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
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go_spec__0___redArg___lam__0(lean_object* v_k_23_, lean_object* v_b_24_, lean_object* v___y_25_, lean_object* v___y_26_, lean_object* v___y_27_, lean_object* v___y_28_){
_start:
{
lean_object* v___x_30_; 
lean_inc(v___y_28_);
lean_inc_ref(v___y_27_);
lean_inc(v___y_26_);
lean_inc_ref(v___y_25_);
v___x_30_ = lean_apply_6(v_k_23_, v_b_24_, v___y_25_, v___y_26_, v___y_27_, v___y_28_, lean_box(0));
return v___x_30_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go_spec__0___redArg___lam__0___boxed(lean_object* v_k_31_, lean_object* v_b_32_, lean_object* v___y_33_, lean_object* v___y_34_, lean_object* v___y_35_, lean_object* v___y_36_, lean_object* v___y_37_){
_start:
{
lean_object* v_res_38_; 
v_res_38_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go_spec__0___redArg___lam__0(v_k_31_, v_b_32_, v___y_33_, v___y_34_, v___y_35_, v___y_36_);
lean_dec(v___y_36_);
lean_dec_ref(v___y_35_);
lean_dec(v___y_34_);
lean_dec_ref(v___y_33_);
return v_res_38_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go_spec__0___redArg(lean_object* v_name_39_, uint8_t v_bi_40_, lean_object* v_type_41_, lean_object* v_k_42_, uint8_t v_kind_43_, lean_object* v___y_44_, lean_object* v___y_45_, lean_object* v___y_46_, lean_object* v___y_47_){
_start:
{
lean_object* v___f_49_; lean_object* v___x_50_; 
v___f_49_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go_spec__0___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_49_, 0, v_k_42_);
v___x_50_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_39_, v_bi_40_, v_type_41_, v___f_49_, v_kind_43_, v___y_44_, v___y_45_, v___y_46_, v___y_47_);
if (lean_obj_tag(v___x_50_) == 0)
{
lean_object* v_a_51_; lean_object* v___x_53_; uint8_t v_isShared_54_; uint8_t v_isSharedCheck_58_; 
v_a_51_ = lean_ctor_get(v___x_50_, 0);
v_isSharedCheck_58_ = !lean_is_exclusive(v___x_50_);
if (v_isSharedCheck_58_ == 0)
{
v___x_53_ = v___x_50_;
v_isShared_54_ = v_isSharedCheck_58_;
goto v_resetjp_52_;
}
else
{
lean_inc(v_a_51_);
lean_dec(v___x_50_);
v___x_53_ = lean_box(0);
v_isShared_54_ = v_isSharedCheck_58_;
goto v_resetjp_52_;
}
v_resetjp_52_:
{
lean_object* v___x_56_; 
if (v_isShared_54_ == 0)
{
v___x_56_ = v___x_53_;
goto v_reusejp_55_;
}
else
{
lean_object* v_reuseFailAlloc_57_; 
v_reuseFailAlloc_57_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_57_, 0, v_a_51_);
v___x_56_ = v_reuseFailAlloc_57_;
goto v_reusejp_55_;
}
v_reusejp_55_:
{
return v___x_56_;
}
}
}
else
{
lean_object* v_a_59_; lean_object* v___x_61_; uint8_t v_isShared_62_; uint8_t v_isSharedCheck_66_; 
v_a_59_ = lean_ctor_get(v___x_50_, 0);
v_isSharedCheck_66_ = !lean_is_exclusive(v___x_50_);
if (v_isSharedCheck_66_ == 0)
{
v___x_61_ = v___x_50_;
v_isShared_62_ = v_isSharedCheck_66_;
goto v_resetjp_60_;
}
else
{
lean_inc(v_a_59_);
lean_dec(v___x_50_);
v___x_61_ = lean_box(0);
v_isShared_62_ = v_isSharedCheck_66_;
goto v_resetjp_60_;
}
v_resetjp_60_:
{
lean_object* v___x_64_; 
if (v_isShared_62_ == 0)
{
v___x_64_ = v___x_61_;
goto v_reusejp_63_;
}
else
{
lean_object* v_reuseFailAlloc_65_; 
v_reuseFailAlloc_65_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_65_, 0, v_a_59_);
v___x_64_ = v_reuseFailAlloc_65_;
goto v_reusejp_63_;
}
v_reusejp_63_:
{
return v___x_64_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go_spec__0___redArg___boxed(lean_object* v_name_67_, lean_object* v_bi_68_, lean_object* v_type_69_, lean_object* v_k_70_, lean_object* v_kind_71_, lean_object* v___y_72_, lean_object* v___y_73_, lean_object* v___y_74_, lean_object* v___y_75_, lean_object* v___y_76_){
_start:
{
uint8_t v_bi_boxed_77_; uint8_t v_kind_boxed_78_; lean_object* v_res_79_; 
v_bi_boxed_77_ = lean_unbox(v_bi_68_);
v_kind_boxed_78_ = lean_unbox(v_kind_71_);
v_res_79_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go_spec__0___redArg(v_name_67_, v_bi_boxed_77_, v_type_69_, v_k_70_, v_kind_boxed_78_, v___y_72_, v___y_73_, v___y_74_, v___y_75_);
lean_dec(v___y_75_);
lean_dec_ref(v___y_74_);
lean_dec(v___y_73_);
lean_dec_ref(v___y_72_);
return v_res_79_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go_spec__0(lean_object* v_00_u03b1_80_, lean_object* v_name_81_, uint8_t v_bi_82_, lean_object* v_type_83_, lean_object* v_k_84_, uint8_t v_kind_85_, lean_object* v___y_86_, lean_object* v___y_87_, lean_object* v___y_88_, lean_object* v___y_89_){
_start:
{
lean_object* v___x_91_; 
v___x_91_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go_spec__0___redArg(v_name_81_, v_bi_82_, v_type_83_, v_k_84_, v_kind_85_, v___y_86_, v___y_87_, v___y_88_, v___y_89_);
return v___x_91_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go_spec__0___boxed(lean_object* v_00_u03b1_92_, lean_object* v_name_93_, lean_object* v_bi_94_, lean_object* v_type_95_, lean_object* v_k_96_, lean_object* v_kind_97_, lean_object* v___y_98_, lean_object* v___y_99_, lean_object* v___y_100_, lean_object* v___y_101_, lean_object* v___y_102_){
_start:
{
uint8_t v_bi_boxed_103_; uint8_t v_kind_boxed_104_; lean_object* v_res_105_; 
v_bi_boxed_103_ = lean_unbox(v_bi_94_);
v_kind_boxed_104_ = lean_unbox(v_kind_97_);
v_res_105_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go_spec__0(v_00_u03b1_92_, v_name_93_, v_bi_boxed_103_, v_type_95_, v_k_96_, v_kind_boxed_104_, v___y_98_, v___y_99_, v___y_100_, v___y_101_);
lean_dec(v___y_101_);
lean_dec_ref(v___y_100_);
lean_dec(v___y_99_);
lean_dec_ref(v___y_98_);
return v_res_105_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___closed__2(void){
_start:
{
lean_object* v___x_119_; lean_object* v___x_120_; 
v___x_119_ = lean_unsigned_to_nat(0u);
v___x_120_ = l_Lean_Level_ofNat(v___x_119_);
return v___x_120_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___closed__3(void){
_start:
{
lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; 
v___x_121_ = lean_box(0);
v___x_122_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___closed__2, &l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___closed__2);
v___x_123_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_123_, 0, v___x_122_);
lean_ctor_set(v___x_123_, 1, v___x_121_);
return v___x_123_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___boxed(lean_object* v_body_124_, lean_object* v___x_125_, lean_object* v_a_126_, lean_object* v_binderType_127_, lean_object* v_t_128_, lean_object* v_x_129_, lean_object* v___y_130_, lean_object* v___y_131_, lean_object* v___y_132_, lean_object* v___y_133_, lean_object* v___y_134_){
_start:
{
uint8_t v___x_4256__boxed_135_; lean_object* v_res_136_; 
v___x_4256__boxed_135_ = lean_unbox(v___x_125_);
v_res_136_ = l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0(v_body_124_, v___x_4256__boxed_135_, v_a_126_, v_binderType_127_, v_t_128_, v_x_129_, v___y_130_, v___y_131_, v___y_132_, v___y_133_);
lean_dec(v___y_133_);
lean_dec_ref(v___y_132_);
lean_dec(v___y_131_);
lean_dec_ref(v___y_130_);
lean_dec_ref(v_body_124_);
return v_res_136_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go(lean_object* v_t_141_, lean_object* v_a_142_, lean_object* v_a_143_, lean_object* v_a_144_, lean_object* v_a_145_){
_start:
{
lean_object* v___y_148_; lean_object* v___y_149_; lean_object* v___y_150_; lean_object* v___y_151_; lean_object* v___x_262_; 
lean_inc_ref(v_t_141_);
v___x_262_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_t_141_, v_a_143_);
if (lean_obj_tag(v___x_262_) == 0)
{
lean_object* v_a_263_; lean_object* v___x_265_; uint8_t v_isShared_266_; uint8_t v_isSharedCheck_283_; 
v_a_263_ = lean_ctor_get(v___x_262_, 0);
v_isSharedCheck_283_ = !lean_is_exclusive(v___x_262_);
if (v_isSharedCheck_283_ == 0)
{
v___x_265_ = v___x_262_;
v_isShared_266_ = v_isSharedCheck_283_;
goto v_resetjp_264_;
}
else
{
lean_inc(v_a_263_);
lean_dec(v___x_262_);
v___x_265_ = lean_box(0);
v_isShared_266_ = v_isSharedCheck_283_;
goto v_resetjp_264_;
}
v_resetjp_264_:
{
lean_object* v___x_267_; uint8_t v___x_268_; 
v___x_267_ = l_Lean_Expr_cleanupAnnotations(v_a_263_);
lean_dec(v_a_263_);
v___x_268_ = l_Lean_Expr_isApp(v___x_267_);
if (v___x_268_ == 0)
{
lean_dec_ref(v___x_267_);
lean_del_object(v___x_265_);
v___y_148_ = v_a_142_;
v___y_149_ = v_a_143_;
v___y_150_ = v_a_144_;
v___y_151_ = v_a_145_;
goto v___jp_147_;
}
else
{
lean_object* v___x_269_; uint8_t v___x_270_; 
v___x_269_ = l_Lean_Expr_appFnCleanup___redArg(v___x_267_);
v___x_270_ = l_Lean_Expr_isApp(v___x_269_);
if (v___x_270_ == 0)
{
lean_dec_ref(v___x_269_);
lean_dec_ref(v___x_267_);
lean_del_object(v___x_265_);
v___y_148_ = v_a_142_;
v___y_149_ = v_a_143_;
v___y_150_ = v_a_144_;
v___y_151_ = v_a_145_;
goto v___jp_147_;
}
else
{
lean_object* v___x_271_; lean_object* v___x_272_; uint8_t v___x_273_; 
v___x_271_ = l_Lean_Expr_appFnCleanup___redArg(v___x_269_);
v___x_272_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_isCandidate___closed__1));
v___x_273_ = l_Lean_Expr_isConstOf(v___x_271_, v___x_272_);
lean_dec_ref(v___x_271_);
if (v___x_273_ == 0)
{
lean_dec_ref(v___x_269_);
lean_dec_ref(v___x_267_);
lean_del_object(v___x_265_);
v___y_148_ = v_a_142_;
v___y_149_ = v_a_143_;
v___y_150_ = v_a_144_;
v___y_151_ = v_a_145_;
goto v___jp_147_;
}
else
{
lean_object* v_arg_274_; lean_object* v_arg_275_; lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_281_; 
lean_dec_ref(v_t_141_);
v_arg_274_ = lean_ctor_get(v___x_267_, 1);
lean_inc_ref(v_arg_274_);
lean_dec_ref(v___x_267_);
v_arg_275_ = lean_ctor_get(v___x_269_, 1);
lean_inc_ref(v_arg_275_);
lean_dec_ref(v___x_269_);
v___x_276_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___closed__4));
v___x_277_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_277_, 0, v_arg_274_);
lean_ctor_set(v___x_277_, 1, v___x_276_);
v___x_278_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_278_, 0, v_arg_275_);
lean_ctor_set(v___x_278_, 1, v___x_277_);
v___x_279_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_279_, 0, v___x_278_);
if (v_isShared_266_ == 0)
{
lean_ctor_set(v___x_265_, 0, v___x_279_);
v___x_281_ = v___x_265_;
goto v_reusejp_280_;
}
else
{
lean_object* v_reuseFailAlloc_282_; 
v_reuseFailAlloc_282_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_282_, 0, v___x_279_);
v___x_281_ = v_reuseFailAlloc_282_;
goto v_reusejp_280_;
}
v_reusejp_280_:
{
return v___x_281_;
}
}
}
}
}
}
else
{
lean_object* v_a_284_; lean_object* v___x_286_; uint8_t v_isShared_287_; uint8_t v_isSharedCheck_291_; 
lean_dec_ref(v_t_141_);
v_a_284_ = lean_ctor_get(v___x_262_, 0);
v_isSharedCheck_291_ = !lean_is_exclusive(v___x_262_);
if (v_isSharedCheck_291_ == 0)
{
v___x_286_ = v___x_262_;
v_isShared_287_ = v_isSharedCheck_291_;
goto v_resetjp_285_;
}
else
{
lean_inc(v_a_284_);
lean_dec(v___x_262_);
v___x_286_ = lean_box(0);
v_isShared_287_ = v_isSharedCheck_291_;
goto v_resetjp_285_;
}
v_resetjp_285_:
{
lean_object* v___x_289_; 
if (v_isShared_287_ == 0)
{
v___x_289_ = v___x_286_;
goto v_reusejp_288_;
}
else
{
lean_object* v_reuseFailAlloc_290_; 
v_reuseFailAlloc_290_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_290_, 0, v_a_284_);
v___x_289_ = v_reuseFailAlloc_290_;
goto v_reusejp_288_;
}
v_reusejp_288_:
{
return v___x_289_;
}
}
}
v___jp_147_:
{
if (lean_obj_tag(v_t_141_) == 7)
{
lean_object* v_binderName_152_; lean_object* v_binderType_153_; lean_object* v_body_154_; uint8_t v_binderInfo_155_; lean_object* v___x_156_; 
v_binderName_152_ = lean_ctor_get(v_t_141_, 0);
v_binderType_153_ = lean_ctor_get(v_t_141_, 1);
v_body_154_ = lean_ctor_get(v_t_141_, 2);
v_binderInfo_155_ = lean_ctor_get_uint8(v_t_141_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_153_);
v___x_156_ = l_Lean_Meta_getLevel(v_binderType_153_, v___y_148_, v___y_149_, v___y_150_, v___y_151_);
if (lean_obj_tag(v___x_156_) == 0)
{
lean_object* v_a_157_; uint8_t v___x_158_; 
v_a_157_ = lean_ctor_get(v___x_156_, 0);
lean_inc(v_a_157_);
lean_dec_ref_known(v___x_156_, 1);
v___x_158_ = l_Lean_Expr_hasLooseBVars(v_body_154_);
if (v___x_158_ == 0)
{
lean_object* v___x_159_; 
lean_inc_ref(v_body_154_);
v___x_159_ = l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go(v_body_154_, v___y_148_, v___y_149_, v___y_150_, v___y_151_);
if (lean_obj_tag(v___x_159_) == 0)
{
lean_object* v_a_160_; 
v_a_160_ = lean_ctor_get(v___x_159_, 0);
lean_inc(v_a_160_);
if (lean_obj_tag(v_a_160_) == 0)
{
lean_dec(v_a_157_);
lean_dec_ref_known(v_t_141_, 3);
return v___x_159_;
}
else
{
lean_object* v___x_162_; uint8_t v_isShared_163_; uint8_t v_isSharedCheck_246_; 
v_isSharedCheck_246_ = !lean_is_exclusive(v___x_159_);
if (v_isSharedCheck_246_ == 0)
{
lean_object* v_unused_247_; 
v_unused_247_ = lean_ctor_get(v___x_159_, 0);
lean_dec(v_unused_247_);
v___x_162_ = v___x_159_;
v_isShared_163_ = v_isSharedCheck_246_;
goto v_resetjp_161_;
}
else
{
lean_dec(v___x_159_);
v___x_162_ = lean_box(0);
v_isShared_163_ = v_isSharedCheck_246_;
goto v_resetjp_161_;
}
v_resetjp_161_:
{
lean_object* v_val_164_; lean_object* v___x_166_; uint8_t v_isShared_167_; uint8_t v_isSharedCheck_245_; 
v_val_164_ = lean_ctor_get(v_a_160_, 0);
v_isSharedCheck_245_ = !lean_is_exclusive(v_a_160_);
if (v_isSharedCheck_245_ == 0)
{
v___x_166_ = v_a_160_;
v_isShared_167_ = v_isSharedCheck_245_;
goto v_resetjp_165_;
}
else
{
lean_inc(v_val_164_);
lean_dec(v_a_160_);
v___x_166_ = lean_box(0);
v_isShared_167_ = v_isSharedCheck_245_;
goto v_resetjp_165_;
}
v_resetjp_165_:
{
lean_object* v_snd_168_; lean_object* v_snd_169_; lean_object* v_fst_170_; lean_object* v___x_172_; uint8_t v_isShared_173_; uint8_t v_isSharedCheck_243_; 
v_snd_168_ = lean_ctor_get(v_val_164_, 1);
lean_inc(v_snd_168_);
v_snd_169_ = lean_ctor_get(v_snd_168_, 1);
lean_inc(v_snd_169_);
v_fst_170_ = lean_ctor_get(v_val_164_, 0);
v_isSharedCheck_243_ = !lean_is_exclusive(v_val_164_);
if (v_isSharedCheck_243_ == 0)
{
lean_object* v_unused_244_; 
v_unused_244_ = lean_ctor_get(v_val_164_, 1);
lean_dec(v_unused_244_);
v___x_172_ = v_val_164_;
v_isShared_173_ = v_isSharedCheck_243_;
goto v_resetjp_171_;
}
else
{
lean_inc(v_fst_170_);
lean_dec(v_val_164_);
v___x_172_ = lean_box(0);
v_isShared_173_ = v_isSharedCheck_243_;
goto v_resetjp_171_;
}
v_resetjp_171_:
{
lean_object* v_fst_174_; lean_object* v___x_176_; uint8_t v_isShared_177_; uint8_t v_isSharedCheck_241_; 
v_fst_174_ = lean_ctor_get(v_snd_168_, 0);
v_isSharedCheck_241_ = !lean_is_exclusive(v_snd_168_);
if (v_isSharedCheck_241_ == 0)
{
lean_object* v_unused_242_; 
v_unused_242_ = lean_ctor_get(v_snd_168_, 1);
lean_dec(v_unused_242_);
v___x_176_ = v_snd_168_;
v_isShared_177_ = v_isSharedCheck_241_;
goto v_resetjp_175_;
}
else
{
lean_inc(v_fst_174_);
lean_dec(v_snd_168_);
v___x_176_ = lean_box(0);
v_isShared_177_ = v_isSharedCheck_241_;
goto v_resetjp_175_;
}
v_resetjp_175_:
{
lean_object* v_fst_178_; lean_object* v_snd_179_; lean_object* v___x_181_; uint8_t v_isShared_182_; uint8_t v_isSharedCheck_240_; 
v_fst_178_ = lean_ctor_get(v_snd_169_, 0);
v_snd_179_ = lean_ctor_get(v_snd_169_, 1);
v_isSharedCheck_240_ = !lean_is_exclusive(v_snd_169_);
if (v_isSharedCheck_240_ == 0)
{
v___x_181_ = v_snd_169_;
v_isShared_182_ = v_isSharedCheck_240_;
goto v_resetjp_180_;
}
else
{
lean_inc(v_snd_179_);
lean_inc(v_fst_178_);
lean_dec(v_snd_169_);
v___x_181_ = lean_box(0);
v_isShared_182_ = v_isSharedCheck_240_;
goto v_resetjp_180_;
}
v_resetjp_180_:
{
lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v___x_191_; 
lean_inc_n(v_fst_170_, 2);
lean_inc_ref_n(v_binderType_153_, 5);
lean_inc_n(v_binderName_152_, 4);
v___x_183_ = l_Lean_mkForall(v_binderName_152_, v_binderInfo_155_, v_binderType_153_, v_fst_170_);
lean_inc_n(v_fst_174_, 2);
v___x_184_ = l_Lean_mkForall(v_binderName_152_, v_binderInfo_155_, v_binderType_153_, v_fst_174_);
v___x_185_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___closed__3));
v___x_186_ = lean_box(0);
lean_inc(v_a_157_);
v___x_187_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_187_, 0, v_a_157_);
lean_ctor_set(v___x_187_, 1, v___x_186_);
v___x_188_ = l_Lean_mkConst(v___x_185_, v___x_187_);
v___x_189_ = l_Lean_mkLambda(v_binderName_152_, v_binderInfo_155_, v_binderType_153_, v_fst_170_);
v___x_190_ = l_Lean_mkLambda(v_binderName_152_, v_binderInfo_155_, v_binderType_153_, v_fst_174_);
v___x_191_ = l_Lean_mkApp3(v___x_188_, v_binderType_153_, v___x_189_, v___x_190_);
if (lean_obj_tag(v_fst_178_) == 0)
{
lean_object* v___x_193_; 
lean_dec(v_fst_174_);
lean_dec(v_fst_170_);
lean_dec(v_a_157_);
lean_dec_ref_known(v_t_141_, 3);
if (v_isShared_167_ == 0)
{
lean_ctor_set(v___x_166_, 0, v___x_191_);
v___x_193_ = v___x_166_;
goto v_reusejp_192_;
}
else
{
lean_object* v_reuseFailAlloc_207_; 
v_reuseFailAlloc_207_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_207_, 0, v___x_191_);
v___x_193_ = v_reuseFailAlloc_207_;
goto v_reusejp_192_;
}
v_reusejp_192_:
{
lean_object* v___x_195_; 
if (v_isShared_182_ == 0)
{
lean_ctor_set(v___x_181_, 0, v___x_193_);
v___x_195_ = v___x_181_;
goto v_reusejp_194_;
}
else
{
lean_object* v_reuseFailAlloc_206_; 
v_reuseFailAlloc_206_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_206_, 0, v___x_193_);
lean_ctor_set(v_reuseFailAlloc_206_, 1, v_snd_179_);
v___x_195_ = v_reuseFailAlloc_206_;
goto v_reusejp_194_;
}
v_reusejp_194_:
{
lean_object* v___x_197_; 
if (v_isShared_177_ == 0)
{
lean_ctor_set(v___x_176_, 1, v___x_195_);
lean_ctor_set(v___x_176_, 0, v___x_184_);
v___x_197_ = v___x_176_;
goto v_reusejp_196_;
}
else
{
lean_object* v_reuseFailAlloc_205_; 
v_reuseFailAlloc_205_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_205_, 0, v___x_184_);
lean_ctor_set(v_reuseFailAlloc_205_, 1, v___x_195_);
v___x_197_ = v_reuseFailAlloc_205_;
goto v_reusejp_196_;
}
v_reusejp_196_:
{
lean_object* v___x_199_; 
if (v_isShared_173_ == 0)
{
lean_ctor_set(v___x_172_, 1, v___x_197_);
lean_ctor_set(v___x_172_, 0, v___x_183_);
v___x_199_ = v___x_172_;
goto v_reusejp_198_;
}
else
{
lean_object* v_reuseFailAlloc_204_; 
v_reuseFailAlloc_204_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_204_, 0, v___x_183_);
lean_ctor_set(v_reuseFailAlloc_204_, 1, v___x_197_);
v___x_199_ = v_reuseFailAlloc_204_;
goto v_reusejp_198_;
}
v_reusejp_198_:
{
lean_object* v___x_200_; lean_object* v___x_202_; 
v___x_200_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_200_, 0, v___x_199_);
if (v_isShared_163_ == 0)
{
lean_ctor_set(v___x_162_, 0, v___x_200_);
v___x_202_ = v___x_162_;
goto v_reusejp_201_;
}
else
{
lean_object* v_reuseFailAlloc_203_; 
v_reuseFailAlloc_203_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_203_, 0, v___x_200_);
v___x_202_ = v_reuseFailAlloc_203_;
goto v_reusejp_201_;
}
v_reusejp_201_:
{
return v___x_202_;
}
}
}
}
}
}
else
{
lean_object* v_val_208_; lean_object* v___x_210_; uint8_t v_isShared_211_; uint8_t v_isSharedCheck_239_; 
v_val_208_ = lean_ctor_get(v_fst_178_, 0);
v_isSharedCheck_239_ = !lean_is_exclusive(v_fst_178_);
if (v_isSharedCheck_239_ == 0)
{
v___x_210_ = v_fst_178_;
v_isShared_211_ = v_isSharedCheck_239_;
goto v_resetjp_209_;
}
else
{
lean_inc(v_val_208_);
lean_dec(v_fst_178_);
v___x_210_ = lean_box(0);
v_isShared_211_ = v_isSharedCheck_239_;
goto v_resetjp_209_;
}
v_resetjp_209_:
{
lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; lean_object* v___x_215_; lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___x_222_; 
v___x_212_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___closed__1));
v___x_213_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___closed__3, &l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___closed__3);
v___x_214_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_214_, 0, v_a_157_);
lean_ctor_set(v___x_214_, 1, v___x_213_);
v___x_215_ = l_Lean_mkConst(v___x_212_, v___x_214_);
v___x_216_ = l_Lean_mkAnd(v_fst_170_, v_fst_174_);
lean_inc_ref(v___x_216_);
lean_inc_ref(v_body_154_);
lean_inc_ref_n(v_binderType_153_, 2);
v___x_217_ = l_Lean_mkApp4(v___x_215_, v_binderType_153_, v_body_154_, v___x_216_, v_val_208_);
lean_inc(v_binderName_152_);
v___x_218_ = l_Lean_mkForall(v_binderName_152_, v_binderInfo_155_, v_binderType_153_, v___x_216_);
lean_inc_ref(v___x_184_);
lean_inc_ref(v___x_183_);
v___x_219_ = l_Lean_mkAnd(v___x_183_, v___x_184_);
v___x_220_ = l_Lean_Meta_mkEqTransCoreProp(v_t_141_, v___x_218_, v___x_219_, v___x_217_, v___x_191_);
if (v_isShared_211_ == 0)
{
lean_ctor_set(v___x_210_, 0, v___x_220_);
v___x_222_ = v___x_210_;
goto v_reusejp_221_;
}
else
{
lean_object* v_reuseFailAlloc_238_; 
v_reuseFailAlloc_238_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_238_, 0, v___x_220_);
v___x_222_ = v_reuseFailAlloc_238_;
goto v_reusejp_221_;
}
v_reusejp_221_:
{
lean_object* v___x_224_; 
if (v_isShared_182_ == 0)
{
lean_ctor_set(v___x_181_, 0, v___x_222_);
v___x_224_ = v___x_181_;
goto v_reusejp_223_;
}
else
{
lean_object* v_reuseFailAlloc_237_; 
v_reuseFailAlloc_237_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_237_, 0, v___x_222_);
lean_ctor_set(v_reuseFailAlloc_237_, 1, v_snd_179_);
v___x_224_ = v_reuseFailAlloc_237_;
goto v_reusejp_223_;
}
v_reusejp_223_:
{
lean_object* v___x_226_; 
if (v_isShared_177_ == 0)
{
lean_ctor_set(v___x_176_, 1, v___x_224_);
lean_ctor_set(v___x_176_, 0, v___x_184_);
v___x_226_ = v___x_176_;
goto v_reusejp_225_;
}
else
{
lean_object* v_reuseFailAlloc_236_; 
v_reuseFailAlloc_236_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_236_, 0, v___x_184_);
lean_ctor_set(v_reuseFailAlloc_236_, 1, v___x_224_);
v___x_226_ = v_reuseFailAlloc_236_;
goto v_reusejp_225_;
}
v_reusejp_225_:
{
lean_object* v___x_228_; 
if (v_isShared_173_ == 0)
{
lean_ctor_set(v___x_172_, 1, v___x_226_);
lean_ctor_set(v___x_172_, 0, v___x_183_);
v___x_228_ = v___x_172_;
goto v_reusejp_227_;
}
else
{
lean_object* v_reuseFailAlloc_235_; 
v_reuseFailAlloc_235_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_235_, 0, v___x_183_);
lean_ctor_set(v_reuseFailAlloc_235_, 1, v___x_226_);
v___x_228_ = v_reuseFailAlloc_235_;
goto v_reusejp_227_;
}
v_reusejp_227_:
{
lean_object* v___x_230_; 
if (v_isShared_167_ == 0)
{
lean_ctor_set(v___x_166_, 0, v___x_228_);
v___x_230_ = v___x_166_;
goto v_reusejp_229_;
}
else
{
lean_object* v_reuseFailAlloc_234_; 
v_reuseFailAlloc_234_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_234_, 0, v___x_228_);
v___x_230_ = v_reuseFailAlloc_234_;
goto v_reusejp_229_;
}
v_reusejp_229_:
{
lean_object* v___x_232_; 
if (v_isShared_163_ == 0)
{
lean_ctor_set(v___x_162_, 0, v___x_230_);
v___x_232_ = v___x_162_;
goto v_reusejp_231_;
}
else
{
lean_object* v_reuseFailAlloc_233_; 
v_reuseFailAlloc_233_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_233_, 0, v___x_230_);
v___x_232_ = v_reuseFailAlloc_233_;
goto v_reusejp_231_;
}
v_reusejp_231_:
{
return v___x_232_;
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
}
}
}
else
{
lean_dec(v_a_157_);
lean_dec_ref_known(v_t_141_, 3);
return v___x_159_;
}
}
else
{
lean_object* v___x_248_; lean_object* v___f_249_; uint8_t v___x_250_; lean_object* v___x_251_; 
lean_inc_ref(v_body_154_);
lean_inc_ref_n(v_binderType_153_, 2);
lean_inc(v_binderName_152_);
v___x_248_ = lean_box(v___x_158_);
v___f_249_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___boxed), 11, 5);
lean_closure_set(v___f_249_, 0, v_body_154_);
lean_closure_set(v___f_249_, 1, v___x_248_);
lean_closure_set(v___f_249_, 2, v_a_157_);
lean_closure_set(v___f_249_, 3, v_binderType_153_);
lean_closure_set(v___f_249_, 4, v_t_141_);
v___x_250_ = 0;
v___x_251_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go_spec__0___redArg(v_binderName_152_, v_binderInfo_155_, v_binderType_153_, v___f_249_, v___x_250_, v___y_148_, v___y_149_, v___y_150_, v___y_151_);
return v___x_251_;
}
}
else
{
lean_object* v_a_252_; lean_object* v___x_254_; uint8_t v_isShared_255_; uint8_t v_isSharedCheck_259_; 
lean_dec_ref_known(v_t_141_, 3);
v_a_252_ = lean_ctor_get(v___x_156_, 0);
v_isSharedCheck_259_ = !lean_is_exclusive(v___x_156_);
if (v_isSharedCheck_259_ == 0)
{
v___x_254_ = v___x_156_;
v_isShared_255_ = v_isSharedCheck_259_;
goto v_resetjp_253_;
}
else
{
lean_inc(v_a_252_);
lean_dec(v___x_156_);
v___x_254_ = lean_box(0);
v_isShared_255_ = v_isSharedCheck_259_;
goto v_resetjp_253_;
}
v_resetjp_253_:
{
lean_object* v___x_257_; 
if (v_isShared_255_ == 0)
{
v___x_257_ = v___x_254_;
goto v_reusejp_256_;
}
else
{
lean_object* v_reuseFailAlloc_258_; 
v_reuseFailAlloc_258_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_258_, 0, v_a_252_);
v___x_257_ = v_reuseFailAlloc_258_;
goto v_reusejp_256_;
}
v_reusejp_256_:
{
return v___x_257_;
}
}
}
}
else
{
lean_object* v___x_260_; lean_object* v___x_261_; 
lean_dec_ref(v_t_141_);
v___x_260_ = lean_box(0);
v___x_261_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_261_, 0, v___x_260_);
return v___x_261_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0(lean_object* v_body_292_, uint8_t v___x_293_, lean_object* v_a_294_, lean_object* v_binderType_295_, lean_object* v_t_296_, lean_object* v_x_297_, lean_object* v___y_298_, lean_object* v___y_299_, lean_object* v___y_300_, lean_object* v___y_301_){
_start:
{
lean_object* v___x_303_; lean_object* v___x_304_; 
v___x_303_ = lean_expr_instantiate1(v_body_292_, v_x_297_);
lean_inc_ref(v___x_303_);
v___x_304_ = l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go(v___x_303_, v___y_298_, v___y_299_, v___y_300_, v___y_301_);
if (lean_obj_tag(v___x_304_) == 0)
{
lean_object* v_a_305_; 
v_a_305_ = lean_ctor_get(v___x_304_, 0);
lean_inc(v_a_305_);
if (lean_obj_tag(v_a_305_) == 0)
{
lean_dec_ref(v___x_303_);
lean_dec_ref(v_x_297_);
lean_dec_ref(v_t_296_);
lean_dec_ref(v_binderType_295_);
lean_dec(v_a_294_);
return v___x_304_;
}
else
{
lean_object* v___x_307_; uint8_t v_isShared_308_; uint8_t v_isSharedCheck_481_; 
v_isSharedCheck_481_ = !lean_is_exclusive(v___x_304_);
if (v_isSharedCheck_481_ == 0)
{
lean_object* v_unused_482_; 
v_unused_482_ = lean_ctor_get(v___x_304_, 0);
lean_dec(v_unused_482_);
v___x_307_ = v___x_304_;
v_isShared_308_ = v_isSharedCheck_481_;
goto v_resetjp_306_;
}
else
{
lean_dec(v___x_304_);
v___x_307_ = lean_box(0);
v_isShared_308_ = v_isSharedCheck_481_;
goto v_resetjp_306_;
}
v_resetjp_306_:
{
lean_object* v_val_309_; lean_object* v___x_311_; uint8_t v_isShared_312_; uint8_t v_isSharedCheck_480_; 
v_val_309_ = lean_ctor_get(v_a_305_, 0);
v_isSharedCheck_480_ = !lean_is_exclusive(v_a_305_);
if (v_isSharedCheck_480_ == 0)
{
v___x_311_ = v_a_305_;
v_isShared_312_ = v_isSharedCheck_480_;
goto v_resetjp_310_;
}
else
{
lean_inc(v_val_309_);
lean_dec(v_a_305_);
v___x_311_ = lean_box(0);
v_isShared_312_ = v_isSharedCheck_480_;
goto v_resetjp_310_;
}
v_resetjp_310_:
{
lean_object* v_snd_313_; lean_object* v_snd_314_; lean_object* v_fst_315_; lean_object* v___x_317_; uint8_t v_isShared_318_; uint8_t v_isSharedCheck_478_; 
v_snd_313_ = lean_ctor_get(v_val_309_, 1);
lean_inc(v_snd_313_);
v_snd_314_ = lean_ctor_get(v_snd_313_, 1);
lean_inc(v_snd_314_);
v_fst_315_ = lean_ctor_get(v_val_309_, 0);
v_isSharedCheck_478_ = !lean_is_exclusive(v_val_309_);
if (v_isSharedCheck_478_ == 0)
{
lean_object* v_unused_479_; 
v_unused_479_ = lean_ctor_get(v_val_309_, 1);
lean_dec(v_unused_479_);
v___x_317_ = v_val_309_;
v_isShared_318_ = v_isSharedCheck_478_;
goto v_resetjp_316_;
}
else
{
lean_inc(v_fst_315_);
lean_dec(v_val_309_);
v___x_317_ = lean_box(0);
v_isShared_318_ = v_isSharedCheck_478_;
goto v_resetjp_316_;
}
v_resetjp_316_:
{
lean_object* v_fst_319_; lean_object* v___x_321_; uint8_t v_isShared_322_; uint8_t v_isSharedCheck_476_; 
v_fst_319_ = lean_ctor_get(v_snd_313_, 0);
v_isSharedCheck_476_ = !lean_is_exclusive(v_snd_313_);
if (v_isSharedCheck_476_ == 0)
{
lean_object* v_unused_477_; 
v_unused_477_ = lean_ctor_get(v_snd_313_, 1);
lean_dec(v_unused_477_);
v___x_321_ = v_snd_313_;
v_isShared_322_ = v_isSharedCheck_476_;
goto v_resetjp_320_;
}
else
{
lean_inc(v_fst_319_);
lean_dec(v_snd_313_);
v___x_321_ = lean_box(0);
v_isShared_322_ = v_isSharedCheck_476_;
goto v_resetjp_320_;
}
v_resetjp_320_:
{
lean_object* v_fst_323_; lean_object* v___x_325_; uint8_t v_isShared_326_; uint8_t v_isSharedCheck_474_; 
v_fst_323_ = lean_ctor_get(v_snd_314_, 0);
v_isSharedCheck_474_ = !lean_is_exclusive(v_snd_314_);
if (v_isSharedCheck_474_ == 0)
{
lean_object* v_unused_475_; 
v_unused_475_ = lean_ctor_get(v_snd_314_, 1);
lean_dec(v_unused_475_);
v___x_325_ = v_snd_314_;
v_isShared_326_ = v_isSharedCheck_474_;
goto v_resetjp_324_;
}
else
{
lean_inc(v_fst_323_);
lean_dec(v_snd_314_);
v___x_325_ = lean_box(0);
v_isShared_326_ = v_isSharedCheck_474_;
goto v_resetjp_324_;
}
v_resetjp_324_:
{
lean_object* v___x_327_; lean_object* v___x_328_; lean_object* v___x_329_; uint8_t v___x_330_; uint8_t v___x_331_; lean_object* v___x_332_; 
v___x_327_ = lean_unsigned_to_nat(1u);
v___x_328_ = lean_mk_empty_array_with_capacity(v___x_327_);
v___x_329_ = lean_array_push(v___x_328_, v_x_297_);
v___x_330_ = 0;
v___x_331_ = 1;
lean_inc(v_fst_315_);
v___x_332_ = l_Lean_Meta_mkForallFVars(v___x_329_, v_fst_315_, v___x_330_, v___x_293_, v___x_293_, v___x_331_, v___y_298_, v___y_299_, v___y_300_, v___y_301_);
if (lean_obj_tag(v___x_332_) == 0)
{
lean_object* v_a_333_; lean_object* v___x_334_; 
v_a_333_ = lean_ctor_get(v___x_332_, 0);
lean_inc(v_a_333_);
lean_dec_ref_known(v___x_332_, 1);
lean_inc(v_fst_319_);
v___x_334_ = l_Lean_Meta_mkForallFVars(v___x_329_, v_fst_319_, v___x_330_, v___x_293_, v___x_293_, v___x_331_, v___y_298_, v___y_299_, v___y_300_, v___y_301_);
if (lean_obj_tag(v___x_334_) == 0)
{
lean_object* v_a_335_; lean_object* v___x_336_; 
v_a_335_ = lean_ctor_get(v___x_334_, 0);
lean_inc(v_a_335_);
lean_dec_ref_known(v___x_334_, 1);
lean_inc(v_fst_315_);
v___x_336_ = l_Lean_Meta_mkLambdaFVars(v___x_329_, v_fst_315_, v___x_330_, v___x_293_, v___x_330_, v___x_293_, v___x_331_, v___y_298_, v___y_299_, v___y_300_, v___y_301_);
if (lean_obj_tag(v___x_336_) == 0)
{
lean_object* v_a_337_; lean_object* v___x_338_; 
v_a_337_ = lean_ctor_get(v___x_336_, 0);
lean_inc(v_a_337_);
lean_dec_ref_known(v___x_336_, 1);
lean_inc(v_fst_319_);
v___x_338_ = l_Lean_Meta_mkLambdaFVars(v___x_329_, v_fst_319_, v___x_330_, v___x_293_, v___x_330_, v___x_293_, v___x_331_, v___y_298_, v___y_299_, v___y_300_, v___y_301_);
if (lean_obj_tag(v___x_338_) == 0)
{
lean_object* v_a_339_; lean_object* v___x_341_; uint8_t v_isShared_342_; uint8_t v_isSharedCheck_441_; 
v_a_339_ = lean_ctor_get(v___x_338_, 0);
v_isSharedCheck_441_ = !lean_is_exclusive(v___x_338_);
if (v_isSharedCheck_441_ == 0)
{
v___x_341_ = v___x_338_;
v_isShared_342_ = v_isSharedCheck_441_;
goto v_resetjp_340_;
}
else
{
lean_inc(v_a_339_);
lean_dec(v___x_338_);
v___x_341_ = lean_box(0);
v_isShared_342_ = v_isSharedCheck_441_;
goto v_resetjp_340_;
}
v_resetjp_340_:
{
lean_object* v___x_343_; lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v___x_347_; 
v___x_343_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___closed__3));
v___x_344_ = lean_box(0);
v___x_345_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_345_, 0, v_a_294_);
lean_ctor_set(v___x_345_, 1, v___x_344_);
lean_inc_ref(v___x_345_);
v___x_346_ = l_Lean_mkConst(v___x_343_, v___x_345_);
lean_inc_ref(v_binderType_295_);
v___x_347_ = l_Lean_mkApp3(v___x_346_, v_binderType_295_, v_a_337_, v_a_339_);
if (lean_obj_tag(v_fst_323_) == 0)
{
lean_object* v___x_349_; 
lean_dec_ref_known(v___x_345_, 2);
lean_dec_ref(v___x_329_);
lean_dec(v_fst_319_);
lean_dec(v_fst_315_);
lean_dec_ref(v___x_303_);
lean_dec_ref(v_t_296_);
lean_dec_ref(v_binderType_295_);
if (v_isShared_312_ == 0)
{
lean_ctor_set(v___x_311_, 0, v___x_347_);
v___x_349_ = v___x_311_;
goto v_reusejp_348_;
}
else
{
lean_object* v_reuseFailAlloc_366_; 
v_reuseFailAlloc_366_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_366_, 0, v___x_347_);
v___x_349_ = v_reuseFailAlloc_366_;
goto v_reusejp_348_;
}
v_reusejp_348_:
{
lean_object* v___x_350_; lean_object* v___x_352_; 
v___x_350_ = lean_box(v___x_293_);
if (v_isShared_326_ == 0)
{
lean_ctor_set(v___x_325_, 1, v___x_350_);
lean_ctor_set(v___x_325_, 0, v___x_349_);
v___x_352_ = v___x_325_;
goto v_reusejp_351_;
}
else
{
lean_object* v_reuseFailAlloc_365_; 
v_reuseFailAlloc_365_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_365_, 0, v___x_349_);
lean_ctor_set(v_reuseFailAlloc_365_, 1, v___x_350_);
v___x_352_ = v_reuseFailAlloc_365_;
goto v_reusejp_351_;
}
v_reusejp_351_:
{
lean_object* v___x_354_; 
if (v_isShared_322_ == 0)
{
lean_ctor_set(v___x_321_, 1, v___x_352_);
lean_ctor_set(v___x_321_, 0, v_a_335_);
v___x_354_ = v___x_321_;
goto v_reusejp_353_;
}
else
{
lean_object* v_reuseFailAlloc_364_; 
v_reuseFailAlloc_364_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_364_, 0, v_a_335_);
lean_ctor_set(v_reuseFailAlloc_364_, 1, v___x_352_);
v___x_354_ = v_reuseFailAlloc_364_;
goto v_reusejp_353_;
}
v_reusejp_353_:
{
lean_object* v___x_356_; 
if (v_isShared_318_ == 0)
{
lean_ctor_set(v___x_317_, 1, v___x_354_);
lean_ctor_set(v___x_317_, 0, v_a_333_);
v___x_356_ = v___x_317_;
goto v_reusejp_355_;
}
else
{
lean_object* v_reuseFailAlloc_363_; 
v_reuseFailAlloc_363_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_363_, 0, v_a_333_);
lean_ctor_set(v_reuseFailAlloc_363_, 1, v___x_354_);
v___x_356_ = v_reuseFailAlloc_363_;
goto v_reusejp_355_;
}
v_reusejp_355_:
{
lean_object* v___x_358_; 
if (v_isShared_308_ == 0)
{
lean_ctor_set_tag(v___x_307_, 1);
lean_ctor_set(v___x_307_, 0, v___x_356_);
v___x_358_ = v___x_307_;
goto v_reusejp_357_;
}
else
{
lean_object* v_reuseFailAlloc_362_; 
v_reuseFailAlloc_362_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_362_, 0, v___x_356_);
v___x_358_ = v_reuseFailAlloc_362_;
goto v_reusejp_357_;
}
v_reusejp_357_:
{
lean_object* v___x_360_; 
if (v_isShared_342_ == 0)
{
lean_ctor_set(v___x_341_, 0, v___x_358_);
v___x_360_ = v___x_341_;
goto v_reusejp_359_;
}
else
{
lean_object* v_reuseFailAlloc_361_; 
v_reuseFailAlloc_361_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_361_, 0, v___x_358_);
v___x_360_ = v_reuseFailAlloc_361_;
goto v_reusejp_359_;
}
v_reusejp_359_:
{
return v___x_360_;
}
}
}
}
}
}
}
else
{
lean_object* v_val_367_; lean_object* v___x_369_; uint8_t v_isShared_370_; uint8_t v_isSharedCheck_440_; 
lean_del_object(v___x_341_);
lean_del_object(v___x_307_);
v_val_367_ = lean_ctor_get(v_fst_323_, 0);
v_isSharedCheck_440_ = !lean_is_exclusive(v_fst_323_);
if (v_isSharedCheck_440_ == 0)
{
v___x_369_ = v_fst_323_;
v_isShared_370_ = v_isSharedCheck_440_;
goto v_resetjp_368_;
}
else
{
lean_inc(v_val_367_);
lean_dec(v_fst_323_);
v___x_369_ = lean_box(0);
v_isShared_370_ = v_isSharedCheck_440_;
goto v_resetjp_368_;
}
v_resetjp_368_:
{
lean_object* v___x_371_; 
v___x_371_ = l_Lean_Meta_mkLambdaFVars(v___x_329_, v___x_303_, v___x_330_, v___x_293_, v___x_330_, v___x_293_, v___x_331_, v___y_298_, v___y_299_, v___y_300_, v___y_301_);
if (lean_obj_tag(v___x_371_) == 0)
{
lean_object* v_a_372_; lean_object* v___x_373_; lean_object* v___x_374_; 
v_a_372_ = lean_ctor_get(v___x_371_, 0);
lean_inc(v_a_372_);
lean_dec_ref_known(v___x_371_, 1);
v___x_373_ = l_Lean_mkAnd(v_fst_315_, v_fst_319_);
lean_inc_ref(v___x_373_);
v___x_374_ = l_Lean_Meta_mkLambdaFVars(v___x_329_, v___x_373_, v___x_330_, v___x_293_, v___x_330_, v___x_293_, v___x_331_, v___y_298_, v___y_299_, v___y_300_, v___y_301_);
if (lean_obj_tag(v___x_374_) == 0)
{
lean_object* v_a_375_; lean_object* v___x_376_; 
v_a_375_ = lean_ctor_get(v___x_374_, 0);
lean_inc(v_a_375_);
lean_dec_ref_known(v___x_374_, 1);
v___x_376_ = l_Lean_Meta_mkLambdaFVars(v___x_329_, v_val_367_, v___x_330_, v___x_293_, v___x_330_, v___x_293_, v___x_331_, v___y_298_, v___y_299_, v___y_300_, v___y_301_);
if (lean_obj_tag(v___x_376_) == 0)
{
lean_object* v_a_377_; lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; 
v_a_377_ = lean_ctor_get(v___x_376_, 0);
lean_inc(v_a_377_);
lean_dec_ref_known(v___x_376_, 1);
v___x_378_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___closed__5));
v___x_379_ = l_Lean_mkConst(v___x_378_, v___x_345_);
v___x_380_ = l_Lean_mkApp4(v___x_379_, v_binderType_295_, v_a_372_, v_a_375_, v_a_377_);
v___x_381_ = l_Lean_Meta_mkForallFVars(v___x_329_, v___x_373_, v___x_330_, v___x_293_, v___x_293_, v___x_331_, v___y_298_, v___y_299_, v___y_300_, v___y_301_);
lean_dec_ref(v___x_329_);
if (lean_obj_tag(v___x_381_) == 0)
{
lean_object* v_a_382_; lean_object* v___x_384_; uint8_t v_isShared_385_; uint8_t v_isSharedCheck_407_; 
v_a_382_ = lean_ctor_get(v___x_381_, 0);
v_isSharedCheck_407_ = !lean_is_exclusive(v___x_381_);
if (v_isSharedCheck_407_ == 0)
{
v___x_384_ = v___x_381_;
v_isShared_385_ = v_isSharedCheck_407_;
goto v_resetjp_383_;
}
else
{
lean_inc(v_a_382_);
lean_dec(v___x_381_);
v___x_384_ = lean_box(0);
v_isShared_385_ = v_isSharedCheck_407_;
goto v_resetjp_383_;
}
v_resetjp_383_:
{
lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_389_; 
lean_inc(v_a_335_);
lean_inc(v_a_333_);
v___x_386_ = l_Lean_mkAnd(v_a_333_, v_a_335_);
v___x_387_ = l_Lean_Meta_mkEqTransCoreProp(v_t_296_, v_a_382_, v___x_386_, v___x_380_, v___x_347_);
if (v_isShared_370_ == 0)
{
lean_ctor_set(v___x_369_, 0, v___x_387_);
v___x_389_ = v___x_369_;
goto v_reusejp_388_;
}
else
{
lean_object* v_reuseFailAlloc_406_; 
v_reuseFailAlloc_406_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_406_, 0, v___x_387_);
v___x_389_ = v_reuseFailAlloc_406_;
goto v_reusejp_388_;
}
v_reusejp_388_:
{
lean_object* v___x_390_; lean_object* v___x_392_; 
v___x_390_ = lean_box(v___x_293_);
if (v_isShared_326_ == 0)
{
lean_ctor_set(v___x_325_, 1, v___x_390_);
lean_ctor_set(v___x_325_, 0, v___x_389_);
v___x_392_ = v___x_325_;
goto v_reusejp_391_;
}
else
{
lean_object* v_reuseFailAlloc_405_; 
v_reuseFailAlloc_405_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_405_, 0, v___x_389_);
lean_ctor_set(v_reuseFailAlloc_405_, 1, v___x_390_);
v___x_392_ = v_reuseFailAlloc_405_;
goto v_reusejp_391_;
}
v_reusejp_391_:
{
lean_object* v___x_394_; 
if (v_isShared_322_ == 0)
{
lean_ctor_set(v___x_321_, 1, v___x_392_);
lean_ctor_set(v___x_321_, 0, v_a_335_);
v___x_394_ = v___x_321_;
goto v_reusejp_393_;
}
else
{
lean_object* v_reuseFailAlloc_404_; 
v_reuseFailAlloc_404_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_404_, 0, v_a_335_);
lean_ctor_set(v_reuseFailAlloc_404_, 1, v___x_392_);
v___x_394_ = v_reuseFailAlloc_404_;
goto v_reusejp_393_;
}
v_reusejp_393_:
{
lean_object* v___x_396_; 
if (v_isShared_318_ == 0)
{
lean_ctor_set(v___x_317_, 1, v___x_394_);
lean_ctor_set(v___x_317_, 0, v_a_333_);
v___x_396_ = v___x_317_;
goto v_reusejp_395_;
}
else
{
lean_object* v_reuseFailAlloc_403_; 
v_reuseFailAlloc_403_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_403_, 0, v_a_333_);
lean_ctor_set(v_reuseFailAlloc_403_, 1, v___x_394_);
v___x_396_ = v_reuseFailAlloc_403_;
goto v_reusejp_395_;
}
v_reusejp_395_:
{
lean_object* v___x_398_; 
if (v_isShared_312_ == 0)
{
lean_ctor_set(v___x_311_, 0, v___x_396_);
v___x_398_ = v___x_311_;
goto v_reusejp_397_;
}
else
{
lean_object* v_reuseFailAlloc_402_; 
v_reuseFailAlloc_402_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_402_, 0, v___x_396_);
v___x_398_ = v_reuseFailAlloc_402_;
goto v_reusejp_397_;
}
v_reusejp_397_:
{
lean_object* v___x_400_; 
if (v_isShared_385_ == 0)
{
lean_ctor_set(v___x_384_, 0, v___x_398_);
v___x_400_ = v___x_384_;
goto v_reusejp_399_;
}
else
{
lean_object* v_reuseFailAlloc_401_; 
v_reuseFailAlloc_401_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_401_, 0, v___x_398_);
v___x_400_ = v_reuseFailAlloc_401_;
goto v_reusejp_399_;
}
v_reusejp_399_:
{
return v___x_400_;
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
lean_object* v_a_408_; lean_object* v___x_410_; uint8_t v_isShared_411_; uint8_t v_isSharedCheck_415_; 
lean_dec_ref(v___x_380_);
lean_del_object(v___x_369_);
lean_dec_ref(v___x_347_);
lean_dec(v_a_335_);
lean_dec(v_a_333_);
lean_del_object(v___x_325_);
lean_del_object(v___x_321_);
lean_del_object(v___x_317_);
lean_del_object(v___x_311_);
lean_dec_ref(v_t_296_);
v_a_408_ = lean_ctor_get(v___x_381_, 0);
v_isSharedCheck_415_ = !lean_is_exclusive(v___x_381_);
if (v_isSharedCheck_415_ == 0)
{
v___x_410_ = v___x_381_;
v_isShared_411_ = v_isSharedCheck_415_;
goto v_resetjp_409_;
}
else
{
lean_inc(v_a_408_);
lean_dec(v___x_381_);
v___x_410_ = lean_box(0);
v_isShared_411_ = v_isSharedCheck_415_;
goto v_resetjp_409_;
}
v_resetjp_409_:
{
lean_object* v___x_413_; 
if (v_isShared_411_ == 0)
{
v___x_413_ = v___x_410_;
goto v_reusejp_412_;
}
else
{
lean_object* v_reuseFailAlloc_414_; 
v_reuseFailAlloc_414_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_414_, 0, v_a_408_);
v___x_413_ = v_reuseFailAlloc_414_;
goto v_reusejp_412_;
}
v_reusejp_412_:
{
return v___x_413_;
}
}
}
}
else
{
lean_object* v_a_416_; lean_object* v___x_418_; uint8_t v_isShared_419_; uint8_t v_isSharedCheck_423_; 
lean_dec(v_a_375_);
lean_dec_ref(v___x_373_);
lean_dec(v_a_372_);
lean_del_object(v___x_369_);
lean_dec_ref(v___x_347_);
lean_dec_ref_known(v___x_345_, 2);
lean_dec(v_a_335_);
lean_dec(v_a_333_);
lean_dec_ref(v___x_329_);
lean_del_object(v___x_325_);
lean_del_object(v___x_321_);
lean_del_object(v___x_317_);
lean_del_object(v___x_311_);
lean_dec_ref(v_t_296_);
lean_dec_ref(v_binderType_295_);
v_a_416_ = lean_ctor_get(v___x_376_, 0);
v_isSharedCheck_423_ = !lean_is_exclusive(v___x_376_);
if (v_isSharedCheck_423_ == 0)
{
v___x_418_ = v___x_376_;
v_isShared_419_ = v_isSharedCheck_423_;
goto v_resetjp_417_;
}
else
{
lean_inc(v_a_416_);
lean_dec(v___x_376_);
v___x_418_ = lean_box(0);
v_isShared_419_ = v_isSharedCheck_423_;
goto v_resetjp_417_;
}
v_resetjp_417_:
{
lean_object* v___x_421_; 
if (v_isShared_419_ == 0)
{
v___x_421_ = v___x_418_;
goto v_reusejp_420_;
}
else
{
lean_object* v_reuseFailAlloc_422_; 
v_reuseFailAlloc_422_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_422_, 0, v_a_416_);
v___x_421_ = v_reuseFailAlloc_422_;
goto v_reusejp_420_;
}
v_reusejp_420_:
{
return v___x_421_;
}
}
}
}
else
{
lean_object* v_a_424_; lean_object* v___x_426_; uint8_t v_isShared_427_; uint8_t v_isSharedCheck_431_; 
lean_dec_ref(v___x_373_);
lean_dec(v_a_372_);
lean_del_object(v___x_369_);
lean_dec(v_val_367_);
lean_dec_ref(v___x_347_);
lean_dec_ref_known(v___x_345_, 2);
lean_dec(v_a_335_);
lean_dec(v_a_333_);
lean_dec_ref(v___x_329_);
lean_del_object(v___x_325_);
lean_del_object(v___x_321_);
lean_del_object(v___x_317_);
lean_del_object(v___x_311_);
lean_dec_ref(v_t_296_);
lean_dec_ref(v_binderType_295_);
v_a_424_ = lean_ctor_get(v___x_374_, 0);
v_isSharedCheck_431_ = !lean_is_exclusive(v___x_374_);
if (v_isSharedCheck_431_ == 0)
{
v___x_426_ = v___x_374_;
v_isShared_427_ = v_isSharedCheck_431_;
goto v_resetjp_425_;
}
else
{
lean_inc(v_a_424_);
lean_dec(v___x_374_);
v___x_426_ = lean_box(0);
v_isShared_427_ = v_isSharedCheck_431_;
goto v_resetjp_425_;
}
v_resetjp_425_:
{
lean_object* v___x_429_; 
if (v_isShared_427_ == 0)
{
v___x_429_ = v___x_426_;
goto v_reusejp_428_;
}
else
{
lean_object* v_reuseFailAlloc_430_; 
v_reuseFailAlloc_430_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_430_, 0, v_a_424_);
v___x_429_ = v_reuseFailAlloc_430_;
goto v_reusejp_428_;
}
v_reusejp_428_:
{
return v___x_429_;
}
}
}
}
else
{
lean_object* v_a_432_; lean_object* v___x_434_; uint8_t v_isShared_435_; uint8_t v_isSharedCheck_439_; 
lean_del_object(v___x_369_);
lean_dec(v_val_367_);
lean_dec_ref(v___x_347_);
lean_dec_ref_known(v___x_345_, 2);
lean_dec(v_a_335_);
lean_dec(v_a_333_);
lean_dec_ref(v___x_329_);
lean_del_object(v___x_325_);
lean_del_object(v___x_321_);
lean_dec(v_fst_319_);
lean_del_object(v___x_317_);
lean_dec(v_fst_315_);
lean_del_object(v___x_311_);
lean_dec_ref(v_t_296_);
lean_dec_ref(v_binderType_295_);
v_a_432_ = lean_ctor_get(v___x_371_, 0);
v_isSharedCheck_439_ = !lean_is_exclusive(v___x_371_);
if (v_isSharedCheck_439_ == 0)
{
v___x_434_ = v___x_371_;
v_isShared_435_ = v_isSharedCheck_439_;
goto v_resetjp_433_;
}
else
{
lean_inc(v_a_432_);
lean_dec(v___x_371_);
v___x_434_ = lean_box(0);
v_isShared_435_ = v_isSharedCheck_439_;
goto v_resetjp_433_;
}
v_resetjp_433_:
{
lean_object* v___x_437_; 
if (v_isShared_435_ == 0)
{
v___x_437_ = v___x_434_;
goto v_reusejp_436_;
}
else
{
lean_object* v_reuseFailAlloc_438_; 
v_reuseFailAlloc_438_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_438_, 0, v_a_432_);
v___x_437_ = v_reuseFailAlloc_438_;
goto v_reusejp_436_;
}
v_reusejp_436_:
{
return v___x_437_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_442_; lean_object* v___x_444_; uint8_t v_isShared_445_; uint8_t v_isSharedCheck_449_; 
lean_dec(v_a_337_);
lean_dec(v_a_335_);
lean_dec(v_a_333_);
lean_dec_ref(v___x_329_);
lean_del_object(v___x_325_);
lean_dec(v_fst_323_);
lean_del_object(v___x_321_);
lean_dec(v_fst_319_);
lean_del_object(v___x_317_);
lean_dec(v_fst_315_);
lean_del_object(v___x_311_);
lean_del_object(v___x_307_);
lean_dec_ref(v___x_303_);
lean_dec_ref(v_t_296_);
lean_dec_ref(v_binderType_295_);
lean_dec(v_a_294_);
v_a_442_ = lean_ctor_get(v___x_338_, 0);
v_isSharedCheck_449_ = !lean_is_exclusive(v___x_338_);
if (v_isSharedCheck_449_ == 0)
{
v___x_444_ = v___x_338_;
v_isShared_445_ = v_isSharedCheck_449_;
goto v_resetjp_443_;
}
else
{
lean_inc(v_a_442_);
lean_dec(v___x_338_);
v___x_444_ = lean_box(0);
v_isShared_445_ = v_isSharedCheck_449_;
goto v_resetjp_443_;
}
v_resetjp_443_:
{
lean_object* v___x_447_; 
if (v_isShared_445_ == 0)
{
v___x_447_ = v___x_444_;
goto v_reusejp_446_;
}
else
{
lean_object* v_reuseFailAlloc_448_; 
v_reuseFailAlloc_448_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_448_, 0, v_a_442_);
v___x_447_ = v_reuseFailAlloc_448_;
goto v_reusejp_446_;
}
v_reusejp_446_:
{
return v___x_447_;
}
}
}
}
else
{
lean_object* v_a_450_; lean_object* v___x_452_; uint8_t v_isShared_453_; uint8_t v_isSharedCheck_457_; 
lean_dec(v_a_335_);
lean_dec(v_a_333_);
lean_dec_ref(v___x_329_);
lean_del_object(v___x_325_);
lean_dec(v_fst_323_);
lean_del_object(v___x_321_);
lean_dec(v_fst_319_);
lean_del_object(v___x_317_);
lean_dec(v_fst_315_);
lean_del_object(v___x_311_);
lean_del_object(v___x_307_);
lean_dec_ref(v___x_303_);
lean_dec_ref(v_t_296_);
lean_dec_ref(v_binderType_295_);
lean_dec(v_a_294_);
v_a_450_ = lean_ctor_get(v___x_336_, 0);
v_isSharedCheck_457_ = !lean_is_exclusive(v___x_336_);
if (v_isSharedCheck_457_ == 0)
{
v___x_452_ = v___x_336_;
v_isShared_453_ = v_isSharedCheck_457_;
goto v_resetjp_451_;
}
else
{
lean_inc(v_a_450_);
lean_dec(v___x_336_);
v___x_452_ = lean_box(0);
v_isShared_453_ = v_isSharedCheck_457_;
goto v_resetjp_451_;
}
v_resetjp_451_:
{
lean_object* v___x_455_; 
if (v_isShared_453_ == 0)
{
v___x_455_ = v___x_452_;
goto v_reusejp_454_;
}
else
{
lean_object* v_reuseFailAlloc_456_; 
v_reuseFailAlloc_456_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_456_, 0, v_a_450_);
v___x_455_ = v_reuseFailAlloc_456_;
goto v_reusejp_454_;
}
v_reusejp_454_:
{
return v___x_455_;
}
}
}
}
else
{
lean_object* v_a_458_; lean_object* v___x_460_; uint8_t v_isShared_461_; uint8_t v_isSharedCheck_465_; 
lean_dec(v_a_333_);
lean_dec_ref(v___x_329_);
lean_del_object(v___x_325_);
lean_dec(v_fst_323_);
lean_del_object(v___x_321_);
lean_dec(v_fst_319_);
lean_del_object(v___x_317_);
lean_dec(v_fst_315_);
lean_del_object(v___x_311_);
lean_del_object(v___x_307_);
lean_dec_ref(v___x_303_);
lean_dec_ref(v_t_296_);
lean_dec_ref(v_binderType_295_);
lean_dec(v_a_294_);
v_a_458_ = lean_ctor_get(v___x_334_, 0);
v_isSharedCheck_465_ = !lean_is_exclusive(v___x_334_);
if (v_isSharedCheck_465_ == 0)
{
v___x_460_ = v___x_334_;
v_isShared_461_ = v_isSharedCheck_465_;
goto v_resetjp_459_;
}
else
{
lean_inc(v_a_458_);
lean_dec(v___x_334_);
v___x_460_ = lean_box(0);
v_isShared_461_ = v_isSharedCheck_465_;
goto v_resetjp_459_;
}
v_resetjp_459_:
{
lean_object* v___x_463_; 
if (v_isShared_461_ == 0)
{
v___x_463_ = v___x_460_;
goto v_reusejp_462_;
}
else
{
lean_object* v_reuseFailAlloc_464_; 
v_reuseFailAlloc_464_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_464_, 0, v_a_458_);
v___x_463_ = v_reuseFailAlloc_464_;
goto v_reusejp_462_;
}
v_reusejp_462_:
{
return v___x_463_;
}
}
}
}
else
{
lean_object* v_a_466_; lean_object* v___x_468_; uint8_t v_isShared_469_; uint8_t v_isSharedCheck_473_; 
lean_dec_ref(v___x_329_);
lean_del_object(v___x_325_);
lean_dec(v_fst_323_);
lean_del_object(v___x_321_);
lean_dec(v_fst_319_);
lean_del_object(v___x_317_);
lean_dec(v_fst_315_);
lean_del_object(v___x_311_);
lean_del_object(v___x_307_);
lean_dec_ref(v___x_303_);
lean_dec_ref(v_t_296_);
lean_dec_ref(v_binderType_295_);
lean_dec(v_a_294_);
v_a_466_ = lean_ctor_get(v___x_332_, 0);
v_isSharedCheck_473_ = !lean_is_exclusive(v___x_332_);
if (v_isSharedCheck_473_ == 0)
{
v___x_468_ = v___x_332_;
v_isShared_469_ = v_isSharedCheck_473_;
goto v_resetjp_467_;
}
else
{
lean_inc(v_a_466_);
lean_dec(v___x_332_);
v___x_468_ = lean_box(0);
v_isShared_469_ = v_isSharedCheck_473_;
goto v_resetjp_467_;
}
v_resetjp_467_:
{
lean_object* v___x_471_; 
if (v_isShared_469_ == 0)
{
v___x_471_ = v___x_468_;
goto v_reusejp_470_;
}
else
{
lean_object* v_reuseFailAlloc_472_; 
v_reuseFailAlloc_472_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_472_, 0, v_a_466_);
v___x_471_ = v_reuseFailAlloc_472_;
goto v_reusejp_470_;
}
v_reusejp_470_:
{
return v___x_471_;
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
lean_dec_ref(v___x_303_);
lean_dec_ref(v_x_297_);
lean_dec_ref(v_t_296_);
lean_dec_ref(v_binderType_295_);
lean_dec(v_a_294_);
return v___x_304_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___boxed(lean_object* v_t_483_, lean_object* v_a_484_, lean_object* v_a_485_, lean_object* v_a_486_, lean_object* v_a_487_, lean_object* v_a_488_){
_start:
{
lean_object* v_res_489_; 
v_res_489_ = l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go(v_t_483_, v_a_484_, v_a_485_, v_a_486_, v_a_487_);
lean_dec(v_a_487_);
lean_dec_ref(v_a_486_);
lean_dec(v_a_485_);
lean_dec_ref(v_a_484_);
return v_res_489_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_forallImpAnd_x3f(lean_object* v_e_490_, lean_object* v_a_491_, lean_object* v_a_492_, lean_object* v_a_493_, lean_object* v_a_494_){
_start:
{
uint8_t v___x_499_; 
v___x_499_ = l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_isCandidate(v_e_490_);
if (v___x_499_ == 0)
{
lean_object* v___x_500_; lean_object* v___x_501_; 
lean_dec_ref(v_e_490_);
v___x_500_ = lean_box(0);
v___x_501_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_501_, 0, v___x_500_);
return v___x_501_;
}
else
{
lean_object* v___x_502_; 
v___x_502_ = l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go(v_e_490_, v_a_491_, v_a_492_, v_a_493_, v_a_494_);
if (lean_obj_tag(v___x_502_) == 0)
{
lean_object* v_a_503_; lean_object* v___x_505_; uint8_t v_isShared_506_; uint8_t v_isSharedCheck_546_; 
v_a_503_ = lean_ctor_get(v___x_502_, 0);
v_isSharedCheck_546_ = !lean_is_exclusive(v___x_502_);
if (v_isSharedCheck_546_ == 0)
{
v___x_505_ = v___x_502_;
v_isShared_506_ = v_isSharedCheck_546_;
goto v_resetjp_504_;
}
else
{
lean_inc(v_a_503_);
lean_dec(v___x_502_);
v___x_505_ = lean_box(0);
v_isShared_506_ = v_isSharedCheck_546_;
goto v_resetjp_504_;
}
v_resetjp_504_:
{
if (lean_obj_tag(v_a_503_) == 0)
{
lean_del_object(v___x_505_);
goto v___jp_496_;
}
else
{
lean_object* v_val_507_; lean_object* v_snd_508_; lean_object* v_snd_509_; lean_object* v_snd_510_; uint8_t v___x_511_; 
v_val_507_ = lean_ctor_get(v_a_503_, 0);
lean_inc(v_val_507_);
lean_dec_ref_known(v_a_503_, 1);
v_snd_508_ = lean_ctor_get(v_val_507_, 1);
lean_inc(v_snd_508_);
v_snd_509_ = lean_ctor_get(v_snd_508_, 1);
lean_inc(v_snd_509_);
v_snd_510_ = lean_ctor_get(v_snd_509_, 1);
v___x_511_ = lean_unbox(v_snd_510_);
if (v___x_511_ == 0)
{
lean_dec(v_snd_509_);
lean_dec(v_snd_508_);
lean_dec(v_val_507_);
lean_del_object(v___x_505_);
goto v___jp_496_;
}
else
{
lean_object* v_fst_512_; lean_object* v___x_514_; uint8_t v_isShared_515_; uint8_t v_isSharedCheck_544_; 
v_fst_512_ = lean_ctor_get(v_snd_509_, 0);
v_isSharedCheck_544_ = !lean_is_exclusive(v_snd_509_);
if (v_isSharedCheck_544_ == 0)
{
lean_object* v_unused_545_; 
v_unused_545_ = lean_ctor_get(v_snd_509_, 1);
lean_dec(v_unused_545_);
v___x_514_ = v_snd_509_;
v_isShared_515_ = v_isSharedCheck_544_;
goto v_resetjp_513_;
}
else
{
lean_inc(v_fst_512_);
lean_dec(v_snd_509_);
v___x_514_ = lean_box(0);
v_isShared_515_ = v_isSharedCheck_544_;
goto v_resetjp_513_;
}
v_resetjp_513_:
{
if (lean_obj_tag(v_fst_512_) == 0)
{
lean_object* v___x_516_; lean_object* v___x_518_; 
lean_del_object(v___x_514_);
lean_dec(v_snd_508_);
lean_dec(v_val_507_);
v___x_516_ = lean_box(0);
if (v_isShared_506_ == 0)
{
lean_ctor_set(v___x_505_, 0, v___x_516_);
v___x_518_ = v___x_505_;
goto v_reusejp_517_;
}
else
{
lean_object* v_reuseFailAlloc_519_; 
v_reuseFailAlloc_519_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_519_, 0, v___x_516_);
v___x_518_ = v_reuseFailAlloc_519_;
goto v_reusejp_517_;
}
v_reusejp_517_:
{
return v___x_518_;
}
}
else
{
lean_object* v_fst_520_; lean_object* v_fst_521_; lean_object* v___x_523_; uint8_t v_isShared_524_; uint8_t v_isSharedCheck_542_; 
v_fst_520_ = lean_ctor_get(v_val_507_, 0);
lean_inc(v_fst_520_);
lean_dec(v_val_507_);
v_fst_521_ = lean_ctor_get(v_snd_508_, 0);
v_isSharedCheck_542_ = !lean_is_exclusive(v_snd_508_);
if (v_isSharedCheck_542_ == 0)
{
lean_object* v_unused_543_; 
v_unused_543_ = lean_ctor_get(v_snd_508_, 1);
lean_dec(v_unused_543_);
v___x_523_ = v_snd_508_;
v_isShared_524_ = v_isSharedCheck_542_;
goto v_resetjp_522_;
}
else
{
lean_inc(v_fst_521_);
lean_dec(v_snd_508_);
v___x_523_ = lean_box(0);
v_isShared_524_ = v_isSharedCheck_542_;
goto v_resetjp_522_;
}
v_resetjp_522_:
{
lean_object* v_val_525_; lean_object* v___x_527_; uint8_t v_isShared_528_; uint8_t v_isSharedCheck_541_; 
v_val_525_ = lean_ctor_get(v_fst_512_, 0);
v_isSharedCheck_541_ = !lean_is_exclusive(v_fst_512_);
if (v_isSharedCheck_541_ == 0)
{
v___x_527_ = v_fst_512_;
v_isShared_528_ = v_isSharedCheck_541_;
goto v_resetjp_526_;
}
else
{
lean_inc(v_val_525_);
lean_dec(v_fst_512_);
v___x_527_ = lean_box(0);
v_isShared_528_ = v_isSharedCheck_541_;
goto v_resetjp_526_;
}
v_resetjp_526_:
{
lean_object* v___x_530_; 
if (v_isShared_515_ == 0)
{
lean_ctor_set(v___x_514_, 1, v_val_525_);
lean_ctor_set(v___x_514_, 0, v_fst_521_);
v___x_530_ = v___x_514_;
goto v_reusejp_529_;
}
else
{
lean_object* v_reuseFailAlloc_540_; 
v_reuseFailAlloc_540_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_540_, 0, v_fst_521_);
lean_ctor_set(v_reuseFailAlloc_540_, 1, v_val_525_);
v___x_530_ = v_reuseFailAlloc_540_;
goto v_reusejp_529_;
}
v_reusejp_529_:
{
lean_object* v___x_532_; 
if (v_isShared_524_ == 0)
{
lean_ctor_set(v___x_523_, 1, v___x_530_);
lean_ctor_set(v___x_523_, 0, v_fst_520_);
v___x_532_ = v___x_523_;
goto v_reusejp_531_;
}
else
{
lean_object* v_reuseFailAlloc_539_; 
v_reuseFailAlloc_539_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_539_, 0, v_fst_520_);
lean_ctor_set(v_reuseFailAlloc_539_, 1, v___x_530_);
v___x_532_ = v_reuseFailAlloc_539_;
goto v_reusejp_531_;
}
v_reusejp_531_:
{
lean_object* v___x_534_; 
if (v_isShared_528_ == 0)
{
lean_ctor_set(v___x_527_, 0, v___x_532_);
v___x_534_ = v___x_527_;
goto v_reusejp_533_;
}
else
{
lean_object* v_reuseFailAlloc_538_; 
v_reuseFailAlloc_538_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_538_, 0, v___x_532_);
v___x_534_ = v_reuseFailAlloc_538_;
goto v_reusejp_533_;
}
v_reusejp_533_:
{
lean_object* v___x_536_; 
if (v_isShared_506_ == 0)
{
lean_ctor_set(v___x_505_, 0, v___x_534_);
v___x_536_ = v___x_505_;
goto v_reusejp_535_;
}
else
{
lean_object* v_reuseFailAlloc_537_; 
v_reuseFailAlloc_537_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_537_, 0, v___x_534_);
v___x_536_ = v_reuseFailAlloc_537_;
goto v_reusejp_535_;
}
v_reusejp_535_:
{
return v___x_536_;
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
lean_object* v_a_547_; lean_object* v___x_549_; uint8_t v_isShared_550_; uint8_t v_isSharedCheck_554_; 
v_a_547_ = lean_ctor_get(v___x_502_, 0);
v_isSharedCheck_554_ = !lean_is_exclusive(v___x_502_);
if (v_isSharedCheck_554_ == 0)
{
v___x_549_ = v___x_502_;
v_isShared_550_ = v_isSharedCheck_554_;
goto v_resetjp_548_;
}
else
{
lean_inc(v_a_547_);
lean_dec(v___x_502_);
v___x_549_ = lean_box(0);
v_isShared_550_ = v_isSharedCheck_554_;
goto v_resetjp_548_;
}
v_resetjp_548_:
{
lean_object* v___x_552_; 
if (v_isShared_550_ == 0)
{
v___x_552_ = v___x_549_;
goto v_reusejp_551_;
}
else
{
lean_object* v_reuseFailAlloc_553_; 
v_reuseFailAlloc_553_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_553_, 0, v_a_547_);
v___x_552_ = v_reuseFailAlloc_553_;
goto v_reusejp_551_;
}
v_reusejp_551_:
{
return v___x_552_;
}
}
}
}
v___jp_496_:
{
lean_object* v___x_497_; lean_object* v___x_498_; 
v___x_497_ = lean_box(0);
v___x_498_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_498_, 0, v___x_497_);
return v___x_498_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_forallImpAnd_x3f___boxed(lean_object* v_e_555_, lean_object* v_a_556_, lean_object* v_a_557_, lean_object* v_a_558_, lean_object* v_a_559_, lean_object* v_a_560_){
_start:
{
lean_object* v_res_561_; 
v_res_561_ = l_Lean_Meta_Grind_forallImpAnd_x3f(v_e_555_, v_a_556_, v_a_557_, v_a_558_, v_a_559_);
lean_dec(v_a_559_);
lean_dec_ref(v_a_558_);
lean_dec(v_a_557_);
lean_dec_ref(v_a_556_);
return v_res_561_;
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
