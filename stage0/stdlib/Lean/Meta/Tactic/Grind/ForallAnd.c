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
lean_object* v___x_122_; lean_object* v___x_123_; 
v___x_122_ = lean_unsigned_to_nat(0u);
v___x_123_ = l_Lean_Level_ofNat(v___x_122_);
return v___x_123_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___closed__3(void){
_start:
{
lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; 
v___x_124_ = lean_box(0);
v___x_125_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___closed__2, &l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___closed__2);
v___x_126_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_126_, 0, v___x_125_);
lean_ctor_set(v___x_126_, 1, v___x_124_);
return v___x_126_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___boxed(lean_object* v_body_127_, lean_object* v___x_128_, lean_object* v_a_129_, lean_object* v_binderType_130_, lean_object* v_t_131_, lean_object* v_x_132_, lean_object* v___y_133_, lean_object* v___y_134_, lean_object* v___y_135_, lean_object* v___y_136_, lean_object* v___y_137_){
_start:
{
uint8_t v___x_4299__boxed_138_; lean_object* v_res_139_; 
v___x_4299__boxed_138_ = lean_unbox(v___x_128_);
v_res_139_ = l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0(v_body_127_, v___x_4299__boxed_138_, v_a_129_, v_binderType_130_, v_t_131_, v_x_132_, v___y_133_, v___y_134_, v___y_135_, v___y_136_);
lean_dec(v___y_136_);
lean_dec_ref(v___y_135_);
lean_dec(v___y_134_);
lean_dec_ref(v___y_133_);
lean_dec_ref(v_body_127_);
return v_res_139_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go(lean_object* v_t_144_, lean_object* v_a_145_, lean_object* v_a_146_, lean_object* v_a_147_, lean_object* v_a_148_){
_start:
{
lean_object* v___y_151_; lean_object* v___y_152_; lean_object* v___y_153_; lean_object* v___y_154_; lean_object* v___x_268_; 
lean_inc_ref(v_t_144_);
v___x_268_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_t_144_, v_a_146_);
if (lean_obj_tag(v___x_268_) == 0)
{
lean_object* v_a_269_; lean_object* v___x_271_; uint8_t v_isShared_272_; uint8_t v_isSharedCheck_289_; 
v_a_269_ = lean_ctor_get(v___x_268_, 0);
v_isSharedCheck_289_ = !lean_is_exclusive(v___x_268_);
if (v_isSharedCheck_289_ == 0)
{
v___x_271_ = v___x_268_;
v_isShared_272_ = v_isSharedCheck_289_;
goto v_resetjp_270_;
}
else
{
lean_inc(v_a_269_);
lean_dec(v___x_268_);
v___x_271_ = lean_box(0);
v_isShared_272_ = v_isSharedCheck_289_;
goto v_resetjp_270_;
}
v_resetjp_270_:
{
lean_object* v___x_273_; uint8_t v___x_274_; 
v___x_273_ = l_Lean_Expr_cleanupAnnotations(v_a_269_);
lean_dec(v_a_269_);
v___x_274_ = l_Lean_Expr_isApp(v___x_273_);
if (v___x_274_ == 0)
{
lean_dec_ref(v___x_273_);
lean_del_object(v___x_271_);
v___y_151_ = v_a_145_;
v___y_152_ = v_a_146_;
v___y_153_ = v_a_147_;
v___y_154_ = v_a_148_;
goto v___jp_150_;
}
else
{
lean_object* v___x_275_; uint8_t v___x_276_; 
v___x_275_ = l_Lean_Expr_appFnCleanup___redArg(v___x_273_);
v___x_276_ = l_Lean_Expr_isApp(v___x_275_);
if (v___x_276_ == 0)
{
lean_dec_ref(v___x_275_);
lean_dec_ref(v___x_273_);
lean_del_object(v___x_271_);
v___y_151_ = v_a_145_;
v___y_152_ = v_a_146_;
v___y_153_ = v_a_147_;
v___y_154_ = v_a_148_;
goto v___jp_150_;
}
else
{
lean_object* v___x_277_; lean_object* v___x_278_; uint8_t v___x_279_; 
v___x_277_ = l_Lean_Expr_appFnCleanup___redArg(v___x_275_);
v___x_278_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_isCandidate___closed__1));
v___x_279_ = l_Lean_Expr_isConstOf(v___x_277_, v___x_278_);
lean_dec_ref(v___x_277_);
if (v___x_279_ == 0)
{
lean_dec_ref(v___x_275_);
lean_dec_ref(v___x_273_);
lean_del_object(v___x_271_);
v___y_151_ = v_a_145_;
v___y_152_ = v_a_146_;
v___y_153_ = v_a_147_;
v___y_154_ = v_a_148_;
goto v___jp_150_;
}
else
{
lean_object* v_arg_280_; lean_object* v_arg_281_; lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_287_; 
lean_dec_ref(v_t_144_);
v_arg_280_ = lean_ctor_get(v___x_273_, 1);
lean_inc_ref(v_arg_280_);
lean_dec_ref(v___x_273_);
v_arg_281_ = lean_ctor_get(v___x_275_, 1);
lean_inc_ref(v_arg_281_);
lean_dec_ref(v___x_275_);
v___x_282_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___closed__4));
v___x_283_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_283_, 0, v_arg_280_);
lean_ctor_set(v___x_283_, 1, v___x_282_);
v___x_284_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_284_, 0, v_arg_281_);
lean_ctor_set(v___x_284_, 1, v___x_283_);
v___x_285_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_285_, 0, v___x_284_);
if (v_isShared_272_ == 0)
{
lean_ctor_set(v___x_271_, 0, v___x_285_);
v___x_287_ = v___x_271_;
goto v_reusejp_286_;
}
else
{
lean_object* v_reuseFailAlloc_288_; 
v_reuseFailAlloc_288_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_288_, 0, v___x_285_);
v___x_287_ = v_reuseFailAlloc_288_;
goto v_reusejp_286_;
}
v_reusejp_286_:
{
return v___x_287_;
}
}
}
}
}
}
else
{
lean_object* v_a_290_; lean_object* v___x_292_; uint8_t v_isShared_293_; uint8_t v_isSharedCheck_297_; 
lean_dec_ref(v_t_144_);
v_a_290_ = lean_ctor_get(v___x_268_, 0);
v_isSharedCheck_297_ = !lean_is_exclusive(v___x_268_);
if (v_isSharedCheck_297_ == 0)
{
v___x_292_ = v___x_268_;
v_isShared_293_ = v_isSharedCheck_297_;
goto v_resetjp_291_;
}
else
{
lean_inc(v_a_290_);
lean_dec(v___x_268_);
v___x_292_ = lean_box(0);
v_isShared_293_ = v_isSharedCheck_297_;
goto v_resetjp_291_;
}
v_resetjp_291_:
{
lean_object* v___x_295_; 
if (v_isShared_293_ == 0)
{
v___x_295_ = v___x_292_;
goto v_reusejp_294_;
}
else
{
lean_object* v_reuseFailAlloc_296_; 
v_reuseFailAlloc_296_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_296_, 0, v_a_290_);
v___x_295_ = v_reuseFailAlloc_296_;
goto v_reusejp_294_;
}
v_reusejp_294_:
{
return v___x_295_;
}
}
}
v___jp_150_:
{
if (lean_obj_tag(v_t_144_) == 7)
{
lean_object* v_binderName_155_; lean_object* v_binderType_156_; lean_object* v_body_157_; uint8_t v_binderInfo_158_; lean_object* v___x_159_; 
v_binderName_155_ = lean_ctor_get(v_t_144_, 0);
v_binderType_156_ = lean_ctor_get(v_t_144_, 1);
v_body_157_ = lean_ctor_get(v_t_144_, 2);
v_binderInfo_158_ = lean_ctor_get_uint8(v_t_144_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_156_);
v___x_159_ = l_Lean_Meta_getLevel(v_binderType_156_, v___y_151_, v___y_152_, v___y_153_, v___y_154_);
if (lean_obj_tag(v___x_159_) == 0)
{
lean_object* v_a_160_; uint8_t v___x_161_; 
v_a_160_ = lean_ctor_get(v___x_159_, 0);
lean_inc(v_a_160_);
lean_dec_ref_known(v___x_159_, 1);
v___x_161_ = l_Lean_Expr_hasLooseBVars(v_body_157_);
if (v___x_161_ == 0)
{
lean_object* v___x_162_; 
lean_inc_ref(v_body_157_);
v___x_162_ = l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go(v_body_157_, v___y_151_, v___y_152_, v___y_153_, v___y_154_);
if (lean_obj_tag(v___x_162_) == 0)
{
lean_object* v_a_163_; lean_object* v___x_165_; uint8_t v_isShared_166_; uint8_t v_isSharedCheck_253_; 
v_a_163_ = lean_ctor_get(v___x_162_, 0);
v_isSharedCheck_253_ = !lean_is_exclusive(v___x_162_);
if (v_isSharedCheck_253_ == 0)
{
v___x_165_ = v___x_162_;
v_isShared_166_ = v_isSharedCheck_253_;
goto v_resetjp_164_;
}
else
{
lean_inc(v_a_163_);
lean_dec(v___x_162_);
v___x_165_ = lean_box(0);
v_isShared_166_ = v_isSharedCheck_253_;
goto v_resetjp_164_;
}
v_resetjp_164_:
{
if (lean_obj_tag(v_a_163_) == 1)
{
lean_object* v_val_167_; lean_object* v___x_169_; uint8_t v_isShared_170_; uint8_t v_isSharedCheck_248_; 
v_val_167_ = lean_ctor_get(v_a_163_, 0);
v_isSharedCheck_248_ = !lean_is_exclusive(v_a_163_);
if (v_isSharedCheck_248_ == 0)
{
v___x_169_ = v_a_163_;
v_isShared_170_ = v_isSharedCheck_248_;
goto v_resetjp_168_;
}
else
{
lean_inc(v_val_167_);
lean_dec(v_a_163_);
v___x_169_ = lean_box(0);
v_isShared_170_ = v_isSharedCheck_248_;
goto v_resetjp_168_;
}
v_resetjp_168_:
{
lean_object* v_snd_171_; lean_object* v_snd_172_; lean_object* v_fst_173_; lean_object* v___x_175_; uint8_t v_isShared_176_; uint8_t v_isSharedCheck_246_; 
v_snd_171_ = lean_ctor_get(v_val_167_, 1);
lean_inc(v_snd_171_);
v_snd_172_ = lean_ctor_get(v_snd_171_, 1);
lean_inc(v_snd_172_);
v_fst_173_ = lean_ctor_get(v_val_167_, 0);
v_isSharedCheck_246_ = !lean_is_exclusive(v_val_167_);
if (v_isSharedCheck_246_ == 0)
{
lean_object* v_unused_247_; 
v_unused_247_ = lean_ctor_get(v_val_167_, 1);
lean_dec(v_unused_247_);
v___x_175_ = v_val_167_;
v_isShared_176_ = v_isSharedCheck_246_;
goto v_resetjp_174_;
}
else
{
lean_inc(v_fst_173_);
lean_dec(v_val_167_);
v___x_175_ = lean_box(0);
v_isShared_176_ = v_isSharedCheck_246_;
goto v_resetjp_174_;
}
v_resetjp_174_:
{
lean_object* v_fst_177_; lean_object* v___x_179_; uint8_t v_isShared_180_; uint8_t v_isSharedCheck_244_; 
v_fst_177_ = lean_ctor_get(v_snd_171_, 0);
v_isSharedCheck_244_ = !lean_is_exclusive(v_snd_171_);
if (v_isSharedCheck_244_ == 0)
{
lean_object* v_unused_245_; 
v_unused_245_ = lean_ctor_get(v_snd_171_, 1);
lean_dec(v_unused_245_);
v___x_179_ = v_snd_171_;
v_isShared_180_ = v_isSharedCheck_244_;
goto v_resetjp_178_;
}
else
{
lean_inc(v_fst_177_);
lean_dec(v_snd_171_);
v___x_179_ = lean_box(0);
v_isShared_180_ = v_isSharedCheck_244_;
goto v_resetjp_178_;
}
v_resetjp_178_:
{
lean_object* v_fst_181_; lean_object* v_snd_182_; lean_object* v___x_184_; uint8_t v_isShared_185_; uint8_t v_isSharedCheck_243_; 
v_fst_181_ = lean_ctor_get(v_snd_172_, 0);
v_snd_182_ = lean_ctor_get(v_snd_172_, 1);
v_isSharedCheck_243_ = !lean_is_exclusive(v_snd_172_);
if (v_isSharedCheck_243_ == 0)
{
v___x_184_ = v_snd_172_;
v_isShared_185_ = v_isSharedCheck_243_;
goto v_resetjp_183_;
}
else
{
lean_inc(v_snd_182_);
lean_inc(v_fst_181_);
lean_dec(v_snd_172_);
v___x_184_ = lean_box(0);
v_isShared_185_ = v_isSharedCheck_243_;
goto v_resetjp_183_;
}
v_resetjp_183_:
{
lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v___x_194_; 
lean_inc_n(v_fst_173_, 2);
lean_inc_ref_n(v_binderType_156_, 5);
lean_inc_n(v_binderName_155_, 4);
v___x_186_ = l_Lean_mkForall(v_binderName_155_, v_binderInfo_158_, v_binderType_156_, v_fst_173_);
lean_inc_n(v_fst_177_, 2);
v___x_187_ = l_Lean_mkForall(v_binderName_155_, v_binderInfo_158_, v_binderType_156_, v_fst_177_);
v___x_188_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___closed__3));
v___x_189_ = lean_box(0);
lean_inc(v_a_160_);
v___x_190_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_190_, 0, v_a_160_);
lean_ctor_set(v___x_190_, 1, v___x_189_);
v___x_191_ = l_Lean_mkConst(v___x_188_, v___x_190_);
v___x_192_ = l_Lean_mkLambda(v_binderName_155_, v_binderInfo_158_, v_binderType_156_, v_fst_173_);
v___x_193_ = l_Lean_mkLambda(v_binderName_155_, v_binderInfo_158_, v_binderType_156_, v_fst_177_);
v___x_194_ = l_Lean_mkApp3(v___x_191_, v_binderType_156_, v___x_192_, v___x_193_);
if (lean_obj_tag(v_fst_181_) == 1)
{
lean_object* v_val_195_; lean_object* v___x_197_; uint8_t v_isShared_198_; uint8_t v_isSharedCheck_226_; 
v_val_195_ = lean_ctor_get(v_fst_181_, 0);
v_isSharedCheck_226_ = !lean_is_exclusive(v_fst_181_);
if (v_isSharedCheck_226_ == 0)
{
v___x_197_ = v_fst_181_;
v_isShared_198_ = v_isSharedCheck_226_;
goto v_resetjp_196_;
}
else
{
lean_inc(v_val_195_);
lean_dec(v_fst_181_);
v___x_197_ = lean_box(0);
v_isShared_198_ = v_isSharedCheck_226_;
goto v_resetjp_196_;
}
v_resetjp_196_:
{
lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___x_206_; lean_object* v___x_207_; lean_object* v___x_209_; 
v___x_199_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___closed__1));
v___x_200_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___closed__3, &l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___closed__3);
v___x_201_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_201_, 0, v_a_160_);
lean_ctor_set(v___x_201_, 1, v___x_200_);
v___x_202_ = l_Lean_mkConst(v___x_199_, v___x_201_);
v___x_203_ = l_Lean_mkAnd(v_fst_173_, v_fst_177_);
lean_inc_ref(v___x_203_);
lean_inc_ref(v_body_157_);
lean_inc_ref_n(v_binderType_156_, 2);
v___x_204_ = l_Lean_mkApp4(v___x_202_, v_binderType_156_, v_body_157_, v___x_203_, v_val_195_);
lean_inc(v_binderName_155_);
v___x_205_ = l_Lean_mkForall(v_binderName_155_, v_binderInfo_158_, v_binderType_156_, v___x_203_);
lean_inc_ref(v___x_187_);
lean_inc_ref(v___x_186_);
v___x_206_ = l_Lean_mkAnd(v___x_186_, v___x_187_);
v___x_207_ = l_Lean_Meta_mkEqTransCoreProp(v_t_144_, v___x_205_, v___x_206_, v___x_204_, v___x_194_);
if (v_isShared_198_ == 0)
{
lean_ctor_set(v___x_197_, 0, v___x_207_);
v___x_209_ = v___x_197_;
goto v_reusejp_208_;
}
else
{
lean_object* v_reuseFailAlloc_225_; 
v_reuseFailAlloc_225_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_225_, 0, v___x_207_);
v___x_209_ = v_reuseFailAlloc_225_;
goto v_reusejp_208_;
}
v_reusejp_208_:
{
lean_object* v___x_211_; 
if (v_isShared_185_ == 0)
{
lean_ctor_set(v___x_184_, 0, v___x_209_);
v___x_211_ = v___x_184_;
goto v_reusejp_210_;
}
else
{
lean_object* v_reuseFailAlloc_224_; 
v_reuseFailAlloc_224_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_224_, 0, v___x_209_);
lean_ctor_set(v_reuseFailAlloc_224_, 1, v_snd_182_);
v___x_211_ = v_reuseFailAlloc_224_;
goto v_reusejp_210_;
}
v_reusejp_210_:
{
lean_object* v___x_213_; 
if (v_isShared_180_ == 0)
{
lean_ctor_set(v___x_179_, 1, v___x_211_);
lean_ctor_set(v___x_179_, 0, v___x_187_);
v___x_213_ = v___x_179_;
goto v_reusejp_212_;
}
else
{
lean_object* v_reuseFailAlloc_223_; 
v_reuseFailAlloc_223_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_223_, 0, v___x_187_);
lean_ctor_set(v_reuseFailAlloc_223_, 1, v___x_211_);
v___x_213_ = v_reuseFailAlloc_223_;
goto v_reusejp_212_;
}
v_reusejp_212_:
{
lean_object* v___x_215_; 
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 1, v___x_213_);
lean_ctor_set(v___x_175_, 0, v___x_186_);
v___x_215_ = v___x_175_;
goto v_reusejp_214_;
}
else
{
lean_object* v_reuseFailAlloc_222_; 
v_reuseFailAlloc_222_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_222_, 0, v___x_186_);
lean_ctor_set(v_reuseFailAlloc_222_, 1, v___x_213_);
v___x_215_ = v_reuseFailAlloc_222_;
goto v_reusejp_214_;
}
v_reusejp_214_:
{
lean_object* v___x_217_; 
if (v_isShared_170_ == 0)
{
lean_ctor_set(v___x_169_, 0, v___x_215_);
v___x_217_ = v___x_169_;
goto v_reusejp_216_;
}
else
{
lean_object* v_reuseFailAlloc_221_; 
v_reuseFailAlloc_221_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_221_, 0, v___x_215_);
v___x_217_ = v_reuseFailAlloc_221_;
goto v_reusejp_216_;
}
v_reusejp_216_:
{
lean_object* v___x_219_; 
if (v_isShared_166_ == 0)
{
lean_ctor_set(v___x_165_, 0, v___x_217_);
v___x_219_ = v___x_165_;
goto v_reusejp_218_;
}
else
{
lean_object* v_reuseFailAlloc_220_; 
v_reuseFailAlloc_220_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_220_, 0, v___x_217_);
v___x_219_ = v_reuseFailAlloc_220_;
goto v_reusejp_218_;
}
v_reusejp_218_:
{
return v___x_219_;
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
lean_object* v___x_228_; 
lean_dec(v_fst_181_);
lean_dec(v_fst_177_);
lean_dec(v_fst_173_);
lean_dec(v_a_160_);
lean_dec_ref_known(v_t_144_, 3);
if (v_isShared_170_ == 0)
{
lean_ctor_set(v___x_169_, 0, v___x_194_);
v___x_228_ = v___x_169_;
goto v_reusejp_227_;
}
else
{
lean_object* v_reuseFailAlloc_242_; 
v_reuseFailAlloc_242_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_242_, 0, v___x_194_);
v___x_228_ = v_reuseFailAlloc_242_;
goto v_reusejp_227_;
}
v_reusejp_227_:
{
lean_object* v___x_230_; 
if (v_isShared_185_ == 0)
{
lean_ctor_set(v___x_184_, 0, v___x_228_);
v___x_230_ = v___x_184_;
goto v_reusejp_229_;
}
else
{
lean_object* v_reuseFailAlloc_241_; 
v_reuseFailAlloc_241_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_241_, 0, v___x_228_);
lean_ctor_set(v_reuseFailAlloc_241_, 1, v_snd_182_);
v___x_230_ = v_reuseFailAlloc_241_;
goto v_reusejp_229_;
}
v_reusejp_229_:
{
lean_object* v___x_232_; 
if (v_isShared_180_ == 0)
{
lean_ctor_set(v___x_179_, 1, v___x_230_);
lean_ctor_set(v___x_179_, 0, v___x_187_);
v___x_232_ = v___x_179_;
goto v_reusejp_231_;
}
else
{
lean_object* v_reuseFailAlloc_240_; 
v_reuseFailAlloc_240_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_240_, 0, v___x_187_);
lean_ctor_set(v_reuseFailAlloc_240_, 1, v___x_230_);
v___x_232_ = v_reuseFailAlloc_240_;
goto v_reusejp_231_;
}
v_reusejp_231_:
{
lean_object* v___x_234_; 
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 1, v___x_232_);
lean_ctor_set(v___x_175_, 0, v___x_186_);
v___x_234_ = v___x_175_;
goto v_reusejp_233_;
}
else
{
lean_object* v_reuseFailAlloc_239_; 
v_reuseFailAlloc_239_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_239_, 0, v___x_186_);
lean_ctor_set(v_reuseFailAlloc_239_, 1, v___x_232_);
v___x_234_ = v_reuseFailAlloc_239_;
goto v_reusejp_233_;
}
v_reusejp_233_:
{
lean_object* v___x_235_; lean_object* v___x_237_; 
v___x_235_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_235_, 0, v___x_234_);
if (v_isShared_166_ == 0)
{
lean_ctor_set(v___x_165_, 0, v___x_235_);
v___x_237_ = v___x_165_;
goto v_reusejp_236_;
}
else
{
lean_object* v_reuseFailAlloc_238_; 
v_reuseFailAlloc_238_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_238_, 0, v___x_235_);
v___x_237_ = v_reuseFailAlloc_238_;
goto v_reusejp_236_;
}
v_reusejp_236_:
{
return v___x_237_;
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
lean_object* v___x_249_; lean_object* v___x_251_; 
lean_dec(v_a_163_);
lean_dec(v_a_160_);
lean_dec_ref_known(v_t_144_, 3);
v___x_249_ = lean_box(0);
if (v_isShared_166_ == 0)
{
lean_ctor_set(v___x_165_, 0, v___x_249_);
v___x_251_ = v___x_165_;
goto v_reusejp_250_;
}
else
{
lean_object* v_reuseFailAlloc_252_; 
v_reuseFailAlloc_252_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_252_, 0, v___x_249_);
v___x_251_ = v_reuseFailAlloc_252_;
goto v_reusejp_250_;
}
v_reusejp_250_:
{
return v___x_251_;
}
}
}
}
else
{
lean_dec(v_a_160_);
lean_dec_ref_known(v_t_144_, 3);
return v___x_162_;
}
}
else
{
lean_object* v___x_254_; lean_object* v___f_255_; uint8_t v___x_256_; lean_object* v___x_257_; 
lean_inc_ref(v_body_157_);
lean_inc_ref_n(v_binderType_156_, 2);
lean_inc(v_binderName_155_);
v___x_254_ = lean_box(v___x_161_);
v___f_255_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___boxed), 11, 5);
lean_closure_set(v___f_255_, 0, v_body_157_);
lean_closure_set(v___f_255_, 1, v___x_254_);
lean_closure_set(v___f_255_, 2, v_a_160_);
lean_closure_set(v___f_255_, 3, v_binderType_156_);
lean_closure_set(v___f_255_, 4, v_t_144_);
v___x_256_ = 0;
v___x_257_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go_spec__0___redArg(v_binderName_155_, v_binderInfo_158_, v_binderType_156_, v___f_255_, v___x_256_, v___y_151_, v___y_152_, v___y_153_, v___y_154_);
return v___x_257_;
}
}
else
{
lean_object* v_a_258_; lean_object* v___x_260_; uint8_t v_isShared_261_; uint8_t v_isSharedCheck_265_; 
lean_dec_ref_known(v_t_144_, 3);
v_a_258_ = lean_ctor_get(v___x_159_, 0);
v_isSharedCheck_265_ = !lean_is_exclusive(v___x_159_);
if (v_isSharedCheck_265_ == 0)
{
v___x_260_ = v___x_159_;
v_isShared_261_ = v_isSharedCheck_265_;
goto v_resetjp_259_;
}
else
{
lean_inc(v_a_258_);
lean_dec(v___x_159_);
v___x_260_ = lean_box(0);
v_isShared_261_ = v_isSharedCheck_265_;
goto v_resetjp_259_;
}
v_resetjp_259_:
{
lean_object* v___x_263_; 
if (v_isShared_261_ == 0)
{
v___x_263_ = v___x_260_;
goto v_reusejp_262_;
}
else
{
lean_object* v_reuseFailAlloc_264_; 
v_reuseFailAlloc_264_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_264_, 0, v_a_258_);
v___x_263_ = v_reuseFailAlloc_264_;
goto v_reusejp_262_;
}
v_reusejp_262_:
{
return v___x_263_;
}
}
}
}
else
{
lean_object* v___x_266_; lean_object* v___x_267_; 
lean_dec_ref(v_t_144_);
v___x_266_ = lean_box(0);
v___x_267_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_267_, 0, v___x_266_);
return v___x_267_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0(lean_object* v_body_298_, uint8_t v___x_299_, lean_object* v_a_300_, lean_object* v_binderType_301_, lean_object* v_t_302_, lean_object* v_x_303_, lean_object* v___y_304_, lean_object* v___y_305_, lean_object* v___y_306_, lean_object* v___y_307_){
_start:
{
lean_object* v___x_309_; lean_object* v___x_310_; 
v___x_309_ = lean_expr_instantiate1(v_body_298_, v_x_303_);
lean_inc_ref(v___x_309_);
v___x_310_ = l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go(v___x_309_, v___y_304_, v___y_305_, v___y_306_, v___y_307_);
if (lean_obj_tag(v___x_310_) == 0)
{
lean_object* v_a_311_; lean_object* v___x_313_; uint8_t v_isShared_314_; uint8_t v_isSharedCheck_491_; 
v_a_311_ = lean_ctor_get(v___x_310_, 0);
v_isSharedCheck_491_ = !lean_is_exclusive(v___x_310_);
if (v_isSharedCheck_491_ == 0)
{
v___x_313_ = v___x_310_;
v_isShared_314_ = v_isSharedCheck_491_;
goto v_resetjp_312_;
}
else
{
lean_inc(v_a_311_);
lean_dec(v___x_310_);
v___x_313_ = lean_box(0);
v_isShared_314_ = v_isSharedCheck_491_;
goto v_resetjp_312_;
}
v_resetjp_312_:
{
if (lean_obj_tag(v_a_311_) == 1)
{
lean_object* v_val_315_; lean_object* v___x_317_; uint8_t v_isShared_318_; uint8_t v_isSharedCheck_486_; 
lean_del_object(v___x_313_);
v_val_315_ = lean_ctor_get(v_a_311_, 0);
v_isSharedCheck_486_ = !lean_is_exclusive(v_a_311_);
if (v_isSharedCheck_486_ == 0)
{
v___x_317_ = v_a_311_;
v_isShared_318_ = v_isSharedCheck_486_;
goto v_resetjp_316_;
}
else
{
lean_inc(v_val_315_);
lean_dec(v_a_311_);
v___x_317_ = lean_box(0);
v_isShared_318_ = v_isSharedCheck_486_;
goto v_resetjp_316_;
}
v_resetjp_316_:
{
lean_object* v_snd_319_; lean_object* v_snd_320_; lean_object* v_fst_321_; lean_object* v___x_323_; uint8_t v_isShared_324_; uint8_t v_isSharedCheck_484_; 
v_snd_319_ = lean_ctor_get(v_val_315_, 1);
lean_inc(v_snd_319_);
v_snd_320_ = lean_ctor_get(v_snd_319_, 1);
lean_inc(v_snd_320_);
v_fst_321_ = lean_ctor_get(v_val_315_, 0);
v_isSharedCheck_484_ = !lean_is_exclusive(v_val_315_);
if (v_isSharedCheck_484_ == 0)
{
lean_object* v_unused_485_; 
v_unused_485_ = lean_ctor_get(v_val_315_, 1);
lean_dec(v_unused_485_);
v___x_323_ = v_val_315_;
v_isShared_324_ = v_isSharedCheck_484_;
goto v_resetjp_322_;
}
else
{
lean_inc(v_fst_321_);
lean_dec(v_val_315_);
v___x_323_ = lean_box(0);
v_isShared_324_ = v_isSharedCheck_484_;
goto v_resetjp_322_;
}
v_resetjp_322_:
{
lean_object* v_fst_325_; lean_object* v___x_327_; uint8_t v_isShared_328_; uint8_t v_isSharedCheck_482_; 
v_fst_325_ = lean_ctor_get(v_snd_319_, 0);
v_isSharedCheck_482_ = !lean_is_exclusive(v_snd_319_);
if (v_isSharedCheck_482_ == 0)
{
lean_object* v_unused_483_; 
v_unused_483_ = lean_ctor_get(v_snd_319_, 1);
lean_dec(v_unused_483_);
v___x_327_ = v_snd_319_;
v_isShared_328_ = v_isSharedCheck_482_;
goto v_resetjp_326_;
}
else
{
lean_inc(v_fst_325_);
lean_dec(v_snd_319_);
v___x_327_ = lean_box(0);
v_isShared_328_ = v_isSharedCheck_482_;
goto v_resetjp_326_;
}
v_resetjp_326_:
{
lean_object* v_fst_329_; lean_object* v___x_331_; uint8_t v_isShared_332_; uint8_t v_isSharedCheck_480_; 
v_fst_329_ = lean_ctor_get(v_snd_320_, 0);
v_isSharedCheck_480_ = !lean_is_exclusive(v_snd_320_);
if (v_isSharedCheck_480_ == 0)
{
lean_object* v_unused_481_; 
v_unused_481_ = lean_ctor_get(v_snd_320_, 1);
lean_dec(v_unused_481_);
v___x_331_ = v_snd_320_;
v_isShared_332_ = v_isSharedCheck_480_;
goto v_resetjp_330_;
}
else
{
lean_inc(v_fst_329_);
lean_dec(v_snd_320_);
v___x_331_ = lean_box(0);
v_isShared_332_ = v_isSharedCheck_480_;
goto v_resetjp_330_;
}
v_resetjp_330_:
{
lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v___x_335_; uint8_t v___x_336_; uint8_t v___x_337_; lean_object* v___x_338_; 
v___x_333_ = lean_unsigned_to_nat(1u);
v___x_334_ = lean_mk_empty_array_with_capacity(v___x_333_);
v___x_335_ = lean_array_push(v___x_334_, v_x_303_);
v___x_336_ = 0;
v___x_337_ = 1;
lean_inc(v_fst_321_);
v___x_338_ = l_Lean_Meta_mkForallFVars(v___x_335_, v_fst_321_, v___x_336_, v___x_299_, v___x_299_, v___x_337_, v___y_304_, v___y_305_, v___y_306_, v___y_307_);
if (lean_obj_tag(v___x_338_) == 0)
{
lean_object* v_a_339_; lean_object* v___x_340_; 
v_a_339_ = lean_ctor_get(v___x_338_, 0);
lean_inc(v_a_339_);
lean_dec_ref_known(v___x_338_, 1);
lean_inc(v_fst_325_);
v___x_340_ = l_Lean_Meta_mkForallFVars(v___x_335_, v_fst_325_, v___x_336_, v___x_299_, v___x_299_, v___x_337_, v___y_304_, v___y_305_, v___y_306_, v___y_307_);
if (lean_obj_tag(v___x_340_) == 0)
{
lean_object* v_a_341_; lean_object* v___x_342_; 
v_a_341_ = lean_ctor_get(v___x_340_, 0);
lean_inc(v_a_341_);
lean_dec_ref_known(v___x_340_, 1);
lean_inc(v_fst_321_);
v___x_342_ = l_Lean_Meta_mkLambdaFVars(v___x_335_, v_fst_321_, v___x_336_, v___x_299_, v___x_336_, v___x_299_, v___x_337_, v___y_304_, v___y_305_, v___y_306_, v___y_307_);
if (lean_obj_tag(v___x_342_) == 0)
{
lean_object* v_a_343_; lean_object* v___x_344_; 
v_a_343_ = lean_ctor_get(v___x_342_, 0);
lean_inc(v_a_343_);
lean_dec_ref_known(v___x_342_, 1);
lean_inc(v_fst_325_);
v___x_344_ = l_Lean_Meta_mkLambdaFVars(v___x_335_, v_fst_325_, v___x_336_, v___x_299_, v___x_336_, v___x_299_, v___x_337_, v___y_304_, v___y_305_, v___y_306_, v___y_307_);
if (lean_obj_tag(v___x_344_) == 0)
{
lean_object* v_a_345_; lean_object* v___x_347_; uint8_t v_isShared_348_; uint8_t v_isSharedCheck_447_; 
v_a_345_ = lean_ctor_get(v___x_344_, 0);
v_isSharedCheck_447_ = !lean_is_exclusive(v___x_344_);
if (v_isSharedCheck_447_ == 0)
{
v___x_347_ = v___x_344_;
v_isShared_348_ = v_isSharedCheck_447_;
goto v_resetjp_346_;
}
else
{
lean_inc(v_a_345_);
lean_dec(v___x_344_);
v___x_347_ = lean_box(0);
v_isShared_348_ = v_isSharedCheck_447_;
goto v_resetjp_346_;
}
v_resetjp_346_:
{
lean_object* v___x_349_; lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v___x_353_; 
v___x_349_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___closed__3));
v___x_350_ = lean_box(0);
lean_inc(v_a_300_);
v___x_351_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_351_, 0, v_a_300_);
lean_ctor_set(v___x_351_, 1, v___x_350_);
v___x_352_ = l_Lean_mkConst(v___x_349_, v___x_351_);
lean_inc_ref(v_binderType_301_);
v___x_353_ = l_Lean_mkApp3(v___x_352_, v_binderType_301_, v_a_343_, v_a_345_);
if (lean_obj_tag(v_fst_329_) == 1)
{
lean_object* v_val_354_; lean_object* v___x_356_; uint8_t v_isShared_357_; uint8_t v_isSharedCheck_429_; 
lean_del_object(v___x_347_);
v_val_354_ = lean_ctor_get(v_fst_329_, 0);
v_isSharedCheck_429_ = !lean_is_exclusive(v_fst_329_);
if (v_isSharedCheck_429_ == 0)
{
v___x_356_ = v_fst_329_;
v_isShared_357_ = v_isSharedCheck_429_;
goto v_resetjp_355_;
}
else
{
lean_inc(v_val_354_);
lean_dec(v_fst_329_);
v___x_356_ = lean_box(0);
v_isShared_357_ = v_isSharedCheck_429_;
goto v_resetjp_355_;
}
v_resetjp_355_:
{
lean_object* v___x_358_; 
v___x_358_ = l_Lean_Meta_mkLambdaFVars(v___x_335_, v___x_309_, v___x_336_, v___x_299_, v___x_336_, v___x_299_, v___x_337_, v___y_304_, v___y_305_, v___y_306_, v___y_307_);
if (lean_obj_tag(v___x_358_) == 0)
{
lean_object* v_a_359_; lean_object* v___x_360_; lean_object* v___x_361_; 
v_a_359_ = lean_ctor_get(v___x_358_, 0);
lean_inc(v_a_359_);
lean_dec_ref_known(v___x_358_, 1);
v___x_360_ = l_Lean_mkAnd(v_fst_321_, v_fst_325_);
lean_inc_ref(v___x_360_);
v___x_361_ = l_Lean_Meta_mkLambdaFVars(v___x_335_, v___x_360_, v___x_336_, v___x_299_, v___x_336_, v___x_299_, v___x_337_, v___y_304_, v___y_305_, v___y_306_, v___y_307_);
if (lean_obj_tag(v___x_361_) == 0)
{
lean_object* v_a_362_; lean_object* v___x_363_; 
v_a_362_ = lean_ctor_get(v___x_361_, 0);
lean_inc(v_a_362_);
lean_dec_ref_known(v___x_361_, 1);
v___x_363_ = l_Lean_Meta_mkLambdaFVars(v___x_335_, v_val_354_, v___x_336_, v___x_299_, v___x_336_, v___x_299_, v___x_337_, v___y_304_, v___y_305_, v___y_306_, v___y_307_);
if (lean_obj_tag(v___x_363_) == 0)
{
lean_object* v_a_364_; lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___x_370_; 
v_a_364_ = lean_ctor_get(v___x_363_, 0);
lean_inc(v_a_364_);
lean_dec_ref_known(v___x_363_, 1);
v___x_365_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___closed__5));
v___x_366_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___lam__0___closed__6));
v___x_367_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_367_, 0, v_a_300_);
lean_ctor_set(v___x_367_, 1, v___x_366_);
v___x_368_ = l_Lean_mkConst(v___x_365_, v___x_367_);
v___x_369_ = l_Lean_mkApp4(v___x_368_, v_binderType_301_, v_a_359_, v_a_362_, v_a_364_);
v___x_370_ = l_Lean_Meta_mkForallFVars(v___x_335_, v___x_360_, v___x_336_, v___x_299_, v___x_299_, v___x_337_, v___y_304_, v___y_305_, v___y_306_, v___y_307_);
lean_dec_ref(v___x_335_);
if (lean_obj_tag(v___x_370_) == 0)
{
lean_object* v_a_371_; lean_object* v___x_373_; uint8_t v_isShared_374_; uint8_t v_isSharedCheck_396_; 
v_a_371_ = lean_ctor_get(v___x_370_, 0);
v_isSharedCheck_396_ = !lean_is_exclusive(v___x_370_);
if (v_isSharedCheck_396_ == 0)
{
v___x_373_ = v___x_370_;
v_isShared_374_ = v_isSharedCheck_396_;
goto v_resetjp_372_;
}
else
{
lean_inc(v_a_371_);
lean_dec(v___x_370_);
v___x_373_ = lean_box(0);
v_isShared_374_ = v_isSharedCheck_396_;
goto v_resetjp_372_;
}
v_resetjp_372_:
{
lean_object* v___x_375_; lean_object* v___x_376_; lean_object* v___x_378_; 
lean_inc(v_a_341_);
lean_inc(v_a_339_);
v___x_375_ = l_Lean_mkAnd(v_a_339_, v_a_341_);
v___x_376_ = l_Lean_Meta_mkEqTransCoreProp(v_t_302_, v_a_371_, v___x_375_, v___x_369_, v___x_353_);
if (v_isShared_357_ == 0)
{
lean_ctor_set(v___x_356_, 0, v___x_376_);
v___x_378_ = v___x_356_;
goto v_reusejp_377_;
}
else
{
lean_object* v_reuseFailAlloc_395_; 
v_reuseFailAlloc_395_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_395_, 0, v___x_376_);
v___x_378_ = v_reuseFailAlloc_395_;
goto v_reusejp_377_;
}
v_reusejp_377_:
{
lean_object* v___x_379_; lean_object* v___x_381_; 
v___x_379_ = lean_box(v___x_299_);
if (v_isShared_332_ == 0)
{
lean_ctor_set(v___x_331_, 1, v___x_379_);
lean_ctor_set(v___x_331_, 0, v___x_378_);
v___x_381_ = v___x_331_;
goto v_reusejp_380_;
}
else
{
lean_object* v_reuseFailAlloc_394_; 
v_reuseFailAlloc_394_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_394_, 0, v___x_378_);
lean_ctor_set(v_reuseFailAlloc_394_, 1, v___x_379_);
v___x_381_ = v_reuseFailAlloc_394_;
goto v_reusejp_380_;
}
v_reusejp_380_:
{
lean_object* v___x_383_; 
if (v_isShared_328_ == 0)
{
lean_ctor_set(v___x_327_, 1, v___x_381_);
lean_ctor_set(v___x_327_, 0, v_a_341_);
v___x_383_ = v___x_327_;
goto v_reusejp_382_;
}
else
{
lean_object* v_reuseFailAlloc_393_; 
v_reuseFailAlloc_393_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_393_, 0, v_a_341_);
lean_ctor_set(v_reuseFailAlloc_393_, 1, v___x_381_);
v___x_383_ = v_reuseFailAlloc_393_;
goto v_reusejp_382_;
}
v_reusejp_382_:
{
lean_object* v___x_385_; 
if (v_isShared_324_ == 0)
{
lean_ctor_set(v___x_323_, 1, v___x_383_);
lean_ctor_set(v___x_323_, 0, v_a_339_);
v___x_385_ = v___x_323_;
goto v_reusejp_384_;
}
else
{
lean_object* v_reuseFailAlloc_392_; 
v_reuseFailAlloc_392_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_392_, 0, v_a_339_);
lean_ctor_set(v_reuseFailAlloc_392_, 1, v___x_383_);
v___x_385_ = v_reuseFailAlloc_392_;
goto v_reusejp_384_;
}
v_reusejp_384_:
{
lean_object* v___x_387_; 
if (v_isShared_318_ == 0)
{
lean_ctor_set(v___x_317_, 0, v___x_385_);
v___x_387_ = v___x_317_;
goto v_reusejp_386_;
}
else
{
lean_object* v_reuseFailAlloc_391_; 
v_reuseFailAlloc_391_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_391_, 0, v___x_385_);
v___x_387_ = v_reuseFailAlloc_391_;
goto v_reusejp_386_;
}
v_reusejp_386_:
{
lean_object* v___x_389_; 
if (v_isShared_374_ == 0)
{
lean_ctor_set(v___x_373_, 0, v___x_387_);
v___x_389_ = v___x_373_;
goto v_reusejp_388_;
}
else
{
lean_object* v_reuseFailAlloc_390_; 
v_reuseFailAlloc_390_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_390_, 0, v___x_387_);
v___x_389_ = v_reuseFailAlloc_390_;
goto v_reusejp_388_;
}
v_reusejp_388_:
{
return v___x_389_;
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
lean_object* v_a_397_; lean_object* v___x_399_; uint8_t v_isShared_400_; uint8_t v_isSharedCheck_404_; 
lean_dec_ref(v___x_369_);
lean_del_object(v___x_356_);
lean_dec_ref(v___x_353_);
lean_dec(v_a_341_);
lean_dec(v_a_339_);
lean_del_object(v___x_331_);
lean_del_object(v___x_327_);
lean_del_object(v___x_323_);
lean_del_object(v___x_317_);
lean_dec_ref(v_t_302_);
v_a_397_ = lean_ctor_get(v___x_370_, 0);
v_isSharedCheck_404_ = !lean_is_exclusive(v___x_370_);
if (v_isSharedCheck_404_ == 0)
{
v___x_399_ = v___x_370_;
v_isShared_400_ = v_isSharedCheck_404_;
goto v_resetjp_398_;
}
else
{
lean_inc(v_a_397_);
lean_dec(v___x_370_);
v___x_399_ = lean_box(0);
v_isShared_400_ = v_isSharedCheck_404_;
goto v_resetjp_398_;
}
v_resetjp_398_:
{
lean_object* v___x_402_; 
if (v_isShared_400_ == 0)
{
v___x_402_ = v___x_399_;
goto v_reusejp_401_;
}
else
{
lean_object* v_reuseFailAlloc_403_; 
v_reuseFailAlloc_403_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_403_, 0, v_a_397_);
v___x_402_ = v_reuseFailAlloc_403_;
goto v_reusejp_401_;
}
v_reusejp_401_:
{
return v___x_402_;
}
}
}
}
else
{
lean_object* v_a_405_; lean_object* v___x_407_; uint8_t v_isShared_408_; uint8_t v_isSharedCheck_412_; 
lean_dec(v_a_362_);
lean_dec_ref(v___x_360_);
lean_dec(v_a_359_);
lean_del_object(v___x_356_);
lean_dec_ref(v___x_353_);
lean_dec(v_a_341_);
lean_dec(v_a_339_);
lean_dec_ref(v___x_335_);
lean_del_object(v___x_331_);
lean_del_object(v___x_327_);
lean_del_object(v___x_323_);
lean_del_object(v___x_317_);
lean_dec_ref(v_t_302_);
lean_dec_ref(v_binderType_301_);
lean_dec(v_a_300_);
v_a_405_ = lean_ctor_get(v___x_363_, 0);
v_isSharedCheck_412_ = !lean_is_exclusive(v___x_363_);
if (v_isSharedCheck_412_ == 0)
{
v___x_407_ = v___x_363_;
v_isShared_408_ = v_isSharedCheck_412_;
goto v_resetjp_406_;
}
else
{
lean_inc(v_a_405_);
lean_dec(v___x_363_);
v___x_407_ = lean_box(0);
v_isShared_408_ = v_isSharedCheck_412_;
goto v_resetjp_406_;
}
v_resetjp_406_:
{
lean_object* v___x_410_; 
if (v_isShared_408_ == 0)
{
v___x_410_ = v___x_407_;
goto v_reusejp_409_;
}
else
{
lean_object* v_reuseFailAlloc_411_; 
v_reuseFailAlloc_411_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_411_, 0, v_a_405_);
v___x_410_ = v_reuseFailAlloc_411_;
goto v_reusejp_409_;
}
v_reusejp_409_:
{
return v___x_410_;
}
}
}
}
else
{
lean_object* v_a_413_; lean_object* v___x_415_; uint8_t v_isShared_416_; uint8_t v_isSharedCheck_420_; 
lean_dec_ref(v___x_360_);
lean_dec(v_a_359_);
lean_del_object(v___x_356_);
lean_dec(v_val_354_);
lean_dec_ref(v___x_353_);
lean_dec(v_a_341_);
lean_dec(v_a_339_);
lean_dec_ref(v___x_335_);
lean_del_object(v___x_331_);
lean_del_object(v___x_327_);
lean_del_object(v___x_323_);
lean_del_object(v___x_317_);
lean_dec_ref(v_t_302_);
lean_dec_ref(v_binderType_301_);
lean_dec(v_a_300_);
v_a_413_ = lean_ctor_get(v___x_361_, 0);
v_isSharedCheck_420_ = !lean_is_exclusive(v___x_361_);
if (v_isSharedCheck_420_ == 0)
{
v___x_415_ = v___x_361_;
v_isShared_416_ = v_isSharedCheck_420_;
goto v_resetjp_414_;
}
else
{
lean_inc(v_a_413_);
lean_dec(v___x_361_);
v___x_415_ = lean_box(0);
v_isShared_416_ = v_isSharedCheck_420_;
goto v_resetjp_414_;
}
v_resetjp_414_:
{
lean_object* v___x_418_; 
if (v_isShared_416_ == 0)
{
v___x_418_ = v___x_415_;
goto v_reusejp_417_;
}
else
{
lean_object* v_reuseFailAlloc_419_; 
v_reuseFailAlloc_419_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_419_, 0, v_a_413_);
v___x_418_ = v_reuseFailAlloc_419_;
goto v_reusejp_417_;
}
v_reusejp_417_:
{
return v___x_418_;
}
}
}
}
else
{
lean_object* v_a_421_; lean_object* v___x_423_; uint8_t v_isShared_424_; uint8_t v_isSharedCheck_428_; 
lean_del_object(v___x_356_);
lean_dec(v_val_354_);
lean_dec_ref(v___x_353_);
lean_dec(v_a_341_);
lean_dec(v_a_339_);
lean_dec_ref(v___x_335_);
lean_del_object(v___x_331_);
lean_del_object(v___x_327_);
lean_dec(v_fst_325_);
lean_del_object(v___x_323_);
lean_dec(v_fst_321_);
lean_del_object(v___x_317_);
lean_dec_ref(v_t_302_);
lean_dec_ref(v_binderType_301_);
lean_dec(v_a_300_);
v_a_421_ = lean_ctor_get(v___x_358_, 0);
v_isSharedCheck_428_ = !lean_is_exclusive(v___x_358_);
if (v_isSharedCheck_428_ == 0)
{
v___x_423_ = v___x_358_;
v_isShared_424_ = v_isSharedCheck_428_;
goto v_resetjp_422_;
}
else
{
lean_inc(v_a_421_);
lean_dec(v___x_358_);
v___x_423_ = lean_box(0);
v_isShared_424_ = v_isSharedCheck_428_;
goto v_resetjp_422_;
}
v_resetjp_422_:
{
lean_object* v___x_426_; 
if (v_isShared_424_ == 0)
{
v___x_426_ = v___x_423_;
goto v_reusejp_425_;
}
else
{
lean_object* v_reuseFailAlloc_427_; 
v_reuseFailAlloc_427_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_427_, 0, v_a_421_);
v___x_426_ = v_reuseFailAlloc_427_;
goto v_reusejp_425_;
}
v_reusejp_425_:
{
return v___x_426_;
}
}
}
}
}
else
{
lean_object* v___x_431_; 
lean_dec_ref(v___x_335_);
lean_dec(v_fst_329_);
lean_dec(v_fst_325_);
lean_dec(v_fst_321_);
lean_dec_ref(v___x_309_);
lean_dec_ref(v_t_302_);
lean_dec_ref(v_binderType_301_);
lean_dec(v_a_300_);
if (v_isShared_318_ == 0)
{
lean_ctor_set(v___x_317_, 0, v___x_353_);
v___x_431_ = v___x_317_;
goto v_reusejp_430_;
}
else
{
lean_object* v_reuseFailAlloc_446_; 
v_reuseFailAlloc_446_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_446_, 0, v___x_353_);
v___x_431_ = v_reuseFailAlloc_446_;
goto v_reusejp_430_;
}
v_reusejp_430_:
{
lean_object* v___x_432_; lean_object* v___x_434_; 
v___x_432_ = lean_box(v___x_299_);
if (v_isShared_332_ == 0)
{
lean_ctor_set(v___x_331_, 1, v___x_432_);
lean_ctor_set(v___x_331_, 0, v___x_431_);
v___x_434_ = v___x_331_;
goto v_reusejp_433_;
}
else
{
lean_object* v_reuseFailAlloc_445_; 
v_reuseFailAlloc_445_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_445_, 0, v___x_431_);
lean_ctor_set(v_reuseFailAlloc_445_, 1, v___x_432_);
v___x_434_ = v_reuseFailAlloc_445_;
goto v_reusejp_433_;
}
v_reusejp_433_:
{
lean_object* v___x_436_; 
if (v_isShared_328_ == 0)
{
lean_ctor_set(v___x_327_, 1, v___x_434_);
lean_ctor_set(v___x_327_, 0, v_a_341_);
v___x_436_ = v___x_327_;
goto v_reusejp_435_;
}
else
{
lean_object* v_reuseFailAlloc_444_; 
v_reuseFailAlloc_444_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_444_, 0, v_a_341_);
lean_ctor_set(v_reuseFailAlloc_444_, 1, v___x_434_);
v___x_436_ = v_reuseFailAlloc_444_;
goto v_reusejp_435_;
}
v_reusejp_435_:
{
lean_object* v___x_438_; 
if (v_isShared_324_ == 0)
{
lean_ctor_set(v___x_323_, 1, v___x_436_);
lean_ctor_set(v___x_323_, 0, v_a_339_);
v___x_438_ = v___x_323_;
goto v_reusejp_437_;
}
else
{
lean_object* v_reuseFailAlloc_443_; 
v_reuseFailAlloc_443_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_443_, 0, v_a_339_);
lean_ctor_set(v_reuseFailAlloc_443_, 1, v___x_436_);
v___x_438_ = v_reuseFailAlloc_443_;
goto v_reusejp_437_;
}
v_reusejp_437_:
{
lean_object* v___x_439_; lean_object* v___x_441_; 
v___x_439_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_439_, 0, v___x_438_);
if (v_isShared_348_ == 0)
{
lean_ctor_set(v___x_347_, 0, v___x_439_);
v___x_441_ = v___x_347_;
goto v_reusejp_440_;
}
else
{
lean_object* v_reuseFailAlloc_442_; 
v_reuseFailAlloc_442_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_442_, 0, v___x_439_);
v___x_441_ = v_reuseFailAlloc_442_;
goto v_reusejp_440_;
}
v_reusejp_440_:
{
return v___x_441_;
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
lean_object* v_a_448_; lean_object* v___x_450_; uint8_t v_isShared_451_; uint8_t v_isSharedCheck_455_; 
lean_dec(v_a_343_);
lean_dec(v_a_341_);
lean_dec(v_a_339_);
lean_dec_ref(v___x_335_);
lean_del_object(v___x_331_);
lean_dec(v_fst_329_);
lean_del_object(v___x_327_);
lean_dec(v_fst_325_);
lean_del_object(v___x_323_);
lean_dec(v_fst_321_);
lean_del_object(v___x_317_);
lean_dec_ref(v___x_309_);
lean_dec_ref(v_t_302_);
lean_dec_ref(v_binderType_301_);
lean_dec(v_a_300_);
v_a_448_ = lean_ctor_get(v___x_344_, 0);
v_isSharedCheck_455_ = !lean_is_exclusive(v___x_344_);
if (v_isSharedCheck_455_ == 0)
{
v___x_450_ = v___x_344_;
v_isShared_451_ = v_isSharedCheck_455_;
goto v_resetjp_449_;
}
else
{
lean_inc(v_a_448_);
lean_dec(v___x_344_);
v___x_450_ = lean_box(0);
v_isShared_451_ = v_isSharedCheck_455_;
goto v_resetjp_449_;
}
v_resetjp_449_:
{
lean_object* v___x_453_; 
if (v_isShared_451_ == 0)
{
v___x_453_ = v___x_450_;
goto v_reusejp_452_;
}
else
{
lean_object* v_reuseFailAlloc_454_; 
v_reuseFailAlloc_454_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_454_, 0, v_a_448_);
v___x_453_ = v_reuseFailAlloc_454_;
goto v_reusejp_452_;
}
v_reusejp_452_:
{
return v___x_453_;
}
}
}
}
else
{
lean_object* v_a_456_; lean_object* v___x_458_; uint8_t v_isShared_459_; uint8_t v_isSharedCheck_463_; 
lean_dec(v_a_341_);
lean_dec(v_a_339_);
lean_dec_ref(v___x_335_);
lean_del_object(v___x_331_);
lean_dec(v_fst_329_);
lean_del_object(v___x_327_);
lean_dec(v_fst_325_);
lean_del_object(v___x_323_);
lean_dec(v_fst_321_);
lean_del_object(v___x_317_);
lean_dec_ref(v___x_309_);
lean_dec_ref(v_t_302_);
lean_dec_ref(v_binderType_301_);
lean_dec(v_a_300_);
v_a_456_ = lean_ctor_get(v___x_342_, 0);
v_isSharedCheck_463_ = !lean_is_exclusive(v___x_342_);
if (v_isSharedCheck_463_ == 0)
{
v___x_458_ = v___x_342_;
v_isShared_459_ = v_isSharedCheck_463_;
goto v_resetjp_457_;
}
else
{
lean_inc(v_a_456_);
lean_dec(v___x_342_);
v___x_458_ = lean_box(0);
v_isShared_459_ = v_isSharedCheck_463_;
goto v_resetjp_457_;
}
v_resetjp_457_:
{
lean_object* v___x_461_; 
if (v_isShared_459_ == 0)
{
v___x_461_ = v___x_458_;
goto v_reusejp_460_;
}
else
{
lean_object* v_reuseFailAlloc_462_; 
v_reuseFailAlloc_462_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_462_, 0, v_a_456_);
v___x_461_ = v_reuseFailAlloc_462_;
goto v_reusejp_460_;
}
v_reusejp_460_:
{
return v___x_461_;
}
}
}
}
else
{
lean_object* v_a_464_; lean_object* v___x_466_; uint8_t v_isShared_467_; uint8_t v_isSharedCheck_471_; 
lean_dec(v_a_339_);
lean_dec_ref(v___x_335_);
lean_del_object(v___x_331_);
lean_dec(v_fst_329_);
lean_del_object(v___x_327_);
lean_dec(v_fst_325_);
lean_del_object(v___x_323_);
lean_dec(v_fst_321_);
lean_del_object(v___x_317_);
lean_dec_ref(v___x_309_);
lean_dec_ref(v_t_302_);
lean_dec_ref(v_binderType_301_);
lean_dec(v_a_300_);
v_a_464_ = lean_ctor_get(v___x_340_, 0);
v_isSharedCheck_471_ = !lean_is_exclusive(v___x_340_);
if (v_isSharedCheck_471_ == 0)
{
v___x_466_ = v___x_340_;
v_isShared_467_ = v_isSharedCheck_471_;
goto v_resetjp_465_;
}
else
{
lean_inc(v_a_464_);
lean_dec(v___x_340_);
v___x_466_ = lean_box(0);
v_isShared_467_ = v_isSharedCheck_471_;
goto v_resetjp_465_;
}
v_resetjp_465_:
{
lean_object* v___x_469_; 
if (v_isShared_467_ == 0)
{
v___x_469_ = v___x_466_;
goto v_reusejp_468_;
}
else
{
lean_object* v_reuseFailAlloc_470_; 
v_reuseFailAlloc_470_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_470_, 0, v_a_464_);
v___x_469_ = v_reuseFailAlloc_470_;
goto v_reusejp_468_;
}
v_reusejp_468_:
{
return v___x_469_;
}
}
}
}
else
{
lean_object* v_a_472_; lean_object* v___x_474_; uint8_t v_isShared_475_; uint8_t v_isSharedCheck_479_; 
lean_dec_ref(v___x_335_);
lean_del_object(v___x_331_);
lean_dec(v_fst_329_);
lean_del_object(v___x_327_);
lean_dec(v_fst_325_);
lean_del_object(v___x_323_);
lean_dec(v_fst_321_);
lean_del_object(v___x_317_);
lean_dec_ref(v___x_309_);
lean_dec_ref(v_t_302_);
lean_dec_ref(v_binderType_301_);
lean_dec(v_a_300_);
v_a_472_ = lean_ctor_get(v___x_338_, 0);
v_isSharedCheck_479_ = !lean_is_exclusive(v___x_338_);
if (v_isSharedCheck_479_ == 0)
{
v___x_474_ = v___x_338_;
v_isShared_475_ = v_isSharedCheck_479_;
goto v_resetjp_473_;
}
else
{
lean_inc(v_a_472_);
lean_dec(v___x_338_);
v___x_474_ = lean_box(0);
v_isShared_475_ = v_isSharedCheck_479_;
goto v_resetjp_473_;
}
v_resetjp_473_:
{
lean_object* v___x_477_; 
if (v_isShared_475_ == 0)
{
v___x_477_ = v___x_474_;
goto v_reusejp_476_;
}
else
{
lean_object* v_reuseFailAlloc_478_; 
v_reuseFailAlloc_478_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_478_, 0, v_a_472_);
v___x_477_ = v_reuseFailAlloc_478_;
goto v_reusejp_476_;
}
v_reusejp_476_:
{
return v___x_477_;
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
lean_object* v___x_487_; lean_object* v___x_489_; 
lean_dec(v_a_311_);
lean_dec_ref(v___x_309_);
lean_dec_ref(v_x_303_);
lean_dec_ref(v_t_302_);
lean_dec_ref(v_binderType_301_);
lean_dec(v_a_300_);
v___x_487_ = lean_box(0);
if (v_isShared_314_ == 0)
{
lean_ctor_set(v___x_313_, 0, v___x_487_);
v___x_489_ = v___x_313_;
goto v_reusejp_488_;
}
else
{
lean_object* v_reuseFailAlloc_490_; 
v_reuseFailAlloc_490_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_490_, 0, v___x_487_);
v___x_489_ = v_reuseFailAlloc_490_;
goto v_reusejp_488_;
}
v_reusejp_488_:
{
return v___x_489_;
}
}
}
}
else
{
lean_dec_ref(v___x_309_);
lean_dec_ref(v_x_303_);
lean_dec_ref(v_t_302_);
lean_dec_ref(v_binderType_301_);
lean_dec(v_a_300_);
return v___x_310_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go___boxed(lean_object* v_t_492_, lean_object* v_a_493_, lean_object* v_a_494_, lean_object* v_a_495_, lean_object* v_a_496_, lean_object* v_a_497_){
_start:
{
lean_object* v_res_498_; 
v_res_498_ = l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go(v_t_492_, v_a_493_, v_a_494_, v_a_495_, v_a_496_);
lean_dec(v_a_496_);
lean_dec_ref(v_a_495_);
lean_dec(v_a_494_);
lean_dec_ref(v_a_493_);
return v_res_498_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_forallImpAnd_x3f(lean_object* v_e_499_, lean_object* v_a_500_, lean_object* v_a_501_, lean_object* v_a_502_, lean_object* v_a_503_){
_start:
{
uint8_t v___x_508_; 
v___x_508_ = l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_isCandidate(v_e_499_);
if (v___x_508_ == 0)
{
lean_object* v___x_509_; lean_object* v___x_510_; 
lean_dec_ref(v_e_499_);
v___x_509_ = lean_box(0);
v___x_510_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_510_, 0, v___x_509_);
return v___x_510_;
}
else
{
lean_object* v___x_511_; 
v___x_511_ = l___private_Lean_Meta_Tactic_Grind_ForallAnd_0__Lean_Meta_Grind_forallImpAnd_x3f_go(v_e_499_, v_a_500_, v_a_501_, v_a_502_, v_a_503_);
if (lean_obj_tag(v___x_511_) == 0)
{
lean_object* v_a_512_; lean_object* v___x_514_; uint8_t v_isShared_515_; uint8_t v_isSharedCheck_555_; 
v_a_512_ = lean_ctor_get(v___x_511_, 0);
v_isSharedCheck_555_ = !lean_is_exclusive(v___x_511_);
if (v_isSharedCheck_555_ == 0)
{
v___x_514_ = v___x_511_;
v_isShared_515_ = v_isSharedCheck_555_;
goto v_resetjp_513_;
}
else
{
lean_inc(v_a_512_);
lean_dec(v___x_511_);
v___x_514_ = lean_box(0);
v_isShared_515_ = v_isSharedCheck_555_;
goto v_resetjp_513_;
}
v_resetjp_513_:
{
if (lean_obj_tag(v_a_512_) == 1)
{
lean_object* v_val_516_; lean_object* v_snd_517_; lean_object* v_snd_518_; lean_object* v_snd_519_; uint8_t v___x_520_; 
v_val_516_ = lean_ctor_get(v_a_512_, 0);
lean_inc(v_val_516_);
lean_dec_ref_known(v_a_512_, 1);
v_snd_517_ = lean_ctor_get(v_val_516_, 1);
lean_inc(v_snd_517_);
v_snd_518_ = lean_ctor_get(v_snd_517_, 1);
lean_inc(v_snd_518_);
v_snd_519_ = lean_ctor_get(v_snd_518_, 1);
v___x_520_ = lean_unbox(v_snd_519_);
if (v___x_520_ == 1)
{
lean_object* v_fst_521_; lean_object* v___x_523_; uint8_t v_isShared_524_; uint8_t v_isSharedCheck_553_; 
v_fst_521_ = lean_ctor_get(v_snd_518_, 0);
v_isSharedCheck_553_ = !lean_is_exclusive(v_snd_518_);
if (v_isSharedCheck_553_ == 0)
{
lean_object* v_unused_554_; 
v_unused_554_ = lean_ctor_get(v_snd_518_, 1);
lean_dec(v_unused_554_);
v___x_523_ = v_snd_518_;
v_isShared_524_ = v_isSharedCheck_553_;
goto v_resetjp_522_;
}
else
{
lean_inc(v_fst_521_);
lean_dec(v_snd_518_);
v___x_523_ = lean_box(0);
v_isShared_524_ = v_isSharedCheck_553_;
goto v_resetjp_522_;
}
v_resetjp_522_:
{
if (lean_obj_tag(v_fst_521_) == 1)
{
lean_object* v_fst_525_; lean_object* v_fst_526_; lean_object* v___x_528_; uint8_t v_isShared_529_; uint8_t v_isSharedCheck_547_; 
v_fst_525_ = lean_ctor_get(v_val_516_, 0);
lean_inc(v_fst_525_);
lean_dec(v_val_516_);
v_fst_526_ = lean_ctor_get(v_snd_517_, 0);
v_isSharedCheck_547_ = !lean_is_exclusive(v_snd_517_);
if (v_isSharedCheck_547_ == 0)
{
lean_object* v_unused_548_; 
v_unused_548_ = lean_ctor_get(v_snd_517_, 1);
lean_dec(v_unused_548_);
v___x_528_ = v_snd_517_;
v_isShared_529_ = v_isSharedCheck_547_;
goto v_resetjp_527_;
}
else
{
lean_inc(v_fst_526_);
lean_dec(v_snd_517_);
v___x_528_ = lean_box(0);
v_isShared_529_ = v_isSharedCheck_547_;
goto v_resetjp_527_;
}
v_resetjp_527_:
{
lean_object* v_val_530_; lean_object* v___x_532_; uint8_t v_isShared_533_; uint8_t v_isSharedCheck_546_; 
v_val_530_ = lean_ctor_get(v_fst_521_, 0);
v_isSharedCheck_546_ = !lean_is_exclusive(v_fst_521_);
if (v_isSharedCheck_546_ == 0)
{
v___x_532_ = v_fst_521_;
v_isShared_533_ = v_isSharedCheck_546_;
goto v_resetjp_531_;
}
else
{
lean_inc(v_val_530_);
lean_dec(v_fst_521_);
v___x_532_ = lean_box(0);
v_isShared_533_ = v_isSharedCheck_546_;
goto v_resetjp_531_;
}
v_resetjp_531_:
{
lean_object* v___x_535_; 
if (v_isShared_524_ == 0)
{
lean_ctor_set(v___x_523_, 1, v_val_530_);
lean_ctor_set(v___x_523_, 0, v_fst_526_);
v___x_535_ = v___x_523_;
goto v_reusejp_534_;
}
else
{
lean_object* v_reuseFailAlloc_545_; 
v_reuseFailAlloc_545_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_545_, 0, v_fst_526_);
lean_ctor_set(v_reuseFailAlloc_545_, 1, v_val_530_);
v___x_535_ = v_reuseFailAlloc_545_;
goto v_reusejp_534_;
}
v_reusejp_534_:
{
lean_object* v___x_537_; 
if (v_isShared_529_ == 0)
{
lean_ctor_set(v___x_528_, 1, v___x_535_);
lean_ctor_set(v___x_528_, 0, v_fst_525_);
v___x_537_ = v___x_528_;
goto v_reusejp_536_;
}
else
{
lean_object* v_reuseFailAlloc_544_; 
v_reuseFailAlloc_544_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_544_, 0, v_fst_525_);
lean_ctor_set(v_reuseFailAlloc_544_, 1, v___x_535_);
v___x_537_ = v_reuseFailAlloc_544_;
goto v_reusejp_536_;
}
v_reusejp_536_:
{
lean_object* v___x_539_; 
if (v_isShared_533_ == 0)
{
lean_ctor_set(v___x_532_, 0, v___x_537_);
v___x_539_ = v___x_532_;
goto v_reusejp_538_;
}
else
{
lean_object* v_reuseFailAlloc_543_; 
v_reuseFailAlloc_543_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_543_, 0, v___x_537_);
v___x_539_ = v_reuseFailAlloc_543_;
goto v_reusejp_538_;
}
v_reusejp_538_:
{
lean_object* v___x_541_; 
if (v_isShared_515_ == 0)
{
lean_ctor_set(v___x_514_, 0, v___x_539_);
v___x_541_ = v___x_514_;
goto v_reusejp_540_;
}
else
{
lean_object* v_reuseFailAlloc_542_; 
v_reuseFailAlloc_542_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_542_, 0, v___x_539_);
v___x_541_ = v_reuseFailAlloc_542_;
goto v_reusejp_540_;
}
v_reusejp_540_:
{
return v___x_541_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_549_; lean_object* v___x_551_; 
lean_del_object(v___x_523_);
lean_dec(v_fst_521_);
lean_dec(v_snd_517_);
lean_dec(v_val_516_);
v___x_549_ = lean_box(0);
if (v_isShared_515_ == 0)
{
lean_ctor_set(v___x_514_, 0, v___x_549_);
v___x_551_ = v___x_514_;
goto v_reusejp_550_;
}
else
{
lean_object* v_reuseFailAlloc_552_; 
v_reuseFailAlloc_552_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_552_, 0, v___x_549_);
v___x_551_ = v_reuseFailAlloc_552_;
goto v_reusejp_550_;
}
v_reusejp_550_:
{
return v___x_551_;
}
}
}
}
else
{
lean_dec(v_snd_518_);
lean_dec(v_snd_517_);
lean_dec(v_val_516_);
lean_del_object(v___x_514_);
goto v___jp_505_;
}
}
else
{
lean_del_object(v___x_514_);
lean_dec(v_a_512_);
goto v___jp_505_;
}
}
}
else
{
lean_object* v_a_556_; lean_object* v___x_558_; uint8_t v_isShared_559_; uint8_t v_isSharedCheck_563_; 
v_a_556_ = lean_ctor_get(v___x_511_, 0);
v_isSharedCheck_563_ = !lean_is_exclusive(v___x_511_);
if (v_isSharedCheck_563_ == 0)
{
v___x_558_ = v___x_511_;
v_isShared_559_ = v_isSharedCheck_563_;
goto v_resetjp_557_;
}
else
{
lean_inc(v_a_556_);
lean_dec(v___x_511_);
v___x_558_ = lean_box(0);
v_isShared_559_ = v_isSharedCheck_563_;
goto v_resetjp_557_;
}
v_resetjp_557_:
{
lean_object* v___x_561_; 
if (v_isShared_559_ == 0)
{
v___x_561_ = v___x_558_;
goto v_reusejp_560_;
}
else
{
lean_object* v_reuseFailAlloc_562_; 
v_reuseFailAlloc_562_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_562_, 0, v_a_556_);
v___x_561_ = v_reuseFailAlloc_562_;
goto v_reusejp_560_;
}
v_reusejp_560_:
{
return v___x_561_;
}
}
}
}
v___jp_505_:
{
lean_object* v___x_506_; lean_object* v___x_507_; 
v___x_506_ = lean_box(0);
v___x_507_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_507_, 0, v___x_506_);
return v___x_507_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_forallImpAnd_x3f___boxed(lean_object* v_e_564_, lean_object* v_a_565_, lean_object* v_a_566_, lean_object* v_a_567_, lean_object* v_a_568_, lean_object* v_a_569_){
_start:
{
lean_object* v_res_570_; 
v_res_570_ = l_Lean_Meta_Grind_forallImpAnd_x3f(v_e_564_, v_a_565_, v_a_566_, v_a_567_, v_a_568_);
lean_dec(v_a_568_);
lean_dec_ref(v_a_567_);
lean_dec(v_a_566_);
lean_dec_ref(v_a_565_);
return v_res_570_;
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
