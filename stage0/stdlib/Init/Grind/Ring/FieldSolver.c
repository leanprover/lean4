// Lean compiler output
// Module: Init.Grind.Ring.FieldSolver
// Imports: public import Init.Grind.Ring.CommSolver public import Init.Grind.Ordered.Field public import Init.Data.Nat.Gcd import Init.LawfulBEqTactics import Init.Data.Nat.Lemmas import Init.Omega import Init.Data.Nat.MinMax import Init.Data.Bool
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
lean_object* l_Lean_Grind_CommRing_Poly_maxDegreeOf(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_nat_pow(lean_object*, lean_object*);
lean_object* l_Lean_Grind_CommRing_Poly_mulConst(lean_object*, lean_object*);
lean_object* l_Lean_Grind_CommRing_Poly_cancelVar(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* l_Lean_Grind_CommRing_instReprPoly_repr(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_Grind_CommRing_Poly_addConst(lean_object*, lean_object*);
lean_object* l_Lean_Grind_CommRing_Mon_degreeOf(lean_object*, lean_object*);
lean_object* l_Lean_Grind_CommRing_Mon_cancelVar(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Grind_CommRing_Mon_mulPow(lean_object*, lean_object*);
lean_object* l_Lean_Grind_CommRing_Poly_insert(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Grind_CommRing_instInhabitedPoly_default;
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_RArray_getImpl___redArg(lean_object*, lean_object*);
lean_object* l_List_mapTR_loop___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Grind_CommRing_Poly_gcdCoeffs(lean_object*);
lean_object* lean_nat_gcd(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_Grind_CommRing_Poly_divConst(lean_object*, lean_object*);
uint8_t l_Lean_Grind_CommRing_instBEqPoly_beq(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* l_Lean_Grind_CommRing_Poly_denote___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_instBEqPolyQ_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instBEqPolyQ_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Grind_CommRing_instBEqPolyQ___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Grind_CommRing_instBEqPolyQ_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Grind_CommRing_instBEqPolyQ___closed__0 = (const lean_object*)&l_Lean_Grind_CommRing_instBEqPolyQ___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Grind_CommRing_instBEqPolyQ = (const lean_object*)&l_Lean_Grind_CommRing_instBEqPolyQ___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_FieldSolver_0__Lean_Grind_CommRing_instBEqPolyQ_beq_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_FieldSolver_0__Lean_Grind_CommRing_instBEqPolyQ_beq_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_FieldSolver_0__Lean_Grind_CommRing_instBEqPolyQ_beq_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Grind_CommRing_instReprPolyQ_repr_spec__0(lean_object*);
static const lean_string_object l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "{ "};
static const lean_object* l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__0 = (const lean_object*)&l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__0_value;
static const lean_string_object l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "num"};
static const lean_object* l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__1 = (const lean_object*)&l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__1_value)}};
static const lean_object* l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__2 = (const lean_object*)&l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__2_value)}};
static const lean_object* l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__3 = (const lean_object*)&l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__3_value;
static const lean_string_object l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__4 = (const lean_object*)&l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__4_value;
static const lean_ctor_object l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__4_value)}};
static const lean_object* l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__5 = (const lean_object*)&l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__5_value;
static const lean_ctor_object l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__3_value),((lean_object*)&l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__5_value)}};
static const lean_object* l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__6 = (const lean_object*)&l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__6_value;
static lean_once_cell_t l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__7;
static const lean_string_object l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__8 = (const lean_object*)&l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__8_value;
static const lean_ctor_object l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__8_value)}};
static const lean_object* l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__9 = (const lean_object*)&l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__9_value;
static const lean_string_object l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "den"};
static const lean_object* l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__10 = (const lean_object*)&l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__10_value;
static const lean_ctor_object l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__10_value)}};
static const lean_object* l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__11 = (const lean_object*)&l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__11_value;
static const lean_string_object l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " }"};
static const lean_object* l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__12 = (const lean_object*)&l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__12_value;
static lean_once_cell_t l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__13;
static lean_once_cell_t l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__14;
static const lean_ctor_object l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__0_value)}};
static const lean_object* l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__15 = (const lean_object*)&l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__15_value;
static const lean_ctor_object l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__12_value)}};
static const lean_object* l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__16 = (const lean_object*)&l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__16_value;
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instReprPolyQ_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instReprPolyQ_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Grind_CommRing_instReprPolyQ___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Grind_CommRing_instReprPolyQ_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Grind_CommRing_instReprPolyQ___closed__0 = (const lean_object*)&l_Lean_Grind_CommRing_instReprPolyQ___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Grind_CommRing_instReprPolyQ = (const lean_object*)&l_Lean_Grind_CommRing_instReprPolyQ___closed__0_value;
static lean_once_cell_t l_Lean_Grind_CommRing_instInhabitedPolyQ_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Grind_CommRing_instInhabitedPolyQ_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instInhabitedPolyQ_default;
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instInhabitedPolyQ;
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Grind_CommRing_InvVars_denoteVars_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Grind_CommRing_InvVars_denoteVars_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_InvVars_denoteVars___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_InvVars_denoteVars___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_InvVars_denoteVars(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_InvVars_denoteVars___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Grind_CommRing_InvVars_denoteVars_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Grind_CommRing_InvVars_denoteVars_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_InvVars_denoteInvs___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_InvVars_denoteInvs___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_InvVars_denoteInvs(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_cancelInv(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_cancelInv_go(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Grind_CommRing_Poly_cancelInv___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Grind_CommRing_Poly_cancelInv___closed__0;
static lean_once_cell_t l_Lean_Grind_CommRing_Poly_cancelInv___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Grind_CommRing_Poly_cancelInv___closed__1;
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_cancelInv(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Grind_CommRing_Poly_cancelInvs_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_cancelInvs(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PolyQ_denote___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PolyQ_denote___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PolyQ_denote(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PolyQ_denote___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_substInv(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_substInv___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PolyQ_substInv(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PolyQ_substInv___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PolyQ_reduce(lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Grind_CommRing_Poly_toPolyQ_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_toPolyQ(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_instBEqPolyQ_beq(lean_object* v_x_1_, lean_object* v_x_2_){
_start:
{
lean_object* v_num_3_; lean_object* v_den_4_; lean_object* v_num_5_; lean_object* v_den_6_; uint8_t v___x_7_; 
v_num_3_ = lean_ctor_get(v_x_1_, 0);
v_den_4_ = lean_ctor_get(v_x_1_, 1);
v_num_5_ = lean_ctor_get(v_x_2_, 0);
v_den_6_ = lean_ctor_get(v_x_2_, 1);
v___x_7_ = l_Lean_Grind_CommRing_instBEqPoly_beq(v_num_3_, v_num_5_);
if (v___x_7_ == 0)
{
return v___x_7_;
}
else
{
uint8_t v___x_8_; 
v___x_8_ = lean_nat_dec_eq(v_den_4_, v_den_6_);
return v___x_8_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instBEqPolyQ_beq___boxed(lean_object* v_x_9_, lean_object* v_x_10_){
_start:
{
uint8_t v_res_11_; lean_object* v_r_12_; 
v_res_11_ = l_Lean_Grind_CommRing_instBEqPolyQ_beq(v_x_9_, v_x_10_);
lean_dec_ref(v_x_10_);
lean_dec_ref(v_x_9_);
v_r_12_ = lean_box(v_res_11_);
return v_r_12_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_FieldSolver_0__Lean_Grind_CommRing_instBEqPolyQ_beq_match__1_splitter___redArg(lean_object* v_x_15_, lean_object* v_x_16_, lean_object* v_h__1_17_){
_start:
{
lean_object* v_num_18_; lean_object* v_den_19_; lean_object* v_num_20_; lean_object* v_den_21_; lean_object* v___x_22_; 
v_num_18_ = lean_ctor_get(v_x_15_, 0);
lean_inc_ref(v_num_18_);
v_den_19_ = lean_ctor_get(v_x_15_, 1);
lean_inc(v_den_19_);
lean_dec_ref(v_x_15_);
v_num_20_ = lean_ctor_get(v_x_16_, 0);
lean_inc_ref(v_num_20_);
v_den_21_ = lean_ctor_get(v_x_16_, 1);
lean_inc(v_den_21_);
lean_dec_ref(v_x_16_);
v___x_22_ = lean_apply_4(v_h__1_17_, v_num_18_, v_den_19_, v_num_20_, v_den_21_);
return v___x_22_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_FieldSolver_0__Lean_Grind_CommRing_instBEqPolyQ_beq_match__1_splitter(lean_object* v_motive_23_, lean_object* v_x_24_, lean_object* v_x_25_, lean_object* v_h__1_26_, lean_object* v_h__2_27_){
_start:
{
lean_object* v_num_28_; lean_object* v_den_29_; lean_object* v_num_30_; lean_object* v_den_31_; lean_object* v___x_32_; 
v_num_28_ = lean_ctor_get(v_x_24_, 0);
lean_inc_ref(v_num_28_);
v_den_29_ = lean_ctor_get(v_x_24_, 1);
lean_inc(v_den_29_);
lean_dec_ref(v_x_24_);
v_num_30_ = lean_ctor_get(v_x_25_, 0);
lean_inc_ref(v_num_30_);
v_den_31_ = lean_ctor_get(v_x_25_, 1);
lean_inc(v_den_31_);
lean_dec_ref(v_x_25_);
v___x_32_ = lean_apply_4(v_h__1_26_, v_num_28_, v_den_29_, v_num_30_, v_den_31_);
return v___x_32_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Grind_Ring_FieldSolver_0__Lean_Grind_CommRing_instBEqPolyQ_beq_match__1_splitter___boxed(lean_object* v_motive_33_, lean_object* v_x_34_, lean_object* v_x_35_, lean_object* v_h__1_36_, lean_object* v_h__2_37_){
_start:
{
lean_object* v_res_38_; 
v_res_38_ = l___private_Init_Grind_Ring_FieldSolver_0__Lean_Grind_CommRing_instBEqPolyQ_beq_match__1_splitter(v_motive_33_, v_x_34_, v_x_35_, v_h__1_36_, v_h__2_37_);
lean_dec(v_h__2_37_);
return v_res_38_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Grind_CommRing_instReprPolyQ_repr_spec__0(lean_object* v_a_39_){
_start:
{
lean_object* v___x_40_; 
v___x_40_ = lean_nat_to_int(v_a_39_);
return v___x_40_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_54_; lean_object* v___x_55_; 
v___x_54_ = lean_unsigned_to_nat(7u);
v___x_55_ = lean_nat_to_int(v___x_54_);
return v___x_55_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__13(void){
_start:
{
lean_object* v___x_63_; lean_object* v___x_64_; 
v___x_63_ = ((lean_object*)(l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__0));
v___x_64_ = lean_string_length(v___x_63_);
return v___x_64_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__14(void){
_start:
{
lean_object* v___x_65_; lean_object* v___x_66_; 
v___x_65_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__13, &l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__13_once, _init_l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__13);
v___x_66_ = lean_nat_to_int(v___x_65_);
return v___x_66_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg(lean_object* v_x_71_){
_start:
{
lean_object* v_num_72_; lean_object* v_den_73_; lean_object* v___x_75_; uint8_t v_isShared_76_; uint8_t v_isSharedCheck_107_; 
v_num_72_ = lean_ctor_get(v_x_71_, 0);
v_den_73_ = lean_ctor_get(v_x_71_, 1);
v_isSharedCheck_107_ = !lean_is_exclusive(v_x_71_);
if (v_isSharedCheck_107_ == 0)
{
v___x_75_ = v_x_71_;
v_isShared_76_ = v_isSharedCheck_107_;
goto v_resetjp_74_;
}
else
{
lean_inc(v_den_73_);
lean_inc(v_num_72_);
lean_dec(v_x_71_);
v___x_75_ = lean_box(0);
v_isShared_76_ = v_isSharedCheck_107_;
goto v_resetjp_74_;
}
v_resetjp_74_:
{
lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_83_; 
v___x_77_ = ((lean_object*)(l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__5));
v___x_78_ = ((lean_object*)(l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__6));
v___x_79_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__7, &l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__7_once, _init_l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__7);
v___x_80_ = lean_unsigned_to_nat(0u);
v___x_81_ = l_Lean_Grind_CommRing_instReprPoly_repr(v_num_72_, v___x_80_);
if (v_isShared_76_ == 0)
{
lean_ctor_set_tag(v___x_75_, 4);
lean_ctor_set(v___x_75_, 1, v___x_81_);
lean_ctor_set(v___x_75_, 0, v___x_79_);
v___x_83_ = v___x_75_;
goto v_reusejp_82_;
}
else
{
lean_object* v_reuseFailAlloc_106_; 
v_reuseFailAlloc_106_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_106_, 0, v___x_79_);
lean_ctor_set(v_reuseFailAlloc_106_, 1, v___x_81_);
v___x_83_ = v_reuseFailAlloc_106_;
goto v_reusejp_82_;
}
v_reusejp_82_:
{
uint8_t v___x_84_; lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; 
v___x_84_ = 0;
v___x_85_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_85_, 0, v___x_83_);
lean_ctor_set_uint8(v___x_85_, sizeof(void*)*1, v___x_84_);
v___x_86_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_86_, 0, v___x_78_);
lean_ctor_set(v___x_86_, 1, v___x_85_);
v___x_87_ = ((lean_object*)(l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__9));
v___x_88_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_88_, 0, v___x_86_);
lean_ctor_set(v___x_88_, 1, v___x_87_);
v___x_89_ = lean_box(1);
v___x_90_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_90_, 0, v___x_88_);
lean_ctor_set(v___x_90_, 1, v___x_89_);
v___x_91_ = ((lean_object*)(l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__11));
v___x_92_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_92_, 0, v___x_90_);
lean_ctor_set(v___x_92_, 1, v___x_91_);
v___x_93_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_93_, 0, v___x_92_);
lean_ctor_set(v___x_93_, 1, v___x_77_);
v___x_94_ = l_Nat_reprFast(v_den_73_);
lean_dec(v_den_73_);
v___x_95_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_95_, 0, v___x_94_);
v___x_96_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_96_, 0, v___x_79_);
lean_ctor_set(v___x_96_, 1, v___x_95_);
v___x_97_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_97_, 0, v___x_96_);
lean_ctor_set_uint8(v___x_97_, sizeof(void*)*1, v___x_84_);
v___x_98_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_98_, 0, v___x_93_);
lean_ctor_set(v___x_98_, 1, v___x_97_);
v___x_99_ = lean_obj_once(&l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__14, &l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__14_once, _init_l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__14);
v___x_100_ = ((lean_object*)(l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__15));
v___x_101_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_101_, 0, v___x_100_);
lean_ctor_set(v___x_101_, 1, v___x_98_);
v___x_102_ = ((lean_object*)(l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg___closed__16));
v___x_103_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_103_, 0, v___x_101_);
lean_ctor_set(v___x_103_, 1, v___x_102_);
v___x_104_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_104_, 0, v___x_99_);
lean_ctor_set(v___x_104_, 1, v___x_103_);
v___x_105_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_105_, 0, v___x_104_);
lean_ctor_set_uint8(v___x_105_, sizeof(void*)*1, v___x_84_);
return v___x_105_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instReprPolyQ_repr(lean_object* v_x_108_, lean_object* v_prec_109_){
_start:
{
lean_object* v___x_110_; 
v___x_110_ = l_Lean_Grind_CommRing_instReprPolyQ_repr___redArg(v_x_108_);
return v___x_110_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_instReprPolyQ_repr___boxed(lean_object* v_x_111_, lean_object* v_prec_112_){
_start:
{
lean_object* v_res_113_; 
v_res_113_ = l_Lean_Grind_CommRing_instReprPolyQ_repr(v_x_111_, v_prec_112_);
lean_dec(v_prec_112_);
return v_res_113_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_instInhabitedPolyQ_default___closed__0(void){
_start:
{
lean_object* v___x_116_; lean_object* v___x_117_; lean_object* v___x_118_; 
v___x_116_ = lean_unsigned_to_nat(0u);
v___x_117_ = l_Lean_Grind_CommRing_instInhabitedPoly_default;
v___x_118_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_118_, 0, v___x_117_);
lean_ctor_set(v___x_118_, 1, v___x_116_);
return v___x_118_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_instInhabitedPolyQ_default(void){
_start:
{
lean_object* v___x_119_; 
v___x_119_ = lean_obj_once(&l_Lean_Grind_CommRing_instInhabitedPolyQ_default___closed__0, &l_Lean_Grind_CommRing_instInhabitedPolyQ_default___closed__0_once, _init_l_Lean_Grind_CommRing_instInhabitedPolyQ_default___closed__0);
return v___x_119_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_instInhabitedPolyQ(void){
_start:
{
lean_object* v___x_120_; 
v___x_120_ = l_Lean_Grind_CommRing_instInhabitedPolyQ_default;
return v___x_120_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Grind_CommRing_InvVars_denoteVars_spec__0___redArg(lean_object* v_ctx_121_, lean_object* v_a_122_, lean_object* v_a_123_){
_start:
{
if (lean_obj_tag(v_a_122_) == 0)
{
lean_object* v___x_124_; 
v___x_124_ = l_List_reverse___redArg(v_a_123_);
return v___x_124_;
}
else
{
lean_object* v_head_125_; lean_object* v_tail_126_; lean_object* v___x_128_; uint8_t v_isShared_129_; uint8_t v_isSharedCheck_136_; 
v_head_125_ = lean_ctor_get(v_a_122_, 0);
v_tail_126_ = lean_ctor_get(v_a_122_, 1);
v_isSharedCheck_136_ = !lean_is_exclusive(v_a_122_);
if (v_isSharedCheck_136_ == 0)
{
v___x_128_ = v_a_122_;
v_isShared_129_ = v_isSharedCheck_136_;
goto v_resetjp_127_;
}
else
{
lean_inc(v_tail_126_);
lean_inc(v_head_125_);
lean_dec(v_a_122_);
v___x_128_ = lean_box(0);
v_isShared_129_ = v_isSharedCheck_136_;
goto v_resetjp_127_;
}
v_resetjp_127_:
{
lean_object* v_fst_130_; lean_object* v___x_131_; lean_object* v___x_133_; 
v_fst_130_ = lean_ctor_get(v_head_125_, 0);
lean_inc(v_fst_130_);
lean_dec(v_head_125_);
v___x_131_ = l_Lean_RArray_getImpl___redArg(v_ctx_121_, v_fst_130_);
lean_dec(v_fst_130_);
if (v_isShared_129_ == 0)
{
lean_ctor_set(v___x_128_, 1, v_a_123_);
lean_ctor_set(v___x_128_, 0, v___x_131_);
v___x_133_ = v___x_128_;
goto v_reusejp_132_;
}
else
{
lean_object* v_reuseFailAlloc_135_; 
v_reuseFailAlloc_135_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_135_, 0, v___x_131_);
lean_ctor_set(v_reuseFailAlloc_135_, 1, v_a_123_);
v___x_133_ = v_reuseFailAlloc_135_;
goto v_reusejp_132_;
}
v_reusejp_132_:
{
v_a_122_ = v_tail_126_;
v_a_123_ = v___x_133_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Grind_CommRing_InvVars_denoteVars_spec__0___redArg___boxed(lean_object* v_ctx_137_, lean_object* v_a_138_, lean_object* v_a_139_){
_start:
{
lean_object* v_res_140_; 
v_res_140_ = l_List_mapTR_loop___at___00Lean_Grind_CommRing_InvVars_denoteVars_spec__0___redArg(v_ctx_137_, v_a_138_, v_a_139_);
lean_dec_ref(v_ctx_137_);
return v_res_140_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_InvVars_denoteVars___redArg(lean_object* v_ctx_141_, lean_object* v_invs_142_){
_start:
{
lean_object* v___x_143_; lean_object* v___x_144_; 
v___x_143_ = lean_box(0);
v___x_144_ = l_List_mapTR_loop___at___00Lean_Grind_CommRing_InvVars_denoteVars_spec__0___redArg(v_ctx_141_, v_invs_142_, v___x_143_);
return v___x_144_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_InvVars_denoteVars___redArg___boxed(lean_object* v_ctx_145_, lean_object* v_invs_146_){
_start:
{
lean_object* v_res_147_; 
v_res_147_ = l_Lean_Grind_CommRing_InvVars_denoteVars___redArg(v_ctx_145_, v_invs_146_);
lean_dec_ref(v_ctx_145_);
return v_res_147_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_InvVars_denoteVars(lean_object* v_00_u03b1_148_, lean_object* v_ctx_149_, lean_object* v_invs_150_){
_start:
{
lean_object* v___x_151_; 
v___x_151_ = l_Lean_Grind_CommRing_InvVars_denoteVars___redArg(v_ctx_149_, v_invs_150_);
return v___x_151_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_InvVars_denoteVars___boxed(lean_object* v_00_u03b1_152_, lean_object* v_ctx_153_, lean_object* v_invs_154_){
_start:
{
lean_object* v_res_155_; 
v_res_155_ = l_Lean_Grind_CommRing_InvVars_denoteVars(v_00_u03b1_152_, v_ctx_153_, v_invs_154_);
lean_dec_ref(v_ctx_153_);
return v_res_155_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Grind_CommRing_InvVars_denoteVars_spec__0(lean_object* v_00_u03b1_156_, lean_object* v_ctx_157_, lean_object* v_a_158_, lean_object* v_a_159_){
_start:
{
lean_object* v___x_160_; 
v___x_160_ = l_List_mapTR_loop___at___00Lean_Grind_CommRing_InvVars_denoteVars_spec__0___redArg(v_ctx_157_, v_a_158_, v_a_159_);
return v___x_160_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Grind_CommRing_InvVars_denoteVars_spec__0___boxed(lean_object* v_00_u03b1_161_, lean_object* v_ctx_162_, lean_object* v_a_163_, lean_object* v_a_164_){
_start:
{
lean_object* v_res_165_; 
v_res_165_ = l_List_mapTR_loop___at___00Lean_Grind_CommRing_InvVars_denoteVars_spec__0(v_00_u03b1_161_, v_ctx_162_, v_a_163_, v_a_164_);
lean_dec_ref(v_ctx_162_);
return v_res_165_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_InvVars_denoteInvs___redArg___lam__0(lean_object* v_toSemiring_166_, lean_object* v_toInv_167_, lean_object* v_p_168_){
_start:
{
lean_object* v_ofNat_169_; lean_object* v_snd_170_; lean_object* v___x_171_; lean_object* v___x_172_; 
v_ofNat_169_ = lean_ctor_get(v_toSemiring_166_, 3);
lean_inc(v_ofNat_169_);
lean_dec_ref(v_toSemiring_166_);
v_snd_170_ = lean_ctor_get(v_p_168_, 1);
lean_inc(v_snd_170_);
lean_dec_ref(v_p_168_);
v___x_171_ = lean_apply_1(v_ofNat_169_, v_snd_170_);
v___x_172_ = lean_apply_1(v_toInv_167_, v___x_171_);
return v___x_172_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_InvVars_denoteInvs___redArg(lean_object* v_inst_173_, lean_object* v_invs_174_){
_start:
{
lean_object* v_toCommRing_175_; lean_object* v_toInv_176_; lean_object* v_toSemiring_177_; lean_object* v___f_178_; lean_object* v___x_179_; lean_object* v___x_180_; 
v_toCommRing_175_ = lean_ctor_get(v_inst_173_, 0);
lean_inc_ref(v_toCommRing_175_);
v_toInv_176_ = lean_ctor_get(v_inst_173_, 1);
lean_inc(v_toInv_176_);
lean_dec_ref(v_inst_173_);
v_toSemiring_177_ = lean_ctor_get(v_toCommRing_175_, 0);
lean_inc_ref(v_toSemiring_177_);
lean_dec_ref(v_toCommRing_175_);
v___f_178_ = lean_alloc_closure((void*)(l_Lean_Grind_CommRing_InvVars_denoteInvs___redArg___lam__0), 3, 2);
lean_closure_set(v___f_178_, 0, v_toSemiring_177_);
lean_closure_set(v___f_178_, 1, v_toInv_176_);
v___x_179_ = lean_box(0);
v___x_180_ = l_List_mapTR_loop___redArg(v___f_178_, v_invs_174_, v___x_179_);
return v___x_180_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_InvVars_denoteInvs(lean_object* v_00_u03b1_181_, lean_object* v_inst_182_, lean_object* v_invs_183_){
_start:
{
lean_object* v___x_184_; 
v___x_184_ = l_Lean_Grind_CommRing_InvVars_denoteInvs___redArg(v_inst_182_, v_invs_183_);
return v___x_184_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_cancelInv(lean_object* v_x_185_, lean_object* v_y_186_, lean_object* v_m_187_){
_start:
{
uint8_t v___x_188_; 
v___x_188_ = lean_nat_dec_eq(v_x_185_, v_y_186_);
if (v___x_188_ == 0)
{
lean_object* v_a_189_; lean_object* v___x_190_; uint8_t v___x_191_; 
v_a_189_ = l_Lean_Grind_CommRing_Mon_degreeOf(v_m_187_, v_x_185_);
v___x_190_ = lean_unsigned_to_nat(0u);
v___x_191_ = lean_nat_dec_eq(v_a_189_, v___x_190_);
if (v___x_191_ == 0)
{
lean_object* v_b_192_; uint8_t v___x_193_; 
v_b_192_ = l_Lean_Grind_CommRing_Mon_degreeOf(v_m_187_, v_y_186_);
v___x_193_ = lean_nat_dec_eq(v_b_192_, v___x_190_);
if (v___x_193_ == 0)
{
lean_object* v___x_194_; lean_object* v_m_x27_195_; uint8_t v___x_196_; 
v___x_194_ = l_Lean_Grind_CommRing_Mon_cancelVar(v_m_187_, v_x_185_);
v_m_x27_195_ = l_Lean_Grind_CommRing_Mon_cancelVar(v___x_194_, v_y_186_);
v___x_196_ = lean_nat_dec_lt(v_a_189_, v_b_192_);
if (v___x_196_ == 0)
{
uint8_t v___x_197_; 
lean_dec(v_y_186_);
v___x_197_ = lean_nat_dec_lt(v_b_192_, v_a_189_);
if (v___x_197_ == 0)
{
lean_dec(v_b_192_);
lean_dec(v_a_189_);
lean_dec(v_x_185_);
return v_m_x27_195_;
}
else
{
lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_200_; 
v___x_198_ = lean_nat_sub(v_a_189_, v_b_192_);
lean_dec(v_b_192_);
lean_dec(v_a_189_);
v___x_199_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_199_, 0, v_x_185_);
lean_ctor_set(v___x_199_, 1, v___x_198_);
v___x_200_ = l_Lean_Grind_CommRing_Mon_mulPow(v___x_199_, v_m_x27_195_);
return v___x_200_;
}
}
else
{
lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; 
lean_dec(v_x_185_);
v___x_201_ = lean_nat_sub(v_b_192_, v_a_189_);
lean_dec(v_a_189_);
lean_dec(v_b_192_);
v___x_202_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_202_, 0, v_y_186_);
lean_ctor_set(v___x_202_, 1, v___x_201_);
v___x_203_ = l_Lean_Grind_CommRing_Mon_mulPow(v___x_202_, v_m_x27_195_);
return v___x_203_;
}
}
else
{
lean_dec(v_b_192_);
lean_dec(v_a_189_);
lean_dec(v_y_186_);
lean_dec(v_x_185_);
return v_m_187_;
}
}
else
{
lean_dec(v_a_189_);
lean_dec(v_y_186_);
lean_dec(v_x_185_);
return v_m_187_;
}
}
else
{
lean_dec(v_y_186_);
lean_dec(v_x_185_);
return v_m_187_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_cancelInv_go(lean_object* v_x_204_, lean_object* v_y_205_, lean_object* v_a_206_, lean_object* v_a_207_){
_start:
{
if (lean_obj_tag(v_a_206_) == 0)
{
lean_object* v_k_208_; lean_object* v___x_209_; 
lean_dec(v_y_205_);
lean_dec(v_x_204_);
v_k_208_ = lean_ctor_get(v_a_206_, 0);
lean_inc(v_k_208_);
lean_dec_ref_known(v_a_206_, 1);
v___x_209_ = l_Lean_Grind_CommRing_Poly_addConst(v_a_207_, v_k_208_);
lean_dec(v_k_208_);
return v___x_209_;
}
else
{
lean_object* v_k_210_; lean_object* v_v_211_; lean_object* v_p_212_; lean_object* v___x_213_; lean_object* v___x_214_; 
v_k_210_ = lean_ctor_get(v_a_206_, 0);
lean_inc(v_k_210_);
v_v_211_ = lean_ctor_get(v_a_206_, 1);
lean_inc(v_v_211_);
v_p_212_ = lean_ctor_get(v_a_206_, 2);
lean_inc_ref(v_p_212_);
lean_dec_ref_known(v_a_206_, 3);
lean_inc(v_y_205_);
lean_inc(v_x_204_);
v___x_213_ = l_Lean_Grind_CommRing_Mon_cancelInv(v_x_204_, v_y_205_, v_v_211_);
v___x_214_ = l_Lean_Grind_CommRing_Poly_insert(v_k_210_, v___x_213_, v_a_207_);
v_a_206_ = v_p_212_;
v_a_207_ = v___x_214_;
goto _start;
}
}
}
static lean_object* _init_l_Lean_Grind_CommRing_Poly_cancelInv___closed__0(void){
_start:
{
lean_object* v___x_216_; lean_object* v___x_217_; 
v___x_216_ = lean_unsigned_to_nat(0u);
v___x_217_ = lean_nat_to_int(v___x_216_);
return v___x_217_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_Poly_cancelInv___closed__1(void){
_start:
{
lean_object* v___x_218_; lean_object* v___x_219_; 
v___x_218_ = lean_obj_once(&l_Lean_Grind_CommRing_Poly_cancelInv___closed__0, &l_Lean_Grind_CommRing_Poly_cancelInv___closed__0_once, _init_l_Lean_Grind_CommRing_Poly_cancelInv___closed__0);
v___x_219_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_219_, 0, v___x_218_);
return v___x_219_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_cancelInv(lean_object* v_x_220_, lean_object* v_y_221_, lean_object* v_p_222_){
_start:
{
lean_object* v___x_223_; lean_object* v___x_224_; 
v___x_223_ = lean_obj_once(&l_Lean_Grind_CommRing_Poly_cancelInv___closed__1, &l_Lean_Grind_CommRing_Poly_cancelInv___closed__1_once, _init_l_Lean_Grind_CommRing_Poly_cancelInv___closed__1);
v___x_224_ = l_Lean_Grind_CommRing_Poly_cancelInv_go(v_x_220_, v_y_221_, v_p_222_, v___x_223_);
return v___x_224_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Grind_CommRing_Poly_cancelInvs_spec__0(lean_object* v_x_225_, lean_object* v_x_226_){
_start:
{
if (lean_obj_tag(v_x_226_) == 0)
{
return v_x_225_;
}
else
{
lean_object* v_head_227_; lean_object* v_tail_228_; lean_object* v_fst_229_; lean_object* v_snd_230_; lean_object* v___x_231_; 
v_head_227_ = lean_ctor_get(v_x_226_, 0);
lean_inc(v_head_227_);
v_tail_228_ = lean_ctor_get(v_x_226_, 1);
lean_inc(v_tail_228_);
lean_dec_ref_known(v_x_226_, 2);
v_fst_229_ = lean_ctor_get(v_head_227_, 0);
lean_inc(v_fst_229_);
v_snd_230_ = lean_ctor_get(v_head_227_, 1);
lean_inc(v_snd_230_);
lean_dec(v_head_227_);
v___x_231_ = l_Lean_Grind_CommRing_Poly_cancelInv(v_snd_230_, v_fst_229_, v_x_225_);
v_x_225_ = v___x_231_;
v_x_226_ = v_tail_228_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_cancelInvs(lean_object* v_p_233_, lean_object* v_ainvs_234_){
_start:
{
lean_object* v___x_235_; 
v___x_235_ = l_List_foldl___at___00Lean_Grind_CommRing_Poly_cancelInvs_spec__0(v_p_233_, v_ainvs_234_);
return v___x_235_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PolyQ_denote___redArg(lean_object* v_inst_236_, lean_object* v_ctx_237_, lean_object* v_q_238_){
_start:
{
lean_object* v_toCommRing_239_; lean_object* v_toSemiring_240_; lean_object* v_toInv_241_; lean_object* v_toMul_242_; lean_object* v_natCast_243_; lean_object* v_num_244_; lean_object* v_den_245_; lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v___x_249_; 
v_toCommRing_239_ = lean_ctor_get(v_inst_236_, 0);
lean_inc_ref(v_toCommRing_239_);
v_toSemiring_240_ = lean_ctor_get(v_toCommRing_239_, 0);
v_toInv_241_ = lean_ctor_get(v_inst_236_, 1);
lean_inc(v_toInv_241_);
lean_dec_ref(v_inst_236_);
v_toMul_242_ = lean_ctor_get(v_toSemiring_240_, 1);
lean_inc(v_toMul_242_);
v_natCast_243_ = lean_ctor_get(v_toSemiring_240_, 2);
lean_inc(v_natCast_243_);
v_num_244_ = lean_ctor_get(v_q_238_, 0);
lean_inc_ref(v_num_244_);
v_den_245_ = lean_ctor_get(v_q_238_, 1);
lean_inc(v_den_245_);
lean_dec_ref(v_q_238_);
v___x_246_ = l_Lean_Grind_CommRing_Poly_denote___redArg(v_toCommRing_239_, v_ctx_237_, v_num_244_);
v___x_247_ = lean_apply_1(v_natCast_243_, v_den_245_);
v___x_248_ = lean_apply_1(v_toInv_241_, v___x_247_);
v___x_249_ = lean_apply_2(v_toMul_242_, v___x_246_, v___x_248_);
return v___x_249_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PolyQ_denote___redArg___boxed(lean_object* v_inst_250_, lean_object* v_ctx_251_, lean_object* v_q_252_){
_start:
{
lean_object* v_res_253_; 
v_res_253_ = l_Lean_Grind_CommRing_PolyQ_denote___redArg(v_inst_250_, v_ctx_251_, v_q_252_);
lean_dec_ref(v_ctx_251_);
return v_res_253_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PolyQ_denote(lean_object* v_00_u03b1_254_, lean_object* v_inst_255_, lean_object* v_ctx_256_, lean_object* v_q_257_){
_start:
{
lean_object* v___x_258_; 
v___x_258_ = l_Lean_Grind_CommRing_PolyQ_denote___redArg(v_inst_255_, v_ctx_256_, v_q_257_);
return v___x_258_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PolyQ_denote___boxed(lean_object* v_00_u03b1_259_, lean_object* v_inst_260_, lean_object* v_ctx_261_, lean_object* v_q_262_){
_start:
{
lean_object* v_res_263_; 
v_res_263_ = l_Lean_Grind_CommRing_PolyQ_denote(v_00_u03b1_259_, v_inst_260_, v_ctx_261_, v_q_262_);
lean_dec_ref(v_ctx_261_);
return v_res_263_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_substInv(lean_object* v_p_264_, lean_object* v_x_265_, lean_object* v_c_266_){
_start:
{
lean_object* v___x_267_; uint8_t v___x_268_; 
v___x_267_ = lean_unsigned_to_nat(0u);
v___x_268_ = lean_nat_dec_eq(v_c_266_, v___x_267_);
if (v___x_268_ == 0)
{
lean_object* v_n_269_; lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_275_; 
v_n_269_ = l_Lean_Grind_CommRing_Poly_maxDegreeOf(v_p_264_, v_x_265_);
lean_inc(v_c_266_);
v___x_270_ = lean_nat_to_int(v_c_266_);
v___x_271_ = lean_nat_pow(v_c_266_, v_n_269_);
lean_dec(v_n_269_);
lean_dec(v_c_266_);
lean_inc(v___x_271_);
v___x_272_ = lean_nat_to_int(v___x_271_);
v___x_273_ = l_Lean_Grind_CommRing_Poly_mulConst(v___x_272_, v_p_264_);
lean_dec(v___x_272_);
v___x_274_ = l_Lean_Grind_CommRing_Poly_cancelVar(v___x_270_, v_x_265_, v___x_273_);
lean_dec(v___x_270_);
v___x_275_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_275_, 0, v___x_274_);
lean_ctor_set(v___x_275_, 1, v___x_271_);
return v___x_275_;
}
else
{
lean_object* v___x_276_; lean_object* v___x_277_; 
lean_dec(v_c_266_);
v___x_276_ = lean_unsigned_to_nat(1u);
v___x_277_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_277_, 0, v_p_264_);
lean_ctor_set(v___x_277_, 1, v___x_276_);
return v___x_277_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_substInv___boxed(lean_object* v_p_278_, lean_object* v_x_279_, lean_object* v_c_280_){
_start:
{
lean_object* v_res_281_; 
v_res_281_ = l_Lean_Grind_CommRing_Poly_substInv(v_p_278_, v_x_279_, v_c_280_);
lean_dec(v_x_279_);
return v_res_281_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PolyQ_substInv(lean_object* v_q_282_, lean_object* v_x_283_, lean_object* v_c_284_){
_start:
{
lean_object* v_num_285_; lean_object* v_den_286_; lean_object* v_q_x27_287_; lean_object* v_num_288_; lean_object* v_den_289_; lean_object* v___x_291_; uint8_t v_isShared_292_; uint8_t v_isSharedCheck_297_; 
v_num_285_ = lean_ctor_get(v_q_282_, 0);
lean_inc_ref(v_num_285_);
v_den_286_ = lean_ctor_get(v_q_282_, 1);
lean_inc(v_den_286_);
lean_dec_ref(v_q_282_);
v_q_x27_287_ = l_Lean_Grind_CommRing_Poly_substInv(v_num_285_, v_x_283_, v_c_284_);
v_num_288_ = lean_ctor_get(v_q_x27_287_, 0);
v_den_289_ = lean_ctor_get(v_q_x27_287_, 1);
v_isSharedCheck_297_ = !lean_is_exclusive(v_q_x27_287_);
if (v_isSharedCheck_297_ == 0)
{
v___x_291_ = v_q_x27_287_;
v_isShared_292_ = v_isSharedCheck_297_;
goto v_resetjp_290_;
}
else
{
lean_inc(v_den_289_);
lean_inc(v_num_288_);
lean_dec(v_q_x27_287_);
v___x_291_ = lean_box(0);
v_isShared_292_ = v_isSharedCheck_297_;
goto v_resetjp_290_;
}
v_resetjp_290_:
{
lean_object* v___x_293_; lean_object* v___x_295_; 
v___x_293_ = lean_nat_mul(v_den_286_, v_den_289_);
lean_dec(v_den_289_);
lean_dec(v_den_286_);
if (v_isShared_292_ == 0)
{
lean_ctor_set(v___x_291_, 1, v___x_293_);
v___x_295_ = v___x_291_;
goto v_reusejp_294_;
}
else
{
lean_object* v_reuseFailAlloc_296_; 
v_reuseFailAlloc_296_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_296_, 0, v_num_288_);
lean_ctor_set(v_reuseFailAlloc_296_, 1, v___x_293_);
v___x_295_ = v_reuseFailAlloc_296_;
goto v_reusejp_294_;
}
v_reusejp_294_:
{
return v___x_295_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PolyQ_substInv___boxed(lean_object* v_q_298_, lean_object* v_x_299_, lean_object* v_c_300_){
_start:
{
lean_object* v_res_301_; 
v_res_301_ = l_Lean_Grind_CommRing_PolyQ_substInv(v_q_298_, v_x_299_, v_c_300_);
lean_dec(v_x_299_);
return v_res_301_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_PolyQ_reduce(lean_object* v_q_302_){
_start:
{
lean_object* v_num_303_; lean_object* v_den_304_; lean_object* v___x_305_; lean_object* v_g_306_; lean_object* v___x_307_; uint8_t v___x_308_; 
v_num_303_ = lean_ctor_get(v_q_302_, 0);
v_den_304_ = lean_ctor_get(v_q_302_, 1);
v___x_305_ = l_Lean_Grind_CommRing_Poly_gcdCoeffs(v_num_303_);
v_g_306_ = lean_nat_gcd(v___x_305_, v_den_304_);
lean_dec(v___x_305_);
v___x_307_ = lean_unsigned_to_nat(1u);
v___x_308_ = lean_nat_dec_le(v_g_306_, v___x_307_);
if (v___x_308_ == 0)
{
lean_object* v___x_309_; lean_object* v_num_310_; lean_object* v___x_311_; uint8_t v___x_312_; 
lean_inc(v_g_306_);
v___x_309_ = lean_nat_to_int(v_g_306_);
lean_inc_ref(v_num_303_);
v_num_310_ = l_Lean_Grind_CommRing_Poly_divConst(v_num_303_, v___x_309_);
lean_inc_ref(v_num_310_);
v___x_311_ = l_Lean_Grind_CommRing_Poly_mulConst(v___x_309_, v_num_310_);
lean_dec(v___x_309_);
v___x_312_ = l_Lean_Grind_CommRing_instBEqPoly_beq(v___x_311_, v_num_303_);
lean_dec_ref(v___x_311_);
if (v___x_312_ == 0)
{
lean_dec_ref(v_num_310_);
lean_dec(v_g_306_);
return v_q_302_;
}
else
{
lean_object* v_den_313_; lean_object* v___x_314_; uint8_t v___x_315_; 
v_den_313_ = lean_nat_div(v_den_304_, v_g_306_);
v___x_314_ = lean_nat_mul(v_den_313_, v_g_306_);
lean_dec(v_g_306_);
v___x_315_ = lean_nat_dec_eq(v___x_314_, v_den_304_);
lean_dec(v___x_314_);
if (v___x_315_ == 0)
{
lean_dec(v_den_313_);
lean_dec_ref(v_num_310_);
return v_q_302_;
}
else
{
lean_object* v___x_317_; uint8_t v_isShared_318_; uint8_t v_isSharedCheck_322_; 
v_isSharedCheck_322_ = !lean_is_exclusive(v_q_302_);
if (v_isSharedCheck_322_ == 0)
{
lean_object* v_unused_323_; lean_object* v_unused_324_; 
v_unused_323_ = lean_ctor_get(v_q_302_, 1);
lean_dec(v_unused_323_);
v_unused_324_ = lean_ctor_get(v_q_302_, 0);
lean_dec(v_unused_324_);
v___x_317_ = v_q_302_;
v_isShared_318_ = v_isSharedCheck_322_;
goto v_resetjp_316_;
}
else
{
lean_dec(v_q_302_);
v___x_317_ = lean_box(0);
v_isShared_318_ = v_isSharedCheck_322_;
goto v_resetjp_316_;
}
v_resetjp_316_:
{
lean_object* v___x_320_; 
if (v_isShared_318_ == 0)
{
lean_ctor_set(v___x_317_, 1, v_den_313_);
lean_ctor_set(v___x_317_, 0, v_num_310_);
v___x_320_ = v___x_317_;
goto v_reusejp_319_;
}
else
{
lean_object* v_reuseFailAlloc_321_; 
v_reuseFailAlloc_321_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_321_, 0, v_num_310_);
lean_ctor_set(v_reuseFailAlloc_321_, 1, v_den_313_);
v___x_320_ = v_reuseFailAlloc_321_;
goto v_reusejp_319_;
}
v_reusejp_319_:
{
return v___x_320_;
}
}
}
}
}
else
{
lean_dec(v_g_306_);
return v_q_302_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Grind_CommRing_Poly_toPolyQ_spec__0(lean_object* v_x_325_, lean_object* v_x_326_){
_start:
{
if (lean_obj_tag(v_x_326_) == 0)
{
return v_x_325_;
}
else
{
lean_object* v_head_327_; lean_object* v_tail_328_; lean_object* v_fst_329_; lean_object* v_snd_330_; lean_object* v___x_331_; 
v_head_327_ = lean_ctor_get(v_x_326_, 0);
lean_inc(v_head_327_);
v_tail_328_ = lean_ctor_get(v_x_326_, 1);
lean_inc(v_tail_328_);
lean_dec_ref_known(v_x_326_, 2);
v_fst_329_ = lean_ctor_get(v_head_327_, 0);
lean_inc(v_fst_329_);
v_snd_330_ = lean_ctor_get(v_head_327_, 1);
lean_inc(v_snd_330_);
lean_dec(v_head_327_);
v___x_331_ = l_Lean_Grind_CommRing_PolyQ_substInv(v_x_325_, v_fst_329_, v_snd_330_);
lean_dec(v_fst_329_);
v_x_325_ = v___x_331_;
v_x_326_ = v_tail_328_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_toPolyQ(lean_object* v_p_333_, lean_object* v_invs_334_, lean_object* v_ainvs_335_){
_start:
{
lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; 
v___x_336_ = l_List_foldl___at___00Lean_Grind_CommRing_Poly_cancelInvs_spec__0(v_p_333_, v_ainvs_335_);
v___x_337_ = lean_unsigned_to_nat(1u);
v___x_338_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_338_, 0, v___x_336_);
lean_ctor_set(v___x_338_, 1, v___x_337_);
v___x_339_ = l_List_foldl___at___00Lean_Grind_CommRing_Poly_toPolyQ_spec__0(v___x_338_, v_invs_334_);
v___x_340_ = l_Lean_Grind_CommRing_PolyQ_reduce(v___x_339_);
return v___x_340_;
}
}
lean_object* runtime_initialize_Init_Grind_Ring_CommSolver(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Ordered_Field(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Gcd(uint8_t builtin);
lean_object* runtime_initialize_Init_LawfulBEqTactics(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_MinMax(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Bool(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Grind_Ring_FieldSolver(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Grind_Ring_CommSolver(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Ordered_Field(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Gcd(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_LawfulBEqTactics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_MinMax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Bool(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Grind_CommRing_instInhabitedPolyQ_default = _init_l_Lean_Grind_CommRing_instInhabitedPolyQ_default();
lean_mark_persistent(l_Lean_Grind_CommRing_instInhabitedPolyQ_default);
l_Lean_Grind_CommRing_instInhabitedPolyQ = _init_l_Lean_Grind_CommRing_instInhabitedPolyQ();
lean_mark_persistent(l_Lean_Grind_CommRing_instInhabitedPolyQ);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Grind_Ring_FieldSolver(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Grind_Ring_CommSolver(uint8_t builtin);
lean_object* initialize_Init_Grind_Ordered_Field(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Gcd(uint8_t builtin);
lean_object* initialize_Init_LawfulBEqTactics(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_MinMax(uint8_t builtin);
lean_object* initialize_Init_Data_Bool(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Grind_Ring_FieldSolver(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Grind_Ring_CommSolver(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Ordered_Field(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Gcd(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_LawfulBEqTactics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_MinMax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Bool(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Ring_FieldSolver(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Grind_Ring_FieldSolver(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Grind_Ring_FieldSolver(builtin);
}
#ifdef __cplusplus
}
#endif
