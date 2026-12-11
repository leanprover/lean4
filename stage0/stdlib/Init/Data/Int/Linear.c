// Lean compiler output
// Module: Init.Data.Int.Linear
// Imports: import all Init.Data.Int.Gcd import all Init.Data.AC import Init.LawfulBEqTactics public import Init.Data.Bool public import Init.Data.Int.Gcd public import Init.Data.RArray public import Init.Data.Int.Kernel import Init.Data.Int.Cooper import Init.Data.Int.LemmasAux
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
uint8_t lean_int_dec_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
uint8_t lean_int_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_abs(lean_object*);
lean_object* lean_int_neg(lean_object*);
lean_object* lean_int_ediv(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* lean_int_mul(lean_object*, lean_object*);
lean_object* lean_int_add(lean_object*, lean_object*);
lean_object* lean_int_emod(lean_object*, lean_object*);
lean_object* l_Lean_RArray_getImpl___redArg(lean_object*, lean_object*);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
uint8_t l_Nat_blt(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_int_sub(lean_object*, lean_object*);
lean_object* l_Int_gcd(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Int_bmod(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Var_denote(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Var_denote___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_num_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_num_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_var_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_var_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_add_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_add_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_sub_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_sub_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_neg_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_neg_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_mulL_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_mulL_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_mulR_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_mulR_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Int_Internal_Linear_instInhabitedExpr_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Int_Internal_Linear_instInhabitedExpr_default___closed__0;
static lean_once_cell_t l_Int_Internal_Linear_instInhabitedExpr_default___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Int_Internal_Linear_instInhabitedExpr_default___closed__1;
LEAN_EXPORT lean_object* l_Int_Internal_Linear_instInhabitedExpr_default;
LEAN_EXPORT lean_object* l_Int_Internal_Linear_instInhabitedExpr;
LEAN_EXPORT uint8_t l_Int_Internal_Linear_instBEqExpr_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_instBEqExpr_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Int_Internal_Linear_instBEqExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Int_Internal_Linear_instBEqExpr_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Int_Internal_Linear_instBEqExpr___closed__0 = (const lean_object*)&l_Int_Internal_Linear_instBEqExpr___closed__0_value;
LEAN_EXPORT const lean_object* l_Int_Internal_Linear_instBEqExpr = (const lean_object*)&l_Int_Internal_Linear_instBEqExpr___closed__0_value;
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_denote(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_denote___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_num_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_num_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_add_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_add_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Int_Internal_Linear_instBEqPoly_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_instBEqPoly_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Int_Internal_Linear_instBEqPoly___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Int_Internal_Linear_instBEqPoly_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Int_Internal_Linear_instBEqPoly___closed__0 = (const lean_object*)&l_Int_Internal_Linear_instBEqPoly___closed__0_value;
LEAN_EXPORT const lean_object* l_Int_Internal_Linear_instBEqPoly = (const lean_object*)&l_Int_Internal_Linear_instBEqPoly___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Linear_0__Int_Internal_Linear_instBEqPoly_beq_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Linear_0__Int_Internal_Linear_instBEqPoly_beq_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_denote(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_denote___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_addConst(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_addConst___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_insert(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_norm(lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_append(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_combine_x27(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_hugeFuel;
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_combine(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_toPoly_x27_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_toPoly_x27_go___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Int_Internal_Linear_Expr_toPoly_x27___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Int_Internal_Linear_Expr_toPoly_x27___closed__0;
static lean_once_cell_t l_Int_Internal_Linear_Expr_toPoly_x27___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Int_Internal_Linear_Expr_toPoly_x27___closed__1;
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_toPoly_x27(lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_toPoly_x27___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_norm(lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_norm___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_cdiv(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_cdiv___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_cmod(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_cmod___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_getConst(lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_getConst___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_div(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_div___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Int_Internal_Linear_Poly_divCoeffs(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_divCoeffs___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_mul_x27(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_mul_x27___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_mul(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_mul___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Linear_0__Int_Internal_Linear_Poly_denote_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Linear_0__Int_Internal_Linear_Poly_denote_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Linear_0__Int_Internal_Linear_Expr_denote_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Linear_0__Int_Internal_Linear_Expr_denote_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Int_Internal_Linear_Poly_isUnsatEq(lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_isUnsatEq___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Int_Internal_Linear_Poly_isValidEq(lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_isValidEq___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Int_Internal_Linear_Poly_isUnsatLe(lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_isUnsatLe___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Int_Internal_Linear_Poly_isValidLe(lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_isValidLe___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Linear_0__Int_Internal_Linear_gcd(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Linear_0__Int_Internal_Linear_gcd___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_gcdCoeffs(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_gcdCoeffs___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Int_Internal_Linear_Poly_isUnsatDvd(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_isUnsatDvd___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_bmodCoeffs(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_leadCoeff(lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_leadCoeff___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_coeff(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_coeff___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_abs(lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_abs___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Int_Internal_Linear_Poly_isUnsatDiseq(lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_isUnsatDiseq___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_tail(lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_tail___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Int_Internal_Linear_Poly_casesOnAdd(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_casesOnAdd___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Int_Internal_Linear_Poly_casesOnNum(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_casesOnNum___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Var_denote(lean_object* v_ctx_1_, lean_object* v_v_2_){
_start:
{
lean_object* v___x_3_; 
v___x_3_ = l_Lean_RArray_getImpl___redArg(v_ctx_1_, v_v_2_);
return v___x_3_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Var_denote___boxed(lean_object* v_ctx_4_, lean_object* v_v_5_){
_start:
{
lean_object* v_res_6_; 
v_res_6_ = l_Int_Internal_Linear_Var_denote(v_ctx_4_, v_v_5_);
lean_dec(v_v_5_);
lean_dec_ref(v_ctx_4_);
return v_res_6_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_ctorIdx___impl(lean_object* v_x_7_){
_start:
{
lean_object* v___x_8_; 
v___x_8_ = lean_obj_tag_nat(v_x_7_);
return v___x_8_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_ctorIdx___impl___boxed(lean_object* v_x_9_){
_start:
{
lean_object* v_res_10_; 
v_res_10_ = l_Int_Internal_Linear_Expr_ctorIdx___impl(v_x_9_);
lean_dec_ref(v_x_9_);
return v_res_10_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_ctorElim___redArg(lean_object* v_t_11_, lean_object* v_k_12_){
_start:
{
switch(lean_obj_tag(v_t_11_))
{
case 2:
{
lean_object* v_a_13_; lean_object* v_b_14_; lean_object* v___x_15_; 
v_a_13_ = lean_ctor_get(v_t_11_, 0);
lean_inc_ref(v_a_13_);
v_b_14_ = lean_ctor_get(v_t_11_, 1);
lean_inc_ref(v_b_14_);
lean_dec_ref_known(v_t_11_, 2);
v___x_15_ = lean_apply_2(v_k_12_, v_a_13_, v_b_14_);
return v___x_15_;
}
case 3:
{
lean_object* v_a_16_; lean_object* v_b_17_; lean_object* v___x_18_; 
v_a_16_ = lean_ctor_get(v_t_11_, 0);
lean_inc_ref(v_a_16_);
v_b_17_ = lean_ctor_get(v_t_11_, 1);
lean_inc_ref(v_b_17_);
lean_dec_ref_known(v_t_11_, 2);
v___x_18_ = lean_apply_2(v_k_12_, v_a_16_, v_b_17_);
return v___x_18_;
}
case 4:
{
lean_object* v_a_19_; lean_object* v___x_20_; 
v_a_19_ = lean_ctor_get(v_t_11_, 0);
lean_inc_ref(v_a_19_);
lean_dec_ref_known(v_t_11_, 1);
v___x_20_ = lean_apply_1(v_k_12_, v_a_19_);
return v___x_20_;
}
case 5:
{
lean_object* v_k_21_; lean_object* v_a_22_; lean_object* v___x_23_; 
v_k_21_ = lean_ctor_get(v_t_11_, 0);
lean_inc(v_k_21_);
v_a_22_ = lean_ctor_get(v_t_11_, 1);
lean_inc_ref(v_a_22_);
lean_dec_ref_known(v_t_11_, 2);
v___x_23_ = lean_apply_2(v_k_12_, v_k_21_, v_a_22_);
return v___x_23_;
}
case 6:
{
lean_object* v_a_24_; lean_object* v_k_25_; lean_object* v___x_26_; 
v_a_24_ = lean_ctor_get(v_t_11_, 0);
lean_inc_ref(v_a_24_);
v_k_25_ = lean_ctor_get(v_t_11_, 1);
lean_inc(v_k_25_);
lean_dec_ref_known(v_t_11_, 2);
v___x_26_ = lean_apply_2(v_k_12_, v_a_24_, v_k_25_);
return v___x_26_;
}
default: 
{
lean_object* v_v_27_; lean_object* v___x_28_; 
v_v_27_ = lean_ctor_get(v_t_11_, 0);
lean_inc(v_v_27_);
lean_dec_ref(v_t_11_);
v___x_28_ = lean_apply_1(v_k_12_, v_v_27_);
return v___x_28_;
}
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_ctorElim(lean_object* v_motive_29_, lean_object* v_ctorIdx_30_, lean_object* v_t_31_, lean_object* v_h_32_, lean_object* v_k_33_){
_start:
{
lean_object* v___x_34_; 
v___x_34_ = l_Int_Internal_Linear_Expr_ctorElim___redArg(v_t_31_, v_k_33_);
return v___x_34_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_ctorElim___boxed(lean_object* v_motive_35_, lean_object* v_ctorIdx_36_, lean_object* v_t_37_, lean_object* v_h_38_, lean_object* v_k_39_){
_start:
{
lean_object* v_res_40_; 
v_res_40_ = l_Int_Internal_Linear_Expr_ctorElim(v_motive_35_, v_ctorIdx_36_, v_t_37_, v_h_38_, v_k_39_);
lean_dec(v_ctorIdx_36_);
return v_res_40_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_num_elim___redArg(lean_object* v_t_41_, lean_object* v_num_42_){
_start:
{
lean_object* v___x_43_; 
v___x_43_ = l_Int_Internal_Linear_Expr_ctorElim___redArg(v_t_41_, v_num_42_);
return v___x_43_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_num_elim(lean_object* v_motive_44_, lean_object* v_t_45_, lean_object* v_h_46_, lean_object* v_num_47_){
_start:
{
lean_object* v___x_48_; 
v___x_48_ = l_Int_Internal_Linear_Expr_ctorElim___redArg(v_t_45_, v_num_47_);
return v___x_48_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_var_elim___redArg(lean_object* v_t_49_, lean_object* v_var_50_){
_start:
{
lean_object* v___x_51_; 
v___x_51_ = l_Int_Internal_Linear_Expr_ctorElim___redArg(v_t_49_, v_var_50_);
return v___x_51_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_var_elim(lean_object* v_motive_52_, lean_object* v_t_53_, lean_object* v_h_54_, lean_object* v_var_55_){
_start:
{
lean_object* v___x_56_; 
v___x_56_ = l_Int_Internal_Linear_Expr_ctorElim___redArg(v_t_53_, v_var_55_);
return v___x_56_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_add_elim___redArg(lean_object* v_t_57_, lean_object* v_add_58_){
_start:
{
lean_object* v___x_59_; 
v___x_59_ = l_Int_Internal_Linear_Expr_ctorElim___redArg(v_t_57_, v_add_58_);
return v___x_59_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_add_elim(lean_object* v_motive_60_, lean_object* v_t_61_, lean_object* v_h_62_, lean_object* v_add_63_){
_start:
{
lean_object* v___x_64_; 
v___x_64_ = l_Int_Internal_Linear_Expr_ctorElim___redArg(v_t_61_, v_add_63_);
return v___x_64_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_sub_elim___redArg(lean_object* v_t_65_, lean_object* v_sub_66_){
_start:
{
lean_object* v___x_67_; 
v___x_67_ = l_Int_Internal_Linear_Expr_ctorElim___redArg(v_t_65_, v_sub_66_);
return v___x_67_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_sub_elim(lean_object* v_motive_68_, lean_object* v_t_69_, lean_object* v_h_70_, lean_object* v_sub_71_){
_start:
{
lean_object* v___x_72_; 
v___x_72_ = l_Int_Internal_Linear_Expr_ctorElim___redArg(v_t_69_, v_sub_71_);
return v___x_72_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_neg_elim___redArg(lean_object* v_t_73_, lean_object* v_neg_74_){
_start:
{
lean_object* v___x_75_; 
v___x_75_ = l_Int_Internal_Linear_Expr_ctorElim___redArg(v_t_73_, v_neg_74_);
return v___x_75_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_neg_elim(lean_object* v_motive_76_, lean_object* v_t_77_, lean_object* v_h_78_, lean_object* v_neg_79_){
_start:
{
lean_object* v___x_80_; 
v___x_80_ = l_Int_Internal_Linear_Expr_ctorElim___redArg(v_t_77_, v_neg_79_);
return v___x_80_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_mulL_elim___redArg(lean_object* v_t_81_, lean_object* v_mulL_82_){
_start:
{
lean_object* v___x_83_; 
v___x_83_ = l_Int_Internal_Linear_Expr_ctorElim___redArg(v_t_81_, v_mulL_82_);
return v___x_83_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_mulL_elim(lean_object* v_motive_84_, lean_object* v_t_85_, lean_object* v_h_86_, lean_object* v_mulL_87_){
_start:
{
lean_object* v___x_88_; 
v___x_88_ = l_Int_Internal_Linear_Expr_ctorElim___redArg(v_t_85_, v_mulL_87_);
return v___x_88_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_mulR_elim___redArg(lean_object* v_t_89_, lean_object* v_mulR_90_){
_start:
{
lean_object* v___x_91_; 
v___x_91_ = l_Int_Internal_Linear_Expr_ctorElim___redArg(v_t_89_, v_mulR_90_);
return v___x_91_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_mulR_elim(lean_object* v_motive_92_, lean_object* v_t_93_, lean_object* v_h_94_, lean_object* v_mulR_95_){
_start:
{
lean_object* v___x_96_; 
v___x_96_ = l_Int_Internal_Linear_Expr_ctorElim___redArg(v_t_93_, v_mulR_95_);
return v___x_96_;
}
}
static lean_object* _init_l_Int_Internal_Linear_instInhabitedExpr_default___closed__0(void){
_start:
{
lean_object* v___x_97_; lean_object* v___x_98_; 
v___x_97_ = lean_unsigned_to_nat(0u);
v___x_98_ = lean_nat_to_int(v___x_97_);
return v___x_98_;
}
}
static lean_object* _init_l_Int_Internal_Linear_instInhabitedExpr_default___closed__1(void){
_start:
{
lean_object* v___x_99_; lean_object* v___x_100_; 
v___x_99_ = lean_obj_once(&l_Int_Internal_Linear_instInhabitedExpr_default___closed__0, &l_Int_Internal_Linear_instInhabitedExpr_default___closed__0_once, _init_l_Int_Internal_Linear_instInhabitedExpr_default___closed__0);
v___x_100_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_100_, 0, v___x_99_);
return v___x_100_;
}
}
static lean_object* _init_l_Int_Internal_Linear_instInhabitedExpr_default(void){
_start:
{
lean_object* v___x_101_; 
v___x_101_ = lean_obj_once(&l_Int_Internal_Linear_instInhabitedExpr_default___closed__1, &l_Int_Internal_Linear_instInhabitedExpr_default___closed__1_once, _init_l_Int_Internal_Linear_instInhabitedExpr_default___closed__1);
return v___x_101_;
}
}
static lean_object* _init_l_Int_Internal_Linear_instInhabitedExpr(void){
_start:
{
lean_object* v___x_102_; 
v___x_102_ = l_Int_Internal_Linear_instInhabitedExpr_default;
return v___x_102_;
}
}
LEAN_EXPORT uint8_t l_Int_Internal_Linear_instBEqExpr_beq(lean_object* v_x_103_, lean_object* v_x_104_){
_start:
{
lean_object* v_a_106_; lean_object* v_a_107_; lean_object* v_b_108_; lean_object* v_b_109_; 
switch(lean_obj_tag(v_x_103_))
{
case 0:
{
if (lean_obj_tag(v_x_104_) == 0)
{
lean_object* v_v_112_; lean_object* v_v_113_; uint8_t v___x_114_; 
v_v_112_ = lean_ctor_get(v_x_103_, 0);
v_v_113_ = lean_ctor_get(v_x_104_, 0);
v___x_114_ = lean_int_dec_eq(v_v_112_, v_v_113_);
return v___x_114_;
}
else
{
uint8_t v___x_115_; 
v___x_115_ = 0;
return v___x_115_;
}
}
case 1:
{
if (lean_obj_tag(v_x_104_) == 1)
{
lean_object* v_i_116_; lean_object* v_i_117_; uint8_t v___x_118_; 
v_i_116_ = lean_ctor_get(v_x_103_, 0);
v_i_117_ = lean_ctor_get(v_x_104_, 0);
v___x_118_ = lean_nat_dec_eq(v_i_116_, v_i_117_);
return v___x_118_;
}
else
{
uint8_t v___x_119_; 
v___x_119_ = 0;
return v___x_119_;
}
}
case 2:
{
if (lean_obj_tag(v_x_104_) == 2)
{
lean_object* v_a_120_; lean_object* v_b_121_; lean_object* v_a_122_; lean_object* v_b_123_; 
v_a_120_ = lean_ctor_get(v_x_103_, 0);
v_b_121_ = lean_ctor_get(v_x_103_, 1);
v_a_122_ = lean_ctor_get(v_x_104_, 0);
v_b_123_ = lean_ctor_get(v_x_104_, 1);
v_a_106_ = v_a_120_;
v_a_107_ = v_b_121_;
v_b_108_ = v_a_122_;
v_b_109_ = v_b_123_;
goto v___jp_105_;
}
else
{
uint8_t v___x_124_; 
v___x_124_ = 0;
return v___x_124_;
}
}
case 3:
{
if (lean_obj_tag(v_x_104_) == 3)
{
lean_object* v_a_125_; lean_object* v_b_126_; lean_object* v_a_127_; lean_object* v_b_128_; 
v_a_125_ = lean_ctor_get(v_x_103_, 0);
v_b_126_ = lean_ctor_get(v_x_103_, 1);
v_a_127_ = lean_ctor_get(v_x_104_, 0);
v_b_128_ = lean_ctor_get(v_x_104_, 1);
v_a_106_ = v_a_125_;
v_a_107_ = v_b_126_;
v_b_108_ = v_a_127_;
v_b_109_ = v_b_128_;
goto v___jp_105_;
}
else
{
uint8_t v___x_129_; 
v___x_129_ = 0;
return v___x_129_;
}
}
case 4:
{
if (lean_obj_tag(v_x_104_) == 4)
{
lean_object* v_a_130_; lean_object* v_a_131_; 
v_a_130_ = lean_ctor_get(v_x_103_, 0);
v_a_131_ = lean_ctor_get(v_x_104_, 0);
v_x_103_ = v_a_130_;
v_x_104_ = v_a_131_;
goto _start;
}
else
{
uint8_t v___x_133_; 
v___x_133_ = 0;
return v___x_133_;
}
}
case 5:
{
if (lean_obj_tag(v_x_104_) == 5)
{
lean_object* v_k_134_; lean_object* v_a_135_; lean_object* v_k_136_; lean_object* v_a_137_; uint8_t v___x_138_; 
v_k_134_ = lean_ctor_get(v_x_103_, 0);
v_a_135_ = lean_ctor_get(v_x_103_, 1);
v_k_136_ = lean_ctor_get(v_x_104_, 0);
v_a_137_ = lean_ctor_get(v_x_104_, 1);
v___x_138_ = lean_int_dec_eq(v_k_134_, v_k_136_);
if (v___x_138_ == 0)
{
return v___x_138_;
}
else
{
v_x_103_ = v_a_135_;
v_x_104_ = v_a_137_;
goto _start;
}
}
else
{
uint8_t v___x_140_; 
v___x_140_ = 0;
return v___x_140_;
}
}
default: 
{
if (lean_obj_tag(v_x_104_) == 6)
{
lean_object* v_a_141_; lean_object* v_k_142_; lean_object* v_a_143_; lean_object* v_k_144_; uint8_t v___x_145_; 
v_a_141_ = lean_ctor_get(v_x_103_, 0);
v_k_142_ = lean_ctor_get(v_x_103_, 1);
v_a_143_ = lean_ctor_get(v_x_104_, 0);
v_k_144_ = lean_ctor_get(v_x_104_, 1);
v___x_145_ = l_Int_Internal_Linear_instBEqExpr_beq(v_a_141_, v_a_143_);
if (v___x_145_ == 0)
{
return v___x_145_;
}
else
{
uint8_t v___x_146_; 
v___x_146_ = lean_int_dec_eq(v_k_142_, v_k_144_);
return v___x_146_;
}
}
else
{
uint8_t v___x_147_; 
v___x_147_ = 0;
return v___x_147_;
}
}
}
v___jp_105_:
{
uint8_t v___x_110_; 
v___x_110_ = l_Int_Internal_Linear_instBEqExpr_beq(v_a_106_, v_b_108_);
if (v___x_110_ == 0)
{
return v___x_110_;
}
else
{
v_x_103_ = v_a_107_;
v_x_104_ = v_b_109_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_instBEqExpr_beq___boxed(lean_object* v_x_148_, lean_object* v_x_149_){
_start:
{
uint8_t v_res_150_; lean_object* v_r_151_; 
v_res_150_ = l_Int_Internal_Linear_instBEqExpr_beq(v_x_148_, v_x_149_);
lean_dec_ref(v_x_149_);
lean_dec_ref(v_x_148_);
v_r_151_ = lean_box(v_res_150_);
return v_r_151_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_denote(lean_object* v_ctx_154_, lean_object* v_x_155_){
_start:
{
switch(lean_obj_tag(v_x_155_))
{
case 0:
{
lean_object* v_v_156_; 
v_v_156_ = lean_ctor_get(v_x_155_, 0);
lean_inc(v_v_156_);
return v_v_156_;
}
case 1:
{
lean_object* v_i_157_; lean_object* v___x_158_; 
v_i_157_ = lean_ctor_get(v_x_155_, 0);
v___x_158_ = l_Lean_RArray_getImpl___redArg(v_ctx_154_, v_i_157_);
return v___x_158_;
}
case 2:
{
lean_object* v_a_159_; lean_object* v_b_160_; lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___x_163_; 
v_a_159_ = lean_ctor_get(v_x_155_, 0);
v_b_160_ = lean_ctor_get(v_x_155_, 1);
v___x_161_ = l_Int_Internal_Linear_Expr_denote(v_ctx_154_, v_a_159_);
v___x_162_ = l_Int_Internal_Linear_Expr_denote(v_ctx_154_, v_b_160_);
v___x_163_ = lean_int_add(v___x_161_, v___x_162_);
lean_dec(v___x_162_);
lean_dec(v___x_161_);
return v___x_163_;
}
case 3:
{
lean_object* v_a_164_; lean_object* v_b_165_; lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; 
v_a_164_ = lean_ctor_get(v_x_155_, 0);
v_b_165_ = lean_ctor_get(v_x_155_, 1);
v___x_166_ = l_Int_Internal_Linear_Expr_denote(v_ctx_154_, v_a_164_);
v___x_167_ = l_Int_Internal_Linear_Expr_denote(v_ctx_154_, v_b_165_);
v___x_168_ = lean_int_sub(v___x_166_, v___x_167_);
lean_dec(v___x_167_);
lean_dec(v___x_166_);
return v___x_168_;
}
case 4:
{
lean_object* v_a_169_; lean_object* v___x_170_; lean_object* v___x_171_; 
v_a_169_ = lean_ctor_get(v_x_155_, 0);
v___x_170_ = l_Int_Internal_Linear_Expr_denote(v_ctx_154_, v_a_169_);
v___x_171_ = lean_int_neg(v___x_170_);
lean_dec(v___x_170_);
return v___x_171_;
}
case 5:
{
lean_object* v_k_172_; lean_object* v_a_173_; lean_object* v___x_174_; lean_object* v___x_175_; 
v_k_172_ = lean_ctor_get(v_x_155_, 0);
v_a_173_ = lean_ctor_get(v_x_155_, 1);
v___x_174_ = l_Int_Internal_Linear_Expr_denote(v_ctx_154_, v_a_173_);
v___x_175_ = lean_int_mul(v_k_172_, v___x_174_);
lean_dec(v___x_174_);
return v___x_175_;
}
default: 
{
lean_object* v_a_176_; lean_object* v_k_177_; lean_object* v___x_178_; lean_object* v___x_179_; 
v_a_176_ = lean_ctor_get(v_x_155_, 0);
v_k_177_ = lean_ctor_get(v_x_155_, 1);
v___x_178_ = l_Int_Internal_Linear_Expr_denote(v_ctx_154_, v_a_176_);
v___x_179_ = lean_int_mul(v___x_178_, v_k_177_);
lean_dec(v___x_178_);
return v___x_179_;
}
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_denote___boxed(lean_object* v_ctx_180_, lean_object* v_x_181_){
_start:
{
lean_object* v_res_182_; 
v_res_182_ = l_Int_Internal_Linear_Expr_denote(v_ctx_180_, v_x_181_);
lean_dec_ref(v_x_181_);
lean_dec_ref(v_ctx_180_);
return v_res_182_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_ctorIdx___impl(lean_object* v_x_183_){
_start:
{
lean_object* v___x_184_; 
v___x_184_ = lean_obj_tag_nat(v_x_183_);
return v___x_184_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_ctorIdx___impl___boxed(lean_object* v_x_185_){
_start:
{
lean_object* v_res_186_; 
v_res_186_ = l_Int_Internal_Linear_Poly_ctorIdx___impl(v_x_185_);
lean_dec_ref(v_x_185_);
return v_res_186_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_ctorElim___redArg(lean_object* v_t_187_, lean_object* v_k_188_){
_start:
{
if (lean_obj_tag(v_t_187_) == 0)
{
lean_object* v_k_189_; lean_object* v___x_190_; 
v_k_189_ = lean_ctor_get(v_t_187_, 0);
lean_inc(v_k_189_);
lean_dec_ref_known(v_t_187_, 1);
v___x_190_ = lean_apply_1(v_k_188_, v_k_189_);
return v___x_190_;
}
else
{
lean_object* v_k_191_; lean_object* v_v_192_; lean_object* v_p_193_; lean_object* v___x_194_; 
v_k_191_ = lean_ctor_get(v_t_187_, 0);
lean_inc(v_k_191_);
v_v_192_ = lean_ctor_get(v_t_187_, 1);
lean_inc(v_v_192_);
v_p_193_ = lean_ctor_get(v_t_187_, 2);
lean_inc_ref(v_p_193_);
lean_dec_ref_known(v_t_187_, 3);
v___x_194_ = lean_apply_3(v_k_188_, v_k_191_, v_v_192_, v_p_193_);
return v___x_194_;
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_ctorElim(lean_object* v_motive_195_, lean_object* v_ctorIdx_196_, lean_object* v_t_197_, lean_object* v_h_198_, lean_object* v_k_199_){
_start:
{
lean_object* v___x_200_; 
v___x_200_ = l_Int_Internal_Linear_Poly_ctorElim___redArg(v_t_197_, v_k_199_);
return v___x_200_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_ctorElim___boxed(lean_object* v_motive_201_, lean_object* v_ctorIdx_202_, lean_object* v_t_203_, lean_object* v_h_204_, lean_object* v_k_205_){
_start:
{
lean_object* v_res_206_; 
v_res_206_ = l_Int_Internal_Linear_Poly_ctorElim(v_motive_201_, v_ctorIdx_202_, v_t_203_, v_h_204_, v_k_205_);
lean_dec(v_ctorIdx_202_);
return v_res_206_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_num_elim___redArg(lean_object* v_t_207_, lean_object* v_num_208_){
_start:
{
lean_object* v___x_209_; 
v___x_209_ = l_Int_Internal_Linear_Poly_ctorElim___redArg(v_t_207_, v_num_208_);
return v___x_209_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_num_elim(lean_object* v_motive_210_, lean_object* v_t_211_, lean_object* v_h_212_, lean_object* v_num_213_){
_start:
{
lean_object* v___x_214_; 
v___x_214_ = l_Int_Internal_Linear_Poly_ctorElim___redArg(v_t_211_, v_num_213_);
return v___x_214_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_add_elim___redArg(lean_object* v_t_215_, lean_object* v_add_216_){
_start:
{
lean_object* v___x_217_; 
v___x_217_ = l_Int_Internal_Linear_Poly_ctorElim___redArg(v_t_215_, v_add_216_);
return v___x_217_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_add_elim(lean_object* v_motive_218_, lean_object* v_t_219_, lean_object* v_h_220_, lean_object* v_add_221_){
_start:
{
lean_object* v___x_222_; 
v___x_222_ = l_Int_Internal_Linear_Poly_ctorElim___redArg(v_t_219_, v_add_221_);
return v___x_222_;
}
}
LEAN_EXPORT uint8_t l_Int_Internal_Linear_instBEqPoly_beq(lean_object* v_x_223_, lean_object* v_x_224_){
_start:
{
if (lean_obj_tag(v_x_223_) == 0)
{
if (lean_obj_tag(v_x_224_) == 0)
{
lean_object* v_k_225_; lean_object* v_k_226_; uint8_t v___x_227_; 
v_k_225_ = lean_ctor_get(v_x_223_, 0);
v_k_226_ = lean_ctor_get(v_x_224_, 0);
v___x_227_ = lean_int_dec_eq(v_k_225_, v_k_226_);
return v___x_227_;
}
else
{
uint8_t v___x_228_; 
v___x_228_ = 0;
return v___x_228_;
}
}
else
{
if (lean_obj_tag(v_x_224_) == 0)
{
uint8_t v___x_229_; 
v___x_229_ = 0;
return v___x_229_;
}
else
{
lean_object* v_k_230_; lean_object* v_v_231_; lean_object* v_p_232_; lean_object* v_k_233_; lean_object* v_v_234_; lean_object* v_p_235_; uint8_t v___x_236_; 
v_k_230_ = lean_ctor_get(v_x_223_, 0);
v_v_231_ = lean_ctor_get(v_x_223_, 1);
v_p_232_ = lean_ctor_get(v_x_223_, 2);
v_k_233_ = lean_ctor_get(v_x_224_, 0);
v_v_234_ = lean_ctor_get(v_x_224_, 1);
v_p_235_ = lean_ctor_get(v_x_224_, 2);
v___x_236_ = lean_int_dec_eq(v_k_230_, v_k_233_);
if (v___x_236_ == 0)
{
return v___x_236_;
}
else
{
uint8_t v___x_237_; 
v___x_237_ = lean_nat_dec_eq(v_v_231_, v_v_234_);
if (v___x_237_ == 0)
{
return v___x_237_;
}
else
{
v_x_223_ = v_p_232_;
v_x_224_ = v_p_235_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_instBEqPoly_beq___boxed(lean_object* v_x_239_, lean_object* v_x_240_){
_start:
{
uint8_t v_res_241_; lean_object* v_r_242_; 
v_res_241_ = l_Int_Internal_Linear_instBEqPoly_beq(v_x_239_, v_x_240_);
lean_dec_ref(v_x_240_);
lean_dec_ref(v_x_239_);
v_r_242_ = lean_box(v_res_241_);
return v_r_242_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Linear_0__Int_Internal_Linear_instBEqPoly_beq_match__1_splitter___redArg(lean_object* v_x_245_, lean_object* v_x_246_, lean_object* v_h__1_247_, lean_object* v_h__2_248_, lean_object* v_h__3_249_){
_start:
{
if (lean_obj_tag(v_x_245_) == 0)
{
lean_dec(v_h__2_248_);
if (lean_obj_tag(v_x_246_) == 0)
{
lean_object* v_k_250_; lean_object* v_k_251_; lean_object* v___x_252_; 
lean_dec(v_h__3_249_);
v_k_250_ = lean_ctor_get(v_x_245_, 0);
lean_inc(v_k_250_);
lean_dec_ref_known(v_x_245_, 1);
v_k_251_ = lean_ctor_get(v_x_246_, 0);
lean_inc(v_k_251_);
lean_dec_ref_known(v_x_246_, 1);
v___x_252_ = lean_apply_2(v_h__1_247_, v_k_250_, v_k_251_);
return v___x_252_;
}
else
{
lean_object* v___x_253_; 
lean_dec(v_h__1_247_);
v___x_253_ = lean_apply_4(v_h__3_249_, v_x_245_, v_x_246_, lean_box(0), lean_box(0));
return v___x_253_;
}
}
else
{
lean_dec(v_h__1_247_);
if (lean_obj_tag(v_x_246_) == 0)
{
lean_object* v___x_254_; 
lean_dec(v_h__2_248_);
v___x_254_ = lean_apply_4(v_h__3_249_, v_x_245_, v_x_246_, lean_box(0), lean_box(0));
return v___x_254_;
}
else
{
lean_object* v_k_255_; lean_object* v_v_256_; lean_object* v_p_257_; lean_object* v_k_258_; lean_object* v_v_259_; lean_object* v_p_260_; lean_object* v___x_261_; 
lean_dec(v_h__3_249_);
v_k_255_ = lean_ctor_get(v_x_245_, 0);
lean_inc(v_k_255_);
v_v_256_ = lean_ctor_get(v_x_245_, 1);
lean_inc(v_v_256_);
v_p_257_ = lean_ctor_get(v_x_245_, 2);
lean_inc_ref(v_p_257_);
lean_dec_ref_known(v_x_245_, 3);
v_k_258_ = lean_ctor_get(v_x_246_, 0);
lean_inc(v_k_258_);
v_v_259_ = lean_ctor_get(v_x_246_, 1);
lean_inc(v_v_259_);
v_p_260_ = lean_ctor_get(v_x_246_, 2);
lean_inc_ref(v_p_260_);
lean_dec_ref_known(v_x_246_, 3);
v___x_261_ = lean_apply_6(v_h__2_248_, v_k_255_, v_v_256_, v_p_257_, v_k_258_, v_v_259_, v_p_260_);
return v___x_261_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Linear_0__Int_Internal_Linear_instBEqPoly_beq_match__1_splitter(lean_object* v_motive_262_, lean_object* v_x_263_, lean_object* v_x_264_, lean_object* v_h__1_265_, lean_object* v_h__2_266_, lean_object* v_h__3_267_){
_start:
{
if (lean_obj_tag(v_x_263_) == 0)
{
lean_dec(v_h__2_266_);
if (lean_obj_tag(v_x_264_) == 0)
{
lean_object* v_k_268_; lean_object* v_k_269_; lean_object* v___x_270_; 
lean_dec(v_h__3_267_);
v_k_268_ = lean_ctor_get(v_x_263_, 0);
lean_inc(v_k_268_);
lean_dec_ref_known(v_x_263_, 1);
v_k_269_ = lean_ctor_get(v_x_264_, 0);
lean_inc(v_k_269_);
lean_dec_ref_known(v_x_264_, 1);
v___x_270_ = lean_apply_2(v_h__1_265_, v_k_268_, v_k_269_);
return v___x_270_;
}
else
{
lean_object* v___x_271_; 
lean_dec(v_h__1_265_);
v___x_271_ = lean_apply_4(v_h__3_267_, v_x_263_, v_x_264_, lean_box(0), lean_box(0));
return v___x_271_;
}
}
else
{
lean_dec(v_h__1_265_);
if (lean_obj_tag(v_x_264_) == 0)
{
lean_object* v___x_272_; 
lean_dec(v_h__2_266_);
v___x_272_ = lean_apply_4(v_h__3_267_, v_x_263_, v_x_264_, lean_box(0), lean_box(0));
return v___x_272_;
}
else
{
lean_object* v_k_273_; lean_object* v_v_274_; lean_object* v_p_275_; lean_object* v_k_276_; lean_object* v_v_277_; lean_object* v_p_278_; lean_object* v___x_279_; 
lean_dec(v_h__3_267_);
v_k_273_ = lean_ctor_get(v_x_263_, 0);
lean_inc(v_k_273_);
v_v_274_ = lean_ctor_get(v_x_263_, 1);
lean_inc(v_v_274_);
v_p_275_ = lean_ctor_get(v_x_263_, 2);
lean_inc_ref(v_p_275_);
lean_dec_ref_known(v_x_263_, 3);
v_k_276_ = lean_ctor_get(v_x_264_, 0);
lean_inc(v_k_276_);
v_v_277_ = lean_ctor_get(v_x_264_, 1);
lean_inc(v_v_277_);
v_p_278_ = lean_ctor_get(v_x_264_, 2);
lean_inc_ref(v_p_278_);
lean_dec_ref_known(v_x_264_, 3);
v___x_279_ = lean_apply_6(v_h__2_266_, v_k_273_, v_v_274_, v_p_275_, v_k_276_, v_v_277_, v_p_278_);
return v___x_279_;
}
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_denote(lean_object* v_ctx_280_, lean_object* v_p_281_){
_start:
{
if (lean_obj_tag(v_p_281_) == 0)
{
lean_object* v_k_282_; 
v_k_282_ = lean_ctor_get(v_p_281_, 0);
lean_inc(v_k_282_);
return v_k_282_;
}
else
{
lean_object* v_k_283_; lean_object* v_v_284_; lean_object* v_p_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; 
v_k_283_ = lean_ctor_get(v_p_281_, 0);
v_v_284_ = lean_ctor_get(v_p_281_, 1);
v_p_285_ = lean_ctor_get(v_p_281_, 2);
v___x_286_ = l_Lean_RArray_getImpl___redArg(v_ctx_280_, v_v_284_);
v___x_287_ = lean_int_mul(v_k_283_, v___x_286_);
lean_dec(v___x_286_);
v___x_288_ = l_Int_Internal_Linear_Poly_denote(v_ctx_280_, v_p_285_);
v___x_289_ = lean_int_add(v___x_287_, v___x_288_);
lean_dec(v___x_288_);
lean_dec(v___x_287_);
return v___x_289_;
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_denote___boxed(lean_object* v_ctx_290_, lean_object* v_p_291_){
_start:
{
lean_object* v_res_292_; 
v_res_292_ = l_Int_Internal_Linear_Poly_denote(v_ctx_290_, v_p_291_);
lean_dec_ref(v_p_291_);
lean_dec_ref(v_ctx_290_);
return v_res_292_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_addConst(lean_object* v_p_293_, lean_object* v_k_294_){
_start:
{
if (lean_obj_tag(v_p_293_) == 0)
{
lean_object* v_k_295_; lean_object* v___x_297_; uint8_t v_isShared_298_; uint8_t v_isSharedCheck_303_; 
v_k_295_ = lean_ctor_get(v_p_293_, 0);
v_isSharedCheck_303_ = !lean_is_exclusive(v_p_293_);
if (v_isSharedCheck_303_ == 0)
{
v___x_297_ = v_p_293_;
v_isShared_298_ = v_isSharedCheck_303_;
goto v_resetjp_296_;
}
else
{
lean_inc(v_k_295_);
lean_dec(v_p_293_);
v___x_297_ = lean_box(0);
v_isShared_298_ = v_isSharedCheck_303_;
goto v_resetjp_296_;
}
v_resetjp_296_:
{
lean_object* v___x_299_; lean_object* v___x_301_; 
v___x_299_ = lean_int_add(v_k_294_, v_k_295_);
lean_dec(v_k_295_);
if (v_isShared_298_ == 0)
{
lean_ctor_set(v___x_297_, 0, v___x_299_);
v___x_301_ = v___x_297_;
goto v_reusejp_300_;
}
else
{
lean_object* v_reuseFailAlloc_302_; 
v_reuseFailAlloc_302_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_302_, 0, v___x_299_);
v___x_301_ = v_reuseFailAlloc_302_;
goto v_reusejp_300_;
}
v_reusejp_300_:
{
return v___x_301_;
}
}
}
else
{
lean_object* v_k_304_; lean_object* v_v_305_; lean_object* v_p_306_; lean_object* v___x_308_; uint8_t v_isShared_309_; uint8_t v_isSharedCheck_314_; 
v_k_304_ = lean_ctor_get(v_p_293_, 0);
v_v_305_ = lean_ctor_get(v_p_293_, 1);
v_p_306_ = lean_ctor_get(v_p_293_, 2);
v_isSharedCheck_314_ = !lean_is_exclusive(v_p_293_);
if (v_isSharedCheck_314_ == 0)
{
v___x_308_ = v_p_293_;
v_isShared_309_ = v_isSharedCheck_314_;
goto v_resetjp_307_;
}
else
{
lean_inc(v_p_306_);
lean_inc(v_v_305_);
lean_inc(v_k_304_);
lean_dec(v_p_293_);
v___x_308_ = lean_box(0);
v_isShared_309_ = v_isSharedCheck_314_;
goto v_resetjp_307_;
}
v_resetjp_307_:
{
lean_object* v___x_310_; lean_object* v___x_312_; 
v___x_310_ = l_Int_Internal_Linear_Poly_addConst(v_p_306_, v_k_294_);
if (v_isShared_309_ == 0)
{
lean_ctor_set(v___x_308_, 2, v___x_310_);
v___x_312_ = v___x_308_;
goto v_reusejp_311_;
}
else
{
lean_object* v_reuseFailAlloc_313_; 
v_reuseFailAlloc_313_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_313_, 0, v_k_304_);
lean_ctor_set(v_reuseFailAlloc_313_, 1, v_v_305_);
lean_ctor_set(v_reuseFailAlloc_313_, 2, v___x_310_);
v___x_312_ = v_reuseFailAlloc_313_;
goto v_reusejp_311_;
}
v_reusejp_311_:
{
return v___x_312_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_addConst___boxed(lean_object* v_p_315_, lean_object* v_k_316_){
_start:
{
lean_object* v_res_317_; 
v_res_317_ = l_Int_Internal_Linear_Poly_addConst(v_p_315_, v_k_316_);
lean_dec(v_k_316_);
return v_res_317_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_insert(lean_object* v_k_318_, lean_object* v_v_319_, lean_object* v_p_320_){
_start:
{
if (lean_obj_tag(v_p_320_) == 0)
{
lean_object* v___x_321_; 
v___x_321_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_321_, 0, v_k_318_);
lean_ctor_set(v___x_321_, 1, v_v_319_);
lean_ctor_set(v___x_321_, 2, v_p_320_);
return v___x_321_;
}
else
{
lean_object* v_k_322_; lean_object* v_v_323_; lean_object* v_p_324_; uint8_t v___x_325_; 
v_k_322_ = lean_ctor_get(v_p_320_, 0);
v_v_323_ = lean_ctor_get(v_p_320_, 1);
v_p_324_ = lean_ctor_get(v_p_320_, 2);
v___x_325_ = l_Nat_blt(v_v_323_, v_v_319_);
if (v___x_325_ == 0)
{
lean_object* v___x_327_; uint8_t v_isShared_328_; uint8_t v_isSharedCheck_340_; 
lean_inc_ref(v_p_324_);
lean_inc(v_v_323_);
lean_inc(v_k_322_);
v_isSharedCheck_340_ = !lean_is_exclusive(v_p_320_);
if (v_isSharedCheck_340_ == 0)
{
lean_object* v_unused_341_; lean_object* v_unused_342_; lean_object* v_unused_343_; 
v_unused_341_ = lean_ctor_get(v_p_320_, 2);
lean_dec(v_unused_341_);
v_unused_342_ = lean_ctor_get(v_p_320_, 1);
lean_dec(v_unused_342_);
v_unused_343_ = lean_ctor_get(v_p_320_, 0);
lean_dec(v_unused_343_);
v___x_327_ = v_p_320_;
v_isShared_328_ = v_isSharedCheck_340_;
goto v_resetjp_326_;
}
else
{
lean_dec(v_p_320_);
v___x_327_ = lean_box(0);
v_isShared_328_ = v_isSharedCheck_340_;
goto v_resetjp_326_;
}
v_resetjp_326_:
{
uint8_t v___x_329_; 
v___x_329_ = lean_nat_dec_eq(v_v_319_, v_v_323_);
if (v___x_329_ == 0)
{
lean_object* v___x_330_; lean_object* v___x_332_; 
v___x_330_ = l_Int_Internal_Linear_Poly_insert(v_k_318_, v_v_319_, v_p_324_);
if (v_isShared_328_ == 0)
{
lean_ctor_set(v___x_327_, 2, v___x_330_);
v___x_332_ = v___x_327_;
goto v_reusejp_331_;
}
else
{
lean_object* v_reuseFailAlloc_333_; 
v_reuseFailAlloc_333_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_333_, 0, v_k_322_);
lean_ctor_set(v_reuseFailAlloc_333_, 1, v_v_323_);
lean_ctor_set(v_reuseFailAlloc_333_, 2, v___x_330_);
v___x_332_ = v_reuseFailAlloc_333_;
goto v_reusejp_331_;
}
v_reusejp_331_:
{
return v___x_332_;
}
}
else
{
lean_object* v___x_334_; lean_object* v___x_335_; uint8_t v___x_336_; 
lean_dec(v_v_319_);
v___x_334_ = lean_int_add(v_k_318_, v_k_322_);
lean_dec(v_k_322_);
lean_dec(v_k_318_);
v___x_335_ = lean_obj_once(&l_Int_Internal_Linear_instInhabitedExpr_default___closed__0, &l_Int_Internal_Linear_instInhabitedExpr_default___closed__0_once, _init_l_Int_Internal_Linear_instInhabitedExpr_default___closed__0);
v___x_336_ = lean_int_dec_eq(v___x_334_, v___x_335_);
if (v___x_336_ == 0)
{
lean_object* v___x_338_; 
if (v_isShared_328_ == 0)
{
lean_ctor_set(v___x_327_, 0, v___x_334_);
v___x_338_ = v___x_327_;
goto v_reusejp_337_;
}
else
{
lean_object* v_reuseFailAlloc_339_; 
v_reuseFailAlloc_339_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_339_, 0, v___x_334_);
lean_ctor_set(v_reuseFailAlloc_339_, 1, v_v_323_);
lean_ctor_set(v_reuseFailAlloc_339_, 2, v_p_324_);
v___x_338_ = v_reuseFailAlloc_339_;
goto v_reusejp_337_;
}
v_reusejp_337_:
{
return v___x_338_;
}
}
else
{
lean_dec(v___x_334_);
lean_del_object(v___x_327_);
lean_dec(v_v_323_);
return v_p_324_;
}
}
}
}
else
{
lean_object* v___x_344_; 
v___x_344_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_344_, 0, v_k_318_);
lean_ctor_set(v___x_344_, 1, v_v_319_);
lean_ctor_set(v___x_344_, 2, v_p_320_);
return v___x_344_;
}
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_norm(lean_object* v_p_345_){
_start:
{
if (lean_obj_tag(v_p_345_) == 0)
{
return v_p_345_;
}
else
{
lean_object* v_k_346_; lean_object* v_v_347_; lean_object* v_p_348_; lean_object* v___x_349_; lean_object* v___x_350_; 
v_k_346_ = lean_ctor_get(v_p_345_, 0);
lean_inc(v_k_346_);
v_v_347_ = lean_ctor_get(v_p_345_, 1);
lean_inc(v_v_347_);
v_p_348_ = lean_ctor_get(v_p_345_, 2);
lean_inc_ref(v_p_348_);
lean_dec_ref_known(v_p_345_, 3);
v___x_349_ = l_Int_Internal_Linear_Poly_norm(v_p_348_);
v___x_350_ = l_Int_Internal_Linear_Poly_insert(v_k_346_, v_v_347_, v___x_349_);
return v___x_350_;
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_append(lean_object* v_p_u2081_351_, lean_object* v_p_u2082_352_){
_start:
{
if (lean_obj_tag(v_p_u2081_351_) == 0)
{
lean_object* v_k_353_; lean_object* v___x_354_; 
v_k_353_ = lean_ctor_get(v_p_u2081_351_, 0);
lean_inc(v_k_353_);
lean_dec_ref_known(v_p_u2081_351_, 1);
v___x_354_ = l_Int_Internal_Linear_Poly_addConst(v_p_u2082_352_, v_k_353_);
lean_dec(v_k_353_);
return v___x_354_;
}
else
{
lean_object* v_k_355_; lean_object* v_v_356_; lean_object* v_p_357_; lean_object* v___x_359_; uint8_t v_isShared_360_; uint8_t v_isSharedCheck_365_; 
v_k_355_ = lean_ctor_get(v_p_u2081_351_, 0);
v_v_356_ = lean_ctor_get(v_p_u2081_351_, 1);
v_p_357_ = lean_ctor_get(v_p_u2081_351_, 2);
v_isSharedCheck_365_ = !lean_is_exclusive(v_p_u2081_351_);
if (v_isSharedCheck_365_ == 0)
{
v___x_359_ = v_p_u2081_351_;
v_isShared_360_ = v_isSharedCheck_365_;
goto v_resetjp_358_;
}
else
{
lean_inc(v_p_357_);
lean_inc(v_v_356_);
lean_inc(v_k_355_);
lean_dec(v_p_u2081_351_);
v___x_359_ = lean_box(0);
v_isShared_360_ = v_isSharedCheck_365_;
goto v_resetjp_358_;
}
v_resetjp_358_:
{
lean_object* v___x_361_; lean_object* v___x_363_; 
v___x_361_ = l_Int_Internal_Linear_Poly_append(v_p_357_, v_p_u2082_352_);
if (v_isShared_360_ == 0)
{
lean_ctor_set(v___x_359_, 2, v___x_361_);
v___x_363_ = v___x_359_;
goto v_reusejp_362_;
}
else
{
lean_object* v_reuseFailAlloc_364_; 
v_reuseFailAlloc_364_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_364_, 0, v_k_355_);
lean_ctor_set(v_reuseFailAlloc_364_, 1, v_v_356_);
lean_ctor_set(v_reuseFailAlloc_364_, 2, v___x_361_);
v___x_363_ = v_reuseFailAlloc_364_;
goto v_reusejp_362_;
}
v_reusejp_362_:
{
return v___x_363_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_combine_x27(lean_object* v_fuel_366_, lean_object* v_p_u2081_367_, lean_object* v_p_u2082_368_){
_start:
{
lean_object* v_zero_369_; uint8_t v_isZero_370_; 
v_zero_369_ = lean_unsigned_to_nat(0u);
v_isZero_370_ = lean_nat_dec_eq(v_fuel_366_, v_zero_369_);
if (v_isZero_370_ == 1)
{
lean_object* v___x_371_; 
lean_dec(v_fuel_366_);
v___x_371_ = l_Int_Internal_Linear_Poly_append(v_p_u2081_367_, v_p_u2082_368_);
return v___x_371_;
}
else
{
lean_object* v_one_372_; lean_object* v_n_373_; 
v_one_372_ = lean_unsigned_to_nat(1u);
v_n_373_ = lean_nat_sub(v_fuel_366_, v_one_372_);
lean_dec(v_fuel_366_);
if (lean_obj_tag(v_p_u2081_367_) == 0)
{
if (lean_obj_tag(v_p_u2082_368_) == 0)
{
lean_object* v_k_374_; lean_object* v_k_375_; lean_object* v___x_377_; uint8_t v_isShared_378_; uint8_t v_isSharedCheck_383_; 
lean_dec(v_n_373_);
v_k_374_ = lean_ctor_get(v_p_u2081_367_, 0);
lean_inc(v_k_374_);
lean_dec_ref_known(v_p_u2081_367_, 1);
v_k_375_ = lean_ctor_get(v_p_u2082_368_, 0);
v_isSharedCheck_383_ = !lean_is_exclusive(v_p_u2082_368_);
if (v_isSharedCheck_383_ == 0)
{
v___x_377_ = v_p_u2082_368_;
v_isShared_378_ = v_isSharedCheck_383_;
goto v_resetjp_376_;
}
else
{
lean_inc(v_k_375_);
lean_dec(v_p_u2082_368_);
v___x_377_ = lean_box(0);
v_isShared_378_ = v_isSharedCheck_383_;
goto v_resetjp_376_;
}
v_resetjp_376_:
{
lean_object* v___x_379_; lean_object* v___x_381_; 
v___x_379_ = lean_int_add(v_k_374_, v_k_375_);
lean_dec(v_k_375_);
lean_dec(v_k_374_);
if (v_isShared_378_ == 0)
{
lean_ctor_set(v___x_377_, 0, v___x_379_);
v___x_381_ = v___x_377_;
goto v_reusejp_380_;
}
else
{
lean_object* v_reuseFailAlloc_382_; 
v_reuseFailAlloc_382_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_382_, 0, v___x_379_);
v___x_381_ = v_reuseFailAlloc_382_;
goto v_reusejp_380_;
}
v_reusejp_380_:
{
return v___x_381_;
}
}
}
else
{
lean_object* v_k_384_; lean_object* v_v_385_; lean_object* v_p_386_; lean_object* v___x_388_; uint8_t v_isShared_389_; uint8_t v_isSharedCheck_394_; 
v_k_384_ = lean_ctor_get(v_p_u2082_368_, 0);
v_v_385_ = lean_ctor_get(v_p_u2082_368_, 1);
v_p_386_ = lean_ctor_get(v_p_u2082_368_, 2);
v_isSharedCheck_394_ = !lean_is_exclusive(v_p_u2082_368_);
if (v_isSharedCheck_394_ == 0)
{
v___x_388_ = v_p_u2082_368_;
v_isShared_389_ = v_isSharedCheck_394_;
goto v_resetjp_387_;
}
else
{
lean_inc(v_p_386_);
lean_inc(v_v_385_);
lean_inc(v_k_384_);
lean_dec(v_p_u2082_368_);
v___x_388_ = lean_box(0);
v_isShared_389_ = v_isSharedCheck_394_;
goto v_resetjp_387_;
}
v_resetjp_387_:
{
lean_object* v___x_390_; lean_object* v___x_392_; 
v___x_390_ = l_Int_Internal_Linear_Poly_combine_x27(v_n_373_, v_p_u2081_367_, v_p_386_);
if (v_isShared_389_ == 0)
{
lean_ctor_set(v___x_388_, 2, v___x_390_);
v___x_392_ = v___x_388_;
goto v_reusejp_391_;
}
else
{
lean_object* v_reuseFailAlloc_393_; 
v_reuseFailAlloc_393_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_393_, 0, v_k_384_);
lean_ctor_set(v_reuseFailAlloc_393_, 1, v_v_385_);
lean_ctor_set(v_reuseFailAlloc_393_, 2, v___x_390_);
v___x_392_ = v_reuseFailAlloc_393_;
goto v_reusejp_391_;
}
v_reusejp_391_:
{
return v___x_392_;
}
}
}
}
else
{
if (lean_obj_tag(v_p_u2082_368_) == 0)
{
lean_object* v_k_395_; lean_object* v_v_396_; lean_object* v_p_397_; lean_object* v___x_399_; uint8_t v_isShared_400_; uint8_t v_isSharedCheck_405_; 
v_k_395_ = lean_ctor_get(v_p_u2081_367_, 0);
v_v_396_ = lean_ctor_get(v_p_u2081_367_, 1);
v_p_397_ = lean_ctor_get(v_p_u2081_367_, 2);
v_isSharedCheck_405_ = !lean_is_exclusive(v_p_u2081_367_);
if (v_isSharedCheck_405_ == 0)
{
v___x_399_ = v_p_u2081_367_;
v_isShared_400_ = v_isSharedCheck_405_;
goto v_resetjp_398_;
}
else
{
lean_inc(v_p_397_);
lean_inc(v_v_396_);
lean_inc(v_k_395_);
lean_dec(v_p_u2081_367_);
v___x_399_ = lean_box(0);
v_isShared_400_ = v_isSharedCheck_405_;
goto v_resetjp_398_;
}
v_resetjp_398_:
{
lean_object* v___x_401_; lean_object* v___x_403_; 
v___x_401_ = l_Int_Internal_Linear_Poly_combine_x27(v_n_373_, v_p_397_, v_p_u2082_368_);
if (v_isShared_400_ == 0)
{
lean_ctor_set(v___x_399_, 2, v___x_401_);
v___x_403_ = v___x_399_;
goto v_reusejp_402_;
}
else
{
lean_object* v_reuseFailAlloc_404_; 
v_reuseFailAlloc_404_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_404_, 0, v_k_395_);
lean_ctor_set(v_reuseFailAlloc_404_, 1, v_v_396_);
lean_ctor_set(v_reuseFailAlloc_404_, 2, v___x_401_);
v___x_403_ = v_reuseFailAlloc_404_;
goto v_reusejp_402_;
}
v_reusejp_402_:
{
return v___x_403_;
}
}
}
else
{
lean_object* v_k_406_; lean_object* v_v_407_; lean_object* v_p_408_; lean_object* v_k_409_; lean_object* v_v_410_; lean_object* v_p_411_; uint8_t v___x_412_; 
v_k_406_ = lean_ctor_get(v_p_u2081_367_, 0);
v_v_407_ = lean_ctor_get(v_p_u2081_367_, 1);
v_p_408_ = lean_ctor_get(v_p_u2081_367_, 2);
v_k_409_ = lean_ctor_get(v_p_u2082_368_, 0);
v_v_410_ = lean_ctor_get(v_p_u2082_368_, 1);
v_p_411_ = lean_ctor_get(v_p_u2082_368_, 2);
v___x_412_ = lean_nat_dec_eq(v_v_407_, v_v_410_);
if (v___x_412_ == 0)
{
uint8_t v___x_413_; 
v___x_413_ = l_Nat_blt(v_v_410_, v_v_407_);
if (v___x_413_ == 0)
{
lean_object* v___x_415_; uint8_t v_isShared_416_; uint8_t v_isSharedCheck_421_; 
lean_inc_ref(v_p_411_);
lean_inc(v_v_410_);
lean_inc(v_k_409_);
v_isSharedCheck_421_ = !lean_is_exclusive(v_p_u2082_368_);
if (v_isSharedCheck_421_ == 0)
{
lean_object* v_unused_422_; lean_object* v_unused_423_; lean_object* v_unused_424_; 
v_unused_422_ = lean_ctor_get(v_p_u2082_368_, 2);
lean_dec(v_unused_422_);
v_unused_423_ = lean_ctor_get(v_p_u2082_368_, 1);
lean_dec(v_unused_423_);
v_unused_424_ = lean_ctor_get(v_p_u2082_368_, 0);
lean_dec(v_unused_424_);
v___x_415_ = v_p_u2082_368_;
v_isShared_416_ = v_isSharedCheck_421_;
goto v_resetjp_414_;
}
else
{
lean_dec(v_p_u2082_368_);
v___x_415_ = lean_box(0);
v_isShared_416_ = v_isSharedCheck_421_;
goto v_resetjp_414_;
}
v_resetjp_414_:
{
lean_object* v___x_417_; lean_object* v___x_419_; 
v___x_417_ = l_Int_Internal_Linear_Poly_combine_x27(v_n_373_, v_p_u2081_367_, v_p_411_);
if (v_isShared_416_ == 0)
{
lean_ctor_set(v___x_415_, 2, v___x_417_);
v___x_419_ = v___x_415_;
goto v_reusejp_418_;
}
else
{
lean_object* v_reuseFailAlloc_420_; 
v_reuseFailAlloc_420_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_420_, 0, v_k_409_);
lean_ctor_set(v_reuseFailAlloc_420_, 1, v_v_410_);
lean_ctor_set(v_reuseFailAlloc_420_, 2, v___x_417_);
v___x_419_ = v_reuseFailAlloc_420_;
goto v_reusejp_418_;
}
v_reusejp_418_:
{
return v___x_419_;
}
}
}
else
{
lean_object* v___x_426_; uint8_t v_isShared_427_; uint8_t v_isSharedCheck_432_; 
lean_inc_ref(v_p_408_);
lean_inc(v_v_407_);
lean_inc(v_k_406_);
v_isSharedCheck_432_ = !lean_is_exclusive(v_p_u2081_367_);
if (v_isSharedCheck_432_ == 0)
{
lean_object* v_unused_433_; lean_object* v_unused_434_; lean_object* v_unused_435_; 
v_unused_433_ = lean_ctor_get(v_p_u2081_367_, 2);
lean_dec(v_unused_433_);
v_unused_434_ = lean_ctor_get(v_p_u2081_367_, 1);
lean_dec(v_unused_434_);
v_unused_435_ = lean_ctor_get(v_p_u2081_367_, 0);
lean_dec(v_unused_435_);
v___x_426_ = v_p_u2081_367_;
v_isShared_427_ = v_isSharedCheck_432_;
goto v_resetjp_425_;
}
else
{
lean_dec(v_p_u2081_367_);
v___x_426_ = lean_box(0);
v_isShared_427_ = v_isSharedCheck_432_;
goto v_resetjp_425_;
}
v_resetjp_425_:
{
lean_object* v___x_428_; lean_object* v___x_430_; 
v___x_428_ = l_Int_Internal_Linear_Poly_combine_x27(v_n_373_, v_p_408_, v_p_u2082_368_);
if (v_isShared_427_ == 0)
{
lean_ctor_set(v___x_426_, 2, v___x_428_);
v___x_430_ = v___x_426_;
goto v_reusejp_429_;
}
else
{
lean_object* v_reuseFailAlloc_431_; 
v_reuseFailAlloc_431_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_431_, 0, v_k_406_);
lean_ctor_set(v_reuseFailAlloc_431_, 1, v_v_407_);
lean_ctor_set(v_reuseFailAlloc_431_, 2, v___x_428_);
v___x_430_ = v_reuseFailAlloc_431_;
goto v_reusejp_429_;
}
v_reusejp_429_:
{
return v___x_430_;
}
}
}
}
else
{
lean_object* v___x_437_; uint8_t v_isShared_438_; uint8_t v_isSharedCheck_447_; 
lean_inc_ref(v_p_411_);
lean_inc(v_k_409_);
lean_inc_ref(v_p_408_);
lean_inc(v_v_407_);
lean_inc(v_k_406_);
lean_dec_ref_known(v_p_u2081_367_, 3);
v_isSharedCheck_447_ = !lean_is_exclusive(v_p_u2082_368_);
if (v_isSharedCheck_447_ == 0)
{
lean_object* v_unused_448_; lean_object* v_unused_449_; lean_object* v_unused_450_; 
v_unused_448_ = lean_ctor_get(v_p_u2082_368_, 2);
lean_dec(v_unused_448_);
v_unused_449_ = lean_ctor_get(v_p_u2082_368_, 1);
lean_dec(v_unused_449_);
v_unused_450_ = lean_ctor_get(v_p_u2082_368_, 0);
lean_dec(v_unused_450_);
v___x_437_ = v_p_u2082_368_;
v_isShared_438_ = v_isSharedCheck_447_;
goto v_resetjp_436_;
}
else
{
lean_dec(v_p_u2082_368_);
v___x_437_ = lean_box(0);
v_isShared_438_ = v_isSharedCheck_447_;
goto v_resetjp_436_;
}
v_resetjp_436_:
{
lean_object* v_a_439_; lean_object* v___x_440_; uint8_t v___x_441_; 
v_a_439_ = lean_int_add(v_k_406_, v_k_409_);
lean_dec(v_k_409_);
lean_dec(v_k_406_);
v___x_440_ = lean_obj_once(&l_Int_Internal_Linear_instInhabitedExpr_default___closed__0, &l_Int_Internal_Linear_instInhabitedExpr_default___closed__0_once, _init_l_Int_Internal_Linear_instInhabitedExpr_default___closed__0);
v___x_441_ = lean_int_dec_eq(v_a_439_, v___x_440_);
if (v___x_441_ == 0)
{
lean_object* v___x_442_; lean_object* v___x_444_; 
v___x_442_ = l_Int_Internal_Linear_Poly_combine_x27(v_n_373_, v_p_408_, v_p_411_);
if (v_isShared_438_ == 0)
{
lean_ctor_set(v___x_437_, 2, v___x_442_);
lean_ctor_set(v___x_437_, 1, v_v_407_);
lean_ctor_set(v___x_437_, 0, v_a_439_);
v___x_444_ = v___x_437_;
goto v_reusejp_443_;
}
else
{
lean_object* v_reuseFailAlloc_445_; 
v_reuseFailAlloc_445_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_445_, 0, v_a_439_);
lean_ctor_set(v_reuseFailAlloc_445_, 1, v_v_407_);
lean_ctor_set(v_reuseFailAlloc_445_, 2, v___x_442_);
v___x_444_ = v_reuseFailAlloc_445_;
goto v_reusejp_443_;
}
v_reusejp_443_:
{
return v___x_444_;
}
}
else
{
lean_dec(v_a_439_);
lean_del_object(v___x_437_);
lean_dec(v_v_407_);
v_fuel_366_ = v_n_373_;
v_p_u2081_367_ = v_p_408_;
v_p_u2082_368_ = v_p_411_;
goto _start;
}
}
}
}
}
}
}
}
static lean_object* _init_l_Int_Internal_Linear_hugeFuel(void){
_start:
{
lean_object* v___x_451_; 
v___x_451_ = lean_unsigned_to_nat(100000000u);
return v___x_451_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_combine(lean_object* v_p_u2081_452_, lean_object* v_p_u2082_453_){
_start:
{
lean_object* v___x_454_; lean_object* v___x_455_; 
v___x_454_ = lean_unsigned_to_nat(100000000u);
v___x_455_ = l_Int_Internal_Linear_Poly_combine_x27(v___x_454_, v_p_u2081_452_, v_p_u2082_453_);
return v___x_455_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_toPoly_x27_go(lean_object* v_coeff_456_, lean_object* v_a_457_, lean_object* v_a_458_){
_start:
{
switch(lean_obj_tag(v_a_457_))
{
case 0:
{
lean_object* v_v_459_; lean_object* v___x_460_; uint8_t v___x_461_; 
v_v_459_ = lean_ctor_get(v_a_457_, 0);
v___x_460_ = lean_obj_once(&l_Int_Internal_Linear_instInhabitedExpr_default___closed__0, &l_Int_Internal_Linear_instInhabitedExpr_default___closed__0_once, _init_l_Int_Internal_Linear_instInhabitedExpr_default___closed__0);
v___x_461_ = lean_int_dec_eq(v_v_459_, v___x_460_);
if (v___x_461_ == 0)
{
lean_object* v___x_462_; lean_object* v___x_463_; 
v___x_462_ = lean_int_mul(v_coeff_456_, v_v_459_);
lean_dec(v_coeff_456_);
v___x_463_ = l_Int_Internal_Linear_Poly_addConst(v_a_458_, v___x_462_);
lean_dec(v___x_462_);
return v___x_463_;
}
else
{
lean_dec(v_coeff_456_);
return v_a_458_;
}
}
case 1:
{
lean_object* v_i_464_; lean_object* v___x_465_; 
v_i_464_ = lean_ctor_get(v_a_457_, 0);
lean_inc(v_i_464_);
v___x_465_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_465_, 0, v_coeff_456_);
lean_ctor_set(v___x_465_, 1, v_i_464_);
lean_ctor_set(v___x_465_, 2, v_a_458_);
return v___x_465_;
}
case 2:
{
lean_object* v_a_466_; lean_object* v_b_467_; lean_object* v___x_468_; 
v_a_466_ = lean_ctor_get(v_a_457_, 0);
v_b_467_ = lean_ctor_get(v_a_457_, 1);
lean_inc(v_coeff_456_);
v___x_468_ = l_Int_Internal_Linear_Expr_toPoly_x27_go(v_coeff_456_, v_b_467_, v_a_458_);
v_a_457_ = v_a_466_;
v_a_458_ = v___x_468_;
goto _start;
}
case 3:
{
lean_object* v_a_470_; lean_object* v_b_471_; lean_object* v___x_472_; lean_object* v___x_473_; 
v_a_470_ = lean_ctor_get(v_a_457_, 0);
v_b_471_ = lean_ctor_get(v_a_457_, 1);
v___x_472_ = lean_int_neg(v_coeff_456_);
v___x_473_ = l_Int_Internal_Linear_Expr_toPoly_x27_go(v___x_472_, v_b_471_, v_a_458_);
v_a_457_ = v_a_470_;
v_a_458_ = v___x_473_;
goto _start;
}
case 4:
{
lean_object* v_a_475_; lean_object* v___x_476_; 
v_a_475_ = lean_ctor_get(v_a_457_, 0);
v___x_476_ = lean_int_neg(v_coeff_456_);
lean_dec(v_coeff_456_);
v_coeff_456_ = v___x_476_;
v_a_457_ = v_a_475_;
goto _start;
}
case 5:
{
lean_object* v_k_478_; lean_object* v_a_479_; lean_object* v___x_480_; uint8_t v___x_481_; 
v_k_478_ = lean_ctor_get(v_a_457_, 0);
v_a_479_ = lean_ctor_get(v_a_457_, 1);
v___x_480_ = lean_obj_once(&l_Int_Internal_Linear_instInhabitedExpr_default___closed__0, &l_Int_Internal_Linear_instInhabitedExpr_default___closed__0_once, _init_l_Int_Internal_Linear_instInhabitedExpr_default___closed__0);
v___x_481_ = lean_int_dec_eq(v_k_478_, v___x_480_);
if (v___x_481_ == 0)
{
lean_object* v___x_482_; 
v___x_482_ = lean_int_mul(v_coeff_456_, v_k_478_);
lean_dec(v_coeff_456_);
v_coeff_456_ = v___x_482_;
v_a_457_ = v_a_479_;
goto _start;
}
else
{
lean_dec(v_coeff_456_);
return v_a_458_;
}
}
default: 
{
lean_object* v_a_484_; lean_object* v_k_485_; lean_object* v___x_486_; uint8_t v___x_487_; 
v_a_484_ = lean_ctor_get(v_a_457_, 0);
v_k_485_ = lean_ctor_get(v_a_457_, 1);
v___x_486_ = lean_obj_once(&l_Int_Internal_Linear_instInhabitedExpr_default___closed__0, &l_Int_Internal_Linear_instInhabitedExpr_default___closed__0_once, _init_l_Int_Internal_Linear_instInhabitedExpr_default___closed__0);
v___x_487_ = lean_int_dec_eq(v_k_485_, v___x_486_);
if (v___x_487_ == 0)
{
lean_object* v___x_488_; 
v___x_488_ = lean_int_mul(v_coeff_456_, v_k_485_);
lean_dec(v_coeff_456_);
v_coeff_456_ = v___x_488_;
v_a_457_ = v_a_484_;
goto _start;
}
else
{
lean_dec(v_coeff_456_);
return v_a_458_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_toPoly_x27_go___boxed(lean_object* v_coeff_490_, lean_object* v_a_491_, lean_object* v_a_492_){
_start:
{
lean_object* v_res_493_; 
v_res_493_ = l_Int_Internal_Linear_Expr_toPoly_x27_go(v_coeff_490_, v_a_491_, v_a_492_);
lean_dec_ref(v_a_491_);
return v_res_493_;
}
}
static lean_object* _init_l_Int_Internal_Linear_Expr_toPoly_x27___closed__0(void){
_start:
{
lean_object* v___x_494_; lean_object* v___x_495_; 
v___x_494_ = lean_unsigned_to_nat(1u);
v___x_495_ = lean_nat_to_int(v___x_494_);
return v___x_495_;
}
}
static lean_object* _init_l_Int_Internal_Linear_Expr_toPoly_x27___closed__1(void){
_start:
{
lean_object* v___x_496_; lean_object* v___x_497_; 
v___x_496_ = lean_obj_once(&l_Int_Internal_Linear_instInhabitedExpr_default___closed__0, &l_Int_Internal_Linear_instInhabitedExpr_default___closed__0_once, _init_l_Int_Internal_Linear_instInhabitedExpr_default___closed__0);
v___x_497_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_497_, 0, v___x_496_);
return v___x_497_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_toPoly_x27(lean_object* v_e_498_){
_start:
{
lean_object* v___x_499_; lean_object* v___x_500_; lean_object* v___x_501_; 
v___x_499_ = lean_obj_once(&l_Int_Internal_Linear_Expr_toPoly_x27___closed__0, &l_Int_Internal_Linear_Expr_toPoly_x27___closed__0_once, _init_l_Int_Internal_Linear_Expr_toPoly_x27___closed__0);
v___x_500_ = lean_obj_once(&l_Int_Internal_Linear_Expr_toPoly_x27___closed__1, &l_Int_Internal_Linear_Expr_toPoly_x27___closed__1_once, _init_l_Int_Internal_Linear_Expr_toPoly_x27___closed__1);
v___x_501_ = l_Int_Internal_Linear_Expr_toPoly_x27_go(v___x_499_, v_e_498_, v___x_500_);
return v___x_501_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_toPoly_x27___boxed(lean_object* v_e_502_){
_start:
{
lean_object* v_res_503_; 
v_res_503_ = l_Int_Internal_Linear_Expr_toPoly_x27(v_e_502_);
lean_dec_ref(v_e_502_);
return v_res_503_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_norm(lean_object* v_e_504_){
_start:
{
lean_object* v___x_505_; lean_object* v___x_506_; 
v___x_505_ = l_Int_Internal_Linear_Expr_toPoly_x27(v_e_504_);
v___x_506_ = l_Int_Internal_Linear_Poly_norm(v___x_505_);
return v___x_506_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_norm___boxed(lean_object* v_e_507_){
_start:
{
lean_object* v_res_508_; 
v_res_508_ = l_Int_Internal_Linear_Expr_norm(v_e_507_);
lean_dec_ref(v_e_507_);
return v_res_508_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_cdiv(lean_object* v_a_509_, lean_object* v_b_510_){
_start:
{
lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; 
v___x_511_ = lean_int_neg(v_a_509_);
v___x_512_ = lean_int_ediv(v___x_511_, v_b_510_);
lean_dec(v___x_511_);
v___x_513_ = lean_int_neg(v___x_512_);
lean_dec(v___x_512_);
return v___x_513_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_cdiv___boxed(lean_object* v_a_514_, lean_object* v_b_515_){
_start:
{
lean_object* v_res_516_; 
v_res_516_ = l_Int_Internal_Linear_cdiv(v_a_514_, v_b_515_);
lean_dec(v_b_515_);
lean_dec(v_a_514_);
return v_res_516_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_cmod(lean_object* v_a_517_, lean_object* v_b_518_){
_start:
{
lean_object* v___x_519_; lean_object* v___x_520_; lean_object* v___x_521_; 
v___x_519_ = lean_int_neg(v_a_517_);
v___x_520_ = lean_int_emod(v___x_519_, v_b_518_);
lean_dec(v___x_519_);
v___x_521_ = lean_int_neg(v___x_520_);
lean_dec(v___x_520_);
return v___x_521_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_cmod___boxed(lean_object* v_a_522_, lean_object* v_b_523_){
_start:
{
lean_object* v_res_524_; 
v_res_524_ = l_Int_Internal_Linear_cmod(v_a_522_, v_b_523_);
lean_dec(v_b_523_);
lean_dec(v_a_522_);
return v_res_524_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_getConst(lean_object* v_x_525_){
_start:
{
if (lean_obj_tag(v_x_525_) == 0)
{
lean_object* v_k_526_; 
v_k_526_ = lean_ctor_get(v_x_525_, 0);
lean_inc(v_k_526_);
return v_k_526_;
}
else
{
lean_object* v_p_527_; 
v_p_527_ = lean_ctor_get(v_x_525_, 2);
v_x_525_ = v_p_527_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_getConst___boxed(lean_object* v_x_529_){
_start:
{
lean_object* v_res_530_; 
v_res_530_ = l_Int_Internal_Linear_Poly_getConst(v_x_529_);
lean_dec_ref(v_x_529_);
return v_res_530_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_div(lean_object* v_k_531_, lean_object* v_x_532_){
_start:
{
if (lean_obj_tag(v_x_532_) == 0)
{
lean_object* v_k_533_; lean_object* v___x_535_; uint8_t v_isShared_536_; uint8_t v_isSharedCheck_541_; 
v_k_533_ = lean_ctor_get(v_x_532_, 0);
v_isSharedCheck_541_ = !lean_is_exclusive(v_x_532_);
if (v_isSharedCheck_541_ == 0)
{
v___x_535_ = v_x_532_;
v_isShared_536_ = v_isSharedCheck_541_;
goto v_resetjp_534_;
}
else
{
lean_inc(v_k_533_);
lean_dec(v_x_532_);
v___x_535_ = lean_box(0);
v_isShared_536_ = v_isSharedCheck_541_;
goto v_resetjp_534_;
}
v_resetjp_534_:
{
lean_object* v___x_537_; lean_object* v___x_539_; 
v___x_537_ = l_Int_Internal_Linear_cdiv(v_k_533_, v_k_531_);
lean_dec(v_k_533_);
if (v_isShared_536_ == 0)
{
lean_ctor_set(v___x_535_, 0, v___x_537_);
v___x_539_ = v___x_535_;
goto v_reusejp_538_;
}
else
{
lean_object* v_reuseFailAlloc_540_; 
v_reuseFailAlloc_540_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_540_, 0, v___x_537_);
v___x_539_ = v_reuseFailAlloc_540_;
goto v_reusejp_538_;
}
v_reusejp_538_:
{
return v___x_539_;
}
}
}
else
{
lean_object* v_k_542_; lean_object* v_v_543_; lean_object* v_p_544_; lean_object* v___x_546_; uint8_t v_isShared_547_; uint8_t v_isSharedCheck_553_; 
v_k_542_ = lean_ctor_get(v_x_532_, 0);
v_v_543_ = lean_ctor_get(v_x_532_, 1);
v_p_544_ = lean_ctor_get(v_x_532_, 2);
v_isSharedCheck_553_ = !lean_is_exclusive(v_x_532_);
if (v_isSharedCheck_553_ == 0)
{
v___x_546_ = v_x_532_;
v_isShared_547_ = v_isSharedCheck_553_;
goto v_resetjp_545_;
}
else
{
lean_inc(v_p_544_);
lean_inc(v_v_543_);
lean_inc(v_k_542_);
lean_dec(v_x_532_);
v___x_546_ = lean_box(0);
v_isShared_547_ = v_isSharedCheck_553_;
goto v_resetjp_545_;
}
v_resetjp_545_:
{
lean_object* v___x_548_; lean_object* v___x_549_; lean_object* v___x_551_; 
v___x_548_ = lean_int_ediv(v_k_542_, v_k_531_);
lean_dec(v_k_542_);
v___x_549_ = l_Int_Internal_Linear_Poly_div(v_k_531_, v_p_544_);
if (v_isShared_547_ == 0)
{
lean_ctor_set(v___x_546_, 2, v___x_549_);
lean_ctor_set(v___x_546_, 0, v___x_548_);
v___x_551_ = v___x_546_;
goto v_reusejp_550_;
}
else
{
lean_object* v_reuseFailAlloc_552_; 
v_reuseFailAlloc_552_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_552_, 0, v___x_548_);
lean_ctor_set(v_reuseFailAlloc_552_, 1, v_v_543_);
lean_ctor_set(v_reuseFailAlloc_552_, 2, v___x_549_);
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
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_div___boxed(lean_object* v_k_554_, lean_object* v_x_555_){
_start:
{
lean_object* v_res_556_; 
v_res_556_ = l_Int_Internal_Linear_Poly_div(v_k_554_, v_x_555_);
lean_dec(v_k_554_);
return v_res_556_;
}
}
LEAN_EXPORT uint8_t l_Int_Internal_Linear_Poly_divCoeffs(lean_object* v_k_557_, lean_object* v_x_558_){
_start:
{
if (lean_obj_tag(v_x_558_) == 0)
{
uint8_t v___x_559_; 
v___x_559_ = 1;
return v___x_559_;
}
else
{
lean_object* v_k_560_; lean_object* v_p_561_; lean_object* v___x_562_; lean_object* v___x_563_; uint8_t v___x_564_; 
v_k_560_ = lean_ctor_get(v_x_558_, 0);
v_p_561_ = lean_ctor_get(v_x_558_, 2);
v___x_562_ = lean_int_emod(v_k_560_, v_k_557_);
v___x_563_ = lean_obj_once(&l_Int_Internal_Linear_instInhabitedExpr_default___closed__0, &l_Int_Internal_Linear_instInhabitedExpr_default___closed__0_once, _init_l_Int_Internal_Linear_instInhabitedExpr_default___closed__0);
v___x_564_ = lean_int_dec_eq(v___x_562_, v___x_563_);
lean_dec(v___x_562_);
if (v___x_564_ == 0)
{
return v___x_564_;
}
else
{
v_x_558_ = v_p_561_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_divCoeffs___boxed(lean_object* v_k_566_, lean_object* v_x_567_){
_start:
{
uint8_t v_res_568_; lean_object* v_r_569_; 
v_res_568_ = l_Int_Internal_Linear_Poly_divCoeffs(v_k_566_, v_x_567_);
lean_dec_ref(v_x_567_);
lean_dec(v_k_566_);
v_r_569_ = lean_box(v_res_568_);
return v_r_569_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_mul_x27(lean_object* v_p_570_, lean_object* v_k_571_){
_start:
{
if (lean_obj_tag(v_p_570_) == 0)
{
lean_object* v_k_572_; lean_object* v___x_574_; uint8_t v_isShared_575_; uint8_t v_isSharedCheck_580_; 
v_k_572_ = lean_ctor_get(v_p_570_, 0);
v_isSharedCheck_580_ = !lean_is_exclusive(v_p_570_);
if (v_isSharedCheck_580_ == 0)
{
v___x_574_ = v_p_570_;
v_isShared_575_ = v_isSharedCheck_580_;
goto v_resetjp_573_;
}
else
{
lean_inc(v_k_572_);
lean_dec(v_p_570_);
v___x_574_ = lean_box(0);
v_isShared_575_ = v_isSharedCheck_580_;
goto v_resetjp_573_;
}
v_resetjp_573_:
{
lean_object* v___x_576_; lean_object* v___x_578_; 
v___x_576_ = lean_int_mul(v_k_571_, v_k_572_);
lean_dec(v_k_572_);
if (v_isShared_575_ == 0)
{
lean_ctor_set(v___x_574_, 0, v___x_576_);
v___x_578_ = v___x_574_;
goto v_reusejp_577_;
}
else
{
lean_object* v_reuseFailAlloc_579_; 
v_reuseFailAlloc_579_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_579_, 0, v___x_576_);
v___x_578_ = v_reuseFailAlloc_579_;
goto v_reusejp_577_;
}
v_reusejp_577_:
{
return v___x_578_;
}
}
}
else
{
lean_object* v_k_581_; lean_object* v_v_582_; lean_object* v_p_583_; lean_object* v___x_585_; uint8_t v_isShared_586_; uint8_t v_isSharedCheck_592_; 
v_k_581_ = lean_ctor_get(v_p_570_, 0);
v_v_582_ = lean_ctor_get(v_p_570_, 1);
v_p_583_ = lean_ctor_get(v_p_570_, 2);
v_isSharedCheck_592_ = !lean_is_exclusive(v_p_570_);
if (v_isSharedCheck_592_ == 0)
{
v___x_585_ = v_p_570_;
v_isShared_586_ = v_isSharedCheck_592_;
goto v_resetjp_584_;
}
else
{
lean_inc(v_p_583_);
lean_inc(v_v_582_);
lean_inc(v_k_581_);
lean_dec(v_p_570_);
v___x_585_ = lean_box(0);
v_isShared_586_ = v_isSharedCheck_592_;
goto v_resetjp_584_;
}
v_resetjp_584_:
{
lean_object* v___x_587_; lean_object* v___x_588_; lean_object* v___x_590_; 
v___x_587_ = lean_int_mul(v_k_571_, v_k_581_);
lean_dec(v_k_581_);
v___x_588_ = l_Int_Internal_Linear_Poly_mul_x27(v_p_583_, v_k_571_);
if (v_isShared_586_ == 0)
{
lean_ctor_set(v___x_585_, 2, v___x_588_);
lean_ctor_set(v___x_585_, 0, v___x_587_);
v___x_590_ = v___x_585_;
goto v_reusejp_589_;
}
else
{
lean_object* v_reuseFailAlloc_591_; 
v_reuseFailAlloc_591_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_591_, 0, v___x_587_);
lean_ctor_set(v_reuseFailAlloc_591_, 1, v_v_582_);
lean_ctor_set(v_reuseFailAlloc_591_, 2, v___x_588_);
v___x_590_ = v_reuseFailAlloc_591_;
goto v_reusejp_589_;
}
v_reusejp_589_:
{
return v___x_590_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_mul_x27___boxed(lean_object* v_p_593_, lean_object* v_k_594_){
_start:
{
lean_object* v_res_595_; 
v_res_595_ = l_Int_Internal_Linear_Poly_mul_x27(v_p_593_, v_k_594_);
lean_dec(v_k_594_);
return v_res_595_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_mul(lean_object* v_p_596_, lean_object* v_k_597_){
_start:
{
lean_object* v___x_598_; uint8_t v___x_599_; 
v___x_598_ = lean_obj_once(&l_Int_Internal_Linear_instInhabitedExpr_default___closed__0, &l_Int_Internal_Linear_instInhabitedExpr_default___closed__0_once, _init_l_Int_Internal_Linear_instInhabitedExpr_default___closed__0);
v___x_599_ = lean_int_dec_eq(v_k_597_, v___x_598_);
if (v___x_599_ == 0)
{
lean_object* v___x_600_; 
v___x_600_ = l_Int_Internal_Linear_Poly_mul_x27(v_p_596_, v_k_597_);
return v___x_600_;
}
else
{
lean_object* v___x_601_; 
lean_dec_ref(v_p_596_);
v___x_601_ = lean_obj_once(&l_Int_Internal_Linear_Expr_toPoly_x27___closed__1, &l_Int_Internal_Linear_Expr_toPoly_x27___closed__1_once, _init_l_Int_Internal_Linear_Expr_toPoly_x27___closed__1);
return v___x_601_;
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_mul___boxed(lean_object* v_p_602_, lean_object* v_k_603_){
_start:
{
lean_object* v_res_604_; 
v_res_604_ = l_Int_Internal_Linear_Poly_mul(v_p_602_, v_k_603_);
lean_dec(v_k_603_);
return v_res_604_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Linear_0__Int_Internal_Linear_Poly_denote_match__1_splitter___redArg(lean_object* v_p_605_, lean_object* v_h__1_606_, lean_object* v_h__2_607_){
_start:
{
if (lean_obj_tag(v_p_605_) == 0)
{
lean_object* v_k_608_; lean_object* v___x_609_; 
lean_dec(v_h__2_607_);
v_k_608_ = lean_ctor_get(v_p_605_, 0);
lean_inc(v_k_608_);
lean_dec_ref_known(v_p_605_, 1);
v___x_609_ = lean_apply_1(v_h__1_606_, v_k_608_);
return v___x_609_;
}
else
{
lean_object* v_k_610_; lean_object* v_v_611_; lean_object* v_p_612_; lean_object* v___x_613_; 
lean_dec(v_h__1_606_);
v_k_610_ = lean_ctor_get(v_p_605_, 0);
lean_inc(v_k_610_);
v_v_611_ = lean_ctor_get(v_p_605_, 1);
lean_inc(v_v_611_);
v_p_612_ = lean_ctor_get(v_p_605_, 2);
lean_inc_ref(v_p_612_);
lean_dec_ref_known(v_p_605_, 3);
v___x_613_ = lean_apply_3(v_h__2_607_, v_k_610_, v_v_611_, v_p_612_);
return v___x_613_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Linear_0__Int_Internal_Linear_Poly_denote_match__1_splitter(lean_object* v_motive_614_, lean_object* v_p_615_, lean_object* v_h__1_616_, lean_object* v_h__2_617_){
_start:
{
if (lean_obj_tag(v_p_615_) == 0)
{
lean_object* v_k_618_; lean_object* v___x_619_; 
lean_dec(v_h__2_617_);
v_k_618_ = lean_ctor_get(v_p_615_, 0);
lean_inc(v_k_618_);
lean_dec_ref_known(v_p_615_, 1);
v___x_619_ = lean_apply_1(v_h__1_616_, v_k_618_);
return v___x_619_;
}
else
{
lean_object* v_k_620_; lean_object* v_v_621_; lean_object* v_p_622_; lean_object* v___x_623_; 
lean_dec(v_h__1_616_);
v_k_620_ = lean_ctor_get(v_p_615_, 0);
lean_inc(v_k_620_);
v_v_621_ = lean_ctor_get(v_p_615_, 1);
lean_inc(v_v_621_);
v_p_622_ = lean_ctor_get(v_p_615_, 2);
lean_inc_ref(v_p_622_);
lean_dec_ref_known(v_p_615_, 3);
v___x_623_ = lean_apply_3(v_h__2_617_, v_k_620_, v_v_621_, v_p_622_);
return v___x_623_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Linear_0__Int_Internal_Linear_Expr_denote_match__1_splitter___redArg(lean_object* v_x_624_, lean_object* v_h__1_625_, lean_object* v_h__2_626_, lean_object* v_h__3_627_, lean_object* v_h__4_628_, lean_object* v_h__5_629_, lean_object* v_h__6_630_, lean_object* v_h__7_631_){
_start:
{
switch(lean_obj_tag(v_x_624_))
{
case 0:
{
lean_object* v_v_632_; lean_object* v___x_633_; 
lean_dec(v_h__7_631_);
lean_dec(v_h__6_630_);
lean_dec(v_h__5_629_);
lean_dec(v_h__3_627_);
lean_dec(v_h__2_626_);
lean_dec(v_h__1_625_);
v_v_632_ = lean_ctor_get(v_x_624_, 0);
lean_inc(v_v_632_);
lean_dec_ref_known(v_x_624_, 1);
v___x_633_ = lean_apply_1(v_h__4_628_, v_v_632_);
return v___x_633_;
}
case 1:
{
lean_object* v_i_634_; lean_object* v___x_635_; 
lean_dec(v_h__7_631_);
lean_dec(v_h__6_630_);
lean_dec(v_h__4_628_);
lean_dec(v_h__3_627_);
lean_dec(v_h__2_626_);
lean_dec(v_h__1_625_);
v_i_634_ = lean_ctor_get(v_x_624_, 0);
lean_inc(v_i_634_);
lean_dec_ref_known(v_x_624_, 1);
v___x_635_ = lean_apply_1(v_h__5_629_, v_i_634_);
return v___x_635_;
}
case 2:
{
lean_object* v_a_636_; lean_object* v_b_637_; lean_object* v___x_638_; 
lean_dec(v_h__7_631_);
lean_dec(v_h__6_630_);
lean_dec(v_h__5_629_);
lean_dec(v_h__4_628_);
lean_dec(v_h__3_627_);
lean_dec(v_h__2_626_);
v_a_636_ = lean_ctor_get(v_x_624_, 0);
lean_inc_ref(v_a_636_);
v_b_637_ = lean_ctor_get(v_x_624_, 1);
lean_inc_ref(v_b_637_);
lean_dec_ref_known(v_x_624_, 2);
v___x_638_ = lean_apply_2(v_h__1_625_, v_a_636_, v_b_637_);
return v___x_638_;
}
case 3:
{
lean_object* v_a_639_; lean_object* v_b_640_; lean_object* v___x_641_; 
lean_dec(v_h__7_631_);
lean_dec(v_h__6_630_);
lean_dec(v_h__5_629_);
lean_dec(v_h__4_628_);
lean_dec(v_h__3_627_);
lean_dec(v_h__1_625_);
v_a_639_ = lean_ctor_get(v_x_624_, 0);
lean_inc_ref(v_a_639_);
v_b_640_ = lean_ctor_get(v_x_624_, 1);
lean_inc_ref(v_b_640_);
lean_dec_ref_known(v_x_624_, 2);
v___x_641_ = lean_apply_2(v_h__2_626_, v_a_639_, v_b_640_);
return v___x_641_;
}
case 4:
{
lean_object* v_a_642_; lean_object* v___x_643_; 
lean_dec(v_h__7_631_);
lean_dec(v_h__6_630_);
lean_dec(v_h__5_629_);
lean_dec(v_h__4_628_);
lean_dec(v_h__2_626_);
lean_dec(v_h__1_625_);
v_a_642_ = lean_ctor_get(v_x_624_, 0);
lean_inc_ref(v_a_642_);
lean_dec_ref_known(v_x_624_, 1);
v___x_643_ = lean_apply_1(v_h__3_627_, v_a_642_);
return v___x_643_;
}
case 5:
{
lean_object* v_k_644_; lean_object* v_a_645_; lean_object* v___x_646_; 
lean_dec(v_h__7_631_);
lean_dec(v_h__5_629_);
lean_dec(v_h__4_628_);
lean_dec(v_h__3_627_);
lean_dec(v_h__2_626_);
lean_dec(v_h__1_625_);
v_k_644_ = lean_ctor_get(v_x_624_, 0);
lean_inc(v_k_644_);
v_a_645_ = lean_ctor_get(v_x_624_, 1);
lean_inc_ref(v_a_645_);
lean_dec_ref_known(v_x_624_, 2);
v___x_646_ = lean_apply_2(v_h__6_630_, v_k_644_, v_a_645_);
return v___x_646_;
}
default: 
{
lean_object* v_a_647_; lean_object* v_k_648_; lean_object* v___x_649_; 
lean_dec(v_h__6_630_);
lean_dec(v_h__5_629_);
lean_dec(v_h__4_628_);
lean_dec(v_h__3_627_);
lean_dec(v_h__2_626_);
lean_dec(v_h__1_625_);
v_a_647_ = lean_ctor_get(v_x_624_, 0);
lean_inc_ref(v_a_647_);
v_k_648_ = lean_ctor_get(v_x_624_, 1);
lean_inc(v_k_648_);
lean_dec_ref_known(v_x_624_, 2);
v___x_649_ = lean_apply_2(v_h__7_631_, v_a_647_, v_k_648_);
return v___x_649_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Linear_0__Int_Internal_Linear_Expr_denote_match__1_splitter(lean_object* v_motive_650_, lean_object* v_x_651_, lean_object* v_h__1_652_, lean_object* v_h__2_653_, lean_object* v_h__3_654_, lean_object* v_h__4_655_, lean_object* v_h__5_656_, lean_object* v_h__6_657_, lean_object* v_h__7_658_){
_start:
{
switch(lean_obj_tag(v_x_651_))
{
case 0:
{
lean_object* v_v_659_; lean_object* v___x_660_; 
lean_dec(v_h__7_658_);
lean_dec(v_h__6_657_);
lean_dec(v_h__5_656_);
lean_dec(v_h__3_654_);
lean_dec(v_h__2_653_);
lean_dec(v_h__1_652_);
v_v_659_ = lean_ctor_get(v_x_651_, 0);
lean_inc(v_v_659_);
lean_dec_ref_known(v_x_651_, 1);
v___x_660_ = lean_apply_1(v_h__4_655_, v_v_659_);
return v___x_660_;
}
case 1:
{
lean_object* v_i_661_; lean_object* v___x_662_; 
lean_dec(v_h__7_658_);
lean_dec(v_h__6_657_);
lean_dec(v_h__4_655_);
lean_dec(v_h__3_654_);
lean_dec(v_h__2_653_);
lean_dec(v_h__1_652_);
v_i_661_ = lean_ctor_get(v_x_651_, 0);
lean_inc(v_i_661_);
lean_dec_ref_known(v_x_651_, 1);
v___x_662_ = lean_apply_1(v_h__5_656_, v_i_661_);
return v___x_662_;
}
case 2:
{
lean_object* v_a_663_; lean_object* v_b_664_; lean_object* v___x_665_; 
lean_dec(v_h__7_658_);
lean_dec(v_h__6_657_);
lean_dec(v_h__5_656_);
lean_dec(v_h__4_655_);
lean_dec(v_h__3_654_);
lean_dec(v_h__2_653_);
v_a_663_ = lean_ctor_get(v_x_651_, 0);
lean_inc_ref(v_a_663_);
v_b_664_ = lean_ctor_get(v_x_651_, 1);
lean_inc_ref(v_b_664_);
lean_dec_ref_known(v_x_651_, 2);
v___x_665_ = lean_apply_2(v_h__1_652_, v_a_663_, v_b_664_);
return v___x_665_;
}
case 3:
{
lean_object* v_a_666_; lean_object* v_b_667_; lean_object* v___x_668_; 
lean_dec(v_h__7_658_);
lean_dec(v_h__6_657_);
lean_dec(v_h__5_656_);
lean_dec(v_h__4_655_);
lean_dec(v_h__3_654_);
lean_dec(v_h__1_652_);
v_a_666_ = lean_ctor_get(v_x_651_, 0);
lean_inc_ref(v_a_666_);
v_b_667_ = lean_ctor_get(v_x_651_, 1);
lean_inc_ref(v_b_667_);
lean_dec_ref_known(v_x_651_, 2);
v___x_668_ = lean_apply_2(v_h__2_653_, v_a_666_, v_b_667_);
return v___x_668_;
}
case 4:
{
lean_object* v_a_669_; lean_object* v___x_670_; 
lean_dec(v_h__7_658_);
lean_dec(v_h__6_657_);
lean_dec(v_h__5_656_);
lean_dec(v_h__4_655_);
lean_dec(v_h__2_653_);
lean_dec(v_h__1_652_);
v_a_669_ = lean_ctor_get(v_x_651_, 0);
lean_inc_ref(v_a_669_);
lean_dec_ref_known(v_x_651_, 1);
v___x_670_ = lean_apply_1(v_h__3_654_, v_a_669_);
return v___x_670_;
}
case 5:
{
lean_object* v_k_671_; lean_object* v_a_672_; lean_object* v___x_673_; 
lean_dec(v_h__7_658_);
lean_dec(v_h__5_656_);
lean_dec(v_h__4_655_);
lean_dec(v_h__3_654_);
lean_dec(v_h__2_653_);
lean_dec(v_h__1_652_);
v_k_671_ = lean_ctor_get(v_x_651_, 0);
lean_inc(v_k_671_);
v_a_672_ = lean_ctor_get(v_x_651_, 1);
lean_inc_ref(v_a_672_);
lean_dec_ref_known(v_x_651_, 2);
v___x_673_ = lean_apply_2(v_h__6_657_, v_k_671_, v_a_672_);
return v___x_673_;
}
default: 
{
lean_object* v_a_674_; lean_object* v_k_675_; lean_object* v___x_676_; 
lean_dec(v_h__6_657_);
lean_dec(v_h__5_656_);
lean_dec(v_h__4_655_);
lean_dec(v_h__3_654_);
lean_dec(v_h__2_653_);
lean_dec(v_h__1_652_);
v_a_674_ = lean_ctor_get(v_x_651_, 0);
lean_inc_ref(v_a_674_);
v_k_675_ = lean_ctor_get(v_x_651_, 1);
lean_inc(v_k_675_);
lean_dec_ref_known(v_x_651_, 2);
v___x_676_ = lean_apply_2(v_h__7_658_, v_a_674_, v_k_675_);
return v___x_676_;
}
}
}
}
LEAN_EXPORT uint8_t l_Int_Internal_Linear_Poly_isUnsatEq(lean_object* v_p_677_){
_start:
{
if (lean_obj_tag(v_p_677_) == 0)
{
lean_object* v_k_678_; lean_object* v___x_679_; uint8_t v___x_680_; 
v_k_678_ = lean_ctor_get(v_p_677_, 0);
v___x_679_ = lean_obj_once(&l_Int_Internal_Linear_instInhabitedExpr_default___closed__0, &l_Int_Internal_Linear_instInhabitedExpr_default___closed__0_once, _init_l_Int_Internal_Linear_instInhabitedExpr_default___closed__0);
v___x_680_ = lean_int_dec_eq(v_k_678_, v___x_679_);
if (v___x_680_ == 0)
{
uint8_t v___x_681_; 
v___x_681_ = 1;
return v___x_681_;
}
else
{
uint8_t v___x_682_; 
v___x_682_ = 0;
return v___x_682_;
}
}
else
{
uint8_t v___x_683_; 
v___x_683_ = 0;
return v___x_683_;
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_isUnsatEq___boxed(lean_object* v_p_684_){
_start:
{
uint8_t v_res_685_; lean_object* v_r_686_; 
v_res_685_ = l_Int_Internal_Linear_Poly_isUnsatEq(v_p_684_);
lean_dec_ref(v_p_684_);
v_r_686_ = lean_box(v_res_685_);
return v_r_686_;
}
}
LEAN_EXPORT uint8_t l_Int_Internal_Linear_Poly_isValidEq(lean_object* v_p_687_){
_start:
{
if (lean_obj_tag(v_p_687_) == 0)
{
lean_object* v_k_688_; lean_object* v___x_689_; uint8_t v___x_690_; 
v_k_688_ = lean_ctor_get(v_p_687_, 0);
v___x_689_ = lean_obj_once(&l_Int_Internal_Linear_instInhabitedExpr_default___closed__0, &l_Int_Internal_Linear_instInhabitedExpr_default___closed__0_once, _init_l_Int_Internal_Linear_instInhabitedExpr_default___closed__0);
v___x_690_ = lean_int_dec_eq(v_k_688_, v___x_689_);
return v___x_690_;
}
else
{
uint8_t v___x_691_; 
v___x_691_ = 0;
return v___x_691_;
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_isValidEq___boxed(lean_object* v_p_692_){
_start:
{
uint8_t v_res_693_; lean_object* v_r_694_; 
v_res_693_ = l_Int_Internal_Linear_Poly_isValidEq(v_p_692_);
lean_dec_ref(v_p_692_);
v_r_694_ = lean_box(v_res_693_);
return v_r_694_;
}
}
LEAN_EXPORT uint8_t l_Int_Internal_Linear_Poly_isUnsatLe(lean_object* v_p_695_){
_start:
{
if (lean_obj_tag(v_p_695_) == 0)
{
lean_object* v_k_696_; lean_object* v___x_697_; uint8_t v___x_698_; 
v_k_696_ = lean_ctor_get(v_p_695_, 0);
v___x_697_ = lean_obj_once(&l_Int_Internal_Linear_instInhabitedExpr_default___closed__0, &l_Int_Internal_Linear_instInhabitedExpr_default___closed__0_once, _init_l_Int_Internal_Linear_instInhabitedExpr_default___closed__0);
v___x_698_ = lean_int_dec_lt(v___x_697_, v_k_696_);
return v___x_698_;
}
else
{
uint8_t v___x_699_; 
v___x_699_ = 0;
return v___x_699_;
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_isUnsatLe___boxed(lean_object* v_p_700_){
_start:
{
uint8_t v_res_701_; lean_object* v_r_702_; 
v_res_701_ = l_Int_Internal_Linear_Poly_isUnsatLe(v_p_700_);
lean_dec_ref(v_p_700_);
v_r_702_ = lean_box(v_res_701_);
return v_r_702_;
}
}
LEAN_EXPORT uint8_t l_Int_Internal_Linear_Poly_isValidLe(lean_object* v_p_703_){
_start:
{
if (lean_obj_tag(v_p_703_) == 0)
{
lean_object* v_k_704_; lean_object* v___x_705_; uint8_t v___x_706_; 
v_k_704_ = lean_ctor_get(v_p_703_, 0);
v___x_705_ = lean_obj_once(&l_Int_Internal_Linear_instInhabitedExpr_default___closed__0, &l_Int_Internal_Linear_instInhabitedExpr_default___closed__0_once, _init_l_Int_Internal_Linear_instInhabitedExpr_default___closed__0);
v___x_706_ = lean_int_dec_le(v_k_704_, v___x_705_);
return v___x_706_;
}
else
{
uint8_t v___x_707_; 
v___x_707_ = 0;
return v___x_707_;
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_isValidLe___boxed(lean_object* v_p_708_){
_start:
{
uint8_t v_res_709_; lean_object* v_r_710_; 
v_res_709_ = l_Int_Internal_Linear_Poly_isValidLe(v_p_708_);
lean_dec_ref(v_p_708_);
v_r_710_ = lean_box(v_res_709_);
return v_r_710_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Linear_0__Int_Internal_Linear_gcd(lean_object* v_a_711_, lean_object* v_b_712_){
_start:
{
lean_object* v___x_713_; lean_object* v___x_714_; 
v___x_713_ = l_Int_gcd(v_a_711_, v_b_712_);
v___x_714_ = lean_nat_to_int(v___x_713_);
return v___x_714_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Linear_0__Int_Internal_Linear_gcd___boxed(lean_object* v_a_715_, lean_object* v_b_716_){
_start:
{
lean_object* v_res_717_; 
v_res_717_ = l___private_Init_Data_Int_Linear_0__Int_Internal_Linear_gcd(v_a_715_, v_b_716_);
lean_dec(v_b_716_);
lean_dec(v_a_715_);
return v_res_717_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_gcdCoeffs(lean_object* v_x_718_, lean_object* v_x_719_){
_start:
{
if (lean_obj_tag(v_x_718_) == 0)
{
return v_x_719_;
}
else
{
lean_object* v_k_720_; lean_object* v_p_721_; lean_object* v___x_722_; lean_object* v___x_723_; 
v_k_720_ = lean_ctor_get(v_x_718_, 0);
v_p_721_ = lean_ctor_get(v_x_718_, 2);
v___x_722_ = l_Int_gcd(v_k_720_, v_x_719_);
lean_dec(v_x_719_);
v___x_723_ = lean_nat_to_int(v___x_722_);
v_x_718_ = v_p_721_;
v_x_719_ = v___x_723_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_gcdCoeffs___boxed(lean_object* v_x_725_, lean_object* v_x_726_){
_start:
{
lean_object* v_res_727_; 
v_res_727_ = l_Int_Internal_Linear_Poly_gcdCoeffs(v_x_725_, v_x_726_);
lean_dec_ref(v_x_725_);
return v_res_727_;
}
}
LEAN_EXPORT uint8_t l_Int_Internal_Linear_Poly_isUnsatDvd(lean_object* v_k_728_, lean_object* v_p_729_){
_start:
{
lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_733_; uint8_t v___x_734_; 
v___x_730_ = l_Int_Internal_Linear_Poly_getConst(v_p_729_);
v___x_731_ = l_Int_Internal_Linear_Poly_gcdCoeffs(v_p_729_, v_k_728_);
v___x_732_ = lean_int_emod(v___x_730_, v___x_731_);
lean_dec(v___x_731_);
lean_dec(v___x_730_);
v___x_733_ = lean_obj_once(&l_Int_Internal_Linear_instInhabitedExpr_default___closed__0, &l_Int_Internal_Linear_instInhabitedExpr_default___closed__0_once, _init_l_Int_Internal_Linear_instInhabitedExpr_default___closed__0);
v___x_734_ = lean_int_dec_eq(v___x_732_, v___x_733_);
lean_dec(v___x_732_);
if (v___x_734_ == 0)
{
uint8_t v___x_735_; 
v___x_735_ = 1;
return v___x_735_;
}
else
{
uint8_t v___x_736_; 
v___x_736_ = 0;
return v___x_736_;
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_isUnsatDvd___boxed(lean_object* v_k_737_, lean_object* v_p_738_){
_start:
{
uint8_t v_res_739_; lean_object* v_r_740_; 
v_res_739_ = l_Int_Internal_Linear_Poly_isUnsatDvd(v_k_737_, v_p_738_);
lean_dec_ref(v_p_738_);
v_r_740_ = lean_box(v_res_739_);
return v_r_740_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_bmodCoeffs(lean_object* v_m_741_, lean_object* v_x_742_){
_start:
{
if (lean_obj_tag(v_x_742_) == 0)
{
lean_object* v_k_743_; lean_object* v___x_745_; uint8_t v_isShared_746_; uint8_t v_isSharedCheck_751_; 
v_k_743_ = lean_ctor_get(v_x_742_, 0);
v_isSharedCheck_751_ = !lean_is_exclusive(v_x_742_);
if (v_isSharedCheck_751_ == 0)
{
v___x_745_ = v_x_742_;
v_isShared_746_ = v_isSharedCheck_751_;
goto v_resetjp_744_;
}
else
{
lean_inc(v_k_743_);
lean_dec(v_x_742_);
v___x_745_ = lean_box(0);
v_isShared_746_ = v_isSharedCheck_751_;
goto v_resetjp_744_;
}
v_resetjp_744_:
{
lean_object* v___x_747_; lean_object* v___x_749_; 
v___x_747_ = l_Int_bmod(v_k_743_, v_m_741_);
lean_dec(v_k_743_);
if (v_isShared_746_ == 0)
{
lean_ctor_set(v___x_745_, 0, v___x_747_);
v___x_749_ = v___x_745_;
goto v_reusejp_748_;
}
else
{
lean_object* v_reuseFailAlloc_750_; 
v_reuseFailAlloc_750_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_750_, 0, v___x_747_);
v___x_749_ = v_reuseFailAlloc_750_;
goto v_reusejp_748_;
}
v_reusejp_748_:
{
return v___x_749_;
}
}
}
else
{
lean_object* v_k_752_; lean_object* v_v_753_; lean_object* v_p_754_; lean_object* v___x_756_; uint8_t v_isShared_757_; uint8_t v_isSharedCheck_766_; 
v_k_752_ = lean_ctor_get(v_x_742_, 0);
v_v_753_ = lean_ctor_get(v_x_742_, 1);
v_p_754_ = lean_ctor_get(v_x_742_, 2);
v_isSharedCheck_766_ = !lean_is_exclusive(v_x_742_);
if (v_isSharedCheck_766_ == 0)
{
v___x_756_ = v_x_742_;
v_isShared_757_ = v_isSharedCheck_766_;
goto v_resetjp_755_;
}
else
{
lean_inc(v_p_754_);
lean_inc(v_v_753_);
lean_inc(v_k_752_);
lean_dec(v_x_742_);
v___x_756_ = lean_box(0);
v_isShared_757_ = v_isSharedCheck_766_;
goto v_resetjp_755_;
}
v_resetjp_755_:
{
lean_object* v_k_758_; lean_object* v___x_759_; uint8_t v___x_760_; 
lean_inc(v_m_741_);
v_k_758_ = l_Int_bmod(v_k_752_, v_m_741_);
lean_dec(v_k_752_);
v___x_759_ = lean_obj_once(&l_Int_Internal_Linear_instInhabitedExpr_default___closed__0, &l_Int_Internal_Linear_instInhabitedExpr_default___closed__0_once, _init_l_Int_Internal_Linear_instInhabitedExpr_default___closed__0);
v___x_760_ = lean_int_dec_eq(v_k_758_, v___x_759_);
if (v___x_760_ == 0)
{
lean_object* v___x_761_; lean_object* v___x_763_; 
v___x_761_ = l_Int_Internal_Linear_Poly_bmodCoeffs(v_m_741_, v_p_754_);
if (v_isShared_757_ == 0)
{
lean_ctor_set(v___x_756_, 2, v___x_761_);
lean_ctor_set(v___x_756_, 0, v_k_758_);
v___x_763_ = v___x_756_;
goto v_reusejp_762_;
}
else
{
lean_object* v_reuseFailAlloc_764_; 
v_reuseFailAlloc_764_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_764_, 0, v_k_758_);
lean_ctor_set(v_reuseFailAlloc_764_, 1, v_v_753_);
lean_ctor_set(v_reuseFailAlloc_764_, 2, v___x_761_);
v___x_763_ = v_reuseFailAlloc_764_;
goto v_reusejp_762_;
}
v_reusejp_762_:
{
return v___x_763_;
}
}
else
{
lean_dec(v_k_758_);
lean_del_object(v___x_756_);
lean_dec(v_v_753_);
v_x_742_ = v_p_754_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_leadCoeff(lean_object* v_p_767_){
_start:
{
if (lean_obj_tag(v_p_767_) == 0)
{
lean_object* v___x_768_; 
v___x_768_ = lean_obj_once(&l_Int_Internal_Linear_Expr_toPoly_x27___closed__0, &l_Int_Internal_Linear_Expr_toPoly_x27___closed__0_once, _init_l_Int_Internal_Linear_Expr_toPoly_x27___closed__0);
return v___x_768_;
}
else
{
lean_object* v_k_769_; 
v_k_769_ = lean_ctor_get(v_p_767_, 0);
lean_inc(v_k_769_);
return v_k_769_;
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_leadCoeff___boxed(lean_object* v_p_770_){
_start:
{
lean_object* v_res_771_; 
v_res_771_ = l_Int_Internal_Linear_Poly_leadCoeff(v_p_770_);
lean_dec_ref(v_p_770_);
return v_res_771_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_coeff(lean_object* v_p_772_, lean_object* v_x_773_){
_start:
{
if (lean_obj_tag(v_p_772_) == 0)
{
lean_object* v___x_774_; 
v___x_774_ = lean_obj_once(&l_Int_Internal_Linear_instInhabitedExpr_default___closed__0, &l_Int_Internal_Linear_instInhabitedExpr_default___closed__0_once, _init_l_Int_Internal_Linear_instInhabitedExpr_default___closed__0);
return v___x_774_;
}
else
{
lean_object* v_k_775_; lean_object* v_v_776_; lean_object* v_p_777_; uint8_t v___x_778_; 
v_k_775_ = lean_ctor_get(v_p_772_, 0);
v_v_776_ = lean_ctor_get(v_p_772_, 1);
v_p_777_ = lean_ctor_get(v_p_772_, 2);
v___x_778_ = lean_nat_dec_eq(v_x_773_, v_v_776_);
if (v___x_778_ == 0)
{
v_p_772_ = v_p_777_;
goto _start;
}
else
{
lean_inc(v_k_775_);
return v_k_775_;
}
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_coeff___boxed(lean_object* v_p_780_, lean_object* v_x_781_){
_start:
{
lean_object* v_res_782_; 
v_res_782_ = l_Int_Internal_Linear_Poly_coeff(v_p_780_, v_x_781_);
lean_dec(v_x_781_);
lean_dec_ref(v_p_780_);
return v_res_782_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_abs(lean_object* v_x_783_){
_start:
{
lean_object* v___x_784_; lean_object* v___x_785_; 
v___x_784_ = lean_nat_abs(v_x_783_);
v___x_785_ = lean_nat_to_int(v___x_784_);
return v___x_785_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_abs___boxed(lean_object* v_x_786_){
_start:
{
lean_object* v_res_787_; 
v_res_787_ = l_Int_Internal_Linear_abs(v_x_786_);
lean_dec(v_x_786_);
return v_res_787_;
}
}
LEAN_EXPORT uint8_t l_Int_Internal_Linear_Poly_isUnsatDiseq(lean_object* v_p_788_){
_start:
{
if (lean_obj_tag(v_p_788_) == 0)
{
lean_object* v_k_789_; lean_object* v___x_790_; uint8_t v___x_791_; 
v_k_789_ = lean_ctor_get(v_p_788_, 0);
v___x_790_ = lean_obj_once(&l_Int_Internal_Linear_instInhabitedExpr_default___closed__0, &l_Int_Internal_Linear_instInhabitedExpr_default___closed__0_once, _init_l_Int_Internal_Linear_instInhabitedExpr_default___closed__0);
v___x_791_ = lean_int_dec_eq(v_k_789_, v___x_790_);
return v___x_791_;
}
else
{
uint8_t v___x_792_; 
v___x_792_ = 0;
return v___x_792_;
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_isUnsatDiseq___boxed(lean_object* v_p_793_){
_start:
{
uint8_t v_res_794_; lean_object* v_r_795_; 
v_res_794_ = l_Int_Internal_Linear_Poly_isUnsatDiseq(v_p_793_);
lean_dec_ref(v_p_793_);
v_r_795_ = lean_box(v_res_794_);
return v_r_795_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_tail(lean_object* v_p_796_){
_start:
{
if (lean_obj_tag(v_p_796_) == 0)
{
lean_inc_ref(v_p_796_);
return v_p_796_;
}
else
{
lean_object* v_p_797_; 
v_p_797_ = lean_ctor_get(v_p_796_, 2);
lean_inc_ref(v_p_797_);
return v_p_797_;
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_tail___boxed(lean_object* v_p_798_){
_start:
{
lean_object* v_res_799_; 
v_res_799_ = l_Int_Internal_Linear_Poly_tail(v_p_798_);
lean_dec_ref(v_p_798_);
return v_res_799_;
}
}
LEAN_EXPORT uint8_t l_Int_Internal_Linear_Poly_casesOnAdd(lean_object* v_p_800_, lean_object* v_k_801_){
_start:
{
if (lean_obj_tag(v_p_800_) == 0)
{
uint8_t v___x_802_; 
lean_dec_ref_known(v_p_800_, 1);
lean_dec_ref(v_k_801_);
v___x_802_ = 0;
return v___x_802_;
}
else
{
lean_object* v_a_803_; lean_object* v_a_804_; lean_object* v_a_805_; lean_object* v___x_806_; uint8_t v___x_807_; 
v_a_803_ = lean_ctor_get(v_p_800_, 0);
lean_inc(v_a_803_);
v_a_804_ = lean_ctor_get(v_p_800_, 1);
lean_inc(v_a_804_);
v_a_805_ = lean_ctor_get(v_p_800_, 2);
lean_inc_ref(v_a_805_);
lean_dec_ref_known(v_p_800_, 3);
v___x_806_ = lean_apply_3(v_k_801_, v_a_803_, v_a_804_, v_a_805_);
v___x_807_ = lean_unbox(v___x_806_);
return v___x_807_;
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_casesOnAdd___boxed(lean_object* v_p_808_, lean_object* v_k_809_){
_start:
{
uint8_t v_res_810_; lean_object* v_r_811_; 
v_res_810_ = l_Int_Internal_Linear_Poly_casesOnAdd(v_p_808_, v_k_809_);
v_r_811_ = lean_box(v_res_810_);
return v_r_811_;
}
}
LEAN_EXPORT uint8_t l_Int_Internal_Linear_Poly_casesOnNum(lean_object* v_p_812_, lean_object* v_k_813_){
_start:
{
if (lean_obj_tag(v_p_812_) == 0)
{
lean_object* v_a_814_; lean_object* v___x_815_; uint8_t v___x_816_; 
v_a_814_ = lean_ctor_get(v_p_812_, 0);
lean_inc(v_a_814_);
lean_dec_ref_known(v_p_812_, 1);
v___x_815_ = lean_apply_1(v_k_813_, v_a_814_);
v___x_816_ = lean_unbox(v___x_815_);
return v___x_816_;
}
else
{
uint8_t v___x_817_; 
lean_dec_ref_known(v_p_812_, 3);
lean_dec_ref(v_k_813_);
v___x_817_ = 0;
return v___x_817_;
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_casesOnNum___boxed(lean_object* v_p_818_, lean_object* v_k_819_){
_start:
{
uint8_t v_res_820_; lean_object* v_r_821_; 
v_res_820_ = l_Int_Internal_Linear_Poly_casesOnNum(v_p_818_, v_k_819_);
v_r_821_ = lean_box(v_res_820_);
return v_r_821_;
}
}
lean_object* runtime_initialize_Init_Data_Int_Gcd(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_AC(uint8_t builtin);
lean_object* runtime_initialize_Init_LawfulBEqTactics(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Bool(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Int_Gcd(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_RArray(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Int_Kernel(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Int_Cooper(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Int_LemmasAux(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_Int_Linear(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Int_Gcd(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_AC(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_LawfulBEqTactics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Bool(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Int_Gcd(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_RArray(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Int_Kernel(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Int_Cooper(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Int_LemmasAux(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Int_Internal_Linear_instInhabitedExpr_default = _init_l_Int_Internal_Linear_instInhabitedExpr_default();
lean_mark_persistent(l_Int_Internal_Linear_instInhabitedExpr_default);
l_Int_Internal_Linear_instInhabitedExpr = _init_l_Int_Internal_Linear_instInhabitedExpr();
lean_mark_persistent(l_Int_Internal_Linear_instInhabitedExpr);
l_Int_Internal_Linear_hugeFuel = _init_l_Int_Internal_Linear_hugeFuel();
lean_mark_persistent(l_Int_Internal_Linear_hugeFuel);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_Int_Linear(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Int_Gcd(uint8_t builtin);
lean_object* initialize_Init_Data_AC(uint8_t builtin);
lean_object* initialize_Init_LawfulBEqTactics(uint8_t builtin);
lean_object* initialize_Init_Data_Bool(uint8_t builtin);
lean_object* initialize_Init_Data_Int_Gcd(uint8_t builtin);
lean_object* initialize_Init_Data_RArray(uint8_t builtin);
lean_object* initialize_Init_Data_Int_Kernel(uint8_t builtin);
lean_object* initialize_Init_Data_Int_Cooper(uint8_t builtin);
lean_object* initialize_Init_Data_Int_LemmasAux(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_Int_Linear(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Int_Gcd(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_AC(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_LawfulBEqTactics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Bool(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Int_Gcd(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_RArray(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Int_Kernel(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Int_Cooper(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Int_LemmasAux(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Int_Linear(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_Int_Linear(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_Int_Linear(builtin);
}
#ifdef __cplusplus
}
#endif
