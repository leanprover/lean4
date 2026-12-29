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
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Nat_cast___at___00Int_Internal_Linear_Poly_gcdCoeffs_spec__0(lean_object*);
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
switch(lean_ptr_tag(v_t_11_))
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
switch(lean_ptr_tag(v_x_103_))
{
case 0:
{
if (lean_ptr_tag(v_x_104_) == 0)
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
if (lean_ptr_tag(v_x_104_) == 1)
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
if (lean_ptr_tag(v_x_104_) == 2)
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
if (lean_ptr_tag(v_x_104_) == 3)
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
if (lean_ptr_tag(v_x_104_) == 4)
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
if (lean_ptr_tag(v_x_104_) == 5)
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
case 6:
{
if (lean_ptr_tag(v_x_104_) == 6)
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
default: LEAN_UNREACHABLE();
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
switch(lean_ptr_tag(v_x_155_))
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
case 6:
{
lean_object* v_a_176_; lean_object* v_k_177_; lean_object* v___x_178_; lean_object* v___x_179_; 
v_a_176_ = lean_ctor_get(v_x_155_, 0);
v_k_177_ = lean_ctor_get(v_x_155_, 1);
v___x_178_ = l_Int_Internal_Linear_Expr_denote(v_ctx_154_, v_a_176_);
v___x_179_ = lean_int_mul(v___x_178_, v_k_177_);
lean_dec(v___x_178_);
return v___x_179_;
}
default: LEAN_UNREACHABLE();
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
if (lean_ptr_tag(v_t_187_) == 0)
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
if (lean_ptr_tag(v_x_223_) == 0)
{
if (lean_ptr_tag(v_x_224_) == 0)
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
if (lean_ptr_tag(v_x_224_) == 0)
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
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_denote(lean_object* v_ctx_245_, lean_object* v_p_246_){
_start:
{
if (lean_ptr_tag(v_p_246_) == 0)
{
lean_object* v_k_247_; 
v_k_247_ = lean_ctor_get(v_p_246_, 0);
lean_inc(v_k_247_);
return v_k_247_;
}
else
{
lean_object* v_k_248_; lean_object* v_v_249_; lean_object* v_p_250_; lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; lean_object* v___x_254_; 
v_k_248_ = lean_ctor_get(v_p_246_, 0);
v_v_249_ = lean_ctor_get(v_p_246_, 1);
v_p_250_ = lean_ctor_get(v_p_246_, 2);
v___x_251_ = l_Lean_RArray_getImpl___redArg(v_ctx_245_, v_v_249_);
v___x_252_ = lean_int_mul(v_k_248_, v___x_251_);
lean_dec(v___x_251_);
v___x_253_ = l_Int_Internal_Linear_Poly_denote(v_ctx_245_, v_p_250_);
v___x_254_ = lean_int_add(v___x_252_, v___x_253_);
lean_dec(v___x_253_);
lean_dec(v___x_252_);
return v___x_254_;
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_denote___boxed(lean_object* v_ctx_255_, lean_object* v_p_256_){
_start:
{
lean_object* v_res_257_; 
v_res_257_ = l_Int_Internal_Linear_Poly_denote(v_ctx_255_, v_p_256_);
lean_dec_ref(v_p_256_);
lean_dec_ref(v_ctx_255_);
return v_res_257_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_addConst(lean_object* v_p_258_, lean_object* v_k_259_){
_start:
{
if (lean_ptr_tag(v_p_258_) == 0)
{
lean_object* v_k_260_; lean_object* v___x_262_; uint8_t v_isShared_263_; uint8_t v_isSharedCheck_268_; 
v_k_260_ = lean_ctor_get(v_p_258_, 0);
v_isSharedCheck_268_ = !lean_is_exclusive(v_p_258_);
if (v_isSharedCheck_268_ == 0)
{
v___x_262_ = v_p_258_;
v_isShared_263_ = v_isSharedCheck_268_;
goto v_resetjp_261_;
}
else
{
lean_inc(v_k_260_);
lean_dec(v_p_258_);
v___x_262_ = lean_box(0);
v_isShared_263_ = v_isSharedCheck_268_;
goto v_resetjp_261_;
}
v_resetjp_261_:
{
lean_object* v___x_264_; lean_object* v___x_266_; 
v___x_264_ = lean_int_add(v_k_259_, v_k_260_);
lean_dec(v_k_260_);
if (v_isShared_263_ == 0)
{
lean_ctor_set(v___x_262_, 0, v___x_264_);
v___x_266_ = v___x_262_;
goto v_reusejp_265_;
}
else
{
lean_object* v_reuseFailAlloc_267_; 
v_reuseFailAlloc_267_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_267_, 0, v___x_264_);
v___x_266_ = v_reuseFailAlloc_267_;
goto v_reusejp_265_;
}
v_reusejp_265_:
{
return v___x_266_;
}
}
}
else
{
lean_object* v_k_269_; lean_object* v_v_270_; lean_object* v_p_271_; lean_object* v___x_273_; uint8_t v_isShared_274_; uint8_t v_isSharedCheck_279_; 
v_k_269_ = lean_ctor_get(v_p_258_, 0);
v_v_270_ = lean_ctor_get(v_p_258_, 1);
v_p_271_ = lean_ctor_get(v_p_258_, 2);
v_isSharedCheck_279_ = !lean_is_exclusive(v_p_258_);
if (v_isSharedCheck_279_ == 0)
{
v___x_273_ = v_p_258_;
v_isShared_274_ = v_isSharedCheck_279_;
goto v_resetjp_272_;
}
else
{
lean_inc(v_p_271_);
lean_inc(v_v_270_);
lean_inc(v_k_269_);
lean_dec(v_p_258_);
v___x_273_ = lean_box(0);
v_isShared_274_ = v_isSharedCheck_279_;
goto v_resetjp_272_;
}
v_resetjp_272_:
{
lean_object* v___x_275_; lean_object* v___x_277_; 
v___x_275_ = l_Int_Internal_Linear_Poly_addConst(v_p_271_, v_k_259_);
if (v_isShared_274_ == 0)
{
lean_ctor_set(v___x_273_, 2, v___x_275_);
v___x_277_ = v___x_273_;
goto v_reusejp_276_;
}
else
{
lean_object* v_reuseFailAlloc_278_; 
v_reuseFailAlloc_278_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_278_, 0, v_k_269_);
lean_ctor_set(v_reuseFailAlloc_278_, 1, v_v_270_);
lean_ctor_set(v_reuseFailAlloc_278_, 2, v___x_275_);
v___x_277_ = v_reuseFailAlloc_278_;
goto v_reusejp_276_;
}
v_reusejp_276_:
{
return v___x_277_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_addConst___boxed(lean_object* v_p_280_, lean_object* v_k_281_){
_start:
{
lean_object* v_res_282_; 
v_res_282_ = l_Int_Internal_Linear_Poly_addConst(v_p_280_, v_k_281_);
lean_dec(v_k_281_);
return v_res_282_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_insert(lean_object* v_k_283_, lean_object* v_v_284_, lean_object* v_p_285_){
_start:
{
if (lean_ptr_tag(v_p_285_) == 0)
{
lean_object* v___x_286_; 
v___x_286_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_286_, 0, v_k_283_);
lean_ctor_set(v___x_286_, 1, v_v_284_);
lean_ctor_set(v___x_286_, 2, v_p_285_);
return v___x_286_;
}
else
{
lean_object* v_k_287_; lean_object* v_v_288_; lean_object* v_p_289_; uint8_t v___x_290_; 
v_k_287_ = lean_ctor_get(v_p_285_, 0);
v_v_288_ = lean_ctor_get(v_p_285_, 1);
v_p_289_ = lean_ctor_get(v_p_285_, 2);
v___x_290_ = lean_nat_dec_lt(v_v_288_, v_v_284_);
if (v___x_290_ == 0)
{
lean_object* v___x_292_; uint8_t v_isShared_293_; uint8_t v_isSharedCheck_305_; 
lean_inc_ref(v_p_289_);
lean_inc(v_v_288_);
lean_inc(v_k_287_);
v_isSharedCheck_305_ = !lean_is_exclusive(v_p_285_);
if (v_isSharedCheck_305_ == 0)
{
lean_object* v_unused_306_; lean_object* v_unused_307_; lean_object* v_unused_308_; 
v_unused_306_ = lean_ctor_get(v_p_285_, 2);
lean_dec(v_unused_306_);
v_unused_307_ = lean_ctor_get(v_p_285_, 1);
lean_dec(v_unused_307_);
v_unused_308_ = lean_ctor_get(v_p_285_, 0);
lean_dec(v_unused_308_);
v___x_292_ = v_p_285_;
v_isShared_293_ = v_isSharedCheck_305_;
goto v_resetjp_291_;
}
else
{
lean_dec(v_p_285_);
v___x_292_ = lean_box(0);
v_isShared_293_ = v_isSharedCheck_305_;
goto v_resetjp_291_;
}
v_resetjp_291_:
{
uint8_t v___x_294_; 
v___x_294_ = lean_nat_dec_eq(v_v_284_, v_v_288_);
if (v___x_294_ == 0)
{
lean_object* v___x_295_; lean_object* v___x_297_; 
v___x_295_ = l_Int_Internal_Linear_Poly_insert(v_k_283_, v_v_284_, v_p_289_);
if (v_isShared_293_ == 0)
{
lean_ctor_set(v___x_292_, 2, v___x_295_);
v___x_297_ = v___x_292_;
goto v_reusejp_296_;
}
else
{
lean_object* v_reuseFailAlloc_298_; 
v_reuseFailAlloc_298_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_298_, 0, v_k_287_);
lean_ctor_set(v_reuseFailAlloc_298_, 1, v_v_288_);
lean_ctor_set(v_reuseFailAlloc_298_, 2, v___x_295_);
v___x_297_ = v_reuseFailAlloc_298_;
goto v_reusejp_296_;
}
v_reusejp_296_:
{
return v___x_297_;
}
}
else
{
lean_object* v___x_299_; lean_object* v___x_300_; uint8_t v___x_301_; 
lean_dec(v_v_284_);
v___x_299_ = lean_int_add(v_k_283_, v_k_287_);
lean_dec(v_k_287_);
lean_dec(v_k_283_);
v___x_300_ = lean_obj_once(&l_Int_Internal_Linear_instInhabitedExpr_default___closed__0, &l_Int_Internal_Linear_instInhabitedExpr_default___closed__0_once, _init_l_Int_Internal_Linear_instInhabitedExpr_default___closed__0);
v___x_301_ = lean_int_dec_eq(v___x_299_, v___x_300_);
if (v___x_301_ == 0)
{
lean_object* v___x_303_; 
if (v_isShared_293_ == 0)
{
lean_ctor_set(v___x_292_, 0, v___x_299_);
v___x_303_ = v___x_292_;
goto v_reusejp_302_;
}
else
{
lean_object* v_reuseFailAlloc_304_; 
v_reuseFailAlloc_304_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_304_, 0, v___x_299_);
lean_ctor_set(v_reuseFailAlloc_304_, 1, v_v_288_);
lean_ctor_set(v_reuseFailAlloc_304_, 2, v_p_289_);
v___x_303_ = v_reuseFailAlloc_304_;
goto v_reusejp_302_;
}
v_reusejp_302_:
{
return v___x_303_;
}
}
else
{
lean_dec(v___x_299_);
lean_del_object(v___x_292_);
lean_dec(v_v_288_);
return v_p_289_;
}
}
}
}
else
{
lean_object* v___x_309_; 
v___x_309_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_309_, 0, v_k_283_);
lean_ctor_set(v___x_309_, 1, v_v_284_);
lean_ctor_set(v___x_309_, 2, v_p_285_);
return v___x_309_;
}
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_norm(lean_object* v_p_310_){
_start:
{
if (lean_ptr_tag(v_p_310_) == 0)
{
return v_p_310_;
}
else
{
lean_object* v_k_311_; lean_object* v_v_312_; lean_object* v_p_313_; lean_object* v___x_314_; lean_object* v___x_315_; 
v_k_311_ = lean_ctor_get(v_p_310_, 0);
lean_inc(v_k_311_);
v_v_312_ = lean_ctor_get(v_p_310_, 1);
lean_inc(v_v_312_);
v_p_313_ = lean_ctor_get(v_p_310_, 2);
lean_inc_ref(v_p_313_);
lean_dec_ref_known(v_p_310_, 3);
v___x_314_ = l_Int_Internal_Linear_Poly_norm(v_p_313_);
v___x_315_ = l_Int_Internal_Linear_Poly_insert(v_k_311_, v_v_312_, v___x_314_);
return v___x_315_;
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_append(lean_object* v_p_u2081_316_, lean_object* v_p_u2082_317_){
_start:
{
if (lean_ptr_tag(v_p_u2081_316_) == 0)
{
lean_object* v_k_318_; lean_object* v___x_319_; 
v_k_318_ = lean_ctor_get(v_p_u2081_316_, 0);
lean_inc(v_k_318_);
lean_dec_ref_known(v_p_u2081_316_, 1);
v___x_319_ = l_Int_Internal_Linear_Poly_addConst(v_p_u2082_317_, v_k_318_);
lean_dec(v_k_318_);
return v___x_319_;
}
else
{
lean_object* v_k_320_; lean_object* v_v_321_; lean_object* v_p_322_; lean_object* v___x_324_; uint8_t v_isShared_325_; uint8_t v_isSharedCheck_330_; 
v_k_320_ = lean_ctor_get(v_p_u2081_316_, 0);
v_v_321_ = lean_ctor_get(v_p_u2081_316_, 1);
v_p_322_ = lean_ctor_get(v_p_u2081_316_, 2);
v_isSharedCheck_330_ = !lean_is_exclusive(v_p_u2081_316_);
if (v_isSharedCheck_330_ == 0)
{
v___x_324_ = v_p_u2081_316_;
v_isShared_325_ = v_isSharedCheck_330_;
goto v_resetjp_323_;
}
else
{
lean_inc(v_p_322_);
lean_inc(v_v_321_);
lean_inc(v_k_320_);
lean_dec(v_p_u2081_316_);
v___x_324_ = lean_box(0);
v_isShared_325_ = v_isSharedCheck_330_;
goto v_resetjp_323_;
}
v_resetjp_323_:
{
lean_object* v___x_326_; lean_object* v___x_328_; 
v___x_326_ = l_Int_Internal_Linear_Poly_append(v_p_322_, v_p_u2082_317_);
if (v_isShared_325_ == 0)
{
lean_ctor_set(v___x_324_, 2, v___x_326_);
v___x_328_ = v___x_324_;
goto v_reusejp_327_;
}
else
{
lean_object* v_reuseFailAlloc_329_; 
v_reuseFailAlloc_329_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_329_, 0, v_k_320_);
lean_ctor_set(v_reuseFailAlloc_329_, 1, v_v_321_);
lean_ctor_set(v_reuseFailAlloc_329_, 2, v___x_326_);
v___x_328_ = v_reuseFailAlloc_329_;
goto v_reusejp_327_;
}
v_reusejp_327_:
{
return v___x_328_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_combine_x27(lean_object* v_fuel_331_, lean_object* v_p_u2081_332_, lean_object* v_p_u2082_333_){
_start:
{
lean_object* v_zero_334_; uint8_t v_isZero_335_; 
v_zero_334_ = lean_unsigned_to_nat(0u);
v_isZero_335_ = lean_nat_dec_eq(v_fuel_331_, v_zero_334_);
if (v_isZero_335_ == 1)
{
lean_object* v___x_336_; 
lean_dec(v_fuel_331_);
v___x_336_ = l_Int_Internal_Linear_Poly_append(v_p_u2081_332_, v_p_u2082_333_);
return v___x_336_;
}
else
{
lean_object* v_one_337_; lean_object* v_n_338_; 
v_one_337_ = lean_unsigned_to_nat(1u);
v_n_338_ = lean_nat_sub(v_fuel_331_, v_one_337_);
lean_dec(v_fuel_331_);
if (lean_ptr_tag(v_p_u2081_332_) == 0)
{
if (lean_ptr_tag(v_p_u2082_333_) == 0)
{
lean_object* v_k_339_; lean_object* v_k_340_; lean_object* v___x_342_; uint8_t v_isShared_343_; uint8_t v_isSharedCheck_348_; 
lean_dec(v_n_338_);
v_k_339_ = lean_ctor_get(v_p_u2081_332_, 0);
lean_inc(v_k_339_);
lean_dec_ref_known(v_p_u2081_332_, 1);
v_k_340_ = lean_ctor_get(v_p_u2082_333_, 0);
v_isSharedCheck_348_ = !lean_is_exclusive(v_p_u2082_333_);
if (v_isSharedCheck_348_ == 0)
{
v___x_342_ = v_p_u2082_333_;
v_isShared_343_ = v_isSharedCheck_348_;
goto v_resetjp_341_;
}
else
{
lean_inc(v_k_340_);
lean_dec(v_p_u2082_333_);
v___x_342_ = lean_box(0);
v_isShared_343_ = v_isSharedCheck_348_;
goto v_resetjp_341_;
}
v_resetjp_341_:
{
lean_object* v___x_344_; lean_object* v___x_346_; 
v___x_344_ = lean_int_add(v_k_339_, v_k_340_);
lean_dec(v_k_340_);
lean_dec(v_k_339_);
if (v_isShared_343_ == 0)
{
lean_ctor_set(v___x_342_, 0, v___x_344_);
v___x_346_ = v___x_342_;
goto v_reusejp_345_;
}
else
{
lean_object* v_reuseFailAlloc_347_; 
v_reuseFailAlloc_347_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_347_, 0, v___x_344_);
v___x_346_ = v_reuseFailAlloc_347_;
goto v_reusejp_345_;
}
v_reusejp_345_:
{
return v___x_346_;
}
}
}
else
{
lean_object* v_k_349_; lean_object* v_v_350_; lean_object* v_p_351_; lean_object* v___x_353_; uint8_t v_isShared_354_; uint8_t v_isSharedCheck_359_; 
v_k_349_ = lean_ctor_get(v_p_u2082_333_, 0);
v_v_350_ = lean_ctor_get(v_p_u2082_333_, 1);
v_p_351_ = lean_ctor_get(v_p_u2082_333_, 2);
v_isSharedCheck_359_ = !lean_is_exclusive(v_p_u2082_333_);
if (v_isSharedCheck_359_ == 0)
{
v___x_353_ = v_p_u2082_333_;
v_isShared_354_ = v_isSharedCheck_359_;
goto v_resetjp_352_;
}
else
{
lean_inc(v_p_351_);
lean_inc(v_v_350_);
lean_inc(v_k_349_);
lean_dec(v_p_u2082_333_);
v___x_353_ = lean_box(0);
v_isShared_354_ = v_isSharedCheck_359_;
goto v_resetjp_352_;
}
v_resetjp_352_:
{
lean_object* v___x_355_; lean_object* v___x_357_; 
v___x_355_ = l_Int_Internal_Linear_Poly_combine_x27(v_n_338_, v_p_u2081_332_, v_p_351_);
if (v_isShared_354_ == 0)
{
lean_ctor_set(v___x_353_, 2, v___x_355_);
v___x_357_ = v___x_353_;
goto v_reusejp_356_;
}
else
{
lean_object* v_reuseFailAlloc_358_; 
v_reuseFailAlloc_358_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_358_, 0, v_k_349_);
lean_ctor_set(v_reuseFailAlloc_358_, 1, v_v_350_);
lean_ctor_set(v_reuseFailAlloc_358_, 2, v___x_355_);
v___x_357_ = v_reuseFailAlloc_358_;
goto v_reusejp_356_;
}
v_reusejp_356_:
{
return v___x_357_;
}
}
}
}
else
{
if (lean_ptr_tag(v_p_u2082_333_) == 0)
{
lean_object* v_k_360_; lean_object* v_v_361_; lean_object* v_p_362_; lean_object* v___x_364_; uint8_t v_isShared_365_; uint8_t v_isSharedCheck_370_; 
v_k_360_ = lean_ctor_get(v_p_u2081_332_, 0);
v_v_361_ = lean_ctor_get(v_p_u2081_332_, 1);
v_p_362_ = lean_ctor_get(v_p_u2081_332_, 2);
v_isSharedCheck_370_ = !lean_is_exclusive(v_p_u2081_332_);
if (v_isSharedCheck_370_ == 0)
{
v___x_364_ = v_p_u2081_332_;
v_isShared_365_ = v_isSharedCheck_370_;
goto v_resetjp_363_;
}
else
{
lean_inc(v_p_362_);
lean_inc(v_v_361_);
lean_inc(v_k_360_);
lean_dec(v_p_u2081_332_);
v___x_364_ = lean_box(0);
v_isShared_365_ = v_isSharedCheck_370_;
goto v_resetjp_363_;
}
v_resetjp_363_:
{
lean_object* v___x_366_; lean_object* v___x_368_; 
v___x_366_ = l_Int_Internal_Linear_Poly_combine_x27(v_n_338_, v_p_362_, v_p_u2082_333_);
if (v_isShared_365_ == 0)
{
lean_ctor_set(v___x_364_, 2, v___x_366_);
v___x_368_ = v___x_364_;
goto v_reusejp_367_;
}
else
{
lean_object* v_reuseFailAlloc_369_; 
v_reuseFailAlloc_369_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_369_, 0, v_k_360_);
lean_ctor_set(v_reuseFailAlloc_369_, 1, v_v_361_);
lean_ctor_set(v_reuseFailAlloc_369_, 2, v___x_366_);
v___x_368_ = v_reuseFailAlloc_369_;
goto v_reusejp_367_;
}
v_reusejp_367_:
{
return v___x_368_;
}
}
}
else
{
lean_object* v_k_371_; lean_object* v_v_372_; lean_object* v_p_373_; lean_object* v_k_374_; lean_object* v_v_375_; lean_object* v_p_376_; uint8_t v___x_377_; 
v_k_371_ = lean_ctor_get(v_p_u2081_332_, 0);
v_v_372_ = lean_ctor_get(v_p_u2081_332_, 1);
v_p_373_ = lean_ctor_get(v_p_u2081_332_, 2);
v_k_374_ = lean_ctor_get(v_p_u2082_333_, 0);
v_v_375_ = lean_ctor_get(v_p_u2082_333_, 1);
v_p_376_ = lean_ctor_get(v_p_u2082_333_, 2);
v___x_377_ = lean_nat_dec_eq(v_v_372_, v_v_375_);
if (v___x_377_ == 0)
{
uint8_t v___x_378_; 
v___x_378_ = lean_nat_dec_lt(v_v_375_, v_v_372_);
if (v___x_378_ == 0)
{
lean_object* v___x_380_; uint8_t v_isShared_381_; uint8_t v_isSharedCheck_386_; 
lean_inc_ref(v_p_376_);
lean_inc(v_v_375_);
lean_inc(v_k_374_);
v_isSharedCheck_386_ = !lean_is_exclusive(v_p_u2082_333_);
if (v_isSharedCheck_386_ == 0)
{
lean_object* v_unused_387_; lean_object* v_unused_388_; lean_object* v_unused_389_; 
v_unused_387_ = lean_ctor_get(v_p_u2082_333_, 2);
lean_dec(v_unused_387_);
v_unused_388_ = lean_ctor_get(v_p_u2082_333_, 1);
lean_dec(v_unused_388_);
v_unused_389_ = lean_ctor_get(v_p_u2082_333_, 0);
lean_dec(v_unused_389_);
v___x_380_ = v_p_u2082_333_;
v_isShared_381_ = v_isSharedCheck_386_;
goto v_resetjp_379_;
}
else
{
lean_dec(v_p_u2082_333_);
v___x_380_ = lean_box(0);
v_isShared_381_ = v_isSharedCheck_386_;
goto v_resetjp_379_;
}
v_resetjp_379_:
{
lean_object* v___x_382_; lean_object* v___x_384_; 
v___x_382_ = l_Int_Internal_Linear_Poly_combine_x27(v_n_338_, v_p_u2081_332_, v_p_376_);
if (v_isShared_381_ == 0)
{
lean_ctor_set(v___x_380_, 2, v___x_382_);
v___x_384_ = v___x_380_;
goto v_reusejp_383_;
}
else
{
lean_object* v_reuseFailAlloc_385_; 
v_reuseFailAlloc_385_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_385_, 0, v_k_374_);
lean_ctor_set(v_reuseFailAlloc_385_, 1, v_v_375_);
lean_ctor_set(v_reuseFailAlloc_385_, 2, v___x_382_);
v___x_384_ = v_reuseFailAlloc_385_;
goto v_reusejp_383_;
}
v_reusejp_383_:
{
return v___x_384_;
}
}
}
else
{
lean_object* v___x_391_; uint8_t v_isShared_392_; uint8_t v_isSharedCheck_397_; 
lean_inc_ref(v_p_373_);
lean_inc(v_v_372_);
lean_inc(v_k_371_);
v_isSharedCheck_397_ = !lean_is_exclusive(v_p_u2081_332_);
if (v_isSharedCheck_397_ == 0)
{
lean_object* v_unused_398_; lean_object* v_unused_399_; lean_object* v_unused_400_; 
v_unused_398_ = lean_ctor_get(v_p_u2081_332_, 2);
lean_dec(v_unused_398_);
v_unused_399_ = lean_ctor_get(v_p_u2081_332_, 1);
lean_dec(v_unused_399_);
v_unused_400_ = lean_ctor_get(v_p_u2081_332_, 0);
lean_dec(v_unused_400_);
v___x_391_ = v_p_u2081_332_;
v_isShared_392_ = v_isSharedCheck_397_;
goto v_resetjp_390_;
}
else
{
lean_dec(v_p_u2081_332_);
v___x_391_ = lean_box(0);
v_isShared_392_ = v_isSharedCheck_397_;
goto v_resetjp_390_;
}
v_resetjp_390_:
{
lean_object* v___x_393_; lean_object* v___x_395_; 
v___x_393_ = l_Int_Internal_Linear_Poly_combine_x27(v_n_338_, v_p_373_, v_p_u2082_333_);
if (v_isShared_392_ == 0)
{
lean_ctor_set(v___x_391_, 2, v___x_393_);
v___x_395_ = v___x_391_;
goto v_reusejp_394_;
}
else
{
lean_object* v_reuseFailAlloc_396_; 
v_reuseFailAlloc_396_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_396_, 0, v_k_371_);
lean_ctor_set(v_reuseFailAlloc_396_, 1, v_v_372_);
lean_ctor_set(v_reuseFailAlloc_396_, 2, v___x_393_);
v___x_395_ = v_reuseFailAlloc_396_;
goto v_reusejp_394_;
}
v_reusejp_394_:
{
return v___x_395_;
}
}
}
}
else
{
lean_object* v___x_402_; uint8_t v_isShared_403_; uint8_t v_isSharedCheck_412_; 
lean_inc_ref(v_p_376_);
lean_inc(v_k_374_);
lean_inc_ref(v_p_373_);
lean_inc(v_v_372_);
lean_inc(v_k_371_);
lean_dec_ref_known(v_p_u2081_332_, 3);
v_isSharedCheck_412_ = !lean_is_exclusive(v_p_u2082_333_);
if (v_isSharedCheck_412_ == 0)
{
lean_object* v_unused_413_; lean_object* v_unused_414_; lean_object* v_unused_415_; 
v_unused_413_ = lean_ctor_get(v_p_u2082_333_, 2);
lean_dec(v_unused_413_);
v_unused_414_ = lean_ctor_get(v_p_u2082_333_, 1);
lean_dec(v_unused_414_);
v_unused_415_ = lean_ctor_get(v_p_u2082_333_, 0);
lean_dec(v_unused_415_);
v___x_402_ = v_p_u2082_333_;
v_isShared_403_ = v_isSharedCheck_412_;
goto v_resetjp_401_;
}
else
{
lean_dec(v_p_u2082_333_);
v___x_402_ = lean_box(0);
v_isShared_403_ = v_isSharedCheck_412_;
goto v_resetjp_401_;
}
v_resetjp_401_:
{
lean_object* v_a_404_; lean_object* v___x_405_; uint8_t v___x_406_; 
v_a_404_ = lean_int_add(v_k_371_, v_k_374_);
lean_dec(v_k_374_);
lean_dec(v_k_371_);
v___x_405_ = lean_obj_once(&l_Int_Internal_Linear_instInhabitedExpr_default___closed__0, &l_Int_Internal_Linear_instInhabitedExpr_default___closed__0_once, _init_l_Int_Internal_Linear_instInhabitedExpr_default___closed__0);
v___x_406_ = lean_int_dec_eq(v_a_404_, v___x_405_);
if (v___x_406_ == 0)
{
lean_object* v___x_407_; lean_object* v___x_409_; 
v___x_407_ = l_Int_Internal_Linear_Poly_combine_x27(v_n_338_, v_p_373_, v_p_376_);
if (v_isShared_403_ == 0)
{
lean_ctor_set(v___x_402_, 2, v___x_407_);
lean_ctor_set(v___x_402_, 1, v_v_372_);
lean_ctor_set(v___x_402_, 0, v_a_404_);
v___x_409_ = v___x_402_;
goto v_reusejp_408_;
}
else
{
lean_object* v_reuseFailAlloc_410_; 
v_reuseFailAlloc_410_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_410_, 0, v_a_404_);
lean_ctor_set(v_reuseFailAlloc_410_, 1, v_v_372_);
lean_ctor_set(v_reuseFailAlloc_410_, 2, v___x_407_);
v___x_409_ = v_reuseFailAlloc_410_;
goto v_reusejp_408_;
}
v_reusejp_408_:
{
return v___x_409_;
}
}
else
{
lean_dec(v_a_404_);
lean_del_object(v___x_402_);
lean_dec(v_v_372_);
v_fuel_331_ = v_n_338_;
v_p_u2081_332_ = v_p_373_;
v_p_u2082_333_ = v_p_376_;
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
lean_object* v___x_416_; 
v___x_416_ = lean_unsigned_to_nat(100000000u);
return v___x_416_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_combine(lean_object* v_p_u2081_417_, lean_object* v_p_u2082_418_){
_start:
{
lean_object* v___x_419_; lean_object* v___x_420_; 
v___x_419_ = lean_unsigned_to_nat(100000000u);
v___x_420_ = l_Int_Internal_Linear_Poly_combine_x27(v___x_419_, v_p_u2081_417_, v_p_u2082_418_);
return v___x_420_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_toPoly_x27_go(lean_object* v_coeff_421_, lean_object* v_a_422_, lean_object* v_a_423_){
_start:
{
switch(lean_ptr_tag(v_a_422_))
{
case 0:
{
lean_object* v_v_424_; lean_object* v___x_425_; uint8_t v___x_426_; 
v_v_424_ = lean_ctor_get(v_a_422_, 0);
v___x_425_ = lean_obj_once(&l_Int_Internal_Linear_instInhabitedExpr_default___closed__0, &l_Int_Internal_Linear_instInhabitedExpr_default___closed__0_once, _init_l_Int_Internal_Linear_instInhabitedExpr_default___closed__0);
v___x_426_ = lean_int_dec_eq(v_v_424_, v___x_425_);
if (v___x_426_ == 0)
{
lean_object* v___x_427_; lean_object* v___x_428_; 
v___x_427_ = lean_int_mul(v_coeff_421_, v_v_424_);
lean_dec(v_coeff_421_);
v___x_428_ = l_Int_Internal_Linear_Poly_addConst(v_a_423_, v___x_427_);
lean_dec(v___x_427_);
return v___x_428_;
}
else
{
lean_dec(v_coeff_421_);
return v_a_423_;
}
}
case 1:
{
lean_object* v_i_429_; lean_object* v___x_430_; 
v_i_429_ = lean_ctor_get(v_a_422_, 0);
lean_inc(v_i_429_);
v___x_430_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_430_, 0, v_coeff_421_);
lean_ctor_set(v___x_430_, 1, v_i_429_);
lean_ctor_set(v___x_430_, 2, v_a_423_);
return v___x_430_;
}
case 2:
{
lean_object* v_a_431_; lean_object* v_b_432_; lean_object* v___x_433_; 
v_a_431_ = lean_ctor_get(v_a_422_, 0);
v_b_432_ = lean_ctor_get(v_a_422_, 1);
lean_inc(v_coeff_421_);
v___x_433_ = l_Int_Internal_Linear_Expr_toPoly_x27_go(v_coeff_421_, v_b_432_, v_a_423_);
v_a_422_ = v_a_431_;
v_a_423_ = v___x_433_;
goto _start;
}
case 3:
{
lean_object* v_a_435_; lean_object* v_b_436_; lean_object* v___x_437_; lean_object* v___x_438_; 
v_a_435_ = lean_ctor_get(v_a_422_, 0);
v_b_436_ = lean_ctor_get(v_a_422_, 1);
v___x_437_ = lean_int_neg(v_coeff_421_);
v___x_438_ = l_Int_Internal_Linear_Expr_toPoly_x27_go(v___x_437_, v_b_436_, v_a_423_);
v_a_422_ = v_a_435_;
v_a_423_ = v___x_438_;
goto _start;
}
case 4:
{
lean_object* v_a_440_; lean_object* v___x_441_; 
v_a_440_ = lean_ctor_get(v_a_422_, 0);
v___x_441_ = lean_int_neg(v_coeff_421_);
lean_dec(v_coeff_421_);
v_coeff_421_ = v___x_441_;
v_a_422_ = v_a_440_;
goto _start;
}
case 5:
{
lean_object* v_k_443_; lean_object* v_a_444_; lean_object* v___x_445_; uint8_t v___x_446_; 
v_k_443_ = lean_ctor_get(v_a_422_, 0);
v_a_444_ = lean_ctor_get(v_a_422_, 1);
v___x_445_ = lean_obj_once(&l_Int_Internal_Linear_instInhabitedExpr_default___closed__0, &l_Int_Internal_Linear_instInhabitedExpr_default___closed__0_once, _init_l_Int_Internal_Linear_instInhabitedExpr_default___closed__0);
v___x_446_ = lean_int_dec_eq(v_k_443_, v___x_445_);
if (v___x_446_ == 0)
{
lean_object* v___x_447_; 
v___x_447_ = lean_int_mul(v_coeff_421_, v_k_443_);
lean_dec(v_coeff_421_);
v_coeff_421_ = v___x_447_;
v_a_422_ = v_a_444_;
goto _start;
}
else
{
lean_dec(v_coeff_421_);
return v_a_423_;
}
}
case 6:
{
lean_object* v_a_449_; lean_object* v_k_450_; lean_object* v___x_451_; uint8_t v___x_452_; 
v_a_449_ = lean_ctor_get(v_a_422_, 0);
v_k_450_ = lean_ctor_get(v_a_422_, 1);
v___x_451_ = lean_obj_once(&l_Int_Internal_Linear_instInhabitedExpr_default___closed__0, &l_Int_Internal_Linear_instInhabitedExpr_default___closed__0_once, _init_l_Int_Internal_Linear_instInhabitedExpr_default___closed__0);
v___x_452_ = lean_int_dec_eq(v_k_450_, v___x_451_);
if (v___x_452_ == 0)
{
lean_object* v___x_453_; 
v___x_453_ = lean_int_mul(v_coeff_421_, v_k_450_);
lean_dec(v_coeff_421_);
v_coeff_421_ = v___x_453_;
v_a_422_ = v_a_449_;
goto _start;
}
else
{
lean_dec(v_coeff_421_);
return v_a_423_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_toPoly_x27_go___boxed(lean_object* v_coeff_455_, lean_object* v_a_456_, lean_object* v_a_457_){
_start:
{
lean_object* v_res_458_; 
v_res_458_ = l_Int_Internal_Linear_Expr_toPoly_x27_go(v_coeff_455_, v_a_456_, v_a_457_);
lean_dec_ref(v_a_456_);
return v_res_458_;
}
}
static lean_object* _init_l_Int_Internal_Linear_Expr_toPoly_x27___closed__0(void){
_start:
{
lean_object* v___x_459_; lean_object* v___x_460_; 
v___x_459_ = lean_unsigned_to_nat(1u);
v___x_460_ = lean_nat_to_int(v___x_459_);
return v___x_460_;
}
}
static lean_object* _init_l_Int_Internal_Linear_Expr_toPoly_x27___closed__1(void){
_start:
{
lean_object* v___x_461_; lean_object* v___x_462_; 
v___x_461_ = lean_obj_once(&l_Int_Internal_Linear_instInhabitedExpr_default___closed__0, &l_Int_Internal_Linear_instInhabitedExpr_default___closed__0_once, _init_l_Int_Internal_Linear_instInhabitedExpr_default___closed__0);
v___x_462_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_462_, 0, v___x_461_);
return v___x_462_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_toPoly_x27(lean_object* v_e_463_){
_start:
{
lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___x_466_; 
v___x_464_ = lean_obj_once(&l_Int_Internal_Linear_Expr_toPoly_x27___closed__0, &l_Int_Internal_Linear_Expr_toPoly_x27___closed__0_once, _init_l_Int_Internal_Linear_Expr_toPoly_x27___closed__0);
v___x_465_ = lean_obj_once(&l_Int_Internal_Linear_Expr_toPoly_x27___closed__1, &l_Int_Internal_Linear_Expr_toPoly_x27___closed__1_once, _init_l_Int_Internal_Linear_Expr_toPoly_x27___closed__1);
v___x_466_ = l_Int_Internal_Linear_Expr_toPoly_x27_go(v___x_464_, v_e_463_, v___x_465_);
return v___x_466_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_toPoly_x27___boxed(lean_object* v_e_467_){
_start:
{
lean_object* v_res_468_; 
v_res_468_ = l_Int_Internal_Linear_Expr_toPoly_x27(v_e_467_);
lean_dec_ref(v_e_467_);
return v_res_468_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_norm(lean_object* v_e_469_){
_start:
{
lean_object* v___x_470_; lean_object* v___x_471_; 
v___x_470_ = l_Int_Internal_Linear_Expr_toPoly_x27(v_e_469_);
v___x_471_ = l_Int_Internal_Linear_Poly_norm(v___x_470_);
return v___x_471_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Expr_norm___boxed(lean_object* v_e_472_){
_start:
{
lean_object* v_res_473_; 
v_res_473_ = l_Int_Internal_Linear_Expr_norm(v_e_472_);
lean_dec_ref(v_e_472_);
return v_res_473_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_cdiv(lean_object* v_a_474_, lean_object* v_b_475_){
_start:
{
lean_object* v___x_476_; lean_object* v___x_477_; lean_object* v___x_478_; 
v___x_476_ = lean_int_neg(v_a_474_);
v___x_477_ = lean_int_ediv(v___x_476_, v_b_475_);
lean_dec(v___x_476_);
v___x_478_ = lean_int_neg(v___x_477_);
lean_dec(v___x_477_);
return v___x_478_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_cdiv___boxed(lean_object* v_a_479_, lean_object* v_b_480_){
_start:
{
lean_object* v_res_481_; 
v_res_481_ = l_Int_Internal_Linear_cdiv(v_a_479_, v_b_480_);
lean_dec(v_b_480_);
lean_dec(v_a_479_);
return v_res_481_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_cmod(lean_object* v_a_482_, lean_object* v_b_483_){
_start:
{
lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v___x_486_; 
v___x_484_ = lean_int_neg(v_a_482_);
v___x_485_ = lean_int_emod(v___x_484_, v_b_483_);
lean_dec(v___x_484_);
v___x_486_ = lean_int_neg(v___x_485_);
lean_dec(v___x_485_);
return v___x_486_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_cmod___boxed(lean_object* v_a_487_, lean_object* v_b_488_){
_start:
{
lean_object* v_res_489_; 
v_res_489_ = l_Int_Internal_Linear_cmod(v_a_487_, v_b_488_);
lean_dec(v_b_488_);
lean_dec(v_a_487_);
return v_res_489_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_getConst(lean_object* v_x_490_){
_start:
{
if (lean_ptr_tag(v_x_490_) == 0)
{
lean_object* v_k_491_; 
v_k_491_ = lean_ctor_get(v_x_490_, 0);
lean_inc(v_k_491_);
return v_k_491_;
}
else
{
lean_object* v_p_492_; 
v_p_492_ = lean_ctor_get(v_x_490_, 2);
v_x_490_ = v_p_492_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_getConst___boxed(lean_object* v_x_494_){
_start:
{
lean_object* v_res_495_; 
v_res_495_ = l_Int_Internal_Linear_Poly_getConst(v_x_494_);
lean_dec_ref(v_x_494_);
return v_res_495_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_div(lean_object* v_k_496_, lean_object* v_x_497_){
_start:
{
if (lean_ptr_tag(v_x_497_) == 0)
{
lean_object* v_k_498_; lean_object* v___x_500_; uint8_t v_isShared_501_; uint8_t v_isSharedCheck_506_; 
v_k_498_ = lean_ctor_get(v_x_497_, 0);
v_isSharedCheck_506_ = !lean_is_exclusive(v_x_497_);
if (v_isSharedCheck_506_ == 0)
{
v___x_500_ = v_x_497_;
v_isShared_501_ = v_isSharedCheck_506_;
goto v_resetjp_499_;
}
else
{
lean_inc(v_k_498_);
lean_dec(v_x_497_);
v___x_500_ = lean_box(0);
v_isShared_501_ = v_isSharedCheck_506_;
goto v_resetjp_499_;
}
v_resetjp_499_:
{
lean_object* v___x_502_; lean_object* v___x_504_; 
v___x_502_ = l_Int_Internal_Linear_cdiv(v_k_498_, v_k_496_);
lean_dec(v_k_498_);
if (v_isShared_501_ == 0)
{
lean_ctor_set(v___x_500_, 0, v___x_502_);
v___x_504_ = v___x_500_;
goto v_reusejp_503_;
}
else
{
lean_object* v_reuseFailAlloc_505_; 
v_reuseFailAlloc_505_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_505_, 0, v___x_502_);
v___x_504_ = v_reuseFailAlloc_505_;
goto v_reusejp_503_;
}
v_reusejp_503_:
{
return v___x_504_;
}
}
}
else
{
lean_object* v_k_507_; lean_object* v_v_508_; lean_object* v_p_509_; lean_object* v___x_511_; uint8_t v_isShared_512_; uint8_t v_isSharedCheck_518_; 
v_k_507_ = lean_ctor_get(v_x_497_, 0);
v_v_508_ = lean_ctor_get(v_x_497_, 1);
v_p_509_ = lean_ctor_get(v_x_497_, 2);
v_isSharedCheck_518_ = !lean_is_exclusive(v_x_497_);
if (v_isSharedCheck_518_ == 0)
{
v___x_511_ = v_x_497_;
v_isShared_512_ = v_isSharedCheck_518_;
goto v_resetjp_510_;
}
else
{
lean_inc(v_p_509_);
lean_inc(v_v_508_);
lean_inc(v_k_507_);
lean_dec(v_x_497_);
v___x_511_ = lean_box(0);
v_isShared_512_ = v_isSharedCheck_518_;
goto v_resetjp_510_;
}
v_resetjp_510_:
{
lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v___x_516_; 
v___x_513_ = lean_int_ediv(v_k_507_, v_k_496_);
lean_dec(v_k_507_);
v___x_514_ = l_Int_Internal_Linear_Poly_div(v_k_496_, v_p_509_);
if (v_isShared_512_ == 0)
{
lean_ctor_set(v___x_511_, 2, v___x_514_);
lean_ctor_set(v___x_511_, 0, v___x_513_);
v___x_516_ = v___x_511_;
goto v_reusejp_515_;
}
else
{
lean_object* v_reuseFailAlloc_517_; 
v_reuseFailAlloc_517_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_517_, 0, v___x_513_);
lean_ctor_set(v_reuseFailAlloc_517_, 1, v_v_508_);
lean_ctor_set(v_reuseFailAlloc_517_, 2, v___x_514_);
v___x_516_ = v_reuseFailAlloc_517_;
goto v_reusejp_515_;
}
v_reusejp_515_:
{
return v___x_516_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_div___boxed(lean_object* v_k_519_, lean_object* v_x_520_){
_start:
{
lean_object* v_res_521_; 
v_res_521_ = l_Int_Internal_Linear_Poly_div(v_k_519_, v_x_520_);
lean_dec(v_k_519_);
return v_res_521_;
}
}
LEAN_EXPORT uint8_t l_Int_Internal_Linear_Poly_divCoeffs(lean_object* v_k_522_, lean_object* v_x_523_){
_start:
{
if (lean_ptr_tag(v_x_523_) == 0)
{
uint8_t v___x_524_; 
v___x_524_ = 1;
return v___x_524_;
}
else
{
lean_object* v_k_525_; lean_object* v_p_526_; lean_object* v___x_527_; lean_object* v___x_528_; uint8_t v___x_529_; 
v_k_525_ = lean_ctor_get(v_x_523_, 0);
v_p_526_ = lean_ctor_get(v_x_523_, 2);
v___x_527_ = lean_int_emod(v_k_525_, v_k_522_);
v___x_528_ = lean_obj_once(&l_Int_Internal_Linear_instInhabitedExpr_default___closed__0, &l_Int_Internal_Linear_instInhabitedExpr_default___closed__0_once, _init_l_Int_Internal_Linear_instInhabitedExpr_default___closed__0);
v___x_529_ = lean_int_dec_eq(v___x_527_, v___x_528_);
lean_dec(v___x_527_);
if (v___x_529_ == 0)
{
return v___x_529_;
}
else
{
v_x_523_ = v_p_526_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_divCoeffs___boxed(lean_object* v_k_531_, lean_object* v_x_532_){
_start:
{
uint8_t v_res_533_; lean_object* v_r_534_; 
v_res_533_ = l_Int_Internal_Linear_Poly_divCoeffs(v_k_531_, v_x_532_);
lean_dec_ref(v_x_532_);
lean_dec(v_k_531_);
v_r_534_ = lean_box(v_res_533_);
return v_r_534_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_mul_x27(lean_object* v_p_535_, lean_object* v_k_536_){
_start:
{
if (lean_ptr_tag(v_p_535_) == 0)
{
lean_object* v_k_537_; lean_object* v___x_539_; uint8_t v_isShared_540_; uint8_t v_isSharedCheck_545_; 
v_k_537_ = lean_ctor_get(v_p_535_, 0);
v_isSharedCheck_545_ = !lean_is_exclusive(v_p_535_);
if (v_isSharedCheck_545_ == 0)
{
v___x_539_ = v_p_535_;
v_isShared_540_ = v_isSharedCheck_545_;
goto v_resetjp_538_;
}
else
{
lean_inc(v_k_537_);
lean_dec(v_p_535_);
v___x_539_ = lean_box(0);
v_isShared_540_ = v_isSharedCheck_545_;
goto v_resetjp_538_;
}
v_resetjp_538_:
{
lean_object* v___x_541_; lean_object* v___x_543_; 
v___x_541_ = lean_int_mul(v_k_536_, v_k_537_);
lean_dec(v_k_537_);
if (v_isShared_540_ == 0)
{
lean_ctor_set(v___x_539_, 0, v___x_541_);
v___x_543_ = v___x_539_;
goto v_reusejp_542_;
}
else
{
lean_object* v_reuseFailAlloc_544_; 
v_reuseFailAlloc_544_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_544_, 0, v___x_541_);
v___x_543_ = v_reuseFailAlloc_544_;
goto v_reusejp_542_;
}
v_reusejp_542_:
{
return v___x_543_;
}
}
}
else
{
lean_object* v_k_546_; lean_object* v_v_547_; lean_object* v_p_548_; lean_object* v___x_550_; uint8_t v_isShared_551_; uint8_t v_isSharedCheck_557_; 
v_k_546_ = lean_ctor_get(v_p_535_, 0);
v_v_547_ = lean_ctor_get(v_p_535_, 1);
v_p_548_ = lean_ctor_get(v_p_535_, 2);
v_isSharedCheck_557_ = !lean_is_exclusive(v_p_535_);
if (v_isSharedCheck_557_ == 0)
{
v___x_550_ = v_p_535_;
v_isShared_551_ = v_isSharedCheck_557_;
goto v_resetjp_549_;
}
else
{
lean_inc(v_p_548_);
lean_inc(v_v_547_);
lean_inc(v_k_546_);
lean_dec(v_p_535_);
v___x_550_ = lean_box(0);
v_isShared_551_ = v_isSharedCheck_557_;
goto v_resetjp_549_;
}
v_resetjp_549_:
{
lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___x_555_; 
v___x_552_ = lean_int_mul(v_k_536_, v_k_546_);
lean_dec(v_k_546_);
v___x_553_ = l_Int_Internal_Linear_Poly_mul_x27(v_p_548_, v_k_536_);
if (v_isShared_551_ == 0)
{
lean_ctor_set(v___x_550_, 2, v___x_553_);
lean_ctor_set(v___x_550_, 0, v___x_552_);
v___x_555_ = v___x_550_;
goto v_reusejp_554_;
}
else
{
lean_object* v_reuseFailAlloc_556_; 
v_reuseFailAlloc_556_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_556_, 0, v___x_552_);
lean_ctor_set(v_reuseFailAlloc_556_, 1, v_v_547_);
lean_ctor_set(v_reuseFailAlloc_556_, 2, v___x_553_);
v___x_555_ = v_reuseFailAlloc_556_;
goto v_reusejp_554_;
}
v_reusejp_554_:
{
return v___x_555_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_mul_x27___boxed(lean_object* v_p_558_, lean_object* v_k_559_){
_start:
{
lean_object* v_res_560_; 
v_res_560_ = l_Int_Internal_Linear_Poly_mul_x27(v_p_558_, v_k_559_);
lean_dec(v_k_559_);
return v_res_560_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_mul(lean_object* v_p_561_, lean_object* v_k_562_){
_start:
{
lean_object* v___x_563_; uint8_t v___x_564_; 
v___x_563_ = lean_obj_once(&l_Int_Internal_Linear_instInhabitedExpr_default___closed__0, &l_Int_Internal_Linear_instInhabitedExpr_default___closed__0_once, _init_l_Int_Internal_Linear_instInhabitedExpr_default___closed__0);
v___x_564_ = lean_int_dec_eq(v_k_562_, v___x_563_);
if (v___x_564_ == 0)
{
lean_object* v___x_565_; 
v___x_565_ = l_Int_Internal_Linear_Poly_mul_x27(v_p_561_, v_k_562_);
return v___x_565_;
}
else
{
lean_object* v___x_566_; 
lean_dec_ref(v_p_561_);
v___x_566_ = lean_obj_once(&l_Int_Internal_Linear_Expr_toPoly_x27___closed__1, &l_Int_Internal_Linear_Expr_toPoly_x27___closed__1_once, _init_l_Int_Internal_Linear_Expr_toPoly_x27___closed__1);
return v___x_566_;
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_mul___boxed(lean_object* v_p_567_, lean_object* v_k_568_){
_start:
{
lean_object* v_res_569_; 
v_res_569_ = l_Int_Internal_Linear_Poly_mul(v_p_567_, v_k_568_);
lean_dec(v_k_568_);
return v_res_569_;
}
}
LEAN_EXPORT uint8_t l_Int_Internal_Linear_Poly_isUnsatEq(lean_object* v_p_570_){
_start:
{
if (lean_ptr_tag(v_p_570_) == 0)
{
lean_object* v_k_571_; lean_object* v___x_572_; uint8_t v___x_573_; 
v_k_571_ = lean_ctor_get(v_p_570_, 0);
v___x_572_ = lean_obj_once(&l_Int_Internal_Linear_instInhabitedExpr_default___closed__0, &l_Int_Internal_Linear_instInhabitedExpr_default___closed__0_once, _init_l_Int_Internal_Linear_instInhabitedExpr_default___closed__0);
v___x_573_ = lean_int_dec_eq(v_k_571_, v___x_572_);
if (v___x_573_ == 0)
{
uint8_t v___x_574_; 
v___x_574_ = 1;
return v___x_574_;
}
else
{
uint8_t v___x_575_; 
v___x_575_ = 0;
return v___x_575_;
}
}
else
{
uint8_t v___x_576_; 
v___x_576_ = 0;
return v___x_576_;
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_isUnsatEq___boxed(lean_object* v_p_577_){
_start:
{
uint8_t v_res_578_; lean_object* v_r_579_; 
v_res_578_ = l_Int_Internal_Linear_Poly_isUnsatEq(v_p_577_);
lean_dec_ref(v_p_577_);
v_r_579_ = lean_box(v_res_578_);
return v_r_579_;
}
}
LEAN_EXPORT uint8_t l_Int_Internal_Linear_Poly_isValidEq(lean_object* v_p_580_){
_start:
{
if (lean_ptr_tag(v_p_580_) == 0)
{
lean_object* v_k_581_; lean_object* v___x_582_; uint8_t v___x_583_; 
v_k_581_ = lean_ctor_get(v_p_580_, 0);
v___x_582_ = lean_obj_once(&l_Int_Internal_Linear_instInhabitedExpr_default___closed__0, &l_Int_Internal_Linear_instInhabitedExpr_default___closed__0_once, _init_l_Int_Internal_Linear_instInhabitedExpr_default___closed__0);
v___x_583_ = lean_int_dec_eq(v_k_581_, v___x_582_);
return v___x_583_;
}
else
{
uint8_t v___x_584_; 
v___x_584_ = 0;
return v___x_584_;
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_isValidEq___boxed(lean_object* v_p_585_){
_start:
{
uint8_t v_res_586_; lean_object* v_r_587_; 
v_res_586_ = l_Int_Internal_Linear_Poly_isValidEq(v_p_585_);
lean_dec_ref(v_p_585_);
v_r_587_ = lean_box(v_res_586_);
return v_r_587_;
}
}
LEAN_EXPORT uint8_t l_Int_Internal_Linear_Poly_isUnsatLe(lean_object* v_p_588_){
_start:
{
if (lean_ptr_tag(v_p_588_) == 0)
{
lean_object* v_k_589_; lean_object* v___x_590_; uint8_t v___x_591_; 
v_k_589_ = lean_ctor_get(v_p_588_, 0);
v___x_590_ = lean_obj_once(&l_Int_Internal_Linear_instInhabitedExpr_default___closed__0, &l_Int_Internal_Linear_instInhabitedExpr_default___closed__0_once, _init_l_Int_Internal_Linear_instInhabitedExpr_default___closed__0);
v___x_591_ = lean_int_dec_lt(v___x_590_, v_k_589_);
return v___x_591_;
}
else
{
uint8_t v___x_592_; 
v___x_592_ = 0;
return v___x_592_;
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_isUnsatLe___boxed(lean_object* v_p_593_){
_start:
{
uint8_t v_res_594_; lean_object* v_r_595_; 
v_res_594_ = l_Int_Internal_Linear_Poly_isUnsatLe(v_p_593_);
lean_dec_ref(v_p_593_);
v_r_595_ = lean_box(v_res_594_);
return v_r_595_;
}
}
LEAN_EXPORT uint8_t l_Int_Internal_Linear_Poly_isValidLe(lean_object* v_p_596_){
_start:
{
if (lean_ptr_tag(v_p_596_) == 0)
{
lean_object* v_k_597_; lean_object* v___x_598_; uint8_t v___x_599_; 
v_k_597_ = lean_ctor_get(v_p_596_, 0);
v___x_598_ = lean_obj_once(&l_Int_Internal_Linear_instInhabitedExpr_default___closed__0, &l_Int_Internal_Linear_instInhabitedExpr_default___closed__0_once, _init_l_Int_Internal_Linear_instInhabitedExpr_default___closed__0);
v___x_599_ = lean_int_dec_le(v_k_597_, v___x_598_);
return v___x_599_;
}
else
{
uint8_t v___x_600_; 
v___x_600_ = 0;
return v___x_600_;
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_isValidLe___boxed(lean_object* v_p_601_){
_start:
{
uint8_t v_res_602_; lean_object* v_r_603_; 
v_res_602_ = l_Int_Internal_Linear_Poly_isValidLe(v_p_601_);
lean_dec_ref(v_p_601_);
v_r_603_ = lean_box(v_res_602_);
return v_r_603_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Linear_0__Int_Internal_Linear_gcd(lean_object* v_a_604_, lean_object* v_b_605_){
_start:
{
lean_object* v___x_606_; lean_object* v___x_607_; 
v___x_606_ = l_Int_gcd(v_a_604_, v_b_605_);
v___x_607_ = lean_nat_to_int(v___x_606_);
return v___x_607_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Linear_0__Int_Internal_Linear_gcd___boxed(lean_object* v_a_608_, lean_object* v_b_609_){
_start:
{
lean_object* v_res_610_; 
v_res_610_ = l___private_Init_Data_Int_Linear_0__Int_Internal_Linear_gcd(v_a_608_, v_b_609_);
lean_dec(v_b_609_);
lean_dec(v_a_608_);
return v_res_610_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Int_Internal_Linear_Poly_gcdCoeffs_spec__0(lean_object* v_a_611_){
_start:
{
lean_object* v___x_612_; 
v___x_612_ = lean_nat_to_int(v_a_611_);
return v___x_612_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_gcdCoeffs(lean_object* v_x_613_, lean_object* v_x_614_){
_start:
{
if (lean_ptr_tag(v_x_613_) == 0)
{
return v_x_614_;
}
else
{
lean_object* v_k_615_; lean_object* v_p_616_; lean_object* v___x_617_; lean_object* v___x_618_; 
v_k_615_ = lean_ctor_get(v_x_613_, 0);
v_p_616_ = lean_ctor_get(v_x_613_, 2);
v___x_617_ = l_Int_gcd(v_k_615_, v_x_614_);
lean_dec(v_x_614_);
v___x_618_ = lean_nat_to_int(v___x_617_);
v_x_613_ = v_p_616_;
v_x_614_ = v___x_618_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_gcdCoeffs___boxed(lean_object* v_x_620_, lean_object* v_x_621_){
_start:
{
lean_object* v_res_622_; 
v_res_622_ = l_Int_Internal_Linear_Poly_gcdCoeffs(v_x_620_, v_x_621_);
lean_dec_ref(v_x_620_);
return v_res_622_;
}
}
LEAN_EXPORT uint8_t l_Int_Internal_Linear_Poly_isUnsatDvd(lean_object* v_k_623_, lean_object* v_p_624_){
_start:
{
lean_object* v___x_625_; lean_object* v___x_626_; lean_object* v___x_627_; lean_object* v___x_628_; uint8_t v___x_629_; 
v___x_625_ = l_Int_Internal_Linear_Poly_getConst(v_p_624_);
v___x_626_ = l_Int_Internal_Linear_Poly_gcdCoeffs(v_p_624_, v_k_623_);
v___x_627_ = lean_int_emod(v___x_625_, v___x_626_);
lean_dec(v___x_626_);
lean_dec(v___x_625_);
v___x_628_ = lean_obj_once(&l_Int_Internal_Linear_instInhabitedExpr_default___closed__0, &l_Int_Internal_Linear_instInhabitedExpr_default___closed__0_once, _init_l_Int_Internal_Linear_instInhabitedExpr_default___closed__0);
v___x_629_ = lean_int_dec_eq(v___x_627_, v___x_628_);
lean_dec(v___x_627_);
if (v___x_629_ == 0)
{
uint8_t v___x_630_; 
v___x_630_ = 1;
return v___x_630_;
}
else
{
uint8_t v___x_631_; 
v___x_631_ = 0;
return v___x_631_;
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_isUnsatDvd___boxed(lean_object* v_k_632_, lean_object* v_p_633_){
_start:
{
uint8_t v_res_634_; lean_object* v_r_635_; 
v_res_634_ = l_Int_Internal_Linear_Poly_isUnsatDvd(v_k_632_, v_p_633_);
lean_dec_ref(v_p_633_);
v_r_635_ = lean_box(v_res_634_);
return v_r_635_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_bmodCoeffs(lean_object* v_m_636_, lean_object* v_x_637_){
_start:
{
if (lean_ptr_tag(v_x_637_) == 0)
{
lean_object* v_k_638_; lean_object* v___x_640_; uint8_t v_isShared_641_; uint8_t v_isSharedCheck_646_; 
v_k_638_ = lean_ctor_get(v_x_637_, 0);
v_isSharedCheck_646_ = !lean_is_exclusive(v_x_637_);
if (v_isSharedCheck_646_ == 0)
{
v___x_640_ = v_x_637_;
v_isShared_641_ = v_isSharedCheck_646_;
goto v_resetjp_639_;
}
else
{
lean_inc(v_k_638_);
lean_dec(v_x_637_);
v___x_640_ = lean_box(0);
v_isShared_641_ = v_isSharedCheck_646_;
goto v_resetjp_639_;
}
v_resetjp_639_:
{
lean_object* v___x_642_; lean_object* v___x_644_; 
v___x_642_ = l_Int_bmod(v_k_638_, v_m_636_);
lean_dec(v_k_638_);
if (v_isShared_641_ == 0)
{
lean_ctor_set(v___x_640_, 0, v___x_642_);
v___x_644_ = v___x_640_;
goto v_reusejp_643_;
}
else
{
lean_object* v_reuseFailAlloc_645_; 
v_reuseFailAlloc_645_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_645_, 0, v___x_642_);
v___x_644_ = v_reuseFailAlloc_645_;
goto v_reusejp_643_;
}
v_reusejp_643_:
{
return v___x_644_;
}
}
}
else
{
lean_object* v_k_647_; lean_object* v_v_648_; lean_object* v_p_649_; lean_object* v___x_651_; uint8_t v_isShared_652_; uint8_t v_isSharedCheck_661_; 
v_k_647_ = lean_ctor_get(v_x_637_, 0);
v_v_648_ = lean_ctor_get(v_x_637_, 1);
v_p_649_ = lean_ctor_get(v_x_637_, 2);
v_isSharedCheck_661_ = !lean_is_exclusive(v_x_637_);
if (v_isSharedCheck_661_ == 0)
{
v___x_651_ = v_x_637_;
v_isShared_652_ = v_isSharedCheck_661_;
goto v_resetjp_650_;
}
else
{
lean_inc(v_p_649_);
lean_inc(v_v_648_);
lean_inc(v_k_647_);
lean_dec(v_x_637_);
v___x_651_ = lean_box(0);
v_isShared_652_ = v_isSharedCheck_661_;
goto v_resetjp_650_;
}
v_resetjp_650_:
{
lean_object* v_k_653_; lean_object* v___x_654_; uint8_t v___x_655_; 
lean_inc(v_m_636_);
v_k_653_ = l_Int_bmod(v_k_647_, v_m_636_);
lean_dec(v_k_647_);
v___x_654_ = lean_obj_once(&l_Int_Internal_Linear_instInhabitedExpr_default___closed__0, &l_Int_Internal_Linear_instInhabitedExpr_default___closed__0_once, _init_l_Int_Internal_Linear_instInhabitedExpr_default___closed__0);
v___x_655_ = lean_int_dec_eq(v_k_653_, v___x_654_);
if (v___x_655_ == 0)
{
lean_object* v___x_656_; lean_object* v___x_658_; 
v___x_656_ = l_Int_Internal_Linear_Poly_bmodCoeffs(v_m_636_, v_p_649_);
if (v_isShared_652_ == 0)
{
lean_ctor_set(v___x_651_, 2, v___x_656_);
lean_ctor_set(v___x_651_, 0, v_k_653_);
v___x_658_ = v___x_651_;
goto v_reusejp_657_;
}
else
{
lean_object* v_reuseFailAlloc_659_; 
v_reuseFailAlloc_659_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_659_, 0, v_k_653_);
lean_ctor_set(v_reuseFailAlloc_659_, 1, v_v_648_);
lean_ctor_set(v_reuseFailAlloc_659_, 2, v___x_656_);
v___x_658_ = v_reuseFailAlloc_659_;
goto v_reusejp_657_;
}
v_reusejp_657_:
{
return v___x_658_;
}
}
else
{
lean_dec(v_k_653_);
lean_del_object(v___x_651_);
lean_dec(v_v_648_);
v_x_637_ = v_p_649_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_leadCoeff(lean_object* v_p_662_){
_start:
{
if (lean_ptr_tag(v_p_662_) == 0)
{
lean_object* v___x_663_; 
v___x_663_ = lean_obj_once(&l_Int_Internal_Linear_Expr_toPoly_x27___closed__0, &l_Int_Internal_Linear_Expr_toPoly_x27___closed__0_once, _init_l_Int_Internal_Linear_Expr_toPoly_x27___closed__0);
return v___x_663_;
}
else
{
lean_object* v_k_664_; 
v_k_664_ = lean_ctor_get(v_p_662_, 0);
lean_inc(v_k_664_);
return v_k_664_;
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_leadCoeff___boxed(lean_object* v_p_665_){
_start:
{
lean_object* v_res_666_; 
v_res_666_ = l_Int_Internal_Linear_Poly_leadCoeff(v_p_665_);
lean_dec_ref(v_p_665_);
return v_res_666_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_coeff(lean_object* v_p_667_, lean_object* v_x_668_){
_start:
{
if (lean_ptr_tag(v_p_667_) == 0)
{
lean_object* v___x_669_; 
v___x_669_ = lean_obj_once(&l_Int_Internal_Linear_instInhabitedExpr_default___closed__0, &l_Int_Internal_Linear_instInhabitedExpr_default___closed__0_once, _init_l_Int_Internal_Linear_instInhabitedExpr_default___closed__0);
return v___x_669_;
}
else
{
lean_object* v_k_670_; lean_object* v_v_671_; lean_object* v_p_672_; uint8_t v___x_673_; 
v_k_670_ = lean_ctor_get(v_p_667_, 0);
v_v_671_ = lean_ctor_get(v_p_667_, 1);
v_p_672_ = lean_ctor_get(v_p_667_, 2);
v___x_673_ = lean_nat_dec_eq(v_x_668_, v_v_671_);
if (v___x_673_ == 0)
{
v_p_667_ = v_p_672_;
goto _start;
}
else
{
lean_inc(v_k_670_);
return v_k_670_;
}
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_coeff___boxed(lean_object* v_p_675_, lean_object* v_x_676_){
_start:
{
lean_object* v_res_677_; 
v_res_677_ = l_Int_Internal_Linear_Poly_coeff(v_p_675_, v_x_676_);
lean_dec(v_x_676_);
lean_dec_ref(v_p_675_);
return v_res_677_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_abs(lean_object* v_x_678_){
_start:
{
lean_object* v___x_679_; lean_object* v___x_680_; 
v___x_679_ = lean_nat_abs(v_x_678_);
v___x_680_ = lean_nat_to_int(v___x_679_);
return v___x_680_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_abs___boxed(lean_object* v_x_681_){
_start:
{
lean_object* v_res_682_; 
v_res_682_ = l_Int_Internal_Linear_abs(v_x_681_);
lean_dec(v_x_681_);
return v_res_682_;
}
}
LEAN_EXPORT uint8_t l_Int_Internal_Linear_Poly_isUnsatDiseq(lean_object* v_p_683_){
_start:
{
if (lean_ptr_tag(v_p_683_) == 0)
{
lean_object* v_k_684_; lean_object* v___x_685_; uint8_t v___x_686_; 
v_k_684_ = lean_ctor_get(v_p_683_, 0);
v___x_685_ = lean_obj_once(&l_Int_Internal_Linear_instInhabitedExpr_default___closed__0, &l_Int_Internal_Linear_instInhabitedExpr_default___closed__0_once, _init_l_Int_Internal_Linear_instInhabitedExpr_default___closed__0);
v___x_686_ = lean_int_dec_eq(v_k_684_, v___x_685_);
return v___x_686_;
}
else
{
uint8_t v___x_687_; 
v___x_687_ = 0;
return v___x_687_;
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_isUnsatDiseq___boxed(lean_object* v_p_688_){
_start:
{
uint8_t v_res_689_; lean_object* v_r_690_; 
v_res_689_ = l_Int_Internal_Linear_Poly_isUnsatDiseq(v_p_688_);
lean_dec_ref(v_p_688_);
v_r_690_ = lean_box(v_res_689_);
return v_r_690_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_tail(lean_object* v_p_691_){
_start:
{
if (lean_ptr_tag(v_p_691_) == 0)
{
lean_inc_ref(v_p_691_);
return v_p_691_;
}
else
{
lean_object* v_p_692_; 
v_p_692_ = lean_ctor_get(v_p_691_, 2);
lean_inc_ref(v_p_692_);
return v_p_692_;
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_tail___boxed(lean_object* v_p_693_){
_start:
{
lean_object* v_res_694_; 
v_res_694_ = l_Int_Internal_Linear_Poly_tail(v_p_693_);
lean_dec_ref(v_p_693_);
return v_res_694_;
}
}
LEAN_EXPORT uint8_t l_Int_Internal_Linear_Poly_casesOnAdd(lean_object* v_p_695_, lean_object* v_k_696_){
_start:
{
if (lean_ptr_tag(v_p_695_) == 0)
{
uint8_t v___x_697_; 
lean_dec_ref_known(v_p_695_, 1);
lean_dec_ref(v_k_696_);
v___x_697_ = 0;
return v___x_697_;
}
else
{
lean_object* v_a_698_; lean_object* v_a_699_; lean_object* v_a_700_; lean_object* v___x_701_; uint8_t v___x_702_; 
v_a_698_ = lean_ctor_get(v_p_695_, 0);
lean_inc(v_a_698_);
v_a_699_ = lean_ctor_get(v_p_695_, 1);
lean_inc(v_a_699_);
v_a_700_ = lean_ctor_get(v_p_695_, 2);
lean_inc_ref(v_a_700_);
lean_dec_ref_known(v_p_695_, 3);
v___x_701_ = lean_apply_3(v_k_696_, v_a_698_, v_a_699_, v_a_700_);
v___x_702_ = lean_unbox(v___x_701_);
return v___x_702_;
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_casesOnAdd___boxed(lean_object* v_p_703_, lean_object* v_k_704_){
_start:
{
uint8_t v_res_705_; lean_object* v_r_706_; 
v_res_705_ = l_Int_Internal_Linear_Poly_casesOnAdd(v_p_703_, v_k_704_);
v_r_706_ = lean_box(v_res_705_);
return v_r_706_;
}
}
LEAN_EXPORT uint8_t l_Int_Internal_Linear_Poly_casesOnNum(lean_object* v_p_707_, lean_object* v_k_708_){
_start:
{
if (lean_ptr_tag(v_p_707_) == 0)
{
lean_object* v_a_709_; lean_object* v___x_710_; uint8_t v___x_711_; 
v_a_709_ = lean_ctor_get(v_p_707_, 0);
lean_inc(v_a_709_);
lean_dec_ref_known(v_p_707_, 1);
v___x_710_ = lean_apply_1(v_k_708_, v_a_709_);
v___x_711_ = lean_unbox(v___x_710_);
return v___x_711_;
}
else
{
uint8_t v___x_712_; 
lean_dec_ref_known(v_p_707_, 3);
lean_dec_ref(v_k_708_);
v___x_712_ = 0;
return v___x_712_;
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_casesOnNum___boxed(lean_object* v_p_713_, lean_object* v_k_714_){
_start:
{
uint8_t v_res_715_; lean_object* v_r_716_; 
v_res_715_ = l_Int_Internal_Linear_Poly_casesOnNum(v_p_713_, v_k_714_);
v_r_716_ = lean_box(v_res_715_);
return v_r_716_;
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
