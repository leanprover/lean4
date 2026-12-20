// Lean compiler output
// Module: Init.Grind.Module.NatModuleNorm
// Imports: public import Init.Grind.Ordered.Linarith import Init.Data.AC import Init.Data.Int.DivMod.Lemmas import Init.Data.Int.LemmasAux import Init.Omega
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
lean_object* lean_nat_to_int(lean_object*);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_abs(lean_object*);
lean_object* l_Lean_RArray_getImpl___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Grind_Linarith_Poly_combine(lean_object*, lean_object*);
lean_object* l_Lean_Grind_Linarith_Poly_mul(lean_object*, lean_object*);
uint8_t l_Lean_Grind_Linarith_instBEqPoly_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_denoteN___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_denoteN___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_denoteN(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_denoteN___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Grind_Linarith_Poly_denoteN___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Grind_Linarith_Poly_denoteN___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denoteN___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denoteN___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denoteN(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denoteN___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Grind_Linarith_Expr_toPolyN_spec__0(lean_object*);
static lean_once_cell_t l_Lean_Grind_Linarith_Expr_toPolyN___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Grind_Linarith_Expr_toPolyN___closed__0;
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_toPolyN(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Grind_Linarith_eq__normN__cert(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_eq__normN__cert___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_denoteN___redArg(lean_object* v_inst_1_, lean_object* v_ctx_2_, lean_object* v_x_3_){
_start:
{
switch(lean_obj_tag(v_x_3_))
{
case 1:
{
lean_object* v_i_4_; lean_object* v___x_5_; 
lean_dec_ref(v_inst_1_);
v_i_4_ = lean_ctor_get(v_x_3_, 0);
lean_inc(v_i_4_);
lean_dec_ref_known(v_x_3_, 1);
v___x_5_ = l_Lean_RArray_getImpl___redArg(v_ctx_2_, v_i_4_);
lean_dec(v_i_4_);
return v___x_5_;
}
case 2:
{
lean_object* v_toAddCommMonoid_6_; lean_object* v_toAdd_7_; lean_object* v_a_8_; lean_object* v_b_9_; lean_object* v___x_10_; lean_object* v___x_11_; lean_object* v___x_12_; 
v_toAddCommMonoid_6_ = lean_ctor_get(v_inst_1_, 0);
v_toAdd_7_ = lean_ctor_get(v_toAddCommMonoid_6_, 1);
lean_inc(v_toAdd_7_);
v_a_8_ = lean_ctor_get(v_x_3_, 0);
lean_inc(v_a_8_);
v_b_9_ = lean_ctor_get(v_x_3_, 1);
lean_inc(v_b_9_);
lean_dec_ref_known(v_x_3_, 2);
lean_inc_ref(v_inst_1_);
v___x_10_ = l_Lean_Grind_Linarith_Expr_denoteN___redArg(v_inst_1_, v_ctx_2_, v_a_8_);
v___x_11_ = l_Lean_Grind_Linarith_Expr_denoteN___redArg(v_inst_1_, v_ctx_2_, v_b_9_);
v___x_12_ = lean_apply_2(v_toAdd_7_, v___x_10_, v___x_11_);
return v___x_12_;
}
case 5:
{
lean_object* v_nsmul_13_; lean_object* v_k_14_; lean_object* v_a_15_; lean_object* v___x_16_; lean_object* v___x_17_; 
v_nsmul_13_ = lean_ctor_get(v_inst_1_, 1);
lean_inc(v_nsmul_13_);
v_k_14_ = lean_ctor_get(v_x_3_, 0);
lean_inc(v_k_14_);
v_a_15_ = lean_ctor_get(v_x_3_, 1);
lean_inc(v_a_15_);
lean_dec_ref_known(v_x_3_, 2);
v___x_16_ = l_Lean_Grind_Linarith_Expr_denoteN___redArg(v_inst_1_, v_ctx_2_, v_a_15_);
v___x_17_ = lean_apply_2(v_nsmul_13_, v_k_14_, v___x_16_);
return v___x_17_;
}
default: 
{
lean_object* v_toAddCommMonoid_18_; lean_object* v_toZero_19_; 
v_toAddCommMonoid_18_ = lean_ctor_get(v_inst_1_, 0);
lean_inc_ref(v_toAddCommMonoid_18_);
lean_dec(v_x_3_);
lean_dec_ref(v_inst_1_);
v_toZero_19_ = lean_ctor_get(v_toAddCommMonoid_18_, 0);
lean_inc(v_toZero_19_);
lean_dec_ref(v_toAddCommMonoid_18_);
return v_toZero_19_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_denoteN___redArg___boxed(lean_object* v_inst_20_, lean_object* v_ctx_21_, lean_object* v_x_22_){
_start:
{
lean_object* v_res_23_; 
v_res_23_ = l_Lean_Grind_Linarith_Expr_denoteN___redArg(v_inst_20_, v_ctx_21_, v_x_22_);
lean_dec_ref(v_ctx_21_);
return v_res_23_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_denoteN(lean_object* v_00_u03b1_24_, lean_object* v_inst_25_, lean_object* v_ctx_26_, lean_object* v_x_27_){
_start:
{
lean_object* v___x_28_; 
v___x_28_ = l_Lean_Grind_Linarith_Expr_denoteN___redArg(v_inst_25_, v_ctx_26_, v_x_27_);
return v___x_28_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_denoteN___boxed(lean_object* v_00_u03b1_29_, lean_object* v_inst_30_, lean_object* v_ctx_31_, lean_object* v_x_32_){
_start:
{
lean_object* v_res_33_; 
v_res_33_ = l_Lean_Grind_Linarith_Expr_denoteN(v_00_u03b1_29_, v_inst_30_, v_ctx_31_, v_x_32_);
lean_dec_ref(v_ctx_31_);
return v_res_33_;
}
}
static lean_object* _init_l_Lean_Grind_Linarith_Poly_denoteN___redArg___closed__0(void){
_start:
{
lean_object* v___x_34_; lean_object* v___x_35_; 
v___x_34_ = lean_unsigned_to_nat(0u);
v___x_35_ = lean_nat_to_int(v___x_34_);
return v___x_35_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denoteN___redArg(lean_object* v_inst_36_, lean_object* v_ctx_37_, lean_object* v_p_38_){
_start:
{
if (lean_obj_tag(v_p_38_) == 0)
{
lean_object* v_toAddCommMonoid_39_; lean_object* v_toZero_40_; 
v_toAddCommMonoid_39_ = lean_ctor_get(v_inst_36_, 0);
lean_inc_ref(v_toAddCommMonoid_39_);
lean_dec_ref(v_inst_36_);
v_toZero_40_ = lean_ctor_get(v_toAddCommMonoid_39_, 0);
lean_inc(v_toZero_40_);
lean_dec_ref(v_toAddCommMonoid_39_);
return v_toZero_40_;
}
else
{
lean_object* v_toAddCommMonoid_41_; lean_object* v_nsmul_42_; lean_object* v_toZero_43_; lean_object* v_toAdd_44_; lean_object* v_k_45_; lean_object* v_v_46_; lean_object* v_p_47_; lean_object* v___x_48_; uint8_t v___x_49_; 
v_toAddCommMonoid_41_ = lean_ctor_get(v_inst_36_, 0);
v_nsmul_42_ = lean_ctor_get(v_inst_36_, 1);
v_toZero_43_ = lean_ctor_get(v_toAddCommMonoid_41_, 0);
v_toAdd_44_ = lean_ctor_get(v_toAddCommMonoid_41_, 1);
lean_inc(v_toAdd_44_);
v_k_45_ = lean_ctor_get(v_p_38_, 0);
v_v_46_ = lean_ctor_get(v_p_38_, 1);
v_p_47_ = lean_ctor_get(v_p_38_, 2);
v___x_48_ = lean_obj_once(&l_Lean_Grind_Linarith_Poly_denoteN___redArg___closed__0, &l_Lean_Grind_Linarith_Poly_denoteN___redArg___closed__0_once, _init_l_Lean_Grind_Linarith_Poly_denoteN___redArg___closed__0);
v___x_49_ = lean_int_dec_lt(v_k_45_, v___x_48_);
if (v___x_49_ == 0)
{
lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v___x_54_; 
v___x_50_ = lean_nat_abs(v_k_45_);
v___x_51_ = l_Lean_RArray_getImpl___redArg(v_ctx_37_, v_v_46_);
lean_inc(v_nsmul_42_);
v___x_52_ = lean_apply_2(v_nsmul_42_, v___x_50_, v___x_51_);
v___x_53_ = l_Lean_Grind_Linarith_Poly_denoteN___redArg(v_inst_36_, v_ctx_37_, v_p_47_);
v___x_54_ = lean_apply_2(v_toAdd_44_, v___x_52_, v___x_53_);
return v___x_54_;
}
else
{
lean_inc(v_toZero_43_);
lean_dec(v_toAdd_44_);
lean_dec_ref(v_inst_36_);
return v_toZero_43_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denoteN___redArg___boxed(lean_object* v_inst_55_, lean_object* v_ctx_56_, lean_object* v_p_57_){
_start:
{
lean_object* v_res_58_; 
v_res_58_ = l_Lean_Grind_Linarith_Poly_denoteN___redArg(v_inst_55_, v_ctx_56_, v_p_57_);
lean_dec(v_p_57_);
lean_dec_ref(v_ctx_56_);
return v_res_58_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denoteN(lean_object* v_00_u03b1_59_, lean_object* v_inst_60_, lean_object* v_ctx_61_, lean_object* v_p_62_){
_start:
{
lean_object* v___x_63_; 
v___x_63_ = l_Lean_Grind_Linarith_Poly_denoteN___redArg(v_inst_60_, v_ctx_61_, v_p_62_);
return v___x_63_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_denoteN___boxed(lean_object* v_00_u03b1_64_, lean_object* v_inst_65_, lean_object* v_ctx_66_, lean_object* v_p_67_){
_start:
{
lean_object* v_res_68_; 
v_res_68_ = l_Lean_Grind_Linarith_Poly_denoteN(v_00_u03b1_64_, v_inst_65_, v_ctx_66_, v_p_67_);
lean_dec(v_p_67_);
lean_dec_ref(v_ctx_66_);
return v_res_68_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Grind_Linarith_Expr_toPolyN_spec__0(lean_object* v_a_69_){
_start:
{
lean_object* v___x_70_; 
v___x_70_ = lean_nat_to_int(v_a_69_);
return v___x_70_;
}
}
static lean_object* _init_l_Lean_Grind_Linarith_Expr_toPolyN___closed__0(void){
_start:
{
lean_object* v___x_71_; lean_object* v___x_72_; 
v___x_71_ = lean_unsigned_to_nat(1u);
v___x_72_ = lean_nat_to_int(v___x_71_);
return v___x_72_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Expr_toPolyN(lean_object* v_x_73_){
_start:
{
switch(lean_obj_tag(v_x_73_))
{
case 1:
{
lean_object* v_i_74_; lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; 
v_i_74_ = lean_ctor_get(v_x_73_, 0);
lean_inc(v_i_74_);
lean_dec_ref_known(v_x_73_, 1);
v___x_75_ = lean_obj_once(&l_Lean_Grind_Linarith_Expr_toPolyN___closed__0, &l_Lean_Grind_Linarith_Expr_toPolyN___closed__0_once, _init_l_Lean_Grind_Linarith_Expr_toPolyN___closed__0);
v___x_76_ = lean_box(0);
v___x_77_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_77_, 0, v___x_75_);
lean_ctor_set(v___x_77_, 1, v_i_74_);
lean_ctor_set(v___x_77_, 2, v___x_76_);
return v___x_77_;
}
case 2:
{
lean_object* v_a_78_; lean_object* v_b_79_; lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; 
v_a_78_ = lean_ctor_get(v_x_73_, 0);
lean_inc(v_a_78_);
v_b_79_ = lean_ctor_get(v_x_73_, 1);
lean_inc(v_b_79_);
lean_dec_ref_known(v_x_73_, 2);
v___x_80_ = l_Lean_Grind_Linarith_Expr_toPolyN(v_a_78_);
v___x_81_ = l_Lean_Grind_Linarith_Expr_toPolyN(v_b_79_);
v___x_82_ = l_Lean_Grind_Linarith_Poly_combine(v___x_80_, v___x_81_);
return v___x_82_;
}
case 5:
{
lean_object* v_k_83_; lean_object* v_a_84_; lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___x_87_; 
v_k_83_ = lean_ctor_get(v_x_73_, 0);
lean_inc(v_k_83_);
v_a_84_ = lean_ctor_get(v_x_73_, 1);
lean_inc(v_a_84_);
lean_dec_ref_known(v_x_73_, 2);
v___x_85_ = l_Lean_Grind_Linarith_Expr_toPolyN(v_a_84_);
v___x_86_ = lean_nat_to_int(v_k_83_);
v___x_87_ = l_Lean_Grind_Linarith_Poly_mul(v___x_85_, v___x_86_);
lean_dec(v___x_86_);
return v___x_87_;
}
default: 
{
lean_object* v___x_88_; 
lean_dec(v_x_73_);
v___x_88_ = lean_box(0);
return v___x_88_;
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_Linarith_eq__normN__cert(lean_object* v_lhs_89_, lean_object* v_rhs_90_){
_start:
{
lean_object* v___x_91_; lean_object* v___x_92_; uint8_t v___x_93_; 
v___x_91_ = l_Lean_Grind_Linarith_Expr_toPolyN(v_lhs_89_);
v___x_92_ = l_Lean_Grind_Linarith_Expr_toPolyN(v_rhs_90_);
v___x_93_ = l_Lean_Grind_Linarith_instBEqPoly_beq(v___x_91_, v___x_92_);
lean_dec(v___x_92_);
lean_dec(v___x_91_);
return v___x_93_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_eq__normN__cert___boxed(lean_object* v_lhs_94_, lean_object* v_rhs_95_){
_start:
{
uint8_t v_res_96_; lean_object* v_r_97_; 
v_res_96_ = l_Lean_Grind_Linarith_eq__normN__cert(v_lhs_94_, v_rhs_95_);
v_r_97_ = lean_box(v_res_96_);
return v_r_97_;
}
}
lean_object* runtime_initialize_Init_Grind_Ordered_Linarith(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_AC(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Int_DivMod_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Int_LemmasAux(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Grind_Module_NatModuleNorm(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Grind_Ordered_Linarith(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_AC(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Int_DivMod_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Int_LemmasAux(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Grind_Module_NatModuleNorm(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Grind_Ordered_Linarith(uint8_t builtin);
lean_object* initialize_Init_Data_AC(uint8_t builtin);
lean_object* initialize_Init_Data_Int_DivMod_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_Int_LemmasAux(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Grind_Module_NatModuleNorm(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Grind_Ordered_Linarith(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_AC(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Int_DivMod_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Int_LemmasAux(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Module_NatModuleNorm(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Grind_Module_NatModuleNorm(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Grind_Module_NatModuleNorm(builtin);
}
#ifdef __cplusplus
}
#endif
