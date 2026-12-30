// Lean compiler output
// Module: Lean.Compiler.LCNF.CompatibleTypes
// Imports: public import Lean.Compiler.LCNF.InferType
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
uint8_t l_Lean_Expr_isErased(lean_object*);
lean_object* l_Lean_Expr_headBeta(lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
uint8_t lean_level_is_equiv(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvar___override(lean_object*);
lean_object* l_Lean_LocalContext_mkLocalDecl(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isLambda(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Compiler_LCNF_InferType_Pure_inferType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_bvar___override(lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT uint8_t l_List_isEqv___at___00Lean_Compiler_LCNF_compatibleTypesQuick_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_isEqv___at___00Lean_Compiler_LCNF_compatibleTypesQuick_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_compatibleTypesQuick(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_compatibleTypesQuick___boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Compiler_LCNF_CompatibleTypes_0__Lean_Compiler_LCNF_InferType_Pure_compatibleTypesFull_etaExpand_x3f___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_CompatibleTypes_0__Lean_Compiler_LCNF_InferType_Pure_compatibleTypesFull_etaExpand_x3f___closed__0;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_CompatibleTypes_0__Lean_Compiler_LCNF_InferType_Pure_compatibleTypesFull_etaExpand_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompatibleTypes_0__Lean_Compiler_LCNF_InferType_Pure_compatibleTypesFull_etaExpand_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_InferType_Pure_compatibleTypesFull_spec__0_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_InferType_Pure_compatibleTypesFull_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_InferType_Pure_compatibleTypesFull_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_InferType_Pure_compatibleTypesFull_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_InferType_Pure_compatibleTypesFull(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_InferType_Pure_compatibleTypesFull___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_InferType_Pure_compatibleTypesFull_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_InferType_Pure_compatibleTypesFull_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_InferType_Pure_compatibleTypes(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_InferType_Pure_compatibleTypes___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_isEqv___at___00Lean_Compiler_LCNF_compatibleTypesQuick_spec__0(lean_object* v_x_1_, lean_object* v_x_2_){
_start:
{
if (!lean_is_scalar(v_x_1_))
{
if (!lean_is_scalar(v_x_2_))
{
lean_object* v_head_6_; lean_object* v_tail_7_; lean_object* v_head_8_; lean_object* v_tail_9_; uint8_t v___x_10_; 
v_head_6_ = lean_ctor_get(v_x_1_, 0);
v_tail_7_ = lean_ctor_get(v_x_1_, 1);
v_head_8_ = lean_ctor_get(v_x_2_, 0);
v_tail_9_ = lean_ctor_get(v_x_2_, 1);
v___x_10_ = lean_level_is_equiv(v_head_6_, v_head_8_);
if (v___x_10_ == 0)
{
return v___x_10_;
}
else
{
v_x_1_ = v_tail_7_;
v_x_2_ = v_tail_9_;
goto _start;
}
}
else
{
uint8_t v___x_5_; 
v___x_5_ = 0;
return v___x_5_;
}
}
else
{
if (!lean_is_scalar(v_x_2_))
{
uint8_t v___x_4_; 
v___x_4_ = 0;
return v___x_4_;
}
else
{
uint8_t v___x_3_; 
v___x_3_ = 1;
return v___x_3_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_isEqv___at___00Lean_Compiler_LCNF_compatibleTypesQuick_spec__0___boxed(lean_object* v_x_12_, lean_object* v_x_13_){
_start:
{
uint8_t v_res_14_; lean_object* v_r_15_; 
v_res_14_ = l_List_isEqv___at___00Lean_Compiler_LCNF_compatibleTypesQuick_spec__0(v_x_12_, v_x_13_);
lean_dec(v_x_13_);
lean_dec(v_x_12_);
v_r_15_ = lean_box(v_res_14_);
return v_r_15_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_compatibleTypesQuick(lean_object* v_a_16_, lean_object* v_b_17_){
_start:
{
uint8_t v___x_18_; 
v___x_18_ = l_Lean_Expr_isErased(v_a_16_);
if (v___x_18_ == 0)
{
uint8_t v___x_19_; 
v___x_19_ = l_Lean_Expr_isErased(v_b_17_);
if (v___x_19_ == 0)
{
lean_object* v_a_x27_20_; lean_object* v_b_x27_21_; uint8_t v___x_22_; 
v_a_x27_20_ = l_Lean_Expr_headBeta(v_a_16_);
v_b_x27_21_ = l_Lean_Expr_headBeta(v_b_17_);
v___x_22_ = lean_expr_eqv(v_a_16_, v_a_x27_20_);
if (v___x_22_ == 0)
{
lean_dec_ref(v_b_17_);
lean_dec_ref(v_a_16_);
v_a_16_ = v_a_x27_20_;
v_b_17_ = v_b_x27_21_;
goto _start;
}
else
{
uint8_t v___x_24_; 
v___x_24_ = lean_expr_eqv(v_b_17_, v_b_x27_21_);
if (v___x_24_ == 0)
{
lean_dec_ref(v_b_17_);
lean_dec_ref(v_a_16_);
v_a_16_ = v_a_x27_20_;
v_b_17_ = v_b_x27_21_;
goto _start;
}
else
{
uint8_t v___x_26_; lean_object* v_d_u2081_28_; lean_object* v_b_u2081_29_; lean_object* v_d_u2082_30_; lean_object* v_b_u2082_31_; 
lean_dec_ref(v_b_x27_21_);
lean_dec_ref(v_a_x27_20_);
v___x_26_ = lean_expr_eqv(v_a_16_, v_b_17_);
if (v___x_26_ == 0)
{
switch(lean_ptr_tag(v_a_16_))
{
case 5:
{
if (lean_ptr_tag(v_b_17_) == 5)
{
lean_object* v_fn_34_; lean_object* v_arg_35_; lean_object* v_fn_36_; lean_object* v_arg_37_; uint8_t v___x_38_; 
v_fn_34_ = lean_ctor_get(v_a_16_, 0);
lean_inc_ref(v_fn_34_);
v_arg_35_ = lean_ctor_get(v_a_16_, 1);
lean_inc_ref(v_arg_35_);
lean_dec_ref_known(v_a_16_, 2);
v_fn_36_ = lean_ctor_get(v_b_17_, 0);
lean_inc_ref(v_fn_36_);
v_arg_37_ = lean_ctor_get(v_b_17_, 1);
lean_inc_ref(v_arg_37_);
lean_dec_ref_known(v_b_17_, 2);
v___x_38_ = l_Lean_Compiler_LCNF_compatibleTypesQuick(v_fn_34_, v_fn_36_);
if (v___x_38_ == 0)
{
lean_dec_ref(v_arg_37_);
lean_dec_ref(v_arg_35_);
return v___x_26_;
}
else
{
v_a_16_ = v_arg_35_;
v_b_17_ = v_arg_37_;
goto _start;
}
}
else
{
lean_dec_ref_known(v_a_16_, 2);
lean_dec_ref(v_b_17_);
return v___x_26_;
}
}
case 7:
{
if (lean_ptr_tag(v_b_17_) == 7)
{
lean_object* v_binderType_40_; lean_object* v_body_41_; lean_object* v_binderType_42_; lean_object* v_body_43_; 
v_binderType_40_ = lean_ctor_get(v_a_16_, 1);
lean_inc_ref(v_binderType_40_);
v_body_41_ = lean_ctor_get(v_a_16_, 2);
lean_inc_ref(v_body_41_);
lean_dec_ref_known(v_a_16_, 3);
v_binderType_42_ = lean_ctor_get(v_b_17_, 1);
lean_inc_ref(v_binderType_42_);
v_body_43_ = lean_ctor_get(v_b_17_, 2);
lean_inc_ref(v_body_43_);
lean_dec_ref_known(v_b_17_, 3);
v_d_u2081_28_ = v_binderType_40_;
v_b_u2081_29_ = v_body_41_;
v_d_u2082_30_ = v_binderType_42_;
v_b_u2082_31_ = v_body_43_;
goto v___jp_27_;
}
else
{
lean_dec_ref_known(v_a_16_, 3);
lean_dec_ref(v_b_17_);
return v___x_26_;
}
}
case 6:
{
if (lean_ptr_tag(v_b_17_) == 6)
{
lean_object* v_binderType_44_; lean_object* v_body_45_; lean_object* v_binderType_46_; lean_object* v_body_47_; 
v_binderType_44_ = lean_ctor_get(v_a_16_, 1);
lean_inc_ref(v_binderType_44_);
v_body_45_ = lean_ctor_get(v_a_16_, 2);
lean_inc_ref(v_body_45_);
lean_dec_ref_known(v_a_16_, 3);
v_binderType_46_ = lean_ctor_get(v_b_17_, 1);
lean_inc_ref(v_binderType_46_);
v_body_47_ = lean_ctor_get(v_b_17_, 2);
lean_inc_ref(v_body_47_);
lean_dec_ref_known(v_b_17_, 3);
v_d_u2081_28_ = v_binderType_44_;
v_b_u2081_29_ = v_body_45_;
v_d_u2082_30_ = v_binderType_46_;
v_b_u2082_31_ = v_body_47_;
goto v___jp_27_;
}
else
{
lean_dec_ref_known(v_a_16_, 3);
lean_dec_ref(v_b_17_);
return v___x_26_;
}
}
case 3:
{
if (lean_ptr_tag(v_b_17_) == 3)
{
lean_object* v_u_48_; lean_object* v_u_49_; uint8_t v___x_50_; 
v_u_48_ = lean_ctor_get(v_a_16_, 0);
lean_inc(v_u_48_);
lean_dec_ref_known(v_a_16_, 1);
v_u_49_ = lean_ctor_get(v_b_17_, 0);
lean_inc(v_u_49_);
lean_dec_ref_known(v_b_17_, 1);
v___x_50_ = lean_level_is_equiv(v_u_48_, v_u_49_);
lean_dec(v_u_49_);
lean_dec(v_u_48_);
return v___x_50_;
}
else
{
lean_dec_ref_known(v_a_16_, 1);
lean_dec_ref(v_b_17_);
return v___x_26_;
}
}
case 4:
{
if (lean_ptr_tag(v_b_17_) == 4)
{
lean_object* v_declName_51_; lean_object* v_us_52_; lean_object* v_declName_53_; lean_object* v_us_54_; uint8_t v___x_55_; 
v_declName_51_ = lean_ctor_get(v_a_16_, 0);
lean_inc(v_declName_51_);
v_us_52_ = lean_ctor_get(v_a_16_, 1);
lean_inc(v_us_52_);
lean_dec_ref_known(v_a_16_, 2);
v_declName_53_ = lean_ctor_get(v_b_17_, 0);
lean_inc(v_declName_53_);
v_us_54_ = lean_ctor_get(v_b_17_, 1);
lean_inc(v_us_54_);
lean_dec_ref_known(v_b_17_, 2);
v___x_55_ = lean_name_eq(v_declName_51_, v_declName_53_);
lean_dec(v_declName_53_);
lean_dec(v_declName_51_);
if (v___x_55_ == 0)
{
lean_dec(v_us_54_);
lean_dec(v_us_52_);
return v___x_26_;
}
else
{
uint8_t v___x_56_; 
v___x_56_ = l_List_isEqv___at___00Lean_Compiler_LCNF_compatibleTypesQuick_spec__0(v_us_52_, v_us_54_);
lean_dec(v_us_54_);
lean_dec(v_us_52_);
return v___x_56_;
}
}
else
{
lean_dec_ref_known(v_a_16_, 2);
lean_dec_ref(v_b_17_);
return v___x_26_;
}
}
default: 
{
lean_dec_ref(v_b_17_);
lean_dec_ref(v_a_16_);
return v___x_26_;
}
}
}
else
{
lean_dec_ref(v_b_17_);
lean_dec_ref(v_a_16_);
return v___x_26_;
}
v___jp_27_:
{
uint8_t v___x_32_; 
v___x_32_ = l_Lean_Compiler_LCNF_compatibleTypesQuick(v_d_u2081_28_, v_d_u2082_30_);
if (v___x_32_ == 0)
{
lean_dec_ref(v_b_u2082_31_);
lean_dec_ref(v_b_u2081_29_);
return v___x_26_;
}
else
{
v_a_16_ = v_b_u2081_29_;
v_b_17_ = v_b_u2082_31_;
goto _start;
}
}
}
}
}
else
{
lean_dec_ref(v_b_17_);
lean_dec_ref(v_a_16_);
return v___x_19_;
}
}
else
{
lean_dec_ref(v_b_17_);
lean_dec_ref(v_a_16_);
return v___x_18_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_compatibleTypesQuick___boxed(lean_object* v_a_57_, lean_object* v_b_58_){
_start:
{
uint8_t v_res_59_; lean_object* v_r_60_; 
v_res_59_ = l_Lean_Compiler_LCNF_compatibleTypesQuick(v_a_57_, v_b_58_);
v_r_60_ = lean_box(v_res_59_);
return v_r_60_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_CompatibleTypes_0__Lean_Compiler_LCNF_InferType_Pure_compatibleTypesFull_etaExpand_x3f___closed__0(void){
_start:
{
lean_object* v___x_61_; lean_object* v___x_62_; 
v___x_61_ = lean_unsigned_to_nat(0u);
v___x_62_ = l_Lean_Expr_bvar___override(v___x_61_);
return v___x_62_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_CompatibleTypes_0__Lean_Compiler_LCNF_InferType_Pure_compatibleTypesFull_etaExpand_x3f(lean_object* v_e_63_, lean_object* v_a_64_, lean_object* v_a_65_, lean_object* v_a_66_, lean_object* v_a_67_, lean_object* v_a_68_){
_start:
{
lean_object* v___y_70_; uint8_t v___y_71_; 
lean_inc_ref(v_e_63_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_InferType_Pure_inferType(v_e_63_, v_a_64_, v_a_65_, v_a_66_, v_a_67_, v_a_68_);
v___y_70_ = _res.v0;
v___y_71_ = _res.v1;
}
if (v___y_71_ == 0)
{
lean_object* v___x_72_; 
v___x_72_ = l_Lean_Expr_headBeta(v___y_70_);
lean_dec(v___y_70_);
if (lean_ptr_tag(v___x_72_) == 7)
{
lean_object* v_binderName_73_; lean_object* v_binderType_74_; uint8_t v_binderInfo_75_; lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; uint8_t v_tag_80_; 
v_binderName_73_ = lean_ctor_get(v___x_72_, 0);
lean_inc(v_binderName_73_);
v_binderType_74_ = lean_ctor_get(v___x_72_, 1);
lean_inc_ref(v_binderType_74_);
v_binderInfo_75_ = lean_ctor_get_uint8(v___x_72_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v___x_72_, 3);
v___x_76_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_CompatibleTypes_0__Lean_Compiler_LCNF_InferType_Pure_compatibleTypesFull_etaExpand_x3f___closed__0, &l___private_Lean_Compiler_LCNF_CompatibleTypes_0__Lean_Compiler_LCNF_InferType_Pure_compatibleTypesFull_etaExpand_x3f___closed__0_once, _init_l___private_Lean_Compiler_LCNF_CompatibleTypes_0__Lean_Compiler_LCNF_InferType_Pure_compatibleTypesFull_etaExpand_x3f___closed__0);
v___x_77_ = l_Lean_Expr_app___override(v_e_63_, v___x_76_);
v___x_78_ = l_Lean_Expr_lam___override(v_binderName_73_, v_binderType_74_, v___x_77_, v_binderInfo_75_);
v___x_79_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_79_, 0, v___x_78_);
v_tag_80_ = 0;
struct lean_results_1 _res = {v___x_79_, v_tag_80_};
return _res;
}
else
{
lean_object* v___x_81_; uint8_t v_tag_82_; 
lean_dec_ref(v___x_72_);
lean_dec_ref(v_e_63_);
v___x_81_ = lean_box(0);
v_tag_82_ = 0;
struct lean_results_1 _res = {v___x_81_, v_tag_82_};
return _res;
}
}
else
{
uint8_t v_tag_83_; 
lean_dec_ref(v_e_63_);
v_tag_83_ = 1;
struct lean_results_1 _res = {v___y_70_, v_tag_83_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompatibleTypes_0__Lean_Compiler_LCNF_InferType_Pure_compatibleTypesFull_etaExpand_x3f___boxed(lean_object* v_e_84_, lean_object* v_a_85_, lean_object* v_a_86_, lean_object* v_a_87_, lean_object* v_a_88_, lean_object* v_a_89_, lean_object* v_a_90_){
_start:
{
lean_object* v_res_91_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompatibleTypes_0__Lean_Compiler_LCNF_InferType_Pure_compatibleTypesFull_etaExpand_x3f(v_e_84_, v_a_85_, v_a_86_, v_a_87_, v_a_88_, v_a_89_);
v_res_91_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_91_, 0, _res.v0);
}
lean_dec(v_a_89_);
lean_dec_ref(v_a_88_);
lean_dec(v_a_87_);
lean_dec_ref(v_a_86_);
lean_dec_ref(v_a_85_);
return v_res_91_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_InferType_Pure_compatibleTypesFull_spec__0_spec__0___redArg(lean_object* v___y_92_){
_start:
{
lean_object* v___x_94_; lean_object* v_ngen_95_; lean_object* v_namePrefix_96_; lean_object* v_idx_97_; lean_object* v___x_99_; uint8_t v_isShared_100_; uint8_t v_isSharedCheck_127_; 
v___x_94_ = lean_st_ref_get(v___y_92_);
v_ngen_95_ = lean_ctor_get(v___x_94_, 2);
lean_inc_ref(v_ngen_95_);
lean_dec(v___x_94_);
v_namePrefix_96_ = lean_ctor_get(v_ngen_95_, 0);
v_idx_97_ = lean_ctor_get(v_ngen_95_, 1);
v_isSharedCheck_127_ = !lean_is_exclusive(v_ngen_95_);
if (v_isSharedCheck_127_ == 0)
{
v___x_99_ = v_ngen_95_;
v_isShared_100_ = v_isSharedCheck_127_;
goto v_resetjp_98_;
}
else
{
lean_inc(v_idx_97_);
lean_inc(v_namePrefix_96_);
lean_dec(v_ngen_95_);
v___x_99_ = lean_box(0);
v_isShared_100_ = v_isSharedCheck_127_;
goto v_resetjp_98_;
}
v_resetjp_98_:
{
lean_object* v_r_101_; lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_105_; 
lean_inc(v_idx_97_);
lean_inc(v_namePrefix_96_);
v_r_101_ = l_Lean_Name_num___override(v_namePrefix_96_, v_idx_97_);
v___x_102_ = lean_unsigned_to_nat(1u);
v___x_103_ = lean_nat_add(v_idx_97_, v___x_102_);
lean_dec(v_idx_97_);
if (v_isShared_100_ == 0)
{
lean_ctor_set(v___x_99_, 1, v___x_103_);
v___x_105_ = v___x_99_;
goto v_reusejp_104_;
}
else
{
lean_object* v_reuseFailAlloc_126_; 
v_reuseFailAlloc_126_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_126_, 0, v_namePrefix_96_);
lean_ctor_set(v_reuseFailAlloc_126_, 1, v___x_103_);
v___x_105_ = v_reuseFailAlloc_126_;
goto v_reusejp_104_;
}
v_reusejp_104_:
{
lean_object* v___x_106_; lean_object* v_env_107_; lean_object* v_nextMacroScope_108_; lean_object* v_auxDeclNGen_109_; lean_object* v_traceState_110_; lean_object* v_cache_111_; lean_object* v_recordedDeps_112_; lean_object* v_messages_113_; lean_object* v_infoState_114_; lean_object* v_snapshotTasks_115_; lean_object* v___x_117_; uint8_t v_isShared_118_; uint8_t v_isSharedCheck_124_; 
v___x_106_ = lean_st_ref_take(v___y_92_);
v_env_107_ = lean_ctor_get(v___x_106_, 0);
v_nextMacroScope_108_ = lean_ctor_get(v___x_106_, 1);
v_auxDeclNGen_109_ = lean_ctor_get(v___x_106_, 3);
v_traceState_110_ = lean_ctor_get(v___x_106_, 4);
v_cache_111_ = lean_ctor_get(v___x_106_, 5);
v_recordedDeps_112_ = lean_ctor_get(v___x_106_, 6);
v_messages_113_ = lean_ctor_get(v___x_106_, 7);
v_infoState_114_ = lean_ctor_get(v___x_106_, 8);
v_snapshotTasks_115_ = lean_ctor_get(v___x_106_, 9);
v_isSharedCheck_124_ = !lean_is_exclusive(v___x_106_);
if (v_isSharedCheck_124_ == 0)
{
lean_object* v_unused_125_; 
v_unused_125_ = lean_ctor_get(v___x_106_, 2);
lean_dec(v_unused_125_);
v___x_117_ = v___x_106_;
v_isShared_118_ = v_isSharedCheck_124_;
goto v_resetjp_116_;
}
else
{
lean_inc(v_snapshotTasks_115_);
lean_inc(v_infoState_114_);
lean_inc(v_messages_113_);
lean_inc(v_recordedDeps_112_);
lean_inc(v_cache_111_);
lean_inc(v_traceState_110_);
lean_inc(v_auxDeclNGen_109_);
lean_inc(v_nextMacroScope_108_);
lean_inc(v_env_107_);
lean_dec(v___x_106_);
v___x_117_ = lean_box(0);
v_isShared_118_ = v_isSharedCheck_124_;
goto v_resetjp_116_;
}
v_resetjp_116_:
{
lean_object* v___x_120_; 
if (v_isShared_118_ == 0)
{
lean_ctor_set(v___x_117_, 2, v___x_105_);
v___x_120_ = v___x_117_;
goto v_reusejp_119_;
}
else
{
lean_object* v_reuseFailAlloc_123_; 
v_reuseFailAlloc_123_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_123_, 0, v_env_107_);
lean_ctor_set(v_reuseFailAlloc_123_, 1, v_nextMacroScope_108_);
lean_ctor_set(v_reuseFailAlloc_123_, 2, v___x_105_);
lean_ctor_set(v_reuseFailAlloc_123_, 3, v_auxDeclNGen_109_);
lean_ctor_set(v_reuseFailAlloc_123_, 4, v_traceState_110_);
lean_ctor_set(v_reuseFailAlloc_123_, 5, v_cache_111_);
lean_ctor_set(v_reuseFailAlloc_123_, 6, v_recordedDeps_112_);
lean_ctor_set(v_reuseFailAlloc_123_, 7, v_messages_113_);
lean_ctor_set(v_reuseFailAlloc_123_, 8, v_infoState_114_);
lean_ctor_set(v_reuseFailAlloc_123_, 9, v_snapshotTasks_115_);
v___x_120_ = v_reuseFailAlloc_123_;
goto v_reusejp_119_;
}
v_reusejp_119_:
{
lean_object* v___x_121_; uint8_t v_tag_122_; 
v___x_121_ = lean_st_ref_put(v___y_92_, v___x_120_);
v_tag_122_ = 0;
struct lean_results_1 _res = {v_r_101_, v_tag_122_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_InferType_Pure_compatibleTypesFull_spec__0_spec__0___redArg___boxed(lean_object* v___y_128_, lean_object* v___y_129_){
_start:
{
lean_object* v_res_130_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_InferType_Pure_compatibleTypesFull_spec__0_spec__0___redArg(v___y_128_);
v_res_130_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_130_, 0, _res.v0);
}
lean_dec(v___y_128_);
return v_res_130_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_InferType_Pure_compatibleTypesFull_spec__0(lean_object* v___y_131_, lean_object* v___y_132_, lean_object* v___y_133_, lean_object* v___y_134_, lean_object* v___y_135_){
_start:
{
lean_object* v___y_137_; uint8_t v___y_138_; uint8_t v_tag_139_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_InferType_Pure_compatibleTypesFull_spec__0_spec__0___redArg(v___y_135_);
v___y_137_ = _res.v0;
v___y_138_ = _res.v1;
}
v_tag_139_ = 0;
struct lean_results_1 _res = {v___y_137_, v_tag_139_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_InferType_Pure_compatibleTypesFull_spec__0___boxed(lean_object* v___y_140_, lean_object* v___y_141_, lean_object* v___y_142_, lean_object* v___y_143_, lean_object* v___y_144_, lean_object* v___y_145_){
_start:
{
lean_object* v_res_146_; 
{
struct lean_results_1 _res = l_Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_InferType_Pure_compatibleTypesFull_spec__0(v___y_140_, v___y_141_, v___y_142_, v___y_143_, v___y_144_);
v_res_146_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_146_, 0, _res.v0);
}
lean_dec(v___y_144_);
lean_dec_ref(v___y_143_);
lean_dec(v___y_142_);
lean_dec_ref(v___y_141_);
lean_dec_ref(v___y_140_);
return v_res_146_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_InferType_Pure_compatibleTypesFull(lean_object* v_a_147_, lean_object* v_b_148_, lean_object* v_a_149_, lean_object* v_a_150_, lean_object* v_a_151_, lean_object* v_a_152_, lean_object* v_a_153_){
_start:
{
lean_object* v_n_156_; lean_object* v_d_u2081_157_; lean_object* v_b_u2081_158_; uint8_t v_bi_159_; lean_object* v_d_u2082_160_; lean_object* v_b_u2082_161_; lean_object* v___y_162_; lean_object* v___y_163_; lean_object* v___y_164_; lean_object* v___y_165_; lean_object* v___y_166_; uint8_t v___x_184_; 
v___x_184_ = l_Lean_Expr_isErased(v_a_147_);
if (v___x_184_ == 0)
{
uint8_t v___x_185_; 
v___x_185_ = l_Lean_Expr_isErased(v_b_148_);
if (v___x_185_ == 0)
{
lean_object* v_a_x27_186_; lean_object* v_b_x27_187_; uint8_t v___x_188_; 
v_a_x27_186_ = l_Lean_Expr_headBeta(v_a_147_);
v_b_x27_187_ = l_Lean_Expr_headBeta(v_b_148_);
v___x_188_ = lean_expr_eqv(v_a_147_, v_a_x27_186_);
if (v___x_188_ == 0)
{
lean_dec_ref(v_b_148_);
lean_dec_ref(v_a_147_);
v_a_147_ = v_a_x27_186_;
v_b_148_ = v_b_x27_187_;
goto _start;
}
else
{
uint8_t v___x_191_; 
v___x_191_ = lean_expr_eqv(v_b_148_, v_b_x27_187_);
if (v___x_191_ == 0)
{
lean_dec_ref(v_b_148_);
lean_dec_ref(v_a_147_);
v_a_147_ = v_a_x27_186_;
v_b_148_ = v_b_x27_187_;
goto _start;
}
else
{
uint8_t v___x_194_; lean_object* v___y_196_; lean_object* v___y_197_; lean_object* v___y_198_; lean_object* v___y_199_; lean_object* v___y_200_; 
lean_dec_ref(v_b_x27_187_);
lean_dec_ref(v_a_x27_186_);
v___x_194_ = lean_expr_eqv(v_a_147_, v_b_148_);
if (v___x_194_ == 0)
{
switch(lean_ptr_tag(v_a_147_))
{
case 5:
{
switch(lean_ptr_tag(v_b_148_))
{
case 5:
{
lean_object* v_fn_221_; lean_object* v_arg_222_; lean_object* v_fn_223_; lean_object* v_arg_224_; lean_object* v___y_225_; uint8_t v___y_226_; 
v_fn_221_ = lean_ctor_get(v_a_147_, 0);
lean_inc_ref(v_fn_221_);
v_arg_222_ = lean_ctor_get(v_a_147_, 1);
lean_inc_ref(v_arg_222_);
lean_dec_ref_known(v_a_147_, 2);
v_fn_223_ = lean_ctor_get(v_b_148_, 0);
lean_inc_ref(v_fn_223_);
v_arg_224_ = lean_ctor_get(v_b_148_, 1);
lean_inc_ref(v_arg_224_);
lean_dec_ref_known(v_b_148_, 2);
lean_inc_ref(v_a_149_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_InferType_Pure_compatibleTypesFull(v_fn_221_, v_fn_223_, v_a_149_, v_a_150_, v_a_151_, v_a_152_, v_a_153_);
v___y_225_ = _res.v0;
v___y_226_ = _res.v1;
}
if (v___y_226_ == 0)
{
uint8_t v___x_227_; 
v___x_227_ = lean_unbox(v___y_225_);
if (v___x_227_ == 0)
{
lean_dec_ref(v_arg_224_);
lean_dec_ref(v_arg_222_);
lean_dec_ref(v_a_149_);
struct lean_results_1 _res = {v___y_225_, v___y_226_};
return _res;
}
else
{
lean_dec(v___y_225_);
v_a_147_ = v_arg_222_;
v_b_148_ = v_arg_224_;
goto _start;
}
}
else
{
lean_dec_ref(v_arg_224_);
lean_dec_ref(v_arg_222_);
lean_dec_ref(v_a_149_);
struct lean_results_1 _res = {v___y_225_, v___y_226_};
return _res;
}
}
case 10:
{
lean_object* v_expr_230_; 
v_expr_230_ = lean_ctor_get(v_b_148_, 1);
lean_inc_ref(v_expr_230_);
lean_dec_ref_known(v_b_148_, 2);
v_b_148_ = v_expr_230_;
goto _start;
}
default: 
{
v___y_196_ = v_a_149_;
v___y_197_ = v_a_150_;
v___y_198_ = v_a_151_;
v___y_199_ = v_a_152_;
v___y_200_ = v_a_153_;
goto v___jp_195_;
}
}
}
case 7:
{
switch(lean_ptr_tag(v_b_148_))
{
case 7:
{
lean_object* v_binderName_233_; lean_object* v_binderType_234_; lean_object* v_body_235_; uint8_t v_binderInfo_236_; lean_object* v_binderType_237_; lean_object* v_body_238_; 
v_binderName_233_ = lean_ctor_get(v_a_147_, 0);
lean_inc(v_binderName_233_);
v_binderType_234_ = lean_ctor_get(v_a_147_, 1);
lean_inc_ref(v_binderType_234_);
v_body_235_ = lean_ctor_get(v_a_147_, 2);
lean_inc_ref(v_body_235_);
v_binderInfo_236_ = lean_ctor_get_uint8(v_a_147_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_a_147_, 3);
v_binderType_237_ = lean_ctor_get(v_b_148_, 1);
lean_inc_ref(v_binderType_237_);
v_body_238_ = lean_ctor_get(v_b_148_, 2);
lean_inc_ref(v_body_238_);
lean_dec_ref_known(v_b_148_, 3);
v_n_156_ = v_binderName_233_;
v_d_u2081_157_ = v_binderType_234_;
v_b_u2081_158_ = v_body_235_;
v_bi_159_ = v_binderInfo_236_;
v_d_u2082_160_ = v_binderType_237_;
v_b_u2082_161_ = v_body_238_;
v___y_162_ = v_a_149_;
v___y_163_ = v_a_150_;
v___y_164_ = v_a_151_;
v___y_165_ = v_a_152_;
v___y_166_ = v_a_153_;
goto v___jp_155_;
}
case 10:
{
lean_object* v_expr_239_; 
v_expr_239_ = lean_ctor_get(v_b_148_, 1);
lean_inc_ref(v_expr_239_);
lean_dec_ref_known(v_b_148_, 2);
v_b_148_ = v_expr_239_;
goto _start;
}
default: 
{
v___y_196_ = v_a_149_;
v___y_197_ = v_a_150_;
v___y_198_ = v_a_151_;
v___y_199_ = v_a_152_;
v___y_200_ = v_a_153_;
goto v___jp_195_;
}
}
}
case 6:
{
switch(lean_ptr_tag(v_b_148_))
{
case 6:
{
lean_object* v_binderName_242_; lean_object* v_binderType_243_; lean_object* v_body_244_; uint8_t v_binderInfo_245_; lean_object* v_binderType_246_; lean_object* v_body_247_; 
v_binderName_242_ = lean_ctor_get(v_a_147_, 0);
lean_inc(v_binderName_242_);
v_binderType_243_ = lean_ctor_get(v_a_147_, 1);
lean_inc_ref(v_binderType_243_);
v_body_244_ = lean_ctor_get(v_a_147_, 2);
lean_inc_ref(v_body_244_);
v_binderInfo_245_ = lean_ctor_get_uint8(v_a_147_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_a_147_, 3);
v_binderType_246_ = lean_ctor_get(v_b_148_, 1);
lean_inc_ref(v_binderType_246_);
v_body_247_ = lean_ctor_get(v_b_148_, 2);
lean_inc_ref(v_body_247_);
lean_dec_ref_known(v_b_148_, 3);
v_n_156_ = v_binderName_242_;
v_d_u2081_157_ = v_binderType_243_;
v_b_u2081_158_ = v_body_244_;
v_bi_159_ = v_binderInfo_245_;
v_d_u2082_160_ = v_binderType_246_;
v_b_u2082_161_ = v_body_247_;
v___y_162_ = v_a_149_;
v___y_163_ = v_a_150_;
v___y_164_ = v_a_151_;
v___y_165_ = v_a_152_;
v___y_166_ = v_a_153_;
goto v___jp_155_;
}
case 10:
{
lean_object* v_expr_248_; 
v_expr_248_ = lean_ctor_get(v_b_148_, 1);
lean_inc_ref(v_expr_248_);
lean_dec_ref_known(v_b_148_, 2);
v_b_148_ = v_expr_248_;
goto _start;
}
default: 
{
v___y_196_ = v_a_149_;
v___y_197_ = v_a_150_;
v___y_198_ = v_a_151_;
v___y_199_ = v_a_152_;
v___y_200_ = v_a_153_;
goto v___jp_195_;
}
}
}
case 3:
{
switch(lean_ptr_tag(v_b_148_))
{
case 3:
{
lean_object* v_u_251_; lean_object* v_u_252_; uint8_t v___x_253_; uint8_t v_tag_254_; lean_object* v___x_255_; 
lean_dec_ref(v_a_149_);
v_u_251_ = lean_ctor_get(v_a_147_, 0);
lean_inc(v_u_251_);
lean_dec_ref_known(v_a_147_, 1);
v_u_252_ = lean_ctor_get(v_b_148_, 0);
lean_inc(v_u_252_);
lean_dec_ref_known(v_b_148_, 1);
v___x_253_ = lean_level_is_equiv(v_u_251_, v_u_252_);
lean_dec(v_u_252_);
lean_dec(v_u_251_);
v_tag_254_ = 0;
v___x_255_ = lean_box(v___x_253_);
struct lean_results_1 _res = {v___x_255_, v_tag_254_};
return _res;
}
case 10:
{
lean_object* v_expr_256_; 
v_expr_256_ = lean_ctor_get(v_b_148_, 1);
lean_inc_ref(v_expr_256_);
lean_dec_ref_known(v_b_148_, 2);
v_b_148_ = v_expr_256_;
goto _start;
}
default: 
{
v___y_196_ = v_a_149_;
v___y_197_ = v_a_150_;
v___y_198_ = v_a_151_;
v___y_199_ = v_a_152_;
v___y_200_ = v_a_153_;
goto v___jp_195_;
}
}
}
case 4:
{
switch(lean_ptr_tag(v_b_148_))
{
case 4:
{
lean_object* v_declName_259_; lean_object* v_us_260_; lean_object* v_declName_261_; lean_object* v_us_262_; uint8_t v___x_263_; 
lean_dec_ref(v_a_149_);
v_declName_259_ = lean_ctor_get(v_a_147_, 0);
lean_inc(v_declName_259_);
v_us_260_ = lean_ctor_get(v_a_147_, 1);
lean_inc(v_us_260_);
lean_dec_ref_known(v_a_147_, 2);
v_declName_261_ = lean_ctor_get(v_b_148_, 0);
lean_inc(v_declName_261_);
v_us_262_ = lean_ctor_get(v_b_148_, 1);
lean_inc(v_us_262_);
lean_dec_ref_known(v_b_148_, 2);
v___x_263_ = lean_name_eq(v_declName_259_, v_declName_261_);
lean_dec(v_declName_261_);
lean_dec(v_declName_259_);
if (v___x_263_ == 0)
{
uint8_t v_tag_264_; lean_object* v___x_265_; 
lean_dec(v_us_262_);
lean_dec(v_us_260_);
v_tag_264_ = 0;
v___x_265_ = lean_box(v___x_194_);
struct lean_results_1 _res = {v___x_265_, v_tag_264_};
return _res;
}
else
{
uint8_t v___x_266_; uint8_t v_tag_267_; lean_object* v___x_268_; 
v___x_266_ = l_List_isEqv___at___00Lean_Compiler_LCNF_compatibleTypesQuick_spec__0(v_us_260_, v_us_262_);
lean_dec(v_us_262_);
lean_dec(v_us_260_);
v_tag_267_ = 0;
v___x_268_ = lean_box(v___x_266_);
struct lean_results_1 _res = {v___x_268_, v_tag_267_};
return _res;
}
}
case 10:
{
lean_object* v_expr_269_; 
v_expr_269_ = lean_ctor_get(v_b_148_, 1);
lean_inc_ref(v_expr_269_);
lean_dec_ref_known(v_b_148_, 2);
v_b_148_ = v_expr_269_;
goto _start;
}
default: 
{
v___y_196_ = v_a_149_;
v___y_197_ = v_a_150_;
v___y_198_ = v_a_151_;
v___y_199_ = v_a_152_;
v___y_200_ = v_a_153_;
goto v___jp_195_;
}
}
}
case 10:
{
lean_object* v_expr_272_; 
v_expr_272_ = lean_ctor_get(v_a_147_, 1);
lean_inc_ref(v_expr_272_);
lean_dec_ref_known(v_a_147_, 2);
v_a_147_ = v_expr_272_;
goto _start;
}
default: 
{
if (lean_ptr_tag(v_b_148_) == 10)
{
lean_object* v_expr_275_; 
v_expr_275_ = lean_ctor_get(v_b_148_, 1);
lean_inc_ref(v_expr_275_);
lean_dec_ref_known(v_b_148_, 2);
v_b_148_ = v_expr_275_;
goto _start;
}
else
{
v___y_196_ = v_a_149_;
v___y_197_ = v_a_150_;
v___y_198_ = v_a_151_;
v___y_199_ = v_a_152_;
v___y_200_ = v_a_153_;
goto v___jp_195_;
}
}
}
}
else
{
uint8_t v_tag_278_; lean_object* v___x_279_; 
lean_dec_ref(v_a_149_);
lean_dec_ref(v_b_148_);
lean_dec_ref(v_a_147_);
v_tag_278_ = 0;
v___x_279_ = lean_box(v___x_194_);
struct lean_results_1 _res = {v___x_279_, v_tag_278_};
return _res;
}
v___jp_195_:
{
uint8_t v___x_201_; 
v___x_201_ = l_Lean_Expr_isLambda(v_a_147_);
if (v___x_201_ == 0)
{
uint8_t v___x_202_; 
v___x_202_ = l_Lean_Expr_isLambda(v_b_148_);
if (v___x_202_ == 0)
{
uint8_t v_tag_203_; lean_object* v___x_204_; 
lean_dec_ref(v___y_196_);
lean_dec_ref(v_b_148_);
lean_dec_ref(v_a_147_);
v_tag_203_ = 0;
v___x_204_ = lean_box(v___x_202_);
struct lean_results_1 _res = {v___x_204_, v_tag_203_};
return _res;
}
else
{
lean_object* v___y_205_; uint8_t v___y_206_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompatibleTypes_0__Lean_Compiler_LCNF_InferType_Pure_compatibleTypesFull_etaExpand_x3f(v_a_147_, v___y_196_, v___y_197_, v___y_198_, v___y_199_, v___y_200_);
v___y_205_ = _res.v0;
v___y_206_ = _res.v1;
}
if (v___y_206_ == 0)
{
if (lean_obj_tag(v___y_205_) == 1)
{
lean_object* v_val_207_; 
v_val_207_ = lean_ctor_get(v___y_205_, 0);
lean_inc(v_val_207_);
lean_dec_ref_known(v___y_205_, 1);
v_a_147_ = v_val_207_;
v_a_149_ = v___y_196_;
v_a_150_ = v___y_197_;
v_a_151_ = v___y_198_;
v_a_152_ = v___y_199_;
v_a_153_ = v___y_200_;
goto _start;
}
else
{
uint8_t v_tag_210_; lean_object* v___x_211_; 
lean_dec(v___y_205_);
lean_dec_ref(v___y_196_);
lean_dec_ref(v_b_148_);
v_tag_210_ = 0;
v___x_211_ = lean_box(v___x_201_);
struct lean_results_1 _res = {v___x_211_, v_tag_210_};
return _res;
}
}
else
{
uint8_t v_tag_212_; 
lean_dec_ref(v___y_196_);
lean_dec_ref(v_b_148_);
v_tag_212_ = 1;
struct lean_results_1 _res = {v___y_205_, v_tag_212_};
return _res;
}
}
}
else
{
lean_object* v___y_213_; uint8_t v___y_214_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompatibleTypes_0__Lean_Compiler_LCNF_InferType_Pure_compatibleTypesFull_etaExpand_x3f(v_b_148_, v___y_196_, v___y_197_, v___y_198_, v___y_199_, v___y_200_);
v___y_213_ = _res.v0;
v___y_214_ = _res.v1;
}
if (v___y_214_ == 0)
{
if (lean_obj_tag(v___y_213_) == 1)
{
lean_object* v_val_215_; 
v_val_215_ = lean_ctor_get(v___y_213_, 0);
lean_inc(v_val_215_);
lean_dec_ref_known(v___y_213_, 1);
v_b_148_ = v_val_215_;
v_a_149_ = v___y_196_;
v_a_150_ = v___y_197_;
v_a_151_ = v___y_198_;
v_a_152_ = v___y_199_;
v_a_153_ = v___y_200_;
goto _start;
}
else
{
uint8_t v_tag_218_; lean_object* v___x_219_; 
lean_dec(v___y_213_);
lean_dec_ref(v___y_196_);
lean_dec_ref(v_a_147_);
v_tag_218_ = 0;
v___x_219_ = lean_box(v___x_194_);
struct lean_results_1 _res = {v___x_219_, v_tag_218_};
return _res;
}
}
else
{
uint8_t v_tag_220_; 
lean_dec_ref(v___y_196_);
lean_dec_ref(v_a_147_);
v_tag_220_ = 1;
struct lean_results_1 _res = {v___y_213_, v_tag_220_};
return _res;
}
}
}
}
}
}
else
{
lean_dec_ref(v_a_149_);
lean_dec_ref(v_b_148_);
lean_dec_ref(v_a_147_);
goto v___jp_180_;
}
}
else
{
lean_dec_ref(v_a_149_);
lean_dec_ref(v_b_148_);
lean_dec_ref(v_a_147_);
goto v___jp_180_;
}
v___jp_155_:
{
lean_object* v___y_167_; uint8_t v___y_168_; 
lean_inc_ref(v___y_162_);
lean_inc_ref(v_d_u2081_157_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_InferType_Pure_compatibleTypesFull(v_d_u2081_157_, v_d_u2082_160_, v___y_162_, v___y_163_, v___y_164_, v___y_165_, v___y_166_);
v___y_167_ = _res.v0;
v___y_168_ = _res.v1;
}
if (v___y_168_ == 0)
{
uint8_t v___x_169_; 
v___x_169_ = lean_unbox(v___y_167_);
if (v___x_169_ == 0)
{
lean_dec_ref(v___y_162_);
lean_dec_ref(v_b_u2082_161_);
lean_dec_ref(v_b_u2081_158_);
lean_dec_ref(v_d_u2081_157_);
lean_dec(v_n_156_);
struct lean_results_1 _res = {v___y_167_, v___y_168_};
return _res;
}
else
{
lean_object* v___y_170_; uint8_t v___y_171_; 
lean_dec(v___y_167_);
{
struct lean_results_1 _res = l_Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_InferType_Pure_compatibleTypesFull_spec__0(v___y_162_, v___y_163_, v___y_164_, v___y_165_, v___y_166_);
v___y_170_ = _res.v0;
v___y_171_ = _res.v1;
}
if (v___y_171_ == 0)
{
lean_object* v___x_172_; uint8_t v___x_173_; lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___x_176_; 
lean_inc(v___y_170_);
v___x_172_ = l_Lean_Expr_fvar___override(v___y_170_);
v___x_173_ = 0;
v___x_174_ = l_Lean_LocalContext_mkLocalDecl(v___y_162_, v___y_170_, v_n_156_, v_d_u2081_157_, v_bi_159_, v___x_173_);
v___x_175_ = lean_expr_instantiate1(v_b_u2081_158_, v___x_172_);
lean_dec_ref(v_b_u2081_158_);
v___x_176_ = lean_expr_instantiate1(v_b_u2082_161_, v___x_172_);
lean_dec_ref(v___x_172_);
lean_dec_ref(v_b_u2082_161_);
v_a_147_ = v___x_175_;
v_b_148_ = v___x_176_;
v_a_149_ = v___x_174_;
v_a_150_ = v___y_163_;
v_a_151_ = v___y_164_;
v_a_152_ = v___y_165_;
v_a_153_ = v___y_166_;
goto _start;
}
else
{
uint8_t v_tag_179_; 
lean_dec_ref(v___y_162_);
lean_dec_ref(v_b_u2082_161_);
lean_dec_ref(v_b_u2081_158_);
lean_dec_ref(v_d_u2081_157_);
lean_dec(v_n_156_);
v_tag_179_ = 1;
struct lean_results_1 _res = {v___y_170_, v_tag_179_};
return _res;
}
}
}
else
{
lean_dec_ref(v___y_162_);
lean_dec_ref(v_b_u2082_161_);
lean_dec_ref(v_b_u2081_158_);
lean_dec_ref(v_d_u2081_157_);
lean_dec(v_n_156_);
struct lean_results_1 _res = {v___y_167_, v___y_168_};
return _res;
}
}
v___jp_180_:
{
uint8_t v___x_181_; uint8_t v_tag_182_; lean_object* v___x_183_; 
v___x_181_ = 1;
v_tag_182_ = 0;
v___x_183_ = lean_box(v___x_181_);
struct lean_results_1 _res = {v___x_183_, v_tag_182_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_InferType_Pure_compatibleTypesFull___boxed(lean_object* v_a_280_, lean_object* v_b_281_, lean_object* v_a_282_, lean_object* v_a_283_, lean_object* v_a_284_, lean_object* v_a_285_, lean_object* v_a_286_, lean_object* v_a_287_){
_start:
{
lean_object* v_res_288_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_InferType_Pure_compatibleTypesFull(v_a_280_, v_b_281_, v_a_282_, v_a_283_, v_a_284_, v_a_285_, v_a_286_);
v_res_288_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_288_, 0, _res.v0);
}
lean_dec(v_a_286_);
lean_dec_ref(v_a_285_);
lean_dec(v_a_284_);
lean_dec_ref(v_a_283_);
return v_res_288_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_InferType_Pure_compatibleTypesFull_spec__0_spec__0(lean_object* v___y_289_, lean_object* v___y_290_, lean_object* v___y_291_, lean_object* v___y_292_, lean_object* v___y_293_){
_start:
{
return l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_InferType_Pure_compatibleTypesFull_spec__0_spec__0___redArg(v___y_293_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_InferType_Pure_compatibleTypesFull_spec__0_spec__0___boxed(lean_object* v___y_297_, lean_object* v___y_298_, lean_object* v___y_299_, lean_object* v___y_300_, lean_object* v___y_301_, lean_object* v___y_302_){
_start:
{
lean_object* v_res_303_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_InferType_Pure_compatibleTypesFull_spec__0_spec__0(v___y_297_, v___y_298_, v___y_299_, v___y_300_, v___y_301_);
v_res_303_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_303_, 0, _res.v0);
}
lean_dec(v___y_301_);
lean_dec_ref(v___y_300_);
lean_dec(v___y_299_);
lean_dec_ref(v___y_298_);
lean_dec_ref(v___y_297_);
return v_res_303_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_InferType_Pure_compatibleTypes(lean_object* v_a_304_, lean_object* v_b_305_, lean_object* v_a_306_, lean_object* v_a_307_, lean_object* v_a_308_, lean_object* v_a_309_, lean_object* v_a_310_){
_start:
{
uint8_t v___x_312_; 
lean_inc_ref(v_b_305_);
lean_inc_ref(v_a_304_);
v___x_312_ = l_Lean_Compiler_LCNF_compatibleTypesQuick(v_a_304_, v_b_305_);
if (v___x_312_ == 0)
{
lean_inc_ref(v_a_306_);
return l_Lean_Compiler_LCNF_InferType_Pure_compatibleTypesFull(v_a_304_, v_b_305_, v_a_306_, v_a_307_, v_a_308_, v_a_309_, v_a_310_);
}
else
{
uint8_t v_tag_315_; lean_object* v___x_316_; 
lean_dec_ref(v_b_305_);
lean_dec_ref(v_a_304_);
v_tag_315_ = 0;
v___x_316_ = lean_box(v___x_312_);
struct lean_results_1 _res = {v___x_316_, v_tag_315_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_InferType_Pure_compatibleTypes___boxed(lean_object* v_a_317_, lean_object* v_b_318_, lean_object* v_a_319_, lean_object* v_a_320_, lean_object* v_a_321_, lean_object* v_a_322_, lean_object* v_a_323_, lean_object* v_a_324_){
_start:
{
lean_object* v_res_325_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_InferType_Pure_compatibleTypes(v_a_317_, v_b_318_, v_a_319_, v_a_320_, v_a_321_, v_a_322_, v_a_323_);
v_res_325_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_325_, 0, _res.v0);
}
lean_dec(v_a_323_);
lean_dec_ref(v_a_322_);
lean_dec(v_a_321_);
lean_dec_ref(v_a_320_);
lean_dec_ref(v_a_319_);
return v_res_325_;
}
}
lean_object* runtime_initialize_Lean_Compiler_LCNF_InferType(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_CompatibleTypes(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_LCNF_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_CompatibleTypes(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_LCNF_InferType(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_CompatibleTypes(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_LCNF_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_CompatibleTypes(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_CompatibleTypes(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_CompatibleTypes(builtin);
}
#ifdef __cplusplus
}
#endif
