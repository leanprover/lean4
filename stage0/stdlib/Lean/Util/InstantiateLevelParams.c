// Lean compiler output
// Module: Lean.Util.InstantiateLevelParams
// Imports: public import Lean.Util.ReplaceExpr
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
uint8_t l_List_isEmpty___redArg(lean_object*);
uint8_t l_Lean_Expr_hasLevelParam(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
uint8_t l_Lean_Level_hasParam(lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Level_succ___override(lean_object*);
lean_object* l_Lean_mkLevelMax_x27(lean_object*, lean_object*);
lean_object* l_Lean_simpLevelMax_x27(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkLevelIMax_x27(lean_object*, lean_object*);
lean_object* l_Lean_simpLevelIMax_x27(lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
uint8_t l_ptrEqList___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_sort___override(lean_object*);
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_instBEqBinderInfo_beq(uint8_t, uint8_t);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_letE___override(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l___private_Lean_Level_0__Lean_Level_substParams_go(lean_object*, lean_object*);
lean_object* l_List_mapTR_loop___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_replace_expr(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_instantiateLevelParamsCore(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_instantiateLevelParamsCore___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_getParamSubst(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_getParamSubst___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_expr_instantiate_level_params(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsImpl___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_instantiateLevelParams(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_instantiateLevelParams___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_substParams_go___at___00__private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsNoCache_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_substParams_go___at___00__private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsNoCache_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsNoCache_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsNoCache_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsNoCache_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsNoCache_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_replaceNoCache___at___00Lean_Expr_instantiateLevelParamsNoCache_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_replaceNoCache___at___00Lean_Expr_instantiateLevelParamsNoCache_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_instantiateLevelParamsNoCache(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_instantiateLevelParamsNoCache___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_getParamSubstArray(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_getParamSubstArray___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_substParams_go___at___00__private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsCore___at___00Lean_Expr_instantiateLevelParamsArray_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_substParams_go___at___00__private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsCore___at___00Lean_Expr_instantiateLevelParamsArray_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsCore___at___00Lean_Expr_instantiateLevelParamsArray_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsCore___at___00Lean_Expr_instantiateLevelParamsArray_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsCore___at___00Lean_Expr_instantiateLevelParamsArray_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsCore___at___00Lean_Expr_instantiateLevelParamsArray_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_instantiateLevelParamsCore___at___00Lean_Expr_instantiateLevelParamsArray_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_instantiateLevelParamsCore___at___00Lean_Expr_instantiateLevelParamsArray_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_instantiateLevelParamsArray(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_instantiateLevelParamsArray___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___lam__0(lean_object* v_s_1_, lean_object* v_u_2_){
_start:
{
lean_object* v___x_3_; 
v___x_3_ = l___private_Lean_Level_0__Lean_Level_substParams_go(v_s_1_, v_u_2_);
return v___x_3_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn(lean_object* v_s_4_, lean_object* v_e_5_){
_start:
{
uint8_t v___x_6_; 
v___x_6_ = l_Lean_Expr_hasLevelParam(v_e_5_);
if (v___x_6_ == 0)
{
lean_object* v___x_7_; 
lean_dec_ref(v_s_4_);
v___x_7_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_7_, 0, v_e_5_);
return v___x_7_;
}
else
{
switch(lean_ptr_tag(v_e_5_))
{
case 4:
{
lean_object* v_declName_8_; lean_object* v_us_9_; lean_object* v___f_10_; lean_object* v___x_11_; lean_object* v___x_12_; uint8_t v___x_13_; 
v_declName_8_ = lean_ctor_get(v_e_5_, 0);
v_us_9_ = lean_ctor_get(v_e_5_, 1);
v___f_10_ = lean_alloc_closure((void*)(l___private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___lam__0), 2, 1);
lean_closure_set(v___f_10_, 0, v_s_4_);
v___x_11_ = lean_box(0);
lean_inc(v_us_9_);
v___x_12_ = l_List_mapTR_loop___redArg(v___f_10_, v_us_9_, v___x_11_);
v___x_13_ = l_ptrEqList___redArg(v_us_9_, v___x_12_);
if (v___x_13_ == 0)
{
lean_object* v___x_14_; lean_object* v___x_15_; 
lean_inc(v_declName_8_);
lean_dec_ref_known(v_e_5_, 2);
v___x_14_ = l_Lean_Expr_const___override(v_declName_8_, v___x_12_);
v___x_15_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_15_, 0, v___x_14_);
return v___x_15_;
}
else
{
lean_object* v___x_16_; 
lean_dec(v___x_12_);
v___x_16_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_16_, 0, v_e_5_);
return v___x_16_;
}
}
case 3:
{
lean_object* v_u_17_; lean_object* v___x_18_; size_t v___x_19_; size_t v___x_20_; uint8_t v___x_21_; 
v_u_17_ = lean_ctor_get(v_e_5_, 0);
lean_inc(v_u_17_);
v___x_18_ = l___private_Lean_Level_0__Lean_Level_substParams_go(v_s_4_, v_u_17_);
v___x_19_ = lean_ptr_addr(v_u_17_);
v___x_20_ = lean_ptr_addr(v___x_18_);
v___x_21_ = lean_usize_dec_eq(v___x_19_, v___x_20_);
if (v___x_21_ == 0)
{
lean_object* v___x_22_; lean_object* v___x_23_; 
lean_dec_ref_known(v_e_5_, 1);
v___x_22_ = l_Lean_Expr_sort___override(v___x_18_);
v___x_23_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_23_, 0, v___x_22_);
return v___x_23_;
}
else
{
lean_object* v___x_24_; 
lean_dec(v___x_18_);
v___x_24_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_24_, 0, v_e_5_);
return v___x_24_;
}
}
default: 
{
lean_object* v___x_25_; 
lean_dec_ref(v_e_5_);
lean_dec_ref(v_s_4_);
v___x_25_ = lean_box(0);
return v___x_25_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_instantiateLevelParamsCore(lean_object* v_s_26_, lean_object* v_e_27_){
_start:
{
lean_object* v___x_28_; lean_object* v___x_29_; 
v___x_28_ = lean_alloc_closure((void*)(l___private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn), 2, 1);
lean_closure_set(v___x_28_, 0, v_s_26_);
v___x_29_ = lean_replace_expr(v___x_28_, v_e_27_);
lean_dec_ref(v___x_28_);
return v___x_29_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_instantiateLevelParamsCore___boxed(lean_object* v_s_30_, lean_object* v_e_31_){
_start:
{
lean_object* v_res_32_; 
v_res_32_ = l_Lean_Expr_instantiateLevelParamsCore(v_s_30_, v_e_31_);
lean_dec_ref(v_e_31_);
return v_res_32_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_getParamSubst(lean_object* v_x_33_, lean_object* v_x_34_, lean_object* v_x_35_){
_start:
{
if (lean_obj_tag(v_x_33_) == 1)
{
if (lean_obj_tag(v_x_34_) == 1)
{
lean_object* v_head_36_; lean_object* v_tail_37_; lean_object* v_head_38_; lean_object* v_tail_39_; uint8_t v___x_40_; 
v_head_36_ = lean_ctor_get(v_x_33_, 0);
v_tail_37_ = lean_ctor_get(v_x_33_, 1);
v_head_38_ = lean_ctor_get(v_x_34_, 0);
v_tail_39_ = lean_ctor_get(v_x_34_, 1);
v___x_40_ = lean_name_eq(v_head_36_, v_x_35_);
if (v___x_40_ == 0)
{
v_x_33_ = v_tail_37_;
v_x_34_ = v_tail_39_;
goto _start;
}
else
{
lean_object* v___x_42_; 
lean_inc(v_head_38_);
v___x_42_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_42_, 0, v_head_38_);
return v___x_42_;
}
}
else
{
lean_object* v___x_43_; 
v___x_43_ = lean_box(0);
return v___x_43_;
}
}
else
{
lean_object* v___x_44_; 
v___x_44_ = lean_box(0);
return v___x_44_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_getParamSubst___boxed(lean_object* v_x_45_, lean_object* v_x_46_, lean_object* v_x_47_){
_start:
{
lean_object* v_res_48_; 
v_res_48_ = l___private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_getParamSubst(v_x_45_, v_x_46_, v_x_47_);
lean_dec(v_x_47_);
lean_dec(v_x_46_);
lean_dec(v_x_45_);
return v_res_48_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsImpl___boxed(lean_object* v_e_52_, lean_object* v_paramNames_53_, lean_object* v_lvls_54_){
_start:
{
lean_object* v_res_55_; 
v_res_55_ = lean_expr_instantiate_level_params(v_e_52_, v_paramNames_53_, v_lvls_54_);
lean_dec(v_lvls_54_);
lean_dec(v_paramNames_53_);
lean_dec_ref(v_e_52_);
return v_res_55_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_instantiateLevelParams(lean_object* v_e_56_, lean_object* v_paramNames_57_, lean_object* v_lvls_58_){
_start:
{
uint8_t v___x_59_; 
v___x_59_ = l_List_isEmpty___redArg(v_paramNames_57_);
if (v___x_59_ == 0)
{
uint8_t v___x_60_; 
v___x_60_ = l_List_isEmpty___redArg(v_lvls_58_);
if (v___x_60_ == 0)
{
lean_object* v___x_61_; 
v___x_61_ = lean_expr_instantiate_level_params(v_e_56_, v_paramNames_57_, v_lvls_58_);
return v___x_61_;
}
else
{
lean_inc_ref(v_e_56_);
return v_e_56_;
}
}
else
{
lean_inc_ref(v_e_56_);
return v_e_56_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_instantiateLevelParams___boxed(lean_object* v_e_62_, lean_object* v_paramNames_63_, lean_object* v_lvls_64_){
_start:
{
lean_object* v_res_65_; 
v_res_65_ = l_Lean_Expr_instantiateLevelParams(v_e_62_, v_paramNames_63_, v_lvls_64_);
lean_dec(v_lvls_64_);
lean_dec(v_paramNames_63_);
lean_dec_ref(v_e_62_);
return v_res_65_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_substParams_go___at___00__private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsNoCache_spec__0_spec__0(lean_object* v_paramNames_66_, lean_object* v_lvls_67_, lean_object* v_u_68_){
_start:
{
switch(lean_obj_tag(v_u_68_))
{
case 1:
{
lean_object* v_a_69_; uint8_t v___x_70_; 
v_a_69_ = lean_ctor_get(v_u_68_, 0);
v___x_70_ = l_Lean_Level_hasParam(v_u_68_);
if (v___x_70_ == 0)
{
lean_inc_ref(v_u_68_);
return v_u_68_;
}
else
{
lean_object* v___x_71_; size_t v___x_72_; size_t v___x_73_; uint8_t v___x_74_; 
v___x_71_ = l___private_Lean_Level_0__Lean_Level_substParams_go___at___00__private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsNoCache_spec__0_spec__0(v_paramNames_66_, v_lvls_67_, v_a_69_);
v___x_72_ = lean_ptr_addr(v_a_69_);
v___x_73_ = lean_ptr_addr(v___x_71_);
v___x_74_ = lean_usize_dec_eq(v___x_72_, v___x_73_);
if (v___x_74_ == 0)
{
lean_object* v___x_75_; 
v___x_75_ = l_Lean_Level_succ___override(v___x_71_);
return v___x_75_;
}
else
{
lean_dec(v___x_71_);
lean_inc_ref(v_u_68_);
return v_u_68_;
}
}
}
case 2:
{
lean_object* v_a_76_; lean_object* v_a_77_; uint8_t v___x_78_; 
v_a_76_ = lean_ctor_get(v_u_68_, 0);
v_a_77_ = lean_ctor_get(v_u_68_, 1);
v___x_78_ = l_Lean_Level_hasParam(v_u_68_);
if (v___x_78_ == 0)
{
lean_inc_ref(v_u_68_);
return v_u_68_;
}
else
{
lean_object* v___x_79_; lean_object* v___x_80_; size_t v___x_81_; size_t v___x_82_; uint8_t v___x_83_; 
v___x_79_ = l___private_Lean_Level_0__Lean_Level_substParams_go___at___00__private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsNoCache_spec__0_spec__0(v_paramNames_66_, v_lvls_67_, v_a_76_);
v___x_80_ = l___private_Lean_Level_0__Lean_Level_substParams_go___at___00__private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsNoCache_spec__0_spec__0(v_paramNames_66_, v_lvls_67_, v_a_77_);
v___x_81_ = lean_ptr_addr(v_a_76_);
v___x_82_ = lean_ptr_addr(v___x_79_);
v___x_83_ = lean_usize_dec_eq(v___x_81_, v___x_82_);
if (v___x_83_ == 0)
{
lean_object* v___x_84_; 
v___x_84_ = l_Lean_mkLevelMax_x27(v___x_79_, v___x_80_);
return v___x_84_;
}
else
{
size_t v___x_85_; size_t v___x_86_; uint8_t v___x_87_; 
v___x_85_ = lean_ptr_addr(v_a_77_);
v___x_86_ = lean_ptr_addr(v___x_80_);
v___x_87_ = lean_usize_dec_eq(v___x_85_, v___x_86_);
if (v___x_87_ == 0)
{
lean_object* v___x_88_; 
v___x_88_ = l_Lean_mkLevelMax_x27(v___x_79_, v___x_80_);
return v___x_88_;
}
else
{
lean_object* v___x_89_; 
v___x_89_ = l_Lean_simpLevelMax_x27(v___x_79_, v___x_80_, v_u_68_);
lean_dec(v___x_80_);
lean_dec(v___x_79_);
return v___x_89_;
}
}
}
}
case 3:
{
lean_object* v_a_90_; lean_object* v_a_91_; uint8_t v___x_92_; 
v_a_90_ = lean_ctor_get(v_u_68_, 0);
v_a_91_ = lean_ctor_get(v_u_68_, 1);
v___x_92_ = l_Lean_Level_hasParam(v_u_68_);
if (v___x_92_ == 0)
{
lean_inc_ref(v_u_68_);
return v_u_68_;
}
else
{
lean_object* v___x_93_; lean_object* v___x_94_; size_t v___x_95_; size_t v___x_96_; uint8_t v___x_97_; 
v___x_93_ = l___private_Lean_Level_0__Lean_Level_substParams_go___at___00__private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsNoCache_spec__0_spec__0(v_paramNames_66_, v_lvls_67_, v_a_90_);
v___x_94_ = l___private_Lean_Level_0__Lean_Level_substParams_go___at___00__private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsNoCache_spec__0_spec__0(v_paramNames_66_, v_lvls_67_, v_a_91_);
v___x_95_ = lean_ptr_addr(v_a_90_);
v___x_96_ = lean_ptr_addr(v___x_93_);
v___x_97_ = lean_usize_dec_eq(v___x_95_, v___x_96_);
if (v___x_97_ == 0)
{
lean_object* v___x_98_; 
v___x_98_ = l_Lean_mkLevelIMax_x27(v___x_93_, v___x_94_);
return v___x_98_;
}
else
{
size_t v___x_99_; size_t v___x_100_; uint8_t v___x_101_; 
v___x_99_ = lean_ptr_addr(v_a_91_);
v___x_100_ = lean_ptr_addr(v___x_94_);
v___x_101_ = lean_usize_dec_eq(v___x_99_, v___x_100_);
if (v___x_101_ == 0)
{
lean_object* v___x_102_; 
v___x_102_ = l_Lean_mkLevelIMax_x27(v___x_93_, v___x_94_);
return v___x_102_;
}
else
{
lean_object* v___x_103_; 
v___x_103_ = l_Lean_simpLevelIMax_x27(v___x_93_, v___x_94_, v_u_68_);
return v___x_103_;
}
}
}
}
case 4:
{
lean_object* v_a_104_; lean_object* v___x_105_; 
v_a_104_ = lean_ctor_get(v_u_68_, 0);
v___x_105_ = l___private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_getParamSubst(v_paramNames_66_, v_lvls_67_, v_a_104_);
if (!lean_is_scalar(v___x_105_))
{
lean_object* v_val_106_; 
v_val_106_ = lean_ctor_get(v___x_105_, 0);
lean_inc(v_val_106_);
lean_dec_ref_known(v___x_105_, 1);
return v_val_106_;
}
else
{
lean_inc_ref(v_u_68_);
return v_u_68_;
}
}
default: 
{
lean_inc(v_u_68_);
return v_u_68_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_substParams_go___at___00__private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsNoCache_spec__0_spec__0___boxed(lean_object* v_paramNames_107_, lean_object* v_lvls_108_, lean_object* v_u_109_){
_start:
{
lean_object* v_res_110_; 
v_res_110_ = l___private_Lean_Level_0__Lean_Level_substParams_go___at___00__private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsNoCache_spec__0_spec__0(v_paramNames_107_, v_lvls_108_, v_u_109_);
lean_dec(v_u_109_);
lean_dec(v_lvls_108_);
lean_dec(v_paramNames_107_);
return v_res_110_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsNoCache_spec__0_spec__1(lean_object* v_paramNames_111_, lean_object* v_lvls_112_, lean_object* v_a_113_, lean_object* v_a_114_){
_start:
{
if (!lean_is_scalar(v_a_113_))
{
lean_object* v_head_116_; lean_object* v_tail_117_; lean_object* v___x_119_; uint8_t v_isShared_120_; uint8_t v_isSharedCheck_126_; 
v_head_116_ = lean_ctor_get(v_a_113_, 0);
v_tail_117_ = lean_ctor_get(v_a_113_, 1);
v_isSharedCheck_126_ = !lean_is_exclusive(v_a_113_);
if (v_isSharedCheck_126_ == 0)
{
v___x_119_ = v_a_113_;
v_isShared_120_ = v_isSharedCheck_126_;
goto v_resetjp_118_;
}
else
{
lean_inc(v_tail_117_);
lean_inc(v_head_116_);
lean_dec(v_a_113_);
v___x_119_ = lean_box(0);
v_isShared_120_ = v_isSharedCheck_126_;
goto v_resetjp_118_;
}
v_resetjp_118_:
{
lean_object* v___x_121_; lean_object* v___x_123_; 
v___x_121_ = l___private_Lean_Level_0__Lean_Level_substParams_go___at___00__private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsNoCache_spec__0_spec__0(v_paramNames_111_, v_lvls_112_, v_head_116_);
lean_dec(v_head_116_);
if (v_isShared_120_ == 0)
{
lean_ctor_set(v___x_119_, 1, v_a_114_);
lean_ctor_set(v___x_119_, 0, v___x_121_);
v___x_123_ = v___x_119_;
goto v_reusejp_122_;
}
else
{
lean_object* v_reuseFailAlloc_125_; 
v_reuseFailAlloc_125_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_125_, 0, v___x_121_);
lean_ctor_set(v_reuseFailAlloc_125_, 1, v_a_114_);
v___x_123_ = v_reuseFailAlloc_125_;
goto v_reusejp_122_;
}
v_reusejp_122_:
{
v_a_113_ = v_tail_117_;
v_a_114_ = v___x_123_;
goto _start;
}
}
}
else
{
lean_object* v___x_115_; 
v___x_115_ = l_List_reverse___redArg(v_a_114_);
return v___x_115_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsNoCache_spec__0_spec__1___boxed(lean_object* v_paramNames_127_, lean_object* v_lvls_128_, lean_object* v_a_129_, lean_object* v_a_130_){
_start:
{
lean_object* v_res_131_; 
v_res_131_ = l_List_mapTR_loop___at___00__private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsNoCache_spec__0_spec__1(v_paramNames_127_, v_lvls_128_, v_a_129_, v_a_130_);
lean_dec(v_lvls_128_);
lean_dec(v_paramNames_127_);
return v_res_131_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsNoCache_spec__0(lean_object* v_paramNames_132_, lean_object* v_lvls_133_, lean_object* v_e_134_){
_start:
{
uint8_t v___x_135_; 
v___x_135_ = l_Lean_Expr_hasLevelParam(v_e_134_);
if (v___x_135_ == 0)
{
lean_object* v___x_136_; 
v___x_136_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_136_, 0, v_e_134_);
return v___x_136_;
}
else
{
switch(lean_ptr_tag(v_e_134_))
{
case 4:
{
lean_object* v_declName_137_; lean_object* v_us_138_; lean_object* v___x_139_; lean_object* v___x_140_; uint8_t v___x_141_; 
v_declName_137_ = lean_ctor_get(v_e_134_, 0);
v_us_138_ = lean_ctor_get(v_e_134_, 1);
v___x_139_ = lean_box(0);
lean_inc(v_us_138_);
v___x_140_ = l_List_mapTR_loop___at___00__private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsNoCache_spec__0_spec__1(v_paramNames_132_, v_lvls_133_, v_us_138_, v___x_139_);
v___x_141_ = l_ptrEqList___redArg(v_us_138_, v___x_140_);
if (v___x_141_ == 0)
{
lean_object* v___x_142_; lean_object* v___x_143_; 
lean_inc(v_declName_137_);
lean_dec_ref_known(v_e_134_, 2);
v___x_142_ = l_Lean_Expr_const___override(v_declName_137_, v___x_140_);
v___x_143_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_143_, 0, v___x_142_);
return v___x_143_;
}
else
{
lean_object* v___x_144_; 
lean_dec(v___x_140_);
v___x_144_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_144_, 0, v_e_134_);
return v___x_144_;
}
}
case 3:
{
lean_object* v_u_145_; lean_object* v___x_146_; size_t v___x_147_; size_t v___x_148_; uint8_t v___x_149_; 
v_u_145_ = lean_ctor_get(v_e_134_, 0);
v___x_146_ = l___private_Lean_Level_0__Lean_Level_substParams_go___at___00__private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsNoCache_spec__0_spec__0(v_paramNames_132_, v_lvls_133_, v_u_145_);
v___x_147_ = lean_ptr_addr(v_u_145_);
v___x_148_ = lean_ptr_addr(v___x_146_);
v___x_149_ = lean_usize_dec_eq(v___x_147_, v___x_148_);
if (v___x_149_ == 0)
{
lean_object* v___x_150_; lean_object* v___x_151_; 
lean_dec_ref_known(v_e_134_, 1);
v___x_150_ = l_Lean_Expr_sort___override(v___x_146_);
v___x_151_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_151_, 0, v___x_150_);
return v___x_151_;
}
else
{
lean_object* v___x_152_; 
lean_dec(v___x_146_);
v___x_152_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_152_, 0, v_e_134_);
return v___x_152_;
}
}
default: 
{
lean_object* v___x_153_; 
lean_dec_ref(v_e_134_);
v___x_153_ = lean_box(0);
return v___x_153_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsNoCache_spec__0___boxed(lean_object* v_paramNames_154_, lean_object* v_lvls_155_, lean_object* v_e_156_){
_start:
{
lean_object* v_res_157_; 
v_res_157_ = l___private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsNoCache_spec__0(v_paramNames_154_, v_lvls_155_, v_e_156_);
lean_dec(v_lvls_155_);
lean_dec(v_paramNames_154_);
return v_res_157_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_replaceNoCache___at___00Lean_Expr_instantiateLevelParamsNoCache_spec__1(lean_object* v_paramNames_158_, lean_object* v_lvls_159_, lean_object* v_e_160_){
_start:
{
lean_object* v___x_161_; 
lean_inc_ref(v_e_160_);
v___x_161_ = l___private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsNoCache_spec__0(v_paramNames_158_, v_lvls_159_, v_e_160_);
if (!lean_is_scalar(v___x_161_))
{
lean_object* v_val_241_; 
lean_dec_ref(v_e_160_);
v_val_241_ = lean_ctor_get(v___x_161_, 0);
lean_inc(v_val_241_);
lean_dec_ref_known(v___x_161_, 1);
return v_val_241_;
}
else
{
switch(lean_ptr_tag(v_e_160_))
{
case 7:
{
lean_object* v_binderName_162_; lean_object* v_binderType_163_; lean_object* v_body_164_; uint8_t v_binderInfo_165_; lean_object* v_d_166_; lean_object* v_b_167_; size_t v___x_168_; size_t v___x_169_; uint8_t v___x_170_; 
v_binderName_162_ = lean_ctor_get(v_e_160_, 0);
v_binderType_163_ = lean_ctor_get(v_e_160_, 1);
v_body_164_ = lean_ctor_get(v_e_160_, 2);
v_binderInfo_165_ = lean_ctor_get_uint8(v_e_160_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_163_);
v_d_166_ = l_Lean_Expr_replaceNoCache___at___00Lean_Expr_instantiateLevelParamsNoCache_spec__1(v_paramNames_158_, v_lvls_159_, v_binderType_163_);
lean_inc_ref(v_body_164_);
v_b_167_ = l_Lean_Expr_replaceNoCache___at___00Lean_Expr_instantiateLevelParamsNoCache_spec__1(v_paramNames_158_, v_lvls_159_, v_body_164_);
v___x_168_ = lean_ptr_addr(v_binderType_163_);
v___x_169_ = lean_ptr_addr(v_d_166_);
v___x_170_ = lean_usize_dec_eq(v___x_168_, v___x_169_);
if (v___x_170_ == 0)
{
lean_object* v___x_171_; 
lean_inc(v_binderName_162_);
lean_dec_ref_known(v_e_160_, 3);
v___x_171_ = l_Lean_Expr_forallE___override(v_binderName_162_, v_d_166_, v_b_167_, v_binderInfo_165_);
return v___x_171_;
}
else
{
size_t v___x_172_; size_t v___x_173_; uint8_t v___x_174_; 
v___x_172_ = lean_ptr_addr(v_body_164_);
v___x_173_ = lean_ptr_addr(v_b_167_);
v___x_174_ = lean_usize_dec_eq(v___x_172_, v___x_173_);
if (v___x_174_ == 0)
{
lean_object* v___x_175_; 
lean_inc(v_binderName_162_);
lean_dec_ref_known(v_e_160_, 3);
v___x_175_ = l_Lean_Expr_forallE___override(v_binderName_162_, v_d_166_, v_b_167_, v_binderInfo_165_);
return v___x_175_;
}
else
{
uint8_t v___x_176_; 
v___x_176_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_165_, v_binderInfo_165_);
if (v___x_176_ == 0)
{
lean_object* v___x_177_; 
lean_inc(v_binderName_162_);
lean_dec_ref_known(v_e_160_, 3);
v___x_177_ = l_Lean_Expr_forallE___override(v_binderName_162_, v_d_166_, v_b_167_, v_binderInfo_165_);
return v___x_177_;
}
else
{
lean_dec_ref(v_b_167_);
lean_dec_ref(v_d_166_);
return v_e_160_;
}
}
}
}
case 6:
{
lean_object* v_binderName_178_; lean_object* v_binderType_179_; lean_object* v_body_180_; uint8_t v_binderInfo_181_; lean_object* v_d_182_; lean_object* v_b_183_; size_t v___x_184_; size_t v___x_185_; uint8_t v___x_186_; 
v_binderName_178_ = lean_ctor_get(v_e_160_, 0);
v_binderType_179_ = lean_ctor_get(v_e_160_, 1);
v_body_180_ = lean_ctor_get(v_e_160_, 2);
v_binderInfo_181_ = lean_ctor_get_uint8(v_e_160_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_179_);
v_d_182_ = l_Lean_Expr_replaceNoCache___at___00Lean_Expr_instantiateLevelParamsNoCache_spec__1(v_paramNames_158_, v_lvls_159_, v_binderType_179_);
lean_inc_ref(v_body_180_);
v_b_183_ = l_Lean_Expr_replaceNoCache___at___00Lean_Expr_instantiateLevelParamsNoCache_spec__1(v_paramNames_158_, v_lvls_159_, v_body_180_);
v___x_184_ = lean_ptr_addr(v_binderType_179_);
v___x_185_ = lean_ptr_addr(v_d_182_);
v___x_186_ = lean_usize_dec_eq(v___x_184_, v___x_185_);
if (v___x_186_ == 0)
{
lean_object* v___x_187_; 
lean_inc(v_binderName_178_);
lean_dec_ref_known(v_e_160_, 3);
v___x_187_ = l_Lean_Expr_lam___override(v_binderName_178_, v_d_182_, v_b_183_, v_binderInfo_181_);
return v___x_187_;
}
else
{
size_t v___x_188_; size_t v___x_189_; uint8_t v___x_190_; 
v___x_188_ = lean_ptr_addr(v_body_180_);
v___x_189_ = lean_ptr_addr(v_b_183_);
v___x_190_ = lean_usize_dec_eq(v___x_188_, v___x_189_);
if (v___x_190_ == 0)
{
lean_object* v___x_191_; 
lean_inc(v_binderName_178_);
lean_dec_ref_known(v_e_160_, 3);
v___x_191_ = l_Lean_Expr_lam___override(v_binderName_178_, v_d_182_, v_b_183_, v_binderInfo_181_);
return v___x_191_;
}
else
{
uint8_t v___x_192_; 
v___x_192_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_181_, v_binderInfo_181_);
if (v___x_192_ == 0)
{
lean_object* v___x_193_; 
lean_inc(v_binderName_178_);
lean_dec_ref_known(v_e_160_, 3);
v___x_193_ = l_Lean_Expr_lam___override(v_binderName_178_, v_d_182_, v_b_183_, v_binderInfo_181_);
return v___x_193_;
}
else
{
lean_dec_ref(v_b_183_);
lean_dec_ref(v_d_182_);
return v_e_160_;
}
}
}
}
case 10:
{
lean_object* v_data_194_; lean_object* v_expr_195_; lean_object* v_b_196_; size_t v___x_197_; size_t v___x_198_; uint8_t v___x_199_; 
v_data_194_ = lean_ctor_get(v_e_160_, 0);
v_expr_195_ = lean_ctor_get(v_e_160_, 1);
lean_inc_ref(v_expr_195_);
v_b_196_ = l_Lean_Expr_replaceNoCache___at___00Lean_Expr_instantiateLevelParamsNoCache_spec__1(v_paramNames_158_, v_lvls_159_, v_expr_195_);
v___x_197_ = lean_ptr_addr(v_expr_195_);
v___x_198_ = lean_ptr_addr(v_b_196_);
v___x_199_ = lean_usize_dec_eq(v___x_197_, v___x_198_);
if (v___x_199_ == 0)
{
lean_object* v___x_200_; 
lean_inc(v_data_194_);
lean_dec_ref_known(v_e_160_, 2);
v___x_200_ = l_Lean_Expr_mdata___override(v_data_194_, v_b_196_);
return v___x_200_;
}
else
{
lean_dec_ref(v_b_196_);
return v_e_160_;
}
}
case 8:
{
lean_object* v_declName_201_; lean_object* v_type_202_; lean_object* v_value_203_; lean_object* v_body_204_; uint8_t v_nondep_205_; lean_object* v_t_206_; lean_object* v_v_207_; lean_object* v_b_208_; size_t v___x_209_; size_t v___x_210_; uint8_t v___x_211_; 
v_declName_201_ = lean_ctor_get(v_e_160_, 0);
v_type_202_ = lean_ctor_get(v_e_160_, 1);
v_value_203_ = lean_ctor_get(v_e_160_, 2);
v_body_204_ = lean_ctor_get(v_e_160_, 3);
v_nondep_205_ = lean_ctor_get_uint8(v_e_160_, sizeof(void*)*4 + 8);
lean_inc_ref(v_type_202_);
v_t_206_ = l_Lean_Expr_replaceNoCache___at___00Lean_Expr_instantiateLevelParamsNoCache_spec__1(v_paramNames_158_, v_lvls_159_, v_type_202_);
lean_inc_ref(v_value_203_);
v_v_207_ = l_Lean_Expr_replaceNoCache___at___00Lean_Expr_instantiateLevelParamsNoCache_spec__1(v_paramNames_158_, v_lvls_159_, v_value_203_);
lean_inc_ref(v_body_204_);
v_b_208_ = l_Lean_Expr_replaceNoCache___at___00Lean_Expr_instantiateLevelParamsNoCache_spec__1(v_paramNames_158_, v_lvls_159_, v_body_204_);
v___x_209_ = lean_ptr_addr(v_type_202_);
v___x_210_ = lean_ptr_addr(v_t_206_);
v___x_211_ = lean_usize_dec_eq(v___x_209_, v___x_210_);
if (v___x_211_ == 0)
{
lean_object* v___x_212_; 
lean_inc(v_declName_201_);
lean_dec_ref_known(v_e_160_, 4);
v___x_212_ = l_Lean_Expr_letE___override(v_declName_201_, v_t_206_, v_v_207_, v_b_208_, v_nondep_205_);
return v___x_212_;
}
else
{
size_t v___x_213_; size_t v___x_214_; uint8_t v___x_215_; 
v___x_213_ = lean_ptr_addr(v_value_203_);
v___x_214_ = lean_ptr_addr(v_v_207_);
v___x_215_ = lean_usize_dec_eq(v___x_213_, v___x_214_);
if (v___x_215_ == 0)
{
lean_object* v___x_216_; 
lean_inc(v_declName_201_);
lean_dec_ref_known(v_e_160_, 4);
v___x_216_ = l_Lean_Expr_letE___override(v_declName_201_, v_t_206_, v_v_207_, v_b_208_, v_nondep_205_);
return v___x_216_;
}
else
{
size_t v___x_217_; size_t v___x_218_; uint8_t v___x_219_; 
v___x_217_ = lean_ptr_addr(v_body_204_);
v___x_218_ = lean_ptr_addr(v_b_208_);
v___x_219_ = lean_usize_dec_eq(v___x_217_, v___x_218_);
if (v___x_219_ == 0)
{
lean_object* v___x_220_; 
lean_inc(v_declName_201_);
lean_dec_ref_known(v_e_160_, 4);
v___x_220_ = l_Lean_Expr_letE___override(v_declName_201_, v_t_206_, v_v_207_, v_b_208_, v_nondep_205_);
return v___x_220_;
}
else
{
lean_dec_ref(v_b_208_);
lean_dec_ref(v_v_207_);
lean_dec_ref(v_t_206_);
return v_e_160_;
}
}
}
}
case 5:
{
lean_object* v_fn_221_; lean_object* v_arg_222_; lean_object* v_f_223_; lean_object* v_a_224_; size_t v___x_225_; size_t v___x_226_; uint8_t v___x_227_; 
v_fn_221_ = lean_ctor_get(v_e_160_, 0);
v_arg_222_ = lean_ctor_get(v_e_160_, 1);
lean_inc_ref(v_fn_221_);
v_f_223_ = l_Lean_Expr_replaceNoCache___at___00Lean_Expr_instantiateLevelParamsNoCache_spec__1(v_paramNames_158_, v_lvls_159_, v_fn_221_);
lean_inc_ref(v_arg_222_);
v_a_224_ = l_Lean_Expr_replaceNoCache___at___00Lean_Expr_instantiateLevelParamsNoCache_spec__1(v_paramNames_158_, v_lvls_159_, v_arg_222_);
v___x_225_ = lean_ptr_addr(v_fn_221_);
v___x_226_ = lean_ptr_addr(v_f_223_);
v___x_227_ = lean_usize_dec_eq(v___x_225_, v___x_226_);
if (v___x_227_ == 0)
{
lean_object* v___x_228_; 
lean_dec_ref_known(v_e_160_, 2);
v___x_228_ = l_Lean_Expr_app___override(v_f_223_, v_a_224_);
return v___x_228_;
}
else
{
size_t v___x_229_; size_t v___x_230_; uint8_t v___x_231_; 
v___x_229_ = lean_ptr_addr(v_arg_222_);
v___x_230_ = lean_ptr_addr(v_a_224_);
v___x_231_ = lean_usize_dec_eq(v___x_229_, v___x_230_);
if (v___x_231_ == 0)
{
lean_object* v___x_232_; 
lean_dec_ref_known(v_e_160_, 2);
v___x_232_ = l_Lean_Expr_app___override(v_f_223_, v_a_224_);
return v___x_232_;
}
else
{
lean_dec_ref(v_a_224_);
lean_dec_ref(v_f_223_);
return v_e_160_;
}
}
}
case 11:
{
lean_object* v_typeName_233_; lean_object* v_idx_234_; lean_object* v_struct_235_; lean_object* v_b_236_; size_t v___x_237_; size_t v___x_238_; uint8_t v___x_239_; 
v_typeName_233_ = lean_ctor_get(v_e_160_, 0);
v_idx_234_ = lean_ctor_get(v_e_160_, 1);
v_struct_235_ = lean_ctor_get(v_e_160_, 2);
lean_inc_ref(v_struct_235_);
v_b_236_ = l_Lean_Expr_replaceNoCache___at___00Lean_Expr_instantiateLevelParamsNoCache_spec__1(v_paramNames_158_, v_lvls_159_, v_struct_235_);
v___x_237_ = lean_ptr_addr(v_struct_235_);
v___x_238_ = lean_ptr_addr(v_b_236_);
v___x_239_ = lean_usize_dec_eq(v___x_237_, v___x_238_);
if (v___x_239_ == 0)
{
lean_object* v___x_240_; 
lean_inc(v_idx_234_);
lean_inc(v_typeName_233_);
lean_dec_ref_known(v_e_160_, 3);
v___x_240_ = l_Lean_Expr_proj___override(v_typeName_233_, v_idx_234_, v_b_236_);
return v___x_240_;
}
else
{
lean_dec_ref(v_b_236_);
return v_e_160_;
}
}
default: 
{
return v_e_160_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_replaceNoCache___at___00Lean_Expr_instantiateLevelParamsNoCache_spec__1___boxed(lean_object* v_paramNames_242_, lean_object* v_lvls_243_, lean_object* v_e_244_){
_start:
{
lean_object* v_res_245_; 
v_res_245_ = l_Lean_Expr_replaceNoCache___at___00Lean_Expr_instantiateLevelParamsNoCache_spec__1(v_paramNames_242_, v_lvls_243_, v_e_244_);
lean_dec(v_lvls_243_);
lean_dec(v_paramNames_242_);
return v_res_245_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_instantiateLevelParamsNoCache(lean_object* v_e_246_, lean_object* v_paramNames_247_, lean_object* v_lvls_248_){
_start:
{
uint8_t v___x_249_; 
v___x_249_ = l_List_isEmpty___redArg(v_paramNames_247_);
if (v___x_249_ == 0)
{
uint8_t v___x_250_; 
v___x_250_ = l_List_isEmpty___redArg(v_lvls_248_);
if (v___x_250_ == 0)
{
lean_object* v___x_251_; 
v___x_251_ = l_Lean_Expr_replaceNoCache___at___00Lean_Expr_instantiateLevelParamsNoCache_spec__1(v_paramNames_247_, v_lvls_248_, v_e_246_);
return v___x_251_;
}
else
{
return v_e_246_;
}
}
else
{
return v_e_246_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_instantiateLevelParamsNoCache___boxed(lean_object* v_e_252_, lean_object* v_paramNames_253_, lean_object* v_lvls_254_){
_start:
{
lean_object* v_res_255_; 
v_res_255_ = l_Lean_Expr_instantiateLevelParamsNoCache(v_e_252_, v_paramNames_253_, v_lvls_254_);
lean_dec(v_lvls_254_);
lean_dec(v_paramNames_253_);
return v_res_255_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_getParamSubstArray(lean_object* v_ps_256_, lean_object* v_us_257_, lean_object* v_p_x27_258_, lean_object* v_i_259_){
_start:
{
lean_object* v___x_260_; uint8_t v___x_261_; 
v___x_260_ = lean_array_get_size(v_ps_256_);
v___x_261_ = lean_nat_dec_lt(v_i_259_, v___x_260_);
if (v___x_261_ == 0)
{
lean_object* v___x_262_; 
lean_dec(v_i_259_);
v___x_262_ = lean_box(0);
return v___x_262_;
}
else
{
lean_object* v___x_263_; uint8_t v___x_264_; 
v___x_263_ = lean_array_get_size(v_us_257_);
v___x_264_ = lean_nat_dec_lt(v_i_259_, v___x_263_);
if (v___x_264_ == 0)
{
lean_object* v___x_265_; 
lean_dec(v_i_259_);
v___x_265_ = lean_box(0);
return v___x_265_;
}
else
{
lean_object* v_p_266_; uint8_t v___x_267_; 
v_p_266_ = lean_array_fget_borrowed(v_ps_256_, v_i_259_);
v___x_267_ = lean_name_eq(v_p_266_, v_p_x27_258_);
if (v___x_267_ == 0)
{
lean_object* v___x_268_; lean_object* v___x_269_; 
v___x_268_ = lean_unsigned_to_nat(1u);
v___x_269_ = lean_nat_add(v_i_259_, v___x_268_);
lean_dec(v_i_259_);
v_i_259_ = v___x_269_;
goto _start;
}
else
{
lean_object* v_u_271_; lean_object* v___x_272_; 
v_u_271_ = lean_array_fget_borrowed(v_us_257_, v_i_259_);
lean_dec(v_i_259_);
lean_inc(v_u_271_);
v___x_272_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_272_, 0, v_u_271_);
return v___x_272_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_getParamSubstArray___boxed(lean_object* v_ps_273_, lean_object* v_us_274_, lean_object* v_p_x27_275_, lean_object* v_i_276_){
_start:
{
lean_object* v_res_277_; 
v_res_277_ = l___private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_getParamSubstArray(v_ps_273_, v_us_274_, v_p_x27_275_, v_i_276_);
lean_dec(v_p_x27_275_);
lean_dec_ref(v_us_274_);
lean_dec_ref(v_ps_273_);
return v_res_277_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_substParams_go___at___00__private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsCore___at___00Lean_Expr_instantiateLevelParamsArray_spec__0_spec__0_spec__1(lean_object* v_paramNames_278_, lean_object* v_lvls_279_, lean_object* v_u_280_){
_start:
{
switch(lean_obj_tag(v_u_280_))
{
case 1:
{
lean_object* v_a_281_; uint8_t v___x_282_; 
v_a_281_ = lean_ctor_get(v_u_280_, 0);
v___x_282_ = l_Lean_Level_hasParam(v_u_280_);
if (v___x_282_ == 0)
{
lean_inc_ref(v_u_280_);
return v_u_280_;
}
else
{
lean_object* v___x_283_; size_t v___x_284_; size_t v___x_285_; uint8_t v___x_286_; 
v___x_283_ = l___private_Lean_Level_0__Lean_Level_substParams_go___at___00__private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsCore___at___00Lean_Expr_instantiateLevelParamsArray_spec__0_spec__0_spec__1(v_paramNames_278_, v_lvls_279_, v_a_281_);
v___x_284_ = lean_ptr_addr(v_a_281_);
v___x_285_ = lean_ptr_addr(v___x_283_);
v___x_286_ = lean_usize_dec_eq(v___x_284_, v___x_285_);
if (v___x_286_ == 0)
{
lean_object* v___x_287_; 
v___x_287_ = l_Lean_Level_succ___override(v___x_283_);
return v___x_287_;
}
else
{
lean_dec(v___x_283_);
lean_inc_ref(v_u_280_);
return v_u_280_;
}
}
}
case 2:
{
lean_object* v_a_288_; lean_object* v_a_289_; uint8_t v___x_290_; 
v_a_288_ = lean_ctor_get(v_u_280_, 0);
v_a_289_ = lean_ctor_get(v_u_280_, 1);
v___x_290_ = l_Lean_Level_hasParam(v_u_280_);
if (v___x_290_ == 0)
{
lean_inc_ref(v_u_280_);
return v_u_280_;
}
else
{
lean_object* v___x_291_; lean_object* v___x_292_; size_t v___x_293_; size_t v___x_294_; uint8_t v___x_295_; 
v___x_291_ = l___private_Lean_Level_0__Lean_Level_substParams_go___at___00__private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsCore___at___00Lean_Expr_instantiateLevelParamsArray_spec__0_spec__0_spec__1(v_paramNames_278_, v_lvls_279_, v_a_288_);
v___x_292_ = l___private_Lean_Level_0__Lean_Level_substParams_go___at___00__private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsCore___at___00Lean_Expr_instantiateLevelParamsArray_spec__0_spec__0_spec__1(v_paramNames_278_, v_lvls_279_, v_a_289_);
v___x_293_ = lean_ptr_addr(v_a_288_);
v___x_294_ = lean_ptr_addr(v___x_291_);
v___x_295_ = lean_usize_dec_eq(v___x_293_, v___x_294_);
if (v___x_295_ == 0)
{
lean_object* v___x_296_; 
v___x_296_ = l_Lean_mkLevelMax_x27(v___x_291_, v___x_292_);
return v___x_296_;
}
else
{
size_t v___x_297_; size_t v___x_298_; uint8_t v___x_299_; 
v___x_297_ = lean_ptr_addr(v_a_289_);
v___x_298_ = lean_ptr_addr(v___x_292_);
v___x_299_ = lean_usize_dec_eq(v___x_297_, v___x_298_);
if (v___x_299_ == 0)
{
lean_object* v___x_300_; 
v___x_300_ = l_Lean_mkLevelMax_x27(v___x_291_, v___x_292_);
return v___x_300_;
}
else
{
lean_object* v___x_301_; 
v___x_301_ = l_Lean_simpLevelMax_x27(v___x_291_, v___x_292_, v_u_280_);
lean_dec(v___x_292_);
lean_dec(v___x_291_);
return v___x_301_;
}
}
}
}
case 3:
{
lean_object* v_a_302_; lean_object* v_a_303_; uint8_t v___x_304_; 
v_a_302_ = lean_ctor_get(v_u_280_, 0);
v_a_303_ = lean_ctor_get(v_u_280_, 1);
v___x_304_ = l_Lean_Level_hasParam(v_u_280_);
if (v___x_304_ == 0)
{
lean_inc_ref(v_u_280_);
return v_u_280_;
}
else
{
lean_object* v___x_305_; lean_object* v___x_306_; size_t v___x_307_; size_t v___x_308_; uint8_t v___x_309_; 
v___x_305_ = l___private_Lean_Level_0__Lean_Level_substParams_go___at___00__private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsCore___at___00Lean_Expr_instantiateLevelParamsArray_spec__0_spec__0_spec__1(v_paramNames_278_, v_lvls_279_, v_a_302_);
v___x_306_ = l___private_Lean_Level_0__Lean_Level_substParams_go___at___00__private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsCore___at___00Lean_Expr_instantiateLevelParamsArray_spec__0_spec__0_spec__1(v_paramNames_278_, v_lvls_279_, v_a_303_);
v___x_307_ = lean_ptr_addr(v_a_302_);
v___x_308_ = lean_ptr_addr(v___x_305_);
v___x_309_ = lean_usize_dec_eq(v___x_307_, v___x_308_);
if (v___x_309_ == 0)
{
lean_object* v___x_310_; 
v___x_310_ = l_Lean_mkLevelIMax_x27(v___x_305_, v___x_306_);
return v___x_310_;
}
else
{
size_t v___x_311_; size_t v___x_312_; uint8_t v___x_313_; 
v___x_311_ = lean_ptr_addr(v_a_303_);
v___x_312_ = lean_ptr_addr(v___x_306_);
v___x_313_ = lean_usize_dec_eq(v___x_311_, v___x_312_);
if (v___x_313_ == 0)
{
lean_object* v___x_314_; 
v___x_314_ = l_Lean_mkLevelIMax_x27(v___x_305_, v___x_306_);
return v___x_314_;
}
else
{
lean_object* v___x_315_; 
v___x_315_ = l_Lean_simpLevelIMax_x27(v___x_305_, v___x_306_, v_u_280_);
return v___x_315_;
}
}
}
}
case 4:
{
lean_object* v_a_316_; lean_object* v___x_317_; lean_object* v___x_318_; 
v_a_316_ = lean_ctor_get(v_u_280_, 0);
v___x_317_ = lean_unsigned_to_nat(0u);
v___x_318_ = l___private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_getParamSubstArray(v_paramNames_278_, v_lvls_279_, v_a_316_, v___x_317_);
if (!lean_is_scalar(v___x_318_))
{
lean_object* v_val_319_; 
v_val_319_ = lean_ctor_get(v___x_318_, 0);
lean_inc(v_val_319_);
lean_dec_ref_known(v___x_318_, 1);
return v_val_319_;
}
else
{
lean_inc_ref(v_u_280_);
return v_u_280_;
}
}
default: 
{
lean_inc(v_u_280_);
return v_u_280_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Level_0__Lean_Level_substParams_go___at___00__private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsCore___at___00Lean_Expr_instantiateLevelParamsArray_spec__0_spec__0_spec__1___boxed(lean_object* v_paramNames_320_, lean_object* v_lvls_321_, lean_object* v_u_322_){
_start:
{
lean_object* v_res_323_; 
v_res_323_ = l___private_Lean_Level_0__Lean_Level_substParams_go___at___00__private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsCore___at___00Lean_Expr_instantiateLevelParamsArray_spec__0_spec__0_spec__1(v_paramNames_320_, v_lvls_321_, v_u_322_);
lean_dec(v_u_322_);
lean_dec_ref(v_lvls_321_);
lean_dec_ref(v_paramNames_320_);
return v_res_323_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsCore___at___00Lean_Expr_instantiateLevelParamsArray_spec__0_spec__0_spec__2(lean_object* v_paramNames_324_, lean_object* v_lvls_325_, lean_object* v_a_326_, lean_object* v_a_327_){
_start:
{
if (!lean_is_scalar(v_a_326_))
{
lean_object* v_head_329_; lean_object* v_tail_330_; lean_object* v___x_332_; uint8_t v_isShared_333_; uint8_t v_isSharedCheck_339_; 
v_head_329_ = lean_ctor_get(v_a_326_, 0);
v_tail_330_ = lean_ctor_get(v_a_326_, 1);
v_isSharedCheck_339_ = !lean_is_exclusive(v_a_326_);
if (v_isSharedCheck_339_ == 0)
{
v___x_332_ = v_a_326_;
v_isShared_333_ = v_isSharedCheck_339_;
goto v_resetjp_331_;
}
else
{
lean_inc(v_tail_330_);
lean_inc(v_head_329_);
lean_dec(v_a_326_);
v___x_332_ = lean_box(0);
v_isShared_333_ = v_isSharedCheck_339_;
goto v_resetjp_331_;
}
v_resetjp_331_:
{
lean_object* v___x_334_; lean_object* v___x_336_; 
v___x_334_ = l___private_Lean_Level_0__Lean_Level_substParams_go___at___00__private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsCore___at___00Lean_Expr_instantiateLevelParamsArray_spec__0_spec__0_spec__1(v_paramNames_324_, v_lvls_325_, v_head_329_);
lean_dec(v_head_329_);
if (v_isShared_333_ == 0)
{
lean_ctor_set(v___x_332_, 1, v_a_327_);
lean_ctor_set(v___x_332_, 0, v___x_334_);
v___x_336_ = v___x_332_;
goto v_reusejp_335_;
}
else
{
lean_object* v_reuseFailAlloc_338_; 
v_reuseFailAlloc_338_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_338_, 0, v___x_334_);
lean_ctor_set(v_reuseFailAlloc_338_, 1, v_a_327_);
v___x_336_ = v_reuseFailAlloc_338_;
goto v_reusejp_335_;
}
v_reusejp_335_:
{
v_a_326_ = v_tail_330_;
v_a_327_ = v___x_336_;
goto _start;
}
}
}
else
{
lean_object* v___x_328_; 
v___x_328_ = l_List_reverse___redArg(v_a_327_);
return v___x_328_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsCore___at___00Lean_Expr_instantiateLevelParamsArray_spec__0_spec__0_spec__2___boxed(lean_object* v_paramNames_340_, lean_object* v_lvls_341_, lean_object* v_a_342_, lean_object* v_a_343_){
_start:
{
lean_object* v_res_344_; 
v_res_344_ = l_List_mapTR_loop___at___00__private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsCore___at___00Lean_Expr_instantiateLevelParamsArray_spec__0_spec__0_spec__2(v_paramNames_340_, v_lvls_341_, v_a_342_, v_a_343_);
lean_dec_ref(v_lvls_341_);
lean_dec_ref(v_paramNames_340_);
return v_res_344_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsCore___at___00Lean_Expr_instantiateLevelParamsArray_spec__0_spec__0(lean_object* v_paramNames_345_, lean_object* v_lvls_346_, lean_object* v_e_347_){
_start:
{
uint8_t v___x_348_; 
v___x_348_ = l_Lean_Expr_hasLevelParam(v_e_347_);
if (v___x_348_ == 0)
{
lean_object* v___x_349_; 
v___x_349_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_349_, 0, v_e_347_);
return v___x_349_;
}
else
{
switch(lean_ptr_tag(v_e_347_))
{
case 4:
{
lean_object* v_declName_350_; lean_object* v_us_351_; lean_object* v___x_352_; lean_object* v___x_353_; uint8_t v___x_354_; 
v_declName_350_ = lean_ctor_get(v_e_347_, 0);
v_us_351_ = lean_ctor_get(v_e_347_, 1);
v___x_352_ = lean_box(0);
lean_inc(v_us_351_);
v___x_353_ = l_List_mapTR_loop___at___00__private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsCore___at___00Lean_Expr_instantiateLevelParamsArray_spec__0_spec__0_spec__2(v_paramNames_345_, v_lvls_346_, v_us_351_, v___x_352_);
v___x_354_ = l_ptrEqList___redArg(v_us_351_, v___x_353_);
if (v___x_354_ == 0)
{
lean_object* v___x_355_; lean_object* v___x_356_; 
lean_inc(v_declName_350_);
lean_dec_ref_known(v_e_347_, 2);
v___x_355_ = l_Lean_Expr_const___override(v_declName_350_, v___x_353_);
v___x_356_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_356_, 0, v___x_355_);
return v___x_356_;
}
else
{
lean_object* v___x_357_; 
lean_dec(v___x_353_);
v___x_357_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_357_, 0, v_e_347_);
return v___x_357_;
}
}
case 3:
{
lean_object* v_u_358_; lean_object* v___x_359_; size_t v___x_360_; size_t v___x_361_; uint8_t v___x_362_; 
v_u_358_ = lean_ctor_get(v_e_347_, 0);
v___x_359_ = l___private_Lean_Level_0__Lean_Level_substParams_go___at___00__private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsCore___at___00Lean_Expr_instantiateLevelParamsArray_spec__0_spec__0_spec__1(v_paramNames_345_, v_lvls_346_, v_u_358_);
v___x_360_ = lean_ptr_addr(v_u_358_);
v___x_361_ = lean_ptr_addr(v___x_359_);
v___x_362_ = lean_usize_dec_eq(v___x_360_, v___x_361_);
if (v___x_362_ == 0)
{
lean_object* v___x_363_; lean_object* v___x_364_; 
lean_dec_ref_known(v_e_347_, 1);
v___x_363_ = l_Lean_Expr_sort___override(v___x_359_);
v___x_364_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_364_, 0, v___x_363_);
return v___x_364_;
}
else
{
lean_object* v___x_365_; 
lean_dec(v___x_359_);
v___x_365_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_365_, 0, v_e_347_);
return v___x_365_;
}
}
default: 
{
lean_object* v___x_366_; 
lean_dec_ref(v_e_347_);
v___x_366_ = lean_box(0);
return v___x_366_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsCore___at___00Lean_Expr_instantiateLevelParamsArray_spec__0_spec__0___boxed(lean_object* v_paramNames_367_, lean_object* v_lvls_368_, lean_object* v_e_369_){
_start:
{
lean_object* v_res_370_; 
v_res_370_ = l___private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsCore___at___00Lean_Expr_instantiateLevelParamsArray_spec__0_spec__0(v_paramNames_367_, v_lvls_368_, v_e_369_);
lean_dec_ref(v_lvls_368_);
lean_dec_ref(v_paramNames_367_);
return v_res_370_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_instantiateLevelParamsCore___at___00Lean_Expr_instantiateLevelParamsArray_spec__0(lean_object* v_paramNames_371_, lean_object* v_lvls_372_, lean_object* v_e_373_){
_start:
{
lean_object* v___x_374_; lean_object* v___x_375_; 
v___x_374_ = lean_alloc_closure((void*)(l___private_Lean_Util_InstantiateLevelParams_0__Lean_Expr_instantiateLevelParamsCore_replaceFn___at___00Lean_Expr_instantiateLevelParamsCore___at___00Lean_Expr_instantiateLevelParamsArray_spec__0_spec__0___boxed), 3, 2);
lean_closure_set(v___x_374_, 0, v_paramNames_371_);
lean_closure_set(v___x_374_, 1, v_lvls_372_);
v___x_375_ = lean_replace_expr(v___x_374_, v_e_373_);
lean_dec_ref(v___x_374_);
return v___x_375_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_instantiateLevelParamsCore___at___00Lean_Expr_instantiateLevelParamsArray_spec__0___boxed(lean_object* v_paramNames_376_, lean_object* v_lvls_377_, lean_object* v_e_378_){
_start:
{
lean_object* v_res_379_; 
v_res_379_ = l_Lean_Expr_instantiateLevelParamsCore___at___00Lean_Expr_instantiateLevelParamsArray_spec__0(v_paramNames_376_, v_lvls_377_, v_e_378_);
lean_dec_ref(v_e_378_);
return v_res_379_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_instantiateLevelParamsArray(lean_object* v_e_380_, lean_object* v_paramNames_381_, lean_object* v_lvls_382_){
_start:
{
lean_object* v___x_383_; lean_object* v___x_384_; uint8_t v___x_385_; 
v___x_383_ = lean_array_get_size(v_paramNames_381_);
v___x_384_ = lean_unsigned_to_nat(0u);
v___x_385_ = lean_nat_dec_eq(v___x_383_, v___x_384_);
if (v___x_385_ == 0)
{
lean_object* v___x_386_; uint8_t v___x_387_; 
v___x_386_ = lean_array_get_size(v_lvls_382_);
v___x_387_ = lean_nat_dec_eq(v___x_386_, v___x_384_);
if (v___x_387_ == 0)
{
lean_object* v___x_388_; 
v___x_388_ = l_Lean_Expr_instantiateLevelParamsCore___at___00Lean_Expr_instantiateLevelParamsArray_spec__0(v_paramNames_381_, v_lvls_382_, v_e_380_);
return v___x_388_;
}
else
{
lean_dec_ref(v_lvls_382_);
lean_dec_ref(v_paramNames_381_);
lean_inc_ref(v_e_380_);
return v_e_380_;
}
}
else
{
lean_dec_ref(v_lvls_382_);
lean_dec_ref(v_paramNames_381_);
lean_inc_ref(v_e_380_);
return v_e_380_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_instantiateLevelParamsArray___boxed(lean_object* v_e_389_, lean_object* v_paramNames_390_, lean_object* v_lvls_391_){
_start:
{
lean_object* v_res_392_; 
v_res_392_ = l_Lean_Expr_instantiateLevelParamsArray(v_e_389_, v_paramNames_390_, v_lvls_391_);
lean_dec_ref(v_e_389_);
return v_res_392_;
}
}
lean_object* runtime_initialize_Lean_Util_ReplaceExpr(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Util_InstantiateLevelParams(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Util_ReplaceExpr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Util_InstantiateLevelParams(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Util_ReplaceExpr(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Util_InstantiateLevelParams(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Util_ReplaceExpr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_InstantiateLevelParams(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Util_InstantiateLevelParams(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Util_InstantiateLevelParams(builtin);
}
#ifdef __cplusplus
}
#endif
