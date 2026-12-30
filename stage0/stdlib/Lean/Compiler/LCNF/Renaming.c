// Lean compiler output
// Module: Lean.Compiler.LCNF.Renaming
// Imports: public import Lean.Compiler.LCNF.CompilerM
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
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_Compiler_LCNF_LCtx_addLetDecl(uint8_t, lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Compiler_LCNF_LCtx_addFunDecl(uint8_t, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_LCtx_addParam(uint8_t, lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltImp(uint8_t, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_Param_applyRenaming_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_Param_applyRenaming_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Param_applyRenaming___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Param_applyRenaming___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Param_applyRenaming(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Param_applyRenaming___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_Param_applyRenaming_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_Param_applyRenaming_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LetDecl_applyRenaming___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_applyRenaming___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LetDecl_applyRenaming(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_applyRenaming___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_Code_applyRenaming_spec__1___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_Code_applyRenaming_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_Code_applyRenaming_spec__2(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Code_applyRenaming(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FunDecl_applyRenaming(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_applyRenaming___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_Code_applyRenaming_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_applyRenaming___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_Code_applyRenaming_spec__1(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_Code_applyRenaming_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_applyRenaming_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_applyRenaming_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_applyRenaming_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_applyRenaming_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Decl_applyRenaming___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_applyRenaming___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Decl_applyRenaming(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_applyRenaming___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_Param_applyRenaming_spec__0___redArg(lean_object* v_t_1_, lean_object* v_k_2_){
_start:
{
if (!lean_is_scalar(v_t_1_))
{
lean_object* v_k_3_; lean_object* v_v_4_; lean_object* v_l_5_; lean_object* v_r_6_; uint8_t v___x_7_; 
v_k_3_ = lean_ctor_get(v_t_1_, 1);
v_v_4_ = lean_ctor_get(v_t_1_, 2);
v_l_5_ = lean_ctor_get(v_t_1_, 3);
v_r_6_ = lean_ctor_get(v_t_1_, 4);
v___x_7_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_2_, v_k_3_);
switch(v___x_7_)
{
case 0:
{
v_t_1_ = v_l_5_;
goto _start;
}
case 1:
{
lean_object* v___x_9_; 
lean_inc(v_v_4_);
v___x_9_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_9_, 0, v_v_4_);
return v___x_9_;
}
case 2:
{
v_t_1_ = v_r_6_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_11_; 
v___x_11_ = lean_box(0);
return v___x_11_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_Param_applyRenaming_spec__0___redArg___boxed(lean_object* v_t_12_, lean_object* v_k_13_){
_start:
{
lean_object* v_res_14_; 
v_res_14_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_Param_applyRenaming_spec__0___redArg(v_t_12_, v_k_13_);
lean_dec(v_k_13_);
lean_dec(v_t_12_);
return v_res_14_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Param_applyRenaming___redArg(uint8_t v_pu_15_, lean_object* v_param_16_, lean_object* v_r_17_, lean_object* v_a_18_){
_start:
{
lean_object* v_fvarId_20_; lean_object* v_type_21_; uint8_t v_borrow_22_; lean_object* v___x_23_; 
v_fvarId_20_ = lean_ctor_get(v_param_16_, 0);
v_type_21_ = lean_ctor_get(v_param_16_, 2);
v_borrow_22_ = lean_ctor_get_uint8(v_param_16_, sizeof(void*)*3);
v___x_23_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_Param_applyRenaming_spec__0___redArg(v_r_17_, v_fvarId_20_);
if (lean_obj_tag(v___x_23_) == 1)
{
lean_object* v___x_25_; uint8_t v_isShared_26_; uint8_t v_isSharedCheck_44_; 
lean_inc_ref(v_type_21_);
lean_inc(v_fvarId_20_);
v_isSharedCheck_44_ = !lean_is_exclusive(v_param_16_);
if (v_isSharedCheck_44_ == 0)
{
lean_object* v_unused_45_; lean_object* v_unused_46_; lean_object* v_unused_47_; 
v_unused_45_ = lean_ctor_get(v_param_16_, 2);
lean_dec(v_unused_45_);
v_unused_46_ = lean_ctor_get(v_param_16_, 1);
lean_dec(v_unused_46_);
v_unused_47_ = lean_ctor_get(v_param_16_, 0);
lean_dec(v_unused_47_);
v___x_25_ = v_param_16_;
v_isShared_26_ = v_isSharedCheck_44_;
goto v_resetjp_24_;
}
else
{
lean_dec(v_param_16_);
v___x_25_ = lean_box(0);
v_isShared_26_ = v_isSharedCheck_44_;
goto v_resetjp_24_;
}
v_resetjp_24_:
{
lean_object* v_val_27_; lean_object* v_param_29_; 
v_val_27_ = lean_ctor_get(v___x_23_, 0);
lean_inc(v_val_27_);
lean_dec_ref_known(v___x_23_, 1);
if (v_isShared_26_ == 0)
{
lean_ctor_set(v___x_25_, 1, v_val_27_);
v_param_29_ = v___x_25_;
goto v_reusejp_28_;
}
else
{
lean_object* v_reuseFailAlloc_43_; 
v_reuseFailAlloc_43_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_43_, 0, v_fvarId_20_);
lean_ctor_set(v_reuseFailAlloc_43_, 1, v_val_27_);
lean_ctor_set(v_reuseFailAlloc_43_, 2, v_type_21_);
lean_ctor_set_uint8(v_reuseFailAlloc_43_, sizeof(void*)*3, v_borrow_22_);
v_param_29_ = v_reuseFailAlloc_43_;
goto v_reusejp_28_;
}
v_reusejp_28_:
{
lean_object* v___x_30_; lean_object* v_lctx_31_; lean_object* v_nextIdx_32_; lean_object* v___x_34_; uint8_t v_isShared_35_; uint8_t v_isSharedCheck_42_; 
v___x_30_ = lean_st_ref_take(v_a_18_);
v_lctx_31_ = lean_ctor_get(v___x_30_, 0);
v_nextIdx_32_ = lean_ctor_get(v___x_30_, 1);
v_isSharedCheck_42_ = !lean_is_exclusive(v___x_30_);
if (v_isSharedCheck_42_ == 0)
{
v___x_34_ = v___x_30_;
v_isShared_35_ = v_isSharedCheck_42_;
goto v_resetjp_33_;
}
else
{
lean_inc(v_nextIdx_32_);
lean_inc(v_lctx_31_);
lean_dec(v___x_30_);
v___x_34_ = lean_box(0);
v_isShared_35_ = v_isSharedCheck_42_;
goto v_resetjp_33_;
}
v_resetjp_33_:
{
lean_object* v___x_36_; lean_object* v___x_38_; 
lean_inc_ref(v_param_29_);
v___x_36_ = l_Lean_Compiler_LCNF_LCtx_addParam(v_pu_15_, v_lctx_31_, v_param_29_);
if (v_isShared_35_ == 0)
{
lean_ctor_set(v___x_34_, 0, v___x_36_);
v___x_38_ = v___x_34_;
goto v_reusejp_37_;
}
else
{
lean_object* v_reuseFailAlloc_41_; 
v_reuseFailAlloc_41_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_41_, 0, v___x_36_);
lean_ctor_set(v_reuseFailAlloc_41_, 1, v_nextIdx_32_);
v___x_38_ = v_reuseFailAlloc_41_;
goto v_reusejp_37_;
}
v_reusejp_37_:
{
lean_object* v___x_39_; uint8_t v_tag_40_; 
v___x_39_ = lean_st_ref_put(v_a_18_, v___x_38_);
v_tag_40_ = 0;
struct lean_results_1 _res = {v_param_29_, v_tag_40_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_48_; 
lean_dec(v___x_23_);
v_tag_48_ = 0;
struct lean_results_1 _res = {v_param_16_, v_tag_48_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Param_applyRenaming___redArg___boxed(lean_object* v_pu_49_, lean_object* v_param_50_, lean_object* v_r_51_, lean_object* v_a_52_, lean_object* v_a_53_){
_start:
{
uint8_t v_pu_boxed_54_; lean_object* v_res_55_; 
v_pu_boxed_54_ = lean_unbox(v_pu_49_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Param_applyRenaming___redArg(v_pu_boxed_54_, v_param_50_, v_r_51_, v_a_52_);
v_res_55_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_55_, 0, _res.v0);
}
lean_dec(v_a_52_);
lean_dec(v_r_51_);
return v_res_55_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Param_applyRenaming(uint8_t v_pu_56_, lean_object* v_param_57_, lean_object* v_r_58_, lean_object* v_a_59_, lean_object* v_a_60_, lean_object* v_a_61_, lean_object* v_a_62_){
_start:
{
return l_Lean_Compiler_LCNF_Param_applyRenaming___redArg(v_pu_56_, v_param_57_, v_r_58_, v_a_60_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Param_applyRenaming___boxed(lean_object* v_pu_66_, lean_object* v_param_67_, lean_object* v_r_68_, lean_object* v_a_69_, lean_object* v_a_70_, lean_object* v_a_71_, lean_object* v_a_72_, lean_object* v_a_73_){
_start:
{
uint8_t v_pu_boxed_74_; lean_object* v_res_75_; 
v_pu_boxed_74_ = lean_unbox(v_pu_66_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Param_applyRenaming(v_pu_boxed_74_, v_param_67_, v_r_68_, v_a_69_, v_a_70_, v_a_71_, v_a_72_);
v_res_75_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_75_, 0, _res.v0);
}
lean_dec(v_a_72_);
lean_dec_ref(v_a_71_);
lean_dec(v_a_70_);
lean_dec_ref(v_a_69_);
lean_dec(v_r_68_);
return v_res_75_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_Param_applyRenaming_spec__0(lean_object* v_00_u03b4_76_, lean_object* v_t_77_, lean_object* v_k_78_){
_start:
{
lean_object* v___x_79_; 
v___x_79_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_Param_applyRenaming_spec__0___redArg(v_t_77_, v_k_78_);
return v___x_79_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_Param_applyRenaming_spec__0___boxed(lean_object* v_00_u03b4_80_, lean_object* v_t_81_, lean_object* v_k_82_){
_start:
{
lean_object* v_res_83_; 
v_res_83_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_Param_applyRenaming_spec__0(v_00_u03b4_80_, v_t_81_, v_k_82_);
lean_dec(v_k_82_);
lean_dec(v_t_81_);
return v_res_83_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LetDecl_applyRenaming___redArg(uint8_t v_pu_84_, lean_object* v_decl_85_, lean_object* v_r_86_, lean_object* v_a_87_){
_start:
{
lean_object* v_fvarId_89_; lean_object* v_type_90_; lean_object* v_value_91_; lean_object* v___x_92_; 
v_fvarId_89_ = lean_ctor_get(v_decl_85_, 0);
v_type_90_ = lean_ctor_get(v_decl_85_, 2);
v_value_91_ = lean_ctor_get(v_decl_85_, 3);
v___x_92_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_Param_applyRenaming_spec__0___redArg(v_r_86_, v_fvarId_89_);
if (lean_obj_tag(v___x_92_) == 1)
{
lean_object* v___x_94_; uint8_t v_isShared_95_; uint8_t v_isSharedCheck_113_; 
lean_inc(v_value_91_);
lean_inc_ref(v_type_90_);
lean_inc(v_fvarId_89_);
v_isSharedCheck_113_ = !lean_is_exclusive(v_decl_85_);
if (v_isSharedCheck_113_ == 0)
{
lean_object* v_unused_114_; lean_object* v_unused_115_; lean_object* v_unused_116_; lean_object* v_unused_117_; 
v_unused_114_ = lean_ctor_get(v_decl_85_, 3);
lean_dec(v_unused_114_);
v_unused_115_ = lean_ctor_get(v_decl_85_, 2);
lean_dec(v_unused_115_);
v_unused_116_ = lean_ctor_get(v_decl_85_, 1);
lean_dec(v_unused_116_);
v_unused_117_ = lean_ctor_get(v_decl_85_, 0);
lean_dec(v_unused_117_);
v___x_94_ = v_decl_85_;
v_isShared_95_ = v_isSharedCheck_113_;
goto v_resetjp_93_;
}
else
{
lean_dec(v_decl_85_);
v___x_94_ = lean_box(0);
v_isShared_95_ = v_isSharedCheck_113_;
goto v_resetjp_93_;
}
v_resetjp_93_:
{
lean_object* v_val_96_; lean_object* v_decl_98_; 
v_val_96_ = lean_ctor_get(v___x_92_, 0);
lean_inc(v_val_96_);
lean_dec_ref_known(v___x_92_, 1);
if (v_isShared_95_ == 0)
{
lean_ctor_set(v___x_94_, 1, v_val_96_);
v_decl_98_ = v___x_94_;
goto v_reusejp_97_;
}
else
{
lean_object* v_reuseFailAlloc_112_; 
v_reuseFailAlloc_112_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_112_, 0, v_fvarId_89_);
lean_ctor_set(v_reuseFailAlloc_112_, 1, v_val_96_);
lean_ctor_set(v_reuseFailAlloc_112_, 2, v_type_90_);
lean_ctor_set(v_reuseFailAlloc_112_, 3, v_value_91_);
v_decl_98_ = v_reuseFailAlloc_112_;
goto v_reusejp_97_;
}
v_reusejp_97_:
{
lean_object* v___x_99_; lean_object* v_lctx_100_; lean_object* v_nextIdx_101_; lean_object* v___x_103_; uint8_t v_isShared_104_; uint8_t v_isSharedCheck_111_; 
v___x_99_ = lean_st_ref_take(v_a_87_);
v_lctx_100_ = lean_ctor_get(v___x_99_, 0);
v_nextIdx_101_ = lean_ctor_get(v___x_99_, 1);
v_isSharedCheck_111_ = !lean_is_exclusive(v___x_99_);
if (v_isSharedCheck_111_ == 0)
{
v___x_103_ = v___x_99_;
v_isShared_104_ = v_isSharedCheck_111_;
goto v_resetjp_102_;
}
else
{
lean_inc(v_nextIdx_101_);
lean_inc(v_lctx_100_);
lean_dec(v___x_99_);
v___x_103_ = lean_box(0);
v_isShared_104_ = v_isSharedCheck_111_;
goto v_resetjp_102_;
}
v_resetjp_102_:
{
lean_object* v___x_105_; lean_object* v___x_107_; 
lean_inc_ref(v_decl_98_);
v___x_105_ = l_Lean_Compiler_LCNF_LCtx_addLetDecl(v_pu_84_, v_lctx_100_, v_decl_98_);
if (v_isShared_104_ == 0)
{
lean_ctor_set(v___x_103_, 0, v___x_105_);
v___x_107_ = v___x_103_;
goto v_reusejp_106_;
}
else
{
lean_object* v_reuseFailAlloc_110_; 
v_reuseFailAlloc_110_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_110_, 0, v___x_105_);
lean_ctor_set(v_reuseFailAlloc_110_, 1, v_nextIdx_101_);
v___x_107_ = v_reuseFailAlloc_110_;
goto v_reusejp_106_;
}
v_reusejp_106_:
{
lean_object* v___x_108_; uint8_t v_tag_109_; 
v___x_108_ = lean_st_ref_put(v_a_87_, v___x_107_);
v_tag_109_ = 0;
struct lean_results_1 _res = {v_decl_98_, v_tag_109_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_118_; 
lean_dec(v___x_92_);
v_tag_118_ = 0;
struct lean_results_1 _res = {v_decl_85_, v_tag_118_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_applyRenaming___redArg___boxed(lean_object* v_pu_119_, lean_object* v_decl_120_, lean_object* v_r_121_, lean_object* v_a_122_, lean_object* v_a_123_){
_start:
{
uint8_t v_pu_boxed_124_; lean_object* v_res_125_; 
v_pu_boxed_124_ = lean_unbox(v_pu_119_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LetDecl_applyRenaming___redArg(v_pu_boxed_124_, v_decl_120_, v_r_121_, v_a_122_);
v_res_125_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_125_, 0, _res.v0);
}
lean_dec(v_a_122_);
lean_dec(v_r_121_);
return v_res_125_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LetDecl_applyRenaming(uint8_t v_pu_126_, lean_object* v_decl_127_, lean_object* v_r_128_, lean_object* v_a_129_, lean_object* v_a_130_, lean_object* v_a_131_, lean_object* v_a_132_){
_start:
{
return l_Lean_Compiler_LCNF_LetDecl_applyRenaming___redArg(v_pu_126_, v_decl_127_, v_r_128_, v_a_130_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_applyRenaming___boxed(lean_object* v_pu_136_, lean_object* v_decl_137_, lean_object* v_r_138_, lean_object* v_a_139_, lean_object* v_a_140_, lean_object* v_a_141_, lean_object* v_a_142_, lean_object* v_a_143_){
_start:
{
uint8_t v_pu_boxed_144_; lean_object* v_res_145_; 
v_pu_boxed_144_ = lean_unbox(v_pu_136_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LetDecl_applyRenaming(v_pu_boxed_144_, v_decl_137_, v_r_138_, v_a_139_, v_a_140_, v_a_141_, v_a_142_);
v_res_145_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_145_, 0, _res.v0);
}
lean_dec(v_a_142_);
lean_dec_ref(v_a_141_);
lean_dec(v_a_140_);
lean_dec_ref(v_a_139_);
lean_dec(v_r_138_);
return v_res_145_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_Code_applyRenaming_spec__1___redArg(uint8_t v_pu_146_, lean_object* v_r_147_, lean_object* v_i_148_, lean_object* v_as_149_, lean_object* v___y_150_){
_start:
{
lean_object* v___x_152_; uint8_t v___x_153_; 
v___x_152_ = lean_array_get_size(v_as_149_);
v___x_153_ = lean_nat_dec_lt(v_i_148_, v___x_152_);
if (v___x_153_ == 0)
{
uint8_t v_tag_154_; 
lean_dec(v_i_148_);
v_tag_154_ = 0;
struct lean_results_1 _res = {v_as_149_, v_tag_154_};
return _res;
}
else
{
lean_object* v_a_155_; lean_object* v___y_156_; uint8_t v___y_157_; 
v_a_155_ = lean_array_fget_borrowed(v_as_149_, v_i_148_);
lean_inc(v_a_155_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Param_applyRenaming___redArg(v_pu_146_, v_a_155_, v_r_147_, v___y_150_);
v___y_156_ = _res.v0;
v___y_157_ = _res.v1;
}
if (v___y_157_ == 0)
{
size_t v___x_158_; size_t v___x_159_; uint8_t v___x_160_; 
v___x_158_ = lean_ptr_addr(v_a_155_);
v___x_159_ = lean_ptr_addr(v___y_156_);
v___x_160_ = lean_usize_dec_eq(v___x_158_, v___x_159_);
if (v___x_160_ == 0)
{
lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___x_163_; 
v___x_161_ = lean_unsigned_to_nat(1u);
v___x_162_ = lean_nat_add(v_i_148_, v___x_161_);
v___x_163_ = lean_array_fset(v_as_149_, v_i_148_, v___y_156_);
lean_dec(v_i_148_);
v_i_148_ = v___x_162_;
v_as_149_ = v___x_163_;
goto _start;
}
else
{
lean_object* v___x_166_; lean_object* v___x_167_; 
lean_dec(v___y_156_);
v___x_166_ = lean_unsigned_to_nat(1u);
v___x_167_ = lean_nat_add(v_i_148_, v___x_166_);
lean_dec(v_i_148_);
v_i_148_ = v___x_167_;
goto _start;
}
}
else
{
uint8_t v_tag_170_; 
lean_dec_ref(v_as_149_);
lean_dec(v_i_148_);
v_tag_170_ = 1;
struct lean_results_1 _res = {v___y_156_, v_tag_170_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_Code_applyRenaming_spec__1___redArg___boxed(lean_object* v_pu_171_, lean_object* v_r_172_, lean_object* v_i_173_, lean_object* v_as_174_, lean_object* v___y_175_, lean_object* v___y_176_){
_start:
{
uint8_t v_pu_boxed_177_; lean_object* v_res_178_; 
v_pu_boxed_177_ = lean_unbox(v_pu_171_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_Code_applyRenaming_spec__1___redArg(v_pu_boxed_177_, v_r_172_, v_i_173_, v_as_174_, v___y_175_);
v_res_178_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_178_, 0, _res.v0);
}
lean_dec(v___y_175_);
lean_dec(v_r_172_);
return v_res_178_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_Code_applyRenaming_spec__2(uint8_t v_pu_179_, lean_object* v_r_180_, lean_object* v_i_181_, lean_object* v_as_182_, lean_object* v___y_183_, lean_object* v___y_184_, lean_object* v___y_185_, lean_object* v___y_186_){
_start:
{
lean_object* v___x_188_; uint8_t v___x_189_; 
v___x_188_ = lean_array_get_size(v_as_182_);
v___x_189_ = lean_nat_dec_lt(v_i_181_, v___x_188_);
if (v___x_189_ == 0)
{
uint8_t v_tag_190_; 
lean_dec(v_i_181_);
v_tag_190_ = 0;
struct lean_results_1 _res = {v_as_182_, v_tag_190_};
return _res;
}
else
{
lean_object* v_a_191_; lean_object* v_a_193_; 
v_a_191_ = lean_array_fget_borrowed(v_as_182_, v_i_181_);
switch(lean_obj_tag(v_a_191_))
{
case 0:
{
lean_object* v_params_206_; lean_object* v_code_207_; lean_object* v___x_208_; lean_object* v___y_209_; uint8_t v___y_210_; 
v_params_206_ = lean_ctor_get(v_a_191_, 1);
v_code_207_ = lean_ctor_get(v_a_191_, 2);
v___x_208_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_params_206_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_Code_applyRenaming_spec__1___redArg(v_pu_179_, v_r_180_, v___x_208_, v_params_206_, v___y_184_);
v___y_209_ = _res.v0;
v___y_210_ = _res.v1;
}
if (v___y_210_ == 0)
{
lean_object* v___y_211_; uint8_t v___y_212_; 
lean_inc_ref(v_code_207_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_applyRenaming(v_pu_179_, v_code_207_, v_r_180_, v___y_183_, v___y_184_, v___y_185_, v___y_186_);
v___y_211_ = _res.v0;
v___y_212_ = _res.v1;
}
if (v___y_212_ == 0)
{
lean_object* v___x_213_; 
lean_inc_ref(v_a_191_);
v___x_213_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltImp(v_pu_179_, v_a_191_, v___y_209_, v___y_211_);
v_a_193_ = v___x_213_;
goto v___jp_192_;
}
else
{
uint8_t v_tag_214_; 
lean_dec(v___y_209_);
lean_dec_ref(v_as_182_);
lean_dec(v_i_181_);
v_tag_214_ = 1;
struct lean_results_1 _res = {v___y_211_, v_tag_214_};
return _res;
}
}
else
{
uint8_t v_tag_215_; 
lean_dec_ref(v_as_182_);
lean_dec(v_i_181_);
v_tag_215_ = 1;
struct lean_results_1 _res = {v___y_209_, v_tag_215_};
return _res;
}
}
case 1:
{
lean_object* v_code_216_; lean_object* v___y_217_; uint8_t v___y_218_; 
v_code_216_ = lean_ctor_get(v_a_191_, 1);
lean_inc_ref(v_code_216_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_applyRenaming(v_pu_179_, v_code_216_, v_r_180_, v___y_183_, v___y_184_, v___y_185_, v___y_186_);
v___y_217_ = _res.v0;
v___y_218_ = _res.v1;
}
if (v___y_218_ == 0)
{
lean_object* v___x_219_; 
lean_inc_ref(v_a_191_);
v___x_219_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_191_, v___y_217_);
v_a_193_ = v___x_219_;
goto v___jp_192_;
}
else
{
uint8_t v_tag_220_; 
lean_dec_ref(v_as_182_);
lean_dec(v_i_181_);
v_tag_220_ = 1;
struct lean_results_1 _res = {v___y_217_, v_tag_220_};
return _res;
}
}
case 2:
{
lean_object* v_code_221_; lean_object* v___y_222_; uint8_t v___y_223_; 
v_code_221_ = lean_ctor_get(v_a_191_, 0);
lean_inc_ref(v_code_221_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_applyRenaming(v_pu_179_, v_code_221_, v_r_180_, v___y_183_, v___y_184_, v___y_185_, v___y_186_);
v___y_222_ = _res.v0;
v___y_223_ = _res.v1;
}
if (v___y_223_ == 0)
{
lean_object* v___x_224_; 
lean_inc_ref(v_a_191_);
v___x_224_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_191_, v___y_222_);
v_a_193_ = v___x_224_;
goto v___jp_192_;
}
else
{
uint8_t v_tag_225_; 
lean_dec_ref(v_as_182_);
lean_dec(v_i_181_);
v_tag_225_ = 1;
struct lean_results_1 _res = {v___y_222_, v_tag_225_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_192_:
{
size_t v___x_194_; size_t v___x_195_; uint8_t v___x_196_; 
v___x_194_ = lean_ptr_addr(v_a_191_);
v___x_195_ = lean_ptr_addr(v_a_193_);
v___x_196_ = lean_usize_dec_eq(v___x_194_, v___x_195_);
if (v___x_196_ == 0)
{
lean_object* v___x_197_; lean_object* v___x_198_; lean_object* v___x_199_; 
v___x_197_ = lean_unsigned_to_nat(1u);
v___x_198_ = lean_nat_add(v_i_181_, v___x_197_);
v___x_199_ = lean_array_fset(v_as_182_, v_i_181_, v_a_193_);
lean_dec(v_i_181_);
v_i_181_ = v___x_198_;
v_as_182_ = v___x_199_;
goto _start;
}
else
{
lean_object* v___x_202_; lean_object* v___x_203_; 
lean_dec_ref(v_a_193_);
v___x_202_ = lean_unsigned_to_nat(1u);
v___x_203_ = lean_nat_add(v_i_181_, v___x_202_);
lean_dec(v_i_181_);
v_i_181_ = v___x_203_;
goto _start;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Code_applyRenaming(uint8_t v_pu_226_, lean_object* v_code_227_, lean_object* v_r_228_, lean_object* v_a_229_, lean_object* v_a_230_, lean_object* v_a_231_, lean_object* v_a_232_){
_start:
{
switch(lean_ptr_tag(v_code_227_))
{
case 0:
{
lean_object* v_decl_234_; lean_object* v_k_235_; lean_object* v___y_236_; uint8_t v___y_237_; 
v_decl_234_ = lean_ctor_get(v_code_227_, 0);
v_k_235_ = lean_ctor_get(v_code_227_, 1);
lean_inc_ref(v_decl_234_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LetDecl_applyRenaming___redArg(v_pu_226_, v_decl_234_, v_r_228_, v_a_230_);
v___y_236_ = _res.v0;
v___y_237_ = _res.v1;
}
if (v___y_237_ == 0)
{
lean_object* v___y_238_; uint8_t v___y_239_; 
lean_inc_ref(v_k_235_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_applyRenaming(v_pu_226_, v_k_235_, v_r_228_, v_a_229_, v_a_230_, v_a_231_, v_a_232_);
v___y_238_ = _res.v0;
v___y_239_ = _res.v1;
}
if (v___y_239_ == 0)
{
size_t v___x_240_; size_t v___x_241_; uint8_t v___x_242_; 
v___x_240_ = lean_ptr_addr(v_k_235_);
v___x_241_ = lean_ptr_addr(v___y_238_);
v___x_242_ = lean_usize_dec_eq(v___x_240_, v___x_241_);
if (v___x_242_ == 0)
{
lean_object* v___x_244_; uint8_t v_isShared_245_; uint8_t v_isSharedCheck_250_; 
v_isSharedCheck_250_ = !lean_is_exclusive(v_code_227_);
if (v_isSharedCheck_250_ == 0)
{
lean_object* v_unused_251_; lean_object* v_unused_252_; 
v_unused_251_ = lean_ctor_get(v_code_227_, 1);
lean_dec(v_unused_251_);
v_unused_252_ = lean_ctor_get(v_code_227_, 0);
lean_dec(v_unused_252_);
v___x_244_ = v_code_227_;
v_isShared_245_ = v_isSharedCheck_250_;
goto v_resetjp_243_;
}
else
{
lean_dec(v_code_227_);
v___x_244_ = lean_box(0);
v_isShared_245_ = v_isSharedCheck_250_;
goto v_resetjp_243_;
}
v_resetjp_243_:
{
lean_object* v___x_247_; 
if (v_isShared_245_ == 0)
{
lean_ctor_set(v___x_244_, 1, v___y_238_);
lean_ctor_set(v___x_244_, 0, v___y_236_);
v___x_247_ = v___x_244_;
goto v_reusejp_246_;
}
else
{
lean_object* v_reuseFailAlloc_249_; 
v_reuseFailAlloc_249_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_249_, 0, v___y_236_);
lean_ctor_set(v_reuseFailAlloc_249_, 1, v___y_238_);
v___x_247_ = v_reuseFailAlloc_249_;
goto v_reusejp_246_;
}
v_reusejp_246_:
{
uint8_t v_tag_248_; 
v_tag_248_ = 0;
struct lean_results_1 _res = {v___x_247_, v_tag_248_};
return _res;
}
}
}
else
{
size_t v___x_253_; size_t v___x_254_; uint8_t v___x_255_; 
v___x_253_ = lean_ptr_addr(v_decl_234_);
v___x_254_ = lean_ptr_addr(v___y_236_);
v___x_255_ = lean_usize_dec_eq(v___x_253_, v___x_254_);
if (v___x_255_ == 0)
{
lean_object* v___x_257_; uint8_t v_isShared_258_; uint8_t v_isSharedCheck_263_; 
v_isSharedCheck_263_ = !lean_is_exclusive(v_code_227_);
if (v_isSharedCheck_263_ == 0)
{
lean_object* v_unused_264_; lean_object* v_unused_265_; 
v_unused_264_ = lean_ctor_get(v_code_227_, 1);
lean_dec(v_unused_264_);
v_unused_265_ = lean_ctor_get(v_code_227_, 0);
lean_dec(v_unused_265_);
v___x_257_ = v_code_227_;
v_isShared_258_ = v_isSharedCheck_263_;
goto v_resetjp_256_;
}
else
{
lean_dec(v_code_227_);
v___x_257_ = lean_box(0);
v_isShared_258_ = v_isSharedCheck_263_;
goto v_resetjp_256_;
}
v_resetjp_256_:
{
lean_object* v___x_260_; 
if (v_isShared_258_ == 0)
{
lean_ctor_set(v___x_257_, 1, v___y_238_);
lean_ctor_set(v___x_257_, 0, v___y_236_);
v___x_260_ = v___x_257_;
goto v_reusejp_259_;
}
else
{
lean_object* v_reuseFailAlloc_262_; 
v_reuseFailAlloc_262_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_262_, 0, v___y_236_);
lean_ctor_set(v_reuseFailAlloc_262_, 1, v___y_238_);
v___x_260_ = v_reuseFailAlloc_262_;
goto v_reusejp_259_;
}
v_reusejp_259_:
{
uint8_t v_tag_261_; 
v_tag_261_ = 0;
struct lean_results_1 _res = {v___x_260_, v_tag_261_};
return _res;
}
}
}
else
{
uint8_t v_tag_266_; 
lean_dec(v___y_238_);
lean_dec(v___y_236_);
v_tag_266_ = 0;
struct lean_results_1 _res = {v_code_227_, v_tag_266_};
return _res;
}
}
}
else
{
lean_dec(v___y_236_);
lean_dec_ref_known(v_code_227_, 2);
struct lean_results_1 _res = {v___y_238_, v___y_239_};
return _res;
}
}
else
{
uint8_t v_tag_267_; 
lean_dec_ref_known(v_code_227_, 2);
v_tag_267_ = 1;
struct lean_results_1 _res = {v___y_236_, v_tag_267_};
return _res;
}
}
case 1:
{
lean_object* v_decl_268_; lean_object* v_k_269_; lean_object* v___y_270_; uint8_t v___y_271_; 
v_decl_268_ = lean_ctor_get(v_code_227_, 0);
v_k_269_ = lean_ctor_get(v_code_227_, 1);
lean_inc_ref(v_decl_268_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FunDecl_applyRenaming(v_pu_226_, v_decl_268_, v_r_228_, v_a_229_, v_a_230_, v_a_231_, v_a_232_);
v___y_270_ = _res.v0;
v___y_271_ = _res.v1;
}
if (v___y_271_ == 0)
{
lean_object* v___y_272_; uint8_t v___y_273_; 
lean_inc_ref(v_k_269_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_applyRenaming(v_pu_226_, v_k_269_, v_r_228_, v_a_229_, v_a_230_, v_a_231_, v_a_232_);
v___y_272_ = _res.v0;
v___y_273_ = _res.v1;
}
if (v___y_273_ == 0)
{
size_t v___x_274_; size_t v___x_275_; uint8_t v___x_276_; 
v___x_274_ = lean_ptr_addr(v_k_269_);
v___x_275_ = lean_ptr_addr(v___y_272_);
v___x_276_ = lean_usize_dec_eq(v___x_274_, v___x_275_);
if (v___x_276_ == 0)
{
lean_object* v___x_278_; uint8_t v_isShared_279_; uint8_t v_isSharedCheck_284_; 
v_isSharedCheck_284_ = !lean_is_exclusive(v_code_227_);
if (v_isSharedCheck_284_ == 0)
{
lean_object* v_unused_285_; lean_object* v_unused_286_; 
v_unused_285_ = lean_ctor_get(v_code_227_, 1);
lean_dec(v_unused_285_);
v_unused_286_ = lean_ctor_get(v_code_227_, 0);
lean_dec(v_unused_286_);
v___x_278_ = v_code_227_;
v_isShared_279_ = v_isSharedCheck_284_;
goto v_resetjp_277_;
}
else
{
lean_dec(v_code_227_);
v___x_278_ = lean_box(0);
v_isShared_279_ = v_isSharedCheck_284_;
goto v_resetjp_277_;
}
v_resetjp_277_:
{
lean_object* v___x_281_; 
if (v_isShared_279_ == 0)
{
lean_ctor_set(v___x_278_, 1, v___y_272_);
lean_ctor_set(v___x_278_, 0, v___y_270_);
v___x_281_ = v___x_278_;
goto v_reusejp_280_;
}
else
{
lean_object* v_reuseFailAlloc_283_; 
v_reuseFailAlloc_283_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_283_, 0, v___y_270_);
lean_ctor_set(v_reuseFailAlloc_283_, 1, v___y_272_);
v___x_281_ = v_reuseFailAlloc_283_;
goto v_reusejp_280_;
}
v_reusejp_280_:
{
uint8_t v_tag_282_; 
v_tag_282_ = 0;
struct lean_results_1 _res = {v___x_281_, v_tag_282_};
return _res;
}
}
}
else
{
size_t v___x_287_; size_t v___x_288_; uint8_t v___x_289_; 
v___x_287_ = lean_ptr_addr(v_decl_268_);
v___x_288_ = lean_ptr_addr(v___y_270_);
v___x_289_ = lean_usize_dec_eq(v___x_287_, v___x_288_);
if (v___x_289_ == 0)
{
lean_object* v___x_291_; uint8_t v_isShared_292_; uint8_t v_isSharedCheck_297_; 
v_isSharedCheck_297_ = !lean_is_exclusive(v_code_227_);
if (v_isSharedCheck_297_ == 0)
{
lean_object* v_unused_298_; lean_object* v_unused_299_; 
v_unused_298_ = lean_ctor_get(v_code_227_, 1);
lean_dec(v_unused_298_);
v_unused_299_ = lean_ctor_get(v_code_227_, 0);
lean_dec(v_unused_299_);
v___x_291_ = v_code_227_;
v_isShared_292_ = v_isSharedCheck_297_;
goto v_resetjp_290_;
}
else
{
lean_dec(v_code_227_);
v___x_291_ = lean_box(0);
v_isShared_292_ = v_isSharedCheck_297_;
goto v_resetjp_290_;
}
v_resetjp_290_:
{
lean_object* v___x_294_; 
if (v_isShared_292_ == 0)
{
lean_ctor_set(v___x_291_, 1, v___y_272_);
lean_ctor_set(v___x_291_, 0, v___y_270_);
v___x_294_ = v___x_291_;
goto v_reusejp_293_;
}
else
{
lean_object* v_reuseFailAlloc_296_; 
v_reuseFailAlloc_296_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_296_, 0, v___y_270_);
lean_ctor_set(v_reuseFailAlloc_296_, 1, v___y_272_);
v___x_294_ = v_reuseFailAlloc_296_;
goto v_reusejp_293_;
}
v_reusejp_293_:
{
uint8_t v_tag_295_; 
v_tag_295_ = 0;
struct lean_results_1 _res = {v___x_294_, v_tag_295_};
return _res;
}
}
}
else
{
uint8_t v_tag_300_; 
lean_dec(v___y_272_);
lean_dec(v___y_270_);
v_tag_300_ = 0;
struct lean_results_1 _res = {v_code_227_, v_tag_300_};
return _res;
}
}
}
else
{
lean_dec(v___y_270_);
lean_dec_ref_known(v_code_227_, 2);
struct lean_results_1 _res = {v___y_272_, v___y_273_};
return _res;
}
}
else
{
uint8_t v_tag_301_; 
lean_dec_ref_known(v_code_227_, 2);
v_tag_301_ = 1;
struct lean_results_1 _res = {v___y_270_, v_tag_301_};
return _res;
}
}
case 2:
{
lean_object* v_decl_302_; lean_object* v_k_303_; lean_object* v___y_304_; uint8_t v___y_305_; 
v_decl_302_ = lean_ctor_get(v_code_227_, 0);
v_k_303_ = lean_ctor_get(v_code_227_, 1);
lean_inc_ref(v_decl_302_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FunDecl_applyRenaming(v_pu_226_, v_decl_302_, v_r_228_, v_a_229_, v_a_230_, v_a_231_, v_a_232_);
v___y_304_ = _res.v0;
v___y_305_ = _res.v1;
}
if (v___y_305_ == 0)
{
lean_object* v___y_306_; uint8_t v___y_307_; 
lean_inc_ref(v_k_303_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_applyRenaming(v_pu_226_, v_k_303_, v_r_228_, v_a_229_, v_a_230_, v_a_231_, v_a_232_);
v___y_306_ = _res.v0;
v___y_307_ = _res.v1;
}
if (v___y_307_ == 0)
{
size_t v___x_308_; size_t v___x_309_; uint8_t v___x_310_; 
v___x_308_ = lean_ptr_addr(v_k_303_);
v___x_309_ = lean_ptr_addr(v___y_306_);
v___x_310_ = lean_usize_dec_eq(v___x_308_, v___x_309_);
if (v___x_310_ == 0)
{
lean_object* v___x_312_; uint8_t v_isShared_313_; uint8_t v_isSharedCheck_318_; 
v_isSharedCheck_318_ = !lean_is_exclusive(v_code_227_);
if (v_isSharedCheck_318_ == 0)
{
lean_object* v_unused_319_; lean_object* v_unused_320_; 
v_unused_319_ = lean_ctor_get(v_code_227_, 1);
lean_dec(v_unused_319_);
v_unused_320_ = lean_ctor_get(v_code_227_, 0);
lean_dec(v_unused_320_);
v___x_312_ = v_code_227_;
v_isShared_313_ = v_isSharedCheck_318_;
goto v_resetjp_311_;
}
else
{
lean_dec(v_code_227_);
v___x_312_ = lean_box(0);
v_isShared_313_ = v_isSharedCheck_318_;
goto v_resetjp_311_;
}
v_resetjp_311_:
{
lean_object* v___x_315_; 
if (v_isShared_313_ == 0)
{
lean_ctor_set(v___x_312_, 1, v___y_306_);
lean_ctor_set(v___x_312_, 0, v___y_304_);
v___x_315_ = v___x_312_;
goto v_reusejp_314_;
}
else
{
lean_object* v_reuseFailAlloc_317_; 
v_reuseFailAlloc_317_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_317_, 0, v___y_304_);
lean_ctor_set(v_reuseFailAlloc_317_, 1, v___y_306_);
v___x_315_ = v_reuseFailAlloc_317_;
goto v_reusejp_314_;
}
v_reusejp_314_:
{
uint8_t v_tag_316_; 
v_tag_316_ = 0;
struct lean_results_1 _res = {v___x_315_, v_tag_316_};
return _res;
}
}
}
else
{
size_t v___x_321_; size_t v___x_322_; uint8_t v___x_323_; 
v___x_321_ = lean_ptr_addr(v_decl_302_);
v___x_322_ = lean_ptr_addr(v___y_304_);
v___x_323_ = lean_usize_dec_eq(v___x_321_, v___x_322_);
if (v___x_323_ == 0)
{
lean_object* v___x_325_; uint8_t v_isShared_326_; uint8_t v_isSharedCheck_331_; 
v_isSharedCheck_331_ = !lean_is_exclusive(v_code_227_);
if (v_isSharedCheck_331_ == 0)
{
lean_object* v_unused_332_; lean_object* v_unused_333_; 
v_unused_332_ = lean_ctor_get(v_code_227_, 1);
lean_dec(v_unused_332_);
v_unused_333_ = lean_ctor_get(v_code_227_, 0);
lean_dec(v_unused_333_);
v___x_325_ = v_code_227_;
v_isShared_326_ = v_isSharedCheck_331_;
goto v_resetjp_324_;
}
else
{
lean_dec(v_code_227_);
v___x_325_ = lean_box(0);
v_isShared_326_ = v_isSharedCheck_331_;
goto v_resetjp_324_;
}
v_resetjp_324_:
{
lean_object* v___x_328_; 
if (v_isShared_326_ == 0)
{
lean_ctor_set(v___x_325_, 1, v___y_306_);
lean_ctor_set(v___x_325_, 0, v___y_304_);
v___x_328_ = v___x_325_;
goto v_reusejp_327_;
}
else
{
lean_object* v_reuseFailAlloc_330_; 
v_reuseFailAlloc_330_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_330_, 0, v___y_304_);
lean_ctor_set(v_reuseFailAlloc_330_, 1, v___y_306_);
v___x_328_ = v_reuseFailAlloc_330_;
goto v_reusejp_327_;
}
v_reusejp_327_:
{
uint8_t v_tag_329_; 
v_tag_329_ = 0;
struct lean_results_1 _res = {v___x_328_, v_tag_329_};
return _res;
}
}
}
else
{
uint8_t v_tag_334_; 
lean_dec(v___y_306_);
lean_dec(v___y_304_);
v_tag_334_ = 0;
struct lean_results_1 _res = {v_code_227_, v_tag_334_};
return _res;
}
}
}
else
{
lean_dec(v___y_304_);
lean_dec_ref_known(v_code_227_, 2);
struct lean_results_1 _res = {v___y_306_, v___y_307_};
return _res;
}
}
else
{
uint8_t v_tag_335_; 
lean_dec_ref_known(v_code_227_, 2);
v_tag_335_ = 1;
struct lean_results_1 _res = {v___y_304_, v_tag_335_};
return _res;
}
}
case 4:
{
lean_object* v_cases_336_; lean_object* v_typeName_337_; lean_object* v_resultType_338_; lean_object* v_discr_339_; lean_object* v_alts_340_; lean_object* v___x_342_; uint8_t v_isShared_343_; uint8_t v_isSharedCheck_364_; 
v_cases_336_ = lean_ctor_get(v_code_227_, 0);
lean_inc_ref(v_cases_336_);
v_typeName_337_ = lean_ctor_get(v_cases_336_, 0);
v_resultType_338_ = lean_ctor_get(v_cases_336_, 1);
v_discr_339_ = lean_ctor_get(v_cases_336_, 2);
v_alts_340_ = lean_ctor_get(v_cases_336_, 3);
v_isSharedCheck_364_ = !lean_is_exclusive(v_cases_336_);
if (v_isSharedCheck_364_ == 0)
{
v___x_342_ = v_cases_336_;
v_isShared_343_ = v_isSharedCheck_364_;
goto v_resetjp_341_;
}
else
{
lean_inc(v_alts_340_);
lean_inc(v_discr_339_);
lean_inc(v_resultType_338_);
lean_inc(v_typeName_337_);
lean_dec(v_cases_336_);
v___x_342_ = lean_box(0);
v_isShared_343_ = v_isSharedCheck_364_;
goto v_resetjp_341_;
}
v_resetjp_341_:
{
lean_object* v___x_344_; lean_object* v___y_345_; uint8_t v___y_346_; 
v___x_344_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_alts_340_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_Code_applyRenaming_spec__2(v_pu_226_, v_r_228_, v___x_344_, v_alts_340_, v_a_229_, v_a_230_, v_a_231_, v_a_232_);
v___y_345_ = _res.v0;
v___y_346_ = _res.v1;
}
if (v___y_346_ == 0)
{
size_t v___x_347_; size_t v___x_348_; uint8_t v___x_349_; 
v___x_347_ = lean_ptr_addr(v_alts_340_);
lean_dec_ref(v_alts_340_);
v___x_348_ = lean_ptr_addr(v___y_345_);
v___x_349_ = lean_usize_dec_eq(v___x_347_, v___x_348_);
if (v___x_349_ == 0)
{
lean_object* v___x_351_; uint8_t v_isShared_352_; uint8_t v_isSharedCheck_360_; 
v_isSharedCheck_360_ = !lean_is_exclusive(v_code_227_);
if (v_isSharedCheck_360_ == 0)
{
lean_object* v_unused_361_; 
v_unused_361_ = lean_ctor_get(v_code_227_, 0);
lean_dec(v_unused_361_);
v___x_351_ = v_code_227_;
v_isShared_352_ = v_isSharedCheck_360_;
goto v_resetjp_350_;
}
else
{
lean_dec(v_code_227_);
v___x_351_ = lean_box(0);
v_isShared_352_ = v_isSharedCheck_360_;
goto v_resetjp_350_;
}
v_resetjp_350_:
{
lean_object* v___x_354_; 
if (v_isShared_343_ == 0)
{
lean_ctor_set(v___x_342_, 3, v___y_345_);
v___x_354_ = v___x_342_;
goto v_reusejp_353_;
}
else
{
lean_object* v_reuseFailAlloc_359_; 
v_reuseFailAlloc_359_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_359_, 0, v_typeName_337_);
lean_ctor_set(v_reuseFailAlloc_359_, 1, v_resultType_338_);
lean_ctor_set(v_reuseFailAlloc_359_, 2, v_discr_339_);
lean_ctor_set(v_reuseFailAlloc_359_, 3, v___y_345_);
v___x_354_ = v_reuseFailAlloc_359_;
goto v_reusejp_353_;
}
v_reusejp_353_:
{
lean_object* v___x_356_; 
if (v_isShared_352_ == 0)
{
lean_ctor_set(v___x_351_, 0, v___x_354_);
v___x_356_ = v___x_351_;
goto v_reusejp_355_;
}
else
{
lean_object* v_reuseFailAlloc_358_; 
v_reuseFailAlloc_358_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_358_, 0, v___x_354_);
v___x_356_ = v_reuseFailAlloc_358_;
goto v_reusejp_355_;
}
v_reusejp_355_:
{
uint8_t v_tag_357_; 
v_tag_357_ = 0;
struct lean_results_1 _res = {v___x_356_, v_tag_357_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_362_; 
lean_dec(v___y_345_);
lean_del_object(v___x_342_);
lean_dec(v_discr_339_);
lean_dec_ref(v_resultType_338_);
lean_dec(v_typeName_337_);
v_tag_362_ = 0;
struct lean_results_1 _res = {v_code_227_, v_tag_362_};
return _res;
}
}
else
{
uint8_t v_tag_363_; 
lean_del_object(v___x_342_);
lean_dec_ref(v_alts_340_);
lean_dec(v_discr_339_);
lean_dec_ref(v_resultType_338_);
lean_dec(v_typeName_337_);
lean_dec_ref_known(v_code_227_, 1);
v_tag_363_ = 1;
struct lean_results_1 _res = {v___y_345_, v_tag_363_};
return _res;
}
}
}
case 7:
{
lean_object* v_fvarId_365_; lean_object* v_i_366_; lean_object* v_y_367_; lean_object* v_k_368_; lean_object* v___y_369_; uint8_t v___y_370_; 
v_fvarId_365_ = lean_ctor_get(v_code_227_, 0);
v_i_366_ = lean_ctor_get(v_code_227_, 1);
v_y_367_ = lean_ctor_get(v_code_227_, 2);
v_k_368_ = lean_ctor_get(v_code_227_, 3);
lean_inc_ref(v_k_368_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_applyRenaming(v_pu_226_, v_k_368_, v_r_228_, v_a_229_, v_a_230_, v_a_231_, v_a_232_);
v___y_369_ = _res.v0;
v___y_370_ = _res.v1;
}
if (v___y_370_ == 0)
{
size_t v___x_371_; size_t v___x_372_; uint8_t v___x_373_; 
v___x_371_ = lean_ptr_addr(v_k_368_);
v___x_372_ = lean_ptr_addr(v___y_369_);
v___x_373_ = lean_usize_dec_eq(v___x_371_, v___x_372_);
if (v___x_373_ == 0)
{
lean_object* v___x_375_; uint8_t v_isShared_376_; uint8_t v_isSharedCheck_381_; 
lean_inc(v_y_367_);
lean_inc(v_i_366_);
lean_inc(v_fvarId_365_);
v_isSharedCheck_381_ = !lean_is_exclusive(v_code_227_);
if (v_isSharedCheck_381_ == 0)
{
lean_object* v_unused_382_; lean_object* v_unused_383_; lean_object* v_unused_384_; lean_object* v_unused_385_; 
v_unused_382_ = lean_ctor_get(v_code_227_, 3);
lean_dec(v_unused_382_);
v_unused_383_ = lean_ctor_get(v_code_227_, 2);
lean_dec(v_unused_383_);
v_unused_384_ = lean_ctor_get(v_code_227_, 1);
lean_dec(v_unused_384_);
v_unused_385_ = lean_ctor_get(v_code_227_, 0);
lean_dec(v_unused_385_);
v___x_375_ = v_code_227_;
v_isShared_376_ = v_isSharedCheck_381_;
goto v_resetjp_374_;
}
else
{
lean_dec(v_code_227_);
v___x_375_ = lean_box(0);
v_isShared_376_ = v_isSharedCheck_381_;
goto v_resetjp_374_;
}
v_resetjp_374_:
{
lean_object* v___x_378_; 
if (v_isShared_376_ == 0)
{
lean_ctor_set(v___x_375_, 3, v___y_369_);
v___x_378_ = v___x_375_;
goto v_reusejp_377_;
}
else
{
lean_object* v_reuseFailAlloc_380_; 
v_reuseFailAlloc_380_ = lean_alloc_ctor(7, 4, 0);
lean_ctor_set(v_reuseFailAlloc_380_, 0, v_fvarId_365_);
lean_ctor_set(v_reuseFailAlloc_380_, 1, v_i_366_);
lean_ctor_set(v_reuseFailAlloc_380_, 2, v_y_367_);
lean_ctor_set(v_reuseFailAlloc_380_, 3, v___y_369_);
v___x_378_ = v_reuseFailAlloc_380_;
goto v_reusejp_377_;
}
v_reusejp_377_:
{
uint8_t v_tag_379_; 
v_tag_379_ = 0;
struct lean_results_1 _res = {v___x_378_, v_tag_379_};
return _res;
}
}
}
else
{
uint8_t v_tag_386_; 
lean_dec(v___y_369_);
v_tag_386_ = 0;
struct lean_results_1 _res = {v_code_227_, v_tag_386_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_227_, 4);
struct lean_results_1 _res = {v___y_369_, v___y_370_};
return _res;
}
}
case 8:
{
lean_object* v_fvarId_387_; lean_object* v_i_388_; lean_object* v_y_389_; lean_object* v_k_390_; lean_object* v___y_391_; uint8_t v___y_392_; 
v_fvarId_387_ = lean_ctor_get(v_code_227_, 0);
v_i_388_ = lean_ctor_get(v_code_227_, 1);
v_y_389_ = lean_ctor_get(v_code_227_, 2);
v_k_390_ = lean_ctor_get(v_code_227_, 3);
lean_inc_ref(v_k_390_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_applyRenaming(v_pu_226_, v_k_390_, v_r_228_, v_a_229_, v_a_230_, v_a_231_, v_a_232_);
v___y_391_ = _res.v0;
v___y_392_ = _res.v1;
}
if (v___y_392_ == 0)
{
size_t v___x_393_; size_t v___x_394_; uint8_t v___x_395_; 
v___x_393_ = lean_ptr_addr(v_k_390_);
v___x_394_ = lean_ptr_addr(v___y_391_);
v___x_395_ = lean_usize_dec_eq(v___x_393_, v___x_394_);
if (v___x_395_ == 0)
{
lean_object* v___x_397_; uint8_t v_isShared_398_; uint8_t v_isSharedCheck_403_; 
lean_inc(v_y_389_);
lean_inc(v_i_388_);
lean_inc(v_fvarId_387_);
v_isSharedCheck_403_ = !lean_is_exclusive(v_code_227_);
if (v_isSharedCheck_403_ == 0)
{
lean_object* v_unused_404_; lean_object* v_unused_405_; lean_object* v_unused_406_; lean_object* v_unused_407_; 
v_unused_404_ = lean_ctor_get(v_code_227_, 3);
lean_dec(v_unused_404_);
v_unused_405_ = lean_ctor_get(v_code_227_, 2);
lean_dec(v_unused_405_);
v_unused_406_ = lean_ctor_get(v_code_227_, 1);
lean_dec(v_unused_406_);
v_unused_407_ = lean_ctor_get(v_code_227_, 0);
lean_dec(v_unused_407_);
v___x_397_ = v_code_227_;
v_isShared_398_ = v_isSharedCheck_403_;
goto v_resetjp_396_;
}
else
{
lean_dec(v_code_227_);
v___x_397_ = lean_box(0);
v_isShared_398_ = v_isSharedCheck_403_;
goto v_resetjp_396_;
}
v_resetjp_396_:
{
lean_object* v___x_400_; 
if (v_isShared_398_ == 0)
{
lean_ctor_set(v___x_397_, 3, v___y_391_);
v___x_400_ = v___x_397_;
goto v_reusejp_399_;
}
else
{
lean_object* v_reuseFailAlloc_402_; 
v_reuseFailAlloc_402_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_402_, 0, v_fvarId_387_);
lean_ctor_set(v_reuseFailAlloc_402_, 1, v_i_388_);
lean_ctor_set(v_reuseFailAlloc_402_, 2, v_y_389_);
lean_ctor_set(v_reuseFailAlloc_402_, 3, v___y_391_);
v___x_400_ = v_reuseFailAlloc_402_;
goto v_reusejp_399_;
}
v_reusejp_399_:
{
uint8_t v_tag_401_; 
v_tag_401_ = 0;
struct lean_results_1 _res = {v___x_400_, v_tag_401_};
return _res;
}
}
}
else
{
uint8_t v_tag_408_; 
lean_dec(v___y_391_);
v_tag_408_ = 0;
struct lean_results_1 _res = {v_code_227_, v_tag_408_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_227_, 4);
struct lean_results_1 _res = {v___y_391_, v___y_392_};
return _res;
}
}
case 9:
{
lean_object* v_fvarId_409_; lean_object* v_i_410_; lean_object* v_offset_411_; lean_object* v_y_412_; lean_object* v_ty_413_; lean_object* v_k_414_; lean_object* v___y_415_; uint8_t v___y_416_; 
v_fvarId_409_ = lean_ctor_get(v_code_227_, 0);
v_i_410_ = lean_ctor_get(v_code_227_, 1);
v_offset_411_ = lean_ctor_get(v_code_227_, 2);
v_y_412_ = lean_ctor_get(v_code_227_, 3);
v_ty_413_ = lean_ctor_get(v_code_227_, 4);
v_k_414_ = lean_ctor_get(v_code_227_, 5);
lean_inc_ref(v_k_414_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_applyRenaming(v_pu_226_, v_k_414_, v_r_228_, v_a_229_, v_a_230_, v_a_231_, v_a_232_);
v___y_415_ = _res.v0;
v___y_416_ = _res.v1;
}
if (v___y_416_ == 0)
{
size_t v___x_417_; size_t v___x_418_; uint8_t v___x_419_; 
v___x_417_ = lean_ptr_addr(v_k_414_);
v___x_418_ = lean_ptr_addr(v___y_415_);
v___x_419_ = lean_usize_dec_eq(v___x_417_, v___x_418_);
if (v___x_419_ == 0)
{
lean_object* v___x_421_; uint8_t v_isShared_422_; uint8_t v_isSharedCheck_427_; 
lean_inc_ref(v_ty_413_);
lean_inc(v_y_412_);
lean_inc(v_offset_411_);
lean_inc(v_i_410_);
lean_inc(v_fvarId_409_);
v_isSharedCheck_427_ = !lean_is_exclusive(v_code_227_);
if (v_isSharedCheck_427_ == 0)
{
lean_object* v_unused_428_; lean_object* v_unused_429_; lean_object* v_unused_430_; lean_object* v_unused_431_; lean_object* v_unused_432_; lean_object* v_unused_433_; 
v_unused_428_ = lean_ctor_get(v_code_227_, 5);
lean_dec(v_unused_428_);
v_unused_429_ = lean_ctor_get(v_code_227_, 4);
lean_dec(v_unused_429_);
v_unused_430_ = lean_ctor_get(v_code_227_, 3);
lean_dec(v_unused_430_);
v_unused_431_ = lean_ctor_get(v_code_227_, 2);
lean_dec(v_unused_431_);
v_unused_432_ = lean_ctor_get(v_code_227_, 1);
lean_dec(v_unused_432_);
v_unused_433_ = lean_ctor_get(v_code_227_, 0);
lean_dec(v_unused_433_);
v___x_421_ = v_code_227_;
v_isShared_422_ = v_isSharedCheck_427_;
goto v_resetjp_420_;
}
else
{
lean_dec(v_code_227_);
v___x_421_ = lean_box(0);
v_isShared_422_ = v_isSharedCheck_427_;
goto v_resetjp_420_;
}
v_resetjp_420_:
{
lean_object* v___x_424_; 
if (v_isShared_422_ == 0)
{
lean_ctor_set(v___x_421_, 5, v___y_415_);
v___x_424_ = v___x_421_;
goto v_reusejp_423_;
}
else
{
lean_object* v_reuseFailAlloc_426_; 
v_reuseFailAlloc_426_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_426_, 0, v_fvarId_409_);
lean_ctor_set(v_reuseFailAlloc_426_, 1, v_i_410_);
lean_ctor_set(v_reuseFailAlloc_426_, 2, v_offset_411_);
lean_ctor_set(v_reuseFailAlloc_426_, 3, v_y_412_);
lean_ctor_set(v_reuseFailAlloc_426_, 4, v_ty_413_);
lean_ctor_set(v_reuseFailAlloc_426_, 5, v___y_415_);
v___x_424_ = v_reuseFailAlloc_426_;
goto v_reusejp_423_;
}
v_reusejp_423_:
{
uint8_t v_tag_425_; 
v_tag_425_ = 0;
struct lean_results_1 _res = {v___x_424_, v_tag_425_};
return _res;
}
}
}
else
{
uint8_t v_tag_434_; 
lean_dec(v___y_415_);
v_tag_434_ = 0;
struct lean_results_1 _res = {v_code_227_, v_tag_434_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_227_, 6);
struct lean_results_1 _res = {v___y_415_, v___y_416_};
return _res;
}
}
case 10:
{
lean_object* v_fvarId_435_; lean_object* v_cidx_436_; lean_object* v_k_437_; lean_object* v___y_438_; uint8_t v___y_439_; 
v_fvarId_435_ = lean_ctor_get(v_code_227_, 0);
v_cidx_436_ = lean_ctor_get(v_code_227_, 1);
v_k_437_ = lean_ctor_get(v_code_227_, 2);
lean_inc_ref(v_k_437_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_applyRenaming(v_pu_226_, v_k_437_, v_r_228_, v_a_229_, v_a_230_, v_a_231_, v_a_232_);
v___y_438_ = _res.v0;
v___y_439_ = _res.v1;
}
if (v___y_439_ == 0)
{
size_t v___x_440_; size_t v___x_441_; uint8_t v___x_442_; 
v___x_440_ = lean_ptr_addr(v_k_437_);
v___x_441_ = lean_ptr_addr(v___y_438_);
v___x_442_ = lean_usize_dec_eq(v___x_440_, v___x_441_);
if (v___x_442_ == 0)
{
lean_object* v___x_444_; uint8_t v_isShared_445_; uint8_t v_isSharedCheck_450_; 
lean_inc(v_cidx_436_);
lean_inc(v_fvarId_435_);
v_isSharedCheck_450_ = !lean_is_exclusive(v_code_227_);
if (v_isSharedCheck_450_ == 0)
{
lean_object* v_unused_451_; lean_object* v_unused_452_; lean_object* v_unused_453_; 
v_unused_451_ = lean_ctor_get(v_code_227_, 2);
lean_dec(v_unused_451_);
v_unused_452_ = lean_ctor_get(v_code_227_, 1);
lean_dec(v_unused_452_);
v_unused_453_ = lean_ctor_get(v_code_227_, 0);
lean_dec(v_unused_453_);
v___x_444_ = v_code_227_;
v_isShared_445_ = v_isSharedCheck_450_;
goto v_resetjp_443_;
}
else
{
lean_dec(v_code_227_);
v___x_444_ = lean_box(0);
v_isShared_445_ = v_isSharedCheck_450_;
goto v_resetjp_443_;
}
v_resetjp_443_:
{
lean_object* v___x_447_; 
if (v_isShared_445_ == 0)
{
lean_ctor_set(v___x_444_, 2, v___y_438_);
v___x_447_ = v___x_444_;
goto v_reusejp_446_;
}
else
{
lean_object* v_reuseFailAlloc_449_; 
v_reuseFailAlloc_449_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_reuseFailAlloc_449_, 0, v_fvarId_435_);
lean_ctor_set(v_reuseFailAlloc_449_, 1, v_cidx_436_);
lean_ctor_set(v_reuseFailAlloc_449_, 2, v___y_438_);
v___x_447_ = v_reuseFailAlloc_449_;
goto v_reusejp_446_;
}
v_reusejp_446_:
{
uint8_t v_tag_448_; 
v_tag_448_ = 0;
struct lean_results_1 _res = {v___x_447_, v_tag_448_};
return _res;
}
}
}
else
{
uint8_t v_tag_454_; 
lean_dec(v___y_438_);
v_tag_454_ = 0;
struct lean_results_1 _res = {v_code_227_, v_tag_454_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_227_, 3);
struct lean_results_1 _res = {v___y_438_, v___y_439_};
return _res;
}
}
case 11:
{
lean_object* v_fvarId_455_; lean_object* v_n_456_; uint8_t v_check_457_; uint8_t v_persistent_458_; lean_object* v_k_459_; lean_object* v___y_460_; uint8_t v___y_461_; 
v_fvarId_455_ = lean_ctor_get(v_code_227_, 0);
v_n_456_ = lean_ctor_get(v_code_227_, 1);
v_check_457_ = lean_ctor_get_uint8(v_code_227_, sizeof(void*)*3);
v_persistent_458_ = lean_ctor_get_uint8(v_code_227_, sizeof(void*)*3 + 1);
v_k_459_ = lean_ctor_get(v_code_227_, 2);
lean_inc_ref(v_k_459_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_applyRenaming(v_pu_226_, v_k_459_, v_r_228_, v_a_229_, v_a_230_, v_a_231_, v_a_232_);
v___y_460_ = _res.v0;
v___y_461_ = _res.v1;
}
if (v___y_461_ == 0)
{
size_t v___x_462_; size_t v___x_463_; uint8_t v___x_464_; 
v___x_462_ = lean_ptr_addr(v_k_459_);
v___x_463_ = lean_ptr_addr(v___y_460_);
v___x_464_ = lean_usize_dec_eq(v___x_462_, v___x_463_);
if (v___x_464_ == 0)
{
lean_object* v___x_466_; uint8_t v_isShared_467_; uint8_t v_isSharedCheck_472_; 
lean_inc(v_n_456_);
lean_inc(v_fvarId_455_);
v_isSharedCheck_472_ = !lean_is_exclusive(v_code_227_);
if (v_isSharedCheck_472_ == 0)
{
lean_object* v_unused_473_; lean_object* v_unused_474_; lean_object* v_unused_475_; 
v_unused_473_ = lean_ctor_get(v_code_227_, 2);
lean_dec(v_unused_473_);
v_unused_474_ = lean_ctor_get(v_code_227_, 1);
lean_dec(v_unused_474_);
v_unused_475_ = lean_ctor_get(v_code_227_, 0);
lean_dec(v_unused_475_);
v___x_466_ = v_code_227_;
v_isShared_467_ = v_isSharedCheck_472_;
goto v_resetjp_465_;
}
else
{
lean_dec(v_code_227_);
v___x_466_ = lean_box(0);
v_isShared_467_ = v_isSharedCheck_472_;
goto v_resetjp_465_;
}
v_resetjp_465_:
{
lean_object* v___x_469_; 
if (v_isShared_467_ == 0)
{
lean_ctor_set(v___x_466_, 2, v___y_460_);
v___x_469_ = v___x_466_;
goto v_reusejp_468_;
}
else
{
lean_object* v_reuseFailAlloc_471_; 
v_reuseFailAlloc_471_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v_reuseFailAlloc_471_, 0, v_fvarId_455_);
lean_ctor_set(v_reuseFailAlloc_471_, 1, v_n_456_);
lean_ctor_set(v_reuseFailAlloc_471_, 2, v___y_460_);
lean_ctor_set_uint8(v_reuseFailAlloc_471_, sizeof(void*)*3, v_check_457_);
lean_ctor_set_uint8(v_reuseFailAlloc_471_, sizeof(void*)*3 + 1, v_persistent_458_);
v___x_469_ = v_reuseFailAlloc_471_;
goto v_reusejp_468_;
}
v_reusejp_468_:
{
uint8_t v_tag_470_; 
v_tag_470_ = 0;
struct lean_results_1 _res = {v___x_469_, v_tag_470_};
return _res;
}
}
}
else
{
uint8_t v_tag_476_; 
lean_dec(v___y_460_);
v_tag_476_ = 0;
struct lean_results_1 _res = {v_code_227_, v_tag_476_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_227_, 3);
struct lean_results_1 _res = {v___y_460_, v___y_461_};
return _res;
}
}
case 12:
{
lean_object* v_fvarId_477_; lean_object* v_n_478_; uint8_t v_check_479_; uint8_t v_persistent_480_; lean_object* v_objs_x3f_481_; lean_object* v_k_482_; lean_object* v___y_483_; uint8_t v___y_484_; 
v_fvarId_477_ = lean_ctor_get(v_code_227_, 0);
v_n_478_ = lean_ctor_get(v_code_227_, 1);
v_check_479_ = lean_ctor_get_uint8(v_code_227_, sizeof(void*)*4);
v_persistent_480_ = lean_ctor_get_uint8(v_code_227_, sizeof(void*)*4 + 1);
v_objs_x3f_481_ = lean_ctor_get(v_code_227_, 2);
v_k_482_ = lean_ctor_get(v_code_227_, 3);
lean_inc_ref(v_k_482_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_applyRenaming(v_pu_226_, v_k_482_, v_r_228_, v_a_229_, v_a_230_, v_a_231_, v_a_232_);
v___y_483_ = _res.v0;
v___y_484_ = _res.v1;
}
if (v___y_484_ == 0)
{
size_t v___x_485_; size_t v___x_486_; uint8_t v___x_487_; 
v___x_485_ = lean_ptr_addr(v_k_482_);
v___x_486_ = lean_ptr_addr(v___y_483_);
v___x_487_ = lean_usize_dec_eq(v___x_485_, v___x_486_);
if (v___x_487_ == 0)
{
lean_object* v___x_489_; uint8_t v_isShared_490_; uint8_t v_isSharedCheck_495_; 
lean_inc(v_objs_x3f_481_);
lean_inc(v_n_478_);
lean_inc(v_fvarId_477_);
v_isSharedCheck_495_ = !lean_is_exclusive(v_code_227_);
if (v_isSharedCheck_495_ == 0)
{
lean_object* v_unused_496_; lean_object* v_unused_497_; lean_object* v_unused_498_; lean_object* v_unused_499_; 
v_unused_496_ = lean_ctor_get(v_code_227_, 3);
lean_dec(v_unused_496_);
v_unused_497_ = lean_ctor_get(v_code_227_, 2);
lean_dec(v_unused_497_);
v_unused_498_ = lean_ctor_get(v_code_227_, 1);
lean_dec(v_unused_498_);
v_unused_499_ = lean_ctor_get(v_code_227_, 0);
lean_dec(v_unused_499_);
v___x_489_ = v_code_227_;
v_isShared_490_ = v_isSharedCheck_495_;
goto v_resetjp_488_;
}
else
{
lean_dec(v_code_227_);
v___x_489_ = lean_box(0);
v_isShared_490_ = v_isSharedCheck_495_;
goto v_resetjp_488_;
}
v_resetjp_488_:
{
lean_object* v___x_492_; 
if (v_isShared_490_ == 0)
{
lean_ctor_set(v___x_489_, 3, v___y_483_);
v___x_492_ = v___x_489_;
goto v_reusejp_491_;
}
else
{
lean_object* v_reuseFailAlloc_494_; 
v_reuseFailAlloc_494_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v_reuseFailAlloc_494_, 0, v_fvarId_477_);
lean_ctor_set(v_reuseFailAlloc_494_, 1, v_n_478_);
lean_ctor_set(v_reuseFailAlloc_494_, 2, v_objs_x3f_481_);
lean_ctor_set(v_reuseFailAlloc_494_, 3, v___y_483_);
lean_ctor_set_uint8(v_reuseFailAlloc_494_, sizeof(void*)*4, v_check_479_);
lean_ctor_set_uint8(v_reuseFailAlloc_494_, sizeof(void*)*4 + 1, v_persistent_480_);
v___x_492_ = v_reuseFailAlloc_494_;
goto v_reusejp_491_;
}
v_reusejp_491_:
{
uint8_t v_tag_493_; 
v_tag_493_ = 0;
struct lean_results_1 _res = {v___x_492_, v_tag_493_};
return _res;
}
}
}
else
{
uint8_t v_tag_500_; 
lean_dec(v___y_483_);
v_tag_500_ = 0;
struct lean_results_1 _res = {v_code_227_, v_tag_500_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_227_, 4);
struct lean_results_1 _res = {v___y_483_, v___y_484_};
return _res;
}
}
case 13:
{
lean_object* v_fvarId_501_; lean_object* v_k_502_; lean_object* v___y_503_; uint8_t v___y_504_; 
v_fvarId_501_ = lean_ctor_get(v_code_227_, 0);
v_k_502_ = lean_ctor_get(v_code_227_, 1);
lean_inc_ref(v_k_502_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_applyRenaming(v_pu_226_, v_k_502_, v_r_228_, v_a_229_, v_a_230_, v_a_231_, v_a_232_);
v___y_503_ = _res.v0;
v___y_504_ = _res.v1;
}
if (v___y_504_ == 0)
{
size_t v___x_505_; size_t v___x_506_; uint8_t v___x_507_; 
v___x_505_ = lean_ptr_addr(v_k_502_);
v___x_506_ = lean_ptr_addr(v___y_503_);
v___x_507_ = lean_usize_dec_eq(v___x_505_, v___x_506_);
if (v___x_507_ == 0)
{
lean_object* v___x_509_; uint8_t v_isShared_510_; uint8_t v_isSharedCheck_515_; 
lean_inc(v_fvarId_501_);
v_isSharedCheck_515_ = !lean_is_exclusive(v_code_227_);
if (v_isSharedCheck_515_ == 0)
{
lean_object* v_unused_516_; lean_object* v_unused_517_; 
v_unused_516_ = lean_ctor_get(v_code_227_, 1);
lean_dec(v_unused_516_);
v_unused_517_ = lean_ctor_get(v_code_227_, 0);
lean_dec(v_unused_517_);
v___x_509_ = v_code_227_;
v_isShared_510_ = v_isSharedCheck_515_;
goto v_resetjp_508_;
}
else
{
lean_dec(v_code_227_);
v___x_509_ = lean_box(0);
v_isShared_510_ = v_isSharedCheck_515_;
goto v_resetjp_508_;
}
v_resetjp_508_:
{
lean_object* v___x_512_; 
if (v_isShared_510_ == 0)
{
lean_ctor_set(v___x_509_, 1, v___y_503_);
v___x_512_ = v___x_509_;
goto v_reusejp_511_;
}
else
{
lean_object* v_reuseFailAlloc_514_; 
v_reuseFailAlloc_514_ = lean_alloc_ctor(13, 2, 0);
lean_ctor_set(v_reuseFailAlloc_514_, 0, v_fvarId_501_);
lean_ctor_set(v_reuseFailAlloc_514_, 1, v___y_503_);
v___x_512_ = v_reuseFailAlloc_514_;
goto v_reusejp_511_;
}
v_reusejp_511_:
{
uint8_t v_tag_513_; 
v_tag_513_ = 0;
struct lean_results_1 _res = {v___x_512_, v_tag_513_};
return _res;
}
}
}
else
{
uint8_t v_tag_518_; 
lean_dec(v___y_503_);
v_tag_518_ = 0;
struct lean_results_1 _res = {v_code_227_, v_tag_518_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_227_, 2);
struct lean_results_1 _res = {v___y_503_, v___y_504_};
return _res;
}
}
case 14:
{
lean_object* v_results_519_; lean_object* v_fn_520_; lean_object* v_args_521_; lean_object* v_k_522_; lean_object* v___x_524_; uint8_t v_isShared_525_; uint8_t v_isSharedCheck_536_; 
v_results_519_ = lean_ctor_get(v_code_227_, 0);
v_fn_520_ = lean_ctor_get(v_code_227_, 1);
v_args_521_ = lean_ctor_get(v_code_227_, 2);
v_k_522_ = lean_ctor_get(v_code_227_, 3);
v_isSharedCheck_536_ = !lean_is_exclusive(v_code_227_);
if (v_isSharedCheck_536_ == 0)
{
v___x_524_ = v_code_227_;
v_isShared_525_ = v_isSharedCheck_536_;
goto v_resetjp_523_;
}
else
{
lean_inc(v_k_522_);
lean_inc(v_args_521_);
lean_inc(v_fn_520_);
lean_inc(v_results_519_);
lean_dec(v_code_227_);
v___x_524_ = lean_box(0);
v_isShared_525_ = v_isSharedCheck_536_;
goto v_resetjp_523_;
}
v_resetjp_523_:
{
lean_object* v___x_526_; lean_object* v___y_527_; uint8_t v___y_528_; 
v___x_526_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_Code_applyRenaming_spec__1___redArg(v_pu_226_, v_r_228_, v___x_526_, v_results_519_, v_a_230_);
v___y_527_ = _res.v0;
v___y_528_ = _res.v1;
}
if (v___y_528_ == 0)
{
lean_object* v___y_529_; uint8_t v___y_530_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_applyRenaming(v_pu_226_, v_k_522_, v_r_228_, v_a_229_, v_a_230_, v_a_231_, v_a_232_);
v___y_529_ = _res.v0;
v___y_530_ = _res.v1;
}
if (v___y_530_ == 0)
{
lean_object* v___x_532_; 
if (v_isShared_525_ == 0)
{
lean_ctor_set(v___x_524_, 3, v___y_529_);
lean_ctor_set(v___x_524_, 0, v___y_527_);
v___x_532_ = v___x_524_;
goto v_reusejp_531_;
}
else
{
lean_object* v_reuseFailAlloc_534_; 
v_reuseFailAlloc_534_ = lean_alloc_ctor(14, 4, 0);
lean_ctor_set(v_reuseFailAlloc_534_, 0, v___y_527_);
lean_ctor_set(v_reuseFailAlloc_534_, 1, v_fn_520_);
lean_ctor_set(v_reuseFailAlloc_534_, 2, v_args_521_);
lean_ctor_set(v_reuseFailAlloc_534_, 3, v___y_529_);
v___x_532_ = v_reuseFailAlloc_534_;
goto v_reusejp_531_;
}
v_reusejp_531_:
{
uint8_t v_tag_533_; 
v_tag_533_ = 0;
struct lean_results_1 _res = {v___x_532_, v_tag_533_};
return _res;
}
}
else
{
lean_dec(v___y_527_);
lean_del_object(v___x_524_);
lean_dec_ref(v_args_521_);
lean_dec(v_fn_520_);
struct lean_results_1 _res = {v___y_529_, v___y_530_};
return _res;
}
}
else
{
uint8_t v_tag_535_; 
lean_del_object(v___x_524_);
lean_dec_ref(v_k_522_);
lean_dec_ref(v_args_521_);
lean_dec(v_fn_520_);
v_tag_535_ = 1;
struct lean_results_1 _res = {v___y_527_, v_tag_535_};
return _res;
}
}
}
default: 
{
uint8_t v_tag_537_; 
v_tag_537_ = 0;
struct lean_results_1 _res = {v_code_227_, v_tag_537_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FunDecl_applyRenaming(uint8_t v_pu_538_, lean_object* v_decl_539_, lean_object* v_r_540_, lean_object* v_a_541_, lean_object* v_a_542_, lean_object* v_a_543_, lean_object* v_a_544_){
_start:
{
lean_object* v_fvarId_546_; lean_object* v_params_547_; lean_object* v_type_548_; lean_object* v_value_549_; lean_object* v___x_550_; 
v_fvarId_546_ = lean_ctor_get(v_decl_539_, 0);
v_params_547_ = lean_ctor_get(v_decl_539_, 2);
lean_inc_ref(v_params_547_);
v_type_548_ = lean_ctor_get(v_decl_539_, 3);
lean_inc_ref(v_type_548_);
v_value_549_ = lean_ctor_get(v_decl_539_, 4);
v___x_550_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_Param_applyRenaming_spec__0___redArg(v_r_540_, v_fvarId_546_);
if (lean_obj_tag(v___x_550_) == 1)
{
lean_object* v___x_552_; uint8_t v_isShared_553_; uint8_t v_isSharedCheck_575_; 
lean_inc_ref(v_value_549_);
lean_inc(v_fvarId_546_);
v_isSharedCheck_575_ = !lean_is_exclusive(v_decl_539_);
if (v_isSharedCheck_575_ == 0)
{
lean_object* v_unused_576_; lean_object* v_unused_577_; lean_object* v_unused_578_; lean_object* v_unused_579_; lean_object* v_unused_580_; 
v_unused_576_ = lean_ctor_get(v_decl_539_, 4);
lean_dec(v_unused_576_);
v_unused_577_ = lean_ctor_get(v_decl_539_, 3);
lean_dec(v_unused_577_);
v_unused_578_ = lean_ctor_get(v_decl_539_, 2);
lean_dec(v_unused_578_);
v_unused_579_ = lean_ctor_get(v_decl_539_, 1);
lean_dec(v_unused_579_);
v_unused_580_ = lean_ctor_get(v_decl_539_, 0);
lean_dec(v_unused_580_);
v___x_552_ = v_decl_539_;
v_isShared_553_ = v_isSharedCheck_575_;
goto v_resetjp_551_;
}
else
{
lean_dec(v_decl_539_);
v___x_552_ = lean_box(0);
v_isShared_553_ = v_isSharedCheck_575_;
goto v_resetjp_551_;
}
v_resetjp_551_:
{
lean_object* v_val_554_; lean_object* v_decl_556_; 
v_val_554_ = lean_ctor_get(v___x_550_, 0);
lean_inc(v_val_554_);
lean_dec_ref_known(v___x_550_, 1);
lean_inc_ref(v_value_549_);
lean_inc_ref(v_type_548_);
lean_inc_ref(v_params_547_);
if (v_isShared_553_ == 0)
{
lean_ctor_set(v___x_552_, 1, v_val_554_);
v_decl_556_ = v___x_552_;
goto v_reusejp_555_;
}
else
{
lean_object* v_reuseFailAlloc_574_; 
v_reuseFailAlloc_574_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_574_, 0, v_fvarId_546_);
lean_ctor_set(v_reuseFailAlloc_574_, 1, v_val_554_);
lean_ctor_set(v_reuseFailAlloc_574_, 2, v_params_547_);
lean_ctor_set(v_reuseFailAlloc_574_, 3, v_type_548_);
lean_ctor_set(v_reuseFailAlloc_574_, 4, v_value_549_);
v_decl_556_ = v_reuseFailAlloc_574_;
goto v_reusejp_555_;
}
v_reusejp_555_:
{
lean_object* v___x_557_; lean_object* v_lctx_558_; lean_object* v_nextIdx_559_; lean_object* v___x_561_; uint8_t v_isShared_562_; uint8_t v_isSharedCheck_573_; 
v___x_557_ = lean_st_ref_take(v_a_542_);
v_lctx_558_ = lean_ctor_get(v___x_557_, 0);
v_nextIdx_559_ = lean_ctor_get(v___x_557_, 1);
v_isSharedCheck_573_ = !lean_is_exclusive(v___x_557_);
if (v_isSharedCheck_573_ == 0)
{
v___x_561_ = v___x_557_;
v_isShared_562_ = v_isSharedCheck_573_;
goto v_resetjp_560_;
}
else
{
lean_inc(v_nextIdx_559_);
lean_inc(v_lctx_558_);
lean_dec(v___x_557_);
v___x_561_ = lean_box(0);
v_isShared_562_ = v_isSharedCheck_573_;
goto v_resetjp_560_;
}
v_resetjp_560_:
{
lean_object* v___x_563_; lean_object* v___x_565_; 
lean_inc_ref(v_decl_556_);
v___x_563_ = l_Lean_Compiler_LCNF_LCtx_addFunDecl(v_pu_538_, v_lctx_558_, v_decl_556_);
if (v_isShared_562_ == 0)
{
lean_ctor_set(v___x_561_, 0, v___x_563_);
v___x_565_ = v___x_561_;
goto v_reusejp_564_;
}
else
{
lean_object* v_reuseFailAlloc_572_; 
v_reuseFailAlloc_572_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_572_, 0, v___x_563_);
lean_ctor_set(v_reuseFailAlloc_572_, 1, v_nextIdx_559_);
v___x_565_ = v_reuseFailAlloc_572_;
goto v_reusejp_564_;
}
v_reusejp_564_:
{
lean_object* v___x_566_; lean_object* v___y_567_; uint8_t v___y_568_; 
v___x_566_ = lean_st_ref_put(v_a_542_, v___x_565_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_applyRenaming(v_pu_538_, v_value_549_, v_r_540_, v_a_541_, v_a_542_, v_a_543_, v_a_544_);
v___y_567_ = _res.v0;
v___y_568_ = _res.v1;
}
if (v___y_568_ == 0)
{
return l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v_pu_538_, v_decl_556_, v_type_548_, v_params_547_, v___y_567_, v_a_542_);
}
else
{
uint8_t v_tag_571_; 
lean_dec_ref(v_decl_556_);
lean_dec_ref(v_type_548_);
lean_dec_ref(v_params_547_);
v_tag_571_ = 1;
struct lean_results_1 _res = {v___y_567_, v_tag_571_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v___y_581_; uint8_t v___y_582_; 
lean_dec(v___x_550_);
lean_inc_ref(v_value_549_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_applyRenaming(v_pu_538_, v_value_549_, v_r_540_, v_a_541_, v_a_542_, v_a_543_, v_a_544_);
v___y_581_ = _res.v0;
v___y_582_ = _res.v1;
}
if (v___y_582_ == 0)
{
return l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v_pu_538_, v_decl_539_, v_type_548_, v_params_547_, v___y_581_, v_a_542_);
}
else
{
uint8_t v_tag_585_; 
lean_dec_ref(v_type_548_);
lean_dec_ref(v_params_547_);
lean_dec_ref(v_decl_539_);
v_tag_585_ = 1;
struct lean_results_1 _res = {v___y_581_, v_tag_585_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_applyRenaming___boxed(lean_object* v_pu_586_, lean_object* v_decl_587_, lean_object* v_r_588_, lean_object* v_a_589_, lean_object* v_a_590_, lean_object* v_a_591_, lean_object* v_a_592_, lean_object* v_a_593_){
_start:
{
uint8_t v_pu_boxed_594_; lean_object* v_res_595_; 
v_pu_boxed_594_ = lean_unbox(v_pu_586_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FunDecl_applyRenaming(v_pu_boxed_594_, v_decl_587_, v_r_588_, v_a_589_, v_a_590_, v_a_591_, v_a_592_);
v_res_595_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_595_, 0, _res.v0);
}
lean_dec(v_a_592_);
lean_dec_ref(v_a_591_);
lean_dec(v_a_590_);
lean_dec_ref(v_a_589_);
lean_dec(v_r_588_);
return v_res_595_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_Code_applyRenaming_spec__2___boxed(lean_object* v_pu_596_, lean_object* v_r_597_, lean_object* v_i_598_, lean_object* v_as_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_, lean_object* v___y_603_, lean_object* v___y_604_){
_start:
{
uint8_t v_pu_boxed_605_; lean_object* v_res_606_; 
v_pu_boxed_605_ = lean_unbox(v_pu_596_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_Code_applyRenaming_spec__2(v_pu_boxed_605_, v_r_597_, v_i_598_, v_as_599_, v___y_600_, v___y_601_, v___y_602_, v___y_603_);
v_res_606_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_606_, 0, _res.v0);
}
lean_dec(v___y_603_);
lean_dec_ref(v___y_602_);
lean_dec(v___y_601_);
lean_dec_ref(v___y_600_);
lean_dec(v_r_597_);
return v_res_606_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_applyRenaming___boxed(lean_object* v_pu_607_, lean_object* v_code_608_, lean_object* v_r_609_, lean_object* v_a_610_, lean_object* v_a_611_, lean_object* v_a_612_, lean_object* v_a_613_, lean_object* v_a_614_){
_start:
{
uint8_t v_pu_boxed_615_; lean_object* v_res_616_; 
v_pu_boxed_615_ = lean_unbox(v_pu_607_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_applyRenaming(v_pu_boxed_615_, v_code_608_, v_r_609_, v_a_610_, v_a_611_, v_a_612_, v_a_613_);
v_res_616_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_616_, 0, _res.v0);
}
lean_dec(v_a_613_);
lean_dec_ref(v_a_612_);
lean_dec(v_a_611_);
lean_dec_ref(v_a_610_);
lean_dec(v_r_609_);
return v_res_616_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_Code_applyRenaming_spec__1(uint8_t v_pu_617_, lean_object* v_r_618_, lean_object* v_i_619_, lean_object* v_as_620_, lean_object* v___y_621_, lean_object* v___y_622_, lean_object* v___y_623_, lean_object* v___y_624_){
_start:
{
return l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_Code_applyRenaming_spec__1___redArg(v_pu_617_, v_r_618_, v_i_619_, v_as_620_, v___y_622_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_Code_applyRenaming_spec__1___boxed(lean_object* v_pu_628_, lean_object* v_r_629_, lean_object* v_i_630_, lean_object* v_as_631_, lean_object* v___y_632_, lean_object* v___y_633_, lean_object* v___y_634_, lean_object* v___y_635_, lean_object* v___y_636_){
_start:
{
uint8_t v_pu_boxed_637_; lean_object* v_res_638_; 
v_pu_boxed_637_ = lean_unbox(v_pu_628_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_Code_applyRenaming_spec__1(v_pu_boxed_637_, v_r_629_, v_i_630_, v_as_631_, v___y_632_, v___y_633_, v___y_634_, v___y_635_);
v_res_638_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_638_, 0, _res.v0);
}
lean_dec(v___y_635_);
lean_dec_ref(v___y_634_);
lean_dec(v___y_633_);
lean_dec_ref(v___y_632_);
lean_dec(v_r_629_);
return v_res_638_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_applyRenaming_spec__0___redArg(lean_object* v_f_639_, lean_object* v_v_640_, lean_object* v___y_641_, lean_object* v___y_642_, lean_object* v___y_643_, lean_object* v___y_644_){
_start:
{
if (lean_ptr_tag(v_v_640_) == 0)
{
lean_object* v_code_646_; lean_object* v___x_648_; uint8_t v_isShared_649_; uint8_t v_isSharedCheck_658_; 
v_code_646_ = lean_ctor_get(v_v_640_, 0);
v_isSharedCheck_658_ = !lean_is_exclusive(v_v_640_);
if (v_isSharedCheck_658_ == 0)
{
v___x_648_ = v_v_640_;
v_isShared_649_ = v_isSharedCheck_658_;
goto v_resetjp_647_;
}
else
{
lean_inc(v_code_646_);
lean_dec(v_v_640_);
v___x_648_ = lean_box(0);
v_isShared_649_ = v_isSharedCheck_658_;
goto v_resetjp_647_;
}
v_resetjp_647_:
{
lean_object* v___x_650_; 
lean_inc(v___y_644_);
lean_inc_ref(v___y_643_);
lean_inc(v___y_642_);
lean_inc_ref(v___y_641_);
v___x_650_ = lean_apply_6(v_f_639_, v_code_646_, v___y_641_, v___y_642_, v___y_643_, v___y_644_, lean_box(0));
if (lean_ptr_tag(v___x_650_) == 0)
{
lean_object* v_a_651_; lean_object* v___x_653_; 
v_a_651_ = lean_ctor_get(v___x_650_, 0);
lean_inc(v_a_651_);
lean_dec_ref_known(v___x_650_, 1);
if (v_isShared_649_ == 0)
{
lean_ctor_set(v___x_648_, 0, v_a_651_);
v___x_653_ = v___x_648_;
goto v_reusejp_652_;
}
else
{
lean_object* v_reuseFailAlloc_655_; 
v_reuseFailAlloc_655_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_655_, 0, v_a_651_);
v___x_653_ = v_reuseFailAlloc_655_;
goto v_reusejp_652_;
}
v_reusejp_652_:
{
uint8_t v_tag_654_; 
v_tag_654_ = 0;
struct lean_results_1 _res = {v___x_653_, v_tag_654_};
return _res;
}
}
else
{
lean_object* v_a_656_; uint8_t v_tag_657_; 
lean_del_object(v___x_648_);
v_a_656_ = lean_ctor_get(v___x_650_, 0);
lean_inc(v_a_656_);
lean_dec_ref_known(v___x_650_, 1);
v_tag_657_ = 1;
struct lean_results_1 _res = {v_a_656_, v_tag_657_};
return _res;
}
}
}
else
{
uint8_t v_tag_659_; 
lean_dec_ref(v_f_639_);
v_tag_659_ = 0;
struct lean_results_1 _res = {v_v_640_, v_tag_659_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_applyRenaming_spec__0___redArg___boxed(lean_object* v_f_660_, lean_object* v_v_661_, lean_object* v___y_662_, lean_object* v___y_663_, lean_object* v___y_664_, lean_object* v___y_665_, lean_object* v___y_666_){
_start:
{
lean_object* v_res_667_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_applyRenaming_spec__0___redArg(v_f_660_, v_v_661_, v___y_662_, v___y_663_, v___y_664_, v___y_665_);
v_res_667_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_667_, 0, _res.v0);
}
lean_dec(v___y_665_);
lean_dec_ref(v___y_664_);
lean_dec(v___y_663_);
lean_dec_ref(v___y_662_);
return v_res_667_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_applyRenaming_spec__0(uint8_t v_pu_668_, lean_object* v_f_669_, lean_object* v_v_670_, lean_object* v___y_671_, lean_object* v___y_672_, lean_object* v___y_673_, lean_object* v___y_674_){
_start:
{
return l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_applyRenaming_spec__0___redArg(v_f_669_, v_v_670_, v___y_671_, v___y_672_, v___y_673_, v___y_674_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_applyRenaming_spec__0___boxed(lean_object* v_pu_678_, lean_object* v_f_679_, lean_object* v_v_680_, lean_object* v___y_681_, lean_object* v___y_682_, lean_object* v___y_683_, lean_object* v___y_684_, lean_object* v___y_685_){
_start:
{
uint8_t v_pu_boxed_686_; lean_object* v_res_687_; 
v_pu_boxed_686_ = lean_unbox(v_pu_678_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_applyRenaming_spec__0(v_pu_boxed_686_, v_f_679_, v_v_680_, v___y_681_, v___y_682_, v___y_683_, v___y_684_);
v_res_687_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_687_, 0, _res.v0);
}
lean_dec(v___y_684_);
lean_dec_ref(v___y_683_);
lean_dec(v___y_682_);
lean_dec_ref(v___y_681_);
return v_res_687_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Decl_applyRenaming___lam__0(uint8_t v_pu_688_, lean_object* v_r_689_, lean_object* v_x_690_, lean_object* v___y_691_, lean_object* v___y_692_, lean_object* v___y_693_, lean_object* v___y_694_){
_start:
{
return l_Lean_Compiler_LCNF_Code_applyRenaming(v_pu_688_, v_x_690_, v_r_689_, v___y_691_, v___y_692_, v___y_693_, v___y_694_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_applyRenaming___lam__0___boxed(lean_object* v_pu_698_, lean_object* v_r_699_, lean_object* v_x_700_, lean_object* v___y_701_, lean_object* v___y_702_, lean_object* v___y_703_, lean_object* v___y_704_, lean_object* v___y_705_){
_start:
{
uint8_t v_pu_boxed_706_; lean_object* v_res_707_; 
v_pu_boxed_706_ = lean_unbox(v_pu_698_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_applyRenaming___lam__0(v_pu_boxed_706_, v_r_699_, v_x_700_, v___y_701_, v___y_702_, v___y_703_, v___y_704_);
v_res_707_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_707_, 0, _res.v0);
}
lean_dec(v___y_704_);
lean_dec_ref(v___y_703_);
lean_dec(v___y_702_);
lean_dec_ref(v___y_701_);
lean_dec(v_r_699_);
return v_res_707_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Decl_applyRenaming(uint8_t v_pu_708_, lean_object* v_decl_709_, lean_object* v_r_710_, lean_object* v_a_711_, lean_object* v_a_712_, lean_object* v_a_713_, lean_object* v_a_714_){
_start:
{
if (!lean_is_scalar(v_r_710_))
{
lean_object* v_toSignature_716_; lean_object* v_value_717_; uint8_t v_recursive_718_; lean_object* v_inlineAttr_x3f_719_; lean_object* v___x_721_; uint8_t v_isShared_722_; uint8_t v_isSharedCheck_748_; 
v_toSignature_716_ = lean_ctor_get(v_decl_709_, 0);
v_value_717_ = lean_ctor_get(v_decl_709_, 1);
v_recursive_718_ = lean_ctor_get_uint8(v_decl_709_, sizeof(void*)*3);
v_inlineAttr_x3f_719_ = lean_ctor_get(v_decl_709_, 2);
v_isSharedCheck_748_ = !lean_is_exclusive(v_decl_709_);
if (v_isSharedCheck_748_ == 0)
{
v___x_721_ = v_decl_709_;
v_isShared_722_ = v_isSharedCheck_748_;
goto v_resetjp_720_;
}
else
{
lean_inc(v_inlineAttr_x3f_719_);
lean_inc(v_value_717_);
lean_inc(v_toSignature_716_);
lean_dec(v_decl_709_);
v___x_721_ = lean_box(0);
v_isShared_722_ = v_isSharedCheck_748_;
goto v_resetjp_720_;
}
v_resetjp_720_:
{
lean_object* v_name_723_; lean_object* v_levelParams_724_; lean_object* v_type_725_; lean_object* v_params_726_; uint8_t v_safe_727_; lean_object* v___x_729_; uint8_t v_isShared_730_; uint8_t v_isSharedCheck_747_; 
v_name_723_ = lean_ctor_get(v_toSignature_716_, 0);
v_levelParams_724_ = lean_ctor_get(v_toSignature_716_, 1);
v_type_725_ = lean_ctor_get(v_toSignature_716_, 2);
v_params_726_ = lean_ctor_get(v_toSignature_716_, 3);
v_safe_727_ = lean_ctor_get_uint8(v_toSignature_716_, sizeof(void*)*4);
v_isSharedCheck_747_ = !lean_is_exclusive(v_toSignature_716_);
if (v_isSharedCheck_747_ == 0)
{
v___x_729_ = v_toSignature_716_;
v_isShared_730_ = v_isSharedCheck_747_;
goto v_resetjp_728_;
}
else
{
lean_inc(v_params_726_);
lean_inc(v_type_725_);
lean_inc(v_levelParams_724_);
lean_inc(v_name_723_);
lean_dec(v_toSignature_716_);
v___x_729_ = lean_box(0);
v_isShared_730_ = v_isSharedCheck_747_;
goto v_resetjp_728_;
}
v_resetjp_728_:
{
lean_object* v___x_731_; lean_object* v___f_732_; lean_object* v___x_733_; lean_object* v___y_734_; uint8_t v___y_735_; 
v___x_731_ = lean_box(v_pu_708_);
lean_inc_ref(v_r_710_);
v___f_732_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Decl_applyRenaming___lam__0___boxed), 8, 2);
lean_closure_set(v___f_732_, 0, v___x_731_);
lean_closure_set(v___f_732_, 1, v_r_710_);
v___x_733_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_Code_applyRenaming_spec__1___redArg(v_pu_708_, v_r_710_, v___x_733_, v_params_726_, v_a_712_);
v___y_734_ = _res.v0;
v___y_735_ = _res.v1;
}
lean_dec_ref_known(v_r_710_, 5);
if (v___y_735_ == 0)
{
lean_object* v___y_736_; uint8_t v___y_737_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_applyRenaming_spec__0___redArg(v___f_732_, v_value_717_, v_a_711_, v_a_712_, v_a_713_, v_a_714_);
v___y_736_ = _res.v0;
v___y_737_ = _res.v1;
}
if (v___y_737_ == 0)
{
lean_object* v___x_739_; 
if (v_isShared_730_ == 0)
{
lean_ctor_set(v___x_729_, 3, v___y_734_);
v___x_739_ = v___x_729_;
goto v_reusejp_738_;
}
else
{
lean_object* v_reuseFailAlloc_744_; 
v_reuseFailAlloc_744_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_744_, 0, v_name_723_);
lean_ctor_set(v_reuseFailAlloc_744_, 1, v_levelParams_724_);
lean_ctor_set(v_reuseFailAlloc_744_, 2, v_type_725_);
lean_ctor_set(v_reuseFailAlloc_744_, 3, v___y_734_);
lean_ctor_set_uint8(v_reuseFailAlloc_744_, sizeof(void*)*4, v_safe_727_);
v___x_739_ = v_reuseFailAlloc_744_;
goto v_reusejp_738_;
}
v_reusejp_738_:
{
lean_object* v___x_741_; 
if (v_isShared_722_ == 0)
{
lean_ctor_set(v___x_721_, 1, v___y_736_);
lean_ctor_set(v___x_721_, 0, v___x_739_);
v___x_741_ = v___x_721_;
goto v_reusejp_740_;
}
else
{
lean_object* v_reuseFailAlloc_743_; 
v_reuseFailAlloc_743_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_743_, 0, v___x_739_);
lean_ctor_set(v_reuseFailAlloc_743_, 1, v___y_736_);
lean_ctor_set(v_reuseFailAlloc_743_, 2, v_inlineAttr_x3f_719_);
lean_ctor_set_uint8(v_reuseFailAlloc_743_, sizeof(void*)*3, v_recursive_718_);
v___x_741_ = v_reuseFailAlloc_743_;
goto v_reusejp_740_;
}
v_reusejp_740_:
{
uint8_t v_tag_742_; 
v_tag_742_ = 0;
struct lean_results_1 _res = {v___x_741_, v_tag_742_};
return _res;
}
}
}
else
{
uint8_t v_tag_745_; 
lean_dec(v___y_734_);
lean_del_object(v___x_729_);
lean_dec_ref(v_type_725_);
lean_dec(v_levelParams_724_);
lean_dec(v_name_723_);
lean_del_object(v___x_721_);
lean_dec(v_inlineAttr_x3f_719_);
v_tag_745_ = 1;
struct lean_results_1 _res = {v___y_736_, v_tag_745_};
return _res;
}
}
else
{
uint8_t v_tag_746_; 
lean_dec_ref(v___f_732_);
lean_del_object(v___x_729_);
lean_dec_ref(v_type_725_);
lean_dec(v_levelParams_724_);
lean_dec(v_name_723_);
lean_del_object(v___x_721_);
lean_dec(v_inlineAttr_x3f_719_);
lean_dec_ref(v_value_717_);
v_tag_746_ = 1;
struct lean_results_1 _res = {v___y_734_, v_tag_746_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_749_; 
v_tag_749_ = 0;
struct lean_results_1 _res = {v_decl_709_, v_tag_749_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_applyRenaming___boxed(lean_object* v_pu_750_, lean_object* v_decl_751_, lean_object* v_r_752_, lean_object* v_a_753_, lean_object* v_a_754_, lean_object* v_a_755_, lean_object* v_a_756_, lean_object* v_a_757_){
_start:
{
uint8_t v_pu_boxed_758_; lean_object* v_res_759_; 
v_pu_boxed_758_ = lean_unbox(v_pu_750_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_applyRenaming(v_pu_boxed_758_, v_decl_751_, v_r_752_, v_a_753_, v_a_754_, v_a_755_, v_a_756_);
v_res_759_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_759_, 0, _res.v0);
}
lean_dec(v_a_756_);
lean_dec_ref(v_a_755_);
lean_dec(v_a_754_);
lean_dec_ref(v_a_753_);
return v_res_759_;
}
}
lean_object* runtime_initialize_Lean_Compiler_LCNF_CompilerM(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_Renaming(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_LCNF_CompilerM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_Renaming(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_LCNF_CompilerM(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_Renaming(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_LCNF_CompilerM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_Renaming(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_Renaming(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_Renaming(builtin);
}
#ifdef __cplusplus
}
#endif
