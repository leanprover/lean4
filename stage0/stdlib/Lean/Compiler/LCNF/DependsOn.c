// Lean compiler output
// Module: Lean.Compiler.LCNF.DependsOn
// Imports: public import Lean.Compiler.LCNF.Basic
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
uint8_t l_Lean_Expr_hasFVar(lean_object*);
uint32_t l_Lean_Expr_approxDepth(lean_object*);
uint8_t lean_uint32_dec_lt(uint32_t, uint32_t);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* lean_find_ext_expr(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_typeDepOn___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_typeDepOn___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_typeDepOn_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_typeDepOn_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_typeDepOn(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_typeDepOn___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_argDepOn___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_argDepOn___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_argDepOn(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_argDepOn___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_letValueDepOn_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_letValueDepOn_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_letValueDepOn(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_letValueDepOn___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_letValueDepOn_spec__0(uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_letValueDepOn_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_LetDecl_depOn(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_LetDecl_depOn___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_depOn(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_depOn_spec__0(uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_depOn_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_depOn___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_Arg_dependsOn___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_dependsOn___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_Arg_dependsOn(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_dependsOn___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_LetValue_dependsOn(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_dependsOn___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_LetDecl_dependsOn(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_dependsOn___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_FunDecl_dependsOn(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_dependsOn___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_CodeDecl_dependsOn(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CodeDecl_dependsOn___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_Code_dependsOn(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_dependsOn___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn_spec__0___redArg(lean_object* v_k_1_, lean_object* v_t_2_){
_start:
{
if (!lean_is_scalar(v_t_2_))
{
lean_object* v_k_3_; lean_object* v_l_4_; lean_object* v_r_5_; uint8_t v___x_6_; 
v_k_3_ = lean_ctor_get(v_t_2_, 1);
v_l_4_ = lean_ctor_get(v_t_2_, 3);
v_r_5_ = lean_ctor_get(v_t_2_, 4);
v___x_6_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_1_, v_k_3_);
switch(v___x_6_)
{
case 0:
{
v_t_2_ = v_l_4_;
goto _start;
}
case 1:
{
uint8_t v___x_8_; 
v___x_8_ = 1;
return v___x_8_;
}
case 2:
{
v_t_2_ = v_r_5_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_10_; 
v___x_10_ = 0;
return v___x_10_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn_spec__0___redArg___boxed(lean_object* v_k_11_, lean_object* v_t_12_){
_start:
{
uint8_t v_res_13_; lean_object* v_r_14_; 
v_res_13_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn_spec__0___redArg(v_k_11_, v_t_12_);
lean_dec(v_t_12_);
lean_dec(v_k_11_);
v_r_14_ = lean_box(v_res_13_);
return v_r_14_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn(lean_object* v_fvarId_15_, lean_object* v_a_16_){
_start:
{
uint8_t v___x_17_; 
v___x_17_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn_spec__0___redArg(v_fvarId_15_, v_a_16_);
return v___x_17_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn___boxed(lean_object* v_fvarId_18_, lean_object* v_a_19_){
_start:
{
uint8_t v_res_20_; lean_object* v_r_21_; 
v_res_20_ = l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn(v_fvarId_18_, v_a_19_);
lean_dec(v_a_19_);
lean_dec(v_fvarId_18_);
v_r_21_ = lean_box(v_res_20_);
return v_r_21_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn_spec__0(lean_object* v_00_u03b2_22_, lean_object* v_k_23_, lean_object* v_t_24_){
_start:
{
uint8_t v___x_25_; 
v___x_25_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn_spec__0___redArg(v_k_23_, v_t_24_);
return v___x_25_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn_spec__0___boxed(lean_object* v_00_u03b2_26_, lean_object* v_k_27_, lean_object* v_t_28_){
_start:
{
uint8_t v_res_29_; lean_object* v_r_30_; 
v_res_29_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn_spec__0(v_00_u03b2_26_, v_k_27_, v_t_28_);
lean_dec(v_t_28_);
lean_dec(v_k_27_);
v_r_30_ = lean_box(v_res_29_);
return v_r_30_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_typeDepOn___lam__0(lean_object* v_a_31_, lean_object* v_e_32_){
_start:
{
uint8_t v___x_33_; 
v___x_33_ = l_Lean_Expr_hasFVar(v_e_32_);
if (v___x_33_ == 0)
{
uint8_t v___x_34_; 
v___x_34_ = 2;
return v___x_34_;
}
else
{
if (lean_ptr_tag(v_e_32_) == 1)
{
lean_object* v_fvarId_35_; uint8_t v___x_36_; 
v_fvarId_35_ = lean_ctor_get(v_e_32_, 0);
v___x_36_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn_spec__0___redArg(v_fvarId_35_, v_a_31_);
if (v___x_36_ == 0)
{
uint8_t v___x_37_; 
v___x_37_ = 1;
return v___x_37_;
}
else
{
uint8_t v___x_38_; 
v___x_38_ = 0;
return v___x_38_;
}
}
else
{
uint8_t v___x_39_; 
v___x_39_ = 1;
return v___x_39_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_typeDepOn___lam__0___boxed(lean_object* v_a_40_, lean_object* v_e_41_){
_start:
{
uint8_t v_res_42_; lean_object* v_r_43_; 
v_res_42_ = l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_typeDepOn___lam__0(v_a_40_, v_e_41_);
lean_dec_ref(v_e_41_);
lean_dec(v_a_40_);
v_r_43_ = lean_box(v_res_42_);
return v_r_43_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_typeDepOn_spec__0(lean_object* v_a_44_, lean_object* v_e_45_){
_start:
{
uint8_t v___x_46_; lean_object* v_d_48_; lean_object* v_b_49_; 
v___x_46_ = l_Lean_Expr_hasFVar(v_e_45_);
if (v___x_46_ == 0)
{
return v___x_46_;
}
else
{
switch(lean_ptr_tag(v_e_45_))
{
case 7:
{
lean_object* v_binderType_52_; lean_object* v_body_53_; 
v_binderType_52_ = lean_ctor_get(v_e_45_, 1);
v_body_53_ = lean_ctor_get(v_e_45_, 2);
v_d_48_ = v_binderType_52_;
v_b_49_ = v_body_53_;
goto v___jp_47_;
}
case 6:
{
lean_object* v_binderType_54_; lean_object* v_body_55_; 
v_binderType_54_ = lean_ctor_get(v_e_45_, 1);
v_body_55_ = lean_ctor_get(v_e_45_, 2);
v_d_48_ = v_binderType_54_;
v_b_49_ = v_body_55_;
goto v___jp_47_;
}
case 10:
{
lean_object* v_expr_56_; 
v_expr_56_ = lean_ctor_get(v_e_45_, 1);
v_e_45_ = v_expr_56_;
goto _start;
}
case 11:
{
lean_object* v_struct_58_; 
v_struct_58_ = lean_ctor_get(v_e_45_, 2);
v_e_45_ = v_struct_58_;
goto _start;
}
case 8:
{
lean_object* v_type_60_; lean_object* v_value_61_; lean_object* v_body_62_; uint8_t v___x_63_; 
v_type_60_ = lean_ctor_get(v_e_45_, 1);
v_value_61_ = lean_ctor_get(v_e_45_, 2);
v_body_62_ = lean_ctor_get(v_e_45_, 3);
v___x_63_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_typeDepOn_spec__0(v_a_44_, v_type_60_);
if (v___x_63_ == 0)
{
uint8_t v___x_64_; 
v___x_64_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_typeDepOn_spec__0(v_a_44_, v_value_61_);
if (v___x_64_ == 0)
{
v_e_45_ = v_body_62_;
goto _start;
}
else
{
return v___x_46_;
}
}
else
{
return v___x_46_;
}
}
case 5:
{
lean_object* v_fn_66_; lean_object* v_arg_67_; uint8_t v___x_68_; 
v_fn_66_ = lean_ctor_get(v_e_45_, 0);
v_arg_67_ = lean_ctor_get(v_e_45_, 1);
v___x_68_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_typeDepOn_spec__0(v_a_44_, v_fn_66_);
if (v___x_68_ == 0)
{
v_e_45_ = v_arg_67_;
goto _start;
}
else
{
return v___x_46_;
}
}
default: 
{
if (lean_ptr_tag(v_e_45_) == 1)
{
lean_object* v_fvarId_70_; uint8_t v___x_71_; 
v_fvarId_70_ = lean_ctor_get(v_e_45_, 0);
v___x_71_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn_spec__0___redArg(v_fvarId_70_, v_a_44_);
return v___x_71_;
}
else
{
uint8_t v___x_72_; 
v___x_72_ = 0;
return v___x_72_;
}
}
}
}
v___jp_47_:
{
uint8_t v___x_50_; 
v___x_50_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_typeDepOn_spec__0(v_a_44_, v_d_48_);
if (v___x_50_ == 0)
{
v_e_45_ = v_b_49_;
goto _start;
}
else
{
return v___x_46_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_typeDepOn_spec__0___boxed(lean_object* v_a_73_, lean_object* v_e_74_){
_start:
{
uint8_t v_res_75_; lean_object* v_r_76_; 
v_res_75_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_typeDepOn_spec__0(v_a_73_, v_e_74_);
lean_dec_ref(v_e_74_);
lean_dec(v_a_73_);
v_r_76_ = lean_box(v_res_75_);
return v_r_76_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_typeDepOn(lean_object* v_e_77_, lean_object* v_a_78_){
_start:
{
uint8_t v___x_79_; 
v___x_79_ = l_Lean_Expr_hasFVar(v_e_77_);
if (v___x_79_ == 0)
{
return v___x_79_;
}
else
{
uint32_t v___x_80_; uint32_t v___x_81_; uint8_t v___x_82_; 
v___x_80_ = l_Lean_Expr_approxDepth(v_e_77_);
v___x_81_ = 6;
v___x_82_ = lean_uint32_dec_lt(v___x_80_, v___x_81_);
if (v___x_82_ == 0)
{
lean_object* v___f_83_; lean_object* v___x_84_; 
lean_inc(v_a_78_);
v___f_83_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_typeDepOn___lam__0___boxed), 2, 1);
lean_closure_set(v___f_83_, 0, v_a_78_);
v___x_84_ = lean_find_ext_expr(v___f_83_, v_e_77_);
lean_dec_ref(v___f_83_);
if (!lean_is_scalar(v___x_84_))
{
lean_dec_ref_known(v___x_84_, 1);
return v___x_79_;
}
else
{
return v___x_82_;
}
}
else
{
uint8_t v___x_85_; 
v___x_85_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_typeDepOn_spec__0(v_a_78_, v_e_77_);
return v___x_85_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_typeDepOn___boxed(lean_object* v_e_86_, lean_object* v_a_87_){
_start:
{
uint8_t v_res_88_; lean_object* v_r_89_; 
v_res_88_ = l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_typeDepOn(v_e_86_, v_a_87_);
lean_dec(v_a_87_);
lean_dec_ref(v_e_86_);
v_r_89_ = lean_box(v_res_88_);
return v_r_89_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_argDepOn___redArg(lean_object* v_a_90_, lean_object* v_a_91_){
_start:
{
switch(lean_obj_tag(v_a_90_))
{
case 0:
{
uint8_t v___x_92_; 
v___x_92_ = 0;
return v___x_92_;
}
case 1:
{
lean_object* v_fvarId_93_; uint8_t v___x_94_; 
v_fvarId_93_ = lean_ctor_get(v_a_90_, 0);
v___x_94_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn_spec__0___redArg(v_fvarId_93_, v_a_91_);
return v___x_94_;
}
case 2:
{
lean_object* v_expr_95_; uint8_t v___x_96_; 
v_expr_95_ = lean_ctor_get(v_a_90_, 0);
v___x_96_ = l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_typeDepOn(v_expr_95_, v_a_91_);
return v___x_96_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_argDepOn___redArg___boxed(lean_object* v_a_97_, lean_object* v_a_98_){
_start:
{
uint8_t v_res_99_; lean_object* v_r_100_; 
v_res_99_ = l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_argDepOn___redArg(v_a_97_, v_a_98_);
lean_dec(v_a_98_);
lean_dec(v_a_97_);
v_r_100_ = lean_box(v_res_99_);
return v_r_100_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_argDepOn(uint8_t v_pu_101_, lean_object* v_a_102_, lean_object* v_a_103_){
_start:
{
uint8_t v___x_104_; 
v___x_104_ = l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_argDepOn___redArg(v_a_102_, v_a_103_);
return v___x_104_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_argDepOn___boxed(lean_object* v_pu_105_, lean_object* v_a_106_, lean_object* v_a_107_){
_start:
{
uint8_t v_pu_boxed_108_; uint8_t v_res_109_; lean_object* v_r_110_; 
v_pu_boxed_108_ = lean_unbox(v_pu_105_);
v_res_109_ = l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_argDepOn(v_pu_boxed_108_, v_a_106_, v_a_107_);
lean_dec(v_a_107_);
lean_dec(v_a_106_);
v_r_110_ = lean_box(v_res_109_);
return v_r_110_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_letValueDepOn_spec__0___redArg(lean_object* v_as_111_, size_t v_i_112_, size_t v_stop_113_, lean_object* v___y_114_){
_start:
{
uint8_t v___x_115_; 
v___x_115_ = lean_usize_dec_eq(v_i_112_, v_stop_113_);
if (v___x_115_ == 0)
{
lean_object* v___x_116_; uint8_t v___x_117_; 
v___x_116_ = lean_array_uget_borrowed(v_as_111_, v_i_112_);
v___x_117_ = l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_argDepOn___redArg(v___x_116_, v___y_114_);
if (v___x_117_ == 0)
{
size_t v___x_118_; size_t v___x_119_; 
v___x_118_ = ((size_t)1ULL);
v___x_119_ = lean_usize_add(v_i_112_, v___x_118_);
v_i_112_ = v___x_119_;
goto _start;
}
else
{
return v___x_117_;
}
}
else
{
uint8_t v___x_121_; 
v___x_121_ = 0;
return v___x_121_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_letValueDepOn_spec__0___redArg___boxed(lean_object* v_as_122_, lean_object* v_i_123_, lean_object* v_stop_124_, lean_object* v___y_125_){
_start:
{
size_t v_i_boxed_126_; size_t v_stop_boxed_127_; uint8_t v_res_128_; lean_object* v_r_129_; 
v_i_boxed_126_ = lean_unbox_usize(v_i_123_);
lean_dec(v_i_123_);
v_stop_boxed_127_ = lean_unbox_usize(v_stop_124_);
lean_dec(v_stop_124_);
v_res_128_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_letValueDepOn_spec__0___redArg(v_as_122_, v_i_boxed_126_, v_stop_boxed_127_, v___y_125_);
lean_dec(v___y_125_);
lean_dec_ref(v_as_122_);
v_r_129_ = lean_box(v_res_128_);
return v_r_129_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_letValueDepOn(uint8_t v_pu_130_, lean_object* v_e_131_, lean_object* v_a_132_){
_start:
{
lean_object* v_args_134_; lean_object* v___y_135_; 
switch(lean_obj_tag(v_e_131_))
{
case 2:
{
lean_object* v_struct_142_; uint8_t v___x_143_; 
v_struct_142_ = lean_ctor_get(v_e_131_, 2);
v___x_143_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn_spec__0___redArg(v_struct_142_, v_a_132_);
return v___x_143_;
}
case 3:
{
lean_object* v_args_144_; lean_object* v___x_145_; lean_object* v___x_146_; uint8_t v___x_147_; 
v_args_144_ = lean_ctor_get(v_e_131_, 2);
v___x_145_ = lean_unsigned_to_nat(0u);
v___x_146_ = lean_array_get_size(v_args_144_);
v___x_147_ = lean_nat_dec_lt(v___x_145_, v___x_146_);
if (v___x_147_ == 0)
{
return v___x_147_;
}
else
{
if (v___x_147_ == 0)
{
return v___x_147_;
}
else
{
size_t v___x_148_; size_t v___x_149_; uint8_t v___x_150_; 
v___x_148_ = ((size_t)0ULL);
v___x_149_ = lean_usize_of_nat(v___x_146_);
v___x_150_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_letValueDepOn_spec__0___redArg(v_args_144_, v___x_148_, v___x_149_, v_a_132_);
return v___x_150_;
}
}
}
case 4:
{
lean_object* v_fvarId_151_; lean_object* v_args_152_; uint8_t v___x_153_; 
v_fvarId_151_ = lean_ctor_get(v_e_131_, 0);
v_args_152_ = lean_ctor_get(v_e_131_, 1);
v___x_153_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn_spec__0___redArg(v_fvarId_151_, v_a_132_);
if (v___x_153_ == 0)
{
lean_object* v___x_154_; lean_object* v___x_155_; uint8_t v___x_156_; 
v___x_154_ = lean_unsigned_to_nat(0u);
v___x_155_ = lean_array_get_size(v_args_152_);
v___x_156_ = lean_nat_dec_lt(v___x_154_, v___x_155_);
if (v___x_156_ == 0)
{
return v___x_156_;
}
else
{
if (v___x_156_ == 0)
{
return v___x_156_;
}
else
{
size_t v___x_157_; size_t v___x_158_; uint8_t v___x_159_; 
v___x_157_ = ((size_t)0ULL);
v___x_158_ = lean_usize_of_nat(v___x_155_);
v___x_159_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_letValueDepOn_spec__0___redArg(v_args_152_, v___x_157_, v___x_158_, v_a_132_);
return v___x_159_;
}
}
}
else
{
return v___x_153_;
}
}
case 5:
{
lean_object* v_args_160_; lean_object* v___x_161_; lean_object* v___x_162_; uint8_t v___x_163_; 
v_args_160_ = lean_ctor_get(v_e_131_, 1);
v___x_161_ = lean_unsigned_to_nat(0u);
v___x_162_ = lean_array_get_size(v_args_160_);
v___x_163_ = lean_nat_dec_lt(v___x_161_, v___x_162_);
if (v___x_163_ == 0)
{
return v___x_163_;
}
else
{
if (v___x_163_ == 0)
{
return v___x_163_;
}
else
{
size_t v___x_164_; size_t v___x_165_; uint8_t v___x_166_; 
v___x_164_ = ((size_t)0ULL);
v___x_165_ = lean_usize_of_nat(v___x_162_);
v___x_166_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_letValueDepOn_spec__0___redArg(v_args_160_, v___x_164_, v___x_165_, v_a_132_);
return v___x_166_;
}
}
}
case 6:
{
lean_object* v_var_167_; uint8_t v___x_168_; 
v_var_167_ = lean_ctor_get(v_e_131_, 1);
v___x_168_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn_spec__0___redArg(v_var_167_, v_a_132_);
return v___x_168_;
}
case 7:
{
lean_object* v_var_169_; uint8_t v___x_170_; 
v_var_169_ = lean_ctor_get(v_e_131_, 1);
v___x_170_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn_spec__0___redArg(v_var_169_, v_a_132_);
return v___x_170_;
}
case 8:
{
lean_object* v_var_171_; uint8_t v___x_172_; 
v_var_171_ = lean_ctor_get(v_e_131_, 2);
v___x_172_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn_spec__0___redArg(v_var_171_, v_a_132_);
return v___x_172_;
}
case 9:
{
lean_object* v_args_173_; 
v_args_173_ = lean_ctor_get(v_e_131_, 1);
v_args_134_ = v_args_173_;
v___y_135_ = v_a_132_;
goto v___jp_133_;
}
case 10:
{
lean_object* v_args_174_; 
v_args_174_ = lean_ctor_get(v_e_131_, 1);
v_args_134_ = v_args_174_;
v___y_135_ = v_a_132_;
goto v___jp_133_;
}
case 11:
{
lean_object* v_var_175_; uint8_t v___x_176_; 
v_var_175_ = lean_ctor_get(v_e_131_, 1);
v___x_176_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn_spec__0___redArg(v_var_175_, v_a_132_);
return v___x_176_;
}
case 12:
{
lean_object* v_var_177_; lean_object* v_args_178_; uint8_t v___x_179_; 
v_var_177_ = lean_ctor_get(v_e_131_, 0);
v_args_178_ = lean_ctor_get(v_e_131_, 2);
v___x_179_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn_spec__0___redArg(v_var_177_, v_a_132_);
if (v___x_179_ == 0)
{
lean_object* v___x_180_; lean_object* v___x_181_; uint8_t v___x_182_; 
v___x_180_ = lean_unsigned_to_nat(0u);
v___x_181_ = lean_array_get_size(v_args_178_);
v___x_182_ = lean_nat_dec_lt(v___x_180_, v___x_181_);
if (v___x_182_ == 0)
{
return v___x_182_;
}
else
{
if (v___x_182_ == 0)
{
return v___x_182_;
}
else
{
size_t v___x_183_; size_t v___x_184_; uint8_t v___x_185_; 
v___x_183_ = ((size_t)0ULL);
v___x_184_ = lean_usize_of_nat(v___x_181_);
v___x_185_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_letValueDepOn_spec__0___redArg(v_args_178_, v___x_183_, v___x_184_, v_a_132_);
return v___x_185_;
}
}
}
else
{
return v___x_179_;
}
}
case 13:
{
lean_object* v_fvarId_186_; uint8_t v___x_187_; 
v_fvarId_186_ = lean_ctor_get(v_e_131_, 1);
v___x_187_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn_spec__0___redArg(v_fvarId_186_, v_a_132_);
return v___x_187_;
}
case 14:
{
lean_object* v_fvarId_188_; uint8_t v___x_189_; 
v_fvarId_188_ = lean_ctor_get(v_e_131_, 0);
v___x_189_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn_spec__0___redArg(v_fvarId_188_, v_a_132_);
return v___x_189_;
}
case 15:
{
lean_object* v_fvarId_190_; uint8_t v___x_191_; 
v_fvarId_190_ = lean_ctor_get(v_e_131_, 0);
v___x_191_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn_spec__0___redArg(v_fvarId_190_, v_a_132_);
return v___x_191_;
}
default: 
{
uint8_t v___x_192_; 
v___x_192_ = 0;
return v___x_192_;
}
}
v___jp_133_:
{
lean_object* v___x_136_; lean_object* v___x_137_; uint8_t v___x_138_; 
v___x_136_ = lean_unsigned_to_nat(0u);
v___x_137_ = lean_array_get_size(v_args_134_);
v___x_138_ = lean_nat_dec_lt(v___x_136_, v___x_137_);
if (v___x_138_ == 0)
{
return v___x_138_;
}
else
{
if (v___x_138_ == 0)
{
return v___x_138_;
}
else
{
size_t v___x_139_; size_t v___x_140_; uint8_t v___x_141_; 
v___x_139_ = ((size_t)0ULL);
v___x_140_ = lean_usize_of_nat(v___x_137_);
v___x_141_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_letValueDepOn_spec__0___redArg(v_args_134_, v___x_139_, v___x_140_, v___y_135_);
return v___x_141_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_letValueDepOn___boxed(lean_object* v_pu_193_, lean_object* v_e_194_, lean_object* v_a_195_){
_start:
{
uint8_t v_pu_boxed_196_; uint8_t v_res_197_; lean_object* v_r_198_; 
v_pu_boxed_196_ = lean_unbox(v_pu_193_);
v_res_197_ = l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_letValueDepOn(v_pu_boxed_196_, v_e_194_, v_a_195_);
lean_dec(v_a_195_);
lean_dec(v_e_194_);
v_r_198_ = lean_box(v_res_197_);
return v_r_198_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_letValueDepOn_spec__0(uint8_t v_pu_199_, lean_object* v_as_200_, size_t v_i_201_, size_t v_stop_202_, lean_object* v___y_203_){
_start:
{
uint8_t v___x_204_; 
v___x_204_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_letValueDepOn_spec__0___redArg(v_as_200_, v_i_201_, v_stop_202_, v___y_203_);
return v___x_204_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_letValueDepOn_spec__0___boxed(lean_object* v_pu_205_, lean_object* v_as_206_, lean_object* v_i_207_, lean_object* v_stop_208_, lean_object* v___y_209_){
_start:
{
uint8_t v_pu_boxed_210_; size_t v_i_boxed_211_; size_t v_stop_boxed_212_; uint8_t v_res_213_; lean_object* v_r_214_; 
v_pu_boxed_210_ = lean_unbox(v_pu_205_);
v_i_boxed_211_ = lean_unbox_usize(v_i_207_);
lean_dec(v_i_207_);
v_stop_boxed_212_ = lean_unbox_usize(v_stop_208_);
lean_dec(v_stop_208_);
v_res_213_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_letValueDepOn_spec__0(v_pu_boxed_210_, v_as_206_, v_i_boxed_211_, v_stop_boxed_212_, v___y_209_);
lean_dec(v___y_209_);
lean_dec_ref(v_as_206_);
v_r_214_ = lean_box(v_res_213_);
return v_r_214_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_LetDecl_depOn(uint8_t v_pu_215_, lean_object* v_decl_216_, lean_object* v_a_217_){
_start:
{
lean_object* v_type_218_; lean_object* v_value_219_; uint8_t v___x_220_; 
v_type_218_ = lean_ctor_get(v_decl_216_, 2);
v_value_219_ = lean_ctor_get(v_decl_216_, 3);
v___x_220_ = l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_typeDepOn(v_type_218_, v_a_217_);
if (v___x_220_ == 0)
{
uint8_t v___x_221_; 
v___x_221_ = l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_letValueDepOn(v_pu_215_, v_value_219_, v_a_217_);
return v___x_221_;
}
else
{
return v___x_220_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_LetDecl_depOn___boxed(lean_object* v_pu_222_, lean_object* v_decl_223_, lean_object* v_a_224_){
_start:
{
uint8_t v_pu_boxed_225_; uint8_t v_res_226_; lean_object* v_r_227_; 
v_pu_boxed_225_ = lean_unbox(v_pu_222_);
v_res_226_ = l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_LetDecl_depOn(v_pu_boxed_225_, v_decl_223_, v_a_224_);
lean_dec(v_a_224_);
lean_dec_ref(v_decl_223_);
v_r_227_ = lean_box(v_res_226_);
return v_r_227_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_depOn(uint8_t v_pu_228_, lean_object* v_c_229_, lean_object* v_a_230_){
_start:
{
switch(lean_ptr_tag(v_c_229_))
{
case 0:
{
lean_object* v_decl_231_; lean_object* v_k_232_; uint8_t v___x_233_; 
v_decl_231_ = lean_ctor_get(v_c_229_, 0);
v_k_232_ = lean_ctor_get(v_c_229_, 1);
v___x_233_ = l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_LetDecl_depOn(v_pu_228_, v_decl_231_, v_a_230_);
if (v___x_233_ == 0)
{
v_c_229_ = v_k_232_;
goto _start;
}
else
{
return v___x_233_;
}
}
case 3:
{
lean_object* v_fvarId_235_; lean_object* v_args_236_; uint8_t v___x_237_; 
v_fvarId_235_ = lean_ctor_get(v_c_229_, 0);
v_args_236_ = lean_ctor_get(v_c_229_, 1);
v___x_237_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn_spec__0___redArg(v_fvarId_235_, v_a_230_);
if (v___x_237_ == 0)
{
lean_object* v___x_238_; lean_object* v___x_239_; uint8_t v___x_240_; 
v___x_238_ = lean_unsigned_to_nat(0u);
v___x_239_ = lean_array_get_size(v_args_236_);
v___x_240_ = lean_nat_dec_lt(v___x_238_, v___x_239_);
if (v___x_240_ == 0)
{
return v___x_240_;
}
else
{
if (v___x_240_ == 0)
{
return v___x_240_;
}
else
{
size_t v___x_241_; size_t v___x_242_; uint8_t v___x_243_; 
v___x_241_ = ((size_t)0ULL);
v___x_242_ = lean_usize_of_nat(v___x_239_);
v___x_243_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_letValueDepOn_spec__0___redArg(v_args_236_, v___x_241_, v___x_242_, v_a_230_);
return v___x_243_;
}
}
}
else
{
return v___x_237_;
}
}
case 4:
{
lean_object* v_cases_244_; lean_object* v_resultType_245_; lean_object* v_discr_246_; lean_object* v_alts_247_; uint8_t v___x_248_; 
v_cases_244_ = lean_ctor_get(v_c_229_, 0);
v_resultType_245_ = lean_ctor_get(v_cases_244_, 1);
v_discr_246_ = lean_ctor_get(v_cases_244_, 2);
v_alts_247_ = lean_ctor_get(v_cases_244_, 3);
v___x_248_ = l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_typeDepOn(v_resultType_245_, v_a_230_);
if (v___x_248_ == 0)
{
uint8_t v___x_249_; 
v___x_249_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn_spec__0___redArg(v_discr_246_, v_a_230_);
if (v___x_249_ == 0)
{
lean_object* v___x_250_; lean_object* v___x_251_; uint8_t v___x_252_; 
v___x_250_ = lean_unsigned_to_nat(0u);
v___x_251_ = lean_array_get_size(v_alts_247_);
v___x_252_ = lean_nat_dec_lt(v___x_250_, v___x_251_);
if (v___x_252_ == 0)
{
return v___x_252_;
}
else
{
if (v___x_252_ == 0)
{
return v___x_252_;
}
else
{
size_t v___x_253_; size_t v___x_254_; uint8_t v___x_255_; 
v___x_253_ = ((size_t)0ULL);
v___x_254_ = lean_usize_of_nat(v___x_251_);
v___x_255_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_depOn_spec__0(v_pu_228_, v_alts_247_, v___x_253_, v___x_254_, v_a_230_);
return v___x_255_;
}
}
}
else
{
return v___x_249_;
}
}
else
{
return v___x_248_;
}
}
case 5:
{
lean_object* v_fvarId_256_; uint8_t v___x_257_; 
v_fvarId_256_ = lean_ctor_get(v_c_229_, 0);
v___x_257_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn_spec__0___redArg(v_fvarId_256_, v_a_230_);
return v___x_257_;
}
case 6:
{
uint8_t v___x_258_; 
v___x_258_ = 0;
return v___x_258_;
}
case 7:
{
lean_object* v_fvarId_259_; lean_object* v_y_260_; lean_object* v_k_261_; uint8_t v___x_262_; 
v_fvarId_259_ = lean_ctor_get(v_c_229_, 0);
v_y_260_ = lean_ctor_get(v_c_229_, 2);
v_k_261_ = lean_ctor_get(v_c_229_, 3);
v___x_262_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn_spec__0___redArg(v_fvarId_259_, v_a_230_);
if (v___x_262_ == 0)
{
uint8_t v___x_263_; 
v___x_263_ = l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_argDepOn___redArg(v_y_260_, v_a_230_);
if (v___x_263_ == 0)
{
v_c_229_ = v_k_261_;
goto _start;
}
else
{
return v___x_263_;
}
}
else
{
return v___x_262_;
}
}
case 8:
{
lean_object* v_fvarId_265_; lean_object* v_y_266_; lean_object* v_k_267_; uint8_t v___x_268_; 
v_fvarId_265_ = lean_ctor_get(v_c_229_, 0);
v_y_266_ = lean_ctor_get(v_c_229_, 2);
v_k_267_ = lean_ctor_get(v_c_229_, 3);
v___x_268_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn_spec__0___redArg(v_fvarId_265_, v_a_230_);
if (v___x_268_ == 0)
{
uint8_t v___x_269_; 
v___x_269_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn_spec__0___redArg(v_y_266_, v_a_230_);
if (v___x_269_ == 0)
{
v_c_229_ = v_k_267_;
goto _start;
}
else
{
return v___x_269_;
}
}
else
{
return v___x_268_;
}
}
case 9:
{
lean_object* v_fvarId_271_; lean_object* v_y_272_; lean_object* v_k_273_; uint8_t v___x_274_; 
v_fvarId_271_ = lean_ctor_get(v_c_229_, 0);
v_y_272_ = lean_ctor_get(v_c_229_, 3);
v_k_273_ = lean_ctor_get(v_c_229_, 5);
v___x_274_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn_spec__0___redArg(v_fvarId_271_, v_a_230_);
if (v___x_274_ == 0)
{
uint8_t v___x_275_; 
v___x_275_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn_spec__0___redArg(v_y_272_, v_a_230_);
if (v___x_275_ == 0)
{
v_c_229_ = v_k_273_;
goto _start;
}
else
{
return v___x_275_;
}
}
else
{
return v___x_274_;
}
}
case 10:
{
lean_object* v_fvarId_277_; lean_object* v_k_278_; uint8_t v___x_279_; 
v_fvarId_277_ = lean_ctor_get(v_c_229_, 0);
v_k_278_ = lean_ctor_get(v_c_229_, 2);
v___x_279_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn_spec__0___redArg(v_fvarId_277_, v_a_230_);
if (v___x_279_ == 0)
{
v_c_229_ = v_k_278_;
goto _start;
}
else
{
return v___x_279_;
}
}
case 11:
{
lean_object* v_fvarId_281_; lean_object* v_k_282_; uint8_t v___x_283_; 
v_fvarId_281_ = lean_ctor_get(v_c_229_, 0);
v_k_282_ = lean_ctor_get(v_c_229_, 2);
v___x_283_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn_spec__0___redArg(v_fvarId_281_, v_a_230_);
if (v___x_283_ == 0)
{
v_c_229_ = v_k_282_;
goto _start;
}
else
{
return v___x_283_;
}
}
case 12:
{
lean_object* v_fvarId_285_; lean_object* v_k_286_; uint8_t v___x_287_; 
v_fvarId_285_ = lean_ctor_get(v_c_229_, 0);
v_k_286_ = lean_ctor_get(v_c_229_, 3);
v___x_287_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn_spec__0___redArg(v_fvarId_285_, v_a_230_);
if (v___x_287_ == 0)
{
v_c_229_ = v_k_286_;
goto _start;
}
else
{
return v___x_287_;
}
}
case 13:
{
lean_object* v_fvarId_289_; lean_object* v_k_290_; uint8_t v___x_291_; 
v_fvarId_289_ = lean_ctor_get(v_c_229_, 0);
v_k_290_ = lean_ctor_get(v_c_229_, 1);
v___x_291_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn_spec__0___redArg(v_fvarId_289_, v_a_230_);
if (v___x_291_ == 0)
{
v_c_229_ = v_k_290_;
goto _start;
}
else
{
return v___x_291_;
}
}
default: 
{
lean_object* v_decl_293_; lean_object* v_k_294_; lean_object* v_type_295_; lean_object* v_value_296_; uint8_t v___x_297_; 
v_decl_293_ = lean_ctor_get(v_c_229_, 0);
v_k_294_ = lean_ctor_get(v_c_229_, 1);
v_type_295_ = lean_ctor_get(v_decl_293_, 3);
v_value_296_ = lean_ctor_get(v_decl_293_, 4);
v___x_297_ = l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_typeDepOn(v_type_295_, v_a_230_);
if (v___x_297_ == 0)
{
uint8_t v___x_298_; 
v___x_298_ = l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_depOn(v_pu_228_, v_value_296_, v_a_230_);
if (v___x_298_ == 0)
{
v_c_229_ = v_k_294_;
goto _start;
}
else
{
return v___x_298_;
}
}
else
{
return v___x_297_;
}
}
}
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_depOn_spec__0(uint8_t v_pu_300_, lean_object* v_as_301_, size_t v_i_302_, size_t v_stop_303_, lean_object* v___y_304_){
_start:
{
uint8_t v___x_305_; 
v___x_305_ = lean_usize_dec_eq(v_i_302_, v_stop_303_);
if (v___x_305_ == 0)
{
uint8_t v___x_306_; lean_object* v___y_308_; lean_object* v___x_313_; 
v___x_306_ = 1;
v___x_313_ = lean_array_uget_borrowed(v_as_301_, v_i_302_);
switch(lean_obj_tag(v___x_313_))
{
case 0:
{
lean_object* v_code_314_; 
v_code_314_ = lean_ctor_get(v___x_313_, 2);
v___y_308_ = v_code_314_;
goto v___jp_307_;
}
case 1:
{
lean_object* v_code_315_; 
v_code_315_ = lean_ctor_get(v___x_313_, 1);
v___y_308_ = v_code_315_;
goto v___jp_307_;
}
case 2:
{
lean_object* v_code_316_; 
v_code_316_ = lean_ctor_get(v___x_313_, 0);
v___y_308_ = v_code_316_;
goto v___jp_307_;
}
default: LEAN_UNREACHABLE();
}
v___jp_307_:
{
uint8_t v___x_309_; 
v___x_309_ = l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_depOn(v_pu_300_, v___y_308_, v___y_304_);
if (v___x_309_ == 0)
{
size_t v___x_310_; size_t v___x_311_; 
v___x_310_ = ((size_t)1ULL);
v___x_311_ = lean_usize_add(v_i_302_, v___x_310_);
v_i_302_ = v___x_311_;
goto _start;
}
else
{
return v___x_306_;
}
}
}
else
{
uint8_t v___x_317_; 
v___x_317_ = 0;
return v___x_317_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_depOn_spec__0___boxed(lean_object* v_pu_318_, lean_object* v_as_319_, lean_object* v_i_320_, lean_object* v_stop_321_, lean_object* v___y_322_){
_start:
{
uint8_t v_pu_boxed_323_; size_t v_i_boxed_324_; size_t v_stop_boxed_325_; uint8_t v_res_326_; lean_object* v_r_327_; 
v_pu_boxed_323_ = lean_unbox(v_pu_318_);
v_i_boxed_324_ = lean_unbox_usize(v_i_320_);
lean_dec(v_i_320_);
v_stop_boxed_325_ = lean_unbox_usize(v_stop_321_);
lean_dec(v_stop_321_);
v_res_326_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_depOn_spec__0(v_pu_boxed_323_, v_as_319_, v_i_boxed_324_, v_stop_boxed_325_, v___y_322_);
lean_dec(v___y_322_);
lean_dec_ref(v_as_319_);
v_r_327_ = lean_box(v_res_326_);
return v_r_327_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_depOn___boxed(lean_object* v_pu_328_, lean_object* v_c_329_, lean_object* v_a_330_){
_start:
{
uint8_t v_pu_boxed_331_; uint8_t v_res_332_; lean_object* v_r_333_; 
v_pu_boxed_331_ = lean_unbox(v_pu_328_);
v_res_332_ = l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_depOn(v_pu_boxed_331_, v_c_329_, v_a_330_);
lean_dec(v_a_330_);
lean_dec_ref(v_c_329_);
v_r_333_ = lean_box(v_res_332_);
return v_r_333_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_Arg_dependsOn___redArg(lean_object* v_arg_334_, lean_object* v_s_335_){
_start:
{
uint8_t v___x_336_; 
v___x_336_ = l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_argDepOn___redArg(v_arg_334_, v_s_335_);
return v___x_336_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_dependsOn___redArg___boxed(lean_object* v_arg_337_, lean_object* v_s_338_){
_start:
{
uint8_t v_res_339_; lean_object* v_r_340_; 
v_res_339_ = l_Lean_Compiler_LCNF_Arg_dependsOn___redArg(v_arg_337_, v_s_338_);
lean_dec(v_s_338_);
lean_dec(v_arg_337_);
v_r_340_ = lean_box(v_res_339_);
return v_r_340_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_Arg_dependsOn(uint8_t v_pu_341_, lean_object* v_arg_342_, lean_object* v_s_343_){
_start:
{
uint8_t v___x_344_; 
v___x_344_ = l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_argDepOn___redArg(v_arg_342_, v_s_343_);
return v___x_344_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_dependsOn___boxed(lean_object* v_pu_345_, lean_object* v_arg_346_, lean_object* v_s_347_){
_start:
{
uint8_t v_pu_boxed_348_; uint8_t v_res_349_; lean_object* v_r_350_; 
v_pu_boxed_348_ = lean_unbox(v_pu_345_);
v_res_349_ = l_Lean_Compiler_LCNF_Arg_dependsOn(v_pu_boxed_348_, v_arg_346_, v_s_347_);
lean_dec(v_s_347_);
lean_dec(v_arg_346_);
v_r_350_ = lean_box(v_res_349_);
return v_r_350_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_LetValue_dependsOn(uint8_t v_pu_351_, lean_object* v_value_352_, lean_object* v_s_353_){
_start:
{
uint8_t v___x_354_; 
v___x_354_ = l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_letValueDepOn(v_pu_351_, v_value_352_, v_s_353_);
return v___x_354_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_dependsOn___boxed(lean_object* v_pu_355_, lean_object* v_value_356_, lean_object* v_s_357_){
_start:
{
uint8_t v_pu_boxed_358_; uint8_t v_res_359_; lean_object* v_r_360_; 
v_pu_boxed_358_ = lean_unbox(v_pu_355_);
v_res_359_ = l_Lean_Compiler_LCNF_LetValue_dependsOn(v_pu_boxed_358_, v_value_356_, v_s_357_);
lean_dec(v_s_357_);
lean_dec(v_value_356_);
v_r_360_ = lean_box(v_res_359_);
return v_r_360_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_LetDecl_dependsOn(uint8_t v_pu_361_, lean_object* v_decl_362_, lean_object* v_s_363_){
_start:
{
uint8_t v___x_364_; 
v___x_364_ = l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_LetDecl_depOn(v_pu_361_, v_decl_362_, v_s_363_);
return v___x_364_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_dependsOn___boxed(lean_object* v_pu_365_, lean_object* v_decl_366_, lean_object* v_s_367_){
_start:
{
uint8_t v_pu_boxed_368_; uint8_t v_res_369_; lean_object* v_r_370_; 
v_pu_boxed_368_ = lean_unbox(v_pu_365_);
v_res_369_ = l_Lean_Compiler_LCNF_LetDecl_dependsOn(v_pu_boxed_368_, v_decl_366_, v_s_367_);
lean_dec(v_s_367_);
lean_dec_ref(v_decl_366_);
v_r_370_ = lean_box(v_res_369_);
return v_r_370_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_FunDecl_dependsOn(uint8_t v_pu_371_, lean_object* v_decl_372_, lean_object* v_s_373_){
_start:
{
lean_object* v_type_374_; lean_object* v_value_375_; uint8_t v___x_376_; 
v_type_374_ = lean_ctor_get(v_decl_372_, 3);
v_value_375_ = lean_ctor_get(v_decl_372_, 4);
v___x_376_ = l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_typeDepOn(v_type_374_, v_s_373_);
if (v___x_376_ == 0)
{
uint8_t v___x_377_; 
v___x_377_ = l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_depOn(v_pu_371_, v_value_375_, v_s_373_);
return v___x_377_;
}
else
{
return v___x_376_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_dependsOn___boxed(lean_object* v_pu_378_, lean_object* v_decl_379_, lean_object* v_s_380_){
_start:
{
uint8_t v_pu_boxed_381_; uint8_t v_res_382_; lean_object* v_r_383_; 
v_pu_boxed_381_ = lean_unbox(v_pu_378_);
v_res_382_ = l_Lean_Compiler_LCNF_FunDecl_dependsOn(v_pu_boxed_381_, v_decl_379_, v_s_380_);
lean_dec(v_s_380_);
lean_dec_ref(v_decl_379_);
v_r_383_ = lean_box(v_res_382_);
return v_r_383_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_CodeDecl_dependsOn(uint8_t v_pu_384_, lean_object* v_decl_385_, lean_object* v_s_386_){
_start:
{
switch(lean_ptr_tag(v_decl_385_))
{
case 0:
{
lean_object* v_decl_387_; uint8_t v___x_388_; 
v_decl_387_ = lean_ctor_get(v_decl_385_, 0);
v___x_388_ = l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_LetDecl_depOn(v_pu_384_, v_decl_387_, v_s_386_);
return v___x_388_;
}
case 1:
{
lean_object* v_decl_389_; lean_object* v_type_390_; lean_object* v_value_391_; uint8_t v___x_392_; 
v_decl_389_ = lean_ctor_get(v_decl_385_, 0);
v_type_390_ = lean_ctor_get(v_decl_389_, 3);
v_value_391_ = lean_ctor_get(v_decl_389_, 4);
v___x_392_ = l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_typeDepOn(v_type_390_, v_s_386_);
if (v___x_392_ == 0)
{
uint8_t v___x_393_; 
v___x_393_ = l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_depOn(v_pu_384_, v_value_391_, v_s_386_);
return v___x_393_;
}
else
{
return v___x_392_;
}
}
case 2:
{
lean_object* v_decl_394_; lean_object* v_type_395_; lean_object* v_value_396_; uint8_t v___x_397_; 
v_decl_394_ = lean_ctor_get(v_decl_385_, 0);
v_type_395_ = lean_ctor_get(v_decl_394_, 3);
v_value_396_ = lean_ctor_get(v_decl_394_, 4);
v___x_397_ = l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_typeDepOn(v_type_395_, v_s_386_);
if (v___x_397_ == 0)
{
uint8_t v___x_398_; 
v___x_398_ = l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_depOn(v_pu_384_, v_value_396_, v_s_386_);
return v___x_398_;
}
else
{
return v___x_397_;
}
}
case 3:
{
lean_object* v_fvarId_399_; lean_object* v_y_400_; uint8_t v___x_401_; 
v_fvarId_399_ = lean_ctor_get(v_decl_385_, 0);
v_y_400_ = lean_ctor_get(v_decl_385_, 2);
v___x_401_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn_spec__0___redArg(v_fvarId_399_, v_s_386_);
if (v___x_401_ == 0)
{
uint8_t v___x_402_; 
v___x_402_ = l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_argDepOn___redArg(v_y_400_, v_s_386_);
return v___x_402_;
}
else
{
return v___x_401_;
}
}
case 4:
{
lean_object* v_fvarId_403_; lean_object* v_y_404_; uint8_t v___x_405_; 
v_fvarId_403_ = lean_ctor_get(v_decl_385_, 0);
v_y_404_ = lean_ctor_get(v_decl_385_, 2);
v___x_405_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn_spec__0___redArg(v_fvarId_403_, v_s_386_);
if (v___x_405_ == 0)
{
uint8_t v___x_406_; 
v___x_406_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn_spec__0___redArg(v_y_404_, v_s_386_);
return v___x_406_;
}
else
{
return v___x_405_;
}
}
case 5:
{
lean_object* v_fvarId_407_; lean_object* v_y_408_; uint8_t v___x_409_; 
v_fvarId_407_ = lean_ctor_get(v_decl_385_, 0);
v_y_408_ = lean_ctor_get(v_decl_385_, 3);
v___x_409_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn_spec__0___redArg(v_fvarId_407_, v_s_386_);
if (v___x_409_ == 0)
{
uint8_t v___x_410_; 
v___x_410_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn_spec__0___redArg(v_y_408_, v_s_386_);
return v___x_410_;
}
else
{
return v___x_409_;
}
}
default: 
{
lean_object* v_fvarId_411_; uint8_t v___x_412_; 
v_fvarId_411_ = lean_ctor_get(v_decl_385_, 0);
v___x_412_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_fvarDepOn_spec__0___redArg(v_fvarId_411_, v_s_386_);
return v___x_412_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CodeDecl_dependsOn___boxed(lean_object* v_pu_413_, lean_object* v_decl_414_, lean_object* v_s_415_){
_start:
{
uint8_t v_pu_boxed_416_; uint8_t v_res_417_; lean_object* v_r_418_; 
v_pu_boxed_416_ = lean_unbox(v_pu_413_);
v_res_417_ = l_Lean_Compiler_LCNF_CodeDecl_dependsOn(v_pu_boxed_416_, v_decl_414_, v_s_415_);
lean_dec(v_s_415_);
lean_dec_ref(v_decl_414_);
v_r_418_ = lean_box(v_res_417_);
return v_r_418_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_Code_dependsOn(uint8_t v_pu_419_, lean_object* v_c_420_, lean_object* v_s_421_){
_start:
{
uint8_t v___x_422_; 
v___x_422_ = l___private_Lean_Compiler_LCNF_DependsOn_0__Lean_Compiler_LCNF_depOn(v_pu_419_, v_c_420_, v_s_421_);
return v___x_422_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_dependsOn___boxed(lean_object* v_pu_423_, lean_object* v_c_424_, lean_object* v_s_425_){
_start:
{
uint8_t v_pu_boxed_426_; uint8_t v_res_427_; lean_object* v_r_428_; 
v_pu_boxed_426_ = lean_unbox(v_pu_423_);
v_res_427_ = l_Lean_Compiler_LCNF_Code_dependsOn(v_pu_boxed_426_, v_c_424_, v_s_425_);
lean_dec(v_s_425_);
lean_dec_ref(v_c_424_);
v_r_428_ = lean_box(v_res_427_);
return v_r_428_;
}
}
lean_object* runtime_initialize_Lean_Compiler_LCNF_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_DependsOn(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_LCNF_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_DependsOn(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_LCNF_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_DependsOn(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_LCNF_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_DependsOn(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_DependsOn(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_DependsOn(builtin);
}
#ifdef __cplusplus
}
#endif
