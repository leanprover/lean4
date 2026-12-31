// Lean compiler output
// Module: Lean.Compiler.LCNF.AlphaEqv
// Imports: public import Lean.Compiler.LCNF.Basic import Init.Omega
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
uint8_t l_Lean_Name_lt(lean_object*, lean_object*);
uint8_t lean_level_eq(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uswap(lean_object*, size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
uint8_t lean_name_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
uint8_t l_Lean_Compiler_LCNF_instBEqLitValue_beq(lean_object*, lean_object*);
uint8_t l_Lean_Compiler_LCNF_instBEqCtorInfo_beq(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_AlphaEqv_eqvFVar_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_AlphaEqv_eqvFVar_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_AlphaEqv_eqvFVar(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_AlphaEqv_eqvFVar___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_AlphaEqv_eqvFVar_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_AlphaEqv_eqvFVar_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_AlphaEqv_eqvType(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_AlphaEqv_eqvType___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_AlphaEqv_eqvTypes_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_AlphaEqv_eqvTypes_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_AlphaEqv_eqvTypes(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_AlphaEqv_eqvTypes___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_AlphaEqv_eqvArg___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_AlphaEqv_eqvArg___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_AlphaEqv_eqvArg(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_AlphaEqv_eqvArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_AlphaEqv_eqvArgs_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_AlphaEqv_eqvArgs_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_AlphaEqv_eqvArgs(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_AlphaEqv_eqvArgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_AlphaEqv_eqvArgs_spec__0(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_AlphaEqv_eqvArgs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_beq___at___00Lean_Compiler_LCNF_AlphaEqv_eqvLetValue_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_beq___at___00Lean_Compiler_LCNF_AlphaEqv_eqvLetValue_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_AlphaEqv_eqvLetValue(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_AlphaEqv_eqvLetValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_AlphaEqv_withFVar___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_AlphaEqv_withFVar___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_AlphaEqv_withFVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_AlphaEqv_withFVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_AlphaEqv_0__Lean_Compiler_LCNF_AlphaEqv_withParams_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_AlphaEqv_0__Lean_Compiler_LCNF_AlphaEqv_withParams_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_AlphaEqv_0__Lean_Compiler_LCNF_AlphaEqv_withParams_go(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_AlphaEqv_0__Lean_Compiler_LCNF_AlphaEqv_withParams_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_AlphaEqv_withParams___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_AlphaEqv_withParams___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_AlphaEqv_withParams(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_AlphaEqv_withParams___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_AlphaEqv_sortAlts___redArg___lam__0(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_AlphaEqv_sortAlts___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_AlphaEqv_sortAlts_spec__0___redArg___lam__0(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_AlphaEqv_sortAlts_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_AlphaEqv_sortAlts_spec__0___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_AlphaEqv_sortAlts_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_AlphaEqv_sortAlts___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_AlphaEqv_sortAlts(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_AlphaEqv_sortAlts___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_AlphaEqv_sortAlts_spec__0(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_AlphaEqv_sortAlts_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Compiler_LCNF_AlphaEqv_eqv_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Compiler_LCNF_AlphaEqv_eqv_spec__3___boxed(lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_AlphaEqv_eqvAlts_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_AlphaEqv_eqvAlts_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_AlphaEqv_eqvAlts_spec__1___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_AlphaEqv_eqvAlts_spec__1(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_AlphaEqv_eqvAlts(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_AlphaEqv_eqv(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_AlphaEqv_0__Lean_Compiler_LCNF_AlphaEqv_withParams_go___at___00Lean_Compiler_LCNF_AlphaEqv_eqvAlts_spec__0___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_AlphaEqv_0__Lean_Compiler_LCNF_AlphaEqv_withParams_go___at___00Lean_Compiler_LCNF_AlphaEqv_eqvAlts_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_AlphaEqv_eqvAlts___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_AlphaEqv_eqvAlts_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_AlphaEqv_eqv___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_AlphaEqv_0__Lean_Compiler_LCNF_AlphaEqv_withParams_go___at___00Lean_Compiler_LCNF_AlphaEqv_eqvAlts_spec__0(uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_AlphaEqv_0__Lean_Compiler_LCNF_AlphaEqv_withParams_go___at___00Lean_Compiler_LCNF_AlphaEqv_eqvAlts_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_Code_alphaEqv(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_alphaEqv___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_AlphaEqv_eqvFVar_spec__0___redArg(lean_object* v_t_1_, lean_object* v_k_2_){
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
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_AlphaEqv_eqvFVar_spec__0___redArg___boxed(lean_object* v_t_12_, lean_object* v_k_13_){
_start:
{
lean_object* v_res_14_; 
v_res_14_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_AlphaEqv_eqvFVar_spec__0___redArg(v_t_12_, v_k_13_);
lean_dec(v_k_13_);
lean_dec(v_t_12_);
return v_res_14_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_AlphaEqv_eqvFVar(lean_object* v_fvarId_u2081_15_, lean_object* v_fvarId_u2082_16_, lean_object* v_a_17_){
_start:
{
lean_object* v___x_18_; 
v___x_18_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_AlphaEqv_eqvFVar_spec__0___redArg(v_a_17_, v_fvarId_u2082_16_);
if (!lean_is_scalar(v___x_18_))
{
lean_object* v_val_20_; uint8_t v___x_21_; 
v_val_20_ = lean_ctor_get(v___x_18_, 0);
lean_inc(v_val_20_);
lean_dec_ref_known(v___x_18_, 1);
v___x_21_ = l_Lean_instBEqFVarId_beq(v_fvarId_u2081_15_, v_val_20_);
lean_dec(v_val_20_);
return v___x_21_;
}
else
{
uint8_t v___x_19_; 
v___x_19_ = l_Lean_instBEqFVarId_beq(v_fvarId_u2081_15_, v_fvarId_u2082_16_);
return v___x_19_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_AlphaEqv_eqvFVar___boxed(lean_object* v_fvarId_u2081_22_, lean_object* v_fvarId_u2082_23_, lean_object* v_a_24_){
_start:
{
uint8_t v_res_25_; lean_object* v_r_26_; 
v_res_25_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvFVar(v_fvarId_u2081_22_, v_fvarId_u2082_23_, v_a_24_);
lean_dec(v_a_24_);
lean_dec(v_fvarId_u2082_23_);
lean_dec(v_fvarId_u2081_22_);
v_r_26_ = lean_box(v_res_25_);
return v_r_26_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_AlphaEqv_eqvFVar_spec__0(lean_object* v_00_u03b4_27_, lean_object* v_t_28_, lean_object* v_k_29_){
_start:
{
lean_object* v___x_30_; 
v___x_30_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_AlphaEqv_eqvFVar_spec__0___redArg(v_t_28_, v_k_29_);
return v___x_30_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_AlphaEqv_eqvFVar_spec__0___boxed(lean_object* v_00_u03b4_31_, lean_object* v_t_32_, lean_object* v_k_33_){
_start:
{
lean_object* v_res_34_; 
v_res_34_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Compiler_LCNF_AlphaEqv_eqvFVar_spec__0(v_00_u03b4_31_, v_t_32_, v_k_33_);
lean_dec(v_k_33_);
lean_dec(v_t_32_);
return v_res_34_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_AlphaEqv_eqvType(lean_object* v_e_u2081_35_, lean_object* v_e_u2082_36_, lean_object* v_a_37_){
_start:
{
switch(lean_ptr_tag(v_e_u2081_35_))
{
case 5:
{
if (lean_ptr_tag(v_e_u2082_36_) == 5)
{
lean_object* v_fn_38_; lean_object* v_arg_39_; lean_object* v_fn_40_; lean_object* v_arg_41_; uint8_t v___x_42_; 
v_fn_38_ = lean_ctor_get(v_e_u2081_35_, 0);
v_arg_39_ = lean_ctor_get(v_e_u2081_35_, 1);
v_fn_40_ = lean_ctor_get(v_e_u2082_36_, 0);
v_arg_41_ = lean_ctor_get(v_e_u2082_36_, 1);
v___x_42_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvType(v_arg_39_, v_arg_41_, v_a_37_);
if (v___x_42_ == 0)
{
return v___x_42_;
}
else
{
v_e_u2081_35_ = v_fn_38_;
v_e_u2082_36_ = v_fn_40_;
goto _start;
}
}
else
{
uint8_t v___x_44_; 
v___x_44_ = lean_expr_eqv(v_e_u2081_35_, v_e_u2082_36_);
return v___x_44_;
}
}
case 1:
{
if (lean_ptr_tag(v_e_u2082_36_) == 1)
{
lean_object* v_fvarId_45_; lean_object* v_fvarId_46_; uint8_t v___x_47_; 
v_fvarId_45_ = lean_ctor_get(v_e_u2081_35_, 0);
v_fvarId_46_ = lean_ctor_get(v_e_u2082_36_, 0);
v___x_47_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvFVar(v_fvarId_45_, v_fvarId_46_, v_a_37_);
return v___x_47_;
}
else
{
uint8_t v___x_48_; 
v___x_48_ = lean_expr_eqv(v_e_u2081_35_, v_e_u2082_36_);
return v___x_48_;
}
}
case 7:
{
if (lean_ptr_tag(v_e_u2082_36_) == 7)
{
lean_object* v_binderType_49_; lean_object* v_body_50_; lean_object* v_binderType_51_; lean_object* v_body_52_; uint8_t v___x_53_; 
v_binderType_49_ = lean_ctor_get(v_e_u2081_35_, 1);
v_body_50_ = lean_ctor_get(v_e_u2081_35_, 2);
v_binderType_51_ = lean_ctor_get(v_e_u2082_36_, 1);
v_body_52_ = lean_ctor_get(v_e_u2082_36_, 2);
v___x_53_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvType(v_binderType_49_, v_binderType_51_, v_a_37_);
if (v___x_53_ == 0)
{
return v___x_53_;
}
else
{
v_e_u2081_35_ = v_body_50_;
v_e_u2082_36_ = v_body_52_;
goto _start;
}
}
else
{
uint8_t v___x_55_; 
v___x_55_ = lean_expr_eqv(v_e_u2081_35_, v_e_u2082_36_);
return v___x_55_;
}
}
default: 
{
uint8_t v___x_56_; 
v___x_56_ = lean_expr_eqv(v_e_u2081_35_, v_e_u2082_36_);
return v___x_56_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_AlphaEqv_eqvType___boxed(lean_object* v_e_u2081_57_, lean_object* v_e_u2082_58_, lean_object* v_a_59_){
_start:
{
uint8_t v_res_60_; lean_object* v_r_61_; 
v_res_60_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvType(v_e_u2081_57_, v_e_u2082_58_, v_a_59_);
lean_dec(v_a_59_);
lean_dec_ref(v_e_u2082_58_);
lean_dec_ref(v_e_u2081_57_);
v_r_61_ = lean_box(v_res_60_);
return v_r_61_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_AlphaEqv_eqvTypes_spec__0(lean_object* v_as_62_, size_t v_sz_63_, size_t v_i_64_, lean_object* v_b_65_, lean_object* v___y_66_){
_start:
{
uint8_t v___x_67_; 
v___x_67_ = lean_usize_dec_lt(v_i_64_, v_sz_63_);
if (v___x_67_ == 0)
{
return v_b_65_;
}
else
{
lean_object* v_snd_68_; lean_object* v___x_70_; uint8_t v_isShared_71_; uint8_t v_isSharedCheck_106_; 
v_snd_68_ = lean_ctor_get(v_b_65_, 1);
v_isSharedCheck_106_ = !lean_is_exclusive(v_b_65_);
if (v_isSharedCheck_106_ == 0)
{
lean_object* v_unused_107_; 
v_unused_107_ = lean_ctor_get(v_b_65_, 0);
lean_dec(v_unused_107_);
v___x_70_ = v_b_65_;
v_isShared_71_ = v_isSharedCheck_106_;
goto v_resetjp_69_;
}
else
{
lean_inc(v_snd_68_);
lean_dec(v_b_65_);
v___x_70_ = lean_box(0);
v_isShared_71_ = v_isSharedCheck_106_;
goto v_resetjp_69_;
}
v_resetjp_69_:
{
lean_object* v_array_72_; lean_object* v_start_73_; lean_object* v_stop_74_; lean_object* v___x_75_; uint8_t v___x_76_; 
v_array_72_ = lean_ctor_get(v_snd_68_, 0);
v_start_73_ = lean_ctor_get(v_snd_68_, 1);
v_stop_74_ = lean_ctor_get(v_snd_68_, 2);
v___x_75_ = lean_box(0);
v___x_76_ = lean_nat_dec_lt(v_start_73_, v_stop_74_);
if (v___x_76_ == 0)
{
lean_object* v___x_78_; 
if (v_isShared_71_ == 0)
{
lean_ctor_set(v___x_70_, 0, v___x_75_);
v___x_78_ = v___x_70_;
goto v_reusejp_77_;
}
else
{
lean_object* v_reuseFailAlloc_79_; 
v_reuseFailAlloc_79_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_79_, 0, v___x_75_);
lean_ctor_set(v_reuseFailAlloc_79_, 1, v_snd_68_);
v___x_78_ = v_reuseFailAlloc_79_;
goto v_reusejp_77_;
}
v_reusejp_77_:
{
return v___x_78_;
}
}
else
{
lean_object* v___x_81_; uint8_t v_isShared_82_; uint8_t v_isSharedCheck_102_; 
lean_inc(v_stop_74_);
lean_inc(v_start_73_);
lean_inc_ref(v_array_72_);
v_isSharedCheck_102_ = !lean_is_exclusive(v_snd_68_);
if (v_isSharedCheck_102_ == 0)
{
lean_object* v_unused_103_; lean_object* v_unused_104_; lean_object* v_unused_105_; 
v_unused_103_ = lean_ctor_get(v_snd_68_, 2);
lean_dec(v_unused_103_);
v_unused_104_ = lean_ctor_get(v_snd_68_, 1);
lean_dec(v_unused_104_);
v_unused_105_ = lean_ctor_get(v_snd_68_, 0);
lean_dec(v_unused_105_);
v___x_81_ = v_snd_68_;
v_isShared_82_ = v_isSharedCheck_102_;
goto v_resetjp_80_;
}
else
{
lean_dec(v_snd_68_);
v___x_81_ = lean_box(0);
v_isShared_82_ = v_isSharedCheck_102_;
goto v_resetjp_80_;
}
v_resetjp_80_:
{
lean_object* v_a_83_; lean_object* v___x_84_; lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___x_88_; 
v_a_83_ = lean_array_uget_borrowed(v_as_62_, v_i_64_);
v___x_84_ = lean_array_fget(v_array_72_, v_start_73_);
v___x_85_ = lean_unsigned_to_nat(1u);
v___x_86_ = lean_nat_add(v_start_73_, v___x_85_);
lean_dec(v_start_73_);
if (v_isShared_82_ == 0)
{
lean_ctor_set(v___x_81_, 1, v___x_86_);
v___x_88_ = v___x_81_;
goto v_reusejp_87_;
}
else
{
lean_object* v_reuseFailAlloc_101_; 
v_reuseFailAlloc_101_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_101_, 0, v_array_72_);
lean_ctor_set(v_reuseFailAlloc_101_, 1, v___x_86_);
lean_ctor_set(v_reuseFailAlloc_101_, 2, v_stop_74_);
v___x_88_ = v_reuseFailAlloc_101_;
goto v_reusejp_87_;
}
v_reusejp_87_:
{
uint8_t v___x_89_; 
v___x_89_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvType(v_a_83_, v___x_84_, v___y_66_);
lean_dec(v___x_84_);
if (v___x_89_ == 0)
{
lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_93_; 
v___x_90_ = lean_box(v___x_89_);
v___x_91_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_91_, 0, v___x_90_);
if (v_isShared_71_ == 0)
{
lean_ctor_set(v___x_70_, 1, v___x_88_);
lean_ctor_set(v___x_70_, 0, v___x_91_);
v___x_93_ = v___x_70_;
goto v_reusejp_92_;
}
else
{
lean_object* v_reuseFailAlloc_94_; 
v_reuseFailAlloc_94_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_94_, 0, v___x_91_);
lean_ctor_set(v_reuseFailAlloc_94_, 1, v___x_88_);
v___x_93_ = v_reuseFailAlloc_94_;
goto v_reusejp_92_;
}
v_reusejp_92_:
{
return v___x_93_;
}
}
else
{
lean_object* v___x_96_; 
if (v_isShared_71_ == 0)
{
lean_ctor_set(v___x_70_, 1, v___x_88_);
lean_ctor_set(v___x_70_, 0, v___x_75_);
v___x_96_ = v___x_70_;
goto v_reusejp_95_;
}
else
{
lean_object* v_reuseFailAlloc_100_; 
v_reuseFailAlloc_100_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_100_, 0, v___x_75_);
lean_ctor_set(v_reuseFailAlloc_100_, 1, v___x_88_);
v___x_96_ = v_reuseFailAlloc_100_;
goto v_reusejp_95_;
}
v_reusejp_95_:
{
size_t v___x_97_; size_t v___x_98_; 
v___x_97_ = ((size_t)1ULL);
v___x_98_ = lean_usize_add(v_i_64_, v___x_97_);
v_i_64_ = v___x_98_;
v_b_65_ = v___x_96_;
goto _start;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_AlphaEqv_eqvTypes_spec__0___boxed(lean_object* v_as_108_, lean_object* v_sz_109_, lean_object* v_i_110_, lean_object* v_b_111_, lean_object* v___y_112_){
_start:
{
size_t v_sz_boxed_113_; size_t v_i_boxed_114_; lean_object* v_res_115_; 
v_sz_boxed_113_ = lean_unbox_usize(v_sz_109_);
lean_dec(v_sz_109_);
v_i_boxed_114_ = lean_unbox_usize(v_i_110_);
lean_dec(v_i_110_);
v_res_115_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_AlphaEqv_eqvTypes_spec__0(v_as_108_, v_sz_boxed_113_, v_i_boxed_114_, v_b_111_, v___y_112_);
lean_dec(v___y_112_);
lean_dec_ref(v_as_108_);
return v_res_115_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_AlphaEqv_eqvTypes(lean_object* v_es_u2081_116_, lean_object* v_es_u2082_117_, lean_object* v_a_118_){
_start:
{
lean_object* v___x_119_; lean_object* v___x_120_; uint8_t v___x_121_; 
v___x_119_ = lean_array_get_size(v_es_u2081_116_);
v___x_120_ = lean_array_get_size(v_es_u2082_117_);
v___x_121_ = lean_nat_dec_eq(v___x_119_, v___x_120_);
if (v___x_121_ == 0)
{
lean_dec_ref(v_es_u2082_117_);
return v___x_121_;
}
else
{
lean_object* v___x_122_; lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; size_t v_sz_126_; size_t v___x_127_; lean_object* v___x_128_; lean_object* v_fst_129_; 
v___x_122_ = lean_unsigned_to_nat(0u);
v___x_123_ = l_Array_toSubarray___redArg(v_es_u2082_117_, v___x_122_, v___x_120_);
v___x_124_ = lean_box(0);
v___x_125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_125_, 0, v___x_124_);
lean_ctor_set(v___x_125_, 1, v___x_123_);
v_sz_126_ = lean_array_size(v_es_u2081_116_);
v___x_127_ = ((size_t)0ULL);
v___x_128_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_AlphaEqv_eqvTypes_spec__0(v_es_u2081_116_, v_sz_126_, v___x_127_, v___x_125_, v_a_118_);
v_fst_129_ = lean_ctor_get(v___x_128_, 0);
lean_inc(v_fst_129_);
lean_dec_ref(v___x_128_);
if (!lean_is_scalar(v_fst_129_))
{
lean_object* v_val_130_; uint8_t v___x_131_; 
v_val_130_ = lean_ctor_get(v_fst_129_, 0);
lean_inc(v_val_130_);
lean_dec_ref_known(v_fst_129_, 1);
v___x_131_ = lean_unbox(v_val_130_);
lean_dec(v_val_130_);
return v___x_131_;
}
else
{
return v___x_121_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_AlphaEqv_eqvTypes___boxed(lean_object* v_es_u2081_132_, lean_object* v_es_u2082_133_, lean_object* v_a_134_){
_start:
{
uint8_t v_res_135_; lean_object* v_r_136_; 
v_res_135_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvTypes(v_es_u2081_132_, v_es_u2082_133_, v_a_134_);
lean_dec(v_a_134_);
lean_dec_ref(v_es_u2081_132_);
v_r_136_ = lean_box(v_res_135_);
return v_r_136_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_AlphaEqv_eqvArg___redArg(lean_object* v_a_u2081_137_, lean_object* v_a_u2082_138_, lean_object* v_a_139_){
_start:
{
switch(lean_obj_tag(v_a_u2081_137_))
{
case 0:
{
if (lean_obj_tag(v_a_u2082_138_) == 0)
{
uint8_t v___x_140_; 
v___x_140_ = 1;
return v___x_140_;
}
else
{
uint8_t v___x_141_; 
v___x_141_ = 0;
return v___x_141_;
}
}
case 1:
{
if (lean_obj_tag(v_a_u2082_138_) == 1)
{
lean_object* v_fvarId_142_; lean_object* v_fvarId_143_; uint8_t v___x_144_; 
v_fvarId_142_ = lean_ctor_get(v_a_u2081_137_, 0);
v_fvarId_143_ = lean_ctor_get(v_a_u2082_138_, 0);
v___x_144_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvFVar(v_fvarId_142_, v_fvarId_143_, v_a_139_);
return v___x_144_;
}
else
{
uint8_t v___x_145_; 
v___x_145_ = 0;
return v___x_145_;
}
}
case 2:
{
if (lean_obj_tag(v_a_u2082_138_) == 2)
{
lean_object* v_expr_146_; lean_object* v_expr_147_; uint8_t v___x_148_; 
v_expr_146_ = lean_ctor_get(v_a_u2081_137_, 0);
v_expr_147_ = lean_ctor_get(v_a_u2082_138_, 0);
v___x_148_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvType(v_expr_146_, v_expr_147_, v_a_139_);
return v___x_148_;
}
else
{
uint8_t v___x_149_; 
v___x_149_ = 0;
return v___x_149_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_AlphaEqv_eqvArg___redArg___boxed(lean_object* v_a_u2081_150_, lean_object* v_a_u2082_151_, lean_object* v_a_152_){
_start:
{
uint8_t v_res_153_; lean_object* v_r_154_; 
v_res_153_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvArg___redArg(v_a_u2081_150_, v_a_u2082_151_, v_a_152_);
lean_dec(v_a_152_);
lean_dec(v_a_u2082_151_);
lean_dec(v_a_u2081_150_);
v_r_154_ = lean_box(v_res_153_);
return v_r_154_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_AlphaEqv_eqvArg(uint8_t v_pu_155_, lean_object* v_a_u2081_156_, lean_object* v_a_u2082_157_, lean_object* v_a_158_){
_start:
{
uint8_t v___x_159_; 
v___x_159_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvArg___redArg(v_a_u2081_156_, v_a_u2082_157_, v_a_158_);
return v___x_159_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_AlphaEqv_eqvArg___boxed(lean_object* v_pu_160_, lean_object* v_a_u2081_161_, lean_object* v_a_u2082_162_, lean_object* v_a_163_){
_start:
{
uint8_t v_pu_boxed_164_; uint8_t v_res_165_; lean_object* v_r_166_; 
v_pu_boxed_164_ = lean_unbox(v_pu_160_);
v_res_165_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvArg(v_pu_boxed_164_, v_a_u2081_161_, v_a_u2082_162_, v_a_163_);
lean_dec(v_a_163_);
lean_dec(v_a_u2082_162_);
lean_dec(v_a_u2081_161_);
v_r_166_ = lean_box(v_res_165_);
return v_r_166_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_AlphaEqv_eqvArgs_spec__0___redArg(lean_object* v_as_167_, size_t v_sz_168_, size_t v_i_169_, lean_object* v_b_170_, lean_object* v___y_171_){
_start:
{
uint8_t v___x_172_; 
v___x_172_ = lean_usize_dec_lt(v_i_169_, v_sz_168_);
if (v___x_172_ == 0)
{
return v_b_170_;
}
else
{
lean_object* v_snd_173_; lean_object* v___x_175_; uint8_t v_isShared_176_; uint8_t v_isSharedCheck_211_; 
v_snd_173_ = lean_ctor_get(v_b_170_, 1);
v_isSharedCheck_211_ = !lean_is_exclusive(v_b_170_);
if (v_isSharedCheck_211_ == 0)
{
lean_object* v_unused_212_; 
v_unused_212_ = lean_ctor_get(v_b_170_, 0);
lean_dec(v_unused_212_);
v___x_175_ = v_b_170_;
v_isShared_176_ = v_isSharedCheck_211_;
goto v_resetjp_174_;
}
else
{
lean_inc(v_snd_173_);
lean_dec(v_b_170_);
v___x_175_ = lean_box(0);
v_isShared_176_ = v_isSharedCheck_211_;
goto v_resetjp_174_;
}
v_resetjp_174_:
{
lean_object* v_array_177_; lean_object* v_start_178_; lean_object* v_stop_179_; lean_object* v___x_180_; uint8_t v___x_181_; 
v_array_177_ = lean_ctor_get(v_snd_173_, 0);
v_start_178_ = lean_ctor_get(v_snd_173_, 1);
v_stop_179_ = lean_ctor_get(v_snd_173_, 2);
v___x_180_ = lean_box(0);
v___x_181_ = lean_nat_dec_lt(v_start_178_, v_stop_179_);
if (v___x_181_ == 0)
{
lean_object* v___x_183_; 
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 0, v___x_180_);
v___x_183_ = v___x_175_;
goto v_reusejp_182_;
}
else
{
lean_object* v_reuseFailAlloc_184_; 
v_reuseFailAlloc_184_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_184_, 0, v___x_180_);
lean_ctor_set(v_reuseFailAlloc_184_, 1, v_snd_173_);
v___x_183_ = v_reuseFailAlloc_184_;
goto v_reusejp_182_;
}
v_reusejp_182_:
{
return v___x_183_;
}
}
else
{
lean_object* v___x_186_; uint8_t v_isShared_187_; uint8_t v_isSharedCheck_207_; 
lean_inc(v_stop_179_);
lean_inc(v_start_178_);
lean_inc_ref(v_array_177_);
v_isSharedCheck_207_ = !lean_is_exclusive(v_snd_173_);
if (v_isSharedCheck_207_ == 0)
{
lean_object* v_unused_208_; lean_object* v_unused_209_; lean_object* v_unused_210_; 
v_unused_208_ = lean_ctor_get(v_snd_173_, 2);
lean_dec(v_unused_208_);
v_unused_209_ = lean_ctor_get(v_snd_173_, 1);
lean_dec(v_unused_209_);
v_unused_210_ = lean_ctor_get(v_snd_173_, 0);
lean_dec(v_unused_210_);
v___x_186_ = v_snd_173_;
v_isShared_187_ = v_isSharedCheck_207_;
goto v_resetjp_185_;
}
else
{
lean_dec(v_snd_173_);
v___x_186_ = lean_box(0);
v_isShared_187_ = v_isSharedCheck_207_;
goto v_resetjp_185_;
}
v_resetjp_185_:
{
lean_object* v_a_188_; lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v___x_193_; 
v_a_188_ = lean_array_uget_borrowed(v_as_167_, v_i_169_);
v___x_189_ = lean_array_fget(v_array_177_, v_start_178_);
v___x_190_ = lean_unsigned_to_nat(1u);
v___x_191_ = lean_nat_add(v_start_178_, v___x_190_);
lean_dec(v_start_178_);
if (v_isShared_187_ == 0)
{
lean_ctor_set(v___x_186_, 1, v___x_191_);
v___x_193_ = v___x_186_;
goto v_reusejp_192_;
}
else
{
lean_object* v_reuseFailAlloc_206_; 
v_reuseFailAlloc_206_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_206_, 0, v_array_177_);
lean_ctor_set(v_reuseFailAlloc_206_, 1, v___x_191_);
lean_ctor_set(v_reuseFailAlloc_206_, 2, v_stop_179_);
v___x_193_ = v_reuseFailAlloc_206_;
goto v_reusejp_192_;
}
v_reusejp_192_:
{
uint8_t v___x_194_; 
v___x_194_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvArg___redArg(v_a_188_, v___x_189_, v___y_171_);
lean_dec(v___x_189_);
if (v___x_194_ == 0)
{
lean_object* v___x_195_; lean_object* v___x_196_; lean_object* v___x_198_; 
v___x_195_ = lean_box(v___x_194_);
v___x_196_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_196_, 0, v___x_195_);
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 1, v___x_193_);
lean_ctor_set(v___x_175_, 0, v___x_196_);
v___x_198_ = v___x_175_;
goto v_reusejp_197_;
}
else
{
lean_object* v_reuseFailAlloc_199_; 
v_reuseFailAlloc_199_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_199_, 0, v___x_196_);
lean_ctor_set(v_reuseFailAlloc_199_, 1, v___x_193_);
v___x_198_ = v_reuseFailAlloc_199_;
goto v_reusejp_197_;
}
v_reusejp_197_:
{
return v___x_198_;
}
}
else
{
lean_object* v___x_201_; 
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 1, v___x_193_);
lean_ctor_set(v___x_175_, 0, v___x_180_);
v___x_201_ = v___x_175_;
goto v_reusejp_200_;
}
else
{
lean_object* v_reuseFailAlloc_205_; 
v_reuseFailAlloc_205_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_205_, 0, v___x_180_);
lean_ctor_set(v_reuseFailAlloc_205_, 1, v___x_193_);
v___x_201_ = v_reuseFailAlloc_205_;
goto v_reusejp_200_;
}
v_reusejp_200_:
{
size_t v___x_202_; size_t v___x_203_; 
v___x_202_ = ((size_t)1ULL);
v___x_203_ = lean_usize_add(v_i_169_, v___x_202_);
v_i_169_ = v___x_203_;
v_b_170_ = v___x_201_;
goto _start;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_AlphaEqv_eqvArgs_spec__0___redArg___boxed(lean_object* v_as_213_, lean_object* v_sz_214_, lean_object* v_i_215_, lean_object* v_b_216_, lean_object* v___y_217_){
_start:
{
size_t v_sz_boxed_218_; size_t v_i_boxed_219_; lean_object* v_res_220_; 
v_sz_boxed_218_ = lean_unbox_usize(v_sz_214_);
lean_dec(v_sz_214_);
v_i_boxed_219_ = lean_unbox_usize(v_i_215_);
lean_dec(v_i_215_);
v_res_220_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_AlphaEqv_eqvArgs_spec__0___redArg(v_as_213_, v_sz_boxed_218_, v_i_boxed_219_, v_b_216_, v___y_217_);
lean_dec(v___y_217_);
lean_dec_ref(v_as_213_);
return v_res_220_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_AlphaEqv_eqvArgs(uint8_t v_pu_221_, lean_object* v_as_u2081_222_, lean_object* v_as_u2082_223_, lean_object* v_a_224_){
_start:
{
lean_object* v___x_225_; lean_object* v___x_226_; uint8_t v___x_227_; 
v___x_225_ = lean_array_get_size(v_as_u2081_222_);
v___x_226_ = lean_array_get_size(v_as_u2082_223_);
v___x_227_ = lean_nat_dec_eq(v___x_225_, v___x_226_);
if (v___x_227_ == 0)
{
lean_dec_ref(v_as_u2082_223_);
return v___x_227_;
}
else
{
lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; lean_object* v___x_231_; size_t v_sz_232_; size_t v___x_233_; lean_object* v___x_234_; lean_object* v_fst_235_; 
v___x_228_ = lean_unsigned_to_nat(0u);
v___x_229_ = l_Array_toSubarray___redArg(v_as_u2082_223_, v___x_228_, v___x_226_);
v___x_230_ = lean_box(0);
v___x_231_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_231_, 0, v___x_230_);
lean_ctor_set(v___x_231_, 1, v___x_229_);
v_sz_232_ = lean_array_size(v_as_u2081_222_);
v___x_233_ = ((size_t)0ULL);
v___x_234_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_AlphaEqv_eqvArgs_spec__0___redArg(v_as_u2081_222_, v_sz_232_, v___x_233_, v___x_231_, v_a_224_);
v_fst_235_ = lean_ctor_get(v___x_234_, 0);
lean_inc(v_fst_235_);
lean_dec_ref(v___x_234_);
if (!lean_is_scalar(v_fst_235_))
{
lean_object* v_val_236_; uint8_t v___x_237_; 
v_val_236_ = lean_ctor_get(v_fst_235_, 0);
lean_inc(v_val_236_);
lean_dec_ref_known(v_fst_235_, 1);
v___x_237_ = lean_unbox(v_val_236_);
lean_dec(v_val_236_);
return v___x_237_;
}
else
{
return v___x_227_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_AlphaEqv_eqvArgs___boxed(lean_object* v_pu_238_, lean_object* v_as_u2081_239_, lean_object* v_as_u2082_240_, lean_object* v_a_241_){
_start:
{
uint8_t v_pu_boxed_242_; uint8_t v_res_243_; lean_object* v_r_244_; 
v_pu_boxed_242_ = lean_unbox(v_pu_238_);
v_res_243_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvArgs(v_pu_boxed_242_, v_as_u2081_239_, v_as_u2082_240_, v_a_241_);
lean_dec(v_a_241_);
lean_dec_ref(v_as_u2081_239_);
v_r_244_ = lean_box(v_res_243_);
return v_r_244_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_AlphaEqv_eqvArgs_spec__0(uint8_t v_pu_245_, lean_object* v_as_246_, size_t v_sz_247_, size_t v_i_248_, lean_object* v_b_249_, lean_object* v___y_250_){
_start:
{
lean_object* v___x_251_; 
v___x_251_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_AlphaEqv_eqvArgs_spec__0___redArg(v_as_246_, v_sz_247_, v_i_248_, v_b_249_, v___y_250_);
return v___x_251_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_AlphaEqv_eqvArgs_spec__0___boxed(lean_object* v_pu_252_, lean_object* v_as_253_, lean_object* v_sz_254_, lean_object* v_i_255_, lean_object* v_b_256_, lean_object* v___y_257_){
_start:
{
uint8_t v_pu_boxed_258_; size_t v_sz_boxed_259_; size_t v_i_boxed_260_; lean_object* v_res_261_; 
v_pu_boxed_258_ = lean_unbox(v_pu_252_);
v_sz_boxed_259_ = lean_unbox_usize(v_sz_254_);
lean_dec(v_sz_254_);
v_i_boxed_260_ = lean_unbox_usize(v_i_255_);
lean_dec(v_i_255_);
v_res_261_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_AlphaEqv_eqvArgs_spec__0(v_pu_boxed_258_, v_as_253_, v_sz_boxed_259_, v_i_boxed_260_, v_b_256_, v___y_257_);
lean_dec(v___y_257_);
lean_dec_ref(v_as_253_);
return v_res_261_;
}
}
LEAN_EXPORT uint8_t l_List_beq___at___00Lean_Compiler_LCNF_AlphaEqv_eqvLetValue_spec__0(lean_object* v_x_262_, lean_object* v_x_263_){
_start:
{
if (!lean_is_scalar(v_x_262_))
{
if (!lean_is_scalar(v_x_263_))
{
lean_object* v_head_267_; lean_object* v_tail_268_; lean_object* v_head_269_; lean_object* v_tail_270_; uint8_t v___x_271_; 
v_head_267_ = lean_ctor_get(v_x_262_, 0);
v_tail_268_ = lean_ctor_get(v_x_262_, 1);
v_head_269_ = lean_ctor_get(v_x_263_, 0);
v_tail_270_ = lean_ctor_get(v_x_263_, 1);
v___x_271_ = lean_level_eq(v_head_267_, v_head_269_);
if (v___x_271_ == 0)
{
return v___x_271_;
}
else
{
v_x_262_ = v_tail_268_;
v_x_263_ = v_tail_270_;
goto _start;
}
}
else
{
uint8_t v___x_266_; 
v___x_266_ = 0;
return v___x_266_;
}
}
else
{
if (!lean_is_scalar(v_x_263_))
{
uint8_t v___x_265_; 
v___x_265_ = 0;
return v___x_265_;
}
else
{
uint8_t v___x_264_; 
v___x_264_ = 1;
return v___x_264_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_beq___at___00Lean_Compiler_LCNF_AlphaEqv_eqvLetValue_spec__0___boxed(lean_object* v_x_273_, lean_object* v_x_274_){
_start:
{
uint8_t v_res_275_; lean_object* v_r_276_; 
v_res_275_ = l_List_beq___at___00Lean_Compiler_LCNF_AlphaEqv_eqvLetValue_spec__0(v_x_273_, v_x_274_);
lean_dec(v_x_274_);
lean_dec(v_x_273_);
v_r_276_ = lean_box(v_res_275_);
return v_r_276_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_AlphaEqv_eqvLetValue(uint8_t v_pu_277_, lean_object* v_e_u2081_278_, lean_object* v_e_u2082_279_, lean_object* v_a_280_){
_start:
{
lean_object* v_f_u2081_282_; lean_object* v_as_u2081_283_; lean_object* v_f_u2082_284_; lean_object* v_as_u2082_285_; lean_object* v___y_286_; lean_object* v_i_u2081_290_; lean_object* v_v_u2081_291_; lean_object* v_i_u2082_292_; lean_object* v_v_u2082_293_; lean_object* v___y_294_; 
switch(lean_obj_tag(v_e_u2081_278_))
{
case 0:
{
if (lean_obj_tag(v_e_u2082_279_) == 0)
{
lean_object* v_value_297_; lean_object* v_value_298_; uint8_t v___x_299_; 
v_value_297_ = lean_ctor_get(v_e_u2081_278_, 0);
v_value_298_ = lean_ctor_get(v_e_u2082_279_, 0);
lean_inc_ref(v_value_298_);
lean_dec_ref_known(v_e_u2082_279_, 1);
v___x_299_ = l_Lean_Compiler_LCNF_instBEqLitValue_beq(v_value_297_, v_value_298_);
lean_dec_ref(v_value_298_);
return v___x_299_;
}
else
{
uint8_t v___x_300_; 
lean_dec(v_e_u2082_279_);
v___x_300_ = 0;
return v___x_300_;
}
}
case 1:
{
if (lean_obj_tag(v_e_u2082_279_) == 1)
{
uint8_t v___x_301_; 
v___x_301_ = 1;
return v___x_301_;
}
else
{
uint8_t v___x_302_; 
lean_dec(v_e_u2082_279_);
v___x_302_ = 0;
return v___x_302_;
}
}
case 2:
{
if (lean_obj_tag(v_e_u2082_279_) == 2)
{
lean_object* v_typeName_303_; lean_object* v_idx_304_; lean_object* v_struct_305_; lean_object* v_typeName_306_; lean_object* v_idx_307_; lean_object* v_struct_308_; uint8_t v___x_309_; 
v_typeName_303_ = lean_ctor_get(v_e_u2081_278_, 0);
v_idx_304_ = lean_ctor_get(v_e_u2081_278_, 1);
v_struct_305_ = lean_ctor_get(v_e_u2081_278_, 2);
v_typeName_306_ = lean_ctor_get(v_e_u2082_279_, 0);
lean_inc(v_typeName_306_);
v_idx_307_ = lean_ctor_get(v_e_u2082_279_, 1);
lean_inc(v_idx_307_);
v_struct_308_ = lean_ctor_get(v_e_u2082_279_, 2);
lean_inc(v_struct_308_);
lean_dec_ref_known(v_e_u2082_279_, 3);
v___x_309_ = lean_name_eq(v_typeName_303_, v_typeName_306_);
lean_dec(v_typeName_306_);
if (v___x_309_ == 0)
{
lean_dec(v_struct_308_);
lean_dec(v_idx_307_);
return v___x_309_;
}
else
{
uint8_t v___x_310_; 
v___x_310_ = lean_nat_dec_eq(v_idx_304_, v_idx_307_);
lean_dec(v_idx_307_);
if (v___x_310_ == 0)
{
lean_dec(v_struct_308_);
return v___x_310_;
}
else
{
uint8_t v___x_311_; 
v___x_311_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvFVar(v_struct_305_, v_struct_308_, v_a_280_);
lean_dec(v_struct_308_);
return v___x_311_;
}
}
}
else
{
uint8_t v___x_312_; 
lean_dec(v_e_u2082_279_);
v___x_312_ = 0;
return v___x_312_;
}
}
case 3:
{
if (lean_obj_tag(v_e_u2082_279_) == 3)
{
lean_object* v_declName_313_; lean_object* v_us_314_; lean_object* v_args_315_; lean_object* v_declName_316_; lean_object* v_us_317_; lean_object* v_args_318_; uint8_t v___x_319_; 
v_declName_313_ = lean_ctor_get(v_e_u2081_278_, 0);
v_us_314_ = lean_ctor_get(v_e_u2081_278_, 1);
v_args_315_ = lean_ctor_get(v_e_u2081_278_, 2);
v_declName_316_ = lean_ctor_get(v_e_u2082_279_, 0);
lean_inc(v_declName_316_);
v_us_317_ = lean_ctor_get(v_e_u2082_279_, 1);
lean_inc(v_us_317_);
v_args_318_ = lean_ctor_get(v_e_u2082_279_, 2);
lean_inc_ref(v_args_318_);
lean_dec_ref_known(v_e_u2082_279_, 3);
v___x_319_ = lean_name_eq(v_declName_313_, v_declName_316_);
lean_dec(v_declName_316_);
if (v___x_319_ == 0)
{
lean_dec_ref(v_args_318_);
lean_dec(v_us_317_);
return v___x_319_;
}
else
{
uint8_t v___x_320_; 
v___x_320_ = l_List_beq___at___00Lean_Compiler_LCNF_AlphaEqv_eqvLetValue_spec__0(v_us_314_, v_us_317_);
lean_dec(v_us_317_);
if (v___x_320_ == 0)
{
lean_dec_ref(v_args_318_);
return v___x_320_;
}
else
{
uint8_t v___x_321_; 
v___x_321_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvArgs(v_pu_277_, v_args_315_, v_args_318_, v_a_280_);
return v___x_321_;
}
}
}
else
{
uint8_t v___x_322_; 
lean_dec(v_e_u2082_279_);
v___x_322_ = 0;
return v___x_322_;
}
}
case 4:
{
if (lean_obj_tag(v_e_u2082_279_) == 4)
{
lean_object* v_fvarId_323_; lean_object* v_args_324_; lean_object* v_fvarId_325_; lean_object* v_args_326_; uint8_t v___x_327_; 
v_fvarId_323_ = lean_ctor_get(v_e_u2081_278_, 0);
v_args_324_ = lean_ctor_get(v_e_u2081_278_, 1);
v_fvarId_325_ = lean_ctor_get(v_e_u2082_279_, 0);
lean_inc(v_fvarId_325_);
v_args_326_ = lean_ctor_get(v_e_u2082_279_, 1);
lean_inc_ref(v_args_326_);
lean_dec_ref_known(v_e_u2082_279_, 2);
v___x_327_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvFVar(v_fvarId_323_, v_fvarId_325_, v_a_280_);
lean_dec(v_fvarId_325_);
if (v___x_327_ == 0)
{
lean_dec_ref(v_args_326_);
return v___x_327_;
}
else
{
uint8_t v___x_328_; 
v___x_328_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvArgs(v_pu_277_, v_args_324_, v_args_326_, v_a_280_);
return v___x_328_;
}
}
else
{
uint8_t v___x_329_; 
lean_dec(v_e_u2082_279_);
v___x_329_ = 0;
return v___x_329_;
}
}
case 5:
{
if (lean_obj_tag(v_e_u2082_279_) == 5)
{
lean_object* v_i_330_; lean_object* v_args_331_; lean_object* v_i_332_; lean_object* v_args_333_; uint8_t v___x_334_; 
v_i_330_ = lean_ctor_get(v_e_u2081_278_, 0);
v_args_331_ = lean_ctor_get(v_e_u2081_278_, 1);
v_i_332_ = lean_ctor_get(v_e_u2082_279_, 0);
lean_inc_ref(v_i_332_);
v_args_333_ = lean_ctor_get(v_e_u2082_279_, 1);
lean_inc_ref(v_args_333_);
lean_dec_ref_known(v_e_u2082_279_, 2);
v___x_334_ = l_Lean_Compiler_LCNF_instBEqCtorInfo_beq(v_i_330_, v_i_332_);
lean_dec_ref(v_i_332_);
if (v___x_334_ == 0)
{
lean_dec_ref(v_args_333_);
return v___x_334_;
}
else
{
uint8_t v___x_335_; 
v___x_335_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvArgs(v_pu_277_, v_args_331_, v_args_333_, v_a_280_);
return v___x_335_;
}
}
else
{
uint8_t v___x_336_; 
lean_dec(v_e_u2082_279_);
v___x_336_ = 0;
return v___x_336_;
}
}
case 6:
{
if (lean_obj_tag(v_e_u2082_279_) == 6)
{
lean_object* v_i_337_; lean_object* v_var_338_; lean_object* v_i_339_; lean_object* v_var_340_; 
v_i_337_ = lean_ctor_get(v_e_u2081_278_, 0);
v_var_338_ = lean_ctor_get(v_e_u2081_278_, 1);
v_i_339_ = lean_ctor_get(v_e_u2082_279_, 0);
lean_inc(v_i_339_);
v_var_340_ = lean_ctor_get(v_e_u2082_279_, 1);
lean_inc(v_var_340_);
lean_dec_ref_known(v_e_u2082_279_, 2);
v_i_u2081_290_ = v_i_337_;
v_v_u2081_291_ = v_var_338_;
v_i_u2082_292_ = v_i_339_;
v_v_u2082_293_ = v_var_340_;
v___y_294_ = v_a_280_;
goto v___jp_289_;
}
else
{
uint8_t v___x_341_; 
lean_dec(v_e_u2082_279_);
v___x_341_ = 0;
return v___x_341_;
}
}
case 7:
{
if (lean_obj_tag(v_e_u2082_279_) == 7)
{
lean_object* v_i_342_; lean_object* v_var_343_; lean_object* v_i_344_; lean_object* v_var_345_; 
v_i_342_ = lean_ctor_get(v_e_u2081_278_, 0);
v_var_343_ = lean_ctor_get(v_e_u2081_278_, 1);
v_i_344_ = lean_ctor_get(v_e_u2082_279_, 0);
lean_inc(v_i_344_);
v_var_345_ = lean_ctor_get(v_e_u2082_279_, 1);
lean_inc(v_var_345_);
lean_dec_ref_known(v_e_u2082_279_, 2);
v_i_u2081_290_ = v_i_342_;
v_v_u2081_291_ = v_var_343_;
v_i_u2082_292_ = v_i_344_;
v_v_u2082_293_ = v_var_345_;
v___y_294_ = v_a_280_;
goto v___jp_289_;
}
else
{
uint8_t v___x_346_; 
lean_dec(v_e_u2082_279_);
v___x_346_ = 0;
return v___x_346_;
}
}
case 8:
{
if (lean_obj_tag(v_e_u2082_279_) == 8)
{
lean_object* v_n_347_; lean_object* v_offset_348_; lean_object* v_var_349_; lean_object* v_n_350_; lean_object* v_offset_351_; lean_object* v_var_352_; uint8_t v___x_353_; 
v_n_347_ = lean_ctor_get(v_e_u2081_278_, 0);
v_offset_348_ = lean_ctor_get(v_e_u2081_278_, 1);
v_var_349_ = lean_ctor_get(v_e_u2081_278_, 2);
v_n_350_ = lean_ctor_get(v_e_u2082_279_, 0);
lean_inc(v_n_350_);
v_offset_351_ = lean_ctor_get(v_e_u2082_279_, 1);
lean_inc(v_offset_351_);
v_var_352_ = lean_ctor_get(v_e_u2082_279_, 2);
lean_inc(v_var_352_);
lean_dec_ref_known(v_e_u2082_279_, 3);
v___x_353_ = lean_nat_dec_eq(v_n_347_, v_n_350_);
lean_dec(v_n_350_);
if (v___x_353_ == 0)
{
lean_dec(v_var_352_);
lean_dec(v_offset_351_);
return v___x_353_;
}
else
{
uint8_t v___x_354_; 
v___x_354_ = lean_nat_dec_eq(v_offset_348_, v_offset_351_);
lean_dec(v_offset_351_);
if (v___x_354_ == 0)
{
lean_dec(v_var_352_);
return v___x_354_;
}
else
{
uint8_t v___x_355_; 
v___x_355_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvFVar(v_var_349_, v_var_352_, v_a_280_);
lean_dec(v_var_352_);
return v___x_355_;
}
}
}
else
{
uint8_t v___x_356_; 
lean_dec(v_e_u2082_279_);
v___x_356_ = 0;
return v___x_356_;
}
}
case 9:
{
if (lean_obj_tag(v_e_u2082_279_) == 9)
{
lean_object* v_fn_357_; lean_object* v_args_358_; lean_object* v_fn_359_; lean_object* v_args_360_; 
v_fn_357_ = lean_ctor_get(v_e_u2081_278_, 0);
v_args_358_ = lean_ctor_get(v_e_u2081_278_, 1);
v_fn_359_ = lean_ctor_get(v_e_u2082_279_, 0);
lean_inc(v_fn_359_);
v_args_360_ = lean_ctor_get(v_e_u2082_279_, 1);
lean_inc_ref(v_args_360_);
lean_dec_ref_known(v_e_u2082_279_, 2);
v_f_u2081_282_ = v_fn_357_;
v_as_u2081_283_ = v_args_358_;
v_f_u2082_284_ = v_fn_359_;
v_as_u2082_285_ = v_args_360_;
v___y_286_ = v_a_280_;
goto v___jp_281_;
}
else
{
uint8_t v___x_361_; 
lean_dec(v_e_u2082_279_);
v___x_361_ = 0;
return v___x_361_;
}
}
case 10:
{
if (lean_obj_tag(v_e_u2082_279_) == 10)
{
lean_object* v_fn_362_; lean_object* v_args_363_; lean_object* v_fn_364_; lean_object* v_args_365_; 
v_fn_362_ = lean_ctor_get(v_e_u2081_278_, 0);
v_args_363_ = lean_ctor_get(v_e_u2081_278_, 1);
v_fn_364_ = lean_ctor_get(v_e_u2082_279_, 0);
lean_inc(v_fn_364_);
v_args_365_ = lean_ctor_get(v_e_u2082_279_, 1);
lean_inc_ref(v_args_365_);
lean_dec_ref_known(v_e_u2082_279_, 2);
v_f_u2081_282_ = v_fn_362_;
v_as_u2081_283_ = v_args_363_;
v_f_u2082_284_ = v_fn_364_;
v_as_u2082_285_ = v_args_365_;
v___y_286_ = v_a_280_;
goto v___jp_281_;
}
else
{
uint8_t v___x_366_; 
lean_dec(v_e_u2082_279_);
v___x_366_ = 0;
return v___x_366_;
}
}
case 11:
{
if (lean_obj_tag(v_e_u2082_279_) == 11)
{
lean_object* v_n_367_; lean_object* v_var_368_; lean_object* v_n_369_; lean_object* v_var_370_; 
v_n_367_ = lean_ctor_get(v_e_u2081_278_, 0);
v_var_368_ = lean_ctor_get(v_e_u2081_278_, 1);
v_n_369_ = lean_ctor_get(v_e_u2082_279_, 0);
lean_inc(v_n_369_);
v_var_370_ = lean_ctor_get(v_e_u2082_279_, 1);
lean_inc(v_var_370_);
lean_dec_ref_known(v_e_u2082_279_, 2);
v_i_u2081_290_ = v_n_367_;
v_v_u2081_291_ = v_var_368_;
v_i_u2082_292_ = v_n_369_;
v_v_u2082_293_ = v_var_370_;
v___y_294_ = v_a_280_;
goto v___jp_289_;
}
else
{
uint8_t v___x_371_; 
lean_dec(v_e_u2082_279_);
v___x_371_ = 0;
return v___x_371_;
}
}
case 12:
{
if (lean_obj_tag(v_e_u2082_279_) == 12)
{
lean_object* v_var_372_; lean_object* v_i_373_; uint8_t v_updateHeader_374_; lean_object* v_args_375_; lean_object* v_var_376_; lean_object* v_i_377_; uint8_t v_updateHeader_378_; lean_object* v_args_379_; uint8_t v___x_383_; 
v_var_372_ = lean_ctor_get(v_e_u2081_278_, 0);
v_i_373_ = lean_ctor_get(v_e_u2081_278_, 1);
v_updateHeader_374_ = lean_ctor_get_uint8(v_e_u2081_278_, sizeof(void*)*3);
v_args_375_ = lean_ctor_get(v_e_u2081_278_, 2);
v_var_376_ = lean_ctor_get(v_e_u2082_279_, 0);
lean_inc(v_var_376_);
v_i_377_ = lean_ctor_get(v_e_u2082_279_, 1);
lean_inc_ref(v_i_377_);
v_updateHeader_378_ = lean_ctor_get_uint8(v_e_u2082_279_, sizeof(void*)*3);
v_args_379_ = lean_ctor_get(v_e_u2082_279_, 2);
lean_inc_ref(v_args_379_);
lean_dec_ref_known(v_e_u2082_279_, 3);
v___x_383_ = l_Lean_Compiler_LCNF_instBEqCtorInfo_beq(v_i_373_, v_i_377_);
lean_dec_ref(v_i_377_);
if (v___x_383_ == 0)
{
lean_dec_ref(v_args_379_);
lean_dec(v_var_376_);
return v___x_383_;
}
else
{
if (v_updateHeader_378_ == 0)
{
if (v_updateHeader_374_ == 0)
{
goto v___jp_380_;
}
else
{
lean_dec_ref(v_args_379_);
lean_dec(v_var_376_);
return v_updateHeader_378_;
}
}
else
{
if (v_updateHeader_374_ == 0)
{
lean_dec_ref(v_args_379_);
lean_dec(v_var_376_);
return v_updateHeader_374_;
}
else
{
goto v___jp_380_;
}
}
}
v___jp_380_:
{
uint8_t v___x_381_; 
v___x_381_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvFVar(v_var_372_, v_var_376_, v_a_280_);
lean_dec(v_var_376_);
if (v___x_381_ == 0)
{
lean_dec_ref(v_args_379_);
return v___x_381_;
}
else
{
uint8_t v___x_382_; 
v___x_382_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvArgs(v_pu_277_, v_args_375_, v_args_379_, v_a_280_);
return v___x_382_;
}
}
}
else
{
uint8_t v___x_384_; 
lean_dec(v_e_u2082_279_);
v___x_384_ = 0;
return v___x_384_;
}
}
case 13:
{
if (lean_obj_tag(v_e_u2082_279_) == 13)
{
lean_object* v_ty_385_; lean_object* v_fvarId_386_; lean_object* v_ty_387_; lean_object* v_fvarId_388_; uint8_t v___x_389_; 
v_ty_385_ = lean_ctor_get(v_e_u2081_278_, 0);
v_fvarId_386_ = lean_ctor_get(v_e_u2081_278_, 1);
v_ty_387_ = lean_ctor_get(v_e_u2082_279_, 0);
lean_inc_ref(v_ty_387_);
v_fvarId_388_ = lean_ctor_get(v_e_u2082_279_, 1);
lean_inc(v_fvarId_388_);
lean_dec_ref_known(v_e_u2082_279_, 2);
v___x_389_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvType(v_ty_385_, v_ty_387_, v_a_280_);
lean_dec_ref(v_ty_387_);
if (v___x_389_ == 0)
{
lean_dec(v_fvarId_388_);
return v___x_389_;
}
else
{
uint8_t v___x_390_; 
v___x_390_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvFVar(v_fvarId_386_, v_fvarId_388_, v_a_280_);
lean_dec(v_fvarId_388_);
return v___x_390_;
}
}
else
{
uint8_t v___x_391_; 
lean_dec(v_e_u2082_279_);
v___x_391_ = 0;
return v___x_391_;
}
}
case 14:
{
if (lean_obj_tag(v_e_u2082_279_) == 14)
{
lean_object* v_fvarId_392_; lean_object* v_fvarId_393_; uint8_t v___x_394_; 
v_fvarId_392_ = lean_ctor_get(v_e_u2081_278_, 0);
v_fvarId_393_ = lean_ctor_get(v_e_u2082_279_, 0);
lean_inc(v_fvarId_393_);
lean_dec_ref_known(v_e_u2082_279_, 1);
v___x_394_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvFVar(v_fvarId_392_, v_fvarId_393_, v_a_280_);
lean_dec(v_fvarId_393_);
return v___x_394_;
}
else
{
uint8_t v___x_395_; 
lean_dec(v_e_u2082_279_);
v___x_395_ = 0;
return v___x_395_;
}
}
case 15:
{
if (lean_obj_tag(v_e_u2082_279_) == 15)
{
lean_object* v_fvarId_396_; lean_object* v_fvarId_397_; uint8_t v___x_398_; 
v_fvarId_396_ = lean_ctor_get(v_e_u2081_278_, 0);
v_fvarId_397_ = lean_ctor_get(v_e_u2082_279_, 0);
lean_inc(v_fvarId_397_);
lean_dec_ref_known(v_e_u2082_279_, 1);
v___x_398_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvFVar(v_fvarId_396_, v_fvarId_397_, v_a_280_);
lean_dec(v_fvarId_397_);
return v___x_398_;
}
else
{
uint8_t v___x_399_; 
lean_dec(v_e_u2082_279_);
v___x_399_ = 0;
return v___x_399_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_281_:
{
uint8_t v___x_287_; 
v___x_287_ = lean_name_eq(v_f_u2081_282_, v_f_u2082_284_);
lean_dec(v_f_u2082_284_);
if (v___x_287_ == 0)
{
lean_dec_ref(v_as_u2082_285_);
return v___x_287_;
}
else
{
uint8_t v___x_288_; 
v___x_288_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvArgs(v_pu_277_, v_as_u2081_283_, v_as_u2082_285_, v___y_286_);
return v___x_288_;
}
}
v___jp_289_:
{
uint8_t v___x_295_; 
v___x_295_ = lean_nat_dec_eq(v_i_u2081_290_, v_i_u2082_292_);
lean_dec(v_i_u2082_292_);
if (v___x_295_ == 0)
{
lean_dec(v_v_u2082_293_);
return v___x_295_;
}
else
{
uint8_t v___x_296_; 
v___x_296_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvFVar(v_v_u2081_291_, v_v_u2082_293_, v___y_294_);
lean_dec(v_v_u2082_293_);
return v___x_296_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_AlphaEqv_eqvLetValue___boxed(lean_object* v_pu_400_, lean_object* v_e_u2081_401_, lean_object* v_e_u2082_402_, lean_object* v_a_403_){
_start:
{
uint8_t v_pu_boxed_404_; uint8_t v_res_405_; lean_object* v_r_406_; 
v_pu_boxed_404_ = lean_unbox(v_pu_400_);
v_res_405_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvLetValue(v_pu_boxed_404_, v_e_u2081_401_, v_e_u2082_402_, v_a_403_);
lean_dec(v_a_403_);
lean_dec(v_e_u2081_401_);
v_r_406_ = lean_box(v_res_405_);
return v_r_406_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_AlphaEqv_withFVar___redArg(lean_object* v_fvarId_u2081_407_, lean_object* v_fvarId_u2082_408_, lean_object* v_x_409_, lean_object* v_a_410_){
_start:
{
lean_object* v___x_411_; lean_object* v___x_412_; 
lean_inc(v_a_410_);
v___x_411_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_u2082_408_, v_fvarId_u2081_407_, v_a_410_);
v___x_412_ = lean_apply_1(v_x_409_, v___x_411_);
return v___x_412_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_AlphaEqv_withFVar___redArg___boxed(lean_object* v_fvarId_u2081_413_, lean_object* v_fvarId_u2082_414_, lean_object* v_x_415_, lean_object* v_a_416_){
_start:
{
lean_object* v_res_417_; 
v_res_417_ = l_Lean_Compiler_LCNF_AlphaEqv_withFVar___redArg(v_fvarId_u2081_413_, v_fvarId_u2082_414_, v_x_415_, v_a_416_);
lean_dec(v_a_416_);
return v_res_417_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_AlphaEqv_withFVar(lean_object* v_00_u03b1_418_, lean_object* v_fvarId_u2081_419_, lean_object* v_fvarId_u2082_420_, lean_object* v_x_421_, lean_object* v_a_422_){
_start:
{
lean_object* v___x_423_; lean_object* v___x_424_; 
lean_inc(v_a_422_);
v___x_423_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_u2082_420_, v_fvarId_u2081_419_, v_a_422_);
v___x_424_ = lean_apply_1(v_x_421_, v___x_423_);
return v___x_424_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_AlphaEqv_withFVar___boxed(lean_object* v_00_u03b1_425_, lean_object* v_fvarId_u2081_426_, lean_object* v_fvarId_u2082_427_, lean_object* v_x_428_, lean_object* v_a_429_){
_start:
{
lean_object* v_res_430_; 
v_res_430_ = l_Lean_Compiler_LCNF_AlphaEqv_withFVar(v_00_u03b1_425_, v_fvarId_u2081_426_, v_fvarId_u2082_427_, v_x_428_, v_a_429_);
lean_dec(v_a_429_);
return v_res_430_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_AlphaEqv_0__Lean_Compiler_LCNF_AlphaEqv_withParams_go___redArg(lean_object* v_params_u2081_431_, lean_object* v_params_u2082_432_, lean_object* v_x_433_, lean_object* v_i_434_, lean_object* v_a_435_){
_start:
{
lean_object* v___x_436_; uint8_t v___x_437_; 
v___x_436_ = lean_array_get_size(v_params_u2081_431_);
v___x_437_ = lean_nat_dec_lt(v_i_434_, v___x_436_);
if (v___x_437_ == 0)
{
lean_object* v___x_438_; uint8_t v___x_439_; 
lean_dec(v_i_434_);
v___x_438_ = lean_apply_1(v_x_433_, v_a_435_);
v___x_439_ = lean_unbox(v___x_438_);
return v___x_439_;
}
else
{
lean_object* v_p_u2081_440_; lean_object* v_fvarId_441_; lean_object* v_type_442_; lean_object* v_p_u2082_443_; lean_object* v_fvarId_444_; lean_object* v_type_445_; uint8_t v___x_446_; 
v_p_u2081_440_ = lean_array_fget_borrowed(v_params_u2081_431_, v_i_434_);
v_fvarId_441_ = lean_ctor_get(v_p_u2081_440_, 0);
v_type_442_ = lean_ctor_get(v_p_u2081_440_, 2);
v_p_u2082_443_ = lean_array_fget_borrowed(v_params_u2082_432_, v_i_434_);
v_fvarId_444_ = lean_ctor_get(v_p_u2082_443_, 0);
v_type_445_ = lean_ctor_get(v_p_u2082_443_, 2);
v___x_446_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvType(v_type_442_, v_type_445_, v_a_435_);
if (v___x_446_ == 0)
{
lean_dec(v_a_435_);
lean_dec(v_i_434_);
lean_dec_ref(v_x_433_);
return v___x_446_;
}
else
{
lean_object* v___x_447_; lean_object* v___x_448_; lean_object* v___x_449_; 
v___x_447_ = lean_unsigned_to_nat(1u);
v___x_448_ = lean_nat_add(v_i_434_, v___x_447_);
lean_dec(v_i_434_);
lean_inc(v_fvarId_441_);
lean_inc(v_fvarId_444_);
v___x_449_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_444_, v_fvarId_441_, v_a_435_);
v_i_434_ = v___x_448_;
v_a_435_ = v___x_449_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_AlphaEqv_0__Lean_Compiler_LCNF_AlphaEqv_withParams_go___redArg___boxed(lean_object* v_params_u2081_451_, lean_object* v_params_u2082_452_, lean_object* v_x_453_, lean_object* v_i_454_, lean_object* v_a_455_){
_start:
{
uint8_t v_res_456_; lean_object* v_r_457_; 
v_res_456_ = l___private_Lean_Compiler_LCNF_AlphaEqv_0__Lean_Compiler_LCNF_AlphaEqv_withParams_go___redArg(v_params_u2081_451_, v_params_u2082_452_, v_x_453_, v_i_454_, v_a_455_);
lean_dec_ref(v_params_u2082_452_);
lean_dec_ref(v_params_u2081_451_);
v_r_457_ = lean_box(v_res_456_);
return v_r_457_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_AlphaEqv_0__Lean_Compiler_LCNF_AlphaEqv_withParams_go(uint8_t v_pu_458_, lean_object* v_params_u2081_459_, lean_object* v_params_u2082_460_, lean_object* v_x_461_, lean_object* v_h_462_, lean_object* v_i_463_, lean_object* v_a_464_){
_start:
{
uint8_t v___x_465_; 
lean_inc(v_a_464_);
v___x_465_ = l___private_Lean_Compiler_LCNF_AlphaEqv_0__Lean_Compiler_LCNF_AlphaEqv_withParams_go___redArg(v_params_u2081_459_, v_params_u2082_460_, v_x_461_, v_i_463_, v_a_464_);
return v___x_465_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_AlphaEqv_0__Lean_Compiler_LCNF_AlphaEqv_withParams_go___boxed(lean_object* v_pu_466_, lean_object* v_params_u2081_467_, lean_object* v_params_u2082_468_, lean_object* v_x_469_, lean_object* v_h_470_, lean_object* v_i_471_, lean_object* v_a_472_){
_start:
{
uint8_t v_pu_boxed_473_; uint8_t v_res_474_; lean_object* v_r_475_; 
v_pu_boxed_473_ = lean_unbox(v_pu_466_);
v_res_474_ = l___private_Lean_Compiler_LCNF_AlphaEqv_0__Lean_Compiler_LCNF_AlphaEqv_withParams_go(v_pu_boxed_473_, v_params_u2081_467_, v_params_u2082_468_, v_x_469_, v_h_470_, v_i_471_, v_a_472_);
lean_dec(v_a_472_);
lean_dec_ref(v_params_u2082_468_);
lean_dec_ref(v_params_u2081_467_);
v_r_475_ = lean_box(v_res_474_);
return v_r_475_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_AlphaEqv_withParams___redArg(lean_object* v_params_u2081_476_, lean_object* v_params_u2082_477_, lean_object* v_x_478_, lean_object* v_a_479_){
_start:
{
lean_object* v___x_480_; lean_object* v___x_481_; uint8_t v___x_482_; 
v___x_480_ = lean_array_get_size(v_params_u2082_477_);
v___x_481_ = lean_array_get_size(v_params_u2081_476_);
v___x_482_ = lean_nat_dec_eq(v___x_480_, v___x_481_);
if (v___x_482_ == 0)
{
lean_dec_ref(v_x_478_);
return v___x_482_;
}
else
{
lean_object* v___x_483_; uint8_t v___x_484_; 
v___x_483_ = lean_unsigned_to_nat(0u);
lean_inc(v_a_479_);
v___x_484_ = l___private_Lean_Compiler_LCNF_AlphaEqv_0__Lean_Compiler_LCNF_AlphaEqv_withParams_go___redArg(v_params_u2081_476_, v_params_u2082_477_, v_x_478_, v___x_483_, v_a_479_);
return v___x_484_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_AlphaEqv_withParams___redArg___boxed(lean_object* v_params_u2081_485_, lean_object* v_params_u2082_486_, lean_object* v_x_487_, lean_object* v_a_488_){
_start:
{
uint8_t v_res_489_; lean_object* v_r_490_; 
v_res_489_ = l_Lean_Compiler_LCNF_AlphaEqv_withParams___redArg(v_params_u2081_485_, v_params_u2082_486_, v_x_487_, v_a_488_);
lean_dec(v_a_488_);
lean_dec_ref(v_params_u2082_486_);
lean_dec_ref(v_params_u2081_485_);
v_r_490_ = lean_box(v_res_489_);
return v_r_490_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_AlphaEqv_withParams(uint8_t v_pu_491_, lean_object* v_params_u2081_492_, lean_object* v_params_u2082_493_, lean_object* v_x_494_, lean_object* v_a_495_){
_start:
{
lean_object* v___x_496_; lean_object* v___x_497_; uint8_t v___x_498_; 
v___x_496_ = lean_array_get_size(v_params_u2082_493_);
v___x_497_ = lean_array_get_size(v_params_u2081_492_);
v___x_498_ = lean_nat_dec_eq(v___x_496_, v___x_497_);
if (v___x_498_ == 0)
{
lean_dec_ref(v_x_494_);
return v___x_498_;
}
else
{
lean_object* v___x_499_; uint8_t v___x_500_; 
v___x_499_ = lean_unsigned_to_nat(0u);
lean_inc(v_a_495_);
v___x_500_ = l___private_Lean_Compiler_LCNF_AlphaEqv_0__Lean_Compiler_LCNF_AlphaEqv_withParams_go___redArg(v_params_u2081_492_, v_params_u2082_493_, v_x_494_, v___x_499_, v_a_495_);
return v___x_500_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_AlphaEqv_withParams___boxed(lean_object* v_pu_501_, lean_object* v_params_u2081_502_, lean_object* v_params_u2082_503_, lean_object* v_x_504_, lean_object* v_a_505_){
_start:
{
uint8_t v_pu_boxed_506_; uint8_t v_res_507_; lean_object* v_r_508_; 
v_pu_boxed_506_ = lean_unbox(v_pu_501_);
v_res_507_ = l_Lean_Compiler_LCNF_AlphaEqv_withParams(v_pu_boxed_506_, v_params_u2081_502_, v_params_u2082_503_, v_x_504_, v_a_505_);
lean_dec(v_a_505_);
lean_dec_ref(v_params_u2082_503_);
lean_dec_ref(v_params_u2081_502_);
v_r_508_ = lean_box(v_res_507_);
return v_r_508_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_AlphaEqv_sortAlts___redArg___lam__0(uint8_t v___x_509_, lean_object* v_x_510_, lean_object* v_x_511_){
_start:
{
switch(lean_ptr_tag(v_x_510_))
{
case 0:
{
switch(lean_ptr_tag(v_x_511_))
{
case 2:
{
uint8_t v___x_512_; 
v___x_512_ = 1;
return v___x_512_;
}
case 0:
{
lean_object* v_ctorName_513_; lean_object* v_ctorName_514_; uint8_t v___x_515_; 
v_ctorName_513_ = lean_ctor_get(v_x_510_, 0);
v_ctorName_514_ = lean_ctor_get(v_x_511_, 0);
v___x_515_ = l_Lean_Name_lt(v_ctorName_513_, v_ctorName_514_);
return v___x_515_;
}
default: 
{
return v___x_509_;
}
}
}
case 1:
{
switch(lean_ptr_tag(v_x_511_))
{
case 2:
{
uint8_t v___x_516_; 
v___x_516_ = 1;
return v___x_516_;
}
case 1:
{
lean_object* v_info_517_; lean_object* v_info_518_; lean_object* v_name_519_; lean_object* v_name_520_; uint8_t v___x_521_; 
v_info_517_ = lean_ctor_get(v_x_510_, 0);
v_info_518_ = lean_ctor_get(v_x_511_, 0);
v_name_519_ = lean_ctor_get(v_info_517_, 0);
v_name_520_ = lean_ctor_get(v_info_518_, 0);
v___x_521_ = l_Lean_Name_lt(v_name_519_, v_name_520_);
return v___x_521_;
}
default: 
{
return v___x_509_;
}
}
}
default: 
{
return v___x_509_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_AlphaEqv_sortAlts___redArg___lam__0___boxed(lean_object* v___x_522_, lean_object* v_x_523_, lean_object* v_x_524_){
_start:
{
uint8_t v___x_341__boxed_525_; uint8_t v_res_526_; lean_object* v_r_527_; 
v___x_341__boxed_525_ = lean_unbox(v___x_522_);
v_res_526_ = l_Lean_Compiler_LCNF_AlphaEqv_sortAlts___redArg___lam__0(v___x_341__boxed_525_, v_x_523_, v_x_524_);
lean_dec_ref(v_x_524_);
lean_dec_ref(v_x_523_);
v_r_527_ = lean_box(v_res_526_);
return v_r_527_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_AlphaEqv_sortAlts_spec__0___redArg___lam__0(uint8_t v___x_528_, lean_object* v_x_529_, lean_object* v_x_530_){
_start:
{
switch(lean_ptr_tag(v_x_529_))
{
case 0:
{
switch(lean_ptr_tag(v_x_530_))
{
case 2:
{
return v___x_528_;
}
case 0:
{
lean_object* v_ctorName_531_; lean_object* v_ctorName_532_; uint8_t v___x_533_; 
v_ctorName_531_ = lean_ctor_get(v_x_529_, 0);
v_ctorName_532_ = lean_ctor_get(v_x_530_, 0);
v___x_533_ = l_Lean_Name_lt(v_ctorName_531_, v_ctorName_532_);
return v___x_533_;
}
default: 
{
uint8_t v___x_534_; 
v___x_534_ = 0;
return v___x_534_;
}
}
}
case 1:
{
switch(lean_ptr_tag(v_x_530_))
{
case 2:
{
return v___x_528_;
}
case 1:
{
lean_object* v_info_535_; lean_object* v_info_536_; lean_object* v_name_537_; lean_object* v_name_538_; uint8_t v___x_539_; 
v_info_535_ = lean_ctor_get(v_x_529_, 0);
v_info_536_ = lean_ctor_get(v_x_530_, 0);
v_name_537_ = lean_ctor_get(v_info_535_, 0);
v_name_538_ = lean_ctor_get(v_info_536_, 0);
v___x_539_ = l_Lean_Name_lt(v_name_537_, v_name_538_);
return v___x_539_;
}
default: 
{
uint8_t v___x_540_; 
v___x_540_ = 0;
return v___x_540_;
}
}
}
default: 
{
uint8_t v___x_541_; 
v___x_541_ = 0;
return v___x_541_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_AlphaEqv_sortAlts_spec__0___redArg___lam__0___boxed(lean_object* v___x_542_, lean_object* v_x_543_, lean_object* v_x_544_){
_start:
{
uint8_t v___x_370__boxed_545_; uint8_t v_res_546_; lean_object* v_r_547_; 
v___x_370__boxed_545_ = lean_unbox(v___x_542_);
v_res_546_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_AlphaEqv_sortAlts_spec__0___redArg___lam__0(v___x_370__boxed_545_, v_x_543_, v_x_544_);
lean_dec_ref(v_x_544_);
lean_dec_ref(v_x_543_);
v_r_547_ = lean_box(v_res_546_);
return v_r_547_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_AlphaEqv_sortAlts_spec__0___redArg(lean_object* v_as_548_, size_t v_lo_549_, size_t v_hi_550_, size_t v_i_551_, size_t v_k_552_){
_start:
{
uint8_t v___x_553_; 
v___x_553_ = lean_usize_dec_lt(v_k_552_, v_hi_550_);
if (v___x_553_ == 0)
{
uint8_t v___x_554_; 
v___x_554_ = lean_usize_dec_eq(v_lo_549_, v_hi_550_);
if (v___x_554_ == 0)
{
lean_object* v_as_555_; uint8_t v___x_556_; 
v_as_555_ = lean_array_uswap(v_as_548_, v_i_551_, v_hi_550_);
v___x_556_ = lean_usize_dec_le(v_hi_550_, v_i_551_);
if (v___x_556_ == 0)
{
lean_object* v___x_557_; size_t v___x_558_; size_t v___x_559_; 
v___x_557_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_AlphaEqv_sortAlts_spec__0___redArg(v_as_555_, v_lo_549_, v_i_551_, v_lo_549_, v_lo_549_);
v___x_558_ = ((size_t)1ULL);
v___x_559_ = lean_usize_add(v_i_551_, v___x_558_);
v_as_548_ = v___x_557_;
v_lo_549_ = v___x_559_;
v_i_551_ = v___x_559_;
v_k_552_ = v___x_559_;
goto _start;
}
else
{
return v_as_555_;
}
}
else
{
return v_as_548_;
}
}
else
{
lean_object* v___y_562_; uint8_t v___x_574_; 
v___x_574_ = lean_usize_dec_eq(v_k_552_, v_lo_549_);
if (v___x_574_ == 0)
{
v___y_562_ = v_as_548_;
goto v___jp_561_;
}
else
{
size_t v___x_575_; size_t v___x_576_; size_t v___x_577_; size_t v_mid_578_; lean_object* v___y_580_; lean_object* v___y_586_; lean_object* v___x_591_; lean_object* v___x_592_; uint8_t v___x_593_; 
v___x_575_ = lean_usize_sub(v_hi_550_, v_lo_549_);
v___x_576_ = ((size_t)1ULL);
v___x_577_ = lean_usize_shift_right(v___x_575_, v___x_576_);
v_mid_578_ = lean_usize_add(v_lo_549_, v___x_577_);
v___x_591_ = lean_array_uget_borrowed(v_as_548_, v_mid_578_);
v___x_592_ = lean_array_uget_borrowed(v_as_548_, v_lo_549_);
v___x_593_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_AlphaEqv_sortAlts_spec__0___redArg___lam__0(v___x_553_, v___x_591_, v___x_592_);
if (v___x_593_ == 0)
{
v___y_586_ = v_as_548_;
goto v___jp_585_;
}
else
{
lean_object* v___x_594_; 
v___x_594_ = lean_array_uswap(v_as_548_, v_lo_549_, v_mid_578_);
v___y_586_ = v___x_594_;
goto v___jp_585_;
}
v___jp_579_:
{
lean_object* v___x_581_; lean_object* v___x_582_; uint8_t v___x_583_; 
v___x_581_ = lean_array_uget_borrowed(v___y_580_, v_mid_578_);
v___x_582_ = lean_array_uget_borrowed(v___y_580_, v_hi_550_);
v___x_583_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_AlphaEqv_sortAlts_spec__0___redArg___lam__0(v___x_553_, v___x_581_, v___x_582_);
if (v___x_583_ == 0)
{
v___y_562_ = v___y_580_;
goto v___jp_561_;
}
else
{
lean_object* v___x_584_; 
v___x_584_ = lean_array_uswap(v___y_580_, v_mid_578_, v_hi_550_);
v___y_562_ = v___x_584_;
goto v___jp_561_;
}
}
v___jp_585_:
{
lean_object* v___x_587_; lean_object* v___x_588_; uint8_t v___x_589_; 
v___x_587_ = lean_array_uget_borrowed(v___y_586_, v_hi_550_);
v___x_588_ = lean_array_uget_borrowed(v___y_586_, v_lo_549_);
v___x_589_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_AlphaEqv_sortAlts_spec__0___redArg___lam__0(v___x_553_, v___x_587_, v___x_588_);
if (v___x_589_ == 0)
{
v___y_580_ = v___y_586_;
goto v___jp_579_;
}
else
{
lean_object* v___x_590_; 
v___x_590_ = lean_array_uswap(v___y_586_, v_lo_549_, v_hi_550_);
v___y_580_ = v___x_590_;
goto v___jp_579_;
}
}
}
v___jp_561_:
{
lean_object* v___x_563_; lean_object* v___x_564_; uint8_t v___x_565_; 
v___x_563_ = lean_array_uget_borrowed(v___y_562_, v_k_552_);
v___x_564_ = lean_array_uget_borrowed(v___y_562_, v_hi_550_);
v___x_565_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_AlphaEqv_sortAlts_spec__0___redArg___lam__0(v___x_553_, v___x_563_, v___x_564_);
if (v___x_565_ == 0)
{
size_t v___x_566_; size_t v___x_567_; 
v___x_566_ = ((size_t)1ULL);
v___x_567_ = lean_usize_add(v_k_552_, v___x_566_);
v_as_548_ = v___y_562_;
v_k_552_ = v___x_567_;
goto _start;
}
else
{
lean_object* v___x_569_; size_t v___x_570_; size_t v___x_571_; size_t v___x_572_; 
v___x_569_ = lean_array_uswap(v___y_562_, v_i_551_, v_k_552_);
v___x_570_ = ((size_t)1ULL);
v___x_571_ = lean_usize_add(v_i_551_, v___x_570_);
v___x_572_ = lean_usize_add(v_k_552_, v___x_570_);
v_as_548_ = v___x_569_;
v_i_551_ = v___x_571_;
v_k_552_ = v___x_572_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_AlphaEqv_sortAlts_spec__0___redArg___boxed(lean_object* v_as_595_, lean_object* v_lo_596_, lean_object* v_hi_597_, lean_object* v_i_598_, lean_object* v_k_599_){
_start:
{
size_t v_lo_boxed_600_; size_t v_hi_boxed_601_; size_t v_i_boxed_602_; size_t v_k_boxed_603_; lean_object* v_res_604_; 
v_lo_boxed_600_ = lean_unbox_usize(v_lo_596_);
lean_dec(v_lo_596_);
v_hi_boxed_601_ = lean_unbox_usize(v_hi_597_);
lean_dec(v_hi_597_);
v_i_boxed_602_ = lean_unbox_usize(v_i_598_);
lean_dec(v_i_598_);
v_k_boxed_603_ = lean_unbox_usize(v_k_599_);
lean_dec(v_k_599_);
v_res_604_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_AlphaEqv_sortAlts_spec__0___redArg(v_as_595_, v_lo_boxed_600_, v_hi_boxed_601_, v_i_boxed_602_, v_k_boxed_603_);
return v_res_604_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_AlphaEqv_sortAlts___redArg(lean_object* v_alts_605_){
_start:
{
lean_object* v___x_606_; lean_object* v___x_607_; uint8_t v___x_608_; 
v___x_606_ = lean_array_get_size(v_alts_605_);
v___x_607_ = lean_unsigned_to_nat(0u);
v___x_608_ = lean_nat_dec_eq(v___x_606_, v___x_607_);
if (v___x_608_ == 0)
{
lean_object* v___x_609_; lean_object* v___f_610_; lean_object* v___y_612_; lean_object* v___y_613_; lean_object* v___x_621_; lean_object* v___x_622_; lean_object* v___y_624_; uint8_t v___x_626_; 
v___x_609_ = lean_box(v___x_608_);
v___f_610_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_AlphaEqv_sortAlts___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_610_, 0, v___x_609_);
v___x_621_ = lean_unsigned_to_nat(1u);
v___x_622_ = lean_nat_sub(v___x_606_, v___x_621_);
v___x_626_ = lean_nat_dec_le(v___x_607_, v___x_622_);
if (v___x_626_ == 0)
{
lean_inc(v___x_622_);
v___y_624_ = v___x_622_;
goto v___jp_623_;
}
else
{
v___y_624_ = v___x_607_;
goto v___jp_623_;
}
v___jp_611_:
{
size_t v___x_614_; lean_object* v___x_615_; uint8_t v___x_616_; 
v___x_614_ = lean_usize_of_nat(v___x_606_);
v___x_615_ = lean_usize_to_nat(v___x_614_);
v___x_616_ = lean_nat_dec_eq(v___x_615_, v___x_606_);
lean_dec(v___x_615_);
if (v___x_616_ == 0)
{
lean_object* v___x_617_; 
v___x_617_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_610_, v___x_606_, v_alts_605_, v___y_612_, v___y_613_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_613_);
return v___x_617_;
}
else
{
size_t v_lo_618_; size_t v_hi_619_; lean_object* v___x_620_; 
lean_dec_ref(v___f_610_);
v_lo_618_ = lean_usize_of_nat(v___y_612_);
lean_dec(v___y_612_);
v_hi_619_ = lean_usize_of_nat(v___y_613_);
lean_dec(v___y_613_);
v___x_620_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_AlphaEqv_sortAlts_spec__0___redArg(v_alts_605_, v_lo_618_, v_hi_619_, v_lo_618_, v_lo_618_);
return v___x_620_;
}
}
v___jp_623_:
{
uint8_t v___x_625_; 
v___x_625_ = lean_nat_dec_le(v___y_624_, v___x_622_);
if (v___x_625_ == 0)
{
lean_dec(v___x_622_);
lean_inc(v___y_624_);
v___y_612_ = v___y_624_;
v___y_613_ = v___y_624_;
goto v___jp_611_;
}
else
{
v___y_612_ = v___y_624_;
v___y_613_ = v___x_622_;
goto v___jp_611_;
}
}
}
else
{
return v_alts_605_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_AlphaEqv_sortAlts(uint8_t v_pu_627_, lean_object* v_alts_628_){
_start:
{
lean_object* v___x_629_; 
v___x_629_ = l_Lean_Compiler_LCNF_AlphaEqv_sortAlts___redArg(v_alts_628_);
return v___x_629_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_AlphaEqv_sortAlts___boxed(lean_object* v_pu_630_, lean_object* v_alts_631_){
_start:
{
uint8_t v_pu_boxed_632_; lean_object* v_res_633_; 
v_pu_boxed_632_ = lean_unbox(v_pu_630_);
v_res_633_ = l_Lean_Compiler_LCNF_AlphaEqv_sortAlts(v_pu_boxed_632_, v_alts_631_);
return v_res_633_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_AlphaEqv_sortAlts_spec__0(lean_object* v_n_634_, lean_object* v_as_635_, size_t v_lo_636_, size_t v_hi_637_, size_t v_i_638_, size_t v_k_639_, lean_object* v_hli_640_, lean_object* v_hik_641_, lean_object* v_hkh_642_, lean_object* v_hhn_643_){
_start:
{
lean_object* v___x_644_; 
v___x_644_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_AlphaEqv_sortAlts_spec__0___redArg(v_as_635_, v_lo_636_, v_hi_637_, v_i_638_, v_k_639_);
return v___x_644_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_AlphaEqv_sortAlts_spec__0___boxed(lean_object* v_n_645_, lean_object* v_as_646_, lean_object* v_lo_647_, lean_object* v_hi_648_, lean_object* v_i_649_, lean_object* v_k_650_, lean_object* v_hli_651_, lean_object* v_hik_652_, lean_object* v_hkh_653_, lean_object* v_hhn_654_){
_start:
{
size_t v_lo_boxed_655_; size_t v_hi_boxed_656_; size_t v_i_boxed_657_; size_t v_k_boxed_658_; lean_object* v_res_659_; 
v_lo_boxed_655_ = lean_unbox_usize(v_lo_647_);
lean_dec(v_lo_647_);
v_hi_boxed_656_ = lean_unbox_usize(v_hi_648_);
lean_dec(v_hi_648_);
v_i_boxed_657_ = lean_unbox_usize(v_i_649_);
lean_dec(v_i_649_);
v_k_boxed_658_ = lean_unbox_usize(v_k_650_);
lean_dec(v_k_650_);
v_res_659_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Compiler_LCNF_AlphaEqv_sortAlts_spec__0(v_n_645_, v_as_646_, v_lo_boxed_655_, v_hi_boxed_656_, v_i_boxed_657_, v_k_boxed_658_, v_hli_651_, v_hik_652_, v_hkh_653_, v_hhn_654_);
lean_dec(v_n_645_);
return v_res_659_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Compiler_LCNF_AlphaEqv_eqv_spec__3(lean_object* v_x_660_, lean_object* v_x_661_){
_start:
{
if (!lean_is_scalar(v_x_660_))
{
if (!lean_is_scalar(v_x_661_))
{
lean_object* v_val_665_; lean_object* v_val_666_; uint8_t v___x_667_; 
v_val_665_ = lean_ctor_get(v_x_660_, 0);
v_val_666_ = lean_ctor_get(v_x_661_, 0);
v___x_667_ = lean_nat_dec_eq(v_val_665_, v_val_666_);
return v___x_667_;
}
else
{
uint8_t v___x_664_; 
v___x_664_ = 0;
return v___x_664_;
}
}
else
{
if (!lean_is_scalar(v_x_661_))
{
uint8_t v___x_663_; 
v___x_663_ = 0;
return v___x_663_;
}
else
{
uint8_t v___x_662_; 
v___x_662_ = 1;
return v___x_662_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Compiler_LCNF_AlphaEqv_eqv_spec__3___boxed(lean_object* v_x_668_, lean_object* v_x_669_){
_start:
{
uint8_t v_res_670_; lean_object* v_r_671_; 
v_res_670_ = l_instBEqOption_beq___at___00Lean_Compiler_LCNF_AlphaEqv_eqv_spec__3(v_x_668_, v_x_669_);
lean_dec(v_x_669_);
lean_dec(v_x_668_);
v_r_671_ = lean_box(v_res_670_);
return v_r_671_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_AlphaEqv_eqvAlts_spec__1(uint8_t v_pu_675_, lean_object* v_as_676_, size_t v_sz_677_, size_t v_i_678_, lean_object* v_b_679_, lean_object* v___y_680_){
_start:
{
lean_object* v_a_682_; uint8_t v___x_686_; 
v___x_686_ = lean_usize_dec_lt(v_i_678_, v_sz_677_);
if (v___x_686_ == 0)
{
return v_b_679_;
}
else
{
lean_object* v_snd_687_; lean_object* v___x_689_; uint8_t v_isShared_690_; uint8_t v_isSharedCheck_775_; 
v_snd_687_ = lean_ctor_get(v_b_679_, 1);
v_isSharedCheck_775_ = !lean_is_exclusive(v_b_679_);
if (v_isSharedCheck_775_ == 0)
{
lean_object* v_unused_776_; 
v_unused_776_ = lean_ctor_get(v_b_679_, 0);
lean_dec(v_unused_776_);
v___x_689_ = v_b_679_;
v_isShared_690_ = v_isSharedCheck_775_;
goto v_resetjp_688_;
}
else
{
lean_inc(v_snd_687_);
lean_dec(v_b_679_);
v___x_689_ = lean_box(0);
v_isShared_690_ = v_isSharedCheck_775_;
goto v_resetjp_688_;
}
v_resetjp_688_:
{
lean_object* v_array_691_; lean_object* v_start_692_; lean_object* v_stop_693_; lean_object* v___x_694_; uint8_t v___x_695_; 
v_array_691_ = lean_ctor_get(v_snd_687_, 0);
v_start_692_ = lean_ctor_get(v_snd_687_, 1);
v_stop_693_ = lean_ctor_get(v_snd_687_, 2);
v___x_694_ = lean_box(0);
v___x_695_ = lean_nat_dec_lt(v_start_692_, v_stop_693_);
if (v___x_695_ == 0)
{
lean_object* v___x_697_; 
if (v_isShared_690_ == 0)
{
lean_ctor_set(v___x_689_, 0, v___x_694_);
v___x_697_ = v___x_689_;
goto v_reusejp_696_;
}
else
{
lean_object* v_reuseFailAlloc_698_; 
v_reuseFailAlloc_698_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_698_, 0, v___x_694_);
lean_ctor_set(v_reuseFailAlloc_698_, 1, v_snd_687_);
v___x_697_ = v_reuseFailAlloc_698_;
goto v_reusejp_696_;
}
v_reusejp_696_:
{
return v___x_697_;
}
}
else
{
lean_object* v___x_700_; uint8_t v_isShared_701_; uint8_t v_isSharedCheck_771_; 
lean_inc(v_stop_693_);
lean_inc(v_start_692_);
lean_inc_ref(v_array_691_);
v_isSharedCheck_771_ = !lean_is_exclusive(v_snd_687_);
if (v_isSharedCheck_771_ == 0)
{
lean_object* v_unused_772_; lean_object* v_unused_773_; lean_object* v_unused_774_; 
v_unused_772_ = lean_ctor_get(v_snd_687_, 2);
lean_dec(v_unused_772_);
v_unused_773_ = lean_ctor_get(v_snd_687_, 1);
lean_dec(v_unused_773_);
v_unused_774_ = lean_ctor_get(v_snd_687_, 0);
lean_dec(v_unused_774_);
v___x_700_ = v_snd_687_;
v_isShared_701_ = v_isSharedCheck_771_;
goto v_resetjp_699_;
}
else
{
lean_dec(v_snd_687_);
v___x_700_ = lean_box(0);
v_isShared_701_ = v_isSharedCheck_771_;
goto v_resetjp_699_;
}
v_resetjp_699_:
{
lean_object* v_a_702_; lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___x_707_; 
v_a_702_ = lean_array_uget_borrowed(v_as_676_, v_i_678_);
v___x_703_ = lean_array_fget(v_array_691_, v_start_692_);
v___x_704_ = lean_unsigned_to_nat(1u);
v___x_705_ = lean_nat_add(v_start_692_, v___x_704_);
lean_dec(v_start_692_);
if (v_isShared_701_ == 0)
{
lean_ctor_set(v___x_700_, 1, v___x_705_);
v___x_707_ = v___x_700_;
goto v_reusejp_706_;
}
else
{
lean_object* v_reuseFailAlloc_770_; 
v_reuseFailAlloc_770_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_770_, 0, v_array_691_);
lean_ctor_set(v_reuseFailAlloc_770_, 1, v___x_705_);
lean_ctor_set(v_reuseFailAlloc_770_, 2, v_stop_693_);
v___x_707_ = v_reuseFailAlloc_770_;
goto v_reusejp_706_;
}
v_reusejp_706_:
{
uint8_t v___y_709_; 
switch(lean_obj_tag(v_a_702_))
{
case 0:
{
if (lean_obj_tag(v___x_703_) == 0)
{
lean_object* v_ctorName_718_; lean_object* v_params_719_; lean_object* v_code_720_; lean_object* v_ctorName_721_; lean_object* v_params_722_; lean_object* v_code_723_; uint8_t v___x_724_; 
v_ctorName_718_ = lean_ctor_get(v_a_702_, 0);
v_params_719_ = lean_ctor_get(v_a_702_, 1);
v_code_720_ = lean_ctor_get(v_a_702_, 2);
v_ctorName_721_ = lean_ctor_get(v___x_703_, 0);
lean_inc(v_ctorName_721_);
v_params_722_ = lean_ctor_get(v___x_703_, 1);
lean_inc_ref(v_params_722_);
v_code_723_ = lean_ctor_get(v___x_703_, 2);
lean_inc_ref(v_code_723_);
lean_dec_ref_known(v___x_703_, 3);
v___x_724_ = lean_name_eq(v_ctorName_718_, v_ctorName_721_);
lean_dec(v_ctorName_721_);
if (v___x_724_ == 0)
{
lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_727_; 
lean_dec_ref(v_code_723_);
lean_dec_ref(v_params_722_);
lean_del_object(v___x_689_);
v___x_725_ = lean_box(v___x_724_);
v___x_726_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_726_, 0, v___x_725_);
v___x_727_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_727_, 0, v___x_726_);
lean_ctor_set(v___x_727_, 1, v___x_707_);
return v___x_727_;
}
else
{
lean_object* v___x_728_; lean_object* v___x_729_; uint8_t v___x_730_; 
v___x_728_ = lean_array_get_size(v_params_722_);
v___x_729_ = lean_array_get_size(v_params_719_);
v___x_730_ = lean_nat_dec_eq(v___x_728_, v___x_729_);
if (v___x_730_ == 0)
{
lean_dec_ref(v_code_723_);
lean_dec_ref(v_params_722_);
v___y_709_ = v___x_730_;
goto v___jp_708_;
}
else
{
lean_object* v___x_731_; uint8_t v___x_732_; 
v___x_731_ = lean_unsigned_to_nat(0u);
lean_inc(v___y_680_);
lean_inc_ref(v_code_720_);
v___x_732_ = l___private_Lean_Compiler_LCNF_AlphaEqv_0__Lean_Compiler_LCNF_AlphaEqv_withParams_go___at___00Lean_Compiler_LCNF_AlphaEqv_eqvAlts_spec__0___redArg(v_pu_675_, v_code_720_, v_code_723_, v_params_719_, v_params_722_, v___x_731_, v___y_680_);
lean_dec_ref(v_params_722_);
if (v___x_732_ == 0)
{
v___y_709_ = v___x_732_;
goto v___jp_708_;
}
else
{
lean_object* v___x_733_; 
lean_del_object(v___x_689_);
v___x_733_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_733_, 0, v___x_694_);
lean_ctor_set(v___x_733_, 1, v___x_707_);
v_a_682_ = v___x_733_;
goto v___jp_681_;
}
}
}
}
else
{
lean_dec(v___x_703_);
lean_del_object(v___x_689_);
goto v___jp_715_;
}
}
case 1:
{
lean_del_object(v___x_689_);
if (lean_obj_tag(v___x_703_) == 1)
{
lean_object* v_info_734_; lean_object* v_code_735_; lean_object* v_info_736_; lean_object* v_code_737_; lean_object* v___x_739_; uint8_t v_isShared_740_; uint8_t v_isSharedCheck_756_; 
v_info_734_ = lean_ctor_get(v_a_702_, 0);
v_code_735_ = lean_ctor_get(v_a_702_, 1);
v_info_736_ = lean_ctor_get(v___x_703_, 0);
v_code_737_ = lean_ctor_get(v___x_703_, 1);
v_isSharedCheck_756_ = !lean_is_exclusive(v___x_703_);
if (v_isSharedCheck_756_ == 0)
{
v___x_739_ = v___x_703_;
v_isShared_740_ = v_isSharedCheck_756_;
goto v_resetjp_738_;
}
else
{
lean_inc(v_code_737_);
lean_inc(v_info_736_);
lean_dec(v___x_703_);
v___x_739_ = lean_box(0);
v_isShared_740_ = v_isSharedCheck_756_;
goto v_resetjp_738_;
}
v_resetjp_738_:
{
uint8_t v___x_741_; 
v___x_741_ = l_Lean_Compiler_LCNF_instBEqCtorInfo_beq(v_info_734_, v_info_736_);
lean_dec_ref(v_info_736_);
if (v___x_741_ == 0)
{
lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v___x_745_; 
lean_dec_ref(v_code_737_);
v___x_742_ = lean_box(v___x_741_);
v___x_743_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_743_, 0, v___x_742_);
if (v_isShared_740_ == 0)
{
lean_ctor_set_tag(v___x_739_, 0);
lean_ctor_set(v___x_739_, 1, v___x_707_);
lean_ctor_set(v___x_739_, 0, v___x_743_);
v___x_745_ = v___x_739_;
goto v_reusejp_744_;
}
else
{
lean_object* v_reuseFailAlloc_746_; 
v_reuseFailAlloc_746_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_746_, 0, v___x_743_);
lean_ctor_set(v_reuseFailAlloc_746_, 1, v___x_707_);
v___x_745_ = v_reuseFailAlloc_746_;
goto v_reusejp_744_;
}
v_reusejp_744_:
{
return v___x_745_;
}
}
else
{
uint8_t v___x_747_; 
lean_inc(v___y_680_);
lean_inc_ref(v_code_735_);
v___x_747_ = l_Lean_Compiler_LCNF_AlphaEqv_eqv(v_pu_675_, v_code_735_, v_code_737_, v___y_680_);
if (v___x_747_ == 0)
{
lean_object* v___x_748_; lean_object* v___x_749_; lean_object* v___x_751_; 
v___x_748_ = lean_box(v___x_747_);
v___x_749_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_749_, 0, v___x_748_);
if (v_isShared_740_ == 0)
{
lean_ctor_set_tag(v___x_739_, 0);
lean_ctor_set(v___x_739_, 1, v___x_707_);
lean_ctor_set(v___x_739_, 0, v___x_749_);
v___x_751_ = v___x_739_;
goto v_reusejp_750_;
}
else
{
lean_object* v_reuseFailAlloc_752_; 
v_reuseFailAlloc_752_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_752_, 0, v___x_749_);
lean_ctor_set(v_reuseFailAlloc_752_, 1, v___x_707_);
v___x_751_ = v_reuseFailAlloc_752_;
goto v_reusejp_750_;
}
v_reusejp_750_:
{
return v___x_751_;
}
}
else
{
lean_object* v___x_754_; 
if (v_isShared_740_ == 0)
{
lean_ctor_set_tag(v___x_739_, 0);
lean_ctor_set(v___x_739_, 1, v___x_707_);
lean_ctor_set(v___x_739_, 0, v___x_694_);
v___x_754_ = v___x_739_;
goto v_reusejp_753_;
}
else
{
lean_object* v_reuseFailAlloc_755_; 
v_reuseFailAlloc_755_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_755_, 0, v___x_694_);
lean_ctor_set(v_reuseFailAlloc_755_, 1, v___x_707_);
v___x_754_ = v_reuseFailAlloc_755_;
goto v_reusejp_753_;
}
v_reusejp_753_:
{
v_a_682_ = v___x_754_;
goto v___jp_681_;
}
}
}
}
}
else
{
lean_dec(v___x_703_);
goto v___jp_715_;
}
}
case 2:
{
lean_del_object(v___x_689_);
if (lean_obj_tag(v___x_703_) == 2)
{
lean_object* v_code_757_; lean_object* v_code_758_; lean_object* v___x_760_; uint8_t v_isShared_761_; uint8_t v_isSharedCheck_769_; 
v_code_757_ = lean_ctor_get(v_a_702_, 0);
v_code_758_ = lean_ctor_get(v___x_703_, 0);
v_isSharedCheck_769_ = !lean_is_exclusive(v___x_703_);
if (v_isSharedCheck_769_ == 0)
{
v___x_760_ = v___x_703_;
v_isShared_761_ = v_isSharedCheck_769_;
goto v_resetjp_759_;
}
else
{
lean_inc(v_code_758_);
lean_dec(v___x_703_);
v___x_760_ = lean_box(0);
v_isShared_761_ = v_isSharedCheck_769_;
goto v_resetjp_759_;
}
v_resetjp_759_:
{
uint8_t v___x_762_; 
lean_inc(v___y_680_);
lean_inc_ref(v_code_757_);
v___x_762_ = l_Lean_Compiler_LCNF_AlphaEqv_eqv(v_pu_675_, v_code_757_, v_code_758_, v___y_680_);
if (v___x_762_ == 0)
{
lean_object* v___x_763_; lean_object* v___x_765_; 
v___x_763_ = lean_box(v___x_762_);
if (v_isShared_761_ == 0)
{
lean_ctor_set_tag(v___x_760_, 1);
lean_ctor_set(v___x_760_, 0, v___x_763_);
v___x_765_ = v___x_760_;
goto v_reusejp_764_;
}
else
{
lean_object* v_reuseFailAlloc_767_; 
v_reuseFailAlloc_767_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_767_, 0, v___x_763_);
v___x_765_ = v_reuseFailAlloc_767_;
goto v_reusejp_764_;
}
v_reusejp_764_:
{
lean_object* v___x_766_; 
v___x_766_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_766_, 0, v___x_765_);
lean_ctor_set(v___x_766_, 1, v___x_707_);
return v___x_766_;
}
}
else
{
lean_object* v___x_768_; 
lean_del_object(v___x_760_);
v___x_768_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_768_, 0, v___x_694_);
lean_ctor_set(v___x_768_, 1, v___x_707_);
v_a_682_ = v___x_768_;
goto v___jp_681_;
}
}
}
else
{
lean_dec(v___x_703_);
goto v___jp_715_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_708_:
{
lean_object* v___x_710_; lean_object* v___x_711_; lean_object* v___x_713_; 
v___x_710_ = lean_box(v___y_709_);
v___x_711_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_711_, 0, v___x_710_);
if (v_isShared_690_ == 0)
{
lean_ctor_set(v___x_689_, 1, v___x_707_);
lean_ctor_set(v___x_689_, 0, v___x_711_);
v___x_713_ = v___x_689_;
goto v_reusejp_712_;
}
else
{
lean_object* v_reuseFailAlloc_714_; 
v_reuseFailAlloc_714_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_714_, 0, v___x_711_);
lean_ctor_set(v_reuseFailAlloc_714_, 1, v___x_707_);
v___x_713_ = v_reuseFailAlloc_714_;
goto v_reusejp_712_;
}
v_reusejp_712_:
{
return v___x_713_;
}
}
v___jp_715_:
{
lean_object* v___x_716_; lean_object* v___x_717_; 
v___x_716_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_AlphaEqv_eqvAlts_spec__1___closed__0));
v___x_717_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_717_, 0, v___x_716_);
lean_ctor_set(v___x_717_, 1, v___x_707_);
return v___x_717_;
}
}
}
}
}
}
v___jp_681_:
{
size_t v___x_683_; size_t v___x_684_; 
v___x_683_ = ((size_t)1ULL);
v___x_684_ = lean_usize_add(v_i_678_, v___x_683_);
v_i_678_ = v___x_684_;
v_b_679_ = v_a_682_;
goto _start;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_AlphaEqv_eqvAlts(uint8_t v_pu_777_, lean_object* v_alts_u2081_778_, lean_object* v_alts_u2082_779_, lean_object* v_a_780_){
_start:
{
lean_object* v___x_781_; lean_object* v___x_782_; uint8_t v___x_783_; 
v___x_781_ = lean_array_get_size(v_alts_u2081_778_);
v___x_782_ = lean_array_get_size(v_alts_u2082_779_);
v___x_783_ = lean_nat_dec_eq(v___x_781_, v___x_782_);
if (v___x_783_ == 0)
{
lean_dec_ref(v_alts_u2082_779_);
lean_dec_ref(v_alts_u2081_778_);
return v___x_783_;
}
else
{
lean_object* v_alts_u2081_784_; lean_object* v_alts_u2082_785_; lean_object* v___x_786_; lean_object* v___x_787_; lean_object* v___x_788_; lean_object* v___x_789_; lean_object* v___x_790_; size_t v_sz_791_; size_t v___x_792_; lean_object* v___x_793_; lean_object* v_fst_794_; 
v_alts_u2081_784_ = l_Lean_Compiler_LCNF_AlphaEqv_sortAlts___redArg(v_alts_u2081_778_);
v_alts_u2082_785_ = l_Lean_Compiler_LCNF_AlphaEqv_sortAlts___redArg(v_alts_u2082_779_);
v___x_786_ = lean_unsigned_to_nat(0u);
v___x_787_ = lean_array_get_size(v_alts_u2082_785_);
v___x_788_ = l_Array_toSubarray___redArg(v_alts_u2082_785_, v___x_786_, v___x_787_);
v___x_789_ = lean_box(0);
v___x_790_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_790_, 0, v___x_789_);
lean_ctor_set(v___x_790_, 1, v___x_788_);
v_sz_791_ = lean_array_size(v_alts_u2081_784_);
v___x_792_ = ((size_t)0ULL);
v___x_793_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_AlphaEqv_eqvAlts_spec__1(v_pu_777_, v_alts_u2081_784_, v_sz_791_, v___x_792_, v___x_790_, v_a_780_);
lean_dec_ref(v_alts_u2081_784_);
v_fst_794_ = lean_ctor_get(v___x_793_, 0);
lean_inc(v_fst_794_);
lean_dec_ref(v___x_793_);
if (!lean_is_scalar(v_fst_794_))
{
lean_object* v_val_795_; uint8_t v___x_796_; 
v_val_795_ = lean_ctor_get(v_fst_794_, 0);
lean_inc(v_val_795_);
lean_dec_ref_known(v_fst_794_, 1);
v___x_796_ = lean_unbox(v_val_795_);
lean_dec(v_val_795_);
return v___x_796_;
}
else
{
return v___x_783_;
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_AlphaEqv_eqv(uint8_t v_pu_797_, lean_object* v_code_u2081_798_, lean_object* v_code_u2082_799_, lean_object* v_a_800_){
_start:
{
switch(lean_ptr_tag(v_code_u2081_798_))
{
case 0:
{
if (lean_ptr_tag(v_code_u2082_799_) == 0)
{
lean_object* v_decl_801_; lean_object* v_decl_802_; lean_object* v_k_803_; lean_object* v_k_804_; lean_object* v_fvarId_805_; lean_object* v_type_806_; lean_object* v_value_807_; lean_object* v_fvarId_808_; lean_object* v_type_809_; lean_object* v_value_810_; uint8_t v___x_811_; 
v_decl_801_ = lean_ctor_get(v_code_u2081_798_, 0);
lean_inc_ref(v_decl_801_);
v_decl_802_ = lean_ctor_get(v_code_u2082_799_, 0);
lean_inc_ref(v_decl_802_);
v_k_803_ = lean_ctor_get(v_code_u2081_798_, 1);
lean_inc_ref(v_k_803_);
lean_dec_ref_known(v_code_u2081_798_, 2);
v_k_804_ = lean_ctor_get(v_code_u2082_799_, 1);
lean_inc_ref(v_k_804_);
lean_dec_ref_known(v_code_u2082_799_, 2);
v_fvarId_805_ = lean_ctor_get(v_decl_801_, 0);
lean_inc(v_fvarId_805_);
v_type_806_ = lean_ctor_get(v_decl_801_, 2);
lean_inc_ref(v_type_806_);
v_value_807_ = lean_ctor_get(v_decl_801_, 3);
lean_inc(v_value_807_);
lean_dec_ref(v_decl_801_);
v_fvarId_808_ = lean_ctor_get(v_decl_802_, 0);
lean_inc(v_fvarId_808_);
v_type_809_ = lean_ctor_get(v_decl_802_, 2);
lean_inc_ref(v_type_809_);
v_value_810_ = lean_ctor_get(v_decl_802_, 3);
lean_inc(v_value_810_);
lean_dec_ref(v_decl_802_);
v___x_811_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvType(v_type_806_, v_type_809_, v_a_800_);
lean_dec_ref(v_type_809_);
lean_dec_ref(v_type_806_);
if (v___x_811_ == 0)
{
lean_dec(v_value_810_);
lean_dec(v_fvarId_808_);
lean_dec(v_value_807_);
lean_dec(v_fvarId_805_);
lean_dec_ref(v_k_804_);
lean_dec_ref(v_k_803_);
lean_dec(v_a_800_);
return v___x_811_;
}
else
{
uint8_t v___x_812_; 
v___x_812_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvLetValue(v_pu_797_, v_value_807_, v_value_810_, v_a_800_);
lean_dec(v_value_807_);
if (v___x_812_ == 0)
{
lean_dec(v_fvarId_808_);
lean_dec(v_fvarId_805_);
lean_dec_ref(v_k_804_);
lean_dec_ref(v_k_803_);
lean_dec(v_a_800_);
return v___x_812_;
}
else
{
lean_object* v___x_813_; 
v___x_813_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_808_, v_fvarId_805_, v_a_800_);
v_code_u2081_798_ = v_k_803_;
v_code_u2082_799_ = v_k_804_;
v_a_800_ = v___x_813_;
goto _start;
}
}
}
else
{
uint8_t v___x_815_; 
lean_dec_ref_known(v_code_u2081_798_, 2);
lean_dec(v_a_800_);
lean_dec_ref(v_code_u2082_799_);
v___x_815_ = 0;
return v___x_815_;
}
}
case 1:
{
if (lean_ptr_tag(v_code_u2082_799_) == 1)
{
lean_object* v_decl_816_; lean_object* v_decl_817_; lean_object* v_k_818_; lean_object* v_k_819_; lean_object* v_fvarId_820_; lean_object* v_params_821_; lean_object* v_type_822_; lean_object* v_value_823_; lean_object* v_fvarId_824_; lean_object* v_params_825_; lean_object* v_type_826_; lean_object* v_value_827_; uint8_t v___x_828_; 
v_decl_816_ = lean_ctor_get(v_code_u2081_798_, 0);
lean_inc_ref(v_decl_816_);
v_decl_817_ = lean_ctor_get(v_code_u2082_799_, 0);
lean_inc_ref(v_decl_817_);
v_k_818_ = lean_ctor_get(v_code_u2081_798_, 1);
lean_inc_ref(v_k_818_);
lean_dec_ref_known(v_code_u2081_798_, 2);
v_k_819_ = lean_ctor_get(v_code_u2082_799_, 1);
lean_inc_ref(v_k_819_);
lean_dec_ref_known(v_code_u2082_799_, 2);
v_fvarId_820_ = lean_ctor_get(v_decl_816_, 0);
lean_inc(v_fvarId_820_);
v_params_821_ = lean_ctor_get(v_decl_816_, 2);
lean_inc_ref(v_params_821_);
v_type_822_ = lean_ctor_get(v_decl_816_, 3);
lean_inc_ref(v_type_822_);
v_value_823_ = lean_ctor_get(v_decl_816_, 4);
lean_inc_ref(v_value_823_);
lean_dec_ref(v_decl_816_);
v_fvarId_824_ = lean_ctor_get(v_decl_817_, 0);
lean_inc(v_fvarId_824_);
v_params_825_ = lean_ctor_get(v_decl_817_, 2);
lean_inc_ref(v_params_825_);
v_type_826_ = lean_ctor_get(v_decl_817_, 3);
lean_inc_ref(v_type_826_);
v_value_827_ = lean_ctor_get(v_decl_817_, 4);
lean_inc_ref(v_value_827_);
lean_dec_ref(v_decl_817_);
v___x_828_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvType(v_type_822_, v_type_826_, v_a_800_);
lean_dec_ref(v_type_826_);
lean_dec_ref(v_type_822_);
if (v___x_828_ == 0)
{
lean_dec_ref(v_value_827_);
lean_dec_ref(v_params_825_);
lean_dec(v_fvarId_824_);
lean_dec_ref(v_value_823_);
lean_dec_ref(v_params_821_);
lean_dec(v_fvarId_820_);
lean_dec_ref(v_k_819_);
lean_dec_ref(v_k_818_);
lean_dec(v_a_800_);
return v___x_828_;
}
else
{
lean_object* v___x_829_; lean_object* v___x_830_; uint8_t v___x_831_; 
v___x_829_ = lean_array_get_size(v_params_825_);
v___x_830_ = lean_array_get_size(v_params_821_);
v___x_831_ = lean_nat_dec_eq(v___x_829_, v___x_830_);
if (v___x_831_ == 0)
{
lean_dec_ref(v_value_827_);
lean_dec_ref(v_params_825_);
lean_dec(v_fvarId_824_);
lean_dec_ref(v_value_823_);
lean_dec_ref(v_params_821_);
lean_dec(v_fvarId_820_);
lean_dec_ref(v_k_819_);
lean_dec_ref(v_k_818_);
lean_dec(v_a_800_);
return v___x_831_;
}
else
{
lean_object* v___x_832_; uint8_t v___x_833_; 
v___x_832_ = lean_unsigned_to_nat(0u);
lean_inc(v_a_800_);
v___x_833_ = l___private_Lean_Compiler_LCNF_AlphaEqv_0__Lean_Compiler_LCNF_AlphaEqv_withParams_go___at___00Lean_Compiler_LCNF_AlphaEqv_eqvAlts_spec__0___redArg(v_pu_797_, v_value_823_, v_value_827_, v_params_821_, v_params_825_, v___x_832_, v_a_800_);
lean_dec_ref(v_params_825_);
lean_dec_ref(v_params_821_);
if (v___x_833_ == 0)
{
lean_dec(v_fvarId_824_);
lean_dec(v_fvarId_820_);
lean_dec_ref(v_k_819_);
lean_dec_ref(v_k_818_);
lean_dec(v_a_800_);
return v___x_833_;
}
else
{
lean_object* v___x_834_; 
v___x_834_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_824_, v_fvarId_820_, v_a_800_);
v_code_u2081_798_ = v_k_818_;
v_code_u2082_799_ = v_k_819_;
v_a_800_ = v___x_834_;
goto _start;
}
}
}
}
else
{
uint8_t v___x_836_; 
lean_dec_ref_known(v_code_u2081_798_, 2);
lean_dec(v_a_800_);
lean_dec_ref(v_code_u2082_799_);
v___x_836_ = 0;
return v___x_836_;
}
}
case 2:
{
if (lean_ptr_tag(v_code_u2082_799_) == 2)
{
lean_object* v_decl_837_; lean_object* v_decl_838_; lean_object* v_k_839_; lean_object* v_k_840_; lean_object* v_fvarId_841_; lean_object* v_params_842_; lean_object* v_type_843_; lean_object* v_value_844_; lean_object* v_fvarId_845_; lean_object* v_params_846_; lean_object* v_type_847_; lean_object* v_value_848_; uint8_t v___x_849_; 
v_decl_837_ = lean_ctor_get(v_code_u2081_798_, 0);
lean_inc_ref(v_decl_837_);
v_decl_838_ = lean_ctor_get(v_code_u2082_799_, 0);
lean_inc_ref(v_decl_838_);
v_k_839_ = lean_ctor_get(v_code_u2081_798_, 1);
lean_inc_ref(v_k_839_);
lean_dec_ref_known(v_code_u2081_798_, 2);
v_k_840_ = lean_ctor_get(v_code_u2082_799_, 1);
lean_inc_ref(v_k_840_);
lean_dec_ref_known(v_code_u2082_799_, 2);
v_fvarId_841_ = lean_ctor_get(v_decl_837_, 0);
lean_inc(v_fvarId_841_);
v_params_842_ = lean_ctor_get(v_decl_837_, 2);
lean_inc_ref(v_params_842_);
v_type_843_ = lean_ctor_get(v_decl_837_, 3);
lean_inc_ref(v_type_843_);
v_value_844_ = lean_ctor_get(v_decl_837_, 4);
lean_inc_ref(v_value_844_);
lean_dec_ref(v_decl_837_);
v_fvarId_845_ = lean_ctor_get(v_decl_838_, 0);
lean_inc(v_fvarId_845_);
v_params_846_ = lean_ctor_get(v_decl_838_, 2);
lean_inc_ref(v_params_846_);
v_type_847_ = lean_ctor_get(v_decl_838_, 3);
lean_inc_ref(v_type_847_);
v_value_848_ = lean_ctor_get(v_decl_838_, 4);
lean_inc_ref(v_value_848_);
lean_dec_ref(v_decl_838_);
v___x_849_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvType(v_type_843_, v_type_847_, v_a_800_);
lean_dec_ref(v_type_847_);
lean_dec_ref(v_type_843_);
if (v___x_849_ == 0)
{
lean_dec_ref(v_value_848_);
lean_dec_ref(v_params_846_);
lean_dec(v_fvarId_845_);
lean_dec_ref(v_value_844_);
lean_dec_ref(v_params_842_);
lean_dec(v_fvarId_841_);
lean_dec_ref(v_k_840_);
lean_dec_ref(v_k_839_);
lean_dec(v_a_800_);
return v___x_849_;
}
else
{
lean_object* v___x_850_; lean_object* v___x_851_; uint8_t v___x_852_; 
v___x_850_ = lean_array_get_size(v_params_846_);
v___x_851_ = lean_array_get_size(v_params_842_);
v___x_852_ = lean_nat_dec_eq(v___x_850_, v___x_851_);
if (v___x_852_ == 0)
{
lean_dec_ref(v_value_848_);
lean_dec_ref(v_params_846_);
lean_dec(v_fvarId_845_);
lean_dec_ref(v_value_844_);
lean_dec_ref(v_params_842_);
lean_dec(v_fvarId_841_);
lean_dec_ref(v_k_840_);
lean_dec_ref(v_k_839_);
lean_dec(v_a_800_);
return v___x_852_;
}
else
{
lean_object* v___x_853_; uint8_t v___x_854_; 
v___x_853_ = lean_unsigned_to_nat(0u);
lean_inc(v_a_800_);
v___x_854_ = l___private_Lean_Compiler_LCNF_AlphaEqv_0__Lean_Compiler_LCNF_AlphaEqv_withParams_go___at___00Lean_Compiler_LCNF_AlphaEqv_eqvAlts_spec__0___redArg(v_pu_797_, v_value_844_, v_value_848_, v_params_842_, v_params_846_, v___x_853_, v_a_800_);
lean_dec_ref(v_params_846_);
lean_dec_ref(v_params_842_);
if (v___x_854_ == 0)
{
lean_dec(v_fvarId_845_);
lean_dec(v_fvarId_841_);
lean_dec_ref(v_k_840_);
lean_dec_ref(v_k_839_);
lean_dec(v_a_800_);
return v___x_854_;
}
else
{
lean_object* v___x_855_; 
v___x_855_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_845_, v_fvarId_841_, v_a_800_);
v_code_u2081_798_ = v_k_839_;
v_code_u2082_799_ = v_k_840_;
v_a_800_ = v___x_855_;
goto _start;
}
}
}
}
else
{
uint8_t v___x_857_; 
lean_dec_ref_known(v_code_u2081_798_, 2);
lean_dec(v_a_800_);
lean_dec_ref(v_code_u2082_799_);
v___x_857_ = 0;
return v___x_857_;
}
}
case 3:
{
if (lean_ptr_tag(v_code_u2082_799_) == 3)
{
lean_object* v_fvarId_858_; lean_object* v_args_859_; lean_object* v_fvarId_860_; lean_object* v_args_861_; uint8_t v___x_862_; 
v_fvarId_858_ = lean_ctor_get(v_code_u2081_798_, 0);
lean_inc(v_fvarId_858_);
v_args_859_ = lean_ctor_get(v_code_u2081_798_, 1);
lean_inc_ref(v_args_859_);
lean_dec_ref_known(v_code_u2081_798_, 2);
v_fvarId_860_ = lean_ctor_get(v_code_u2082_799_, 0);
lean_inc(v_fvarId_860_);
v_args_861_ = lean_ctor_get(v_code_u2082_799_, 1);
lean_inc_ref(v_args_861_);
lean_dec_ref_known(v_code_u2082_799_, 2);
v___x_862_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvFVar(v_fvarId_858_, v_fvarId_860_, v_a_800_);
lean_dec(v_fvarId_860_);
lean_dec(v_fvarId_858_);
if (v___x_862_ == 0)
{
lean_dec_ref(v_args_861_);
lean_dec_ref(v_args_859_);
lean_dec(v_a_800_);
return v___x_862_;
}
else
{
uint8_t v___x_863_; 
v___x_863_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvArgs(v_pu_797_, v_args_859_, v_args_861_, v_a_800_);
lean_dec(v_a_800_);
lean_dec_ref(v_args_859_);
return v___x_863_;
}
}
else
{
uint8_t v___x_864_; 
lean_dec_ref_known(v_code_u2081_798_, 2);
lean_dec(v_a_800_);
lean_dec_ref(v_code_u2082_799_);
v___x_864_ = 0;
return v___x_864_;
}
}
case 4:
{
if (lean_ptr_tag(v_code_u2082_799_) == 4)
{
lean_object* v_cases_865_; lean_object* v_cases_866_; lean_object* v_resultType_867_; lean_object* v_discr_868_; lean_object* v_alts_869_; lean_object* v_resultType_870_; lean_object* v_discr_871_; lean_object* v_alts_872_; uint8_t v___x_873_; 
v_cases_865_ = lean_ctor_get(v_code_u2081_798_, 0);
lean_inc_ref(v_cases_865_);
lean_dec_ref_known(v_code_u2081_798_, 1);
v_cases_866_ = lean_ctor_get(v_code_u2082_799_, 0);
lean_inc_ref(v_cases_866_);
lean_dec_ref_known(v_code_u2082_799_, 1);
v_resultType_867_ = lean_ctor_get(v_cases_865_, 1);
lean_inc_ref(v_resultType_867_);
v_discr_868_ = lean_ctor_get(v_cases_865_, 2);
lean_inc(v_discr_868_);
v_alts_869_ = lean_ctor_get(v_cases_865_, 3);
lean_inc_ref(v_alts_869_);
lean_dec_ref(v_cases_865_);
v_resultType_870_ = lean_ctor_get(v_cases_866_, 1);
lean_inc_ref(v_resultType_870_);
v_discr_871_ = lean_ctor_get(v_cases_866_, 2);
lean_inc(v_discr_871_);
v_alts_872_ = lean_ctor_get(v_cases_866_, 3);
lean_inc_ref(v_alts_872_);
lean_dec_ref(v_cases_866_);
v___x_873_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvFVar(v_discr_868_, v_discr_871_, v_a_800_);
lean_dec(v_discr_871_);
lean_dec(v_discr_868_);
if (v___x_873_ == 0)
{
lean_dec_ref(v_alts_872_);
lean_dec_ref(v_resultType_870_);
lean_dec_ref(v_alts_869_);
lean_dec_ref(v_resultType_867_);
lean_dec(v_a_800_);
return v___x_873_;
}
else
{
uint8_t v___x_874_; 
v___x_874_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvType(v_resultType_867_, v_resultType_870_, v_a_800_);
lean_dec_ref(v_resultType_870_);
lean_dec_ref(v_resultType_867_);
if (v___x_874_ == 0)
{
lean_dec_ref(v_alts_872_);
lean_dec_ref(v_alts_869_);
lean_dec(v_a_800_);
return v___x_874_;
}
else
{
uint8_t v___x_875_; 
v___x_875_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvAlts(v_pu_797_, v_alts_869_, v_alts_872_, v_a_800_);
lean_dec(v_a_800_);
return v___x_875_;
}
}
}
else
{
uint8_t v___x_876_; 
lean_dec_ref_known(v_code_u2081_798_, 1);
lean_dec(v_a_800_);
lean_dec_ref(v_code_u2082_799_);
v___x_876_ = 0;
return v___x_876_;
}
}
case 5:
{
if (lean_ptr_tag(v_code_u2082_799_) == 5)
{
lean_object* v_fvarId_877_; lean_object* v_fvarId_878_; uint8_t v___x_879_; 
v_fvarId_877_ = lean_ctor_get(v_code_u2081_798_, 0);
lean_inc(v_fvarId_877_);
lean_dec_ref_known(v_code_u2081_798_, 1);
v_fvarId_878_ = lean_ctor_get(v_code_u2082_799_, 0);
lean_inc(v_fvarId_878_);
lean_dec_ref_known(v_code_u2082_799_, 1);
v___x_879_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvFVar(v_fvarId_877_, v_fvarId_878_, v_a_800_);
lean_dec(v_a_800_);
lean_dec(v_fvarId_878_);
lean_dec(v_fvarId_877_);
return v___x_879_;
}
else
{
uint8_t v___x_880_; 
lean_dec_ref_known(v_code_u2081_798_, 1);
lean_dec(v_a_800_);
lean_dec_ref(v_code_u2082_799_);
v___x_880_ = 0;
return v___x_880_;
}
}
case 6:
{
if (lean_ptr_tag(v_code_u2082_799_) == 6)
{
lean_object* v_type_881_; lean_object* v_type_882_; uint8_t v___x_883_; 
v_type_881_ = lean_ctor_get(v_code_u2081_798_, 0);
lean_inc_ref(v_type_881_);
lean_dec_ref_known(v_code_u2081_798_, 1);
v_type_882_ = lean_ctor_get(v_code_u2082_799_, 0);
lean_inc_ref(v_type_882_);
lean_dec_ref_known(v_code_u2082_799_, 1);
v___x_883_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvType(v_type_881_, v_type_882_, v_a_800_);
lean_dec(v_a_800_);
lean_dec_ref(v_type_882_);
lean_dec_ref(v_type_881_);
return v___x_883_;
}
else
{
uint8_t v___x_884_; 
lean_dec_ref_known(v_code_u2081_798_, 1);
lean_dec(v_a_800_);
lean_dec_ref(v_code_u2082_799_);
v___x_884_ = 0;
return v___x_884_;
}
}
case 7:
{
if (lean_ptr_tag(v_code_u2082_799_) == 7)
{
lean_object* v_fvarId_885_; lean_object* v_i_886_; lean_object* v_y_887_; lean_object* v_k_888_; lean_object* v_fvarId_889_; lean_object* v_i_890_; lean_object* v_y_891_; lean_object* v_k_892_; uint8_t v___x_893_; 
v_fvarId_885_ = lean_ctor_get(v_code_u2081_798_, 0);
lean_inc(v_fvarId_885_);
v_i_886_ = lean_ctor_get(v_code_u2081_798_, 1);
lean_inc(v_i_886_);
v_y_887_ = lean_ctor_get(v_code_u2081_798_, 2);
lean_inc(v_y_887_);
v_k_888_ = lean_ctor_get(v_code_u2081_798_, 3);
lean_inc_ref(v_k_888_);
lean_dec_ref_known(v_code_u2081_798_, 4);
v_fvarId_889_ = lean_ctor_get(v_code_u2082_799_, 0);
lean_inc(v_fvarId_889_);
v_i_890_ = lean_ctor_get(v_code_u2082_799_, 1);
lean_inc(v_i_890_);
v_y_891_ = lean_ctor_get(v_code_u2082_799_, 2);
lean_inc(v_y_891_);
v_k_892_ = lean_ctor_get(v_code_u2082_799_, 3);
lean_inc_ref(v_k_892_);
lean_dec_ref_known(v_code_u2082_799_, 4);
v___x_893_ = lean_nat_dec_eq(v_i_886_, v_i_890_);
lean_dec(v_i_890_);
lean_dec(v_i_886_);
if (v___x_893_ == 0)
{
lean_dec_ref(v_k_892_);
lean_dec(v_y_891_);
lean_dec(v_fvarId_889_);
lean_dec_ref(v_k_888_);
lean_dec(v_y_887_);
lean_dec(v_fvarId_885_);
lean_dec(v_a_800_);
return v___x_893_;
}
else
{
uint8_t v___x_894_; 
v___x_894_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvFVar(v_fvarId_885_, v_fvarId_889_, v_a_800_);
lean_dec(v_fvarId_889_);
lean_dec(v_fvarId_885_);
if (v___x_894_ == 0)
{
lean_dec_ref(v_k_892_);
lean_dec(v_y_891_);
lean_dec_ref(v_k_888_);
lean_dec(v_y_887_);
lean_dec(v_a_800_);
return v___x_894_;
}
else
{
uint8_t v___x_895_; 
v___x_895_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvArg___redArg(v_y_887_, v_y_891_, v_a_800_);
lean_dec(v_y_891_);
lean_dec(v_y_887_);
if (v___x_895_ == 0)
{
lean_dec_ref(v_k_892_);
lean_dec_ref(v_k_888_);
lean_dec(v_a_800_);
return v___x_895_;
}
else
{
v_code_u2081_798_ = v_k_888_;
v_code_u2082_799_ = v_k_892_;
goto _start;
}
}
}
}
else
{
uint8_t v___x_897_; 
lean_dec_ref_known(v_code_u2081_798_, 4);
lean_dec(v_a_800_);
lean_dec_ref(v_code_u2082_799_);
v___x_897_ = 0;
return v___x_897_;
}
}
case 8:
{
if (lean_ptr_tag(v_code_u2082_799_) == 8)
{
lean_object* v_fvarId_898_; lean_object* v_i_899_; lean_object* v_y_900_; lean_object* v_k_901_; lean_object* v_fvarId_902_; lean_object* v_i_903_; lean_object* v_y_904_; lean_object* v_k_905_; uint8_t v___x_906_; 
v_fvarId_898_ = lean_ctor_get(v_code_u2081_798_, 0);
lean_inc(v_fvarId_898_);
v_i_899_ = lean_ctor_get(v_code_u2081_798_, 1);
lean_inc(v_i_899_);
v_y_900_ = lean_ctor_get(v_code_u2081_798_, 2);
lean_inc(v_y_900_);
v_k_901_ = lean_ctor_get(v_code_u2081_798_, 3);
lean_inc_ref(v_k_901_);
lean_dec_ref_known(v_code_u2081_798_, 4);
v_fvarId_902_ = lean_ctor_get(v_code_u2082_799_, 0);
lean_inc(v_fvarId_902_);
v_i_903_ = lean_ctor_get(v_code_u2082_799_, 1);
lean_inc(v_i_903_);
v_y_904_ = lean_ctor_get(v_code_u2082_799_, 2);
lean_inc(v_y_904_);
v_k_905_ = lean_ctor_get(v_code_u2082_799_, 3);
lean_inc_ref(v_k_905_);
lean_dec_ref_known(v_code_u2082_799_, 4);
v___x_906_ = lean_nat_dec_eq(v_i_899_, v_i_903_);
lean_dec(v_i_903_);
lean_dec(v_i_899_);
if (v___x_906_ == 0)
{
lean_dec_ref(v_k_905_);
lean_dec(v_y_904_);
lean_dec(v_fvarId_902_);
lean_dec_ref(v_k_901_);
lean_dec(v_y_900_);
lean_dec(v_fvarId_898_);
lean_dec(v_a_800_);
return v___x_906_;
}
else
{
uint8_t v___x_907_; 
v___x_907_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvFVar(v_fvarId_898_, v_fvarId_902_, v_a_800_);
lean_dec(v_fvarId_902_);
lean_dec(v_fvarId_898_);
if (v___x_907_ == 0)
{
lean_dec_ref(v_k_905_);
lean_dec(v_y_904_);
lean_dec_ref(v_k_901_);
lean_dec(v_y_900_);
lean_dec(v_a_800_);
return v___x_907_;
}
else
{
uint8_t v___x_908_; 
v___x_908_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvFVar(v_y_900_, v_y_904_, v_a_800_);
lean_dec(v_y_904_);
lean_dec(v_y_900_);
if (v___x_908_ == 0)
{
lean_dec_ref(v_k_905_);
lean_dec_ref(v_k_901_);
lean_dec(v_a_800_);
return v___x_908_;
}
else
{
v_code_u2081_798_ = v_k_901_;
v_code_u2082_799_ = v_k_905_;
goto _start;
}
}
}
}
else
{
uint8_t v___x_910_; 
lean_dec_ref_known(v_code_u2081_798_, 4);
lean_dec(v_a_800_);
lean_dec_ref(v_code_u2082_799_);
v___x_910_ = 0;
return v___x_910_;
}
}
case 9:
{
if (lean_ptr_tag(v_code_u2082_799_) == 9)
{
lean_object* v_fvarId_911_; lean_object* v_i_912_; lean_object* v_offset_913_; lean_object* v_y_914_; lean_object* v_ty_915_; lean_object* v_k_916_; lean_object* v_fvarId_917_; lean_object* v_i_918_; lean_object* v_offset_919_; lean_object* v_y_920_; lean_object* v_ty_921_; lean_object* v_k_922_; uint8_t v___x_923_; 
v_fvarId_911_ = lean_ctor_get(v_code_u2081_798_, 0);
lean_inc(v_fvarId_911_);
v_i_912_ = lean_ctor_get(v_code_u2081_798_, 1);
lean_inc(v_i_912_);
v_offset_913_ = lean_ctor_get(v_code_u2081_798_, 2);
lean_inc(v_offset_913_);
v_y_914_ = lean_ctor_get(v_code_u2081_798_, 3);
lean_inc(v_y_914_);
v_ty_915_ = lean_ctor_get(v_code_u2081_798_, 4);
lean_inc_ref(v_ty_915_);
v_k_916_ = lean_ctor_get(v_code_u2081_798_, 5);
lean_inc_ref(v_k_916_);
lean_dec_ref_known(v_code_u2081_798_, 6);
v_fvarId_917_ = lean_ctor_get(v_code_u2082_799_, 0);
lean_inc(v_fvarId_917_);
v_i_918_ = lean_ctor_get(v_code_u2082_799_, 1);
lean_inc(v_i_918_);
v_offset_919_ = lean_ctor_get(v_code_u2082_799_, 2);
lean_inc(v_offset_919_);
v_y_920_ = lean_ctor_get(v_code_u2082_799_, 3);
lean_inc(v_y_920_);
v_ty_921_ = lean_ctor_get(v_code_u2082_799_, 4);
lean_inc_ref(v_ty_921_);
v_k_922_ = lean_ctor_get(v_code_u2082_799_, 5);
lean_inc_ref(v_k_922_);
lean_dec_ref_known(v_code_u2082_799_, 6);
v___x_923_ = lean_nat_dec_eq(v_i_912_, v_i_918_);
lean_dec(v_i_918_);
lean_dec(v_i_912_);
if (v___x_923_ == 0)
{
lean_dec_ref(v_k_922_);
lean_dec_ref(v_ty_921_);
lean_dec(v_y_920_);
lean_dec(v_offset_919_);
lean_dec(v_fvarId_917_);
lean_dec_ref(v_k_916_);
lean_dec_ref(v_ty_915_);
lean_dec(v_y_914_);
lean_dec(v_offset_913_);
lean_dec(v_fvarId_911_);
lean_dec(v_a_800_);
return v___x_923_;
}
else
{
uint8_t v___x_924_; 
v___x_924_ = lean_nat_dec_eq(v_offset_913_, v_offset_919_);
lean_dec(v_offset_919_);
lean_dec(v_offset_913_);
if (v___x_924_ == 0)
{
lean_dec_ref(v_k_922_);
lean_dec_ref(v_ty_921_);
lean_dec(v_y_920_);
lean_dec(v_fvarId_917_);
lean_dec_ref(v_k_916_);
lean_dec_ref(v_ty_915_);
lean_dec(v_y_914_);
lean_dec(v_fvarId_911_);
lean_dec(v_a_800_);
return v___x_924_;
}
else
{
uint8_t v___x_925_; 
v___x_925_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvFVar(v_fvarId_911_, v_fvarId_917_, v_a_800_);
lean_dec(v_fvarId_917_);
lean_dec(v_fvarId_911_);
if (v___x_925_ == 0)
{
lean_dec_ref(v_k_922_);
lean_dec_ref(v_ty_921_);
lean_dec(v_y_920_);
lean_dec_ref(v_k_916_);
lean_dec_ref(v_ty_915_);
lean_dec(v_y_914_);
lean_dec(v_a_800_);
return v___x_925_;
}
else
{
uint8_t v___x_926_; 
v___x_926_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvFVar(v_y_914_, v_y_920_, v_a_800_);
lean_dec(v_y_920_);
lean_dec(v_y_914_);
if (v___x_926_ == 0)
{
lean_dec_ref(v_k_922_);
lean_dec_ref(v_ty_921_);
lean_dec_ref(v_k_916_);
lean_dec_ref(v_ty_915_);
lean_dec(v_a_800_);
return v___x_926_;
}
else
{
uint8_t v___x_927_; 
v___x_927_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvType(v_ty_915_, v_ty_921_, v_a_800_);
lean_dec_ref(v_ty_921_);
lean_dec_ref(v_ty_915_);
if (v___x_927_ == 0)
{
lean_dec_ref(v_k_922_);
lean_dec_ref(v_k_916_);
lean_dec(v_a_800_);
return v___x_927_;
}
else
{
v_code_u2081_798_ = v_k_916_;
v_code_u2082_799_ = v_k_922_;
goto _start;
}
}
}
}
}
}
else
{
uint8_t v___x_929_; 
lean_dec_ref_known(v_code_u2081_798_, 6);
lean_dec(v_a_800_);
lean_dec_ref(v_code_u2082_799_);
v___x_929_ = 0;
return v___x_929_;
}
}
case 10:
{
if (lean_ptr_tag(v_code_u2082_799_) == 10)
{
lean_object* v_fvarId_930_; lean_object* v_cidx_931_; lean_object* v_k_932_; lean_object* v_fvarId_933_; lean_object* v_cidx_934_; lean_object* v_k_935_; uint8_t v___x_936_; 
v_fvarId_930_ = lean_ctor_get(v_code_u2081_798_, 0);
lean_inc(v_fvarId_930_);
v_cidx_931_ = lean_ctor_get(v_code_u2081_798_, 1);
lean_inc(v_cidx_931_);
v_k_932_ = lean_ctor_get(v_code_u2081_798_, 2);
lean_inc_ref(v_k_932_);
lean_dec_ref_known(v_code_u2081_798_, 3);
v_fvarId_933_ = lean_ctor_get(v_code_u2082_799_, 0);
lean_inc(v_fvarId_933_);
v_cidx_934_ = lean_ctor_get(v_code_u2082_799_, 1);
lean_inc(v_cidx_934_);
v_k_935_ = lean_ctor_get(v_code_u2082_799_, 2);
lean_inc_ref(v_k_935_);
lean_dec_ref_known(v_code_u2082_799_, 3);
v___x_936_ = lean_nat_dec_eq(v_cidx_931_, v_cidx_934_);
lean_dec(v_cidx_934_);
lean_dec(v_cidx_931_);
if (v___x_936_ == 0)
{
lean_dec_ref(v_k_935_);
lean_dec(v_fvarId_933_);
lean_dec_ref(v_k_932_);
lean_dec(v_fvarId_930_);
lean_dec(v_a_800_);
return v___x_936_;
}
else
{
uint8_t v___x_937_; 
v___x_937_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvFVar(v_fvarId_930_, v_fvarId_933_, v_a_800_);
lean_dec(v_fvarId_933_);
lean_dec(v_fvarId_930_);
if (v___x_937_ == 0)
{
lean_dec_ref(v_k_935_);
lean_dec_ref(v_k_932_);
lean_dec(v_a_800_);
return v___x_937_;
}
else
{
v_code_u2081_798_ = v_k_932_;
v_code_u2082_799_ = v_k_935_;
goto _start;
}
}
}
else
{
uint8_t v___x_939_; 
lean_dec_ref_known(v_code_u2081_798_, 3);
lean_dec(v_a_800_);
lean_dec_ref(v_code_u2082_799_);
v___x_939_ = 0;
return v___x_939_;
}
}
case 11:
{
if (lean_ptr_tag(v_code_u2082_799_) == 11)
{
lean_object* v_fvarId_940_; lean_object* v_n_941_; uint8_t v_check_942_; uint8_t v_persistent_943_; lean_object* v_k_944_; lean_object* v_fvarId_945_; lean_object* v_n_946_; uint8_t v_check_947_; uint8_t v_persistent_948_; lean_object* v_k_949_; uint8_t v___x_954_; 
v_fvarId_940_ = lean_ctor_get(v_code_u2081_798_, 0);
lean_inc(v_fvarId_940_);
v_n_941_ = lean_ctor_get(v_code_u2081_798_, 1);
lean_inc(v_n_941_);
v_check_942_ = lean_ctor_get_uint8(v_code_u2081_798_, sizeof(void*)*3);
v_persistent_943_ = lean_ctor_get_uint8(v_code_u2081_798_, sizeof(void*)*3 + 1);
v_k_944_ = lean_ctor_get(v_code_u2081_798_, 2);
lean_inc_ref(v_k_944_);
lean_dec_ref_known(v_code_u2081_798_, 3);
v_fvarId_945_ = lean_ctor_get(v_code_u2082_799_, 0);
lean_inc(v_fvarId_945_);
v_n_946_ = lean_ctor_get(v_code_u2082_799_, 1);
lean_inc(v_n_946_);
v_check_947_ = lean_ctor_get_uint8(v_code_u2082_799_, sizeof(void*)*3);
v_persistent_948_ = lean_ctor_get_uint8(v_code_u2082_799_, sizeof(void*)*3 + 1);
v_k_949_ = lean_ctor_get(v_code_u2082_799_, 2);
lean_inc_ref(v_k_949_);
lean_dec_ref_known(v_code_u2082_799_, 3);
v___x_954_ = lean_nat_dec_eq(v_n_941_, v_n_946_);
lean_dec(v_n_946_);
lean_dec(v_n_941_);
if (v___x_954_ == 0)
{
lean_dec_ref(v_k_949_);
lean_dec(v_fvarId_945_);
lean_dec_ref(v_k_944_);
lean_dec(v_fvarId_940_);
lean_dec(v_a_800_);
return v___x_954_;
}
else
{
if (v_check_947_ == 0)
{
if (v_check_942_ == 0)
{
goto v___jp_953_;
}
else
{
lean_dec_ref(v_k_949_);
lean_dec(v_fvarId_945_);
lean_dec_ref(v_k_944_);
lean_dec(v_fvarId_940_);
lean_dec(v_a_800_);
return v_check_947_;
}
}
else
{
if (v_check_942_ == 0)
{
lean_dec_ref(v_k_949_);
lean_dec(v_fvarId_945_);
lean_dec_ref(v_k_944_);
lean_dec(v_fvarId_940_);
lean_dec(v_a_800_);
return v_check_942_;
}
else
{
goto v___jp_953_;
}
}
}
v___jp_950_:
{
uint8_t v___x_951_; 
v___x_951_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvFVar(v_fvarId_940_, v_fvarId_945_, v_a_800_);
lean_dec(v_fvarId_945_);
lean_dec(v_fvarId_940_);
if (v___x_951_ == 0)
{
lean_dec_ref(v_k_949_);
lean_dec_ref(v_k_944_);
lean_dec(v_a_800_);
return v___x_951_;
}
else
{
v_code_u2081_798_ = v_k_944_;
v_code_u2082_799_ = v_k_949_;
goto _start;
}
}
v___jp_953_:
{
if (v_persistent_948_ == 0)
{
if (v_persistent_943_ == 0)
{
goto v___jp_950_;
}
else
{
lean_dec_ref(v_k_949_);
lean_dec(v_fvarId_945_);
lean_dec_ref(v_k_944_);
lean_dec(v_fvarId_940_);
lean_dec(v_a_800_);
return v_persistent_948_;
}
}
else
{
if (v_persistent_943_ == 0)
{
lean_dec_ref(v_k_949_);
lean_dec(v_fvarId_945_);
lean_dec_ref(v_k_944_);
lean_dec(v_fvarId_940_);
lean_dec(v_a_800_);
return v_persistent_943_;
}
else
{
goto v___jp_950_;
}
}
}
}
else
{
uint8_t v___x_955_; 
lean_dec_ref_known(v_code_u2081_798_, 3);
lean_dec(v_a_800_);
lean_dec_ref(v_code_u2082_799_);
v___x_955_ = 0;
return v___x_955_;
}
}
case 12:
{
if (lean_ptr_tag(v_code_u2082_799_) == 12)
{
lean_object* v_fvarId_956_; lean_object* v_n_957_; uint8_t v_check_958_; uint8_t v_persistent_959_; lean_object* v_objs_x3f_960_; lean_object* v_k_961_; lean_object* v_fvarId_962_; lean_object* v_n_963_; uint8_t v_check_964_; uint8_t v_persistent_965_; lean_object* v_objs_x3f_966_; lean_object* v_k_967_; uint8_t v___x_973_; 
v_fvarId_956_ = lean_ctor_get(v_code_u2081_798_, 0);
lean_inc(v_fvarId_956_);
v_n_957_ = lean_ctor_get(v_code_u2081_798_, 1);
lean_inc(v_n_957_);
v_check_958_ = lean_ctor_get_uint8(v_code_u2081_798_, sizeof(void*)*4);
v_persistent_959_ = lean_ctor_get_uint8(v_code_u2081_798_, sizeof(void*)*4 + 1);
v_objs_x3f_960_ = lean_ctor_get(v_code_u2081_798_, 2);
lean_inc(v_objs_x3f_960_);
v_k_961_ = lean_ctor_get(v_code_u2081_798_, 3);
lean_inc_ref(v_k_961_);
lean_dec_ref_known(v_code_u2081_798_, 4);
v_fvarId_962_ = lean_ctor_get(v_code_u2082_799_, 0);
lean_inc(v_fvarId_962_);
v_n_963_ = lean_ctor_get(v_code_u2082_799_, 1);
lean_inc(v_n_963_);
v_check_964_ = lean_ctor_get_uint8(v_code_u2082_799_, sizeof(void*)*4);
v_persistent_965_ = lean_ctor_get_uint8(v_code_u2082_799_, sizeof(void*)*4 + 1);
v_objs_x3f_966_ = lean_ctor_get(v_code_u2082_799_, 2);
lean_inc(v_objs_x3f_966_);
v_k_967_ = lean_ctor_get(v_code_u2082_799_, 3);
lean_inc_ref(v_k_967_);
lean_dec_ref_known(v_code_u2082_799_, 4);
v___x_973_ = lean_nat_dec_eq(v_n_957_, v_n_963_);
lean_dec(v_n_963_);
lean_dec(v_n_957_);
if (v___x_973_ == 0)
{
lean_dec_ref(v_k_967_);
lean_dec(v_objs_x3f_966_);
lean_dec(v_fvarId_962_);
lean_dec_ref(v_k_961_);
lean_dec(v_objs_x3f_960_);
lean_dec(v_fvarId_956_);
lean_dec(v_a_800_);
return v___x_973_;
}
else
{
if (v_check_964_ == 0)
{
if (v_check_958_ == 0)
{
goto v___jp_972_;
}
else
{
lean_dec_ref(v_k_967_);
lean_dec(v_objs_x3f_966_);
lean_dec(v_fvarId_962_);
lean_dec_ref(v_k_961_);
lean_dec(v_objs_x3f_960_);
lean_dec(v_fvarId_956_);
lean_dec(v_a_800_);
return v_check_964_;
}
}
else
{
if (v_check_958_ == 0)
{
lean_dec_ref(v_k_967_);
lean_dec(v_objs_x3f_966_);
lean_dec(v_fvarId_962_);
lean_dec_ref(v_k_961_);
lean_dec(v_objs_x3f_960_);
lean_dec(v_fvarId_956_);
lean_dec(v_a_800_);
return v_check_958_;
}
else
{
goto v___jp_972_;
}
}
}
v___jp_968_:
{
uint8_t v___x_969_; 
v___x_969_ = l_instBEqOption_beq___at___00Lean_Compiler_LCNF_AlphaEqv_eqv_spec__3(v_objs_x3f_960_, v_objs_x3f_966_);
lean_dec(v_objs_x3f_966_);
lean_dec(v_objs_x3f_960_);
if (v___x_969_ == 0)
{
lean_dec_ref(v_k_967_);
lean_dec(v_fvarId_962_);
lean_dec_ref(v_k_961_);
lean_dec(v_fvarId_956_);
lean_dec(v_a_800_);
return v___x_969_;
}
else
{
uint8_t v___x_970_; 
v___x_970_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvFVar(v_fvarId_956_, v_fvarId_962_, v_a_800_);
lean_dec(v_fvarId_962_);
lean_dec(v_fvarId_956_);
if (v___x_970_ == 0)
{
lean_dec_ref(v_k_967_);
lean_dec_ref(v_k_961_);
lean_dec(v_a_800_);
return v___x_970_;
}
else
{
v_code_u2081_798_ = v_k_961_;
v_code_u2082_799_ = v_k_967_;
goto _start;
}
}
}
v___jp_972_:
{
if (v_persistent_965_ == 0)
{
if (v_persistent_959_ == 0)
{
goto v___jp_968_;
}
else
{
lean_dec_ref(v_k_967_);
lean_dec(v_objs_x3f_966_);
lean_dec(v_fvarId_962_);
lean_dec_ref(v_k_961_);
lean_dec(v_objs_x3f_960_);
lean_dec(v_fvarId_956_);
lean_dec(v_a_800_);
return v_persistent_965_;
}
}
else
{
if (v_persistent_959_ == 0)
{
lean_dec_ref(v_k_967_);
lean_dec(v_objs_x3f_966_);
lean_dec(v_fvarId_962_);
lean_dec_ref(v_k_961_);
lean_dec(v_objs_x3f_960_);
lean_dec(v_fvarId_956_);
lean_dec(v_a_800_);
return v_persistent_959_;
}
else
{
goto v___jp_968_;
}
}
}
}
else
{
uint8_t v___x_974_; 
lean_dec_ref_known(v_code_u2081_798_, 4);
lean_dec(v_a_800_);
lean_dec_ref(v_code_u2082_799_);
v___x_974_ = 0;
return v___x_974_;
}
}
case 13:
{
if (lean_ptr_tag(v_code_u2082_799_) == 13)
{
lean_object* v_fvarId_975_; lean_object* v_k_976_; lean_object* v_fvarId_977_; lean_object* v_k_978_; uint8_t v___x_979_; 
v_fvarId_975_ = lean_ctor_get(v_code_u2081_798_, 0);
lean_inc(v_fvarId_975_);
v_k_976_ = lean_ctor_get(v_code_u2081_798_, 1);
lean_inc_ref(v_k_976_);
lean_dec_ref_known(v_code_u2081_798_, 2);
v_fvarId_977_ = lean_ctor_get(v_code_u2082_799_, 0);
lean_inc(v_fvarId_977_);
v_k_978_ = lean_ctor_get(v_code_u2082_799_, 1);
lean_inc_ref(v_k_978_);
lean_dec_ref_known(v_code_u2082_799_, 2);
v___x_979_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvFVar(v_fvarId_975_, v_fvarId_977_, v_a_800_);
lean_dec(v_fvarId_977_);
lean_dec(v_fvarId_975_);
if (v___x_979_ == 0)
{
lean_dec_ref(v_k_978_);
lean_dec_ref(v_k_976_);
lean_dec(v_a_800_);
return v___x_979_;
}
else
{
v_code_u2081_798_ = v_k_976_;
v_code_u2082_799_ = v_k_978_;
goto _start;
}
}
else
{
uint8_t v___x_981_; 
lean_dec_ref_known(v_code_u2081_798_, 2);
lean_dec(v_a_800_);
lean_dec_ref(v_code_u2082_799_);
v___x_981_ = 0;
return v___x_981_;
}
}
case 14:
{
if (lean_ptr_tag(v_code_u2082_799_) == 14)
{
lean_object* v_results_982_; lean_object* v_fn_983_; lean_object* v_args_984_; lean_object* v_k_985_; lean_object* v_results_986_; lean_object* v_fn_987_; lean_object* v_args_988_; lean_object* v_k_989_; uint8_t v___x_990_; 
v_results_982_ = lean_ctor_get(v_code_u2081_798_, 0);
lean_inc_ref(v_results_982_);
v_fn_983_ = lean_ctor_get(v_code_u2081_798_, 1);
lean_inc(v_fn_983_);
v_args_984_ = lean_ctor_get(v_code_u2081_798_, 2);
lean_inc_ref(v_args_984_);
v_k_985_ = lean_ctor_get(v_code_u2081_798_, 3);
lean_inc_ref(v_k_985_);
lean_dec_ref_known(v_code_u2081_798_, 4);
v_results_986_ = lean_ctor_get(v_code_u2082_799_, 0);
lean_inc_ref(v_results_986_);
v_fn_987_ = lean_ctor_get(v_code_u2082_799_, 1);
lean_inc(v_fn_987_);
v_args_988_ = lean_ctor_get(v_code_u2082_799_, 2);
lean_inc_ref(v_args_988_);
v_k_989_ = lean_ctor_get(v_code_u2082_799_, 3);
lean_inc_ref(v_k_989_);
lean_dec_ref_known(v_code_u2082_799_, 4);
v___x_990_ = lean_name_eq(v_fn_983_, v_fn_987_);
lean_dec(v_fn_987_);
lean_dec(v_fn_983_);
if (v___x_990_ == 0)
{
lean_dec_ref(v_k_989_);
lean_dec_ref(v_args_988_);
lean_dec_ref(v_results_986_);
lean_dec_ref(v_k_985_);
lean_dec_ref(v_args_984_);
lean_dec_ref(v_results_982_);
lean_dec(v_a_800_);
return v___x_990_;
}
else
{
uint8_t v___x_991_; 
v___x_991_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvArgs(v_pu_797_, v_args_984_, v_args_988_, v_a_800_);
lean_dec_ref(v_args_984_);
if (v___x_991_ == 0)
{
lean_dec_ref(v_k_989_);
lean_dec_ref(v_results_986_);
lean_dec_ref(v_k_985_);
lean_dec_ref(v_results_982_);
lean_dec(v_a_800_);
return v___x_991_;
}
else
{
lean_object* v___x_992_; lean_object* v___x_993_; uint8_t v___x_994_; 
v___x_992_ = lean_array_get_size(v_results_986_);
v___x_993_ = lean_array_get_size(v_results_982_);
v___x_994_ = lean_nat_dec_eq(v___x_992_, v___x_993_);
if (v___x_994_ == 0)
{
lean_dec_ref(v_k_989_);
lean_dec_ref(v_results_986_);
lean_dec_ref(v_k_985_);
lean_dec_ref(v_results_982_);
lean_dec(v_a_800_);
return v___x_994_;
}
else
{
lean_object* v___x_995_; uint8_t v___x_996_; 
v___x_995_ = lean_unsigned_to_nat(0u);
v___x_996_ = l___private_Lean_Compiler_LCNF_AlphaEqv_0__Lean_Compiler_LCNF_AlphaEqv_withParams_go___at___00Lean_Compiler_LCNF_AlphaEqv_eqvAlts_spec__0___redArg(v_pu_797_, v_k_985_, v_k_989_, v_results_982_, v_results_986_, v___x_995_, v_a_800_);
lean_dec_ref(v_results_986_);
lean_dec_ref(v_results_982_);
return v___x_996_;
}
}
}
}
else
{
uint8_t v___x_997_; 
lean_dec_ref_known(v_code_u2081_798_, 4);
lean_dec(v_a_800_);
lean_dec_ref(v_code_u2082_799_);
v___x_997_ = 0;
return v___x_997_;
}
}
case 15:
{
if (lean_ptr_tag(v_code_u2082_799_) == 15)
{
lean_object* v_args_998_; lean_object* v_args_999_; uint8_t v___x_1000_; 
v_args_998_ = lean_ctor_get(v_code_u2081_798_, 0);
lean_inc_ref(v_args_998_);
lean_dec_ref_known(v_code_u2081_798_, 1);
v_args_999_ = lean_ctor_get(v_code_u2082_799_, 0);
lean_inc_ref(v_args_999_);
lean_dec_ref_known(v_code_u2082_799_, 1);
v___x_1000_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvArgs(v_pu_797_, v_args_998_, v_args_999_, v_a_800_);
lean_dec(v_a_800_);
lean_dec_ref(v_args_998_);
return v___x_1000_;
}
else
{
uint8_t v___x_1001_; 
lean_dec_ref_known(v_code_u2081_798_, 1);
lean_dec(v_a_800_);
lean_dec_ref(v_code_u2082_799_);
v___x_1001_ = 0;
return v___x_1001_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_AlphaEqv_0__Lean_Compiler_LCNF_AlphaEqv_withParams_go___at___00Lean_Compiler_LCNF_AlphaEqv_eqvAlts_spec__0___redArg(uint8_t v_pu_1002_, lean_object* v_code_1003_, lean_object* v_code_1004_, lean_object* v_params_u2081_1005_, lean_object* v_params_u2082_1006_, lean_object* v_i_1007_, lean_object* v_a_1008_){
_start:
{
lean_object* v___x_1009_; uint8_t v___x_1010_; 
v___x_1009_ = lean_array_get_size(v_params_u2081_1005_);
v___x_1010_ = lean_nat_dec_lt(v_i_1007_, v___x_1009_);
if (v___x_1010_ == 0)
{
uint8_t v___x_1011_; 
lean_dec(v_i_1007_);
v___x_1011_ = l_Lean_Compiler_LCNF_AlphaEqv_eqv(v_pu_1002_, v_code_1003_, v_code_1004_, v_a_1008_);
return v___x_1011_;
}
else
{
lean_object* v_p_u2081_1012_; lean_object* v_fvarId_1013_; lean_object* v_type_1014_; lean_object* v_p_u2082_1015_; lean_object* v_fvarId_1016_; lean_object* v_type_1017_; uint8_t v___x_1018_; 
v_p_u2081_1012_ = lean_array_fget_borrowed(v_params_u2081_1005_, v_i_1007_);
v_fvarId_1013_ = lean_ctor_get(v_p_u2081_1012_, 0);
v_type_1014_ = lean_ctor_get(v_p_u2081_1012_, 2);
v_p_u2082_1015_ = lean_array_fget_borrowed(v_params_u2082_1006_, v_i_1007_);
v_fvarId_1016_ = lean_ctor_get(v_p_u2082_1015_, 0);
v_type_1017_ = lean_ctor_get(v_p_u2082_1015_, 2);
v___x_1018_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvType(v_type_1014_, v_type_1017_, v_a_1008_);
if (v___x_1018_ == 0)
{
lean_dec(v_a_1008_);
lean_dec(v_i_1007_);
lean_dec_ref(v_code_1004_);
lean_dec_ref(v_code_1003_);
return v___x_1018_;
}
else
{
lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; 
v___x_1019_ = lean_unsigned_to_nat(1u);
v___x_1020_ = lean_nat_add(v_i_1007_, v___x_1019_);
lean_dec(v_i_1007_);
lean_inc(v_fvarId_1013_);
lean_inc(v_fvarId_1016_);
v___x_1021_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_1016_, v_fvarId_1013_, v_a_1008_);
v_i_1007_ = v___x_1020_;
v_a_1008_ = v___x_1021_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_AlphaEqv_0__Lean_Compiler_LCNF_AlphaEqv_withParams_go___at___00Lean_Compiler_LCNF_AlphaEqv_eqvAlts_spec__0___redArg___boxed(lean_object* v_pu_1023_, lean_object* v_code_1024_, lean_object* v_code_1025_, lean_object* v_params_u2081_1026_, lean_object* v_params_u2082_1027_, lean_object* v_i_1028_, lean_object* v_a_1029_){
_start:
{
uint8_t v_pu_boxed_1030_; uint8_t v_res_1031_; lean_object* v_r_1032_; 
v_pu_boxed_1030_ = lean_unbox(v_pu_1023_);
v_res_1031_ = l___private_Lean_Compiler_LCNF_AlphaEqv_0__Lean_Compiler_LCNF_AlphaEqv_withParams_go___at___00Lean_Compiler_LCNF_AlphaEqv_eqvAlts_spec__0___redArg(v_pu_boxed_1030_, v_code_1024_, v_code_1025_, v_params_u2081_1026_, v_params_u2082_1027_, v_i_1028_, v_a_1029_);
lean_dec_ref(v_params_u2082_1027_);
lean_dec_ref(v_params_u2081_1026_);
v_r_1032_ = lean_box(v_res_1031_);
return v_r_1032_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_AlphaEqv_eqvAlts___boxed(lean_object* v_pu_1033_, lean_object* v_alts_u2081_1034_, lean_object* v_alts_u2082_1035_, lean_object* v_a_1036_){
_start:
{
uint8_t v_pu_boxed_1037_; uint8_t v_res_1038_; lean_object* v_r_1039_; 
v_pu_boxed_1037_ = lean_unbox(v_pu_1033_);
v_res_1038_ = l_Lean_Compiler_LCNF_AlphaEqv_eqvAlts(v_pu_boxed_1037_, v_alts_u2081_1034_, v_alts_u2082_1035_, v_a_1036_);
lean_dec(v_a_1036_);
v_r_1039_ = lean_box(v_res_1038_);
return v_r_1039_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_AlphaEqv_eqvAlts_spec__1___boxed(lean_object* v_pu_1040_, lean_object* v_as_1041_, lean_object* v_sz_1042_, lean_object* v_i_1043_, lean_object* v_b_1044_, lean_object* v___y_1045_){
_start:
{
uint8_t v_pu_boxed_1046_; size_t v_sz_boxed_1047_; size_t v_i_boxed_1048_; lean_object* v_res_1049_; 
v_pu_boxed_1046_ = lean_unbox(v_pu_1040_);
v_sz_boxed_1047_ = lean_unbox_usize(v_sz_1042_);
lean_dec(v_sz_1042_);
v_i_boxed_1048_ = lean_unbox_usize(v_i_1043_);
lean_dec(v_i_1043_);
v_res_1049_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_AlphaEqv_eqvAlts_spec__1(v_pu_boxed_1046_, v_as_1041_, v_sz_boxed_1047_, v_i_boxed_1048_, v_b_1044_, v___y_1045_);
lean_dec(v___y_1045_);
lean_dec_ref(v_as_1041_);
return v_res_1049_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_AlphaEqv_eqv___boxed(lean_object* v_pu_1050_, lean_object* v_code_u2081_1051_, lean_object* v_code_u2082_1052_, lean_object* v_a_1053_){
_start:
{
uint8_t v_pu_boxed_1054_; uint8_t v_res_1055_; lean_object* v_r_1056_; 
v_pu_boxed_1054_ = lean_unbox(v_pu_1050_);
v_res_1055_ = l_Lean_Compiler_LCNF_AlphaEqv_eqv(v_pu_boxed_1054_, v_code_u2081_1051_, v_code_u2082_1052_, v_a_1053_);
v_r_1056_ = lean_box(v_res_1055_);
return v_r_1056_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_LCNF_AlphaEqv_0__Lean_Compiler_LCNF_AlphaEqv_withParams_go___at___00Lean_Compiler_LCNF_AlphaEqv_eqvAlts_spec__0(uint8_t v_pu_1057_, lean_object* v_code_1058_, lean_object* v_code_1059_, uint8_t v_pu_1060_, lean_object* v_params_u2081_1061_, lean_object* v_params_u2082_1062_, lean_object* v_h_1063_, lean_object* v_i_1064_, lean_object* v_a_1065_){
_start:
{
uint8_t v___x_1066_; 
lean_inc(v_a_1065_);
v___x_1066_ = l___private_Lean_Compiler_LCNF_AlphaEqv_0__Lean_Compiler_LCNF_AlphaEqv_withParams_go___at___00Lean_Compiler_LCNF_AlphaEqv_eqvAlts_spec__0___redArg(v_pu_1057_, v_code_1058_, v_code_1059_, v_params_u2081_1061_, v_params_u2082_1062_, v_i_1064_, v_a_1065_);
return v___x_1066_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_AlphaEqv_0__Lean_Compiler_LCNF_AlphaEqv_withParams_go___at___00Lean_Compiler_LCNF_AlphaEqv_eqvAlts_spec__0___boxed(lean_object* v_pu_1067_, lean_object* v_code_1068_, lean_object* v_code_1069_, lean_object* v_pu_1070_, lean_object* v_params_u2081_1071_, lean_object* v_params_u2082_1072_, lean_object* v_h_1073_, lean_object* v_i_1074_, lean_object* v_a_1075_){
_start:
{
uint8_t v_pu_boxed_1076_; uint8_t v_pu_boxed_1077_; uint8_t v_res_1078_; lean_object* v_r_1079_; 
v_pu_boxed_1076_ = lean_unbox(v_pu_1067_);
v_pu_boxed_1077_ = lean_unbox(v_pu_1070_);
v_res_1078_ = l___private_Lean_Compiler_LCNF_AlphaEqv_0__Lean_Compiler_LCNF_AlphaEqv_withParams_go___at___00Lean_Compiler_LCNF_AlphaEqv_eqvAlts_spec__0(v_pu_boxed_1076_, v_code_1068_, v_code_1069_, v_pu_boxed_1077_, v_params_u2081_1071_, v_params_u2082_1072_, v_h_1073_, v_i_1074_, v_a_1075_);
lean_dec(v_a_1075_);
lean_dec_ref(v_params_u2082_1072_);
lean_dec_ref(v_params_u2081_1071_);
v_r_1079_ = lean_box(v_res_1078_);
return v_r_1079_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_Code_alphaEqv(uint8_t v_pu_1080_, lean_object* v_c_u2081_1081_, lean_object* v_c_u2082_1082_){
_start:
{
lean_object* v___x_1083_; uint8_t v___x_1084_; 
v___x_1083_ = lean_box(1);
v___x_1084_ = l_Lean_Compiler_LCNF_AlphaEqv_eqv(v_pu_1080_, v_c_u2081_1081_, v_c_u2082_1082_, v___x_1083_);
return v___x_1084_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_alphaEqv___boxed(lean_object* v_pu_1085_, lean_object* v_c_u2081_1086_, lean_object* v_c_u2082_1087_){
_start:
{
uint8_t v_pu_boxed_1088_; uint8_t v_res_1089_; lean_object* v_r_1090_; 
v_pu_boxed_1088_ = lean_unbox(v_pu_1085_);
v_res_1089_ = l_Lean_Compiler_LCNF_Code_alphaEqv(v_pu_boxed_1088_, v_c_u2081_1086_, v_c_u2082_1087_);
v_r_1090_ = lean_box(v_res_1089_);
return v_r_1090_;
}
}
lean_object* runtime_initialize_Lean_Compiler_LCNF_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_AlphaEqv(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_LCNF_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_AlphaEqv(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_LCNF_Basic(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_AlphaEqv(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_LCNF_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_AlphaEqv(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_AlphaEqv(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_AlphaEqv(builtin);
}
#ifdef __cplusplus
}
#endif
