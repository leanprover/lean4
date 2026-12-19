// Lean compiler output
// Module: Std.Data.DHashMap.Internal.WF
// Imports: import all Std.Data.Internal.List.Associative import all Std.Data.DHashMap.Raw import all Std.Data.DHashMap.Internal.Defs public import Std.Data.DHashMap.Internal.Model import all Std.Data.DHashMap.Internal.AssocList.Basic import all Std.Data.DHashMap.RawDef import Init.Data.Array.Bootstrap import Init.Data.List.Nat.TakeDrop import Init.Data.List.TakeDrop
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
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_interSmallerFn_u2098___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__List_replicate_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__List_replicate_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__List_replicate_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__List_replicate_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_DHashMap_Internal_AssocList_foldlM_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_DHashMap_Internal_AssocList_foldlM_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_DHashMap_Internal_AssocList_forInStep_go_match__3_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_DHashMap_Internal_AssocList_forInStep_go_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_DHashMap_Internal_Raw_u2080_reinsertAux_match__3_splitter___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_DHashMap_Internal_Raw_u2080_reinsertAux_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_DHashMap_Internal_Raw_u2080_expandIfNecessary_match__1_splitter___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_DHashMap_Internal_Raw_u2080_expandIfNecessary_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_DHashMap_Internal_Raw_u2080_alter_u2098_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_DHashMap_Internal_Raw_u2080_alter_u2098_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_DHashMap_Internal_Raw_u2080_alter_u2098_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_DHashMap_Internal_Raw_u2080_Const_alter_u2098_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_DHashMap_Internal_Raw_u2080_Const_alter_u2098_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_DHashMap_Internal_Raw_u2080_insertList_u2098_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_DHashMap_Internal_Raw_u2080_insertList_u2098_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_Internal_List_getEntry_x3f_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_Internal_List_getEntry_x3f_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_DHashMap_Internal_Raw_u2080_eraseList_u2098_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_DHashMap_Internal_Raw_u2080_eraseList_u2098_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_Internal_List_insertListIfNewUnit_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_Internal_List_insertListIfNewUnit_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_DHashMap_Internal_Raw_u2080_interSmallerFn_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_DHashMap_Internal_Raw_u2080_interSmallerFn_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_DHashMap_Internal_Raw_u2080_interSmallerFn_u2098_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_DHashMap_Internal_Raw_u2080_interSmallerFn_u2098_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__0 = (const lean_object*)&l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__0_value;
static const lean_closure_object l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__1 = (const lean_object*)&l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__1_value;
static const lean_closure_object l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__2 = (const lean_object*)&l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__2_value;
static const lean_closure_object l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__3 = (const lean_object*)&l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__3_value;
static const lean_closure_object l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__4 = (const lean_object*)&l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__4_value;
static const lean_closure_object l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__5 = (const lean_object*)&l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__5_value;
static const lean_closure_object l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__6 = (const lean_object*)&l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__6_value;
static const lean_ctor_object l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__0_value),((lean_object*)&l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__1_value)}};
static const lean_object* l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__7 = (const lean_object*)&l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__7_value;
static const lean_ctor_object l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__7_value),((lean_object*)&l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__2_value),((lean_object*)&l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__3_value),((lean_object*)&l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__4_value),((lean_object*)&l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__5_value)}};
static const lean_object* l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__8 = (const lean_object*)&l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__8_value;
static const lean_ctor_object l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__8_value),((lean_object*)&l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__6_value)}};
static const lean_object* l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__9 = (const lean_object*)&l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__9_value;
static lean_once_cell_t l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__10;
static lean_once_cell_t l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__11;
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_DHashMap_Internal_Raw_u2080_Const_insertList_u2098_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_DHashMap_Internal_Raw_u2080_Const_insertList_u2098_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__List_replicate_match__1_splitter___redArg(lean_object* v_x_1_, lean_object* v_x_2_, lean_object* v_h__1_3_, lean_object* v_h__2_4_){
_start:
{
lean_object* v_zero_5_; uint8_t v_isZero_6_; 
v_zero_5_ = lean_unsigned_to_nat(0u);
v_isZero_6_ = lean_nat_dec_eq(v_x_1_, v_zero_5_);
if (v_isZero_6_ == 1)
{
lean_object* v___x_7_; 
lean_dec(v_h__2_4_);
v___x_7_ = lean_apply_1(v_h__1_3_, v_x_2_);
return v___x_7_;
}
else
{
lean_object* v_one_8_; lean_object* v_n_9_; lean_object* v___x_10_; 
lean_dec(v_h__1_3_);
v_one_8_ = lean_unsigned_to_nat(1u);
v_n_9_ = lean_nat_sub(v_x_1_, v_one_8_);
v___x_10_ = lean_apply_2(v_h__2_4_, v_n_9_, v_x_2_);
return v___x_10_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__List_replicate_match__1_splitter___redArg___boxed(lean_object* v_x_11_, lean_object* v_x_12_, lean_object* v_h__1_13_, lean_object* v_h__2_14_){
_start:
{
lean_object* v_res_15_; 
v_res_15_ = l___private_Std_Data_DHashMap_Internal_WF_0__List_replicate_match__1_splitter___redArg(v_x_11_, v_x_12_, v_h__1_13_, v_h__2_14_);
lean_dec(v_x_11_);
return v_res_15_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__List_replicate_match__1_splitter(lean_object* v_00_u03b1_16_, lean_object* v_motive_17_, lean_object* v_x_18_, lean_object* v_x_19_, lean_object* v_h__1_20_, lean_object* v_h__2_21_){
_start:
{
lean_object* v_zero_22_; uint8_t v_isZero_23_; 
v_zero_22_ = lean_unsigned_to_nat(0u);
v_isZero_23_ = lean_nat_dec_eq(v_x_18_, v_zero_22_);
if (v_isZero_23_ == 1)
{
lean_object* v___x_24_; 
lean_dec(v_h__2_21_);
v___x_24_ = lean_apply_1(v_h__1_20_, v_x_19_);
return v___x_24_;
}
else
{
lean_object* v_one_25_; lean_object* v_n_26_; lean_object* v___x_27_; 
lean_dec(v_h__1_20_);
v_one_25_ = lean_unsigned_to_nat(1u);
v_n_26_ = lean_nat_sub(v_x_18_, v_one_25_);
v___x_27_ = lean_apply_2(v_h__2_21_, v_n_26_, v_x_19_);
return v___x_27_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__List_replicate_match__1_splitter___boxed(lean_object* v_00_u03b1_28_, lean_object* v_motive_29_, lean_object* v_x_30_, lean_object* v_x_31_, lean_object* v_h__1_32_, lean_object* v_h__2_33_){
_start:
{
lean_object* v_res_34_; 
v_res_34_ = l___private_Std_Data_DHashMap_Internal_WF_0__List_replicate_match__1_splitter(v_00_u03b1_28_, v_motive_29_, v_x_30_, v_x_31_, v_h__1_32_, v_h__2_33_);
lean_dec(v_x_30_);
return v_res_34_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_DHashMap_Internal_AssocList_foldlM_match__1_splitter___redArg(lean_object* v_x_35_, lean_object* v_x_36_, lean_object* v_h__1_37_, lean_object* v_h__2_38_){
_start:
{
if (lean_obj_tag(v_x_36_) == 0)
{
lean_object* v___x_39_; 
lean_dec(v_h__2_38_);
v___x_39_ = lean_apply_1(v_h__1_37_, v_x_35_);
return v___x_39_;
}
else
{
lean_object* v_key_40_; lean_object* v_value_41_; lean_object* v_tail_42_; lean_object* v___x_43_; 
lean_dec(v_h__1_37_);
v_key_40_ = lean_ctor_get(v_x_36_, 0);
lean_inc(v_key_40_);
v_value_41_ = lean_ctor_get(v_x_36_, 1);
lean_inc(v_value_41_);
v_tail_42_ = lean_ctor_get(v_x_36_, 2);
lean_inc(v_tail_42_);
lean_dec_ref_known(v_x_36_, 3);
v___x_43_ = lean_apply_4(v_h__2_38_, v_x_35_, v_key_40_, v_value_41_, v_tail_42_);
return v___x_43_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_DHashMap_Internal_AssocList_foldlM_match__1_splitter(lean_object* v_00_u03b1_44_, lean_object* v_00_u03b2_45_, lean_object* v_00_u03b4_46_, lean_object* v_motive_47_, lean_object* v_x_48_, lean_object* v_x_49_, lean_object* v_h__1_50_, lean_object* v_h__2_51_){
_start:
{
if (lean_obj_tag(v_x_49_) == 0)
{
lean_object* v___x_52_; 
lean_dec(v_h__2_51_);
v___x_52_ = lean_apply_1(v_h__1_50_, v_x_48_);
return v___x_52_;
}
else
{
lean_object* v_key_53_; lean_object* v_value_54_; lean_object* v_tail_55_; lean_object* v___x_56_; 
lean_dec(v_h__1_50_);
v_key_53_ = lean_ctor_get(v_x_49_, 0);
lean_inc(v_key_53_);
v_value_54_ = lean_ctor_get(v_x_49_, 1);
lean_inc(v_value_54_);
v_tail_55_ = lean_ctor_get(v_x_49_, 2);
lean_inc(v_tail_55_);
lean_dec_ref_known(v_x_49_, 3);
v___x_56_ = lean_apply_4(v_h__2_51_, v_x_48_, v_key_53_, v_value_54_, v_tail_55_);
return v___x_56_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_DHashMap_Internal_AssocList_forInStep_go_match__3_splitter___redArg(lean_object* v_x_57_, lean_object* v_x_58_, lean_object* v_h__1_59_, lean_object* v_h__2_60_){
_start:
{
if (lean_obj_tag(v_x_57_) == 0)
{
lean_object* v___x_61_; 
lean_dec(v_h__2_60_);
v___x_61_ = lean_apply_1(v_h__1_59_, v_x_58_);
return v___x_61_;
}
else
{
lean_object* v_key_62_; lean_object* v_value_63_; lean_object* v_tail_64_; lean_object* v___x_65_; 
lean_dec(v_h__1_59_);
v_key_62_ = lean_ctor_get(v_x_57_, 0);
lean_inc(v_key_62_);
v_value_63_ = lean_ctor_get(v_x_57_, 1);
lean_inc(v_value_63_);
v_tail_64_ = lean_ctor_get(v_x_57_, 2);
lean_inc(v_tail_64_);
lean_dec_ref_known(v_x_57_, 3);
v___x_65_ = lean_apply_4(v_h__2_60_, v_key_62_, v_value_63_, v_tail_64_, v_x_58_);
return v___x_65_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_DHashMap_Internal_AssocList_forInStep_go_match__3_splitter(lean_object* v_00_u03b1_66_, lean_object* v_00_u03b2_67_, lean_object* v_00_u03b4_68_, lean_object* v_motive_69_, lean_object* v_x_70_, lean_object* v_x_71_, lean_object* v_h__1_72_, lean_object* v_h__2_73_){
_start:
{
if (lean_obj_tag(v_x_70_) == 0)
{
lean_object* v___x_74_; 
lean_dec(v_h__2_73_);
v___x_74_ = lean_apply_1(v_h__1_72_, v_x_71_);
return v___x_74_;
}
else
{
lean_object* v_key_75_; lean_object* v_value_76_; lean_object* v_tail_77_; lean_object* v___x_78_; 
lean_dec(v_h__1_72_);
v_key_75_ = lean_ctor_get(v_x_70_, 0);
lean_inc(v_key_75_);
v_value_76_ = lean_ctor_get(v_x_70_, 1);
lean_inc(v_value_76_);
v_tail_77_ = lean_ctor_get(v_x_70_, 2);
lean_inc(v_tail_77_);
lean_dec_ref_known(v_x_70_, 3);
v___x_78_ = lean_apply_4(v_h__2_73_, v_key_75_, v_value_76_, v_tail_77_, v_x_71_);
return v___x_78_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_DHashMap_Internal_Raw_u2080_reinsertAux_match__3_splitter___redArg(lean_object* v_data_79_, lean_object* v_h__1_80_){
_start:
{
lean_object* v___x_81_; 
v___x_81_ = lean_apply_2(v_h__1_80_, v_data_79_, lean_box(0));
return v___x_81_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_DHashMap_Internal_Raw_u2080_reinsertAux_match__3_splitter(lean_object* v_00_u03b1_82_, lean_object* v_00_u03b2_83_, lean_object* v_motive_84_, lean_object* v_data_85_, lean_object* v_h__1_86_){
_start:
{
lean_object* v___x_87_; 
v___x_87_ = lean_apply_2(v_h__1_86_, v_data_85_, lean_box(0));
return v___x_87_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_DHashMap_Internal_Raw_u2080_expandIfNecessary_match__1_splitter___redArg(lean_object* v_m_88_, lean_object* v_h__1_89_){
_start:
{
lean_object* v_size_90_; lean_object* v_buckets_91_; lean_object* v___x_92_; 
v_size_90_ = lean_ctor_get(v_m_88_, 0);
lean_inc(v_size_90_);
v_buckets_91_ = lean_ctor_get(v_m_88_, 1);
lean_inc_ref(v_buckets_91_);
lean_dec_ref(v_m_88_);
v___x_92_ = lean_apply_3(v_h__1_89_, v_size_90_, v_buckets_91_, lean_box(0));
return v___x_92_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_DHashMap_Internal_Raw_u2080_expandIfNecessary_match__1_splitter(lean_object* v_00_u03b1_93_, lean_object* v_00_u03b2_94_, lean_object* v_motive_95_, lean_object* v_m_96_, lean_object* v_h__1_97_){
_start:
{
lean_object* v_size_98_; lean_object* v_buckets_99_; lean_object* v___x_100_; 
v_size_98_ = lean_ctor_get(v_m_96_, 0);
lean_inc(v_size_98_);
v_buckets_99_ = lean_ctor_get(v_m_96_, 1);
lean_inc_ref(v_buckets_99_);
lean_dec_ref(v_m_96_);
v___x_100_ = lean_apply_3(v_h__1_97_, v_size_98_, v_buckets_99_, lean_box(0));
return v___x_100_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_DHashMap_Internal_Raw_u2080_alter_u2098_match__1_splitter___redArg(lean_object* v_x_101_, lean_object* v_h__1_102_, lean_object* v_h__2_103_){
_start:
{
if (lean_obj_tag(v_x_101_) == 0)
{
lean_object* v___x_104_; lean_object* v___x_105_; 
lean_dec(v_h__2_103_);
v___x_104_ = lean_box(0);
v___x_105_ = lean_apply_1(v_h__1_102_, v___x_104_);
return v___x_105_;
}
else
{
lean_object* v_val_106_; lean_object* v___x_107_; 
lean_dec(v_h__1_102_);
v_val_106_ = lean_ctor_get(v_x_101_, 0);
lean_inc(v_val_106_);
lean_dec_ref_known(v_x_101_, 1);
v___x_107_ = lean_apply_1(v_h__2_103_, v_val_106_);
return v___x_107_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_DHashMap_Internal_Raw_u2080_alter_u2098_match__1_splitter(lean_object* v_00_u03b1_108_, lean_object* v_00_u03b2_109_, lean_object* v_a_110_, lean_object* v_motive_111_, lean_object* v_x_112_, lean_object* v_h__1_113_, lean_object* v_h__2_114_){
_start:
{
if (lean_obj_tag(v_x_112_) == 0)
{
lean_object* v___x_115_; lean_object* v___x_116_; 
lean_dec(v_h__2_114_);
v___x_115_ = lean_box(0);
v___x_116_ = lean_apply_1(v_h__1_113_, v___x_115_);
return v___x_116_;
}
else
{
lean_object* v_val_117_; lean_object* v___x_118_; 
lean_dec(v_h__1_113_);
v_val_117_ = lean_ctor_get(v_x_112_, 0);
lean_inc(v_val_117_);
lean_dec_ref_known(v_x_112_, 1);
v___x_118_ = lean_apply_1(v_h__2_114_, v_val_117_);
return v___x_118_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_DHashMap_Internal_Raw_u2080_alter_u2098_match__1_splitter___boxed(lean_object* v_00_u03b1_119_, lean_object* v_00_u03b2_120_, lean_object* v_a_121_, lean_object* v_motive_122_, lean_object* v_x_123_, lean_object* v_h__1_124_, lean_object* v_h__2_125_){
_start:
{
lean_object* v_res_126_; 
v_res_126_ = l___private_Std_Data_DHashMap_Internal_WF_0__Std_DHashMap_Internal_Raw_u2080_alter_u2098_match__1_splitter(v_00_u03b1_119_, v_00_u03b2_120_, v_a_121_, v_motive_122_, v_x_123_, v_h__1_124_, v_h__2_125_);
lean_dec(v_a_121_);
return v_res_126_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_DHashMap_Internal_Raw_u2080_Const_alter_u2098_match__1_splitter___redArg(lean_object* v_x_127_, lean_object* v_h__1_128_, lean_object* v_h__2_129_){
_start:
{
if (lean_obj_tag(v_x_127_) == 0)
{
lean_object* v___x_130_; lean_object* v___x_131_; 
lean_dec(v_h__2_129_);
v___x_130_ = lean_box(0);
v___x_131_ = lean_apply_1(v_h__1_128_, v___x_130_);
return v___x_131_;
}
else
{
lean_object* v_val_132_; lean_object* v___x_133_; 
lean_dec(v_h__1_128_);
v_val_132_ = lean_ctor_get(v_x_127_, 0);
lean_inc(v_val_132_);
lean_dec_ref_known(v_x_127_, 1);
v___x_133_ = lean_apply_1(v_h__2_129_, v_val_132_);
return v___x_133_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_DHashMap_Internal_Raw_u2080_Const_alter_u2098_match__1_splitter(lean_object* v_00_u03b2_134_, lean_object* v_motive_135_, lean_object* v_x_136_, lean_object* v_h__1_137_, lean_object* v_h__2_138_){
_start:
{
if (lean_obj_tag(v_x_136_) == 0)
{
lean_object* v___x_139_; lean_object* v___x_140_; 
lean_dec(v_h__2_138_);
v___x_139_ = lean_box(0);
v___x_140_ = lean_apply_1(v_h__1_137_, v___x_139_);
return v___x_140_;
}
else
{
lean_object* v_val_141_; lean_object* v___x_142_; 
lean_dec(v_h__1_137_);
v_val_141_ = lean_ctor_get(v_x_136_, 0);
lean_inc(v_val_141_);
lean_dec_ref_known(v_x_136_, 1);
v___x_142_ = lean_apply_1(v_h__2_138_, v_val_141_);
return v___x_142_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_DHashMap_Internal_Raw_u2080_insertList_u2098_match__1_splitter___redArg(lean_object* v_l_143_, lean_object* v_h__1_144_, lean_object* v_h__2_145_){
_start:
{
if (lean_obj_tag(v_l_143_) == 0)
{
lean_object* v___x_146_; lean_object* v___x_147_; 
lean_dec(v_h__2_145_);
v___x_146_ = lean_box(0);
v___x_147_ = lean_apply_1(v_h__1_144_, v___x_146_);
return v___x_147_;
}
else
{
lean_object* v_head_148_; lean_object* v_tail_149_; lean_object* v___x_150_; 
lean_dec(v_h__1_144_);
v_head_148_ = lean_ctor_get(v_l_143_, 0);
lean_inc(v_head_148_);
v_tail_149_ = lean_ctor_get(v_l_143_, 1);
lean_inc(v_tail_149_);
lean_dec_ref_known(v_l_143_, 2);
v___x_150_ = lean_apply_2(v_h__2_145_, v_head_148_, v_tail_149_);
return v___x_150_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_DHashMap_Internal_Raw_u2080_insertList_u2098_match__1_splitter(lean_object* v_00_u03b1_151_, lean_object* v_00_u03b2_152_, lean_object* v_motive_153_, lean_object* v_l_154_, lean_object* v_h__1_155_, lean_object* v_h__2_156_){
_start:
{
if (lean_obj_tag(v_l_154_) == 0)
{
lean_object* v___x_157_; lean_object* v___x_158_; 
lean_dec(v_h__2_156_);
v___x_157_ = lean_box(0);
v___x_158_ = lean_apply_1(v_h__1_155_, v___x_157_);
return v___x_158_;
}
else
{
lean_object* v_head_159_; lean_object* v_tail_160_; lean_object* v___x_161_; 
lean_dec(v_h__1_155_);
v_head_159_ = lean_ctor_get(v_l_154_, 0);
lean_inc(v_head_159_);
v_tail_160_ = lean_ctor_get(v_l_154_, 1);
lean_inc(v_tail_160_);
lean_dec_ref_known(v_l_154_, 2);
v___x_161_ = lean_apply_2(v_h__2_156_, v_head_159_, v_tail_160_);
return v___x_161_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_Internal_List_getEntry_x3f_match__1_splitter___redArg(lean_object* v_x_162_, lean_object* v_h__1_163_, lean_object* v_h__2_164_){
_start:
{
if (lean_obj_tag(v_x_162_) == 0)
{
lean_object* v___x_165_; lean_object* v___x_166_; 
lean_dec(v_h__2_164_);
v___x_165_ = lean_box(0);
v___x_166_ = lean_apply_1(v_h__1_163_, v___x_165_);
return v___x_166_;
}
else
{
lean_object* v_head_167_; lean_object* v_tail_168_; lean_object* v_fst_169_; lean_object* v_snd_170_; lean_object* v___x_171_; 
lean_dec(v_h__1_163_);
v_head_167_ = lean_ctor_get(v_x_162_, 0);
lean_inc(v_head_167_);
v_tail_168_ = lean_ctor_get(v_x_162_, 1);
lean_inc(v_tail_168_);
lean_dec_ref_known(v_x_162_, 2);
v_fst_169_ = lean_ctor_get(v_head_167_, 0);
lean_inc(v_fst_169_);
v_snd_170_ = lean_ctor_get(v_head_167_, 1);
lean_inc(v_snd_170_);
lean_dec(v_head_167_);
v___x_171_ = lean_apply_3(v_h__2_164_, v_fst_169_, v_snd_170_, v_tail_168_);
return v___x_171_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_Internal_List_getEntry_x3f_match__1_splitter(lean_object* v_00_u03b1_172_, lean_object* v_00_u03b2_173_, lean_object* v_motive_174_, lean_object* v_x_175_, lean_object* v_h__1_176_, lean_object* v_h__2_177_){
_start:
{
if (lean_obj_tag(v_x_175_) == 0)
{
lean_object* v___x_178_; lean_object* v___x_179_; 
lean_dec(v_h__2_177_);
v___x_178_ = lean_box(0);
v___x_179_ = lean_apply_1(v_h__1_176_, v___x_178_);
return v___x_179_;
}
else
{
lean_object* v_head_180_; lean_object* v_tail_181_; lean_object* v_fst_182_; lean_object* v_snd_183_; lean_object* v___x_184_; 
lean_dec(v_h__1_176_);
v_head_180_ = lean_ctor_get(v_x_175_, 0);
lean_inc(v_head_180_);
v_tail_181_ = lean_ctor_get(v_x_175_, 1);
lean_inc(v_tail_181_);
lean_dec_ref_known(v_x_175_, 2);
v_fst_182_ = lean_ctor_get(v_head_180_, 0);
lean_inc(v_fst_182_);
v_snd_183_ = lean_ctor_get(v_head_180_, 1);
lean_inc(v_snd_183_);
lean_dec(v_head_180_);
v___x_184_ = lean_apply_3(v_h__2_177_, v_fst_182_, v_snd_183_, v_tail_181_);
return v___x_184_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_DHashMap_Internal_Raw_u2080_eraseList_u2098_match__1_splitter___redArg(lean_object* v_l_185_, lean_object* v_h__1_186_, lean_object* v_h__2_187_){
_start:
{
if (lean_obj_tag(v_l_185_) == 0)
{
lean_object* v___x_188_; lean_object* v___x_189_; 
lean_dec(v_h__2_187_);
v___x_188_ = lean_box(0);
v___x_189_ = lean_apply_1(v_h__1_186_, v___x_188_);
return v___x_189_;
}
else
{
lean_object* v_head_190_; lean_object* v_tail_191_; lean_object* v___x_192_; 
lean_dec(v_h__1_186_);
v_head_190_ = lean_ctor_get(v_l_185_, 0);
lean_inc(v_head_190_);
v_tail_191_ = lean_ctor_get(v_l_185_, 1);
lean_inc(v_tail_191_);
lean_dec_ref_known(v_l_185_, 2);
v___x_192_ = lean_apply_2(v_h__2_187_, v_head_190_, v_tail_191_);
return v___x_192_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_DHashMap_Internal_Raw_u2080_eraseList_u2098_match__1_splitter(lean_object* v_00_u03b1_193_, lean_object* v_motive_194_, lean_object* v_l_195_, lean_object* v_h__1_196_, lean_object* v_h__2_197_){
_start:
{
if (lean_obj_tag(v_l_195_) == 0)
{
lean_object* v___x_198_; lean_object* v___x_199_; 
lean_dec(v_h__2_197_);
v___x_198_ = lean_box(0);
v___x_199_ = lean_apply_1(v_h__1_196_, v___x_198_);
return v___x_199_;
}
else
{
lean_object* v_head_200_; lean_object* v_tail_201_; lean_object* v___x_202_; 
lean_dec(v_h__1_196_);
v_head_200_ = lean_ctor_get(v_l_195_, 0);
lean_inc(v_head_200_);
v_tail_201_ = lean_ctor_get(v_l_195_, 1);
lean_inc(v_tail_201_);
lean_dec_ref_known(v_l_195_, 2);
v___x_202_ = lean_apply_2(v_h__2_197_, v_head_200_, v_tail_201_);
return v___x_202_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_Internal_List_insertListIfNewUnit_match__1_splitter___redArg(lean_object* v_toInsert_203_, lean_object* v_h__1_204_, lean_object* v_h__2_205_){
_start:
{
if (lean_obj_tag(v_toInsert_203_) == 0)
{
lean_object* v___x_206_; lean_object* v___x_207_; 
lean_dec(v_h__2_205_);
v___x_206_ = lean_box(0);
v___x_207_ = lean_apply_1(v_h__1_204_, v___x_206_);
return v___x_207_;
}
else
{
lean_object* v_head_208_; lean_object* v_tail_209_; lean_object* v___x_210_; 
lean_dec(v_h__1_204_);
v_head_208_ = lean_ctor_get(v_toInsert_203_, 0);
lean_inc(v_head_208_);
v_tail_209_ = lean_ctor_get(v_toInsert_203_, 1);
lean_inc(v_tail_209_);
lean_dec_ref_known(v_toInsert_203_, 2);
v___x_210_ = lean_apply_2(v_h__2_205_, v_head_208_, v_tail_209_);
return v___x_210_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_Internal_List_insertListIfNewUnit_match__1_splitter(lean_object* v_00_u03b1_211_, lean_object* v_motive_212_, lean_object* v_toInsert_213_, lean_object* v_h__1_214_, lean_object* v_h__2_215_){
_start:
{
if (lean_obj_tag(v_toInsert_213_) == 0)
{
lean_object* v___x_216_; lean_object* v___x_217_; 
lean_dec(v_h__2_215_);
v___x_216_ = lean_box(0);
v___x_217_ = lean_apply_1(v_h__1_214_, v___x_216_);
return v___x_217_;
}
else
{
lean_object* v_head_218_; lean_object* v_tail_219_; lean_object* v___x_220_; 
lean_dec(v_h__1_214_);
v_head_218_ = lean_ctor_get(v_toInsert_213_, 0);
lean_inc(v_head_218_);
v_tail_219_ = lean_ctor_get(v_toInsert_213_, 1);
lean_inc(v_tail_219_);
lean_dec_ref_known(v_toInsert_213_, 2);
v___x_220_ = lean_apply_2(v_h__2_215_, v_head_218_, v_tail_219_);
return v___x_220_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_DHashMap_Internal_Raw_u2080_interSmallerFn_match__1_splitter___redArg(lean_object* v_x_221_, lean_object* v_h__1_222_, lean_object* v_h__2_223_){
_start:
{
if (lean_obj_tag(v_x_221_) == 0)
{
lean_object* v___x_224_; lean_object* v___x_225_; 
lean_dec(v_h__1_222_);
v___x_224_ = lean_box(0);
v___x_225_ = lean_apply_1(v_h__2_223_, v___x_224_);
return v___x_225_;
}
else
{
lean_object* v_val_226_; lean_object* v___x_227_; 
lean_dec(v_h__2_223_);
v_val_226_ = lean_ctor_get(v_x_221_, 0);
lean_inc(v_val_226_);
lean_dec_ref_known(v_x_221_, 1);
v___x_227_ = lean_apply_1(v_h__1_222_, v_val_226_);
return v___x_227_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_DHashMap_Internal_Raw_u2080_interSmallerFn_match__1_splitter(lean_object* v_00_u03b1_228_, lean_object* v_00_u03b2_229_, lean_object* v_motive_230_, lean_object* v_x_231_, lean_object* v_h__1_232_, lean_object* v_h__2_233_){
_start:
{
if (lean_obj_tag(v_x_231_) == 0)
{
lean_object* v___x_234_; lean_object* v___x_235_; 
lean_dec(v_h__1_232_);
v___x_234_ = lean_box(0);
v___x_235_ = lean_apply_1(v_h__2_233_, v___x_234_);
return v___x_235_;
}
else
{
lean_object* v_val_236_; lean_object* v___x_237_; 
lean_dec(v_h__2_233_);
v_val_236_ = lean_ctor_get(v_x_231_, 0);
lean_inc(v_val_236_);
lean_dec_ref_known(v_x_231_, 1);
v___x_237_ = lean_apply_1(v_h__1_232_, v_val_236_);
return v___x_237_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_DHashMap_Internal_Raw_u2080_interSmallerFn_u2098_match__1_splitter___redArg(lean_object* v_x_238_, lean_object* v_h__1_239_, lean_object* v_h__2_240_){
_start:
{
if (lean_obj_tag(v_x_238_) == 0)
{
lean_object* v___x_241_; lean_object* v___x_242_; 
lean_dec(v_h__1_239_);
v___x_241_ = lean_box(0);
v___x_242_ = lean_apply_1(v_h__2_240_, v___x_241_);
return v___x_242_;
}
else
{
lean_object* v_val_243_; lean_object* v___x_244_; 
lean_dec(v_h__2_240_);
v_val_243_ = lean_ctor_get(v_x_238_, 0);
lean_inc(v_val_243_);
lean_dec_ref_known(v_x_238_, 1);
v___x_244_ = lean_apply_1(v_h__1_239_, v_val_243_);
return v___x_244_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_DHashMap_Internal_Raw_u2080_interSmallerFn_u2098_match__1_splitter(lean_object* v_00_u03b1_245_, lean_object* v_00_u03b2_246_, lean_object* v_motive_247_, lean_object* v_x_248_, lean_object* v_h__1_249_, lean_object* v_h__2_250_){
_start:
{
if (lean_obj_tag(v_x_248_) == 0)
{
lean_object* v___x_251_; lean_object* v___x_252_; 
lean_dec(v_h__1_249_);
v___x_251_ = lean_box(0);
v___x_252_ = lean_apply_1(v_h__2_250_, v___x_251_);
return v___x_252_;
}
else
{
lean_object* v_val_253_; lean_object* v___x_254_; 
lean_dec(v_h__2_250_);
v_val_253_ = lean_ctor_get(v_x_248_, 0);
lean_inc(v_val_253_);
lean_dec_ref_known(v_x_248_, 1);
v___x_254_ = lean_apply_1(v_h__1_249_, v_val_253_);
return v___x_254_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___lam__0(lean_object* v_inst_255_, lean_object* v_inst_256_, lean_object* v_m_u2081_257_, lean_object* v_x1_258_, lean_object* v_x2_259_, lean_object* v_x3_260_){
_start:
{
lean_object* v___x_261_; 
v___x_261_ = l_Std_DHashMap_Internal_Raw_u2080_interSmallerFn_u2098___redArg(v_inst_255_, v_inst_256_, v_m_u2081_257_, v_x1_258_, v_x2_259_);
return v___x_261_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___lam__0___boxed(lean_object* v_inst_262_, lean_object* v_inst_263_, lean_object* v_m_u2081_264_, lean_object* v_x1_265_, lean_object* v_x2_266_, lean_object* v_x3_267_){
_start:
{
lean_object* v_res_268_; 
v_res_268_ = l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___lam__0(v_inst_262_, v_inst_263_, v_m_u2081_264_, v_x1_265_, v_x2_266_, v_x3_267_);
lean_dec(v_x3_267_);
lean_dec_ref(v_m_u2081_264_);
return v_res_268_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___lam__1(lean_object* v___x_269_, lean_object* v___f_270_, lean_object* v_acc_271_, lean_object* v_l_272_){
_start:
{
lean_object* v___x_273_; 
v___x_273_ = l_Std_DHashMap_Internal_AssocList_foldlM___redArg(v___x_269_, v___f_270_, v_acc_271_, v_l_272_);
return v___x_273_;
}
}
static lean_object* _init_l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__10(void){
_start:
{
lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; 
v___x_293_ = lean_box(0);
v___x_294_ = lean_unsigned_to_nat(16u);
v___x_295_ = lean_mk_array(v___x_294_, v___x_293_);
return v___x_295_;
}
}
static lean_object* _init_l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__11(void){
_start:
{
lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; 
v___x_296_ = lean_obj_once(&l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__10, &l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__10_once, _init_l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__10);
v___x_297_ = lean_unsigned_to_nat(0u);
v___x_298_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_298_, 0, v___x_297_);
lean_ctor_set(v___x_298_, 1, v___x_296_);
return v___x_298_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg(lean_object* v_inst_299_, lean_object* v_inst_300_, lean_object* v_m_u2081_301_, lean_object* v_m_u2082_302_){
_start:
{
lean_object* v___x_303_; lean_object* v_buckets_304_; lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; uint8_t v___x_308_; 
v___x_303_ = ((lean_object*)(l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__9));
v_buckets_304_ = lean_ctor_get(v_m_u2082_302_, 1);
lean_inc_ref(v_buckets_304_);
lean_dec_ref(v_m_u2082_302_);
v___x_305_ = lean_unsigned_to_nat(0u);
v___x_306_ = lean_obj_once(&l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__11, &l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__11_once, _init_l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___closed__11);
v___x_307_ = lean_array_get_size(v_buckets_304_);
v___x_308_ = lean_nat_dec_lt(v___x_305_, v___x_307_);
if (v___x_308_ == 0)
{
lean_dec_ref(v_buckets_304_);
lean_dec_ref(v_m_u2081_301_);
lean_dec_ref(v_inst_300_);
lean_dec_ref(v_inst_299_);
return v___x_306_;
}
else
{
lean_object* v___f_309_; lean_object* v___f_310_; size_t v___x_311_; size_t v___x_312_; lean_object* v___x_313_; 
v___f_309_ = lean_alloc_closure((void*)(l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_309_, 0, v_inst_299_);
lean_closure_set(v___f_309_, 1, v_inst_300_);
lean_closure_set(v___f_309_, 2, v_m_u2081_301_);
v___f_310_ = lean_alloc_closure((void*)(l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg___lam__1), 4, 2);
lean_closure_set(v___f_310_, 0, v___x_303_);
lean_closure_set(v___f_310_, 1, v___f_309_);
v___x_311_ = ((size_t)0ULL);
v___x_312_ = lean_usize_of_nat(v___x_307_);
v___x_313_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_303_, v___f_310_, v_buckets_304_, v___x_311_, v___x_312_, v___x_306_);
return v___x_313_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098(lean_object* v_00_u03b1_314_, lean_object* v_00_u03b2_315_, lean_object* v_inst_316_, lean_object* v_inst_317_, lean_object* v_m_u2081_318_, lean_object* v_m_u2082_319_){
_start:
{
lean_object* v___x_320_; 
v___x_320_ = l_Std_DHashMap_Internal_Raw_u2080_interSmaller_u2098___redArg(v_inst_316_, v_inst_317_, v_m_u2081_318_, v_m_u2082_319_);
return v___x_320_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_DHashMap_Internal_Raw_u2080_Const_insertList_u2098_match__1_splitter___redArg(lean_object* v_l_321_, lean_object* v_h__1_322_, lean_object* v_h__2_323_){
_start:
{
if (lean_obj_tag(v_l_321_) == 0)
{
lean_object* v___x_324_; lean_object* v___x_325_; 
lean_dec(v_h__2_323_);
v___x_324_ = lean_box(0);
v___x_325_ = lean_apply_1(v_h__1_322_, v___x_324_);
return v___x_325_;
}
else
{
lean_object* v_head_326_; lean_object* v_tail_327_; lean_object* v___x_328_; 
lean_dec(v_h__1_322_);
v_head_326_ = lean_ctor_get(v_l_321_, 0);
lean_inc(v_head_326_);
v_tail_327_ = lean_ctor_get(v_l_321_, 1);
lean_inc(v_tail_327_);
lean_dec_ref_known(v_l_321_, 2);
v___x_328_ = lean_apply_2(v_h__2_323_, v_head_326_, v_tail_327_);
return v___x_328_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_WF_0__Std_DHashMap_Internal_Raw_u2080_Const_insertList_u2098_match__1_splitter(lean_object* v_00_u03b1_329_, lean_object* v_00_u03b2_330_, lean_object* v_motive_331_, lean_object* v_l_332_, lean_object* v_h__1_333_, lean_object* v_h__2_334_){
_start:
{
if (lean_obj_tag(v_l_332_) == 0)
{
lean_object* v___x_335_; lean_object* v___x_336_; 
lean_dec(v_h__2_334_);
v___x_335_ = lean_box(0);
v___x_336_ = lean_apply_1(v_h__1_333_, v___x_335_);
return v___x_336_;
}
else
{
lean_object* v_head_337_; lean_object* v_tail_338_; lean_object* v___x_339_; 
lean_dec(v_h__1_333_);
v_head_337_ = lean_ctor_get(v_l_332_, 0);
lean_inc(v_head_337_);
v_tail_338_ = lean_ctor_get(v_l_332_, 1);
lean_inc(v_tail_338_);
lean_dec_ref_known(v_l_332_, 2);
v___x_339_ = lean_apply_2(v_h__2_334_, v_head_337_, v_tail_338_);
return v___x_339_;
}
}
}
lean_object* runtime_initialize_Std_Data_Internal_List_Associative(uint8_t builtin);
lean_object* runtime_initialize_Std_Data_DHashMap_Raw(uint8_t builtin);
lean_object* runtime_initialize_Std_Data_DHashMap_Internal_Defs(uint8_t builtin);
lean_object* runtime_initialize_Std_Data_DHashMap_Internal_Model(uint8_t builtin);
lean_object* runtime_initialize_Std_Data_DHashMap_Internal_AssocList_Basic(uint8_t builtin);
lean_object* runtime_initialize_Std_Data_DHashMap_RawDef(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_Bootstrap(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_Nat_TakeDrop(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_TakeDrop(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Data_DHashMap_Internal_WF(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Data_Internal_List_Associative(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_DHashMap_Raw(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_DHashMap_Internal_Defs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_DHashMap_Internal_Model(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_DHashMap_Internal_AssocList_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_DHashMap_RawDef(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_Bootstrap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Nat_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Data_DHashMap_Internal_WF(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Data_Internal_List_Associative(uint8_t builtin);
lean_object* initialize_Std_Data_DHashMap_Raw(uint8_t builtin);
lean_object* initialize_Std_Data_DHashMap_Internal_Defs(uint8_t builtin);
lean_object* initialize_Std_Data_DHashMap_Internal_Model(uint8_t builtin);
lean_object* initialize_Std_Data_DHashMap_Internal_AssocList_Basic(uint8_t builtin);
lean_object* initialize_Std_Data_DHashMap_RawDef(uint8_t builtin);
lean_object* initialize_Init_Data_Array_Bootstrap(uint8_t builtin);
lean_object* initialize_Init_Data_List_Nat_TakeDrop(uint8_t builtin);
lean_object* initialize_Init_Data_List_TakeDrop(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Data_DHashMap_Internal_WF(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Data_Internal_List_Associative(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Data_DHashMap_Raw(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Data_DHashMap_Internal_Defs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Data_DHashMap_Internal_Model(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Data_DHashMap_Internal_AssocList_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Data_DHashMap_RawDef(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Array_Bootstrap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_Nat_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_DHashMap_Internal_WF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Data_DHashMap_Internal_WF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Data_DHashMap_Internal_WF(builtin);
}
#ifdef __cplusplus
}
#endif
