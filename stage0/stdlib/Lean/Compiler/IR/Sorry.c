// Lean compiler output
// Module: Lean.Compiler.IR.Sorry
// Imports: public import Lean.Compiler.IR.CompilerM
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
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_IR_findRecordedSorryDep_x3f(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_IR_findDecl___redArg(lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_IR_Alt_body(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t l_Lean_IR_FnBody_isTerminal(lean_object*);
lean_object* l_Lean_IR_FnBody_body(lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
static const lean_string_object l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "sorryAx"};
static const lean_object* l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___redArg___closed__0 = (const lean_object*)&l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(196, 190, 164, 146, 38, 179, 69, 72)}};
static const lean_object* l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___redArg___closed__1 = (const lean_object*)&l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___redArg___closed__1_value;
static const lean_ctor_object l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___redArg___closed__2 = (const lean_object*)&l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___redArg___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Sorry_visitExpr___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Sorry_visitExpr___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Sorry_visitExpr(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Sorry_visitExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Sorry_visitFnBody(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Sorry_visitFnBody_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Sorry_visitFnBody_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Sorry_visitFnBody___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Sorry_visitDecl(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Sorry_visitDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Sorry_collect_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Sorry_collect_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Sorry_collect(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Sorry_collect___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_updateSorryDep_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_updateSorryDep_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_IR_updateSorryDep___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_IR_updateSorryDep___closed__0 = (const lean_object*)&l_Lean_IR_updateSorryDep___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_IR_updateSorryDep(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_updateSorryDep___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___redArg(lean_object* v_f_6_, lean_object* v_a_7_, lean_object* v_a_8_){
_start:
{
lean_object* v_g_11_; lean_object* v___y_12_; lean_object* v___y_22_; lean_object* v___y_23_; lean_object* v___x_31_; uint8_t v___x_32_; 
v___x_31_ = ((lean_object*)(l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___redArg___closed__1));
v___x_32_ = lean_name_eq(v_f_6_, v___x_31_);
if (v___x_32_ == 0)
{
lean_object* v_localSorryMap_33_; lean_object* v___x_34_; 
v_localSorryMap_33_ = lean_ctor_get(v_a_7_, 0);
v___x_34_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_localSorryMap_33_, v_f_6_);
if (lean_obj_tag(v___x_34_) == 1)
{
lean_object* v_val_35_; 
v_val_35_ = lean_ctor_get(v___x_34_, 0);
lean_inc(v_val_35_);
lean_dec_ref_known(v___x_34_, 1);
v_g_11_ = v_val_35_;
v___y_12_ = v_a_7_;
goto v___jp_10_;
}
else
{
lean_object* v___x_36_; 
lean_dec(v___x_34_);
lean_inc(v_f_6_);
v___x_36_ = l_Lean_IR_findDecl___redArg(v_f_6_, v_a_8_);
if (lean_obj_tag(v___x_36_) == 0)
{
lean_object* v_a_37_; 
v_a_37_ = lean_ctor_get(v___x_36_, 0);
lean_inc(v_a_37_);
lean_dec_ref_known(v___x_36_, 1);
if (lean_obj_tag(v_a_37_) == 1)
{
lean_object* v_val_38_; 
v_val_38_ = lean_ctor_get(v_a_37_, 0);
lean_inc(v_val_38_);
lean_dec_ref_known(v_a_37_, 1);
if (lean_obj_tag(v_val_38_) == 0)
{
lean_object* v_info_39_; lean_object* v_sorryDep_x3f_40_; 
v_info_39_ = lean_ctor_get(v_val_38_, 4);
lean_inc_ref(v_info_39_);
lean_dec_ref_known(v_val_38_, 5);
v_sorryDep_x3f_40_ = lean_ctor_get(v_info_39_, 0);
lean_inc(v_sorryDep_x3f_40_);
lean_dec_ref(v_info_39_);
if (lean_obj_tag(v_sorryDep_x3f_40_) == 1)
{
lean_object* v_val_41_; 
v_val_41_ = lean_ctor_get(v_sorryDep_x3f_40_, 0);
lean_inc(v_val_41_);
lean_dec_ref_known(v_sorryDep_x3f_40_, 1);
v_g_11_ = v_val_41_;
v___y_12_ = v_a_7_;
goto v___jp_10_;
}
else
{
lean_dec(v_sorryDep_x3f_40_);
v___y_22_ = v_a_7_;
v___y_23_ = v_a_8_;
goto v___jp_21_;
}
}
else
{
lean_dec(v_val_38_);
v___y_22_ = v_a_7_;
v___y_23_ = v_a_8_;
goto v___jp_21_;
}
}
else
{
lean_dec(v_a_37_);
v___y_22_ = v_a_7_;
v___y_23_ = v_a_8_;
goto v___jp_21_;
}
}
else
{
lean_object* v_a_42_; lean_object* v___x_44_; uint8_t v_isShared_45_; uint8_t v_isSharedCheck_49_; 
lean_dec_ref(v_a_7_);
lean_dec(v_f_6_);
v_a_42_ = lean_ctor_get(v___x_36_, 0);
v_isSharedCheck_49_ = !lean_is_exclusive(v___x_36_);
if (v_isSharedCheck_49_ == 0)
{
v___x_44_ = v___x_36_;
v_isShared_45_ = v_isSharedCheck_49_;
goto v_resetjp_43_;
}
else
{
lean_inc(v_a_42_);
lean_dec(v___x_36_);
v___x_44_ = lean_box(0);
v_isShared_45_ = v_isSharedCheck_49_;
goto v_resetjp_43_;
}
v_resetjp_43_:
{
lean_object* v___x_47_; 
if (v_isShared_45_ == 0)
{
v___x_47_ = v___x_44_;
goto v_reusejp_46_;
}
else
{
lean_object* v_reuseFailAlloc_48_; 
v_reuseFailAlloc_48_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_48_, 0, v_a_42_);
v___x_47_ = v_reuseFailAlloc_48_;
goto v_reusejp_46_;
}
v_reusejp_46_:
{
return v___x_47_;
}
}
}
}
}
else
{
lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_52_; 
v___x_50_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_50_, 0, v_f_6_);
v___x_51_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_51_, 0, v___x_50_);
lean_ctor_set(v___x_51_, 1, v_a_7_);
v___x_52_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_52_, 0, v___x_51_);
return v___x_52_;
}
v___jp_10_:
{
lean_object* v___x_13_; uint8_t v___x_14_; 
v___x_13_ = ((lean_object*)(l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___redArg___closed__1));
v___x_14_ = lean_name_eq(v_g_11_, v___x_13_);
if (v___x_14_ == 0)
{
lean_object* v___x_15_; lean_object* v___x_16_; lean_object* v___x_17_; 
lean_dec(v_f_6_);
v___x_15_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_15_, 0, v_g_11_);
v___x_16_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_16_, 0, v___x_15_);
lean_ctor_set(v___x_16_, 1, v___y_12_);
v___x_17_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_17_, 0, v___x_16_);
return v___x_17_;
}
else
{
lean_object* v___x_18_; lean_object* v___x_19_; lean_object* v___x_20_; 
lean_dec(v_g_11_);
v___x_18_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_18_, 0, v_f_6_);
v___x_19_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_19_, 0, v___x_18_);
lean_ctor_set(v___x_19_, 1, v___y_12_);
v___x_20_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_20_, 0, v___x_19_);
return v___x_20_;
}
}
v___jp_21_:
{
lean_object* v___x_24_; lean_object* v_env_25_; lean_object* v___x_26_; 
v___x_24_ = lean_st_ref_get(v___y_23_);
v_env_25_ = lean_ctor_get(v___x_24_, 0);
lean_inc_ref(v_env_25_);
lean_dec(v___x_24_);
lean_inc(v_f_6_);
v___x_26_ = l_Lean_IR_findRecordedSorryDep_x3f(v_env_25_, v_f_6_);
if (lean_obj_tag(v___x_26_) == 1)
{
lean_object* v_val_27_; 
v_val_27_ = lean_ctor_get(v___x_26_, 0);
lean_inc(v_val_27_);
lean_dec_ref_known(v___x_26_, 1);
v_g_11_ = v_val_27_;
v___y_12_ = v___y_22_;
goto v___jp_10_;
}
else
{
lean_object* v___x_28_; lean_object* v___x_29_; lean_object* v___x_30_; 
lean_dec(v___x_26_);
lean_dec(v_f_6_);
v___x_28_ = ((lean_object*)(l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___redArg___closed__2));
v___x_29_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_29_, 0, v___x_28_);
lean_ctor_set(v___x_29_, 1, v___y_22_);
v___x_30_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_30_, 0, v___x_29_);
return v___x_30_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___redArg___boxed(lean_object* v_f_53_, lean_object* v_a_54_, lean_object* v_a_55_, lean_object* v_a_56_){
_start:
{
lean_object* v_res_57_; 
v_res_57_ = l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___redArg(v_f_53_, v_a_54_, v_a_55_);
lean_dec(v_a_55_);
return v_res_57_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f(lean_object* v_f_58_, lean_object* v_a_59_, lean_object* v_a_60_, lean_object* v_a_61_){
_start:
{
lean_object* v___x_63_; 
v___x_63_ = l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___redArg(v_f_58_, v_a_59_, v_a_61_);
return v___x_63_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___boxed(lean_object* v_f_64_, lean_object* v_a_65_, lean_object* v_a_66_, lean_object* v_a_67_, lean_object* v_a_68_){
_start:
{
lean_object* v_res_69_; 
v_res_69_ = l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f(v_f_64_, v_a_65_, v_a_66_, v_a_67_);
lean_dec(v_a_67_);
lean_dec_ref(v_a_66_);
return v_res_69_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Sorry_visitExpr___redArg(lean_object* v_x_70_, lean_object* v_a_71_, lean_object* v_a_72_){
_start:
{
switch(lean_obj_tag(v_x_70_))
{
case 6:
{
lean_object* v_c_74_; lean_object* v___x_75_; 
v_c_74_ = lean_ctor_get(v_x_70_, 0);
lean_inc(v_c_74_);
lean_dec_ref_known(v_x_70_, 2);
v___x_75_ = l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___redArg(v_c_74_, v_a_71_, v_a_72_);
return v___x_75_;
}
case 7:
{
lean_object* v_c_76_; lean_object* v___x_77_; 
v_c_76_ = lean_ctor_get(v_x_70_, 0);
lean_inc(v_c_76_);
lean_dec_ref_known(v_x_70_, 2);
v___x_77_ = l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___redArg(v_c_76_, v_a_71_, v_a_72_);
return v___x_77_;
}
default: 
{
lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; 
lean_dec_ref(v_x_70_);
v___x_78_ = ((lean_object*)(l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___redArg___closed__2));
v___x_79_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_79_, 0, v___x_78_);
lean_ctor_set(v___x_79_, 1, v_a_71_);
v___x_80_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_80_, 0, v___x_79_);
return v___x_80_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Sorry_visitExpr___redArg___boxed(lean_object* v_x_81_, lean_object* v_a_82_, lean_object* v_a_83_, lean_object* v_a_84_){
_start:
{
lean_object* v_res_85_; 
v_res_85_ = l_Lean_IR_Sorry_visitExpr___redArg(v_x_81_, v_a_82_, v_a_83_);
lean_dec(v_a_83_);
return v_res_85_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Sorry_visitExpr(lean_object* v_x_86_, lean_object* v_a_87_, lean_object* v_a_88_, lean_object* v_a_89_){
_start:
{
lean_object* v___x_91_; 
v___x_91_ = l_Lean_IR_Sorry_visitExpr___redArg(v_x_86_, v_a_87_, v_a_89_);
return v___x_91_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Sorry_visitExpr___boxed(lean_object* v_x_92_, lean_object* v_a_93_, lean_object* v_a_94_, lean_object* v_a_95_, lean_object* v_a_96_){
_start:
{
lean_object* v_res_97_; 
v_res_97_ = l_Lean_IR_Sorry_visitExpr(v_x_92_, v_a_93_, v_a_94_, v_a_95_);
lean_dec(v_a_95_);
lean_dec_ref(v_a_94_);
return v_res_97_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Sorry_visitFnBody(lean_object* v_b_98_, lean_object* v_a_99_, lean_object* v_a_100_, lean_object* v_a_101_){
_start:
{
switch(lean_obj_tag(v_b_98_))
{
case 0:
{
lean_object* v_e_103_; lean_object* v_b_104_; lean_object* v___x_105_; 
v_e_103_ = lean_ctor_get(v_b_98_, 2);
lean_inc_ref(v_e_103_);
v_b_104_ = lean_ctor_get(v_b_98_, 3);
lean_inc(v_b_104_);
lean_dec_ref_known(v_b_98_, 4);
v___x_105_ = l_Lean_IR_Sorry_visitExpr___redArg(v_e_103_, v_a_99_, v_a_101_);
if (lean_obj_tag(v___x_105_) == 0)
{
lean_object* v_a_106_; lean_object* v_fst_107_; 
v_a_106_ = lean_ctor_get(v___x_105_, 0);
v_fst_107_ = lean_ctor_get(v_a_106_, 0);
if (lean_obj_tag(v_fst_107_) == 0)
{
lean_dec(v_b_104_);
return v___x_105_;
}
else
{
lean_object* v_snd_108_; 
lean_inc(v_a_106_);
lean_dec_ref_known(v___x_105_, 1);
v_snd_108_ = lean_ctor_get(v_a_106_, 1);
lean_inc(v_snd_108_);
lean_dec(v_a_106_);
v_b_98_ = v_b_104_;
v_a_99_ = v_snd_108_;
goto _start;
}
}
else
{
lean_dec(v_b_104_);
return v___x_105_;
}
}
case 1:
{
lean_object* v_v_110_; lean_object* v_b_111_; lean_object* v___x_112_; 
v_v_110_ = lean_ctor_get(v_b_98_, 2);
lean_inc(v_v_110_);
v_b_111_ = lean_ctor_get(v_b_98_, 3);
lean_inc(v_b_111_);
lean_dec_ref_known(v_b_98_, 4);
v___x_112_ = l_Lean_IR_Sorry_visitFnBody(v_v_110_, v_a_99_, v_a_100_, v_a_101_);
if (lean_obj_tag(v___x_112_) == 0)
{
lean_object* v_a_113_; lean_object* v_fst_114_; 
v_a_113_ = lean_ctor_get(v___x_112_, 0);
v_fst_114_ = lean_ctor_get(v_a_113_, 0);
if (lean_obj_tag(v_fst_114_) == 0)
{
lean_dec(v_b_111_);
return v___x_112_;
}
else
{
lean_object* v_snd_115_; 
lean_inc(v_a_113_);
lean_dec_ref_known(v___x_112_, 1);
v_snd_115_ = lean_ctor_get(v_a_113_, 1);
lean_inc(v_snd_115_);
lean_dec(v_a_113_);
v_b_98_ = v_b_111_;
v_a_99_ = v_snd_115_;
goto _start;
}
}
else
{
lean_dec(v_b_111_);
return v___x_112_;
}
}
case 9:
{
lean_object* v_cs_117_; lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; uint8_t v___x_121_; 
v_cs_117_ = lean_ctor_get(v_b_98_, 3);
lean_inc_ref(v_cs_117_);
lean_dec_ref_known(v_b_98_, 4);
v___x_118_ = lean_unsigned_to_nat(0u);
v___x_119_ = lean_array_get_size(v_cs_117_);
v___x_120_ = lean_box(0);
v___x_121_ = lean_nat_dec_lt(v___x_118_, v___x_119_);
if (v___x_121_ == 0)
{
lean_object* v___x_122_; lean_object* v___x_123_; lean_object* v___x_124_; 
lean_dec_ref(v_cs_117_);
v___x_122_ = ((lean_object*)(l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___redArg___closed__2));
v___x_123_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_123_, 0, v___x_122_);
lean_ctor_set(v___x_123_, 1, v_a_99_);
v___x_124_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_124_, 0, v___x_123_);
return v___x_124_;
}
else
{
size_t v___x_125_; size_t v___x_126_; lean_object* v___x_127_; 
v___x_125_ = ((size_t)0ULL);
v___x_126_ = lean_usize_of_nat(v___x_119_);
v___x_127_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Sorry_visitFnBody_spec__0(v_cs_117_, v___x_125_, v___x_126_, v___x_120_, v_a_99_, v_a_100_, v_a_101_);
lean_dec_ref(v_cs_117_);
return v___x_127_;
}
}
default: 
{
uint8_t v___x_128_; 
v___x_128_ = l_Lean_IR_FnBody_isTerminal(v_b_98_);
if (v___x_128_ == 0)
{
lean_object* v___x_129_; 
v___x_129_ = l_Lean_IR_FnBody_body(v_b_98_);
lean_dec(v_b_98_);
v_b_98_ = v___x_129_;
goto _start;
}
else
{
lean_object* v___x_131_; lean_object* v___x_132_; lean_object* v___x_133_; 
lean_dec(v_b_98_);
v___x_131_ = ((lean_object*)(l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___redArg___closed__2));
v___x_132_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_132_, 0, v___x_131_);
lean_ctor_set(v___x_132_, 1, v_a_99_);
v___x_133_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_133_, 0, v___x_132_);
return v___x_133_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Sorry_visitFnBody_spec__0(lean_object* v_as_134_, size_t v_i_135_, size_t v_stop_136_, lean_object* v_b_137_, lean_object* v___y_138_, lean_object* v___y_139_, lean_object* v___y_140_){
_start:
{
uint8_t v___x_142_; 
v___x_142_ = lean_usize_dec_eq(v_i_135_, v_stop_136_);
if (v___x_142_ == 0)
{
lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; 
v___x_143_ = lean_array_uget_borrowed(v_as_134_, v_i_135_);
v___x_144_ = l_Lean_IR_Alt_body(v___x_143_);
v___x_145_ = l_Lean_IR_Sorry_visitFnBody(v___x_144_, v___y_138_, v___y_139_, v___y_140_);
if (lean_obj_tag(v___x_145_) == 0)
{
lean_object* v_a_146_; lean_object* v_fst_147_; 
v_a_146_ = lean_ctor_get(v___x_145_, 0);
v_fst_147_ = lean_ctor_get(v_a_146_, 0);
if (lean_obj_tag(v_fst_147_) == 0)
{
return v___x_145_;
}
else
{
lean_object* v_snd_148_; lean_object* v_a_149_; size_t v___x_150_; size_t v___x_151_; 
lean_inc_ref(v_fst_147_);
lean_inc(v_a_146_);
lean_dec_ref_known(v___x_145_, 1);
v_snd_148_ = lean_ctor_get(v_a_146_, 1);
lean_inc(v_snd_148_);
lean_dec(v_a_146_);
v_a_149_ = lean_ctor_get(v_fst_147_, 0);
lean_inc(v_a_149_);
lean_dec_ref_known(v_fst_147_, 1);
v___x_150_ = ((size_t)1ULL);
v___x_151_ = lean_usize_add(v_i_135_, v___x_150_);
v_i_135_ = v___x_151_;
v_b_137_ = v_a_149_;
v___y_138_ = v_snd_148_;
goto _start;
}
}
else
{
return v___x_145_;
}
}
else
{
lean_object* v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; 
v___x_153_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_153_, 0, v_b_137_);
v___x_154_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_154_, 0, v___x_153_);
lean_ctor_set(v___x_154_, 1, v___y_138_);
v___x_155_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_155_, 0, v___x_154_);
return v___x_155_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Sorry_visitFnBody_spec__0___boxed(lean_object* v_as_156_, lean_object* v_i_157_, lean_object* v_stop_158_, lean_object* v_b_159_, lean_object* v___y_160_, lean_object* v___y_161_, lean_object* v___y_162_, lean_object* v___y_163_){
_start:
{
size_t v_i_boxed_164_; size_t v_stop_boxed_165_; lean_object* v_res_166_; 
v_i_boxed_164_ = lean_unbox_usize(v_i_157_);
lean_dec(v_i_157_);
v_stop_boxed_165_ = lean_unbox_usize(v_stop_158_);
lean_dec(v_stop_158_);
v_res_166_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Sorry_visitFnBody_spec__0(v_as_156_, v_i_boxed_164_, v_stop_boxed_165_, v_b_159_, v___y_160_, v___y_161_, v___y_162_);
lean_dec(v___y_162_);
lean_dec_ref(v___y_161_);
lean_dec_ref(v_as_156_);
return v_res_166_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Sorry_visitFnBody___boxed(lean_object* v_b_167_, lean_object* v_a_168_, lean_object* v_a_169_, lean_object* v_a_170_, lean_object* v_a_171_){
_start:
{
lean_object* v_res_172_; 
v_res_172_ = l_Lean_IR_Sorry_visitFnBody(v_b_167_, v_a_168_, v_a_169_, v_a_170_);
lean_dec(v_a_170_);
lean_dec_ref(v_a_169_);
return v_res_172_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Sorry_visitDecl(lean_object* v_d_173_, lean_object* v_a_174_, lean_object* v_a_175_, lean_object* v_a_176_){
_start:
{
if (lean_obj_tag(v_d_173_) == 0)
{
lean_object* v_f_178_; lean_object* v_body_179_; lean_object* v_localSorryMap_180_; lean_object* v___x_181_; 
v_f_178_ = lean_ctor_get(v_d_173_, 0);
lean_inc(v_f_178_);
v_body_179_ = lean_ctor_get(v_d_173_, 3);
lean_inc(v_body_179_);
lean_dec_ref_known(v_d_173_, 5);
v_localSorryMap_180_ = lean_ctor_get(v_a_174_, 0);
v___x_181_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_localSorryMap_180_, v_f_178_);
if (lean_obj_tag(v___x_181_) == 0)
{
lean_object* v___x_182_; 
v___x_182_ = l_Lean_IR_Sorry_visitFnBody(v_body_179_, v_a_174_, v_a_175_, v_a_176_);
if (lean_obj_tag(v___x_182_) == 0)
{
lean_object* v_a_183_; lean_object* v___x_185_; uint8_t v_isShared_186_; uint8_t v_isSharedCheck_225_; 
v_a_183_ = lean_ctor_get(v___x_182_, 0);
v_isSharedCheck_225_ = !lean_is_exclusive(v___x_182_);
if (v_isSharedCheck_225_ == 0)
{
v___x_185_ = v___x_182_;
v_isShared_186_ = v_isSharedCheck_225_;
goto v_resetjp_184_;
}
else
{
lean_inc(v_a_183_);
lean_dec(v___x_182_);
v___x_185_ = lean_box(0);
v_isShared_186_ = v_isSharedCheck_225_;
goto v_resetjp_184_;
}
v_resetjp_184_:
{
lean_object* v_fst_187_; 
v_fst_187_ = lean_ctor_get(v_a_183_, 0);
if (lean_obj_tag(v_fst_187_) == 0)
{
lean_object* v_snd_188_; lean_object* v___x_190_; uint8_t v_isShared_191_; uint8_t v_isSharedCheck_210_; 
lean_inc_ref(v_fst_187_);
v_snd_188_ = lean_ctor_get(v_a_183_, 1);
v_isSharedCheck_210_ = !lean_is_exclusive(v_a_183_);
if (v_isSharedCheck_210_ == 0)
{
lean_object* v_unused_211_; 
v_unused_211_ = lean_ctor_get(v_a_183_, 0);
lean_dec(v_unused_211_);
v___x_190_ = v_a_183_;
v_isShared_191_ = v_isSharedCheck_210_;
goto v_resetjp_189_;
}
else
{
lean_inc(v_snd_188_);
lean_dec(v_a_183_);
v___x_190_ = lean_box(0);
v_isShared_191_ = v_isSharedCheck_210_;
goto v_resetjp_189_;
}
v_resetjp_189_:
{
lean_object* v_a_192_; lean_object* v_localSorryMap_193_; lean_object* v___x_195_; uint8_t v_isShared_196_; uint8_t v_isSharedCheck_209_; 
v_a_192_ = lean_ctor_get(v_fst_187_, 0);
lean_inc(v_a_192_);
lean_dec_ref_known(v_fst_187_, 1);
v_localSorryMap_193_ = lean_ctor_get(v_snd_188_, 0);
v_isSharedCheck_209_ = !lean_is_exclusive(v_snd_188_);
if (v_isSharedCheck_209_ == 0)
{
v___x_195_ = v_snd_188_;
v_isShared_196_ = v_isSharedCheck_209_;
goto v_resetjp_194_;
}
else
{
lean_inc(v_localSorryMap_193_);
lean_dec(v_snd_188_);
v___x_195_ = lean_box(0);
v_isShared_196_ = v_isSharedCheck_209_;
goto v_resetjp_194_;
}
v_resetjp_194_:
{
lean_object* v___x_197_; lean_object* v___x_198_; uint8_t v___x_199_; lean_object* v___x_201_; 
v___x_197_ = lean_box(0);
v___x_198_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_f_178_, v_a_192_, v_localSorryMap_193_);
v___x_199_ = 1;
if (v_isShared_196_ == 0)
{
lean_ctor_set(v___x_195_, 0, v___x_198_);
v___x_201_ = v___x_195_;
goto v_reusejp_200_;
}
else
{
lean_object* v_reuseFailAlloc_208_; 
v_reuseFailAlloc_208_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_208_, 0, v___x_198_);
v___x_201_ = v_reuseFailAlloc_208_;
goto v_reusejp_200_;
}
v_reusejp_200_:
{
lean_object* v___x_203_; 
lean_ctor_set_uint8(v___x_201_, sizeof(void*)*1, v___x_199_);
if (v_isShared_191_ == 0)
{
lean_ctor_set(v___x_190_, 1, v___x_201_);
lean_ctor_set(v___x_190_, 0, v___x_197_);
v___x_203_ = v___x_190_;
goto v_reusejp_202_;
}
else
{
lean_object* v_reuseFailAlloc_207_; 
v_reuseFailAlloc_207_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_207_, 0, v___x_197_);
lean_ctor_set(v_reuseFailAlloc_207_, 1, v___x_201_);
v___x_203_ = v_reuseFailAlloc_207_;
goto v_reusejp_202_;
}
v_reusejp_202_:
{
lean_object* v___x_205_; 
if (v_isShared_186_ == 0)
{
lean_ctor_set(v___x_185_, 0, v___x_203_);
v___x_205_ = v___x_185_;
goto v_reusejp_204_;
}
else
{
lean_object* v_reuseFailAlloc_206_; 
v_reuseFailAlloc_206_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_206_, 0, v___x_203_);
v___x_205_ = v_reuseFailAlloc_206_;
goto v_reusejp_204_;
}
v_reusejp_204_:
{
return v___x_205_;
}
}
}
}
}
}
else
{
lean_object* v_snd_212_; lean_object* v___x_214_; uint8_t v_isShared_215_; uint8_t v_isSharedCheck_223_; 
lean_dec(v_f_178_);
v_snd_212_ = lean_ctor_get(v_a_183_, 1);
v_isSharedCheck_223_ = !lean_is_exclusive(v_a_183_);
if (v_isSharedCheck_223_ == 0)
{
lean_object* v_unused_224_; 
v_unused_224_ = lean_ctor_get(v_a_183_, 0);
lean_dec(v_unused_224_);
v___x_214_ = v_a_183_;
v_isShared_215_ = v_isSharedCheck_223_;
goto v_resetjp_213_;
}
else
{
lean_inc(v_snd_212_);
lean_dec(v_a_183_);
v___x_214_ = lean_box(0);
v_isShared_215_ = v_isSharedCheck_223_;
goto v_resetjp_213_;
}
v_resetjp_213_:
{
lean_object* v___x_216_; lean_object* v___x_218_; 
v___x_216_ = lean_box(0);
if (v_isShared_215_ == 0)
{
lean_ctor_set(v___x_214_, 0, v___x_216_);
v___x_218_ = v___x_214_;
goto v_reusejp_217_;
}
else
{
lean_object* v_reuseFailAlloc_222_; 
v_reuseFailAlloc_222_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_222_, 0, v___x_216_);
lean_ctor_set(v_reuseFailAlloc_222_, 1, v_snd_212_);
v___x_218_ = v_reuseFailAlloc_222_;
goto v_reusejp_217_;
}
v_reusejp_217_:
{
lean_object* v___x_220_; 
if (v_isShared_186_ == 0)
{
lean_ctor_set(v___x_185_, 0, v___x_218_);
v___x_220_ = v___x_185_;
goto v_reusejp_219_;
}
else
{
lean_object* v_reuseFailAlloc_221_; 
v_reuseFailAlloc_221_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_221_, 0, v___x_218_);
v___x_220_ = v_reuseFailAlloc_221_;
goto v_reusejp_219_;
}
v_reusejp_219_:
{
return v___x_220_;
}
}
}
}
}
}
else
{
lean_object* v_a_226_; lean_object* v___x_228_; uint8_t v_isShared_229_; uint8_t v_isSharedCheck_233_; 
lean_dec(v_f_178_);
v_a_226_ = lean_ctor_get(v___x_182_, 0);
v_isSharedCheck_233_ = !lean_is_exclusive(v___x_182_);
if (v_isSharedCheck_233_ == 0)
{
v___x_228_ = v___x_182_;
v_isShared_229_ = v_isSharedCheck_233_;
goto v_resetjp_227_;
}
else
{
lean_inc(v_a_226_);
lean_dec(v___x_182_);
v___x_228_ = lean_box(0);
v_isShared_229_ = v_isSharedCheck_233_;
goto v_resetjp_227_;
}
v_resetjp_227_:
{
lean_object* v___x_231_; 
if (v_isShared_229_ == 0)
{
v___x_231_ = v___x_228_;
goto v_reusejp_230_;
}
else
{
lean_object* v_reuseFailAlloc_232_; 
v_reuseFailAlloc_232_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_232_, 0, v_a_226_);
v___x_231_ = v_reuseFailAlloc_232_;
goto v_reusejp_230_;
}
v_reusejp_230_:
{
return v___x_231_;
}
}
}
}
else
{
lean_object* v___x_235_; uint8_t v_isShared_236_; uint8_t v_isSharedCheck_242_; 
lean_dec(v_body_179_);
lean_dec(v_f_178_);
v_isSharedCheck_242_ = !lean_is_exclusive(v___x_181_);
if (v_isSharedCheck_242_ == 0)
{
lean_object* v_unused_243_; 
v_unused_243_ = lean_ctor_get(v___x_181_, 0);
lean_dec(v_unused_243_);
v___x_235_ = v___x_181_;
v_isShared_236_ = v_isSharedCheck_242_;
goto v_resetjp_234_;
}
else
{
lean_dec(v___x_181_);
v___x_235_ = lean_box(0);
v_isShared_236_ = v_isSharedCheck_242_;
goto v_resetjp_234_;
}
v_resetjp_234_:
{
lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_240_; 
v___x_237_ = lean_box(0);
v___x_238_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_238_, 0, v___x_237_);
lean_ctor_set(v___x_238_, 1, v_a_174_);
if (v_isShared_236_ == 0)
{
lean_ctor_set_tag(v___x_235_, 0);
lean_ctor_set(v___x_235_, 0, v___x_238_);
v___x_240_ = v___x_235_;
goto v_reusejp_239_;
}
else
{
lean_object* v_reuseFailAlloc_241_; 
v_reuseFailAlloc_241_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_241_, 0, v___x_238_);
v___x_240_ = v_reuseFailAlloc_241_;
goto v_reusejp_239_;
}
v_reusejp_239_:
{
return v___x_240_;
}
}
}
}
else
{
lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; 
lean_dec_ref(v_d_173_);
v___x_244_ = lean_box(0);
v___x_245_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_245_, 0, v___x_244_);
lean_ctor_set(v___x_245_, 1, v_a_174_);
v___x_246_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_246_, 0, v___x_245_);
return v___x_246_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Sorry_visitDecl___boxed(lean_object* v_d_247_, lean_object* v_a_248_, lean_object* v_a_249_, lean_object* v_a_250_, lean_object* v_a_251_){
_start:
{
lean_object* v_res_252_; 
v_res_252_ = l_Lean_IR_Sorry_visitDecl(v_d_247_, v_a_248_, v_a_249_, v_a_250_);
lean_dec(v_a_250_);
lean_dec_ref(v_a_249_);
return v_res_252_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Sorry_collect_spec__0(lean_object* v_as_253_, size_t v_i_254_, size_t v_stop_255_, lean_object* v_b_256_, lean_object* v___y_257_, lean_object* v___y_258_, lean_object* v___y_259_){
_start:
{
uint8_t v___x_261_; 
v___x_261_ = lean_usize_dec_eq(v_i_254_, v_stop_255_);
if (v___x_261_ == 0)
{
lean_object* v___x_262_; lean_object* v___x_263_; 
v___x_262_ = lean_array_uget_borrowed(v_as_253_, v_i_254_);
lean_inc(v___x_262_);
v___x_263_ = l_Lean_IR_Sorry_visitDecl(v___x_262_, v___y_257_, v___y_258_, v___y_259_);
if (lean_obj_tag(v___x_263_) == 0)
{
lean_object* v_a_264_; lean_object* v_fst_265_; lean_object* v_snd_266_; size_t v___x_267_; size_t v___x_268_; 
v_a_264_ = lean_ctor_get(v___x_263_, 0);
lean_inc(v_a_264_);
lean_dec_ref_known(v___x_263_, 1);
v_fst_265_ = lean_ctor_get(v_a_264_, 0);
lean_inc(v_fst_265_);
v_snd_266_ = lean_ctor_get(v_a_264_, 1);
lean_inc(v_snd_266_);
lean_dec(v_a_264_);
v___x_267_ = ((size_t)1ULL);
v___x_268_ = lean_usize_add(v_i_254_, v___x_267_);
v_i_254_ = v___x_268_;
v_b_256_ = v_fst_265_;
v___y_257_ = v_snd_266_;
goto _start;
}
else
{
return v___x_263_;
}
}
else
{
lean_object* v___x_270_; lean_object* v___x_271_; 
v___x_270_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_270_, 0, v_b_256_);
lean_ctor_set(v___x_270_, 1, v___y_257_);
v___x_271_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_271_, 0, v___x_270_);
return v___x_271_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Sorry_collect_spec__0___boxed(lean_object* v_as_272_, lean_object* v_i_273_, lean_object* v_stop_274_, lean_object* v_b_275_, lean_object* v___y_276_, lean_object* v___y_277_, lean_object* v___y_278_, lean_object* v___y_279_){
_start:
{
size_t v_i_boxed_280_; size_t v_stop_boxed_281_; lean_object* v_res_282_; 
v_i_boxed_280_ = lean_unbox_usize(v_i_273_);
lean_dec(v_i_273_);
v_stop_boxed_281_ = lean_unbox_usize(v_stop_274_);
lean_dec(v_stop_274_);
v_res_282_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Sorry_collect_spec__0(v_as_272_, v_i_boxed_280_, v_stop_boxed_281_, v_b_275_, v___y_276_, v___y_277_, v___y_278_);
lean_dec(v___y_278_);
lean_dec_ref(v___y_277_);
lean_dec_ref(v_as_272_);
return v_res_282_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Sorry_collect(lean_object* v_decls_283_, lean_object* v_a_284_, lean_object* v_a_285_, lean_object* v_a_286_){
_start:
{
lean_object* v_snd_289_; lean_object* v_localSorryMap_293_; lean_object* v___x_295_; uint8_t v_isShared_296_; uint8_t v_isSharedCheck_312_; 
v_localSorryMap_293_ = lean_ctor_get(v_a_284_, 0);
v_isSharedCheck_312_ = !lean_is_exclusive(v_a_284_);
if (v_isSharedCheck_312_ == 0)
{
v___x_295_ = v_a_284_;
v_isShared_296_ = v_isSharedCheck_312_;
goto v_resetjp_294_;
}
else
{
lean_inc(v_localSorryMap_293_);
lean_dec(v_a_284_);
v___x_295_ = lean_box(0);
v_isShared_296_ = v_isSharedCheck_312_;
goto v_resetjp_294_;
}
v___jp_288_:
{
lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; 
v___x_290_ = lean_box(0);
v___x_291_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_291_, 0, v___x_290_);
lean_ctor_set(v___x_291_, 1, v_snd_289_);
v___x_292_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_292_, 0, v___x_291_);
return v___x_292_;
}
v_resetjp_294_:
{
uint8_t v___x_297_; lean_object* v___x_299_; 
v___x_297_ = 0;
if (v_isShared_296_ == 0)
{
v___x_299_ = v___x_295_;
goto v_reusejp_298_;
}
else
{
lean_object* v_reuseFailAlloc_311_; 
v_reuseFailAlloc_311_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_311_, 0, v_localSorryMap_293_);
v___x_299_ = v_reuseFailAlloc_311_;
goto v_reusejp_298_;
}
v_reusejp_298_:
{
lean_object* v___x_300_; lean_object* v___x_301_; uint8_t v___x_302_; 
lean_ctor_set_uint8(v___x_299_, sizeof(void*)*1, v___x_297_);
v___x_300_ = lean_unsigned_to_nat(0u);
v___x_301_ = lean_array_get_size(v_decls_283_);
v___x_302_ = lean_nat_dec_lt(v___x_300_, v___x_301_);
if (v___x_302_ == 0)
{
v_snd_289_ = v___x_299_;
goto v___jp_288_;
}
else
{
lean_object* v___x_303_; size_t v___x_304_; size_t v___x_305_; lean_object* v___x_306_; 
v___x_303_ = lean_box(0);
v___x_304_ = ((size_t)0ULL);
v___x_305_ = lean_usize_of_nat(v___x_301_);
v___x_306_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Sorry_collect_spec__0(v_decls_283_, v___x_304_, v___x_305_, v___x_303_, v___x_299_, v_a_285_, v_a_286_);
if (lean_obj_tag(v___x_306_) == 0)
{
lean_object* v_a_307_; lean_object* v_snd_308_; uint8_t v_modified_309_; 
v_a_307_ = lean_ctor_get(v___x_306_, 0);
lean_inc(v_a_307_);
lean_dec_ref_known(v___x_306_, 1);
v_snd_308_ = lean_ctor_get(v_a_307_, 1);
lean_inc(v_snd_308_);
lean_dec(v_a_307_);
v_modified_309_ = lean_ctor_get_uint8(v_snd_308_, sizeof(void*)*1);
if (v_modified_309_ == 0)
{
v_snd_289_ = v_snd_308_;
goto v___jp_288_;
}
else
{
v_a_284_ = v_snd_308_;
goto _start;
}
}
else
{
return v___x_306_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Sorry_collect___boxed(lean_object* v_decls_313_, lean_object* v_a_314_, lean_object* v_a_315_, lean_object* v_a_316_, lean_object* v_a_317_){
_start:
{
lean_object* v_res_318_; 
v_res_318_ = l_Lean_IR_Sorry_collect(v_decls_313_, v_a_314_, v_a_315_, v_a_316_);
lean_dec(v_a_316_);
lean_dec_ref(v_a_315_);
lean_dec_ref(v_decls_313_);
return v_res_318_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_updateSorryDep_spec__0(lean_object* v_snd_319_, size_t v_sz_320_, size_t v_i_321_, lean_object* v_bs_322_){
_start:
{
uint8_t v___x_323_; 
v___x_323_ = lean_usize_dec_lt(v_i_321_, v_sz_320_);
if (v___x_323_ == 0)
{
return v_bs_322_;
}
else
{
lean_object* v_v_324_; lean_object* v___x_325_; lean_object* v_bs_x27_326_; lean_object* v___y_328_; 
v_v_324_ = lean_array_uget(v_bs_322_, v_i_321_);
v___x_325_ = lean_unsigned_to_nat(0u);
v_bs_x27_326_ = lean_array_uset(v_bs_322_, v_i_321_, v___x_325_);
if (lean_obj_tag(v_v_324_) == 0)
{
lean_object* v_f_333_; lean_object* v_xs_334_; lean_object* v_type_335_; lean_object* v_body_336_; lean_object* v_info_337_; lean_object* v_localSorryMap_338_; lean_object* v___x_339_; 
v_f_333_ = lean_ctor_get(v_v_324_, 0);
v_xs_334_ = lean_ctor_get(v_v_324_, 1);
v_type_335_ = lean_ctor_get(v_v_324_, 2);
v_body_336_ = lean_ctor_get(v_v_324_, 3);
v_info_337_ = lean_ctor_get(v_v_324_, 4);
lean_inc_ref(v_info_337_);
v_localSorryMap_338_ = lean_ctor_get(v_snd_319_, 0);
v___x_339_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_localSorryMap_338_, v_f_333_);
if (lean_obj_tag(v___x_339_) == 1)
{
lean_object* v___x_341_; uint8_t v_isShared_342_; uint8_t v_isSharedCheck_356_; 
lean_inc(v_body_336_);
lean_inc(v_type_335_);
lean_inc_ref(v_xs_334_);
lean_inc(v_f_333_);
v_isSharedCheck_356_ = !lean_is_exclusive(v_v_324_);
if (v_isSharedCheck_356_ == 0)
{
lean_object* v_unused_357_; lean_object* v_unused_358_; lean_object* v_unused_359_; lean_object* v_unused_360_; lean_object* v_unused_361_; 
v_unused_357_ = lean_ctor_get(v_v_324_, 4);
lean_dec(v_unused_357_);
v_unused_358_ = lean_ctor_get(v_v_324_, 3);
lean_dec(v_unused_358_);
v_unused_359_ = lean_ctor_get(v_v_324_, 2);
lean_dec(v_unused_359_);
v_unused_360_ = lean_ctor_get(v_v_324_, 1);
lean_dec(v_unused_360_);
v_unused_361_ = lean_ctor_get(v_v_324_, 0);
lean_dec(v_unused_361_);
v___x_341_ = v_v_324_;
v_isShared_342_ = v_isSharedCheck_356_;
goto v_resetjp_340_;
}
else
{
lean_dec(v_v_324_);
v___x_341_ = lean_box(0);
v_isShared_342_ = v_isSharedCheck_356_;
goto v_resetjp_340_;
}
v_resetjp_340_:
{
lean_object* v_maxJp_343_; lean_object* v_maxVar_344_; lean_object* v___x_346_; uint8_t v_isShared_347_; uint8_t v_isSharedCheck_354_; 
v_maxJp_343_ = lean_ctor_get(v_info_337_, 1);
v_maxVar_344_ = lean_ctor_get(v_info_337_, 2);
v_isSharedCheck_354_ = !lean_is_exclusive(v_info_337_);
if (v_isSharedCheck_354_ == 0)
{
lean_object* v_unused_355_; 
v_unused_355_ = lean_ctor_get(v_info_337_, 0);
lean_dec(v_unused_355_);
v___x_346_ = v_info_337_;
v_isShared_347_ = v_isSharedCheck_354_;
goto v_resetjp_345_;
}
else
{
lean_inc(v_maxVar_344_);
lean_inc(v_maxJp_343_);
lean_dec(v_info_337_);
v___x_346_ = lean_box(0);
v_isShared_347_ = v_isSharedCheck_354_;
goto v_resetjp_345_;
}
v_resetjp_345_:
{
lean_object* v___x_349_; 
if (v_isShared_347_ == 0)
{
lean_ctor_set(v___x_346_, 0, v___x_339_);
v___x_349_ = v___x_346_;
goto v_reusejp_348_;
}
else
{
lean_object* v_reuseFailAlloc_353_; 
v_reuseFailAlloc_353_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_353_, 0, v___x_339_);
lean_ctor_set(v_reuseFailAlloc_353_, 1, v_maxJp_343_);
lean_ctor_set(v_reuseFailAlloc_353_, 2, v_maxVar_344_);
v___x_349_ = v_reuseFailAlloc_353_;
goto v_reusejp_348_;
}
v_reusejp_348_:
{
lean_object* v___x_351_; 
if (v_isShared_342_ == 0)
{
lean_ctor_set(v___x_341_, 4, v___x_349_);
v___x_351_ = v___x_341_;
goto v_reusejp_350_;
}
else
{
lean_object* v_reuseFailAlloc_352_; 
v_reuseFailAlloc_352_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_352_, 0, v_f_333_);
lean_ctor_set(v_reuseFailAlloc_352_, 1, v_xs_334_);
lean_ctor_set(v_reuseFailAlloc_352_, 2, v_type_335_);
lean_ctor_set(v_reuseFailAlloc_352_, 3, v_body_336_);
lean_ctor_set(v_reuseFailAlloc_352_, 4, v___x_349_);
v___x_351_ = v_reuseFailAlloc_352_;
goto v_reusejp_350_;
}
v_reusejp_350_:
{
v___y_328_ = v___x_351_;
goto v___jp_327_;
}
}
}
}
}
else
{
lean_dec(v___x_339_);
lean_dec_ref(v_info_337_);
v___y_328_ = v_v_324_;
goto v___jp_327_;
}
}
else
{
v___y_328_ = v_v_324_;
goto v___jp_327_;
}
v___jp_327_:
{
size_t v___x_329_; size_t v___x_330_; lean_object* v___x_331_; 
v___x_329_ = ((size_t)1ULL);
v___x_330_ = lean_usize_add(v_i_321_, v___x_329_);
v___x_331_ = lean_array_uset(v_bs_x27_326_, v_i_321_, v___y_328_);
v_i_321_ = v___x_330_;
v_bs_322_ = v___x_331_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_updateSorryDep_spec__0___boxed(lean_object* v_snd_362_, lean_object* v_sz_363_, lean_object* v_i_364_, lean_object* v_bs_365_){
_start:
{
size_t v_sz_boxed_366_; size_t v_i_boxed_367_; lean_object* v_res_368_; 
v_sz_boxed_366_ = lean_unbox_usize(v_sz_363_);
lean_dec(v_sz_363_);
v_i_boxed_367_ = lean_unbox_usize(v_i_364_);
lean_dec(v_i_364_);
v_res_368_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_updateSorryDep_spec__0(v_snd_362_, v_sz_boxed_366_, v_i_boxed_367_, v_bs_365_);
lean_dec_ref(v_snd_362_);
return v_res_368_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_updateSorryDep(lean_object* v_decls_372_, lean_object* v_a_373_, lean_object* v_a_374_){
_start:
{
lean_object* v___x_376_; lean_object* v___x_377_; 
v___x_376_ = ((lean_object*)(l_Lean_IR_updateSorryDep___closed__0));
v___x_377_ = l_Lean_IR_Sorry_collect(v_decls_372_, v___x_376_, v_a_373_, v_a_374_);
if (lean_obj_tag(v___x_377_) == 0)
{
lean_object* v_a_378_; lean_object* v___x_380_; uint8_t v_isShared_381_; uint8_t v_isSharedCheck_389_; 
v_a_378_ = lean_ctor_get(v___x_377_, 0);
v_isSharedCheck_389_ = !lean_is_exclusive(v___x_377_);
if (v_isSharedCheck_389_ == 0)
{
v___x_380_ = v___x_377_;
v_isShared_381_ = v_isSharedCheck_389_;
goto v_resetjp_379_;
}
else
{
lean_inc(v_a_378_);
lean_dec(v___x_377_);
v___x_380_ = lean_box(0);
v_isShared_381_ = v_isSharedCheck_389_;
goto v_resetjp_379_;
}
v_resetjp_379_:
{
lean_object* v_snd_382_; size_t v_sz_383_; size_t v___x_384_; lean_object* v___x_385_; lean_object* v___x_387_; 
v_snd_382_ = lean_ctor_get(v_a_378_, 1);
lean_inc(v_snd_382_);
lean_dec(v_a_378_);
v_sz_383_ = lean_array_size(v_decls_372_);
v___x_384_ = ((size_t)0ULL);
v___x_385_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_updateSorryDep_spec__0(v_snd_382_, v_sz_383_, v___x_384_, v_decls_372_);
lean_dec(v_snd_382_);
if (v_isShared_381_ == 0)
{
lean_ctor_set(v___x_380_, 0, v___x_385_);
v___x_387_ = v___x_380_;
goto v_reusejp_386_;
}
else
{
lean_object* v_reuseFailAlloc_388_; 
v_reuseFailAlloc_388_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_388_, 0, v___x_385_);
v___x_387_ = v_reuseFailAlloc_388_;
goto v_reusejp_386_;
}
v_reusejp_386_:
{
return v___x_387_;
}
}
}
else
{
lean_object* v_a_390_; lean_object* v___x_392_; uint8_t v_isShared_393_; uint8_t v_isSharedCheck_397_; 
lean_dec_ref(v_decls_372_);
v_a_390_ = lean_ctor_get(v___x_377_, 0);
v_isSharedCheck_397_ = !lean_is_exclusive(v___x_377_);
if (v_isSharedCheck_397_ == 0)
{
v___x_392_ = v___x_377_;
v_isShared_393_ = v_isSharedCheck_397_;
goto v_resetjp_391_;
}
else
{
lean_inc(v_a_390_);
lean_dec(v___x_377_);
v___x_392_ = lean_box(0);
v_isShared_393_ = v_isSharedCheck_397_;
goto v_resetjp_391_;
}
v_resetjp_391_:
{
lean_object* v___x_395_; 
if (v_isShared_393_ == 0)
{
v___x_395_ = v___x_392_;
goto v_reusejp_394_;
}
else
{
lean_object* v_reuseFailAlloc_396_; 
v_reuseFailAlloc_396_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_396_, 0, v_a_390_);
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
}
LEAN_EXPORT lean_object* l_Lean_IR_updateSorryDep___boxed(lean_object* v_decls_398_, lean_object* v_a_399_, lean_object* v_a_400_, lean_object* v_a_401_){
_start:
{
lean_object* v_res_402_; 
v_res_402_ = l_Lean_IR_updateSorryDep(v_decls_398_, v_a_399_, v_a_400_);
lean_dec(v_a_400_);
lean_dec_ref(v_a_399_);
return v_res_402_;
}
}
lean_object* runtime_initialize_Lean_Compiler_IR_CompilerM(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_IR_Sorry(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_IR_CompilerM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_IR_Sorry(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_IR_CompilerM(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_IR_Sorry(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_IR_CompilerM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_IR_Sorry(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_IR_Sorry(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_IR_Sorry(builtin);
}
#ifdef __cplusplus
}
#endif
