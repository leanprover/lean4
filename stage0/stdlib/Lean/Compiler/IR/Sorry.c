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
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_IR_findRecordedSorryDep_x3f(lean_object*, lean_object*, lean_object*);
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
lean_object* v_g_11_; lean_object* v___y_12_; lean_object* v___y_22_; lean_object* v___y_23_; lean_object* v___x_32_; uint8_t v___x_33_; 
v___x_32_ = ((lean_object*)(l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___redArg___closed__1));
v___x_33_ = lean_name_eq(v_f_6_, v___x_32_);
if (v___x_33_ == 0)
{
lean_object* v_localSorryMap_34_; lean_object* v___x_35_; 
v_localSorryMap_34_ = lean_ctor_get(v_a_7_, 0);
v___x_35_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_localSorryMap_34_, v_f_6_);
if (lean_obj_tag(v___x_35_) == 1)
{
lean_object* v_val_36_; 
v_val_36_ = lean_ctor_get(v___x_35_, 0);
lean_inc(v_val_36_);
lean_dec_ref_known(v___x_35_, 1);
v_g_11_ = v_val_36_;
v___y_12_ = v_a_7_;
goto v___jp_10_;
}
else
{
lean_object* v___x_37_; 
lean_dec(v___x_35_);
lean_inc(v_f_6_);
v___x_37_ = l_Lean_IR_findDecl___redArg(v_f_6_, v_a_8_);
if (lean_obj_tag(v___x_37_) == 0)
{
lean_object* v_a_38_; 
v_a_38_ = lean_ctor_get(v___x_37_, 0);
lean_inc(v_a_38_);
lean_dec_ref_known(v___x_37_, 1);
if (lean_obj_tag(v_a_38_) == 1)
{
lean_object* v_val_39_; 
v_val_39_ = lean_ctor_get(v_a_38_, 0);
lean_inc(v_val_39_);
lean_dec_ref_known(v_a_38_, 1);
if (lean_obj_tag(v_val_39_) == 0)
{
lean_object* v_info_40_; lean_object* v_sorryDep_x3f_41_; 
v_info_40_ = lean_ctor_get(v_val_39_, 4);
lean_inc_ref(v_info_40_);
lean_dec_ref_known(v_val_39_, 5);
v_sorryDep_x3f_41_ = lean_ctor_get(v_info_40_, 0);
lean_inc(v_sorryDep_x3f_41_);
lean_dec_ref(v_info_40_);
if (lean_obj_tag(v_sorryDep_x3f_41_) == 1)
{
lean_object* v_val_42_; 
v_val_42_ = lean_ctor_get(v_sorryDep_x3f_41_, 0);
lean_inc(v_val_42_);
lean_dec_ref_known(v_sorryDep_x3f_41_, 1);
v_g_11_ = v_val_42_;
v___y_12_ = v_a_7_;
goto v___jp_10_;
}
else
{
lean_dec(v_sorryDep_x3f_41_);
v___y_22_ = v_a_7_;
v___y_23_ = v_a_8_;
goto v___jp_21_;
}
}
else
{
lean_dec(v_val_39_);
v___y_22_ = v_a_7_;
v___y_23_ = v_a_8_;
goto v___jp_21_;
}
}
else
{
lean_dec(v_a_38_);
v___y_22_ = v_a_7_;
v___y_23_ = v_a_8_;
goto v___jp_21_;
}
}
else
{
lean_object* v_a_43_; lean_object* v___x_45_; uint8_t v_isShared_46_; uint8_t v_isSharedCheck_50_; 
lean_dec_ref(v_a_7_);
lean_dec(v_f_6_);
v_a_43_ = lean_ctor_get(v___x_37_, 0);
v_isSharedCheck_50_ = !lean_is_exclusive(v___x_37_);
if (v_isSharedCheck_50_ == 0)
{
v___x_45_ = v___x_37_;
v_isShared_46_ = v_isSharedCheck_50_;
goto v_resetjp_44_;
}
else
{
lean_inc(v_a_43_);
lean_dec(v___x_37_);
v___x_45_ = lean_box(0);
v_isShared_46_ = v_isSharedCheck_50_;
goto v_resetjp_44_;
}
v_resetjp_44_:
{
lean_object* v___x_48_; 
if (v_isShared_46_ == 0)
{
v___x_48_ = v___x_45_;
goto v_reusejp_47_;
}
else
{
lean_object* v_reuseFailAlloc_49_; 
v_reuseFailAlloc_49_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_49_, 0, v_a_43_);
v___x_48_ = v_reuseFailAlloc_49_;
goto v_reusejp_47_;
}
v_reusejp_47_:
{
return v___x_48_;
}
}
}
}
}
else
{
lean_object* v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; 
v___x_51_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_51_, 0, v_f_6_);
v___x_52_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_52_, 0, v___x_51_);
lean_ctor_set(v___x_52_, 1, v_a_7_);
v___x_53_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_53_, 0, v___x_52_);
return v___x_53_;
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
lean_object* v___x_24_; lean_object* v_env_25_; lean_object* v___x_26_; lean_object* v___x_27_; 
v___x_24_ = lean_st_ref_get(v___y_23_);
v_env_25_ = lean_ctor_get(v___x_24_, 0);
lean_inc_ref(v_env_25_);
lean_dec(v___x_24_);
v___x_26_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_25_, v_f_6_);
lean_inc(v_f_6_);
v___x_27_ = l_Lean_IR_findRecordedSorryDep_x3f(v_env_25_, v_f_6_, v___x_26_);
lean_dec(v___x_26_);
lean_dec_ref(v_env_25_);
if (lean_obj_tag(v___x_27_) == 1)
{
lean_object* v_val_28_; 
v_val_28_ = lean_ctor_get(v___x_27_, 0);
lean_inc(v_val_28_);
lean_dec_ref_known(v___x_27_, 1);
v_g_11_ = v_val_28_;
v___y_12_ = v___y_22_;
goto v___jp_10_;
}
else
{
lean_object* v___x_29_; lean_object* v___x_30_; lean_object* v___x_31_; 
lean_dec(v___x_27_);
lean_dec(v_f_6_);
v___x_29_ = ((lean_object*)(l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___redArg___closed__2));
v___x_30_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_30_, 0, v___x_29_);
lean_ctor_set(v___x_30_, 1, v___y_22_);
v___x_31_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_31_, 0, v___x_30_);
return v___x_31_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___redArg___boxed(lean_object* v_f_54_, lean_object* v_a_55_, lean_object* v_a_56_, lean_object* v_a_57_){
_start:
{
lean_object* v_res_58_; 
v_res_58_ = l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___redArg(v_f_54_, v_a_55_, v_a_56_);
lean_dec(v_a_56_);
return v_res_58_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f(lean_object* v_f_59_, lean_object* v_a_60_, lean_object* v_a_61_, lean_object* v_a_62_){
_start:
{
lean_object* v___x_64_; 
v___x_64_ = l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___redArg(v_f_59_, v_a_60_, v_a_62_);
return v___x_64_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___boxed(lean_object* v_f_65_, lean_object* v_a_66_, lean_object* v_a_67_, lean_object* v_a_68_, lean_object* v_a_69_){
_start:
{
lean_object* v_res_70_; 
v_res_70_ = l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f(v_f_65_, v_a_66_, v_a_67_, v_a_68_);
lean_dec(v_a_68_);
lean_dec_ref(v_a_67_);
return v_res_70_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Sorry_visitExpr___redArg(lean_object* v_x_71_, lean_object* v_a_72_, lean_object* v_a_73_){
_start:
{
switch(lean_obj_tag(v_x_71_))
{
case 6:
{
lean_object* v_c_75_; lean_object* v___x_76_; 
v_c_75_ = lean_ctor_get(v_x_71_, 0);
lean_inc(v_c_75_);
lean_dec_ref_known(v_x_71_, 3);
v___x_76_ = l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___redArg(v_c_75_, v_a_72_, v_a_73_);
return v___x_76_;
}
case 7:
{
lean_object* v_c_77_; lean_object* v___x_78_; 
v_c_77_ = lean_ctor_get(v_x_71_, 0);
lean_inc(v_c_77_);
lean_dec_ref_known(v_x_71_, 3);
v___x_78_ = l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___redArg(v_c_77_, v_a_72_, v_a_73_);
return v___x_78_;
}
default: 
{
lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; 
lean_dec_ref(v_x_71_);
v___x_79_ = ((lean_object*)(l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___redArg___closed__2));
v___x_80_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_80_, 0, v___x_79_);
lean_ctor_set(v___x_80_, 1, v_a_72_);
v___x_81_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_81_, 0, v___x_80_);
return v___x_81_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Sorry_visitExpr___redArg___boxed(lean_object* v_x_82_, lean_object* v_a_83_, lean_object* v_a_84_, lean_object* v_a_85_){
_start:
{
lean_object* v_res_86_; 
v_res_86_ = l_Lean_IR_Sorry_visitExpr___redArg(v_x_82_, v_a_83_, v_a_84_);
lean_dec(v_a_84_);
return v_res_86_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Sorry_visitExpr(lean_object* v_x_87_, lean_object* v_a_88_, lean_object* v_a_89_, lean_object* v_a_90_){
_start:
{
lean_object* v___x_92_; 
v___x_92_ = l_Lean_IR_Sorry_visitExpr___redArg(v_x_87_, v_a_88_, v_a_90_);
return v___x_92_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Sorry_visitExpr___boxed(lean_object* v_x_93_, lean_object* v_a_94_, lean_object* v_a_95_, lean_object* v_a_96_, lean_object* v_a_97_){
_start:
{
lean_object* v_res_98_; 
v_res_98_ = l_Lean_IR_Sorry_visitExpr(v_x_93_, v_a_94_, v_a_95_, v_a_96_);
lean_dec(v_a_96_);
lean_dec_ref(v_a_95_);
return v_res_98_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Sorry_visitFnBody(lean_object* v_b_99_, lean_object* v_a_100_, lean_object* v_a_101_, lean_object* v_a_102_){
_start:
{
switch(lean_obj_tag(v_b_99_))
{
case 0:
{
lean_object* v_e_104_; lean_object* v_b_105_; lean_object* v___x_106_; 
v_e_104_ = lean_ctor_get(v_b_99_, 2);
lean_inc_ref(v_e_104_);
v_b_105_ = lean_ctor_get(v_b_99_, 3);
lean_inc(v_b_105_);
lean_dec_ref_known(v_b_99_, 4);
v___x_106_ = l_Lean_IR_Sorry_visitExpr___redArg(v_e_104_, v_a_100_, v_a_102_);
if (lean_obj_tag(v___x_106_) == 0)
{
lean_object* v_a_107_; lean_object* v_fst_108_; 
v_a_107_ = lean_ctor_get(v___x_106_, 0);
v_fst_108_ = lean_ctor_get(v_a_107_, 0);
if (lean_obj_tag(v_fst_108_) == 0)
{
lean_dec(v_b_105_);
return v___x_106_;
}
else
{
lean_object* v_snd_109_; 
lean_inc(v_a_107_);
lean_dec_ref_known(v___x_106_, 1);
v_snd_109_ = lean_ctor_get(v_a_107_, 1);
lean_inc(v_snd_109_);
lean_dec(v_a_107_);
v_b_99_ = v_b_105_;
v_a_100_ = v_snd_109_;
goto _start;
}
}
else
{
lean_dec(v_b_105_);
return v___x_106_;
}
}
case 1:
{
lean_object* v_v_111_; lean_object* v_b_112_; lean_object* v___x_113_; 
v_v_111_ = lean_ctor_get(v_b_99_, 2);
lean_inc(v_v_111_);
v_b_112_ = lean_ctor_get(v_b_99_, 3);
lean_inc(v_b_112_);
lean_dec_ref_known(v_b_99_, 4);
v___x_113_ = l_Lean_IR_Sorry_visitFnBody(v_v_111_, v_a_100_, v_a_101_, v_a_102_);
if (lean_obj_tag(v___x_113_) == 0)
{
lean_object* v_a_114_; lean_object* v_fst_115_; 
v_a_114_ = lean_ctor_get(v___x_113_, 0);
v_fst_115_ = lean_ctor_get(v_a_114_, 0);
if (lean_obj_tag(v_fst_115_) == 0)
{
lean_dec(v_b_112_);
return v___x_113_;
}
else
{
lean_object* v_snd_116_; 
lean_inc(v_a_114_);
lean_dec_ref_known(v___x_113_, 1);
v_snd_116_ = lean_ctor_get(v_a_114_, 1);
lean_inc(v_snd_116_);
lean_dec(v_a_114_);
v_b_99_ = v_b_112_;
v_a_100_ = v_snd_116_;
goto _start;
}
}
else
{
lean_dec(v_b_112_);
return v___x_113_;
}
}
case 9:
{
lean_object* v_cs_118_; lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___x_121_; uint8_t v___x_122_; 
v_cs_118_ = lean_ctor_get(v_b_99_, 3);
lean_inc_ref(v_cs_118_);
lean_dec_ref_known(v_b_99_, 4);
v___x_119_ = lean_unsigned_to_nat(0u);
v___x_120_ = lean_array_get_size(v_cs_118_);
v___x_121_ = lean_box(0);
v___x_122_ = lean_nat_dec_lt(v___x_119_, v___x_120_);
if (v___x_122_ == 0)
{
lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; 
lean_dec_ref(v_cs_118_);
v___x_123_ = ((lean_object*)(l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___redArg___closed__2));
v___x_124_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_124_, 0, v___x_123_);
lean_ctor_set(v___x_124_, 1, v_a_100_);
v___x_125_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_125_, 0, v___x_124_);
return v___x_125_;
}
else
{
size_t v___x_126_; size_t v___x_127_; lean_object* v___x_128_; 
v___x_126_ = ((size_t)0ULL);
v___x_127_ = lean_usize_of_nat(v___x_120_);
v___x_128_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Sorry_visitFnBody_spec__0(v_cs_118_, v___x_126_, v___x_127_, v___x_121_, v_a_100_, v_a_101_, v_a_102_);
lean_dec_ref(v_cs_118_);
return v___x_128_;
}
}
default: 
{
uint8_t v___x_129_; 
v___x_129_ = l_Lean_IR_FnBody_isTerminal(v_b_99_);
if (v___x_129_ == 0)
{
lean_object* v___x_130_; 
v___x_130_ = l_Lean_IR_FnBody_body(v_b_99_);
lean_dec(v_b_99_);
v_b_99_ = v___x_130_;
goto _start;
}
else
{
lean_object* v___x_132_; lean_object* v___x_133_; lean_object* v___x_134_; 
lean_dec(v_b_99_);
v___x_132_ = ((lean_object*)(l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___redArg___closed__2));
v___x_133_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_133_, 0, v___x_132_);
lean_ctor_set(v___x_133_, 1, v_a_100_);
v___x_134_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_134_, 0, v___x_133_);
return v___x_134_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Sorry_visitFnBody_spec__0(lean_object* v_as_135_, size_t v_i_136_, size_t v_stop_137_, lean_object* v_b_138_, lean_object* v___y_139_, lean_object* v___y_140_, lean_object* v___y_141_){
_start:
{
uint8_t v___x_143_; 
v___x_143_ = lean_usize_dec_eq(v_i_136_, v_stop_137_);
if (v___x_143_ == 0)
{
lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; 
v___x_144_ = lean_array_uget_borrowed(v_as_135_, v_i_136_);
v___x_145_ = l_Lean_IR_Alt_body(v___x_144_);
v___x_146_ = l_Lean_IR_Sorry_visitFnBody(v___x_145_, v___y_139_, v___y_140_, v___y_141_);
if (lean_obj_tag(v___x_146_) == 0)
{
lean_object* v_a_147_; lean_object* v_fst_148_; 
v_a_147_ = lean_ctor_get(v___x_146_, 0);
v_fst_148_ = lean_ctor_get(v_a_147_, 0);
if (lean_obj_tag(v_fst_148_) == 0)
{
return v___x_146_;
}
else
{
lean_object* v_snd_149_; lean_object* v_a_150_; size_t v___x_151_; size_t v___x_152_; 
lean_inc_ref(v_fst_148_);
lean_inc(v_a_147_);
lean_dec_ref_known(v___x_146_, 1);
v_snd_149_ = lean_ctor_get(v_a_147_, 1);
lean_inc(v_snd_149_);
lean_dec(v_a_147_);
v_a_150_ = lean_ctor_get(v_fst_148_, 0);
lean_inc(v_a_150_);
lean_dec_ref_known(v_fst_148_, 1);
v___x_151_ = ((size_t)1ULL);
v___x_152_ = lean_usize_add(v_i_136_, v___x_151_);
v_i_136_ = v___x_152_;
v_b_138_ = v_a_150_;
v___y_139_ = v_snd_149_;
goto _start;
}
}
else
{
return v___x_146_;
}
}
else
{
lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v___x_156_; 
v___x_154_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_154_, 0, v_b_138_);
v___x_155_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_155_, 0, v___x_154_);
lean_ctor_set(v___x_155_, 1, v___y_139_);
v___x_156_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_156_, 0, v___x_155_);
return v___x_156_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Sorry_visitFnBody_spec__0___boxed(lean_object* v_as_157_, lean_object* v_i_158_, lean_object* v_stop_159_, lean_object* v_b_160_, lean_object* v___y_161_, lean_object* v___y_162_, lean_object* v___y_163_, lean_object* v___y_164_){
_start:
{
size_t v_i_boxed_165_; size_t v_stop_boxed_166_; lean_object* v_res_167_; 
v_i_boxed_165_ = lean_unbox_usize(v_i_158_);
lean_dec(v_i_158_);
v_stop_boxed_166_ = lean_unbox_usize(v_stop_159_);
lean_dec(v_stop_159_);
v_res_167_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Sorry_visitFnBody_spec__0(v_as_157_, v_i_boxed_165_, v_stop_boxed_166_, v_b_160_, v___y_161_, v___y_162_, v___y_163_);
lean_dec(v___y_163_);
lean_dec_ref(v___y_162_);
lean_dec_ref(v_as_157_);
return v_res_167_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Sorry_visitFnBody___boxed(lean_object* v_b_168_, lean_object* v_a_169_, lean_object* v_a_170_, lean_object* v_a_171_, lean_object* v_a_172_){
_start:
{
lean_object* v_res_173_; 
v_res_173_ = l_Lean_IR_Sorry_visitFnBody(v_b_168_, v_a_169_, v_a_170_, v_a_171_);
lean_dec(v_a_171_);
lean_dec_ref(v_a_170_);
return v_res_173_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Sorry_visitDecl(lean_object* v_d_174_, lean_object* v_a_175_, lean_object* v_a_176_, lean_object* v_a_177_){
_start:
{
if (lean_obj_tag(v_d_174_) == 0)
{
lean_object* v_f_179_; lean_object* v_body_180_; lean_object* v_localSorryMap_181_; lean_object* v___x_182_; 
v_f_179_ = lean_ctor_get(v_d_174_, 0);
lean_inc(v_f_179_);
v_body_180_ = lean_ctor_get(v_d_174_, 3);
lean_inc(v_body_180_);
lean_dec_ref_known(v_d_174_, 5);
v_localSorryMap_181_ = lean_ctor_get(v_a_175_, 0);
v___x_182_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_localSorryMap_181_, v_f_179_);
if (lean_obj_tag(v___x_182_) == 0)
{
lean_object* v___x_183_; 
v___x_183_ = l_Lean_IR_Sorry_visitFnBody(v_body_180_, v_a_175_, v_a_176_, v_a_177_);
if (lean_obj_tag(v___x_183_) == 0)
{
lean_object* v_a_184_; lean_object* v___x_186_; uint8_t v_isShared_187_; uint8_t v_isSharedCheck_226_; 
v_a_184_ = lean_ctor_get(v___x_183_, 0);
v_isSharedCheck_226_ = !lean_is_exclusive(v___x_183_);
if (v_isSharedCheck_226_ == 0)
{
v___x_186_ = v___x_183_;
v_isShared_187_ = v_isSharedCheck_226_;
goto v_resetjp_185_;
}
else
{
lean_inc(v_a_184_);
lean_dec(v___x_183_);
v___x_186_ = lean_box(0);
v_isShared_187_ = v_isSharedCheck_226_;
goto v_resetjp_185_;
}
v_resetjp_185_:
{
lean_object* v_fst_188_; 
v_fst_188_ = lean_ctor_get(v_a_184_, 0);
if (lean_obj_tag(v_fst_188_) == 0)
{
lean_object* v_snd_189_; lean_object* v___x_191_; uint8_t v_isShared_192_; uint8_t v_isSharedCheck_211_; 
lean_inc_ref(v_fst_188_);
v_snd_189_ = lean_ctor_get(v_a_184_, 1);
v_isSharedCheck_211_ = !lean_is_exclusive(v_a_184_);
if (v_isSharedCheck_211_ == 0)
{
lean_object* v_unused_212_; 
v_unused_212_ = lean_ctor_get(v_a_184_, 0);
lean_dec(v_unused_212_);
v___x_191_ = v_a_184_;
v_isShared_192_ = v_isSharedCheck_211_;
goto v_resetjp_190_;
}
else
{
lean_inc(v_snd_189_);
lean_dec(v_a_184_);
v___x_191_ = lean_box(0);
v_isShared_192_ = v_isSharedCheck_211_;
goto v_resetjp_190_;
}
v_resetjp_190_:
{
lean_object* v_a_193_; lean_object* v_localSorryMap_194_; lean_object* v___x_196_; uint8_t v_isShared_197_; uint8_t v_isSharedCheck_210_; 
v_a_193_ = lean_ctor_get(v_fst_188_, 0);
lean_inc(v_a_193_);
lean_dec_ref_known(v_fst_188_, 1);
v_localSorryMap_194_ = lean_ctor_get(v_snd_189_, 0);
v_isSharedCheck_210_ = !lean_is_exclusive(v_snd_189_);
if (v_isSharedCheck_210_ == 0)
{
v___x_196_ = v_snd_189_;
v_isShared_197_ = v_isSharedCheck_210_;
goto v_resetjp_195_;
}
else
{
lean_inc(v_localSorryMap_194_);
lean_dec(v_snd_189_);
v___x_196_ = lean_box(0);
v_isShared_197_ = v_isSharedCheck_210_;
goto v_resetjp_195_;
}
v_resetjp_195_:
{
lean_object* v___x_198_; lean_object* v___x_199_; uint8_t v___x_200_; lean_object* v___x_202_; 
v___x_198_ = lean_box(0);
v___x_199_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_f_179_, v_a_193_, v_localSorryMap_194_);
v___x_200_ = 1;
if (v_isShared_197_ == 0)
{
lean_ctor_set(v___x_196_, 0, v___x_199_);
v___x_202_ = v___x_196_;
goto v_reusejp_201_;
}
else
{
lean_object* v_reuseFailAlloc_209_; 
v_reuseFailAlloc_209_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_209_, 0, v___x_199_);
v___x_202_ = v_reuseFailAlloc_209_;
goto v_reusejp_201_;
}
v_reusejp_201_:
{
lean_object* v___x_204_; 
lean_ctor_set_uint8(v___x_202_, sizeof(void*)*1, v___x_200_);
if (v_isShared_192_ == 0)
{
lean_ctor_set(v___x_191_, 1, v___x_202_);
lean_ctor_set(v___x_191_, 0, v___x_198_);
v___x_204_ = v___x_191_;
goto v_reusejp_203_;
}
else
{
lean_object* v_reuseFailAlloc_208_; 
v_reuseFailAlloc_208_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_208_, 0, v___x_198_);
lean_ctor_set(v_reuseFailAlloc_208_, 1, v___x_202_);
v___x_204_ = v_reuseFailAlloc_208_;
goto v_reusejp_203_;
}
v_reusejp_203_:
{
lean_object* v___x_206_; 
if (v_isShared_187_ == 0)
{
lean_ctor_set(v___x_186_, 0, v___x_204_);
v___x_206_ = v___x_186_;
goto v_reusejp_205_;
}
else
{
lean_object* v_reuseFailAlloc_207_; 
v_reuseFailAlloc_207_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_207_, 0, v___x_204_);
v___x_206_ = v_reuseFailAlloc_207_;
goto v_reusejp_205_;
}
v_reusejp_205_:
{
return v___x_206_;
}
}
}
}
}
}
else
{
lean_object* v_snd_213_; lean_object* v___x_215_; uint8_t v_isShared_216_; uint8_t v_isSharedCheck_224_; 
lean_dec(v_f_179_);
v_snd_213_ = lean_ctor_get(v_a_184_, 1);
v_isSharedCheck_224_ = !lean_is_exclusive(v_a_184_);
if (v_isSharedCheck_224_ == 0)
{
lean_object* v_unused_225_; 
v_unused_225_ = lean_ctor_get(v_a_184_, 0);
lean_dec(v_unused_225_);
v___x_215_ = v_a_184_;
v_isShared_216_ = v_isSharedCheck_224_;
goto v_resetjp_214_;
}
else
{
lean_inc(v_snd_213_);
lean_dec(v_a_184_);
v___x_215_ = lean_box(0);
v_isShared_216_ = v_isSharedCheck_224_;
goto v_resetjp_214_;
}
v_resetjp_214_:
{
lean_object* v___x_217_; lean_object* v___x_219_; 
v___x_217_ = lean_box(0);
if (v_isShared_216_ == 0)
{
lean_ctor_set(v___x_215_, 0, v___x_217_);
v___x_219_ = v___x_215_;
goto v_reusejp_218_;
}
else
{
lean_object* v_reuseFailAlloc_223_; 
v_reuseFailAlloc_223_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_223_, 0, v___x_217_);
lean_ctor_set(v_reuseFailAlloc_223_, 1, v_snd_213_);
v___x_219_ = v_reuseFailAlloc_223_;
goto v_reusejp_218_;
}
v_reusejp_218_:
{
lean_object* v___x_221_; 
if (v_isShared_187_ == 0)
{
lean_ctor_set(v___x_186_, 0, v___x_219_);
v___x_221_ = v___x_186_;
goto v_reusejp_220_;
}
else
{
lean_object* v_reuseFailAlloc_222_; 
v_reuseFailAlloc_222_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_222_, 0, v___x_219_);
v___x_221_ = v_reuseFailAlloc_222_;
goto v_reusejp_220_;
}
v_reusejp_220_:
{
return v___x_221_;
}
}
}
}
}
}
else
{
lean_object* v_a_227_; lean_object* v___x_229_; uint8_t v_isShared_230_; uint8_t v_isSharedCheck_234_; 
lean_dec(v_f_179_);
v_a_227_ = lean_ctor_get(v___x_183_, 0);
v_isSharedCheck_234_ = !lean_is_exclusive(v___x_183_);
if (v_isSharedCheck_234_ == 0)
{
v___x_229_ = v___x_183_;
v_isShared_230_ = v_isSharedCheck_234_;
goto v_resetjp_228_;
}
else
{
lean_inc(v_a_227_);
lean_dec(v___x_183_);
v___x_229_ = lean_box(0);
v_isShared_230_ = v_isSharedCheck_234_;
goto v_resetjp_228_;
}
v_resetjp_228_:
{
lean_object* v___x_232_; 
if (v_isShared_230_ == 0)
{
v___x_232_ = v___x_229_;
goto v_reusejp_231_;
}
else
{
lean_object* v_reuseFailAlloc_233_; 
v_reuseFailAlloc_233_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_233_, 0, v_a_227_);
v___x_232_ = v_reuseFailAlloc_233_;
goto v_reusejp_231_;
}
v_reusejp_231_:
{
return v___x_232_;
}
}
}
}
else
{
lean_object* v___x_236_; uint8_t v_isShared_237_; uint8_t v_isSharedCheck_243_; 
lean_dec(v_body_180_);
lean_dec(v_f_179_);
v_isSharedCheck_243_ = !lean_is_exclusive(v___x_182_);
if (v_isSharedCheck_243_ == 0)
{
lean_object* v_unused_244_; 
v_unused_244_ = lean_ctor_get(v___x_182_, 0);
lean_dec(v_unused_244_);
v___x_236_ = v___x_182_;
v_isShared_237_ = v_isSharedCheck_243_;
goto v_resetjp_235_;
}
else
{
lean_dec(v___x_182_);
v___x_236_ = lean_box(0);
v_isShared_237_ = v_isSharedCheck_243_;
goto v_resetjp_235_;
}
v_resetjp_235_:
{
lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_241_; 
v___x_238_ = lean_box(0);
v___x_239_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_239_, 0, v___x_238_);
lean_ctor_set(v___x_239_, 1, v_a_175_);
if (v_isShared_237_ == 0)
{
lean_ctor_set_tag(v___x_236_, 0);
lean_ctor_set(v___x_236_, 0, v___x_239_);
v___x_241_ = v___x_236_;
goto v_reusejp_240_;
}
else
{
lean_object* v_reuseFailAlloc_242_; 
v_reuseFailAlloc_242_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_242_, 0, v___x_239_);
v___x_241_ = v_reuseFailAlloc_242_;
goto v_reusejp_240_;
}
v_reusejp_240_:
{
return v___x_241_;
}
}
}
}
else
{
lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; 
lean_dec_ref(v_d_174_);
v___x_245_ = lean_box(0);
v___x_246_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_246_, 0, v___x_245_);
lean_ctor_set(v___x_246_, 1, v_a_175_);
v___x_247_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_247_, 0, v___x_246_);
return v___x_247_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Sorry_visitDecl___boxed(lean_object* v_d_248_, lean_object* v_a_249_, lean_object* v_a_250_, lean_object* v_a_251_, lean_object* v_a_252_){
_start:
{
lean_object* v_res_253_; 
v_res_253_ = l_Lean_IR_Sorry_visitDecl(v_d_248_, v_a_249_, v_a_250_, v_a_251_);
lean_dec(v_a_251_);
lean_dec_ref(v_a_250_);
return v_res_253_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Sorry_collect_spec__0(lean_object* v_as_254_, size_t v_i_255_, size_t v_stop_256_, lean_object* v_b_257_, lean_object* v___y_258_, lean_object* v___y_259_, lean_object* v___y_260_){
_start:
{
uint8_t v___x_262_; 
v___x_262_ = lean_usize_dec_eq(v_i_255_, v_stop_256_);
if (v___x_262_ == 0)
{
lean_object* v___x_263_; lean_object* v___x_264_; 
v___x_263_ = lean_array_uget_borrowed(v_as_254_, v_i_255_);
lean_inc(v___x_263_);
v___x_264_ = l_Lean_IR_Sorry_visitDecl(v___x_263_, v___y_258_, v___y_259_, v___y_260_);
if (lean_obj_tag(v___x_264_) == 0)
{
lean_object* v_a_265_; lean_object* v_fst_266_; lean_object* v_snd_267_; size_t v___x_268_; size_t v___x_269_; 
v_a_265_ = lean_ctor_get(v___x_264_, 0);
lean_inc(v_a_265_);
lean_dec_ref_known(v___x_264_, 1);
v_fst_266_ = lean_ctor_get(v_a_265_, 0);
lean_inc(v_fst_266_);
v_snd_267_ = lean_ctor_get(v_a_265_, 1);
lean_inc(v_snd_267_);
lean_dec(v_a_265_);
v___x_268_ = ((size_t)1ULL);
v___x_269_ = lean_usize_add(v_i_255_, v___x_268_);
v_i_255_ = v___x_269_;
v_b_257_ = v_fst_266_;
v___y_258_ = v_snd_267_;
goto _start;
}
else
{
return v___x_264_;
}
}
else
{
lean_object* v___x_271_; lean_object* v___x_272_; 
v___x_271_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_271_, 0, v_b_257_);
lean_ctor_set(v___x_271_, 1, v___y_258_);
v___x_272_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_272_, 0, v___x_271_);
return v___x_272_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Sorry_collect_spec__0___boxed(lean_object* v_as_273_, lean_object* v_i_274_, lean_object* v_stop_275_, lean_object* v_b_276_, lean_object* v___y_277_, lean_object* v___y_278_, lean_object* v___y_279_, lean_object* v___y_280_){
_start:
{
size_t v_i_boxed_281_; size_t v_stop_boxed_282_; lean_object* v_res_283_; 
v_i_boxed_281_ = lean_unbox_usize(v_i_274_);
lean_dec(v_i_274_);
v_stop_boxed_282_ = lean_unbox_usize(v_stop_275_);
lean_dec(v_stop_275_);
v_res_283_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Sorry_collect_spec__0(v_as_273_, v_i_boxed_281_, v_stop_boxed_282_, v_b_276_, v___y_277_, v___y_278_, v___y_279_);
lean_dec(v___y_279_);
lean_dec_ref(v___y_278_);
lean_dec_ref(v_as_273_);
return v_res_283_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Sorry_collect(lean_object* v_decls_284_, lean_object* v_a_285_, lean_object* v_a_286_, lean_object* v_a_287_){
_start:
{
lean_object* v_snd_290_; lean_object* v_localSorryMap_294_; lean_object* v___x_296_; uint8_t v_isShared_297_; uint8_t v_isSharedCheck_313_; 
v_localSorryMap_294_ = lean_ctor_get(v_a_285_, 0);
v_isSharedCheck_313_ = !lean_is_exclusive(v_a_285_);
if (v_isSharedCheck_313_ == 0)
{
v___x_296_ = v_a_285_;
v_isShared_297_ = v_isSharedCheck_313_;
goto v_resetjp_295_;
}
else
{
lean_inc(v_localSorryMap_294_);
lean_dec(v_a_285_);
v___x_296_ = lean_box(0);
v_isShared_297_ = v_isSharedCheck_313_;
goto v_resetjp_295_;
}
v___jp_289_:
{
lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; 
v___x_291_ = lean_box(0);
v___x_292_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_292_, 0, v___x_291_);
lean_ctor_set(v___x_292_, 1, v_snd_290_);
v___x_293_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_293_, 0, v___x_292_);
return v___x_293_;
}
v_resetjp_295_:
{
uint8_t v___x_298_; lean_object* v___x_300_; 
v___x_298_ = 0;
if (v_isShared_297_ == 0)
{
v___x_300_ = v___x_296_;
goto v_reusejp_299_;
}
else
{
lean_object* v_reuseFailAlloc_312_; 
v_reuseFailAlloc_312_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_312_, 0, v_localSorryMap_294_);
v___x_300_ = v_reuseFailAlloc_312_;
goto v_reusejp_299_;
}
v_reusejp_299_:
{
lean_object* v___x_301_; lean_object* v___x_302_; uint8_t v___x_303_; 
lean_ctor_set_uint8(v___x_300_, sizeof(void*)*1, v___x_298_);
v___x_301_ = lean_unsigned_to_nat(0u);
v___x_302_ = lean_array_get_size(v_decls_284_);
v___x_303_ = lean_nat_dec_lt(v___x_301_, v___x_302_);
if (v___x_303_ == 0)
{
v_snd_290_ = v___x_300_;
goto v___jp_289_;
}
else
{
lean_object* v___x_304_; size_t v___x_305_; size_t v___x_306_; lean_object* v___x_307_; 
v___x_304_ = lean_box(0);
v___x_305_ = ((size_t)0ULL);
v___x_306_ = lean_usize_of_nat(v___x_302_);
v___x_307_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Sorry_collect_spec__0(v_decls_284_, v___x_305_, v___x_306_, v___x_304_, v___x_300_, v_a_286_, v_a_287_);
if (lean_obj_tag(v___x_307_) == 0)
{
lean_object* v_a_308_; lean_object* v_snd_309_; uint8_t v_modified_310_; 
v_a_308_ = lean_ctor_get(v___x_307_, 0);
lean_inc(v_a_308_);
lean_dec_ref_known(v___x_307_, 1);
v_snd_309_ = lean_ctor_get(v_a_308_, 1);
lean_inc(v_snd_309_);
lean_dec(v_a_308_);
v_modified_310_ = lean_ctor_get_uint8(v_snd_309_, sizeof(void*)*1);
if (v_modified_310_ == 0)
{
v_snd_290_ = v_snd_309_;
goto v___jp_289_;
}
else
{
v_a_285_ = v_snd_309_;
goto _start;
}
}
else
{
return v___x_307_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Sorry_collect___boxed(lean_object* v_decls_314_, lean_object* v_a_315_, lean_object* v_a_316_, lean_object* v_a_317_, lean_object* v_a_318_){
_start:
{
lean_object* v_res_319_; 
v_res_319_ = l_Lean_IR_Sorry_collect(v_decls_314_, v_a_315_, v_a_316_, v_a_317_);
lean_dec(v_a_317_);
lean_dec_ref(v_a_316_);
lean_dec_ref(v_decls_314_);
return v_res_319_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_updateSorryDep_spec__0(lean_object* v_snd_320_, size_t v_sz_321_, size_t v_i_322_, lean_object* v_bs_323_){
_start:
{
uint8_t v___x_324_; 
v___x_324_ = lean_usize_dec_lt(v_i_322_, v_sz_321_);
if (v___x_324_ == 0)
{
return v_bs_323_;
}
else
{
lean_object* v_v_325_; lean_object* v___x_326_; lean_object* v_bs_x27_327_; lean_object* v___y_329_; 
v_v_325_ = lean_array_uget(v_bs_323_, v_i_322_);
v___x_326_ = lean_unsigned_to_nat(0u);
v_bs_x27_327_ = lean_array_uset(v_bs_323_, v_i_322_, v___x_326_);
if (lean_obj_tag(v_v_325_) == 0)
{
lean_object* v_f_334_; lean_object* v_xs_335_; lean_object* v_type_336_; lean_object* v_body_337_; lean_object* v_info_338_; lean_object* v_localSorryMap_339_; lean_object* v___x_340_; 
v_f_334_ = lean_ctor_get(v_v_325_, 0);
v_xs_335_ = lean_ctor_get(v_v_325_, 1);
v_type_336_ = lean_ctor_get(v_v_325_, 2);
v_body_337_ = lean_ctor_get(v_v_325_, 3);
v_info_338_ = lean_ctor_get(v_v_325_, 4);
lean_inc_ref(v_info_338_);
v_localSorryMap_339_ = lean_ctor_get(v_snd_320_, 0);
v___x_340_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_localSorryMap_339_, v_f_334_);
if (lean_obj_tag(v___x_340_) == 1)
{
lean_object* v___x_342_; uint8_t v_isShared_343_; uint8_t v_isSharedCheck_357_; 
lean_inc(v_body_337_);
lean_inc(v_type_336_);
lean_inc_ref(v_xs_335_);
lean_inc(v_f_334_);
v_isSharedCheck_357_ = !lean_is_exclusive(v_v_325_);
if (v_isSharedCheck_357_ == 0)
{
lean_object* v_unused_358_; lean_object* v_unused_359_; lean_object* v_unused_360_; lean_object* v_unused_361_; lean_object* v_unused_362_; 
v_unused_358_ = lean_ctor_get(v_v_325_, 4);
lean_dec(v_unused_358_);
v_unused_359_ = lean_ctor_get(v_v_325_, 3);
lean_dec(v_unused_359_);
v_unused_360_ = lean_ctor_get(v_v_325_, 2);
lean_dec(v_unused_360_);
v_unused_361_ = lean_ctor_get(v_v_325_, 1);
lean_dec(v_unused_361_);
v_unused_362_ = lean_ctor_get(v_v_325_, 0);
lean_dec(v_unused_362_);
v___x_342_ = v_v_325_;
v_isShared_343_ = v_isSharedCheck_357_;
goto v_resetjp_341_;
}
else
{
lean_dec(v_v_325_);
v___x_342_ = lean_box(0);
v_isShared_343_ = v_isSharedCheck_357_;
goto v_resetjp_341_;
}
v_resetjp_341_:
{
lean_object* v_maxJp_344_; lean_object* v_maxVar_345_; lean_object* v___x_347_; uint8_t v_isShared_348_; uint8_t v_isSharedCheck_355_; 
v_maxJp_344_ = lean_ctor_get(v_info_338_, 1);
v_maxVar_345_ = lean_ctor_get(v_info_338_, 2);
v_isSharedCheck_355_ = !lean_is_exclusive(v_info_338_);
if (v_isSharedCheck_355_ == 0)
{
lean_object* v_unused_356_; 
v_unused_356_ = lean_ctor_get(v_info_338_, 0);
lean_dec(v_unused_356_);
v___x_347_ = v_info_338_;
v_isShared_348_ = v_isSharedCheck_355_;
goto v_resetjp_346_;
}
else
{
lean_inc(v_maxVar_345_);
lean_inc(v_maxJp_344_);
lean_dec(v_info_338_);
v___x_347_ = lean_box(0);
v_isShared_348_ = v_isSharedCheck_355_;
goto v_resetjp_346_;
}
v_resetjp_346_:
{
lean_object* v___x_350_; 
if (v_isShared_348_ == 0)
{
lean_ctor_set(v___x_347_, 0, v___x_340_);
v___x_350_ = v___x_347_;
goto v_reusejp_349_;
}
else
{
lean_object* v_reuseFailAlloc_354_; 
v_reuseFailAlloc_354_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_354_, 0, v___x_340_);
lean_ctor_set(v_reuseFailAlloc_354_, 1, v_maxJp_344_);
lean_ctor_set(v_reuseFailAlloc_354_, 2, v_maxVar_345_);
v___x_350_ = v_reuseFailAlloc_354_;
goto v_reusejp_349_;
}
v_reusejp_349_:
{
lean_object* v___x_352_; 
if (v_isShared_343_ == 0)
{
lean_ctor_set(v___x_342_, 4, v___x_350_);
v___x_352_ = v___x_342_;
goto v_reusejp_351_;
}
else
{
lean_object* v_reuseFailAlloc_353_; 
v_reuseFailAlloc_353_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_353_, 0, v_f_334_);
lean_ctor_set(v_reuseFailAlloc_353_, 1, v_xs_335_);
lean_ctor_set(v_reuseFailAlloc_353_, 2, v_type_336_);
lean_ctor_set(v_reuseFailAlloc_353_, 3, v_body_337_);
lean_ctor_set(v_reuseFailAlloc_353_, 4, v___x_350_);
v___x_352_ = v_reuseFailAlloc_353_;
goto v_reusejp_351_;
}
v_reusejp_351_:
{
v___y_329_ = v___x_352_;
goto v___jp_328_;
}
}
}
}
}
else
{
lean_dec(v___x_340_);
lean_dec_ref(v_info_338_);
v___y_329_ = v_v_325_;
goto v___jp_328_;
}
}
else
{
v___y_329_ = v_v_325_;
goto v___jp_328_;
}
v___jp_328_:
{
size_t v___x_330_; size_t v___x_331_; lean_object* v___x_332_; 
v___x_330_ = ((size_t)1ULL);
v___x_331_ = lean_usize_add(v_i_322_, v___x_330_);
v___x_332_ = lean_array_uset(v_bs_x27_327_, v_i_322_, v___y_329_);
v_i_322_ = v___x_331_;
v_bs_323_ = v___x_332_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_updateSorryDep_spec__0___boxed(lean_object* v_snd_363_, lean_object* v_sz_364_, lean_object* v_i_365_, lean_object* v_bs_366_){
_start:
{
size_t v_sz_boxed_367_; size_t v_i_boxed_368_; lean_object* v_res_369_; 
v_sz_boxed_367_ = lean_unbox_usize(v_sz_364_);
lean_dec(v_sz_364_);
v_i_boxed_368_ = lean_unbox_usize(v_i_365_);
lean_dec(v_i_365_);
v_res_369_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_updateSorryDep_spec__0(v_snd_363_, v_sz_boxed_367_, v_i_boxed_368_, v_bs_366_);
lean_dec_ref(v_snd_363_);
return v_res_369_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_updateSorryDep(lean_object* v_decls_373_, lean_object* v_a_374_, lean_object* v_a_375_){
_start:
{
lean_object* v___x_377_; lean_object* v___x_378_; 
v___x_377_ = ((lean_object*)(l_Lean_IR_updateSorryDep___closed__0));
v___x_378_ = l_Lean_IR_Sorry_collect(v_decls_373_, v___x_377_, v_a_374_, v_a_375_);
if (lean_obj_tag(v___x_378_) == 0)
{
lean_object* v_a_379_; lean_object* v___x_381_; uint8_t v_isShared_382_; uint8_t v_isSharedCheck_390_; 
v_a_379_ = lean_ctor_get(v___x_378_, 0);
v_isSharedCheck_390_ = !lean_is_exclusive(v___x_378_);
if (v_isSharedCheck_390_ == 0)
{
v___x_381_ = v___x_378_;
v_isShared_382_ = v_isSharedCheck_390_;
goto v_resetjp_380_;
}
else
{
lean_inc(v_a_379_);
lean_dec(v___x_378_);
v___x_381_ = lean_box(0);
v_isShared_382_ = v_isSharedCheck_390_;
goto v_resetjp_380_;
}
v_resetjp_380_:
{
lean_object* v_snd_383_; size_t v_sz_384_; size_t v___x_385_; lean_object* v___x_386_; lean_object* v___x_388_; 
v_snd_383_ = lean_ctor_get(v_a_379_, 1);
lean_inc(v_snd_383_);
lean_dec(v_a_379_);
v_sz_384_ = lean_array_size(v_decls_373_);
v___x_385_ = ((size_t)0ULL);
v___x_386_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_updateSorryDep_spec__0(v_snd_383_, v_sz_384_, v___x_385_, v_decls_373_);
lean_dec(v_snd_383_);
if (v_isShared_382_ == 0)
{
lean_ctor_set(v___x_381_, 0, v___x_386_);
v___x_388_ = v___x_381_;
goto v_reusejp_387_;
}
else
{
lean_object* v_reuseFailAlloc_389_; 
v_reuseFailAlloc_389_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_389_, 0, v___x_386_);
v___x_388_ = v_reuseFailAlloc_389_;
goto v_reusejp_387_;
}
v_reusejp_387_:
{
return v___x_388_;
}
}
}
else
{
lean_object* v_a_391_; lean_object* v___x_393_; uint8_t v_isShared_394_; uint8_t v_isSharedCheck_398_; 
lean_dec_ref(v_decls_373_);
v_a_391_ = lean_ctor_get(v___x_378_, 0);
v_isSharedCheck_398_ = !lean_is_exclusive(v___x_378_);
if (v_isSharedCheck_398_ == 0)
{
v___x_393_ = v___x_378_;
v_isShared_394_ = v_isSharedCheck_398_;
goto v_resetjp_392_;
}
else
{
lean_inc(v_a_391_);
lean_dec(v___x_378_);
v___x_393_ = lean_box(0);
v_isShared_394_ = v_isSharedCheck_398_;
goto v_resetjp_392_;
}
v_resetjp_392_:
{
lean_object* v___x_396_; 
if (v_isShared_394_ == 0)
{
v___x_396_ = v___x_393_;
goto v_reusejp_395_;
}
else
{
lean_object* v_reuseFailAlloc_397_; 
v_reuseFailAlloc_397_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_397_, 0, v_a_391_);
v___x_396_ = v_reuseFailAlloc_397_;
goto v_reusejp_395_;
}
v_reusejp_395_:
{
return v___x_396_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_updateSorryDep___boxed(lean_object* v_decls_399_, lean_object* v_a_400_, lean_object* v_a_401_, lean_object* v_a_402_){
_start:
{
lean_object* v_res_403_; 
v_res_403_ = l_Lean_IR_updateSorryDep(v_decls_399_, v_a_400_, v_a_401_);
lean_dec(v_a_401_);
lean_dec_ref(v_a_400_);
return v_res_403_;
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
