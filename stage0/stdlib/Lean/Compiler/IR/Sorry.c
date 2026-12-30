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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_IR_findDecl___redArg(lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Sorry_visitExpr___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Sorry_visitExpr___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Sorry_visitExpr(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Sorry_visitExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Sorry_visitFnBody(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Sorry_visitFnBody_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Sorry_visitFnBody_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Sorry_visitFnBody___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Sorry_visitDecl(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Sorry_visitDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Sorry_collect_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Sorry_collect_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Sorry_collect(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Sorry_collect___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_updateSorryDep_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_updateSorryDep_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_IR_updateSorryDep___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_IR_updateSorryDep___closed__0 = (const lean_object*)&l_Lean_IR_updateSorryDep___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_IR_updateSorryDep(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_updateSorryDep___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___redArg(lean_object* v_f_6_, lean_object* v_a_7_, lean_object* v_a_8_){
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
lean_object* v___y_37_; uint8_t v___y_38_; 
lean_dec(v___x_35_);
{
struct lean_results_1 _res = l_Lean_IR_findDecl___redArg(v_f_6_, v_a_8_);
v___y_37_ = _res.v0;
v___y_38_ = _res.v1;
}
if (v___y_38_ == 0)
{
if (lean_obj_tag(v___y_37_) == 1)
{
lean_object* v_val_39_; 
v_val_39_ = lean_ctor_get(v___y_37_, 0);
lean_inc(v_val_39_);
lean_dec_ref_known(v___y_37_, 1);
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
lean_dec(v___y_37_);
v___y_22_ = v_a_7_;
v___y_23_ = v_a_8_;
goto v___jp_21_;
}
}
else
{
uint8_t v_tag_43_; 
lean_dec_ref(v_a_7_);
lean_dec(v_f_6_);
v_tag_43_ = 1;
struct lean_results_1 _res = {v___y_37_, v_tag_43_};
return _res;
}
}
}
else
{
lean_object* v___x_44_; lean_object* v___x_45_; uint8_t v_tag_46_; 
v___x_44_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_44_, 0, v_f_6_);
v___x_45_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_45_, 0, v___x_44_);
lean_ctor_set(v___x_45_, 1, v_a_7_);
v_tag_46_ = 0;
struct lean_results_1 _res = {v___x_45_, v_tag_46_};
return _res;
}
v___jp_10_:
{
lean_object* v___x_13_; uint8_t v___x_14_; 
v___x_13_ = ((lean_object*)(l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___redArg___closed__1));
v___x_14_ = lean_name_eq(v_g_11_, v___x_13_);
if (v___x_14_ == 0)
{
lean_object* v___x_15_; lean_object* v___x_16_; uint8_t v_tag_17_; 
lean_dec(v_f_6_);
v___x_15_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_15_, 0, v_g_11_);
v___x_16_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_16_, 0, v___x_15_);
lean_ctor_set(v___x_16_, 1, v___y_12_);
v_tag_17_ = 0;
struct lean_results_1 _res = {v___x_16_, v_tag_17_};
return _res;
}
else
{
lean_object* v___x_18_; lean_object* v___x_19_; uint8_t v_tag_20_; 
lean_dec(v_g_11_);
v___x_18_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_18_, 0, v_f_6_);
v___x_19_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_19_, 0, v___x_18_);
lean_ctor_set(v___x_19_, 1, v___y_12_);
v_tag_20_ = 0;
struct lean_results_1 _res = {v___x_19_, v_tag_20_};
return _res;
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
lean_object* v___x_29_; lean_object* v___x_30_; uint8_t v_tag_31_; 
lean_dec(v___x_27_);
lean_dec(v_f_6_);
v___x_29_ = ((lean_object*)(l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___redArg___closed__2));
v___x_30_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_30_, 0, v___x_29_);
lean_ctor_set(v___x_30_, 1, v___y_22_);
v_tag_31_ = 0;
struct lean_results_1 _res = {v___x_30_, v_tag_31_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___redArg___boxed(lean_object* v_f_47_, lean_object* v_a_48_, lean_object* v_a_49_, lean_object* v_a_50_){
_start:
{
lean_object* v_res_51_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___redArg(v_f_47_, v_a_48_, v_a_49_);
v_res_51_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_51_, 0, _res.v0);
}
lean_dec(v_a_49_);
return v_res_51_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f(lean_object* v_f_52_, lean_object* v_a_53_, lean_object* v_a_54_, lean_object* v_a_55_){
_start:
{
return l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___redArg(v_f_52_, v_a_53_, v_a_55_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___boxed(lean_object* v_f_59_, lean_object* v_a_60_, lean_object* v_a_61_, lean_object* v_a_62_, lean_object* v_a_63_){
_start:
{
lean_object* v_res_64_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f(v_f_59_, v_a_60_, v_a_61_, v_a_62_);
v_res_64_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_64_, 0, _res.v0);
}
lean_dec(v_a_62_);
lean_dec_ref(v_a_61_);
return v_res_64_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Sorry_visitExpr___redArg(lean_object* v_x_65_, lean_object* v_a_66_, lean_object* v_a_67_){
_start:
{
switch(lean_ptr_tag(v_x_65_))
{
case 6:
{
lean_object* v_c_69_; 
v_c_69_ = lean_ctor_get(v_x_65_, 0);
lean_inc(v_c_69_);
lean_dec_ref_known(v_x_65_, 3);
return l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___redArg(v_c_69_, v_a_66_, v_a_67_);
}
case 7:
{
lean_object* v_c_72_; 
v_c_72_ = lean_ctor_get(v_x_65_, 0);
lean_inc(v_c_72_);
lean_dec_ref_known(v_x_65_, 3);
return l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___redArg(v_c_72_, v_a_66_, v_a_67_);
}
default: 
{
lean_object* v___x_75_; lean_object* v___x_76_; uint8_t v_tag_77_; 
lean_dec_ref(v_x_65_);
v___x_75_ = ((lean_object*)(l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___redArg___closed__2));
v___x_76_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_76_, 0, v___x_75_);
lean_ctor_set(v___x_76_, 1, v_a_66_);
v_tag_77_ = 0;
struct lean_results_1 _res = {v___x_76_, v_tag_77_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Sorry_visitExpr___redArg___boxed(lean_object* v_x_78_, lean_object* v_a_79_, lean_object* v_a_80_, lean_object* v_a_81_){
_start:
{
lean_object* v_res_82_; 
{
struct lean_results_1 _res = l_Lean_IR_Sorry_visitExpr___redArg(v_x_78_, v_a_79_, v_a_80_);
v_res_82_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_82_, 0, _res.v0);
}
lean_dec(v_a_80_);
return v_res_82_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Sorry_visitExpr(lean_object* v_x_83_, lean_object* v_a_84_, lean_object* v_a_85_, lean_object* v_a_86_){
_start:
{
return l_Lean_IR_Sorry_visitExpr___redArg(v_x_83_, v_a_84_, v_a_86_);
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Sorry_visitExpr___boxed(lean_object* v_x_90_, lean_object* v_a_91_, lean_object* v_a_92_, lean_object* v_a_93_, lean_object* v_a_94_){
_start:
{
lean_object* v_res_95_; 
{
struct lean_results_1 _res = l_Lean_IR_Sorry_visitExpr(v_x_90_, v_a_91_, v_a_92_, v_a_93_);
v_res_95_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_95_, 0, _res.v0);
}
lean_dec(v_a_93_);
lean_dec_ref(v_a_92_);
return v_res_95_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Sorry_visitFnBody(lean_object* v_b_96_, lean_object* v_a_97_, lean_object* v_a_98_, lean_object* v_a_99_){
_start:
{
switch(lean_obj_tag(v_b_96_))
{
case 0:
{
lean_object* v_e_101_; lean_object* v_b_102_; lean_object* v___y_103_; uint8_t v___y_104_; 
v_e_101_ = lean_ctor_get(v_b_96_, 2);
lean_inc_ref(v_e_101_);
v_b_102_ = lean_ctor_get(v_b_96_, 3);
lean_inc(v_b_102_);
lean_dec_ref_known(v_b_96_, 4);
{
struct lean_results_1 _res = l_Lean_IR_Sorry_visitExpr___redArg(v_e_101_, v_a_97_, v_a_99_);
v___y_103_ = _res.v0;
v___y_104_ = _res.v1;
}
if (v___y_104_ == 0)
{
lean_object* v_fst_105_; 
v_fst_105_ = lean_ctor_get(v___y_103_, 0);
if (lean_obj_tag(v_fst_105_) == 0)
{
lean_dec(v_b_102_);
struct lean_results_1 _res = {v___y_103_, v___y_104_};
return _res;
}
else
{
lean_object* v_snd_106_; 
v_snd_106_ = lean_ctor_get(v___y_103_, 1);
lean_inc(v_snd_106_);
lean_dec(v___y_103_);
v_b_96_ = v_b_102_;
v_a_97_ = v_snd_106_;
goto _start;
}
}
else
{
lean_dec(v_b_102_);
struct lean_results_1 _res = {v___y_103_, v___y_104_};
return _res;
}
}
case 1:
{
lean_object* v_v_109_; lean_object* v_b_110_; lean_object* v___y_111_; uint8_t v___y_112_; 
v_v_109_ = lean_ctor_get(v_b_96_, 2);
lean_inc(v_v_109_);
v_b_110_ = lean_ctor_get(v_b_96_, 3);
lean_inc(v_b_110_);
lean_dec_ref_known(v_b_96_, 4);
{
struct lean_results_1 _res = l_Lean_IR_Sorry_visitFnBody(v_v_109_, v_a_97_, v_a_98_, v_a_99_);
v___y_111_ = _res.v0;
v___y_112_ = _res.v1;
}
if (v___y_112_ == 0)
{
lean_object* v_fst_113_; 
v_fst_113_ = lean_ctor_get(v___y_111_, 0);
if (lean_obj_tag(v_fst_113_) == 0)
{
lean_dec(v_b_110_);
struct lean_results_1 _res = {v___y_111_, v___y_112_};
return _res;
}
else
{
lean_object* v_snd_114_; 
v_snd_114_ = lean_ctor_get(v___y_111_, 1);
lean_inc(v_snd_114_);
lean_dec(v___y_111_);
v_b_96_ = v_b_110_;
v_a_97_ = v_snd_114_;
goto _start;
}
}
else
{
lean_dec(v_b_110_);
struct lean_results_1 _res = {v___y_111_, v___y_112_};
return _res;
}
}
case 9:
{
lean_object* v_cs_117_; lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; uint8_t v___x_121_; 
v_cs_117_ = lean_ctor_get(v_b_96_, 3);
lean_inc_ref(v_cs_117_);
lean_dec_ref_known(v_b_96_, 4);
v___x_118_ = lean_unsigned_to_nat(0u);
v___x_119_ = lean_array_get_size(v_cs_117_);
v___x_120_ = lean_box(0);
v___x_121_ = lean_nat_dec_lt(v___x_118_, v___x_119_);
if (v___x_121_ == 0)
{
lean_object* v___x_122_; lean_object* v___x_123_; uint8_t v_tag_124_; 
lean_dec_ref(v_cs_117_);
v___x_122_ = ((lean_object*)(l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___redArg___closed__2));
v___x_123_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_123_, 0, v___x_122_);
lean_ctor_set(v___x_123_, 1, v_a_97_);
v_tag_124_ = 0;
struct lean_results_1 _res = {v___x_123_, v_tag_124_};
return _res;
}
else
{
size_t v___x_125_; size_t v___x_126_; lean_object* v___y_127_; uint8_t v___y_128_; 
v___x_125_ = ((size_t)0ULL);
v___x_126_ = lean_usize_of_nat(v___x_119_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Sorry_visitFnBody_spec__0(v_cs_117_, v___x_125_, v___x_126_, v___x_120_, v_a_97_, v_a_98_, v_a_99_);
v___y_127_ = _res.v0;
v___y_128_ = _res.v1;
}
lean_dec_ref(v_cs_117_);
struct lean_results_1 _res = {v___y_127_, v___y_128_};
return _res;
}
}
default: 
{
uint8_t v___x_129_; 
v___x_129_ = l_Lean_IR_FnBody_isTerminal(v_b_96_);
if (v___x_129_ == 0)
{
lean_object* v___x_130_; 
v___x_130_ = l_Lean_IR_FnBody_body(v_b_96_);
lean_dec(v_b_96_);
v_b_96_ = v___x_130_;
goto _start;
}
else
{
lean_object* v___x_133_; lean_object* v___x_134_; uint8_t v_tag_135_; 
lean_dec(v_b_96_);
v___x_133_ = ((lean_object*)(l___private_Lean_Compiler_IR_Sorry_0__Lean_IR_Sorry_visitExpr_getSorryDepFor_x3f___redArg___closed__2));
v___x_134_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_134_, 0, v___x_133_);
lean_ctor_set(v___x_134_, 1, v_a_97_);
v_tag_135_ = 0;
struct lean_results_1 _res = {v___x_134_, v_tag_135_};
return _res;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Sorry_visitFnBody_spec__0(lean_object* v_as_136_, size_t v_i_137_, size_t v_stop_138_, lean_object* v_b_139_, lean_object* v___y_140_, lean_object* v___y_141_, lean_object* v___y_142_){
_start:
{
uint8_t v___x_144_; 
v___x_144_ = lean_usize_dec_eq(v_i_137_, v_stop_138_);
if (v___x_144_ == 0)
{
lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___y_147_; uint8_t v___y_148_; 
v___x_145_ = lean_array_uget_borrowed(v_as_136_, v_i_137_);
v___x_146_ = l_Lean_IR_Alt_body(v___x_145_);
{
struct lean_results_1 _res = l_Lean_IR_Sorry_visitFnBody(v___x_146_, v___y_140_, v___y_141_, v___y_142_);
v___y_147_ = _res.v0;
v___y_148_ = _res.v1;
}
if (v___y_148_ == 0)
{
lean_object* v_fst_149_; 
v_fst_149_ = lean_ctor_get(v___y_147_, 0);
if (lean_obj_tag(v_fst_149_) == 0)
{
struct lean_results_1 _res = {v___y_147_, v___y_148_};
return _res;
}
else
{
lean_object* v_snd_150_; lean_object* v_a_151_; size_t v___x_152_; size_t v___x_153_; 
lean_inc_ref(v_fst_149_);
v_snd_150_ = lean_ctor_get(v___y_147_, 1);
lean_inc(v_snd_150_);
lean_dec(v___y_147_);
v_a_151_ = lean_ctor_get(v_fst_149_, 0);
lean_inc(v_a_151_);
lean_dec_ref_known(v_fst_149_, 1);
v___x_152_ = ((size_t)1ULL);
v___x_153_ = lean_usize_add(v_i_137_, v___x_152_);
v_i_137_ = v___x_153_;
v_b_139_ = v_a_151_;
v___y_140_ = v_snd_150_;
goto _start;
}
}
else
{
struct lean_results_1 _res = {v___y_147_, v___y_148_};
return _res;
}
}
else
{
lean_object* v___x_156_; lean_object* v___x_157_; uint8_t v_tag_158_; 
v___x_156_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_156_, 0, v_b_139_);
v___x_157_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_157_, 0, v___x_156_);
lean_ctor_set(v___x_157_, 1, v___y_140_);
v_tag_158_ = 0;
struct lean_results_1 _res = {v___x_157_, v_tag_158_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Sorry_visitFnBody_spec__0___boxed(lean_object* v_as_159_, lean_object* v_i_160_, lean_object* v_stop_161_, lean_object* v_b_162_, lean_object* v___y_163_, lean_object* v___y_164_, lean_object* v___y_165_, lean_object* v___y_166_){
_start:
{
size_t v_i_boxed_167_; size_t v_stop_boxed_168_; lean_object* v_res_169_; 
v_i_boxed_167_ = lean_unbox_usize(v_i_160_);
lean_dec(v_i_160_);
v_stop_boxed_168_ = lean_unbox_usize(v_stop_161_);
lean_dec(v_stop_161_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Sorry_visitFnBody_spec__0(v_as_159_, v_i_boxed_167_, v_stop_boxed_168_, v_b_162_, v___y_163_, v___y_164_, v___y_165_);
v_res_169_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_169_, 0, _res.v0);
}
lean_dec(v___y_165_);
lean_dec_ref(v___y_164_);
lean_dec_ref(v_as_159_);
return v_res_169_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Sorry_visitFnBody___boxed(lean_object* v_b_170_, lean_object* v_a_171_, lean_object* v_a_172_, lean_object* v_a_173_, lean_object* v_a_174_){
_start:
{
lean_object* v_res_175_; 
{
struct lean_results_1 _res = l_Lean_IR_Sorry_visitFnBody(v_b_170_, v_a_171_, v_a_172_, v_a_173_);
v_res_175_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_175_, 0, _res.v0);
}
lean_dec(v_a_173_);
lean_dec_ref(v_a_172_);
return v_res_175_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Sorry_visitDecl(lean_object* v_d_176_, lean_object* v_a_177_, lean_object* v_a_178_, lean_object* v_a_179_){
_start:
{
if (lean_ptr_tag(v_d_176_) == 0)
{
lean_object* v_f_181_; lean_object* v_body_182_; lean_object* v_localSorryMap_183_; lean_object* v___x_184_; 
v_f_181_ = lean_ctor_get(v_d_176_, 0);
lean_inc(v_f_181_);
v_body_182_ = lean_ctor_get(v_d_176_, 3);
lean_inc(v_body_182_);
lean_dec_ref_known(v_d_176_, 5);
v_localSorryMap_183_ = lean_ctor_get(v_a_177_, 0);
v___x_184_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_localSorryMap_183_, v_f_181_);
if (!lean_is_scalar(v___x_184_))
{
lean_object* v___x_222_; lean_object* v___x_223_; uint8_t v_tag_224_; 
lean_dec_ref_known(v___x_184_, 1);
lean_dec(v_body_182_);
lean_dec(v_f_181_);
v___x_222_ = lean_box(0);
v___x_223_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_223_, 0, v___x_222_);
lean_ctor_set(v___x_223_, 1, v_a_177_);
v_tag_224_ = 0;
struct lean_results_1 _res = {v___x_223_, v_tag_224_};
return _res;
}
else
{
lean_object* v___y_185_; uint8_t v___y_186_; 
{
struct lean_results_1 _res = l_Lean_IR_Sorry_visitFnBody(v_body_182_, v_a_177_, v_a_178_, v_a_179_);
v___y_185_ = _res.v0;
v___y_186_ = _res.v1;
}
if (v___y_186_ == 0)
{
lean_object* v_fst_187_; 
v_fst_187_ = lean_ctor_get(v___y_185_, 0);
if (lean_obj_tag(v_fst_187_) == 0)
{
lean_object* v_snd_188_; lean_object* v___x_190_; uint8_t v_isShared_191_; uint8_t v_isSharedCheck_208_; 
lean_inc_ref(v_fst_187_);
v_snd_188_ = lean_ctor_get(v___y_185_, 1);
v_isSharedCheck_208_ = !lean_is_exclusive(v___y_185_);
if (v_isSharedCheck_208_ == 0)
{
lean_object* v_unused_209_; 
v_unused_209_ = lean_ctor_get(v___y_185_, 0);
lean_dec(v_unused_209_);
v___x_190_ = v___y_185_;
v_isShared_191_ = v_isSharedCheck_208_;
goto v_resetjp_189_;
}
else
{
lean_inc(v_snd_188_);
lean_dec(v___y_185_);
v___x_190_ = lean_box(0);
v_isShared_191_ = v_isSharedCheck_208_;
goto v_resetjp_189_;
}
v_resetjp_189_:
{
lean_object* v_a_192_; lean_object* v_localSorryMap_193_; lean_object* v___x_195_; uint8_t v_isShared_196_; uint8_t v_isSharedCheck_207_; 
v_a_192_ = lean_ctor_get(v_fst_187_, 0);
lean_inc(v_a_192_);
lean_dec_ref_known(v_fst_187_, 1);
v_localSorryMap_193_ = lean_ctor_get(v_snd_188_, 0);
v_isSharedCheck_207_ = !lean_is_exclusive(v_snd_188_);
if (v_isSharedCheck_207_ == 0)
{
v___x_195_ = v_snd_188_;
v_isShared_196_ = v_isSharedCheck_207_;
goto v_resetjp_194_;
}
else
{
lean_inc(v_localSorryMap_193_);
lean_dec(v_snd_188_);
v___x_195_ = lean_box(0);
v_isShared_196_ = v_isSharedCheck_207_;
goto v_resetjp_194_;
}
v_resetjp_194_:
{
lean_object* v___x_197_; lean_object* v___x_198_; uint8_t v___x_199_; lean_object* v___x_201_; 
v___x_197_ = lean_box(0);
v___x_198_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_f_181_, v_a_192_, v_localSorryMap_193_);
v___x_199_ = 1;
if (v_isShared_196_ == 0)
{
lean_ctor_set(v___x_195_, 0, v___x_198_);
v___x_201_ = v___x_195_;
goto v_reusejp_200_;
}
else
{
lean_object* v_reuseFailAlloc_206_; 
v_reuseFailAlloc_206_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_206_, 0, v___x_198_);
v___x_201_ = v_reuseFailAlloc_206_;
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
lean_object* v_reuseFailAlloc_205_; 
v_reuseFailAlloc_205_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_205_, 0, v___x_197_);
lean_ctor_set(v_reuseFailAlloc_205_, 1, v___x_201_);
v___x_203_ = v_reuseFailAlloc_205_;
goto v_reusejp_202_;
}
v_reusejp_202_:
{
uint8_t v_tag_204_; 
v_tag_204_ = 0;
struct lean_results_1 _res = {v___x_203_, v_tag_204_};
return _res;
}
}
}
}
}
else
{
lean_object* v_snd_210_; lean_object* v___x_212_; uint8_t v_isShared_213_; uint8_t v_isSharedCheck_219_; 
lean_dec(v_f_181_);
v_snd_210_ = lean_ctor_get(v___y_185_, 1);
v_isSharedCheck_219_ = !lean_is_exclusive(v___y_185_);
if (v_isSharedCheck_219_ == 0)
{
lean_object* v_unused_220_; 
v_unused_220_ = lean_ctor_get(v___y_185_, 0);
lean_dec(v_unused_220_);
v___x_212_ = v___y_185_;
v_isShared_213_ = v_isSharedCheck_219_;
goto v_resetjp_211_;
}
else
{
lean_inc(v_snd_210_);
lean_dec(v___y_185_);
v___x_212_ = lean_box(0);
v_isShared_213_ = v_isSharedCheck_219_;
goto v_resetjp_211_;
}
v_resetjp_211_:
{
lean_object* v___x_214_; lean_object* v___x_216_; 
v___x_214_ = lean_box(0);
if (v_isShared_213_ == 0)
{
lean_ctor_set(v___x_212_, 0, v___x_214_);
v___x_216_ = v___x_212_;
goto v_reusejp_215_;
}
else
{
lean_object* v_reuseFailAlloc_218_; 
v_reuseFailAlloc_218_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_218_, 0, v___x_214_);
lean_ctor_set(v_reuseFailAlloc_218_, 1, v_snd_210_);
v___x_216_ = v_reuseFailAlloc_218_;
goto v_reusejp_215_;
}
v_reusejp_215_:
{
uint8_t v_tag_217_; 
v_tag_217_ = 0;
struct lean_results_1 _res = {v___x_216_, v_tag_217_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_221_; 
lean_dec(v_f_181_);
v_tag_221_ = 1;
struct lean_results_1 _res = {v___y_185_, v_tag_221_};
return _res;
}
}
}
else
{
lean_object* v___x_225_; lean_object* v___x_226_; uint8_t v_tag_227_; 
lean_dec_ref(v_d_176_);
v___x_225_ = lean_box(0);
v___x_226_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_226_, 0, v___x_225_);
lean_ctor_set(v___x_226_, 1, v_a_177_);
v_tag_227_ = 0;
struct lean_results_1 _res = {v___x_226_, v_tag_227_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Sorry_visitDecl___boxed(lean_object* v_d_228_, lean_object* v_a_229_, lean_object* v_a_230_, lean_object* v_a_231_, lean_object* v_a_232_){
_start:
{
lean_object* v_res_233_; 
{
struct lean_results_1 _res = l_Lean_IR_Sorry_visitDecl(v_d_228_, v_a_229_, v_a_230_, v_a_231_);
v_res_233_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_233_, 0, _res.v0);
}
lean_dec(v_a_231_);
lean_dec_ref(v_a_230_);
return v_res_233_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Sorry_collect_spec__0(lean_object* v_as_234_, size_t v_i_235_, size_t v_stop_236_, lean_object* v_b_237_, lean_object* v___y_238_, lean_object* v___y_239_, lean_object* v___y_240_){
_start:
{
uint8_t v___x_242_; 
v___x_242_ = lean_usize_dec_eq(v_i_235_, v_stop_236_);
if (v___x_242_ == 0)
{
lean_object* v___x_243_; lean_object* v___y_244_; uint8_t v___y_245_; 
v___x_243_ = lean_array_uget_borrowed(v_as_234_, v_i_235_);
lean_inc(v___x_243_);
{
struct lean_results_1 _res = l_Lean_IR_Sorry_visitDecl(v___x_243_, v___y_238_, v___y_239_, v___y_240_);
v___y_244_ = _res.v0;
v___y_245_ = _res.v1;
}
if (v___y_245_ == 0)
{
lean_object* v_fst_246_; lean_object* v_snd_247_; size_t v___x_248_; size_t v___x_249_; 
v_fst_246_ = lean_ctor_get(v___y_244_, 0);
lean_inc(v_fst_246_);
v_snd_247_ = lean_ctor_get(v___y_244_, 1);
lean_inc(v_snd_247_);
lean_dec(v___y_244_);
v___x_248_ = ((size_t)1ULL);
v___x_249_ = lean_usize_add(v_i_235_, v___x_248_);
v_i_235_ = v___x_249_;
v_b_237_ = v_fst_246_;
v___y_238_ = v_snd_247_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_244_, v___y_245_};
return _res;
}
}
else
{
lean_object* v___x_252_; uint8_t v_tag_253_; 
v___x_252_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_252_, 0, v_b_237_);
lean_ctor_set(v___x_252_, 1, v___y_238_);
v_tag_253_ = 0;
struct lean_results_1 _res = {v___x_252_, v_tag_253_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Sorry_collect_spec__0___boxed(lean_object* v_as_254_, lean_object* v_i_255_, lean_object* v_stop_256_, lean_object* v_b_257_, lean_object* v___y_258_, lean_object* v___y_259_, lean_object* v___y_260_, lean_object* v___y_261_){
_start:
{
size_t v_i_boxed_262_; size_t v_stop_boxed_263_; lean_object* v_res_264_; 
v_i_boxed_262_ = lean_unbox_usize(v_i_255_);
lean_dec(v_i_255_);
v_stop_boxed_263_ = lean_unbox_usize(v_stop_256_);
lean_dec(v_stop_256_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Sorry_collect_spec__0(v_as_254_, v_i_boxed_262_, v_stop_boxed_263_, v_b_257_, v___y_258_, v___y_259_, v___y_260_);
v_res_264_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_264_, 0, _res.v0);
}
lean_dec(v___y_260_);
lean_dec_ref(v___y_259_);
lean_dec_ref(v_as_254_);
return v_res_264_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Sorry_collect(lean_object* v_decls_265_, lean_object* v_a_266_, lean_object* v_a_267_, lean_object* v_a_268_){
_start:
{
lean_object* v_snd_271_; lean_object* v_localSorryMap_275_; lean_object* v___x_277_; uint8_t v_isShared_278_; uint8_t v_isSharedCheck_295_; 
v_localSorryMap_275_ = lean_ctor_get(v_a_266_, 0);
v_isSharedCheck_295_ = !lean_is_exclusive(v_a_266_);
if (v_isSharedCheck_295_ == 0)
{
v___x_277_ = v_a_266_;
v_isShared_278_ = v_isSharedCheck_295_;
goto v_resetjp_276_;
}
else
{
lean_inc(v_localSorryMap_275_);
lean_dec(v_a_266_);
v___x_277_ = lean_box(0);
v_isShared_278_ = v_isSharedCheck_295_;
goto v_resetjp_276_;
}
v___jp_270_:
{
lean_object* v___x_272_; lean_object* v___x_273_; uint8_t v_tag_274_; 
v___x_272_ = lean_box(0);
v___x_273_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_273_, 0, v___x_272_);
lean_ctor_set(v___x_273_, 1, v_snd_271_);
v_tag_274_ = 0;
struct lean_results_1 _res = {v___x_273_, v_tag_274_};
return _res;
}
v_resetjp_276_:
{
uint8_t v___x_279_; lean_object* v___x_281_; 
v___x_279_ = 0;
if (v_isShared_278_ == 0)
{
v___x_281_ = v___x_277_;
goto v_reusejp_280_;
}
else
{
lean_object* v_reuseFailAlloc_294_; 
v_reuseFailAlloc_294_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_294_, 0, v_localSorryMap_275_);
v___x_281_ = v_reuseFailAlloc_294_;
goto v_reusejp_280_;
}
v_reusejp_280_:
{
lean_object* v___x_282_; lean_object* v___x_283_; uint8_t v___x_284_; 
lean_ctor_set_uint8(v___x_281_, sizeof(void*)*1, v___x_279_);
v___x_282_ = lean_unsigned_to_nat(0u);
v___x_283_ = lean_array_get_size(v_decls_265_);
v___x_284_ = lean_nat_dec_lt(v___x_282_, v___x_283_);
if (v___x_284_ == 0)
{
v_snd_271_ = v___x_281_;
goto v___jp_270_;
}
else
{
lean_object* v___x_285_; size_t v___x_286_; size_t v___x_287_; lean_object* v___y_288_; uint8_t v___y_289_; 
v___x_285_ = lean_box(0);
v___x_286_ = ((size_t)0ULL);
v___x_287_ = lean_usize_of_nat(v___x_283_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Sorry_collect_spec__0(v_decls_265_, v___x_286_, v___x_287_, v___x_285_, v___x_281_, v_a_267_, v_a_268_);
v___y_288_ = _res.v0;
v___y_289_ = _res.v1;
}
if (v___y_289_ == 0)
{
lean_object* v_snd_290_; uint8_t v_modified_291_; 
v_snd_290_ = lean_ctor_get(v___y_288_, 1);
lean_inc(v_snd_290_);
lean_dec(v___y_288_);
v_modified_291_ = lean_ctor_get_uint8(v_snd_290_, sizeof(void*)*1);
if (v_modified_291_ == 0)
{
v_snd_271_ = v_snd_290_;
goto v___jp_270_;
}
else
{
v_a_266_ = v_snd_290_;
goto _start;
}
}
else
{
struct lean_results_1 _res = {v___y_288_, v___y_289_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Sorry_collect___boxed(lean_object* v_decls_296_, lean_object* v_a_297_, lean_object* v_a_298_, lean_object* v_a_299_, lean_object* v_a_300_){
_start:
{
lean_object* v_res_301_; 
{
struct lean_results_1 _res = l_Lean_IR_Sorry_collect(v_decls_296_, v_a_297_, v_a_298_, v_a_299_);
v_res_301_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_301_, 0, _res.v0);
}
lean_dec(v_a_299_);
lean_dec_ref(v_a_298_);
lean_dec_ref(v_decls_296_);
return v_res_301_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_updateSorryDep_spec__0(lean_object* v_snd_302_, size_t v_sz_303_, size_t v_i_304_, lean_object* v_bs_305_){
_start:
{
uint8_t v___x_306_; 
v___x_306_ = lean_usize_dec_lt(v_i_304_, v_sz_303_);
if (v___x_306_ == 0)
{
return v_bs_305_;
}
else
{
lean_object* v_v_307_; lean_object* v___x_308_; lean_object* v_bs_x27_309_; lean_object* v___y_311_; 
v_v_307_ = lean_array_uget(v_bs_305_, v_i_304_);
v___x_308_ = lean_unsigned_to_nat(0u);
v_bs_x27_309_ = lean_array_uset(v_bs_305_, v_i_304_, v___x_308_);
if (lean_obj_tag(v_v_307_) == 0)
{
lean_object* v_f_316_; lean_object* v_xs_317_; lean_object* v_type_318_; lean_object* v_body_319_; lean_object* v_info_320_; lean_object* v_localSorryMap_321_; lean_object* v___x_322_; 
v_f_316_ = lean_ctor_get(v_v_307_, 0);
v_xs_317_ = lean_ctor_get(v_v_307_, 1);
v_type_318_ = lean_ctor_get(v_v_307_, 2);
v_body_319_ = lean_ctor_get(v_v_307_, 3);
v_info_320_ = lean_ctor_get(v_v_307_, 4);
lean_inc_ref(v_info_320_);
v_localSorryMap_321_ = lean_ctor_get(v_snd_302_, 0);
v___x_322_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_localSorryMap_321_, v_f_316_);
if (lean_obj_tag(v___x_322_) == 1)
{
lean_object* v___x_324_; uint8_t v_isShared_325_; uint8_t v_isSharedCheck_339_; 
lean_inc(v_body_319_);
lean_inc(v_type_318_);
lean_inc_ref(v_xs_317_);
lean_inc(v_f_316_);
v_isSharedCheck_339_ = !lean_is_exclusive(v_v_307_);
if (v_isSharedCheck_339_ == 0)
{
lean_object* v_unused_340_; lean_object* v_unused_341_; lean_object* v_unused_342_; lean_object* v_unused_343_; lean_object* v_unused_344_; 
v_unused_340_ = lean_ctor_get(v_v_307_, 4);
lean_dec(v_unused_340_);
v_unused_341_ = lean_ctor_get(v_v_307_, 3);
lean_dec(v_unused_341_);
v_unused_342_ = lean_ctor_get(v_v_307_, 2);
lean_dec(v_unused_342_);
v_unused_343_ = lean_ctor_get(v_v_307_, 1);
lean_dec(v_unused_343_);
v_unused_344_ = lean_ctor_get(v_v_307_, 0);
lean_dec(v_unused_344_);
v___x_324_ = v_v_307_;
v_isShared_325_ = v_isSharedCheck_339_;
goto v_resetjp_323_;
}
else
{
lean_dec(v_v_307_);
v___x_324_ = lean_box(0);
v_isShared_325_ = v_isSharedCheck_339_;
goto v_resetjp_323_;
}
v_resetjp_323_:
{
lean_object* v_maxJp_326_; lean_object* v_maxVar_327_; lean_object* v___x_329_; uint8_t v_isShared_330_; uint8_t v_isSharedCheck_337_; 
v_maxJp_326_ = lean_ctor_get(v_info_320_, 1);
v_maxVar_327_ = lean_ctor_get(v_info_320_, 2);
v_isSharedCheck_337_ = !lean_is_exclusive(v_info_320_);
if (v_isSharedCheck_337_ == 0)
{
lean_object* v_unused_338_; 
v_unused_338_ = lean_ctor_get(v_info_320_, 0);
lean_dec(v_unused_338_);
v___x_329_ = v_info_320_;
v_isShared_330_ = v_isSharedCheck_337_;
goto v_resetjp_328_;
}
else
{
lean_inc(v_maxVar_327_);
lean_inc(v_maxJp_326_);
lean_dec(v_info_320_);
v___x_329_ = lean_box(0);
v_isShared_330_ = v_isSharedCheck_337_;
goto v_resetjp_328_;
}
v_resetjp_328_:
{
lean_object* v___x_332_; 
if (v_isShared_330_ == 0)
{
lean_ctor_set(v___x_329_, 0, v___x_322_);
v___x_332_ = v___x_329_;
goto v_reusejp_331_;
}
else
{
lean_object* v_reuseFailAlloc_336_; 
v_reuseFailAlloc_336_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_336_, 0, v___x_322_);
lean_ctor_set(v_reuseFailAlloc_336_, 1, v_maxJp_326_);
lean_ctor_set(v_reuseFailAlloc_336_, 2, v_maxVar_327_);
v___x_332_ = v_reuseFailAlloc_336_;
goto v_reusejp_331_;
}
v_reusejp_331_:
{
lean_object* v___x_334_; 
if (v_isShared_325_ == 0)
{
lean_ctor_set(v___x_324_, 4, v___x_332_);
v___x_334_ = v___x_324_;
goto v_reusejp_333_;
}
else
{
lean_object* v_reuseFailAlloc_335_; 
v_reuseFailAlloc_335_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_335_, 0, v_f_316_);
lean_ctor_set(v_reuseFailAlloc_335_, 1, v_xs_317_);
lean_ctor_set(v_reuseFailAlloc_335_, 2, v_type_318_);
lean_ctor_set(v_reuseFailAlloc_335_, 3, v_body_319_);
lean_ctor_set(v_reuseFailAlloc_335_, 4, v___x_332_);
v___x_334_ = v_reuseFailAlloc_335_;
goto v_reusejp_333_;
}
v_reusejp_333_:
{
v___y_311_ = v___x_334_;
goto v___jp_310_;
}
}
}
}
}
else
{
lean_dec(v___x_322_);
lean_dec_ref(v_info_320_);
v___y_311_ = v_v_307_;
goto v___jp_310_;
}
}
else
{
v___y_311_ = v_v_307_;
goto v___jp_310_;
}
v___jp_310_:
{
size_t v___x_312_; size_t v___x_313_; lean_object* v___x_314_; 
v___x_312_ = ((size_t)1ULL);
v___x_313_ = lean_usize_add(v_i_304_, v___x_312_);
v___x_314_ = lean_array_uset(v_bs_x27_309_, v_i_304_, v___y_311_);
v_i_304_ = v___x_313_;
v_bs_305_ = v___x_314_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_updateSorryDep_spec__0___boxed(lean_object* v_snd_345_, lean_object* v_sz_346_, lean_object* v_i_347_, lean_object* v_bs_348_){
_start:
{
size_t v_sz_boxed_349_; size_t v_i_boxed_350_; lean_object* v_res_351_; 
v_sz_boxed_349_ = lean_unbox_usize(v_sz_346_);
lean_dec(v_sz_346_);
v_i_boxed_350_ = lean_unbox_usize(v_i_347_);
lean_dec(v_i_347_);
v_res_351_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_updateSorryDep_spec__0(v_snd_345_, v_sz_boxed_349_, v_i_boxed_350_, v_bs_348_);
lean_dec_ref(v_snd_345_);
return v_res_351_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_updateSorryDep(lean_object* v_decls_355_, lean_object* v_a_356_, lean_object* v_a_357_){
_start:
{
lean_object* v___x_359_; lean_object* v___y_360_; uint8_t v___y_361_; 
v___x_359_ = ((lean_object*)(l_Lean_IR_updateSorryDep___closed__0));
{
struct lean_results_1 _res = l_Lean_IR_Sorry_collect(v_decls_355_, v___x_359_, v_a_356_, v_a_357_);
v___y_360_ = _res.v0;
v___y_361_ = _res.v1;
}
if (v___y_361_ == 0)
{
lean_object* v_snd_362_; size_t v_sz_363_; size_t v___x_364_; lean_object* v___x_365_; uint8_t v_tag_366_; 
v_snd_362_ = lean_ctor_get(v___y_360_, 1);
lean_inc(v_snd_362_);
lean_dec(v___y_360_);
v_sz_363_ = lean_array_size(v_decls_355_);
v___x_364_ = ((size_t)0ULL);
v___x_365_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_updateSorryDep_spec__0(v_snd_362_, v_sz_363_, v___x_364_, v_decls_355_);
lean_dec(v_snd_362_);
v_tag_366_ = 0;
struct lean_results_1 _res = {v___x_365_, v_tag_366_};
return _res;
}
else
{
uint8_t v_tag_367_; 
lean_dec_ref(v_decls_355_);
v_tag_367_ = 1;
struct lean_results_1 _res = {v___y_360_, v_tag_367_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_updateSorryDep___boxed(lean_object* v_decls_368_, lean_object* v_a_369_, lean_object* v_a_370_, lean_object* v_a_371_){
_start:
{
lean_object* v_res_372_; 
{
struct lean_results_1 _res = l_Lean_IR_updateSorryDep(v_decls_368_, v_a_369_, v_a_370_);
v_res_372_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_372_, 0, _res.v0);
}
lean_dec(v_a_370_);
lean_dec_ref(v_a_369_);
return v_res_372_;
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
