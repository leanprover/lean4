// Lean compiler output
// Module: Init.Data.List.Monadic
// Imports: public import Init.Data.List.Attach import all Init.Data.List.Control import Init.Data.Array.Bootstrap import Init.Data.Bool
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
LEAN_EXPORT lean_object* l_List_mapM_x27___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_x27___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_x27___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Monadic_0__List_mapM_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Monadic_0__List_mapM_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Monadic_0__List_mapM_x27_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Monadic_0__List_mapM_x27_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Monadic_0__List_filterMapM_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Monadic_0__List_filterMapM_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_zipWithM_x27___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_zipWithM_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_zipWithM_x27___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_zipWithM_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Monadic_0__List_zipWithM_x27_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Monadic_0__List_zipWithM_x27_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Monadic_0__List_zipWithM_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Monadic_0__List_zipWithM_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Monadic_0__List_zipWith_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Monadic_0__List_zipWith_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Monadic_0__List_flatMapM_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Monadic_0__List_flatMapM_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Monadic_0__List_forIn_x27_loop_match__5_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Monadic_0__List_forIn_x27_loop_match__5_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Monadic_0__List_forIn_x27_loop_match__5_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Monadic_0__List_mapA_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Monadic_0__List_mapA_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Monadic_0__List_anyM_match__1_splitter___redArg(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Monadic_0__List_anyM_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Monadic_0__List_anyM_match__1_splitter(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Monadic_0__List_anyM_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_x27___redArg___lam__0(lean_object* v_____do__lift_1_, lean_object* v_toPure_2_, lean_object* v_____do__lift_3_){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; 
v___x_4_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4_, 0, v_____do__lift_1_);
lean_ctor_set(v___x_4_, 1, v_____do__lift_3_);
v___x_5_ = lean_apply_2(v_toPure_2_, lean_box(0), v___x_4_);
return v___x_5_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_x27___redArg(lean_object* v_inst_6_, lean_object* v_f_7_, lean_object* v_x_8_){
_start:
{
if (lean_obj_tag(v_x_8_) == 0)
{
lean_object* v_toApplicative_9_; lean_object* v_toPure_10_; lean_object* v___x_11_; lean_object* v___x_12_; 
v_toApplicative_9_ = lean_ctor_get(v_inst_6_, 0);
lean_inc_ref(v_toApplicative_9_);
lean_dec(v_f_7_);
lean_dec_ref(v_inst_6_);
v_toPure_10_ = lean_ctor_get(v_toApplicative_9_, 1);
lean_inc(v_toPure_10_);
lean_dec_ref(v_toApplicative_9_);
v___x_11_ = lean_box(0);
v___x_12_ = lean_apply_2(v_toPure_10_, lean_box(0), v___x_11_);
return v___x_12_;
}
else
{
lean_object* v_toApplicative_13_; lean_object* v_toBind_14_; lean_object* v_toPure_15_; lean_object* v_head_16_; lean_object* v_tail_17_; lean_object* v___f_18_; lean_object* v___x_19_; lean_object* v___x_20_; 
v_toApplicative_13_ = lean_ctor_get(v_inst_6_, 0);
v_toBind_14_ = lean_ctor_get(v_inst_6_, 1);
lean_inc_n(v_toBind_14_, 2);
v_toPure_15_ = lean_ctor_get(v_toApplicative_13_, 1);
lean_inc(v_toPure_15_);
v_head_16_ = lean_ctor_get(v_x_8_, 0);
lean_inc(v_head_16_);
v_tail_17_ = lean_ctor_get(v_x_8_, 1);
lean_inc(v_tail_17_);
lean_dec_ref_known(v_x_8_, 2);
lean_inc(v_f_7_);
v___f_18_ = lean_alloc_closure((void*)(l_List_mapM_x27___redArg___lam__1), 6, 5);
lean_closure_set(v___f_18_, 0, v_toPure_15_);
lean_closure_set(v___f_18_, 1, v_inst_6_);
lean_closure_set(v___f_18_, 2, v_f_7_);
lean_closure_set(v___f_18_, 3, v_tail_17_);
lean_closure_set(v___f_18_, 4, v_toBind_14_);
v___x_19_ = lean_apply_1(v_f_7_, v_head_16_);
v___x_20_ = lean_apply_4(v_toBind_14_, lean_box(0), lean_box(0), v___x_19_, v___f_18_);
return v___x_20_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_x27___redArg___lam__1(lean_object* v_toPure_21_, lean_object* v_inst_22_, lean_object* v_f_23_, lean_object* v_tail_24_, lean_object* v_toBind_25_, lean_object* v_____do__lift_26_){
_start:
{
lean_object* v___f_27_; lean_object* v___x_28_; lean_object* v___x_29_; 
v___f_27_ = lean_alloc_closure((void*)(l_List_mapM_x27___redArg___lam__0), 3, 2);
lean_closure_set(v___f_27_, 0, v_____do__lift_26_);
lean_closure_set(v___f_27_, 1, v_toPure_21_);
v___x_28_ = l_List_mapM_x27___redArg(v_inst_22_, v_f_23_, v_tail_24_);
v___x_29_ = lean_apply_4(v_toBind_25_, lean_box(0), lean_box(0), v___x_28_, v___f_27_);
return v___x_29_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_x27(lean_object* v_m_30_, lean_object* v_00_u03b1_31_, lean_object* v_00_u03b2_32_, lean_object* v_inst_33_, lean_object* v_f_34_, lean_object* v_x_35_){
_start:
{
lean_object* v___x_36_; 
v___x_36_ = l_List_mapM_x27___redArg(v_inst_33_, v_f_34_, v_x_35_);
return v___x_36_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Monadic_0__List_mapM_match__1_splitter___redArg(lean_object* v_x_37_, lean_object* v_x_38_, lean_object* v_h__1_39_, lean_object* v_h__2_40_){
_start:
{
if (lean_obj_tag(v_x_37_) == 0)
{
lean_object* v___x_41_; 
lean_dec(v_h__2_40_);
v___x_41_ = lean_apply_1(v_h__1_39_, v_x_38_);
return v___x_41_;
}
else
{
lean_object* v_head_42_; lean_object* v_tail_43_; lean_object* v___x_44_; 
lean_dec(v_h__1_39_);
v_head_42_ = lean_ctor_get(v_x_37_, 0);
lean_inc(v_head_42_);
v_tail_43_ = lean_ctor_get(v_x_37_, 1);
lean_inc(v_tail_43_);
lean_dec_ref_known(v_x_37_, 2);
v___x_44_ = lean_apply_3(v_h__2_40_, v_head_42_, v_tail_43_, v_x_38_);
return v___x_44_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Monadic_0__List_mapM_match__1_splitter(lean_object* v_00_u03b1_45_, lean_object* v_00_u03b2_46_, lean_object* v_motive_47_, lean_object* v_x_48_, lean_object* v_x_49_, lean_object* v_h__1_50_, lean_object* v_h__2_51_){
_start:
{
if (lean_obj_tag(v_x_48_) == 0)
{
lean_object* v___x_52_; 
lean_dec(v_h__2_51_);
v___x_52_ = lean_apply_1(v_h__1_50_, v_x_49_);
return v___x_52_;
}
else
{
lean_object* v_head_53_; lean_object* v_tail_54_; lean_object* v___x_55_; 
lean_dec(v_h__1_50_);
v_head_53_ = lean_ctor_get(v_x_48_, 0);
lean_inc(v_head_53_);
v_tail_54_ = lean_ctor_get(v_x_48_, 1);
lean_inc(v_tail_54_);
lean_dec_ref_known(v_x_48_, 2);
v___x_55_ = lean_apply_3(v_h__2_51_, v_head_53_, v_tail_54_, v_x_49_);
return v___x_55_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Monadic_0__List_mapM_x27_match__1_splitter___redArg(lean_object* v_x_56_, lean_object* v_h__1_57_, lean_object* v_h__2_58_){
_start:
{
if (lean_obj_tag(v_x_56_) == 0)
{
lean_object* v___x_59_; lean_object* v___x_60_; 
lean_dec(v_h__2_58_);
v___x_59_ = lean_box(0);
v___x_60_ = lean_apply_1(v_h__1_57_, v___x_59_);
return v___x_60_;
}
else
{
lean_object* v_head_61_; lean_object* v_tail_62_; lean_object* v___x_63_; 
lean_dec(v_h__1_57_);
v_head_61_ = lean_ctor_get(v_x_56_, 0);
lean_inc(v_head_61_);
v_tail_62_ = lean_ctor_get(v_x_56_, 1);
lean_inc(v_tail_62_);
lean_dec_ref_known(v_x_56_, 2);
v___x_63_ = lean_apply_2(v_h__2_58_, v_head_61_, v_tail_62_);
return v___x_63_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Monadic_0__List_mapM_x27_match__1_splitter(lean_object* v_00_u03b1_64_, lean_object* v_motive_65_, lean_object* v_x_66_, lean_object* v_h__1_67_, lean_object* v_h__2_68_){
_start:
{
if (lean_obj_tag(v_x_66_) == 0)
{
lean_object* v___x_69_; lean_object* v___x_70_; 
lean_dec(v_h__2_68_);
v___x_69_ = lean_box(0);
v___x_70_ = lean_apply_1(v_h__1_67_, v___x_69_);
return v___x_70_;
}
else
{
lean_object* v_head_71_; lean_object* v_tail_72_; lean_object* v___x_73_; 
lean_dec(v_h__1_67_);
v_head_71_ = lean_ctor_get(v_x_66_, 0);
lean_inc(v_head_71_);
v_tail_72_ = lean_ctor_get(v_x_66_, 1);
lean_inc(v_tail_72_);
lean_dec_ref_known(v_x_66_, 2);
v___x_73_ = lean_apply_2(v_h__2_68_, v_head_71_, v_tail_72_);
return v___x_73_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Monadic_0__List_filterMapM_match__1_splitter___redArg(lean_object* v_____do__lift_74_, lean_object* v_h__1_75_, lean_object* v_h__2_76_){
_start:
{
if (lean_obj_tag(v_____do__lift_74_) == 0)
{
lean_object* v___x_77_; lean_object* v___x_78_; 
lean_dec(v_h__2_76_);
v___x_77_ = lean_box(0);
v___x_78_ = lean_apply_1(v_h__1_75_, v___x_77_);
return v___x_78_;
}
else
{
lean_object* v_val_79_; lean_object* v___x_80_; 
lean_dec(v_h__1_75_);
v_val_79_ = lean_ctor_get(v_____do__lift_74_, 0);
lean_inc(v_val_79_);
lean_dec_ref_known(v_____do__lift_74_, 1);
v___x_80_ = lean_apply_1(v_h__2_76_, v_val_79_);
return v___x_80_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Monadic_0__List_filterMapM_match__1_splitter(lean_object* v_00_u03b2_81_, lean_object* v_motive_82_, lean_object* v_____do__lift_83_, lean_object* v_h__1_84_, lean_object* v_h__2_85_){
_start:
{
if (lean_obj_tag(v_____do__lift_83_) == 0)
{
lean_object* v___x_86_; lean_object* v___x_87_; 
lean_dec(v_h__2_85_);
v___x_86_ = lean_box(0);
v___x_87_ = lean_apply_1(v_h__1_84_, v___x_86_);
return v___x_87_;
}
else
{
lean_object* v_val_88_; lean_object* v___x_89_; 
lean_dec(v_h__1_84_);
v_val_88_ = lean_ctor_get(v_____do__lift_83_, 0);
lean_inc(v_val_88_);
lean_dec_ref_known(v_____do__lift_83_, 1);
v___x_89_ = lean_apply_1(v_h__2_85_, v_val_88_);
return v___x_89_;
}
}
}
LEAN_EXPORT lean_object* l_List_zipWithM_x27___redArg___lam__0(lean_object* v_z_90_, lean_object* v_toPure_91_, lean_object* v_zs_92_){
_start:
{
lean_object* v___x_93_; lean_object* v___x_94_; 
v___x_93_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_93_, 0, v_z_90_);
lean_ctor_set(v___x_93_, 1, v_zs_92_);
v___x_94_ = lean_apply_2(v_toPure_91_, lean_box(0), v___x_93_);
return v___x_94_;
}
}
LEAN_EXPORT lean_object* l_List_zipWithM_x27___redArg(lean_object* v_inst_95_, lean_object* v_f_96_, lean_object* v_x_97_, lean_object* v_x_98_){
_start:
{
lean_object* v_toApplicative_99_; lean_object* v_toBind_100_; lean_object* v_toPure_101_; 
v_toApplicative_99_ = lean_ctor_get(v_inst_95_, 0);
v_toBind_100_ = lean_ctor_get(v_inst_95_, 1);
lean_inc(v_toBind_100_);
v_toPure_101_ = lean_ctor_get(v_toApplicative_99_, 1);
lean_inc(v_toPure_101_);
if (lean_obj_tag(v_x_97_) == 0)
{
lean_dec(v_toBind_100_);
lean_dec(v_x_98_);
lean_dec(v_f_96_);
lean_dec_ref(v_inst_95_);
goto v___jp_102_;
}
else
{
if (lean_obj_tag(v_x_98_) == 0)
{
lean_dec_ref_known(v_x_97_, 2);
lean_dec(v_toBind_100_);
lean_dec(v_f_96_);
lean_dec_ref(v_inst_95_);
goto v___jp_102_;
}
else
{
lean_object* v_head_105_; lean_object* v_tail_106_; lean_object* v_head_107_; lean_object* v_tail_108_; lean_object* v___f_109_; lean_object* v___x_110_; lean_object* v___x_111_; 
v_head_105_ = lean_ctor_get(v_x_97_, 0);
lean_inc(v_head_105_);
v_tail_106_ = lean_ctor_get(v_x_97_, 1);
lean_inc(v_tail_106_);
lean_dec_ref_known(v_x_97_, 2);
v_head_107_ = lean_ctor_get(v_x_98_, 0);
lean_inc(v_head_107_);
v_tail_108_ = lean_ctor_get(v_x_98_, 1);
lean_inc(v_tail_108_);
lean_dec_ref_known(v_x_98_, 2);
lean_inc(v_toBind_100_);
lean_inc(v_f_96_);
v___f_109_ = lean_alloc_closure((void*)(l_List_zipWithM_x27___redArg___lam__1), 7, 6);
lean_closure_set(v___f_109_, 0, v_toPure_101_);
lean_closure_set(v___f_109_, 1, v_inst_95_);
lean_closure_set(v___f_109_, 2, v_f_96_);
lean_closure_set(v___f_109_, 3, v_tail_106_);
lean_closure_set(v___f_109_, 4, v_tail_108_);
lean_closure_set(v___f_109_, 5, v_toBind_100_);
v___x_110_ = lean_apply_2(v_f_96_, v_head_105_, v_head_107_);
v___x_111_ = lean_apply_4(v_toBind_100_, lean_box(0), lean_box(0), v___x_110_, v___f_109_);
return v___x_111_;
}
}
v___jp_102_:
{
lean_object* v___x_103_; lean_object* v___x_104_; 
v___x_103_ = lean_box(0);
v___x_104_ = lean_apply_2(v_toPure_101_, lean_box(0), v___x_103_);
return v___x_104_;
}
}
}
LEAN_EXPORT lean_object* l_List_zipWithM_x27___redArg___lam__1(lean_object* v_toPure_112_, lean_object* v_inst_113_, lean_object* v_f_114_, lean_object* v_tail_115_, lean_object* v_tail_116_, lean_object* v_toBind_117_, lean_object* v_z_118_){
_start:
{
lean_object* v___f_119_; lean_object* v___x_120_; lean_object* v___x_121_; 
v___f_119_ = lean_alloc_closure((void*)(l_List_zipWithM_x27___redArg___lam__0), 3, 2);
lean_closure_set(v___f_119_, 0, v_z_118_);
lean_closure_set(v___f_119_, 1, v_toPure_112_);
v___x_120_ = l_List_zipWithM_x27___redArg(v_inst_113_, v_f_114_, v_tail_115_, v_tail_116_);
v___x_121_ = lean_apply_4(v_toBind_117_, lean_box(0), lean_box(0), v___x_120_, v___f_119_);
return v___x_121_;
}
}
LEAN_EXPORT lean_object* l_List_zipWithM_x27(lean_object* v_m_122_, lean_object* v_inst_123_, lean_object* v_00_u03b1_124_, lean_object* v_00_u03b2_125_, lean_object* v_00_u03b3_126_, lean_object* v_f_127_, lean_object* v_x_128_, lean_object* v_x_129_){
_start:
{
lean_object* v___x_130_; 
v___x_130_ = l_List_zipWithM_x27___redArg(v_inst_123_, v_f_127_, v_x_128_, v_x_129_);
return v___x_130_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Monadic_0__List_zipWithM_x27_match__1_splitter___redArg(lean_object* v_x_131_, lean_object* v_x_132_, lean_object* v_h__1_133_, lean_object* v_h__2_134_){
_start:
{
if (lean_obj_tag(v_x_131_) == 0)
{
lean_object* v___x_135_; 
lean_dec(v_h__1_133_);
v___x_135_ = lean_apply_3(v_h__2_134_, v_x_131_, v_x_132_, lean_box(0));
return v___x_135_;
}
else
{
if (lean_obj_tag(v_x_132_) == 0)
{
lean_object* v___x_136_; 
lean_dec(v_h__1_133_);
v___x_136_ = lean_apply_3(v_h__2_134_, v_x_131_, v_x_132_, lean_box(0));
return v___x_136_;
}
else
{
lean_object* v_head_137_; lean_object* v_tail_138_; lean_object* v_head_139_; lean_object* v_tail_140_; lean_object* v___x_141_; 
lean_dec(v_h__2_134_);
v_head_137_ = lean_ctor_get(v_x_131_, 0);
lean_inc(v_head_137_);
v_tail_138_ = lean_ctor_get(v_x_131_, 1);
lean_inc(v_tail_138_);
lean_dec_ref_known(v_x_131_, 2);
v_head_139_ = lean_ctor_get(v_x_132_, 0);
lean_inc(v_head_139_);
v_tail_140_ = lean_ctor_get(v_x_132_, 1);
lean_inc(v_tail_140_);
lean_dec_ref_known(v_x_132_, 2);
v___x_141_ = lean_apply_4(v_h__1_133_, v_head_137_, v_tail_138_, v_head_139_, v_tail_140_);
return v___x_141_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Monadic_0__List_zipWithM_x27_match__1_splitter(lean_object* v_00_u03b1_142_, lean_object* v_00_u03b2_143_, lean_object* v_motive_144_, lean_object* v_x_145_, lean_object* v_x_146_, lean_object* v_h__1_147_, lean_object* v_h__2_148_){
_start:
{
if (lean_obj_tag(v_x_145_) == 0)
{
lean_object* v___x_149_; 
lean_dec(v_h__1_147_);
v___x_149_ = lean_apply_3(v_h__2_148_, v_x_145_, v_x_146_, lean_box(0));
return v___x_149_;
}
else
{
if (lean_obj_tag(v_x_146_) == 0)
{
lean_object* v___x_150_; 
lean_dec(v_h__1_147_);
v___x_150_ = lean_apply_3(v_h__2_148_, v_x_145_, v_x_146_, lean_box(0));
return v___x_150_;
}
else
{
lean_object* v_head_151_; lean_object* v_tail_152_; lean_object* v_head_153_; lean_object* v_tail_154_; lean_object* v___x_155_; 
lean_dec(v_h__2_148_);
v_head_151_ = lean_ctor_get(v_x_145_, 0);
lean_inc(v_head_151_);
v_tail_152_ = lean_ctor_get(v_x_145_, 1);
lean_inc(v_tail_152_);
lean_dec_ref_known(v_x_145_, 2);
v_head_153_ = lean_ctor_get(v_x_146_, 0);
lean_inc(v_head_153_);
v_tail_154_ = lean_ctor_get(v_x_146_, 1);
lean_inc(v_tail_154_);
lean_dec_ref_known(v_x_146_, 2);
v___x_155_ = lean_apply_4(v_h__1_147_, v_head_151_, v_tail_152_, v_head_153_, v_tail_154_);
return v___x_155_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Monadic_0__List_zipWithM_match__1_splitter___redArg(lean_object* v_x_156_, lean_object* v_x_157_, lean_object* v_x_158_, lean_object* v_h__1_159_, lean_object* v_h__2_160_){
_start:
{
if (lean_obj_tag(v_x_156_) == 0)
{
lean_object* v___x_161_; 
lean_dec(v_h__1_159_);
v___x_161_ = lean_apply_4(v_h__2_160_, v_x_156_, v_x_157_, v_x_158_, lean_box(0));
return v___x_161_;
}
else
{
if (lean_obj_tag(v_x_157_) == 0)
{
lean_object* v___x_162_; 
lean_dec(v_h__1_159_);
v___x_162_ = lean_apply_4(v_h__2_160_, v_x_156_, v_x_157_, v_x_158_, lean_box(0));
return v___x_162_;
}
else
{
lean_object* v_head_163_; lean_object* v_tail_164_; lean_object* v_head_165_; lean_object* v_tail_166_; lean_object* v___x_167_; 
lean_dec(v_h__2_160_);
v_head_163_ = lean_ctor_get(v_x_156_, 0);
lean_inc(v_head_163_);
v_tail_164_ = lean_ctor_get(v_x_156_, 1);
lean_inc(v_tail_164_);
lean_dec_ref_known(v_x_156_, 2);
v_head_165_ = lean_ctor_get(v_x_157_, 0);
lean_inc(v_head_165_);
v_tail_166_ = lean_ctor_get(v_x_157_, 1);
lean_inc(v_tail_166_);
lean_dec_ref_known(v_x_157_, 2);
v___x_167_ = lean_apply_5(v_h__1_159_, v_head_163_, v_tail_164_, v_head_165_, v_tail_166_, v_x_158_);
return v___x_167_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Monadic_0__List_zipWithM_match__1_splitter(lean_object* v_00_u03b1_168_, lean_object* v_00_u03b2_169_, lean_object* v_00_u03b3_170_, lean_object* v_motive_171_, lean_object* v_x_172_, lean_object* v_x_173_, lean_object* v_x_174_, lean_object* v_h__1_175_, lean_object* v_h__2_176_){
_start:
{
if (lean_obj_tag(v_x_172_) == 0)
{
lean_object* v___x_177_; 
lean_dec(v_h__1_175_);
v___x_177_ = lean_apply_4(v_h__2_176_, v_x_172_, v_x_173_, v_x_174_, lean_box(0));
return v___x_177_;
}
else
{
if (lean_obj_tag(v_x_173_) == 0)
{
lean_object* v___x_178_; 
lean_dec(v_h__1_175_);
v___x_178_ = lean_apply_4(v_h__2_176_, v_x_172_, v_x_173_, v_x_174_, lean_box(0));
return v___x_178_;
}
else
{
lean_object* v_head_179_; lean_object* v_tail_180_; lean_object* v_head_181_; lean_object* v_tail_182_; lean_object* v___x_183_; 
lean_dec(v_h__2_176_);
v_head_179_ = lean_ctor_get(v_x_172_, 0);
lean_inc(v_head_179_);
v_tail_180_ = lean_ctor_get(v_x_172_, 1);
lean_inc(v_tail_180_);
lean_dec_ref_known(v_x_172_, 2);
v_head_181_ = lean_ctor_get(v_x_173_, 0);
lean_inc(v_head_181_);
v_tail_182_ = lean_ctor_get(v_x_173_, 1);
lean_inc(v_tail_182_);
lean_dec_ref_known(v_x_173_, 2);
v___x_183_ = lean_apply_5(v_h__1_175_, v_head_179_, v_tail_180_, v_head_181_, v_tail_182_, v_x_174_);
return v___x_183_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Monadic_0__List_zipWith_match__1_splitter___redArg(lean_object* v_x_184_, lean_object* v_x_185_, lean_object* v_h__1_186_, lean_object* v_h__2_187_){
_start:
{
if (lean_obj_tag(v_x_184_) == 0)
{
lean_object* v___x_188_; 
lean_dec(v_h__1_186_);
v___x_188_ = lean_apply_3(v_h__2_187_, v_x_184_, v_x_185_, lean_box(0));
return v___x_188_;
}
else
{
if (lean_obj_tag(v_x_185_) == 0)
{
lean_object* v___x_189_; 
lean_dec(v_h__1_186_);
v___x_189_ = lean_apply_3(v_h__2_187_, v_x_184_, v_x_185_, lean_box(0));
return v___x_189_;
}
else
{
lean_object* v_head_190_; lean_object* v_tail_191_; lean_object* v_head_192_; lean_object* v_tail_193_; lean_object* v___x_194_; 
lean_dec(v_h__2_187_);
v_head_190_ = lean_ctor_get(v_x_184_, 0);
lean_inc(v_head_190_);
v_tail_191_ = lean_ctor_get(v_x_184_, 1);
lean_inc(v_tail_191_);
lean_dec_ref_known(v_x_184_, 2);
v_head_192_ = lean_ctor_get(v_x_185_, 0);
lean_inc(v_head_192_);
v_tail_193_ = lean_ctor_get(v_x_185_, 1);
lean_inc(v_tail_193_);
lean_dec_ref_known(v_x_185_, 2);
v___x_194_ = lean_apply_4(v_h__1_186_, v_head_190_, v_tail_191_, v_head_192_, v_tail_193_);
return v___x_194_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Monadic_0__List_zipWith_match__1_splitter(lean_object* v_00_u03b1_195_, lean_object* v_00_u03b2_196_, lean_object* v_motive_197_, lean_object* v_x_198_, lean_object* v_x_199_, lean_object* v_h__1_200_, lean_object* v_h__2_201_){
_start:
{
if (lean_obj_tag(v_x_198_) == 0)
{
lean_object* v___x_202_; 
lean_dec(v_h__1_200_);
v___x_202_ = lean_apply_3(v_h__2_201_, v_x_198_, v_x_199_, lean_box(0));
return v___x_202_;
}
else
{
if (lean_obj_tag(v_x_199_) == 0)
{
lean_object* v___x_203_; 
lean_dec(v_h__1_200_);
v___x_203_ = lean_apply_3(v_h__2_201_, v_x_198_, v_x_199_, lean_box(0));
return v___x_203_;
}
else
{
lean_object* v_head_204_; lean_object* v_tail_205_; lean_object* v_head_206_; lean_object* v_tail_207_; lean_object* v___x_208_; 
lean_dec(v_h__2_201_);
v_head_204_ = lean_ctor_get(v_x_198_, 0);
lean_inc(v_head_204_);
v_tail_205_ = lean_ctor_get(v_x_198_, 1);
lean_inc(v_tail_205_);
lean_dec_ref_known(v_x_198_, 2);
v_head_206_ = lean_ctor_get(v_x_199_, 0);
lean_inc(v_head_206_);
v_tail_207_ = lean_ctor_get(v_x_199_, 1);
lean_inc(v_tail_207_);
lean_dec_ref_known(v_x_199_, 2);
v___x_208_ = lean_apply_4(v_h__1_200_, v_head_204_, v_tail_205_, v_head_206_, v_tail_207_);
return v___x_208_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Monadic_0__List_flatMapM_match__1_splitter___redArg(lean_object* v_x_209_, lean_object* v_x_210_, lean_object* v_h__1_211_, lean_object* v_h__2_212_){
_start:
{
if (lean_obj_tag(v_x_209_) == 0)
{
lean_object* v___x_213_; 
lean_dec(v_h__2_212_);
v___x_213_ = lean_apply_1(v_h__1_211_, v_x_210_);
return v___x_213_;
}
else
{
lean_object* v_head_214_; lean_object* v_tail_215_; lean_object* v___x_216_; 
lean_dec(v_h__1_211_);
v_head_214_ = lean_ctor_get(v_x_209_, 0);
lean_inc(v_head_214_);
v_tail_215_ = lean_ctor_get(v_x_209_, 1);
lean_inc(v_tail_215_);
lean_dec_ref_known(v_x_209_, 2);
v___x_216_ = lean_apply_3(v_h__2_212_, v_head_214_, v_tail_215_, v_x_210_);
return v___x_216_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Monadic_0__List_flatMapM_match__1_splitter(lean_object* v_00_u03b1_217_, lean_object* v_00_u03b2_218_, lean_object* v_motive_219_, lean_object* v_x_220_, lean_object* v_x_221_, lean_object* v_h__1_222_, lean_object* v_h__2_223_){
_start:
{
if (lean_obj_tag(v_x_220_) == 0)
{
lean_object* v___x_224_; 
lean_dec(v_h__2_223_);
v___x_224_ = lean_apply_1(v_h__1_222_, v_x_221_);
return v___x_224_;
}
else
{
lean_object* v_head_225_; lean_object* v_tail_226_; lean_object* v___x_227_; 
lean_dec(v_h__1_222_);
v_head_225_ = lean_ctor_get(v_x_220_, 0);
lean_inc(v_head_225_);
v_tail_226_ = lean_ctor_get(v_x_220_, 1);
lean_inc(v_tail_226_);
lean_dec_ref_known(v_x_220_, 2);
v___x_227_ = lean_apply_3(v_h__2_223_, v_head_225_, v_tail_226_, v_x_221_);
return v___x_227_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Monadic_0__List_forIn_x27_loop_match__5_splitter___redArg(lean_object* v_x_228_, lean_object* v_x_229_, lean_object* v_h__1_230_, lean_object* v_h__2_231_){
_start:
{
if (lean_obj_tag(v_x_228_) == 0)
{
lean_object* v___x_232_; 
lean_dec(v_h__2_231_);
v___x_232_ = lean_apply_2(v_h__1_230_, v_x_229_, lean_box(0));
return v___x_232_;
}
else
{
lean_object* v_head_233_; lean_object* v_tail_234_; lean_object* v___x_235_; 
lean_dec(v_h__1_230_);
v_head_233_ = lean_ctor_get(v_x_228_, 0);
lean_inc(v_head_233_);
v_tail_234_ = lean_ctor_get(v_x_228_, 1);
lean_inc(v_tail_234_);
lean_dec_ref_known(v_x_228_, 2);
v___x_235_ = lean_apply_4(v_h__2_231_, v_head_233_, v_tail_234_, v_x_229_, lean_box(0));
return v___x_235_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Monadic_0__List_forIn_x27_loop_match__5_splitter(lean_object* v_00_u03b1_236_, lean_object* v_00_u03b2_237_, lean_object* v_as_238_, lean_object* v_motive_239_, lean_object* v_x_240_, lean_object* v_x_241_, lean_object* v_x_242_, lean_object* v_h__1_243_, lean_object* v_h__2_244_){
_start:
{
if (lean_obj_tag(v_x_240_) == 0)
{
lean_object* v___x_245_; 
lean_dec(v_h__2_244_);
v___x_245_ = lean_apply_2(v_h__1_243_, v_x_241_, lean_box(0));
return v___x_245_;
}
else
{
lean_object* v_head_246_; lean_object* v_tail_247_; lean_object* v___x_248_; 
lean_dec(v_h__1_243_);
v_head_246_ = lean_ctor_get(v_x_240_, 0);
lean_inc(v_head_246_);
v_tail_247_ = lean_ctor_get(v_x_240_, 1);
lean_inc(v_tail_247_);
lean_dec_ref_known(v_x_240_, 2);
v___x_248_ = lean_apply_4(v_h__2_244_, v_head_246_, v_tail_247_, v_x_241_, lean_box(0));
return v___x_248_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Monadic_0__List_forIn_x27_loop_match__5_splitter___boxed(lean_object* v_00_u03b1_249_, lean_object* v_00_u03b2_250_, lean_object* v_as_251_, lean_object* v_motive_252_, lean_object* v_x_253_, lean_object* v_x_254_, lean_object* v_x_255_, lean_object* v_h__1_256_, lean_object* v_h__2_257_){
_start:
{
lean_object* v_res_258_; 
v_res_258_ = l___private_Init_Data_List_Monadic_0__List_forIn_x27_loop_match__5_splitter(v_00_u03b1_249_, v_00_u03b2_250_, v_as_251_, v_motive_252_, v_x_253_, v_x_254_, v_x_255_, v_h__1_256_, v_h__2_257_);
lean_dec(v_as_251_);
return v_res_258_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Monadic_0__List_mapA_match__1_splitter___redArg(lean_object* v_x_259_, lean_object* v_h__1_260_, lean_object* v_h__2_261_){
_start:
{
if (lean_obj_tag(v_x_259_) == 0)
{
lean_object* v___x_262_; lean_object* v___x_263_; 
lean_dec(v_h__2_261_);
v___x_262_ = lean_box(0);
v___x_263_ = lean_apply_1(v_h__1_260_, v___x_262_);
return v___x_263_;
}
else
{
lean_object* v_head_264_; lean_object* v_tail_265_; lean_object* v___x_266_; 
lean_dec(v_h__1_260_);
v_head_264_ = lean_ctor_get(v_x_259_, 0);
lean_inc(v_head_264_);
v_tail_265_ = lean_ctor_get(v_x_259_, 1);
lean_inc(v_tail_265_);
lean_dec_ref_known(v_x_259_, 2);
v___x_266_ = lean_apply_2(v_h__2_261_, v_head_264_, v_tail_265_);
return v___x_266_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Monadic_0__List_mapA_match__1_splitter(lean_object* v_00_u03b1_267_, lean_object* v_motive_268_, lean_object* v_x_269_, lean_object* v_h__1_270_, lean_object* v_h__2_271_){
_start:
{
if (lean_obj_tag(v_x_269_) == 0)
{
lean_object* v___x_272_; lean_object* v___x_273_; 
lean_dec(v_h__2_271_);
v___x_272_ = lean_box(0);
v___x_273_ = lean_apply_1(v_h__1_270_, v___x_272_);
return v___x_273_;
}
else
{
lean_object* v_head_274_; lean_object* v_tail_275_; lean_object* v___x_276_; 
lean_dec(v_h__1_270_);
v_head_274_ = lean_ctor_get(v_x_269_, 0);
lean_inc(v_head_274_);
v_tail_275_ = lean_ctor_get(v_x_269_, 1);
lean_inc(v_tail_275_);
lean_dec_ref_known(v_x_269_, 2);
v___x_276_ = lean_apply_2(v_h__2_271_, v_head_274_, v_tail_275_);
return v___x_276_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Monadic_0__List_anyM_match__1_splitter___redArg(uint8_t v_____do__lift_277_, lean_object* v_h__1_278_, lean_object* v_h__2_279_){
_start:
{
if (v_____do__lift_277_ == 0)
{
lean_object* v___x_280_; lean_object* v___x_281_; 
lean_dec(v_h__1_278_);
v___x_280_ = lean_box(0);
v___x_281_ = lean_apply_1(v_h__2_279_, v___x_280_);
return v___x_281_;
}
else
{
lean_object* v___x_282_; lean_object* v___x_283_; 
lean_dec(v_h__2_279_);
v___x_282_ = lean_box(0);
v___x_283_ = lean_apply_1(v_h__1_278_, v___x_282_);
return v___x_283_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Monadic_0__List_anyM_match__1_splitter___redArg___boxed(lean_object* v_____do__lift_284_, lean_object* v_h__1_285_, lean_object* v_h__2_286_){
_start:
{
uint8_t v_____do__lift_24__boxed_287_; lean_object* v_res_288_; 
v_____do__lift_24__boxed_287_ = lean_unbox(v_____do__lift_284_);
v_res_288_ = l___private_Init_Data_List_Monadic_0__List_anyM_match__1_splitter___redArg(v_____do__lift_24__boxed_287_, v_h__1_285_, v_h__2_286_);
return v_res_288_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Monadic_0__List_anyM_match__1_splitter(lean_object* v_motive_289_, uint8_t v_____do__lift_290_, lean_object* v_h__1_291_, lean_object* v_h__2_292_){
_start:
{
if (v_____do__lift_290_ == 0)
{
lean_object* v___x_293_; lean_object* v___x_294_; 
lean_dec(v_h__1_291_);
v___x_293_ = lean_box(0);
v___x_294_ = lean_apply_1(v_h__2_292_, v___x_293_);
return v___x_294_;
}
else
{
lean_object* v___x_295_; lean_object* v___x_296_; 
lean_dec(v_h__2_292_);
v___x_295_ = lean_box(0);
v___x_296_ = lean_apply_1(v_h__1_291_, v___x_295_);
return v___x_296_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Monadic_0__List_anyM_match__1_splitter___boxed(lean_object* v_motive_297_, lean_object* v_____do__lift_298_, lean_object* v_h__1_299_, lean_object* v_h__2_300_){
_start:
{
uint8_t v_____do__lift_35__boxed_301_; lean_object* v_res_302_; 
v_____do__lift_35__boxed_301_ = lean_unbox(v_____do__lift_298_);
v_res_302_ = l___private_Init_Data_List_Monadic_0__List_anyM_match__1_splitter(v_motive_297_, v_____do__lift_35__boxed_301_, v_h__1_299_, v_h__2_300_);
return v_res_302_;
}
}
lean_object* runtime_initialize_Init_Data_List_Attach(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_Control(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_Bootstrap(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Bool(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_List_Monadic(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_List_Attach(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Control(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_Bootstrap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Bool(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_List_Monadic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_List_Attach(uint8_t builtin);
lean_object* initialize_Init_Data_List_Control(uint8_t builtin);
lean_object* initialize_Init_Data_Array_Bootstrap(uint8_t builtin);
lean_object* initialize_Init_Data_Bool(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_List_Monadic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_List_Attach(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_Control(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Array_Bootstrap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Bool(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Monadic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_List_Monadic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_List_Monadic(builtin);
}
#ifdef __cplusplus
}
#endif
