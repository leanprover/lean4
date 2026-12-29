// Lean compiler output
// Module: Init.Data.Float.Model.Unpacked.Operations.MinMax
// Imports: public import Init.Data.Float.Model.Unpacked.Operations.Compare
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
uint8_t l_Float_Model_UnpackedFloat_le(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Float_Model_UnpackedFloat_minimum(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Float_Model_UnpackedFloat_minimumNumber(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Float_Model_UnpackedFloat_maximum(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Float_Model_UnpackedFloat_maximumNumber(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Float_Model_UnpackedFloat_minimum(lean_object* v_x_1_, lean_object* v_x_2_){
_start:
{
lean_object* v_a_4_; lean_object* v_b_5_; 
switch(lean_obj_tag(v_x_1_))
{
case 0:
{
switch(lean_obj_tag(v_x_2_))
{
case 1:
{
lean_dec_ref_known(v_x_1_, 0);
return v_x_2_;
}
case 3:
{
uint8_t v_sign_7_; lean_object* v_mantissa_8_; lean_object* v_exponent_9_; lean_object* v___x_11_; uint8_t v_isShared_12_; uint8_t v_isSharedCheck_16_; 
v_sign_7_ = lean_ctor_get_uint8(v_x_2_, sizeof(void*)*2);
v_mantissa_8_ = lean_ctor_get(v_x_2_, 0);
v_exponent_9_ = lean_ctor_get(v_x_2_, 1);
v_isSharedCheck_16_ = !lean_is_exclusive(v_x_2_);
if (v_isSharedCheck_16_ == 0)
{
v___x_11_ = v_x_2_;
v_isShared_12_ = v_isSharedCheck_16_;
goto v_resetjp_10_;
}
else
{
lean_inc(v_exponent_9_);
lean_inc(v_mantissa_8_);
lean_dec(v_x_2_);
v___x_11_ = lean_box(0);
v_isShared_12_ = v_isSharedCheck_16_;
goto v_resetjp_10_;
}
v_resetjp_10_:
{
lean_object* v___x_14_; 
if (v_isShared_12_ == 0)
{
v___x_14_ = v___x_11_;
goto v_reusejp_13_;
}
else
{
lean_object* v_reuseFailAlloc_15_; 
v_reuseFailAlloc_15_ = lean_alloc_ctor(3, 2, 1);
lean_ctor_set(v_reuseFailAlloc_15_, 0, v_mantissa_8_);
lean_ctor_set(v_reuseFailAlloc_15_, 1, v_exponent_9_);
lean_ctor_set_uint8(v_reuseFailAlloc_15_, sizeof(void*)*2, v_sign_7_);
v___x_14_ = v_reuseFailAlloc_15_;
goto v_reusejp_13_;
}
v_reusejp_13_:
{
v_a_4_ = v_x_1_;
v_b_5_ = v___x_14_;
goto v___jp_3_;
}
}
}
default: 
{
v_a_4_ = v_x_1_;
v_b_5_ = v_x_2_;
goto v___jp_3_;
}
}
}
case 1:
{
lean_dec(v_x_2_);
return v_x_1_;
}
case 2:
{
switch(lean_obj_tag(v_x_2_))
{
case 0:
{
v_a_4_ = v_x_1_;
v_b_5_ = v_x_2_;
goto v___jp_3_;
}
case 1:
{
lean_dec_ref_known(v_x_1_, 0);
return v_x_2_;
}
case 2:
{
uint8_t v_sign_17_; 
v_sign_17_ = lean_ctor_get_uint8(v_x_1_, 0);
if (v_sign_17_ == 0)
{
lean_dec_ref_known(v_x_2_, 0);
return v_x_1_;
}
else
{
lean_dec_ref_known(v_x_1_, 0);
return v_x_2_;
}
}
case 3:
{
uint8_t v_sign_18_; lean_object* v_mantissa_19_; lean_object* v_exponent_20_; lean_object* v___x_22_; uint8_t v_isShared_23_; uint8_t v_isSharedCheck_27_; 
v_sign_18_ = lean_ctor_get_uint8(v_x_2_, sizeof(void*)*2);
v_mantissa_19_ = lean_ctor_get(v_x_2_, 0);
v_exponent_20_ = lean_ctor_get(v_x_2_, 1);
v_isSharedCheck_27_ = !lean_is_exclusive(v_x_2_);
if (v_isSharedCheck_27_ == 0)
{
v___x_22_ = v_x_2_;
v_isShared_23_ = v_isSharedCheck_27_;
goto v_resetjp_21_;
}
else
{
lean_inc(v_exponent_20_);
lean_inc(v_mantissa_19_);
lean_dec(v_x_2_);
v___x_22_ = lean_box(0);
v_isShared_23_ = v_isSharedCheck_27_;
goto v_resetjp_21_;
}
v_resetjp_21_:
{
lean_object* v___x_25_; 
if (v_isShared_23_ == 0)
{
v___x_25_ = v___x_22_;
goto v_reusejp_24_;
}
else
{
lean_object* v_reuseFailAlloc_26_; 
v_reuseFailAlloc_26_ = lean_alloc_ctor(3, 2, 1);
lean_ctor_set(v_reuseFailAlloc_26_, 0, v_mantissa_19_);
lean_ctor_set(v_reuseFailAlloc_26_, 1, v_exponent_20_);
lean_ctor_set_uint8(v_reuseFailAlloc_26_, sizeof(void*)*2, v_sign_18_);
v___x_25_ = v_reuseFailAlloc_26_;
goto v_reusejp_24_;
}
v_reusejp_24_:
{
v_a_4_ = v_x_1_;
v_b_5_ = v___x_25_;
goto v___jp_3_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
case 3:
{
switch(lean_obj_tag(v_x_2_))
{
case 1:
{
lean_dec_ref_known(v_x_1_, 2);
return v_x_2_;
}
case 3:
{
uint8_t v_sign_28_; lean_object* v_mantissa_29_; lean_object* v_exponent_30_; lean_object* v___x_32_; uint8_t v_isShared_33_; uint8_t v_isSharedCheck_47_; 
v_sign_28_ = lean_ctor_get_uint8(v_x_1_, sizeof(void*)*2);
v_mantissa_29_ = lean_ctor_get(v_x_1_, 0);
v_exponent_30_ = lean_ctor_get(v_x_1_, 1);
v_isSharedCheck_47_ = !lean_is_exclusive(v_x_1_);
if (v_isSharedCheck_47_ == 0)
{
v___x_32_ = v_x_1_;
v_isShared_33_ = v_isSharedCheck_47_;
goto v_resetjp_31_;
}
else
{
lean_inc(v_exponent_30_);
lean_inc(v_mantissa_29_);
lean_dec(v_x_1_);
v___x_32_ = lean_box(0);
v_isShared_33_ = v_isSharedCheck_47_;
goto v_resetjp_31_;
}
v_resetjp_31_:
{
uint8_t v_sign_34_; lean_object* v_mantissa_35_; lean_object* v_exponent_36_; lean_object* v___x_38_; uint8_t v_isShared_39_; uint8_t v_isSharedCheck_46_; 
v_sign_34_ = lean_ctor_get_uint8(v_x_2_, sizeof(void*)*2);
v_mantissa_35_ = lean_ctor_get(v_x_2_, 0);
v_exponent_36_ = lean_ctor_get(v_x_2_, 1);
v_isSharedCheck_46_ = !lean_is_exclusive(v_x_2_);
if (v_isSharedCheck_46_ == 0)
{
v___x_38_ = v_x_2_;
v_isShared_39_ = v_isSharedCheck_46_;
goto v_resetjp_37_;
}
else
{
lean_inc(v_exponent_36_);
lean_inc(v_mantissa_35_);
lean_dec(v_x_2_);
v___x_38_ = lean_box(0);
v_isShared_39_ = v_isSharedCheck_46_;
goto v_resetjp_37_;
}
v_resetjp_37_:
{
lean_object* v___x_41_; 
if (v_isShared_39_ == 0)
{
lean_ctor_set(v___x_38_, 1, v_exponent_30_);
lean_ctor_set(v___x_38_, 0, v_mantissa_29_);
v___x_41_ = v___x_38_;
goto v_reusejp_40_;
}
else
{
lean_object* v_reuseFailAlloc_45_; 
v_reuseFailAlloc_45_ = lean_alloc_ctor(3, 2, 1);
lean_ctor_set(v_reuseFailAlloc_45_, 0, v_mantissa_29_);
lean_ctor_set(v_reuseFailAlloc_45_, 1, v_exponent_30_);
v___x_41_ = v_reuseFailAlloc_45_;
goto v_reusejp_40_;
}
v_reusejp_40_:
{
lean_object* v___x_43_; 
lean_ctor_set_uint8(v___x_41_, sizeof(void*)*2, v_sign_28_);
if (v_isShared_33_ == 0)
{
lean_ctor_set(v___x_32_, 1, v_exponent_36_);
lean_ctor_set(v___x_32_, 0, v_mantissa_35_);
v___x_43_ = v___x_32_;
goto v_reusejp_42_;
}
else
{
lean_object* v_reuseFailAlloc_44_; 
v_reuseFailAlloc_44_ = lean_alloc_ctor(3, 2, 1);
lean_ctor_set(v_reuseFailAlloc_44_, 0, v_mantissa_35_);
lean_ctor_set(v_reuseFailAlloc_44_, 1, v_exponent_36_);
v___x_43_ = v_reuseFailAlloc_44_;
goto v_reusejp_42_;
}
v_reusejp_42_:
{
lean_ctor_set_uint8(v___x_43_, sizeof(void*)*2, v_sign_34_);
v_a_4_ = v___x_41_;
v_b_5_ = v___x_43_;
goto v___jp_3_;
}
}
}
}
}
default: 
{
uint8_t v_sign_48_; lean_object* v_mantissa_49_; lean_object* v_exponent_50_; lean_object* v___x_52_; uint8_t v_isShared_53_; uint8_t v_isSharedCheck_57_; 
v_sign_48_ = lean_ctor_get_uint8(v_x_1_, sizeof(void*)*2);
v_mantissa_49_ = lean_ctor_get(v_x_1_, 0);
v_exponent_50_ = lean_ctor_get(v_x_1_, 1);
v_isSharedCheck_57_ = !lean_is_exclusive(v_x_1_);
if (v_isSharedCheck_57_ == 0)
{
v___x_52_ = v_x_1_;
v_isShared_53_ = v_isSharedCheck_57_;
goto v_resetjp_51_;
}
else
{
lean_inc(v_exponent_50_);
lean_inc(v_mantissa_49_);
lean_dec(v_x_1_);
v___x_52_ = lean_box(0);
v_isShared_53_ = v_isSharedCheck_57_;
goto v_resetjp_51_;
}
v_resetjp_51_:
{
lean_object* v___x_55_; 
if (v_isShared_53_ == 0)
{
v___x_55_ = v___x_52_;
goto v_reusejp_54_;
}
else
{
lean_object* v_reuseFailAlloc_56_; 
v_reuseFailAlloc_56_ = lean_alloc_ctor(3, 2, 1);
lean_ctor_set(v_reuseFailAlloc_56_, 0, v_mantissa_49_);
lean_ctor_set(v_reuseFailAlloc_56_, 1, v_exponent_50_);
lean_ctor_set_uint8(v_reuseFailAlloc_56_, sizeof(void*)*2, v_sign_48_);
v___x_55_ = v_reuseFailAlloc_56_;
goto v_reusejp_54_;
}
v_reusejp_54_:
{
v_a_4_ = v___x_55_;
v_b_5_ = v_x_2_;
goto v___jp_3_;
}
}
}
}
}
default: LEAN_UNREACHABLE();
}
v___jp_3_:
{
uint8_t v___x_6_; 
v___x_6_ = l_Float_Model_UnpackedFloat_le(v_a_4_, v_b_5_);
if (v___x_6_ == 0)
{
lean_dec(v_a_4_);
return v_b_5_;
}
else
{
lean_dec(v_b_5_);
return v_a_4_;
}
}
}
}
LEAN_EXPORT lean_object* l_Float_Model_UnpackedFloat_minimumNumber(lean_object* v_x_58_, lean_object* v_x_59_){
_start:
{
lean_object* v_a_61_; lean_object* v_b_62_; 
switch(lean_obj_tag(v_x_58_))
{
case 0:
{
switch(lean_obj_tag(v_x_59_))
{
case 1:
{
return v_x_58_;
}
case 3:
{
uint8_t v_sign_64_; lean_object* v_mantissa_65_; lean_object* v_exponent_66_; lean_object* v___x_68_; uint8_t v_isShared_69_; uint8_t v_isSharedCheck_73_; 
v_sign_64_ = lean_ctor_get_uint8(v_x_59_, sizeof(void*)*2);
v_mantissa_65_ = lean_ctor_get(v_x_59_, 0);
v_exponent_66_ = lean_ctor_get(v_x_59_, 1);
v_isSharedCheck_73_ = !lean_is_exclusive(v_x_59_);
if (v_isSharedCheck_73_ == 0)
{
v___x_68_ = v_x_59_;
v_isShared_69_ = v_isSharedCheck_73_;
goto v_resetjp_67_;
}
else
{
lean_inc(v_exponent_66_);
lean_inc(v_mantissa_65_);
lean_dec(v_x_59_);
v___x_68_ = lean_box(0);
v_isShared_69_ = v_isSharedCheck_73_;
goto v_resetjp_67_;
}
v_resetjp_67_:
{
lean_object* v___x_71_; 
if (v_isShared_69_ == 0)
{
v___x_71_ = v___x_68_;
goto v_reusejp_70_;
}
else
{
lean_object* v_reuseFailAlloc_72_; 
v_reuseFailAlloc_72_ = lean_alloc_ctor(3, 2, 1);
lean_ctor_set(v_reuseFailAlloc_72_, 0, v_mantissa_65_);
lean_ctor_set(v_reuseFailAlloc_72_, 1, v_exponent_66_);
lean_ctor_set_uint8(v_reuseFailAlloc_72_, sizeof(void*)*2, v_sign_64_);
v___x_71_ = v_reuseFailAlloc_72_;
goto v_reusejp_70_;
}
v_reusejp_70_:
{
v_a_61_ = v_x_58_;
v_b_62_ = v___x_71_;
goto v___jp_60_;
}
}
}
default: 
{
v_a_61_ = v_x_58_;
v_b_62_ = v_x_59_;
goto v___jp_60_;
}
}
}
case 1:
{
return v_x_59_;
}
case 2:
{
switch(lean_obj_tag(v_x_59_))
{
case 0:
{
v_a_61_ = v_x_58_;
v_b_62_ = v_x_59_;
goto v___jp_60_;
}
case 1:
{
return v_x_58_;
}
case 2:
{
uint8_t v_sign_74_; 
v_sign_74_ = lean_ctor_get_uint8(v_x_58_, 0);
if (v_sign_74_ == 0)
{
lean_dec_ref_known(v_x_59_, 0);
return v_x_58_;
}
else
{
lean_dec_ref_known(v_x_58_, 0);
return v_x_59_;
}
}
case 3:
{
uint8_t v_sign_75_; lean_object* v_mantissa_76_; lean_object* v_exponent_77_; lean_object* v___x_79_; uint8_t v_isShared_80_; uint8_t v_isSharedCheck_84_; 
v_sign_75_ = lean_ctor_get_uint8(v_x_59_, sizeof(void*)*2);
v_mantissa_76_ = lean_ctor_get(v_x_59_, 0);
v_exponent_77_ = lean_ctor_get(v_x_59_, 1);
v_isSharedCheck_84_ = !lean_is_exclusive(v_x_59_);
if (v_isSharedCheck_84_ == 0)
{
v___x_79_ = v_x_59_;
v_isShared_80_ = v_isSharedCheck_84_;
goto v_resetjp_78_;
}
else
{
lean_inc(v_exponent_77_);
lean_inc(v_mantissa_76_);
lean_dec(v_x_59_);
v___x_79_ = lean_box(0);
v_isShared_80_ = v_isSharedCheck_84_;
goto v_resetjp_78_;
}
v_resetjp_78_:
{
lean_object* v___x_82_; 
if (v_isShared_80_ == 0)
{
v___x_82_ = v___x_79_;
goto v_reusejp_81_;
}
else
{
lean_object* v_reuseFailAlloc_83_; 
v_reuseFailAlloc_83_ = lean_alloc_ctor(3, 2, 1);
lean_ctor_set(v_reuseFailAlloc_83_, 0, v_mantissa_76_);
lean_ctor_set(v_reuseFailAlloc_83_, 1, v_exponent_77_);
lean_ctor_set_uint8(v_reuseFailAlloc_83_, sizeof(void*)*2, v_sign_75_);
v___x_82_ = v_reuseFailAlloc_83_;
goto v_reusejp_81_;
}
v_reusejp_81_:
{
v_a_61_ = v_x_58_;
v_b_62_ = v___x_82_;
goto v___jp_60_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
case 3:
{
switch(lean_obj_tag(v_x_59_))
{
case 1:
{
uint8_t v_sign_85_; lean_object* v_mantissa_86_; lean_object* v_exponent_87_; lean_object* v___x_89_; uint8_t v_isShared_90_; uint8_t v_isSharedCheck_94_; 
v_sign_85_ = lean_ctor_get_uint8(v_x_58_, sizeof(void*)*2);
v_mantissa_86_ = lean_ctor_get(v_x_58_, 0);
v_exponent_87_ = lean_ctor_get(v_x_58_, 1);
v_isSharedCheck_94_ = !lean_is_exclusive(v_x_58_);
if (v_isSharedCheck_94_ == 0)
{
v___x_89_ = v_x_58_;
v_isShared_90_ = v_isSharedCheck_94_;
goto v_resetjp_88_;
}
else
{
lean_inc(v_exponent_87_);
lean_inc(v_mantissa_86_);
lean_dec(v_x_58_);
v___x_89_ = lean_box(0);
v_isShared_90_ = v_isSharedCheck_94_;
goto v_resetjp_88_;
}
v_resetjp_88_:
{
lean_object* v___x_92_; 
if (v_isShared_90_ == 0)
{
v___x_92_ = v___x_89_;
goto v_reusejp_91_;
}
else
{
lean_object* v_reuseFailAlloc_93_; 
v_reuseFailAlloc_93_ = lean_alloc_ctor(3, 2, 1);
lean_ctor_set(v_reuseFailAlloc_93_, 0, v_mantissa_86_);
lean_ctor_set(v_reuseFailAlloc_93_, 1, v_exponent_87_);
lean_ctor_set_uint8(v_reuseFailAlloc_93_, sizeof(void*)*2, v_sign_85_);
v___x_92_ = v_reuseFailAlloc_93_;
goto v_reusejp_91_;
}
v_reusejp_91_:
{
return v___x_92_;
}
}
}
case 3:
{
uint8_t v_sign_95_; lean_object* v_mantissa_96_; lean_object* v_exponent_97_; lean_object* v___x_99_; uint8_t v_isShared_100_; uint8_t v_isSharedCheck_114_; 
v_sign_95_ = lean_ctor_get_uint8(v_x_58_, sizeof(void*)*2);
v_mantissa_96_ = lean_ctor_get(v_x_58_, 0);
v_exponent_97_ = lean_ctor_get(v_x_58_, 1);
v_isSharedCheck_114_ = !lean_is_exclusive(v_x_58_);
if (v_isSharedCheck_114_ == 0)
{
v___x_99_ = v_x_58_;
v_isShared_100_ = v_isSharedCheck_114_;
goto v_resetjp_98_;
}
else
{
lean_inc(v_exponent_97_);
lean_inc(v_mantissa_96_);
lean_dec(v_x_58_);
v___x_99_ = lean_box(0);
v_isShared_100_ = v_isSharedCheck_114_;
goto v_resetjp_98_;
}
v_resetjp_98_:
{
uint8_t v_sign_101_; lean_object* v_mantissa_102_; lean_object* v_exponent_103_; lean_object* v___x_105_; uint8_t v_isShared_106_; uint8_t v_isSharedCheck_113_; 
v_sign_101_ = lean_ctor_get_uint8(v_x_59_, sizeof(void*)*2);
v_mantissa_102_ = lean_ctor_get(v_x_59_, 0);
v_exponent_103_ = lean_ctor_get(v_x_59_, 1);
v_isSharedCheck_113_ = !lean_is_exclusive(v_x_59_);
if (v_isSharedCheck_113_ == 0)
{
v___x_105_ = v_x_59_;
v_isShared_106_ = v_isSharedCheck_113_;
goto v_resetjp_104_;
}
else
{
lean_inc(v_exponent_103_);
lean_inc(v_mantissa_102_);
lean_dec(v_x_59_);
v___x_105_ = lean_box(0);
v_isShared_106_ = v_isSharedCheck_113_;
goto v_resetjp_104_;
}
v_resetjp_104_:
{
lean_object* v___x_108_; 
if (v_isShared_106_ == 0)
{
lean_ctor_set(v___x_105_, 1, v_exponent_97_);
lean_ctor_set(v___x_105_, 0, v_mantissa_96_);
v___x_108_ = v___x_105_;
goto v_reusejp_107_;
}
else
{
lean_object* v_reuseFailAlloc_112_; 
v_reuseFailAlloc_112_ = lean_alloc_ctor(3, 2, 1);
lean_ctor_set(v_reuseFailAlloc_112_, 0, v_mantissa_96_);
lean_ctor_set(v_reuseFailAlloc_112_, 1, v_exponent_97_);
v___x_108_ = v_reuseFailAlloc_112_;
goto v_reusejp_107_;
}
v_reusejp_107_:
{
lean_object* v___x_110_; 
lean_ctor_set_uint8(v___x_108_, sizeof(void*)*2, v_sign_95_);
if (v_isShared_100_ == 0)
{
lean_ctor_set(v___x_99_, 1, v_exponent_103_);
lean_ctor_set(v___x_99_, 0, v_mantissa_102_);
v___x_110_ = v___x_99_;
goto v_reusejp_109_;
}
else
{
lean_object* v_reuseFailAlloc_111_; 
v_reuseFailAlloc_111_ = lean_alloc_ctor(3, 2, 1);
lean_ctor_set(v_reuseFailAlloc_111_, 0, v_mantissa_102_);
lean_ctor_set(v_reuseFailAlloc_111_, 1, v_exponent_103_);
v___x_110_ = v_reuseFailAlloc_111_;
goto v_reusejp_109_;
}
v_reusejp_109_:
{
lean_ctor_set_uint8(v___x_110_, sizeof(void*)*2, v_sign_101_);
v_a_61_ = v___x_108_;
v_b_62_ = v___x_110_;
goto v___jp_60_;
}
}
}
}
}
default: 
{
uint8_t v_sign_115_; lean_object* v_mantissa_116_; lean_object* v_exponent_117_; lean_object* v___x_119_; uint8_t v_isShared_120_; uint8_t v_isSharedCheck_124_; 
v_sign_115_ = lean_ctor_get_uint8(v_x_58_, sizeof(void*)*2);
v_mantissa_116_ = lean_ctor_get(v_x_58_, 0);
v_exponent_117_ = lean_ctor_get(v_x_58_, 1);
v_isSharedCheck_124_ = !lean_is_exclusive(v_x_58_);
if (v_isSharedCheck_124_ == 0)
{
v___x_119_ = v_x_58_;
v_isShared_120_ = v_isSharedCheck_124_;
goto v_resetjp_118_;
}
else
{
lean_inc(v_exponent_117_);
lean_inc(v_mantissa_116_);
lean_dec(v_x_58_);
v___x_119_ = lean_box(0);
v_isShared_120_ = v_isSharedCheck_124_;
goto v_resetjp_118_;
}
v_resetjp_118_:
{
lean_object* v___x_122_; 
if (v_isShared_120_ == 0)
{
v___x_122_ = v___x_119_;
goto v_reusejp_121_;
}
else
{
lean_object* v_reuseFailAlloc_123_; 
v_reuseFailAlloc_123_ = lean_alloc_ctor(3, 2, 1);
lean_ctor_set(v_reuseFailAlloc_123_, 0, v_mantissa_116_);
lean_ctor_set(v_reuseFailAlloc_123_, 1, v_exponent_117_);
lean_ctor_set_uint8(v_reuseFailAlloc_123_, sizeof(void*)*2, v_sign_115_);
v___x_122_ = v_reuseFailAlloc_123_;
goto v_reusejp_121_;
}
v_reusejp_121_:
{
v_a_61_ = v___x_122_;
v_b_62_ = v_x_59_;
goto v___jp_60_;
}
}
}
}
}
default: LEAN_UNREACHABLE();
}
v___jp_60_:
{
uint8_t v___x_63_; 
v___x_63_ = l_Float_Model_UnpackedFloat_le(v_a_61_, v_b_62_);
if (v___x_63_ == 0)
{
lean_dec(v_a_61_);
return v_b_62_;
}
else
{
lean_dec(v_b_62_);
return v_a_61_;
}
}
}
}
LEAN_EXPORT lean_object* l_Float_Model_UnpackedFloat_maximum(lean_object* v_x_125_, lean_object* v_x_126_){
_start:
{
lean_object* v_a_128_; lean_object* v_b_129_; 
switch(lean_obj_tag(v_x_125_))
{
case 0:
{
switch(lean_obj_tag(v_x_126_))
{
case 1:
{
lean_dec_ref_known(v_x_125_, 0);
return v_x_126_;
}
case 3:
{
uint8_t v_sign_131_; lean_object* v_mantissa_132_; lean_object* v_exponent_133_; lean_object* v___x_135_; uint8_t v_isShared_136_; uint8_t v_isSharedCheck_140_; 
v_sign_131_ = lean_ctor_get_uint8(v_x_126_, sizeof(void*)*2);
v_mantissa_132_ = lean_ctor_get(v_x_126_, 0);
v_exponent_133_ = lean_ctor_get(v_x_126_, 1);
v_isSharedCheck_140_ = !lean_is_exclusive(v_x_126_);
if (v_isSharedCheck_140_ == 0)
{
v___x_135_ = v_x_126_;
v_isShared_136_ = v_isSharedCheck_140_;
goto v_resetjp_134_;
}
else
{
lean_inc(v_exponent_133_);
lean_inc(v_mantissa_132_);
lean_dec(v_x_126_);
v___x_135_ = lean_box(0);
v_isShared_136_ = v_isSharedCheck_140_;
goto v_resetjp_134_;
}
v_resetjp_134_:
{
lean_object* v___x_138_; 
if (v_isShared_136_ == 0)
{
v___x_138_ = v___x_135_;
goto v_reusejp_137_;
}
else
{
lean_object* v_reuseFailAlloc_139_; 
v_reuseFailAlloc_139_ = lean_alloc_ctor(3, 2, 1);
lean_ctor_set(v_reuseFailAlloc_139_, 0, v_mantissa_132_);
lean_ctor_set(v_reuseFailAlloc_139_, 1, v_exponent_133_);
lean_ctor_set_uint8(v_reuseFailAlloc_139_, sizeof(void*)*2, v_sign_131_);
v___x_138_ = v_reuseFailAlloc_139_;
goto v_reusejp_137_;
}
v_reusejp_137_:
{
v_a_128_ = v_x_125_;
v_b_129_ = v___x_138_;
goto v___jp_127_;
}
}
}
default: 
{
v_a_128_ = v_x_125_;
v_b_129_ = v_x_126_;
goto v___jp_127_;
}
}
}
case 1:
{
lean_dec(v_x_126_);
return v_x_125_;
}
case 2:
{
switch(lean_obj_tag(v_x_126_))
{
case 0:
{
v_a_128_ = v_x_125_;
v_b_129_ = v_x_126_;
goto v___jp_127_;
}
case 1:
{
lean_dec_ref_known(v_x_125_, 0);
return v_x_126_;
}
case 2:
{
uint8_t v_sign_141_; 
v_sign_141_ = lean_ctor_get_uint8(v_x_125_, 0);
if (v_sign_141_ == 0)
{
lean_dec_ref_known(v_x_125_, 0);
return v_x_126_;
}
else
{
lean_dec_ref_known(v_x_126_, 0);
return v_x_125_;
}
}
case 3:
{
uint8_t v_sign_142_; lean_object* v_mantissa_143_; lean_object* v_exponent_144_; lean_object* v___x_146_; uint8_t v_isShared_147_; uint8_t v_isSharedCheck_151_; 
v_sign_142_ = lean_ctor_get_uint8(v_x_126_, sizeof(void*)*2);
v_mantissa_143_ = lean_ctor_get(v_x_126_, 0);
v_exponent_144_ = lean_ctor_get(v_x_126_, 1);
v_isSharedCheck_151_ = !lean_is_exclusive(v_x_126_);
if (v_isSharedCheck_151_ == 0)
{
v___x_146_ = v_x_126_;
v_isShared_147_ = v_isSharedCheck_151_;
goto v_resetjp_145_;
}
else
{
lean_inc(v_exponent_144_);
lean_inc(v_mantissa_143_);
lean_dec(v_x_126_);
v___x_146_ = lean_box(0);
v_isShared_147_ = v_isSharedCheck_151_;
goto v_resetjp_145_;
}
v_resetjp_145_:
{
lean_object* v___x_149_; 
if (v_isShared_147_ == 0)
{
v___x_149_ = v___x_146_;
goto v_reusejp_148_;
}
else
{
lean_object* v_reuseFailAlloc_150_; 
v_reuseFailAlloc_150_ = lean_alloc_ctor(3, 2, 1);
lean_ctor_set(v_reuseFailAlloc_150_, 0, v_mantissa_143_);
lean_ctor_set(v_reuseFailAlloc_150_, 1, v_exponent_144_);
lean_ctor_set_uint8(v_reuseFailAlloc_150_, sizeof(void*)*2, v_sign_142_);
v___x_149_ = v_reuseFailAlloc_150_;
goto v_reusejp_148_;
}
v_reusejp_148_:
{
v_a_128_ = v_x_125_;
v_b_129_ = v___x_149_;
goto v___jp_127_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
case 3:
{
switch(lean_obj_tag(v_x_126_))
{
case 1:
{
lean_dec_ref_known(v_x_125_, 2);
return v_x_126_;
}
case 3:
{
uint8_t v_sign_152_; lean_object* v_mantissa_153_; lean_object* v_exponent_154_; lean_object* v___x_156_; uint8_t v_isShared_157_; uint8_t v_isSharedCheck_171_; 
v_sign_152_ = lean_ctor_get_uint8(v_x_125_, sizeof(void*)*2);
v_mantissa_153_ = lean_ctor_get(v_x_125_, 0);
v_exponent_154_ = lean_ctor_get(v_x_125_, 1);
v_isSharedCheck_171_ = !lean_is_exclusive(v_x_125_);
if (v_isSharedCheck_171_ == 0)
{
v___x_156_ = v_x_125_;
v_isShared_157_ = v_isSharedCheck_171_;
goto v_resetjp_155_;
}
else
{
lean_inc(v_exponent_154_);
lean_inc(v_mantissa_153_);
lean_dec(v_x_125_);
v___x_156_ = lean_box(0);
v_isShared_157_ = v_isSharedCheck_171_;
goto v_resetjp_155_;
}
v_resetjp_155_:
{
uint8_t v_sign_158_; lean_object* v_mantissa_159_; lean_object* v_exponent_160_; lean_object* v___x_162_; uint8_t v_isShared_163_; uint8_t v_isSharedCheck_170_; 
v_sign_158_ = lean_ctor_get_uint8(v_x_126_, sizeof(void*)*2);
v_mantissa_159_ = lean_ctor_get(v_x_126_, 0);
v_exponent_160_ = lean_ctor_get(v_x_126_, 1);
v_isSharedCheck_170_ = !lean_is_exclusive(v_x_126_);
if (v_isSharedCheck_170_ == 0)
{
v___x_162_ = v_x_126_;
v_isShared_163_ = v_isSharedCheck_170_;
goto v_resetjp_161_;
}
else
{
lean_inc(v_exponent_160_);
lean_inc(v_mantissa_159_);
lean_dec(v_x_126_);
v___x_162_ = lean_box(0);
v_isShared_163_ = v_isSharedCheck_170_;
goto v_resetjp_161_;
}
v_resetjp_161_:
{
lean_object* v___x_165_; 
if (v_isShared_163_ == 0)
{
lean_ctor_set(v___x_162_, 1, v_exponent_154_);
lean_ctor_set(v___x_162_, 0, v_mantissa_153_);
v___x_165_ = v___x_162_;
goto v_reusejp_164_;
}
else
{
lean_object* v_reuseFailAlloc_169_; 
v_reuseFailAlloc_169_ = lean_alloc_ctor(3, 2, 1);
lean_ctor_set(v_reuseFailAlloc_169_, 0, v_mantissa_153_);
lean_ctor_set(v_reuseFailAlloc_169_, 1, v_exponent_154_);
v___x_165_ = v_reuseFailAlloc_169_;
goto v_reusejp_164_;
}
v_reusejp_164_:
{
lean_object* v___x_167_; 
lean_ctor_set_uint8(v___x_165_, sizeof(void*)*2, v_sign_152_);
if (v_isShared_157_ == 0)
{
lean_ctor_set(v___x_156_, 1, v_exponent_160_);
lean_ctor_set(v___x_156_, 0, v_mantissa_159_);
v___x_167_ = v___x_156_;
goto v_reusejp_166_;
}
else
{
lean_object* v_reuseFailAlloc_168_; 
v_reuseFailAlloc_168_ = lean_alloc_ctor(3, 2, 1);
lean_ctor_set(v_reuseFailAlloc_168_, 0, v_mantissa_159_);
lean_ctor_set(v_reuseFailAlloc_168_, 1, v_exponent_160_);
v___x_167_ = v_reuseFailAlloc_168_;
goto v_reusejp_166_;
}
v_reusejp_166_:
{
lean_ctor_set_uint8(v___x_167_, sizeof(void*)*2, v_sign_158_);
v_a_128_ = v___x_165_;
v_b_129_ = v___x_167_;
goto v___jp_127_;
}
}
}
}
}
default: 
{
uint8_t v_sign_172_; lean_object* v_mantissa_173_; lean_object* v_exponent_174_; lean_object* v___x_176_; uint8_t v_isShared_177_; uint8_t v_isSharedCheck_181_; 
v_sign_172_ = lean_ctor_get_uint8(v_x_125_, sizeof(void*)*2);
v_mantissa_173_ = lean_ctor_get(v_x_125_, 0);
v_exponent_174_ = lean_ctor_get(v_x_125_, 1);
v_isSharedCheck_181_ = !lean_is_exclusive(v_x_125_);
if (v_isSharedCheck_181_ == 0)
{
v___x_176_ = v_x_125_;
v_isShared_177_ = v_isSharedCheck_181_;
goto v_resetjp_175_;
}
else
{
lean_inc(v_exponent_174_);
lean_inc(v_mantissa_173_);
lean_dec(v_x_125_);
v___x_176_ = lean_box(0);
v_isShared_177_ = v_isSharedCheck_181_;
goto v_resetjp_175_;
}
v_resetjp_175_:
{
lean_object* v___x_179_; 
if (v_isShared_177_ == 0)
{
v___x_179_ = v___x_176_;
goto v_reusejp_178_;
}
else
{
lean_object* v_reuseFailAlloc_180_; 
v_reuseFailAlloc_180_ = lean_alloc_ctor(3, 2, 1);
lean_ctor_set(v_reuseFailAlloc_180_, 0, v_mantissa_173_);
lean_ctor_set(v_reuseFailAlloc_180_, 1, v_exponent_174_);
lean_ctor_set_uint8(v_reuseFailAlloc_180_, sizeof(void*)*2, v_sign_172_);
v___x_179_ = v_reuseFailAlloc_180_;
goto v_reusejp_178_;
}
v_reusejp_178_:
{
v_a_128_ = v___x_179_;
v_b_129_ = v_x_126_;
goto v___jp_127_;
}
}
}
}
}
default: LEAN_UNREACHABLE();
}
v___jp_127_:
{
uint8_t v___x_130_; 
v___x_130_ = l_Float_Model_UnpackedFloat_le(v_a_128_, v_b_129_);
if (v___x_130_ == 0)
{
lean_dec(v_b_129_);
return v_a_128_;
}
else
{
lean_dec(v_a_128_);
return v_b_129_;
}
}
}
}
LEAN_EXPORT lean_object* l_Float_Model_UnpackedFloat_maximumNumber(lean_object* v_x_182_, lean_object* v_x_183_){
_start:
{
lean_object* v_a_185_; lean_object* v_b_186_; 
switch(lean_obj_tag(v_x_182_))
{
case 0:
{
switch(lean_obj_tag(v_x_183_))
{
case 1:
{
return v_x_182_;
}
case 3:
{
uint8_t v_sign_188_; lean_object* v_mantissa_189_; lean_object* v_exponent_190_; lean_object* v___x_192_; uint8_t v_isShared_193_; uint8_t v_isSharedCheck_197_; 
v_sign_188_ = lean_ctor_get_uint8(v_x_183_, sizeof(void*)*2);
v_mantissa_189_ = lean_ctor_get(v_x_183_, 0);
v_exponent_190_ = lean_ctor_get(v_x_183_, 1);
v_isSharedCheck_197_ = !lean_is_exclusive(v_x_183_);
if (v_isSharedCheck_197_ == 0)
{
v___x_192_ = v_x_183_;
v_isShared_193_ = v_isSharedCheck_197_;
goto v_resetjp_191_;
}
else
{
lean_inc(v_exponent_190_);
lean_inc(v_mantissa_189_);
lean_dec(v_x_183_);
v___x_192_ = lean_box(0);
v_isShared_193_ = v_isSharedCheck_197_;
goto v_resetjp_191_;
}
v_resetjp_191_:
{
lean_object* v___x_195_; 
if (v_isShared_193_ == 0)
{
v___x_195_ = v___x_192_;
goto v_reusejp_194_;
}
else
{
lean_object* v_reuseFailAlloc_196_; 
v_reuseFailAlloc_196_ = lean_alloc_ctor(3, 2, 1);
lean_ctor_set(v_reuseFailAlloc_196_, 0, v_mantissa_189_);
lean_ctor_set(v_reuseFailAlloc_196_, 1, v_exponent_190_);
lean_ctor_set_uint8(v_reuseFailAlloc_196_, sizeof(void*)*2, v_sign_188_);
v___x_195_ = v_reuseFailAlloc_196_;
goto v_reusejp_194_;
}
v_reusejp_194_:
{
v_a_185_ = v_x_182_;
v_b_186_ = v___x_195_;
goto v___jp_184_;
}
}
}
default: 
{
v_a_185_ = v_x_182_;
v_b_186_ = v_x_183_;
goto v___jp_184_;
}
}
}
case 1:
{
return v_x_183_;
}
case 2:
{
switch(lean_obj_tag(v_x_183_))
{
case 0:
{
v_a_185_ = v_x_182_;
v_b_186_ = v_x_183_;
goto v___jp_184_;
}
case 1:
{
return v_x_182_;
}
case 2:
{
uint8_t v_sign_198_; 
v_sign_198_ = lean_ctor_get_uint8(v_x_182_, 0);
if (v_sign_198_ == 0)
{
lean_dec_ref_known(v_x_182_, 0);
return v_x_183_;
}
else
{
lean_dec_ref_known(v_x_183_, 0);
return v_x_182_;
}
}
case 3:
{
uint8_t v_sign_199_; lean_object* v_mantissa_200_; lean_object* v_exponent_201_; lean_object* v___x_203_; uint8_t v_isShared_204_; uint8_t v_isSharedCheck_208_; 
v_sign_199_ = lean_ctor_get_uint8(v_x_183_, sizeof(void*)*2);
v_mantissa_200_ = lean_ctor_get(v_x_183_, 0);
v_exponent_201_ = lean_ctor_get(v_x_183_, 1);
v_isSharedCheck_208_ = !lean_is_exclusive(v_x_183_);
if (v_isSharedCheck_208_ == 0)
{
v___x_203_ = v_x_183_;
v_isShared_204_ = v_isSharedCheck_208_;
goto v_resetjp_202_;
}
else
{
lean_inc(v_exponent_201_);
lean_inc(v_mantissa_200_);
lean_dec(v_x_183_);
v___x_203_ = lean_box(0);
v_isShared_204_ = v_isSharedCheck_208_;
goto v_resetjp_202_;
}
v_resetjp_202_:
{
lean_object* v___x_206_; 
if (v_isShared_204_ == 0)
{
v___x_206_ = v___x_203_;
goto v_reusejp_205_;
}
else
{
lean_object* v_reuseFailAlloc_207_; 
v_reuseFailAlloc_207_ = lean_alloc_ctor(3, 2, 1);
lean_ctor_set(v_reuseFailAlloc_207_, 0, v_mantissa_200_);
lean_ctor_set(v_reuseFailAlloc_207_, 1, v_exponent_201_);
lean_ctor_set_uint8(v_reuseFailAlloc_207_, sizeof(void*)*2, v_sign_199_);
v___x_206_ = v_reuseFailAlloc_207_;
goto v_reusejp_205_;
}
v_reusejp_205_:
{
v_a_185_ = v_x_182_;
v_b_186_ = v___x_206_;
goto v___jp_184_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
case 3:
{
switch(lean_obj_tag(v_x_183_))
{
case 1:
{
uint8_t v_sign_209_; lean_object* v_mantissa_210_; lean_object* v_exponent_211_; lean_object* v___x_213_; uint8_t v_isShared_214_; uint8_t v_isSharedCheck_218_; 
v_sign_209_ = lean_ctor_get_uint8(v_x_182_, sizeof(void*)*2);
v_mantissa_210_ = lean_ctor_get(v_x_182_, 0);
v_exponent_211_ = lean_ctor_get(v_x_182_, 1);
v_isSharedCheck_218_ = !lean_is_exclusive(v_x_182_);
if (v_isSharedCheck_218_ == 0)
{
v___x_213_ = v_x_182_;
v_isShared_214_ = v_isSharedCheck_218_;
goto v_resetjp_212_;
}
else
{
lean_inc(v_exponent_211_);
lean_inc(v_mantissa_210_);
lean_dec(v_x_182_);
v___x_213_ = lean_box(0);
v_isShared_214_ = v_isSharedCheck_218_;
goto v_resetjp_212_;
}
v_resetjp_212_:
{
lean_object* v___x_216_; 
if (v_isShared_214_ == 0)
{
v___x_216_ = v___x_213_;
goto v_reusejp_215_;
}
else
{
lean_object* v_reuseFailAlloc_217_; 
v_reuseFailAlloc_217_ = lean_alloc_ctor(3, 2, 1);
lean_ctor_set(v_reuseFailAlloc_217_, 0, v_mantissa_210_);
lean_ctor_set(v_reuseFailAlloc_217_, 1, v_exponent_211_);
lean_ctor_set_uint8(v_reuseFailAlloc_217_, sizeof(void*)*2, v_sign_209_);
v___x_216_ = v_reuseFailAlloc_217_;
goto v_reusejp_215_;
}
v_reusejp_215_:
{
return v___x_216_;
}
}
}
case 3:
{
uint8_t v_sign_219_; lean_object* v_mantissa_220_; lean_object* v_exponent_221_; lean_object* v___x_223_; uint8_t v_isShared_224_; uint8_t v_isSharedCheck_238_; 
v_sign_219_ = lean_ctor_get_uint8(v_x_182_, sizeof(void*)*2);
v_mantissa_220_ = lean_ctor_get(v_x_182_, 0);
v_exponent_221_ = lean_ctor_get(v_x_182_, 1);
v_isSharedCheck_238_ = !lean_is_exclusive(v_x_182_);
if (v_isSharedCheck_238_ == 0)
{
v___x_223_ = v_x_182_;
v_isShared_224_ = v_isSharedCheck_238_;
goto v_resetjp_222_;
}
else
{
lean_inc(v_exponent_221_);
lean_inc(v_mantissa_220_);
lean_dec(v_x_182_);
v___x_223_ = lean_box(0);
v_isShared_224_ = v_isSharedCheck_238_;
goto v_resetjp_222_;
}
v_resetjp_222_:
{
uint8_t v_sign_225_; lean_object* v_mantissa_226_; lean_object* v_exponent_227_; lean_object* v___x_229_; uint8_t v_isShared_230_; uint8_t v_isSharedCheck_237_; 
v_sign_225_ = lean_ctor_get_uint8(v_x_183_, sizeof(void*)*2);
v_mantissa_226_ = lean_ctor_get(v_x_183_, 0);
v_exponent_227_ = lean_ctor_get(v_x_183_, 1);
v_isSharedCheck_237_ = !lean_is_exclusive(v_x_183_);
if (v_isSharedCheck_237_ == 0)
{
v___x_229_ = v_x_183_;
v_isShared_230_ = v_isSharedCheck_237_;
goto v_resetjp_228_;
}
else
{
lean_inc(v_exponent_227_);
lean_inc(v_mantissa_226_);
lean_dec(v_x_183_);
v___x_229_ = lean_box(0);
v_isShared_230_ = v_isSharedCheck_237_;
goto v_resetjp_228_;
}
v_resetjp_228_:
{
lean_object* v___x_232_; 
if (v_isShared_230_ == 0)
{
lean_ctor_set(v___x_229_, 1, v_exponent_221_);
lean_ctor_set(v___x_229_, 0, v_mantissa_220_);
v___x_232_ = v___x_229_;
goto v_reusejp_231_;
}
else
{
lean_object* v_reuseFailAlloc_236_; 
v_reuseFailAlloc_236_ = lean_alloc_ctor(3, 2, 1);
lean_ctor_set(v_reuseFailAlloc_236_, 0, v_mantissa_220_);
lean_ctor_set(v_reuseFailAlloc_236_, 1, v_exponent_221_);
v___x_232_ = v_reuseFailAlloc_236_;
goto v_reusejp_231_;
}
v_reusejp_231_:
{
lean_object* v___x_234_; 
lean_ctor_set_uint8(v___x_232_, sizeof(void*)*2, v_sign_219_);
if (v_isShared_224_ == 0)
{
lean_ctor_set(v___x_223_, 1, v_exponent_227_);
lean_ctor_set(v___x_223_, 0, v_mantissa_226_);
v___x_234_ = v___x_223_;
goto v_reusejp_233_;
}
else
{
lean_object* v_reuseFailAlloc_235_; 
v_reuseFailAlloc_235_ = lean_alloc_ctor(3, 2, 1);
lean_ctor_set(v_reuseFailAlloc_235_, 0, v_mantissa_226_);
lean_ctor_set(v_reuseFailAlloc_235_, 1, v_exponent_227_);
v___x_234_ = v_reuseFailAlloc_235_;
goto v_reusejp_233_;
}
v_reusejp_233_:
{
lean_ctor_set_uint8(v___x_234_, sizeof(void*)*2, v_sign_225_);
v_a_185_ = v___x_232_;
v_b_186_ = v___x_234_;
goto v___jp_184_;
}
}
}
}
}
default: 
{
uint8_t v_sign_239_; lean_object* v_mantissa_240_; lean_object* v_exponent_241_; lean_object* v___x_243_; uint8_t v_isShared_244_; uint8_t v_isSharedCheck_248_; 
v_sign_239_ = lean_ctor_get_uint8(v_x_182_, sizeof(void*)*2);
v_mantissa_240_ = lean_ctor_get(v_x_182_, 0);
v_exponent_241_ = lean_ctor_get(v_x_182_, 1);
v_isSharedCheck_248_ = !lean_is_exclusive(v_x_182_);
if (v_isSharedCheck_248_ == 0)
{
v___x_243_ = v_x_182_;
v_isShared_244_ = v_isSharedCheck_248_;
goto v_resetjp_242_;
}
else
{
lean_inc(v_exponent_241_);
lean_inc(v_mantissa_240_);
lean_dec(v_x_182_);
v___x_243_ = lean_box(0);
v_isShared_244_ = v_isSharedCheck_248_;
goto v_resetjp_242_;
}
v_resetjp_242_:
{
lean_object* v___x_246_; 
if (v_isShared_244_ == 0)
{
v___x_246_ = v___x_243_;
goto v_reusejp_245_;
}
else
{
lean_object* v_reuseFailAlloc_247_; 
v_reuseFailAlloc_247_ = lean_alloc_ctor(3, 2, 1);
lean_ctor_set(v_reuseFailAlloc_247_, 0, v_mantissa_240_);
lean_ctor_set(v_reuseFailAlloc_247_, 1, v_exponent_241_);
lean_ctor_set_uint8(v_reuseFailAlloc_247_, sizeof(void*)*2, v_sign_239_);
v___x_246_ = v_reuseFailAlloc_247_;
goto v_reusejp_245_;
}
v_reusejp_245_:
{
v_a_185_ = v___x_246_;
v_b_186_ = v_x_183_;
goto v___jp_184_;
}
}
}
}
}
default: LEAN_UNREACHABLE();
}
v___jp_184_:
{
uint8_t v___x_187_; 
v___x_187_ = l_Float_Model_UnpackedFloat_le(v_a_185_, v_b_186_);
if (v___x_187_ == 0)
{
lean_dec(v_b_186_);
return v_a_185_;
}
else
{
lean_dec(v_a_185_);
return v_b_186_;
}
}
}
}
lean_object* runtime_initialize_Init_Data_Float_Model_Unpacked_Operations_Compare(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_Float_Model_Unpacked_Operations_MinMax(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Float_Model_Unpacked_Operations_Compare(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_Float_Model_Unpacked_Operations_MinMax(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Float_Model_Unpacked_Operations_Compare(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_Float_Model_Unpacked_Operations_MinMax(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Float_Model_Unpacked_Operations_Compare(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Float_Model_Unpacked_Operations_MinMax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_Float_Model_Unpacked_Operations_MinMax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_Float_Model_Unpacked_Operations_MinMax(builtin);
}
#ifdef __cplusplus
}
#endif
