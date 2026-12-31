// Lean compiler output
// Module: Init.Data.Float.Model.Unpacked.Operations.Fma
// Imports: public import Init.Data.Float.Model.Unpacked.Round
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
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_int_add(lean_object*, lean_object*);
lean_object* l_Float_Model_UnpackedFloat_roundWithAccuracy(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
lean_object* l_Float_Model_UnpackedFloat_Sign_apply(uint8_t, lean_object*);
lean_object* l_Float_Model_UnpackedFloat_normalize(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Float_Model_UnpackedFloat_decreaseExponent(lean_object*, lean_object*, lean_object*);
uint8_t lean_int_dec_le(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Float_Model_UnpackedFloat_fma_spec__0(lean_object*);
static const lean_ctor_object l_Float_Model_UnpackedFloat_fma___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Float_Model_UnpackedFloat_fma___closed__0 = (const lean_object*)&l_Float_Model_UnpackedFloat_fma___closed__0_value;
static const lean_ctor_object l_Float_Model_UnpackedFloat_fma___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 2}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Float_Model_UnpackedFloat_fma___closed__1 = (const lean_object*)&l_Float_Model_UnpackedFloat_fma___closed__1_value;
LEAN_EXPORT lean_object* l_Float_Model_UnpackedFloat_fma(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Float_Model_UnpackedFloat_fma___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Float_Model_UnpackedFloat_fma_spec__0(lean_object* v_a_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_nat_to_int(v_a_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Float_Model_UnpackedFloat_fma(lean_object* v_spec_7_, lean_object* v_x_8_, lean_object* v_x_9_, lean_object* v_x_10_){
_start:
{
switch(lean_obj_tag(v_x_8_))
{
case 0:
{
switch(lean_obj_tag(v_x_9_))
{
case 0:
{
uint8_t v_sign_11_; uint8_t v_sign_12_; uint8_t v_sign_u2081_14_; 
v_sign_11_ = lean_ctor_get_uint8(v_x_8_, 0);
lean_dec_ref_known(v_x_8_, 0);
v_sign_12_ = lean_ctor_get_uint8(v_x_9_, 0);
switch(lean_obj_tag(v_x_10_))
{
case 0:
{
uint8_t v_sign_23_; uint8_t v___y_25_; 
lean_dec_ref_known(v_x_9_, 0);
v_sign_23_ = lean_ctor_get_uint8(v_x_10_, 0);
if (v_sign_11_ == 0)
{
if (v_sign_12_ == 0)
{
uint8_t v___x_32_; 
v___x_32_ = 1;
v___y_25_ = v___x_32_;
goto v___jp_24_;
}
else
{
v___y_25_ = v_sign_11_;
goto v___jp_24_;
}
}
else
{
v___y_25_ = v_sign_12_;
goto v___jp_24_;
}
v___jp_24_:
{
lean_object* v___x_26_; lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v___x_29_; uint8_t v___x_30_; 
v___x_26_ = lean_box(v___y_25_);
v___x_27_ = lean_obj_tag_nat(v___x_26_);
lean_dec(v___x_26_);
v___x_28_ = lean_box(v_sign_23_);
v___x_29_ = lean_obj_tag_nat(v___x_28_);
lean_dec(v___x_28_);
v___x_30_ = lean_nat_dec_eq(v___x_27_, v___x_29_);
if (v___x_30_ == 0)
{
lean_object* v___x_31_; 
lean_dec_ref_known(v_x_10_, 0);
v___x_31_ = lean_box(1);
return v___x_31_;
}
else
{
return v_x_10_;
}
}
}
case 1:
{
lean_dec_ref_known(v_x_9_, 0);
return v_x_10_;
}
default: 
{
lean_dec(v_x_10_);
v_sign_u2081_14_ = v_sign_11_;
goto v___jp_13_;
}
}
v___jp_13_:
{
if (v_sign_u2081_14_ == 0)
{
lean_object* v___x_16_; uint8_t v_isShared_17_; uint8_t v_isSharedCheck_22_; 
v_isSharedCheck_22_ = !lean_is_exclusive(v_x_9_);
if (v_isSharedCheck_22_ == 0)
{
v___x_16_ = v_x_9_;
v_isShared_17_ = v_isSharedCheck_22_;
goto v_resetjp_15_;
}
else
{
lean_dec(v_x_9_);
v___x_16_ = lean_box(0);
v_isShared_17_ = v_isSharedCheck_22_;
goto v_resetjp_15_;
}
v_resetjp_15_:
{
if (v_sign_12_ == 0)
{
lean_object* v___x_18_; 
lean_del_object(v___x_16_);
v___x_18_ = ((lean_object*)(l_Float_Model_UnpackedFloat_fma___closed__0));
return v___x_18_;
}
else
{
lean_object* v___x_20_; 
if (v_isShared_17_ == 0)
{
v___x_20_ = v___x_16_;
goto v_reusejp_19_;
}
else
{
lean_object* v_reuseFailAlloc_21_; 
v_reuseFailAlloc_21_ = lean_alloc_ctor(0, 0, 1);
v___x_20_ = v_reuseFailAlloc_21_;
goto v_reusejp_19_;
}
v_reusejp_19_:
{
lean_ctor_set_uint8(v___x_20_, 0, v_sign_u2081_14_);
return v___x_20_;
}
}
}
}
else
{
return v_x_9_;
}
}
}
case 1:
{
lean_dec_ref_known(v_x_8_, 0);
lean_dec(v_x_10_);
return v_x_9_;
}
case 2:
{
lean_dec_ref_known(v_x_9_, 0);
lean_dec_ref_known(v_x_8_, 0);
if (lean_obj_tag(v_x_10_) == 1)
{
return v_x_10_;
}
else
{
lean_object* v___x_33_; 
lean_dec(v_x_10_);
v___x_33_ = lean_box(1);
return v___x_33_;
}
}
case 3:
{
uint8_t v_sign_34_; lean_object* v___x_36_; uint8_t v_isShared_37_; uint8_t v_isSharedCheck_58_; 
v_sign_34_ = lean_ctor_get_uint8(v_x_8_, 0);
v_isSharedCheck_58_ = !lean_is_exclusive(v_x_8_);
if (v_isSharedCheck_58_ == 0)
{
v___x_36_ = v_x_8_;
v_isShared_37_ = v_isSharedCheck_58_;
goto v_resetjp_35_;
}
else
{
lean_dec(v_x_8_);
v___x_36_ = lean_box(0);
v_isShared_37_ = v_isSharedCheck_58_;
goto v_resetjp_35_;
}
v_resetjp_35_:
{
uint8_t v_sign_38_; uint8_t v_sign_u2081_40_; 
v_sign_38_ = lean_ctor_get_uint8(v_x_9_, sizeof(void*)*2);
lean_dec_ref_known(v_x_9_, 2);
switch(lean_obj_tag(v_x_10_))
{
case 0:
{
uint8_t v_sign_48_; uint8_t v___y_50_; 
lean_del_object(v___x_36_);
v_sign_48_ = lean_ctor_get_uint8(v_x_10_, 0);
if (v_sign_34_ == 0)
{
if (v_sign_38_ == 0)
{
uint8_t v___x_57_; 
v___x_57_ = 1;
v___y_50_ = v___x_57_;
goto v___jp_49_;
}
else
{
v___y_50_ = v_sign_34_;
goto v___jp_49_;
}
}
else
{
v___y_50_ = v_sign_38_;
goto v___jp_49_;
}
v___jp_49_:
{
lean_object* v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v___x_54_; uint8_t v___x_55_; 
v___x_51_ = lean_box(v___y_50_);
v___x_52_ = lean_obj_tag_nat(v___x_51_);
lean_dec(v___x_51_);
v___x_53_ = lean_box(v_sign_48_);
v___x_54_ = lean_obj_tag_nat(v___x_53_);
lean_dec(v___x_53_);
v___x_55_ = lean_nat_dec_eq(v___x_52_, v___x_54_);
if (v___x_55_ == 0)
{
lean_object* v___x_56_; 
lean_dec_ref_known(v_x_10_, 0);
v___x_56_ = lean_box(1);
return v___x_56_;
}
else
{
return v_x_10_;
}
}
}
case 1:
{
lean_del_object(v___x_36_);
return v_x_10_;
}
default: 
{
lean_dec(v_x_10_);
v_sign_u2081_40_ = v_sign_34_;
goto v___jp_39_;
}
}
v___jp_39_:
{
if (v_sign_u2081_40_ == 0)
{
if (v_sign_38_ == 0)
{
lean_object* v___x_41_; 
lean_del_object(v___x_36_);
v___x_41_ = ((lean_object*)(l_Float_Model_UnpackedFloat_fma___closed__0));
return v___x_41_;
}
else
{
lean_object* v___x_43_; 
if (v_isShared_37_ == 0)
{
v___x_43_ = v___x_36_;
goto v_reusejp_42_;
}
else
{
lean_object* v_reuseFailAlloc_44_; 
v_reuseFailAlloc_44_ = lean_alloc_ctor(0, 0, 1);
v___x_43_ = v_reuseFailAlloc_44_;
goto v_reusejp_42_;
}
v_reusejp_42_:
{
lean_ctor_set_uint8(v___x_43_, 0, v_sign_u2081_40_);
return v___x_43_;
}
}
}
else
{
lean_object* v___x_46_; 
if (v_isShared_37_ == 0)
{
v___x_46_ = v___x_36_;
goto v_reusejp_45_;
}
else
{
lean_object* v_reuseFailAlloc_47_; 
v_reuseFailAlloc_47_ = lean_alloc_ctor(0, 0, 1);
v___x_46_ = v_reuseFailAlloc_47_;
goto v_reusejp_45_;
}
v_reusejp_45_:
{
lean_ctor_set_uint8(v___x_46_, 0, v_sign_38_);
return v___x_46_;
}
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
case 1:
{
lean_dec(v_x_10_);
lean_dec(v_x_9_);
return v_x_8_;
}
case 2:
{
switch(lean_obj_tag(v_x_9_))
{
case 0:
{
lean_dec_ref_known(v_x_9_, 0);
lean_dec_ref_known(v_x_8_, 0);
if (lean_obj_tag(v_x_10_) == 1)
{
return v_x_10_;
}
else
{
lean_object* v___x_59_; 
lean_dec(v_x_10_);
v___x_59_ = lean_box(1);
return v___x_59_;
}
}
case 1:
{
lean_dec_ref_known(v_x_8_, 0);
lean_dec(v_x_10_);
return v_x_9_;
}
case 2:
{
switch(lean_obj_tag(v_x_10_))
{
case 2:
{
uint8_t v_sign_60_; uint8_t v_sign_61_; uint8_t v_sign_62_; uint8_t v___y_64_; 
v_sign_60_ = lean_ctor_get_uint8(v_x_8_, 0);
lean_dec_ref_known(v_x_8_, 0);
v_sign_61_ = lean_ctor_get_uint8(v_x_9_, 0);
lean_dec_ref_known(v_x_9_, 0);
v_sign_62_ = lean_ctor_get_uint8(v_x_10_, 0);
if (v_sign_60_ == 0)
{
if (v_sign_61_ == 0)
{
uint8_t v___x_71_; 
v___x_71_ = 1;
v___y_64_ = v___x_71_;
goto v___jp_63_;
}
else
{
v___y_64_ = v_sign_60_;
goto v___jp_63_;
}
}
else
{
v___y_64_ = v_sign_61_;
goto v___jp_63_;
}
v___jp_63_:
{
lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; uint8_t v___x_69_; 
v___x_65_ = lean_box(v___y_64_);
v___x_66_ = lean_obj_tag_nat(v___x_65_);
lean_dec(v___x_65_);
v___x_67_ = lean_box(v_sign_62_);
v___x_68_ = lean_obj_tag_nat(v___x_67_);
lean_dec(v___x_67_);
v___x_69_ = lean_nat_dec_eq(v___x_66_, v___x_68_);
if (v___x_69_ == 0)
{
lean_object* v___x_70_; 
lean_dec_ref_known(v_x_10_, 0);
v___x_70_ = ((lean_object*)(l_Float_Model_UnpackedFloat_fma___closed__1));
return v___x_70_;
}
else
{
return v_x_10_;
}
}
}
case 3:
{
uint8_t v_sign_72_; lean_object* v_mantissa_73_; lean_object* v_exponent_74_; lean_object* v___x_76_; uint8_t v_isShared_77_; uint8_t v_isSharedCheck_81_; 
lean_dec_ref_known(v_x_9_, 0);
lean_dec_ref_known(v_x_8_, 0);
v_sign_72_ = lean_ctor_get_uint8(v_x_10_, sizeof(void*)*2);
v_mantissa_73_ = lean_ctor_get(v_x_10_, 0);
v_exponent_74_ = lean_ctor_get(v_x_10_, 1);
v_isSharedCheck_81_ = !lean_is_exclusive(v_x_10_);
if (v_isSharedCheck_81_ == 0)
{
v___x_76_ = v_x_10_;
v_isShared_77_ = v_isSharedCheck_81_;
goto v_resetjp_75_;
}
else
{
lean_inc(v_exponent_74_);
lean_inc(v_mantissa_73_);
lean_dec(v_x_10_);
v___x_76_ = lean_box(0);
v_isShared_77_ = v_isSharedCheck_81_;
goto v_resetjp_75_;
}
v_resetjp_75_:
{
lean_object* v___x_79_; 
if (v_isShared_77_ == 0)
{
v___x_79_ = v___x_76_;
goto v_reusejp_78_;
}
else
{
lean_object* v_reuseFailAlloc_80_; 
v_reuseFailAlloc_80_ = lean_alloc_ctor(3, 2, 1);
lean_ctor_set(v_reuseFailAlloc_80_, 0, v_mantissa_73_);
lean_ctor_set(v_reuseFailAlloc_80_, 1, v_exponent_74_);
lean_ctor_set_uint8(v_reuseFailAlloc_80_, sizeof(void*)*2, v_sign_72_);
v___x_79_ = v_reuseFailAlloc_80_;
goto v_reusejp_78_;
}
v_reusejp_78_:
{
return v___x_79_;
}
}
}
default: 
{
lean_dec_ref_known(v_x_9_, 0);
lean_dec_ref_known(v_x_8_, 0);
return v_x_10_;
}
}
}
case 3:
{
switch(lean_obj_tag(v_x_10_))
{
case 2:
{
uint8_t v_sign_82_; uint8_t v_sign_83_; uint8_t v_sign_84_; uint8_t v___y_86_; 
v_sign_82_ = lean_ctor_get_uint8(v_x_8_, 0);
lean_dec_ref_known(v_x_8_, 0);
v_sign_83_ = lean_ctor_get_uint8(v_x_9_, sizeof(void*)*2);
lean_dec_ref_known(v_x_9_, 2);
v_sign_84_ = lean_ctor_get_uint8(v_x_10_, 0);
if (v_sign_82_ == 0)
{
if (v_sign_83_ == 0)
{
uint8_t v___x_93_; 
v___x_93_ = 1;
v___y_86_ = v___x_93_;
goto v___jp_85_;
}
else
{
v___y_86_ = v_sign_82_;
goto v___jp_85_;
}
}
else
{
v___y_86_ = v_sign_83_;
goto v___jp_85_;
}
v___jp_85_:
{
lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; uint8_t v___x_91_; 
v___x_87_ = lean_box(v___y_86_);
v___x_88_ = lean_obj_tag_nat(v___x_87_);
lean_dec(v___x_87_);
v___x_89_ = lean_box(v_sign_84_);
v___x_90_ = lean_obj_tag_nat(v___x_89_);
lean_dec(v___x_89_);
v___x_91_ = lean_nat_dec_eq(v___x_88_, v___x_90_);
if (v___x_91_ == 0)
{
lean_object* v___x_92_; 
lean_dec_ref_known(v_x_10_, 0);
v___x_92_ = ((lean_object*)(l_Float_Model_UnpackedFloat_fma___closed__1));
return v___x_92_;
}
else
{
return v_x_10_;
}
}
}
case 3:
{
uint8_t v_sign_94_; lean_object* v_mantissa_95_; lean_object* v_exponent_96_; lean_object* v___x_98_; uint8_t v_isShared_99_; uint8_t v_isSharedCheck_103_; 
lean_dec_ref_known(v_x_9_, 2);
lean_dec_ref_known(v_x_8_, 0);
v_sign_94_ = lean_ctor_get_uint8(v_x_10_, sizeof(void*)*2);
v_mantissa_95_ = lean_ctor_get(v_x_10_, 0);
v_exponent_96_ = lean_ctor_get(v_x_10_, 1);
v_isSharedCheck_103_ = !lean_is_exclusive(v_x_10_);
if (v_isSharedCheck_103_ == 0)
{
v___x_98_ = v_x_10_;
v_isShared_99_ = v_isSharedCheck_103_;
goto v_resetjp_97_;
}
else
{
lean_inc(v_exponent_96_);
lean_inc(v_mantissa_95_);
lean_dec(v_x_10_);
v___x_98_ = lean_box(0);
v_isShared_99_ = v_isSharedCheck_103_;
goto v_resetjp_97_;
}
v_resetjp_97_:
{
lean_object* v___x_101_; 
if (v_isShared_99_ == 0)
{
v___x_101_ = v___x_98_;
goto v_reusejp_100_;
}
else
{
lean_object* v_reuseFailAlloc_102_; 
v_reuseFailAlloc_102_ = lean_alloc_ctor(3, 2, 1);
lean_ctor_set(v_reuseFailAlloc_102_, 0, v_mantissa_95_);
lean_ctor_set(v_reuseFailAlloc_102_, 1, v_exponent_96_);
lean_ctor_set_uint8(v_reuseFailAlloc_102_, sizeof(void*)*2, v_sign_94_);
v___x_101_ = v_reuseFailAlloc_102_;
goto v_reusejp_100_;
}
v_reusejp_100_:
{
return v___x_101_;
}
}
}
default: 
{
lean_dec_ref_known(v_x_9_, 2);
lean_dec_ref_known(v_x_8_, 0);
return v_x_10_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
case 3:
{
switch(lean_obj_tag(v_x_9_))
{
case 0:
{
uint8_t v_sign_104_; uint8_t v_sign_105_; uint8_t v_sign_u2081_107_; 
v_sign_104_ = lean_ctor_get_uint8(v_x_8_, sizeof(void*)*2);
lean_dec_ref_known(v_x_8_, 2);
v_sign_105_ = lean_ctor_get_uint8(v_x_9_, 0);
switch(lean_obj_tag(v_x_10_))
{
case 0:
{
uint8_t v_sign_116_; uint8_t v___y_118_; 
lean_dec_ref_known(v_x_9_, 0);
v_sign_116_ = lean_ctor_get_uint8(v_x_10_, 0);
if (v_sign_104_ == 0)
{
if (v_sign_105_ == 0)
{
uint8_t v___x_125_; 
v___x_125_ = 1;
v___y_118_ = v___x_125_;
goto v___jp_117_;
}
else
{
v___y_118_ = v_sign_104_;
goto v___jp_117_;
}
}
else
{
v___y_118_ = v_sign_105_;
goto v___jp_117_;
}
v___jp_117_:
{
lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___x_121_; lean_object* v___x_122_; uint8_t v___x_123_; 
v___x_119_ = lean_box(v___y_118_);
v___x_120_ = lean_obj_tag_nat(v___x_119_);
lean_dec(v___x_119_);
v___x_121_ = lean_box(v_sign_116_);
v___x_122_ = lean_obj_tag_nat(v___x_121_);
lean_dec(v___x_121_);
v___x_123_ = lean_nat_dec_eq(v___x_120_, v___x_122_);
if (v___x_123_ == 0)
{
lean_object* v___x_124_; 
lean_dec_ref_known(v_x_10_, 0);
v___x_124_ = lean_box(1);
return v___x_124_;
}
else
{
return v_x_10_;
}
}
}
case 1:
{
lean_dec_ref_known(v_x_9_, 0);
return v_x_10_;
}
default: 
{
lean_dec(v_x_10_);
v_sign_u2081_107_ = v_sign_104_;
goto v___jp_106_;
}
}
v___jp_106_:
{
if (v_sign_u2081_107_ == 0)
{
lean_object* v___x_109_; uint8_t v_isShared_110_; uint8_t v_isSharedCheck_115_; 
v_isSharedCheck_115_ = !lean_is_exclusive(v_x_9_);
if (v_isSharedCheck_115_ == 0)
{
v___x_109_ = v_x_9_;
v_isShared_110_ = v_isSharedCheck_115_;
goto v_resetjp_108_;
}
else
{
lean_dec(v_x_9_);
v___x_109_ = lean_box(0);
v_isShared_110_ = v_isSharedCheck_115_;
goto v_resetjp_108_;
}
v_resetjp_108_:
{
if (v_sign_105_ == 0)
{
lean_object* v___x_111_; 
lean_del_object(v___x_109_);
v___x_111_ = ((lean_object*)(l_Float_Model_UnpackedFloat_fma___closed__0));
return v___x_111_;
}
else
{
lean_object* v___x_113_; 
if (v_isShared_110_ == 0)
{
v___x_113_ = v___x_109_;
goto v_reusejp_112_;
}
else
{
lean_object* v_reuseFailAlloc_114_; 
v_reuseFailAlloc_114_ = lean_alloc_ctor(0, 0, 1);
v___x_113_ = v_reuseFailAlloc_114_;
goto v_reusejp_112_;
}
v_reusejp_112_:
{
lean_ctor_set_uint8(v___x_113_, 0, v_sign_u2081_107_);
return v___x_113_;
}
}
}
}
else
{
return v_x_9_;
}
}
}
case 1:
{
lean_dec_ref_known(v_x_8_, 2);
lean_dec(v_x_10_);
return v_x_9_;
}
case 2:
{
switch(lean_obj_tag(v_x_10_))
{
case 2:
{
uint8_t v_sign_126_; uint8_t v_sign_127_; uint8_t v_sign_128_; uint8_t v___y_130_; 
v_sign_126_ = lean_ctor_get_uint8(v_x_8_, sizeof(void*)*2);
lean_dec_ref_known(v_x_8_, 2);
v_sign_127_ = lean_ctor_get_uint8(v_x_9_, 0);
lean_dec_ref_known(v_x_9_, 0);
v_sign_128_ = lean_ctor_get_uint8(v_x_10_, 0);
if (v_sign_126_ == 0)
{
if (v_sign_127_ == 0)
{
uint8_t v___x_137_; 
v___x_137_ = 1;
v___y_130_ = v___x_137_;
goto v___jp_129_;
}
else
{
v___y_130_ = v_sign_126_;
goto v___jp_129_;
}
}
else
{
v___y_130_ = v_sign_127_;
goto v___jp_129_;
}
v___jp_129_:
{
lean_object* v___x_131_; lean_object* v___x_132_; lean_object* v___x_133_; lean_object* v___x_134_; uint8_t v___x_135_; 
v___x_131_ = lean_box(v___y_130_);
v___x_132_ = lean_obj_tag_nat(v___x_131_);
lean_dec(v___x_131_);
v___x_133_ = lean_box(v_sign_128_);
v___x_134_ = lean_obj_tag_nat(v___x_133_);
lean_dec(v___x_133_);
v___x_135_ = lean_nat_dec_eq(v___x_132_, v___x_134_);
if (v___x_135_ == 0)
{
lean_object* v___x_136_; 
lean_dec_ref_known(v_x_10_, 0);
v___x_136_ = ((lean_object*)(l_Float_Model_UnpackedFloat_fma___closed__1));
return v___x_136_;
}
else
{
return v_x_10_;
}
}
}
case 3:
{
uint8_t v_sign_138_; lean_object* v_mantissa_139_; lean_object* v_exponent_140_; lean_object* v___x_142_; uint8_t v_isShared_143_; uint8_t v_isSharedCheck_147_; 
lean_dec_ref_known(v_x_9_, 0);
lean_dec_ref_known(v_x_8_, 2);
v_sign_138_ = lean_ctor_get_uint8(v_x_10_, sizeof(void*)*2);
v_mantissa_139_ = lean_ctor_get(v_x_10_, 0);
v_exponent_140_ = lean_ctor_get(v_x_10_, 1);
v_isSharedCheck_147_ = !lean_is_exclusive(v_x_10_);
if (v_isSharedCheck_147_ == 0)
{
v___x_142_ = v_x_10_;
v_isShared_143_ = v_isSharedCheck_147_;
goto v_resetjp_141_;
}
else
{
lean_inc(v_exponent_140_);
lean_inc(v_mantissa_139_);
lean_dec(v_x_10_);
v___x_142_ = lean_box(0);
v_isShared_143_ = v_isSharedCheck_147_;
goto v_resetjp_141_;
}
v_resetjp_141_:
{
lean_object* v___x_145_; 
if (v_isShared_143_ == 0)
{
v___x_145_ = v___x_142_;
goto v_reusejp_144_;
}
else
{
lean_object* v_reuseFailAlloc_146_; 
v_reuseFailAlloc_146_ = lean_alloc_ctor(3, 2, 1);
lean_ctor_set(v_reuseFailAlloc_146_, 0, v_mantissa_139_);
lean_ctor_set(v_reuseFailAlloc_146_, 1, v_exponent_140_);
lean_ctor_set_uint8(v_reuseFailAlloc_146_, sizeof(void*)*2, v_sign_138_);
v___x_145_ = v_reuseFailAlloc_146_;
goto v_reusejp_144_;
}
v_reusejp_144_:
{
return v___x_145_;
}
}
}
default: 
{
lean_dec_ref_known(v_x_9_, 0);
lean_dec_ref_known(v_x_8_, 2);
return v_x_10_;
}
}
}
case 3:
{
uint8_t v_sign_148_; lean_object* v_mantissa_149_; lean_object* v_exponent_150_; uint8_t v_sign_151_; lean_object* v_mantissa_152_; lean_object* v_exponent_153_; uint8_t v___y_155_; 
v_sign_148_ = lean_ctor_get_uint8(v_x_8_, sizeof(void*)*2);
v_mantissa_149_ = lean_ctor_get(v_x_8_, 0);
lean_inc(v_mantissa_149_);
v_exponent_150_ = lean_ctor_get(v_x_8_, 1);
lean_inc(v_exponent_150_);
lean_dec_ref_known(v_x_8_, 2);
v_sign_151_ = lean_ctor_get_uint8(v_x_9_, sizeof(void*)*2);
v_mantissa_152_ = lean_ctor_get(v_x_9_, 0);
lean_inc(v_mantissa_152_);
v_exponent_153_ = lean_ctor_get(v_x_9_, 1);
lean_inc(v_exponent_153_);
lean_dec_ref_known(v_x_9_, 2);
switch(lean_obj_tag(v_x_10_))
{
case 2:
{
lean_dec_ref_known(v_x_10_, 0);
if (v_sign_148_ == 0)
{
if (v_sign_151_ == 0)
{
uint8_t v___x_160_; 
v___x_160_ = 1;
v___y_155_ = v___x_160_;
goto v___jp_154_;
}
else
{
v___y_155_ = v_sign_148_;
goto v___jp_154_;
}
}
else
{
v___y_155_ = v_sign_151_;
goto v___jp_154_;
}
}
case 3:
{
uint8_t v_sign_161_; lean_object* v_mantissa_162_; lean_object* v_exponent_163_; lean_object* v___y_165_; lean_object* v___y_166_; lean_object* v___y_167_; uint8_t v___y_168_; lean_object* v_productMantissa_176_; lean_object* v_productExponent_177_; lean_object* v___y_179_; uint8_t v___x_187_; 
v_sign_161_ = lean_ctor_get_uint8(v_x_10_, sizeof(void*)*2);
v_mantissa_162_ = lean_ctor_get(v_x_10_, 0);
lean_inc(v_mantissa_162_);
v_exponent_163_ = lean_ctor_get(v_x_10_, 1);
lean_inc(v_exponent_163_);
lean_dec_ref_known(v_x_10_, 2);
v_productMantissa_176_ = lean_nat_mul(v_mantissa_149_, v_mantissa_152_);
lean_dec(v_mantissa_152_);
lean_dec(v_mantissa_149_);
v_productExponent_177_ = lean_int_add(v_exponent_150_, v_exponent_153_);
lean_dec(v_exponent_153_);
lean_dec(v_exponent_150_);
v___x_187_ = lean_int_dec_le(v_productExponent_177_, v_exponent_163_);
if (v___x_187_ == 0)
{
lean_inc(v_exponent_163_);
v___y_179_ = v_exponent_163_;
goto v___jp_178_;
}
else
{
lean_inc(v_productExponent_177_);
v___y_179_ = v_productExponent_177_;
goto v___jp_178_;
}
v___jp_164_:
{
lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v_mantissa_173_; uint8_t v___x_174_; lean_object* v___x_175_; 
v___x_169_ = lean_nat_to_int(v___y_165_);
v___x_170_ = l_Float_Model_UnpackedFloat_Sign_apply(v___y_168_, v___x_169_);
lean_dec(v___x_169_);
v___x_171_ = lean_nat_to_int(v___y_166_);
v___x_172_ = l_Float_Model_UnpackedFloat_Sign_apply(v_sign_161_, v___x_171_);
lean_dec(v___x_171_);
v_mantissa_173_ = lean_int_add(v___x_170_, v___x_172_);
lean_dec(v___x_172_);
lean_dec(v___x_170_);
v___x_174_ = 1;
v___x_175_ = l_Float_Model_UnpackedFloat_normalize(v_spec_7_, v_mantissa_173_, v___y_167_, v___x_174_);
lean_dec(v___y_167_);
lean_dec(v_mantissa_173_);
return v___x_175_;
}
v___jp_178_:
{
lean_object* v___x_180_; lean_object* v_fst_181_; lean_object* v___x_182_; 
v___x_180_ = l_Float_Model_UnpackedFloat_decreaseExponent(v_productMantissa_176_, v_productExponent_177_, v___y_179_);
lean_dec(v_productExponent_177_);
lean_dec(v_productMantissa_176_);
v_fst_181_ = lean_ctor_get(v___x_180_, 0);
lean_inc(v_fst_181_);
lean_dec_ref(v___x_180_);
v___x_182_ = l_Float_Model_UnpackedFloat_decreaseExponent(v_mantissa_162_, v_exponent_163_, v___y_179_);
lean_dec(v_exponent_163_);
lean_dec(v_mantissa_162_);
if (v_sign_148_ == 0)
{
if (v_sign_151_ == 0)
{
lean_object* v_fst_183_; uint8_t v___x_184_; 
v_fst_183_ = lean_ctor_get(v___x_182_, 0);
lean_inc(v_fst_183_);
lean_dec_ref(v___x_182_);
v___x_184_ = 1;
v___y_165_ = v_fst_181_;
v___y_166_ = v_fst_183_;
v___y_167_ = v___y_179_;
v___y_168_ = v___x_184_;
goto v___jp_164_;
}
else
{
lean_object* v_fst_185_; 
v_fst_185_ = lean_ctor_get(v___x_182_, 0);
lean_inc(v_fst_185_);
lean_dec_ref(v___x_182_);
v___y_165_ = v_fst_181_;
v___y_166_ = v_fst_185_;
v___y_167_ = v___y_179_;
v___y_168_ = v_sign_148_;
goto v___jp_164_;
}
}
else
{
lean_object* v_fst_186_; 
v_fst_186_ = lean_ctor_get(v___x_182_, 0);
lean_inc(v_fst_186_);
lean_dec_ref(v___x_182_);
v___y_165_ = v_fst_181_;
v___y_166_ = v_fst_186_;
v___y_167_ = v___y_179_;
v___y_168_ = v_sign_151_;
goto v___jp_164_;
}
}
}
default: 
{
lean_dec(v_exponent_153_);
lean_dec(v_mantissa_152_);
lean_dec(v_exponent_150_);
lean_dec(v_mantissa_149_);
return v_x_10_;
}
}
v___jp_154_:
{
lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; 
v___x_156_ = lean_nat_mul(v_mantissa_149_, v_mantissa_152_);
lean_dec(v_mantissa_152_);
lean_dec(v_mantissa_149_);
v___x_157_ = lean_int_add(v_exponent_150_, v_exponent_153_);
lean_dec(v_exponent_153_);
lean_dec(v_exponent_150_);
v___x_158_ = lean_box(0);
v___x_159_ = l_Float_Model_UnpackedFloat_roundWithAccuracy(v_spec_7_, v___y_155_, v___x_156_, v___x_157_, v___x_158_);
lean_dec(v___x_157_);
return v___x_159_;
}
}
default: LEAN_UNREACHABLE();
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Float_Model_UnpackedFloat_fma___boxed(lean_object* v_spec_188_, lean_object* v_x_189_, lean_object* v_x_190_, lean_object* v_x_191_){
_start:
{
lean_object* v_res_192_; 
v_res_192_ = l_Float_Model_UnpackedFloat_fma(v_spec_188_, v_x_189_, v_x_190_, v_x_191_);
lean_dec_ref(v_spec_188_);
return v_res_192_;
}
}
lean_object* runtime_initialize_Init_Data_Float_Model_Unpacked_Round(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_Float_Model_Unpacked_Operations_Fma(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Float_Model_Unpacked_Round(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_Float_Model_Unpacked_Operations_Fma(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Float_Model_Unpacked_Round(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_Float_Model_Unpacked_Operations_Fma(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Float_Model_Unpacked_Round(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Float_Model_Unpacked_Operations_Fma(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_Float_Model_Unpacked_Operations_Fma(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_Float_Model_Unpacked_Operations_Fma(builtin);
}
#ifdef __cplusplus
}
#endif
