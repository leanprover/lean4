// Lean compiler output
// Module: Init.Data.Nat.Big.Int
// Imports: public import Init.Data.Nat.Big.Div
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
lean_object* l_Lean_Runtime_Big_divMod(lean_object*, lean_object*);
uint8_t l_Lean_Runtime_Big_cmp(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Runtime_Big_sub(lean_object*, lean_object*);
lean_object* l_Lean_Runtime_Big_add(lean_object*, lean_object*);
uint64_t l_Lean_Runtime_Big_low64(lean_object*);
uint64_t lean_uint64_sub(uint64_t, uint64_t);
size_t lean_sarray_size(lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Runtime_Big_mul(lean_object*, lean_object*);
lean_object* l_Lean_Runtime_Big_ofUInt64(uint64_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigInt_neg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigInt_add(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigInt_sub(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigInt_sub___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigInt_mul(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigInt_tdiv(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigInt_tmod(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigInt_ediv(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigInt_emod(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Runtime_Big_BigInt_cmp(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigInt_cmp___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Lean_Runtime_Big_BigInt_low64(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigInt_low64___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigInt_neg(lean_object* v_x_1_){
_start:
{
uint8_t v_isNeg_2_; 
v_isNeg_2_ = lean_ctor_get_uint8(v_x_1_, sizeof(void*)*1);
if (v_isNeg_2_ == 0)
{
lean_object* v_mag_3_; lean_object* v___x_5_; uint8_t v_isShared_6_; uint8_t v_isSharedCheck_11_; 
v_mag_3_ = lean_ctor_get(v_x_1_, 0);
v_isSharedCheck_11_ = !lean_is_exclusive(v_x_1_);
if (v_isSharedCheck_11_ == 0)
{
v___x_5_ = v_x_1_;
v_isShared_6_ = v_isSharedCheck_11_;
goto v_resetjp_4_;
}
else
{
lean_inc(v_mag_3_);
lean_dec(v_x_1_);
v___x_5_ = lean_box(0);
v_isShared_6_ = v_isSharedCheck_11_;
goto v_resetjp_4_;
}
v_resetjp_4_:
{
uint8_t v___x_7_; lean_object* v___x_9_; 
v___x_7_ = 1;
if (v_isShared_6_ == 0)
{
v___x_9_ = v___x_5_;
goto v_reusejp_8_;
}
else
{
lean_object* v_reuseFailAlloc_10_; 
v_reuseFailAlloc_10_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_10_, 0, v_mag_3_);
v___x_9_ = v_reuseFailAlloc_10_;
goto v_reusejp_8_;
}
v_reusejp_8_:
{
lean_ctor_set_uint8(v___x_9_, sizeof(void*)*1, v___x_7_);
return v___x_9_;
}
}
}
else
{
lean_object* v_mag_12_; lean_object* v___x_14_; uint8_t v_isShared_15_; uint8_t v_isSharedCheck_20_; 
v_mag_12_ = lean_ctor_get(v_x_1_, 0);
v_isSharedCheck_20_ = !lean_is_exclusive(v_x_1_);
if (v_isSharedCheck_20_ == 0)
{
v___x_14_ = v_x_1_;
v_isShared_15_ = v_isSharedCheck_20_;
goto v_resetjp_13_;
}
else
{
lean_inc(v_mag_12_);
lean_dec(v_x_1_);
v___x_14_ = lean_box(0);
v_isShared_15_ = v_isSharedCheck_20_;
goto v_resetjp_13_;
}
v_resetjp_13_:
{
uint8_t v___x_16_; lean_object* v___x_18_; 
v___x_16_ = 0;
if (v_isShared_15_ == 0)
{
v___x_18_ = v___x_14_;
goto v_reusejp_17_;
}
else
{
lean_object* v_reuseFailAlloc_19_; 
v_reuseFailAlloc_19_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_19_, 0, v_mag_12_);
v___x_18_ = v_reuseFailAlloc_19_;
goto v_reusejp_17_;
}
v_reusejp_17_:
{
lean_ctor_set_uint8(v___x_18_, sizeof(void*)*1, v___x_16_);
return v___x_18_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigInt_add(lean_object* v_x_21_, lean_object* v_x_22_){
_start:
{
uint8_t v_isNeg_23_; lean_object* v_mag_24_; lean_object* v___x_26_; uint8_t v_isShared_27_; uint8_t v_isSharedCheck_53_; 
v_isNeg_23_ = lean_ctor_get_uint8(v_x_21_, sizeof(void*)*1);
v_mag_24_ = lean_ctor_get(v_x_21_, 0);
v_isSharedCheck_53_ = !lean_is_exclusive(v_x_21_);
if (v_isSharedCheck_53_ == 0)
{
v___x_26_ = v_x_21_;
v_isShared_27_ = v_isSharedCheck_53_;
goto v_resetjp_25_;
}
else
{
lean_inc(v_mag_24_);
lean_dec(v_x_21_);
v___x_26_ = lean_box(0);
v_isShared_27_ = v_isSharedCheck_53_;
goto v_resetjp_25_;
}
v_resetjp_25_:
{
uint8_t v_isNeg_28_; lean_object* v_mag_29_; lean_object* v___x_31_; uint8_t v_isShared_32_; uint8_t v_isSharedCheck_52_; 
v_isNeg_28_ = lean_ctor_get_uint8(v_x_22_, sizeof(void*)*1);
v_mag_29_ = lean_ctor_get(v_x_22_, 0);
v_isSharedCheck_52_ = !lean_is_exclusive(v_x_22_);
if (v_isSharedCheck_52_ == 0)
{
v___x_31_ = v_x_22_;
v_isShared_32_ = v_isSharedCheck_52_;
goto v_resetjp_30_;
}
else
{
lean_inc(v_mag_29_);
lean_dec(v_x_22_);
v___x_31_ = lean_box(0);
v_isShared_32_ = v_isSharedCheck_52_;
goto v_resetjp_30_;
}
v_resetjp_30_:
{
if (v_isNeg_28_ == 0)
{
if (v_isNeg_23_ == 0)
{
lean_del_object(v___x_26_);
goto v___jp_33_;
}
else
{
lean_del_object(v___x_31_);
goto v___jp_38_;
}
}
else
{
if (v_isNeg_23_ == 0)
{
lean_del_object(v___x_31_);
goto v___jp_38_;
}
else
{
lean_del_object(v___x_26_);
goto v___jp_33_;
}
}
v___jp_33_:
{
lean_object* v___x_34_; lean_object* v___x_36_; 
v___x_34_ = l_Lean_Runtime_Big_add(v_mag_24_, v_mag_29_);
lean_dec_ref(v_mag_29_);
lean_dec_ref(v_mag_24_);
if (v_isShared_32_ == 0)
{
lean_ctor_set(v___x_31_, 0, v___x_34_);
v___x_36_ = v___x_31_;
goto v_reusejp_35_;
}
else
{
lean_object* v_reuseFailAlloc_37_; 
v_reuseFailAlloc_37_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_37_, 0, v___x_34_);
v___x_36_ = v_reuseFailAlloc_37_;
goto v_reusejp_35_;
}
v_reusejp_35_:
{
lean_ctor_set_uint8(v___x_36_, sizeof(void*)*1, v_isNeg_23_);
return v___x_36_;
}
}
v___jp_38_:
{
uint8_t v___x_39_; lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; uint8_t v___x_43_; 
v___x_39_ = l_Lean_Runtime_Big_cmp(v_mag_24_, v_mag_29_);
v___x_40_ = lean_box(v___x_39_);
v___x_41_ = lean_obj_tag_nat(v___x_40_);
lean_dec(v___x_40_);
v___x_42_ = lean_unsigned_to_nat(0u);
v___x_43_ = lean_nat_dec_eq(v___x_41_, v___x_42_);
if (v___x_43_ == 0)
{
lean_object* v___x_44_; lean_object* v___x_46_; 
v___x_44_ = l_Lean_Runtime_Big_sub(v_mag_24_, v_mag_29_);
lean_dec_ref(v_mag_29_);
lean_dec_ref(v_mag_24_);
if (v_isShared_27_ == 0)
{
lean_ctor_set(v___x_26_, 0, v___x_44_);
v___x_46_ = v___x_26_;
goto v_reusejp_45_;
}
else
{
lean_object* v_reuseFailAlloc_47_; 
v_reuseFailAlloc_47_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_47_, 0, v___x_44_);
lean_ctor_set_uint8(v_reuseFailAlloc_47_, sizeof(void*)*1, v_isNeg_23_);
v___x_46_ = v_reuseFailAlloc_47_;
goto v_reusejp_45_;
}
v_reusejp_45_:
{
return v___x_46_;
}
}
else
{
lean_object* v___x_48_; lean_object* v___x_50_; 
v___x_48_ = l_Lean_Runtime_Big_sub(v_mag_29_, v_mag_24_);
lean_dec_ref(v_mag_24_);
lean_dec_ref(v_mag_29_);
if (v_isShared_27_ == 0)
{
lean_ctor_set(v___x_26_, 0, v___x_48_);
v___x_50_ = v___x_26_;
goto v_reusejp_49_;
}
else
{
lean_object* v_reuseFailAlloc_51_; 
v_reuseFailAlloc_51_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_51_, 0, v___x_48_);
v___x_50_ = v_reuseFailAlloc_51_;
goto v_reusejp_49_;
}
v_reusejp_49_:
{
lean_ctor_set_uint8(v___x_50_, sizeof(void*)*1, v_isNeg_28_);
return v___x_50_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigInt_sub(lean_object* v_a_54_, lean_object* v_b_55_){
_start:
{
uint8_t v___y_57_; lean_object* v___y_58_; uint8_t v___y_59_; lean_object* v___y_60_; lean_object* v___y_71_; uint8_t v___y_72_; lean_object* v___y_73_; lean_object* v___y_77_; uint8_t v_isNeg_89_; 
v_isNeg_89_ = lean_ctor_get_uint8(v_b_55_, sizeof(void*)*1);
if (v_isNeg_89_ == 0)
{
lean_object* v_mag_90_; lean_object* v___x_92_; uint8_t v_isShared_93_; uint8_t v_isSharedCheck_98_; 
v_mag_90_ = lean_ctor_get(v_b_55_, 0);
v_isSharedCheck_98_ = !lean_is_exclusive(v_b_55_);
if (v_isSharedCheck_98_ == 0)
{
v___x_92_ = v_b_55_;
v_isShared_93_ = v_isSharedCheck_98_;
goto v_resetjp_91_;
}
else
{
lean_inc(v_mag_90_);
lean_dec(v_b_55_);
v___x_92_ = lean_box(0);
v_isShared_93_ = v_isSharedCheck_98_;
goto v_resetjp_91_;
}
v_resetjp_91_:
{
uint8_t v___x_94_; lean_object* v___x_96_; 
v___x_94_ = 1;
if (v_isShared_93_ == 0)
{
v___x_96_ = v___x_92_;
goto v_reusejp_95_;
}
else
{
lean_object* v_reuseFailAlloc_97_; 
v_reuseFailAlloc_97_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_97_, 0, v_mag_90_);
v___x_96_ = v_reuseFailAlloc_97_;
goto v_reusejp_95_;
}
v_reusejp_95_:
{
lean_ctor_set_uint8(v___x_96_, sizeof(void*)*1, v___x_94_);
v___y_77_ = v___x_96_;
goto v___jp_76_;
}
}
}
else
{
lean_object* v_mag_99_; lean_object* v___x_101_; uint8_t v_isShared_102_; uint8_t v_isSharedCheck_107_; 
v_mag_99_ = lean_ctor_get(v_b_55_, 0);
v_isSharedCheck_107_ = !lean_is_exclusive(v_b_55_);
if (v_isSharedCheck_107_ == 0)
{
v___x_101_ = v_b_55_;
v_isShared_102_ = v_isSharedCheck_107_;
goto v_resetjp_100_;
}
else
{
lean_inc(v_mag_99_);
lean_dec(v_b_55_);
v___x_101_ = lean_box(0);
v_isShared_102_ = v_isSharedCheck_107_;
goto v_resetjp_100_;
}
v_resetjp_100_:
{
uint8_t v___x_103_; lean_object* v___x_105_; 
v___x_103_ = 0;
if (v_isShared_102_ == 0)
{
v___x_105_ = v___x_101_;
goto v_reusejp_104_;
}
else
{
lean_object* v_reuseFailAlloc_106_; 
v_reuseFailAlloc_106_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_106_, 0, v_mag_99_);
v___x_105_ = v_reuseFailAlloc_106_;
goto v_reusejp_104_;
}
v_reusejp_104_:
{
lean_ctor_set_uint8(v___x_105_, sizeof(void*)*1, v___x_103_);
v___y_77_ = v___x_105_;
goto v___jp_76_;
}
}
}
v___jp_56_:
{
uint8_t v___x_61_; lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; uint8_t v___x_65_; 
v___x_61_ = l_Lean_Runtime_Big_cmp(v___y_58_, v___y_60_);
v___x_62_ = lean_box(v___x_61_);
v___x_63_ = lean_obj_tag_nat(v___x_62_);
lean_dec(v___x_62_);
v___x_64_ = lean_unsigned_to_nat(0u);
v___x_65_ = lean_nat_dec_eq(v___x_63_, v___x_64_);
if (v___x_65_ == 0)
{
lean_object* v___x_66_; lean_object* v___x_67_; 
v___x_66_ = l_Lean_Runtime_Big_sub(v___y_58_, v___y_60_);
lean_dec_ref(v___y_60_);
v___x_67_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_67_, 0, v___x_66_);
lean_ctor_set_uint8(v___x_67_, sizeof(void*)*1, v___y_59_);
return v___x_67_;
}
else
{
lean_object* v___x_68_; lean_object* v___x_69_; 
v___x_68_ = l_Lean_Runtime_Big_sub(v___y_60_, v___y_58_);
lean_dec_ref(v___y_60_);
v___x_69_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_69_, 0, v___x_68_);
lean_ctor_set_uint8(v___x_69_, sizeof(void*)*1, v___y_57_);
return v___x_69_;
}
}
v___jp_70_:
{
lean_object* v___x_74_; lean_object* v___x_75_; 
v___x_74_ = l_Lean_Runtime_Big_add(v___y_71_, v___y_73_);
lean_dec_ref(v___y_73_);
v___x_75_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_75_, 0, v___x_74_);
lean_ctor_set_uint8(v___x_75_, sizeof(void*)*1, v___y_72_);
return v___x_75_;
}
v___jp_76_:
{
uint8_t v_isNeg_78_; 
v_isNeg_78_ = lean_ctor_get_uint8(v___y_77_, sizeof(void*)*1);
if (v_isNeg_78_ == 0)
{
uint8_t v_isNeg_79_; 
v_isNeg_79_ = lean_ctor_get_uint8(v_a_54_, sizeof(void*)*1);
if (v_isNeg_79_ == 0)
{
lean_object* v_mag_80_; lean_object* v_mag_81_; 
v_mag_80_ = lean_ctor_get(v_a_54_, 0);
v_mag_81_ = lean_ctor_get(v___y_77_, 0);
lean_inc_ref(v_mag_81_);
lean_dec_ref(v___y_77_);
v___y_71_ = v_mag_80_;
v___y_72_ = v_isNeg_79_;
v___y_73_ = v_mag_81_;
goto v___jp_70_;
}
else
{
lean_object* v_mag_82_; lean_object* v_mag_83_; 
v_mag_82_ = lean_ctor_get(v_a_54_, 0);
v_mag_83_ = lean_ctor_get(v___y_77_, 0);
lean_inc_ref(v_mag_83_);
lean_dec_ref(v___y_77_);
v___y_57_ = v_isNeg_78_;
v___y_58_ = v_mag_82_;
v___y_59_ = v_isNeg_79_;
v___y_60_ = v_mag_83_;
goto v___jp_56_;
}
}
else
{
uint8_t v_isNeg_84_; 
v_isNeg_84_ = lean_ctor_get_uint8(v_a_54_, sizeof(void*)*1);
if (v_isNeg_84_ == 0)
{
lean_object* v_mag_85_; lean_object* v_mag_86_; 
v_mag_85_ = lean_ctor_get(v_a_54_, 0);
v_mag_86_ = lean_ctor_get(v___y_77_, 0);
lean_inc_ref(v_mag_86_);
lean_dec_ref(v___y_77_);
v___y_57_ = v_isNeg_78_;
v___y_58_ = v_mag_85_;
v___y_59_ = v_isNeg_84_;
v___y_60_ = v_mag_86_;
goto v___jp_56_;
}
else
{
lean_object* v_mag_87_; lean_object* v_mag_88_; 
v_mag_87_ = lean_ctor_get(v_a_54_, 0);
v_mag_88_ = lean_ctor_get(v___y_77_, 0);
lean_inc_ref(v_mag_88_);
lean_dec_ref(v___y_77_);
v___y_71_ = v_mag_87_;
v___y_72_ = v_isNeg_84_;
v___y_73_ = v_mag_88_;
goto v___jp_70_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigInt_sub___boxed(lean_object* v_a_108_, lean_object* v_b_109_){
_start:
{
lean_object* v_res_110_; 
v_res_110_ = l_Lean_Runtime_Big_BigInt_sub(v_a_108_, v_b_109_);
lean_dec_ref(v_a_108_);
return v_res_110_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigInt_mul(lean_object* v_x_111_, lean_object* v_x_112_){
_start:
{
uint8_t v_isNeg_113_; lean_object* v_mag_114_; lean_object* v___x_116_; uint8_t v_isShared_117_; uint8_t v_isSharedCheck_135_; 
v_isNeg_113_ = lean_ctor_get_uint8(v_x_111_, sizeof(void*)*1);
v_mag_114_ = lean_ctor_get(v_x_111_, 0);
v_isSharedCheck_135_ = !lean_is_exclusive(v_x_111_);
if (v_isSharedCheck_135_ == 0)
{
v___x_116_ = v_x_111_;
v_isShared_117_ = v_isSharedCheck_135_;
goto v_resetjp_115_;
}
else
{
lean_inc(v_mag_114_);
lean_dec(v_x_111_);
v___x_116_ = lean_box(0);
v_isShared_117_ = v_isSharedCheck_135_;
goto v_resetjp_115_;
}
v_resetjp_115_:
{
uint8_t v_isNeg_118_; lean_object* v_mag_119_; lean_object* v___x_121_; uint8_t v_isShared_122_; uint8_t v_isSharedCheck_134_; 
v_isNeg_118_ = lean_ctor_get_uint8(v_x_112_, sizeof(void*)*1);
v_mag_119_ = lean_ctor_get(v_x_112_, 0);
v_isSharedCheck_134_ = !lean_is_exclusive(v_x_112_);
if (v_isSharedCheck_134_ == 0)
{
v___x_121_ = v_x_112_;
v_isShared_122_ = v_isSharedCheck_134_;
goto v_resetjp_120_;
}
else
{
lean_inc(v_mag_119_);
lean_dec(v_x_112_);
v___x_121_ = lean_box(0);
v_isShared_122_ = v_isSharedCheck_134_;
goto v_resetjp_120_;
}
v_resetjp_120_:
{
lean_object* v___x_123_; 
v___x_123_ = l_Lean_Runtime_Big_mul(v_mag_114_, v_mag_119_);
lean_dec_ref(v_mag_119_);
lean_dec_ref(v_mag_114_);
if (v_isNeg_118_ == 0)
{
if (v_isNeg_113_ == 0)
{
lean_del_object(v___x_121_);
goto v___jp_129_;
}
else
{
lean_del_object(v___x_116_);
goto v___jp_124_;
}
}
else
{
if (v_isNeg_113_ == 0)
{
lean_del_object(v___x_116_);
goto v___jp_124_;
}
else
{
lean_del_object(v___x_121_);
goto v___jp_129_;
}
}
v___jp_124_:
{
uint8_t v___x_125_; lean_object* v___x_127_; 
v___x_125_ = 1;
if (v_isShared_122_ == 0)
{
lean_ctor_set(v___x_121_, 0, v___x_123_);
v___x_127_ = v___x_121_;
goto v_reusejp_126_;
}
else
{
lean_object* v_reuseFailAlloc_128_; 
v_reuseFailAlloc_128_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_128_, 0, v___x_123_);
v___x_127_ = v_reuseFailAlloc_128_;
goto v_reusejp_126_;
}
v_reusejp_126_:
{
lean_ctor_set_uint8(v___x_127_, sizeof(void*)*1, v___x_125_);
return v___x_127_;
}
}
v___jp_129_:
{
uint8_t v___x_130_; lean_object* v___x_132_; 
v___x_130_ = 0;
if (v_isShared_117_ == 0)
{
lean_ctor_set(v___x_116_, 0, v___x_123_);
v___x_132_ = v___x_116_;
goto v_reusejp_131_;
}
else
{
lean_object* v_reuseFailAlloc_133_; 
v_reuseFailAlloc_133_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_133_, 0, v___x_123_);
v___x_132_ = v_reuseFailAlloc_133_;
goto v_reusejp_131_;
}
v_reusejp_131_:
{
lean_ctor_set_uint8(v___x_132_, sizeof(void*)*1, v___x_130_);
return v___x_132_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigInt_tdiv(lean_object* v_x_136_, lean_object* v_x_137_){
_start:
{
uint8_t v_isNeg_138_; lean_object* v_mag_139_; uint8_t v_isNeg_140_; lean_object* v_mag_141_; lean_object* v___x_143_; uint8_t v_isShared_144_; uint8_t v_isSharedCheck_156_; 
v_isNeg_138_ = lean_ctor_get_uint8(v_x_136_, sizeof(void*)*1);
v_mag_139_ = lean_ctor_get(v_x_136_, 0);
lean_inc_ref(v_mag_139_);
lean_dec_ref(v_x_136_);
v_isNeg_140_ = lean_ctor_get_uint8(v_x_137_, sizeof(void*)*1);
v_mag_141_ = lean_ctor_get(v_x_137_, 0);
v_isSharedCheck_156_ = !lean_is_exclusive(v_x_137_);
if (v_isSharedCheck_156_ == 0)
{
v___x_143_ = v_x_137_;
v_isShared_144_ = v_isSharedCheck_156_;
goto v_resetjp_142_;
}
else
{
lean_inc(v_mag_141_);
lean_dec(v_x_137_);
v___x_143_ = lean_box(0);
v_isShared_144_ = v_isSharedCheck_156_;
goto v_resetjp_142_;
}
v_resetjp_142_:
{
lean_object* v___x_145_; uint8_t v___y_147_; 
v___x_145_ = l_Lean_Runtime_Big_divMod(v_mag_139_, v_mag_141_);
if (v_isNeg_140_ == 0)
{
if (v_isNeg_138_ == 0)
{
goto v___jp_154_;
}
else
{
goto v___jp_152_;
}
}
else
{
if (v_isNeg_138_ == 0)
{
goto v___jp_152_;
}
else
{
goto v___jp_154_;
}
}
v___jp_146_:
{
lean_object* v_fst_148_; lean_object* v___x_150_; 
v_fst_148_ = lean_ctor_get(v___x_145_, 0);
lean_inc(v_fst_148_);
lean_dec_ref(v___x_145_);
if (v_isShared_144_ == 0)
{
lean_ctor_set(v___x_143_, 0, v_fst_148_);
v___x_150_ = v___x_143_;
goto v_reusejp_149_;
}
else
{
lean_object* v_reuseFailAlloc_151_; 
v_reuseFailAlloc_151_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_151_, 0, v_fst_148_);
v___x_150_ = v_reuseFailAlloc_151_;
goto v_reusejp_149_;
}
v_reusejp_149_:
{
lean_ctor_set_uint8(v___x_150_, sizeof(void*)*1, v___y_147_);
return v___x_150_;
}
}
v___jp_152_:
{
uint8_t v___x_153_; 
v___x_153_ = 1;
v___y_147_ = v___x_153_;
goto v___jp_146_;
}
v___jp_154_:
{
uint8_t v___x_155_; 
v___x_155_ = 0;
v___y_147_ = v___x_155_;
goto v___jp_146_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigInt_tmod(lean_object* v_x_157_, lean_object* v_x_158_){
_start:
{
uint8_t v_isNeg_159_; lean_object* v_mag_160_; lean_object* v_mag_161_; lean_object* v___x_163_; uint8_t v_isShared_164_; uint8_t v_isSharedCheck_170_; 
v_isNeg_159_ = lean_ctor_get_uint8(v_x_157_, sizeof(void*)*1);
v_mag_160_ = lean_ctor_get(v_x_157_, 0);
lean_inc_ref(v_mag_160_);
lean_dec_ref(v_x_157_);
v_mag_161_ = lean_ctor_get(v_x_158_, 0);
v_isSharedCheck_170_ = !lean_is_exclusive(v_x_158_);
if (v_isSharedCheck_170_ == 0)
{
v___x_163_ = v_x_158_;
v_isShared_164_ = v_isSharedCheck_170_;
goto v_resetjp_162_;
}
else
{
lean_inc(v_mag_161_);
lean_dec(v_x_158_);
v___x_163_ = lean_box(0);
v_isShared_164_ = v_isSharedCheck_170_;
goto v_resetjp_162_;
}
v_resetjp_162_:
{
lean_object* v___x_165_; lean_object* v_snd_166_; lean_object* v___x_168_; 
v___x_165_ = l_Lean_Runtime_Big_divMod(v_mag_160_, v_mag_161_);
v_snd_166_ = lean_ctor_get(v___x_165_, 1);
lean_inc(v_snd_166_);
lean_dec_ref(v___x_165_);
if (v_isShared_164_ == 0)
{
lean_ctor_set(v___x_163_, 0, v_snd_166_);
v___x_168_ = v___x_163_;
goto v_reusejp_167_;
}
else
{
lean_object* v_reuseFailAlloc_169_; 
v_reuseFailAlloc_169_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_169_, 0, v_snd_166_);
v___x_168_ = v_reuseFailAlloc_169_;
goto v_reusejp_167_;
}
v_reusejp_167_:
{
lean_ctor_set_uint8(v___x_168_, sizeof(void*)*1, v_isNeg_159_);
return v___x_168_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigInt_ediv(lean_object* v_x_171_, lean_object* v_x_172_){
_start:
{
uint8_t v_isNeg_173_; lean_object* v_mag_174_; lean_object* v___x_176_; uint8_t v_isShared_177_; uint8_t v_isSharedCheck_215_; 
v_isNeg_173_ = lean_ctor_get_uint8(v_x_171_, sizeof(void*)*1);
v_mag_174_ = lean_ctor_get(v_x_171_, 0);
v_isSharedCheck_215_ = !lean_is_exclusive(v_x_171_);
if (v_isSharedCheck_215_ == 0)
{
v___x_176_ = v_x_171_;
v_isShared_177_ = v_isSharedCheck_215_;
goto v_resetjp_175_;
}
else
{
lean_inc(v_mag_174_);
lean_dec(v_x_171_);
v___x_176_ = lean_box(0);
v_isShared_177_ = v_isSharedCheck_215_;
goto v_resetjp_175_;
}
v_resetjp_175_:
{
uint8_t v_isNeg_178_; lean_object* v_mag_179_; size_t v___x_180_; size_t v___x_181_; size_t v___x_182_; size_t v___x_183_; uint8_t v___x_184_; 
v_isNeg_178_ = lean_ctor_get_uint8(v_x_172_, sizeof(void*)*1);
v_mag_179_ = lean_ctor_get(v_x_172_, 0);
v___x_180_ = lean_sarray_size(v_mag_179_);
v___x_181_ = ((size_t)3ULL);
v___x_182_ = lean_usize_shift_right(v___x_180_, v___x_181_);
v___x_183_ = ((size_t)0ULL);
v___x_184_ = lean_usize_dec_eq(v___x_182_, v___x_183_);
if (v___x_184_ == 0)
{
lean_object* v___x_186_; uint8_t v_isShared_187_; uint8_t v_isSharedCheck_213_; 
lean_inc_ref(v_mag_179_);
v_isSharedCheck_213_ = !lean_is_exclusive(v_x_172_);
if (v_isSharedCheck_213_ == 0)
{
lean_object* v_unused_214_; 
v_unused_214_ = lean_ctor_get(v_x_172_, 0);
lean_dec(v_unused_214_);
v___x_186_ = v_x_172_;
v_isShared_187_ = v_isSharedCheck_213_;
goto v_resetjp_185_;
}
else
{
lean_dec(v_x_172_);
v___x_186_ = lean_box(0);
v_isShared_187_ = v_isSharedCheck_213_;
goto v_resetjp_185_;
}
v_resetjp_185_:
{
lean_object* v___x_188_; uint8_t v___y_190_; uint8_t v___y_198_; 
v___x_188_ = l_Lean_Runtime_Big_divMod(v_mag_174_, v_mag_179_);
if (v_isNeg_173_ == 0)
{
lean_del_object(v___x_176_);
v___y_198_ = v___x_184_;
goto v___jp_197_;
}
else
{
lean_object* v_fst_199_; lean_object* v_snd_200_; size_t v___x_201_; size_t v___x_202_; uint8_t v___x_203_; 
v_fst_199_ = lean_ctor_get(v___x_188_, 0);
v_snd_200_ = lean_ctor_get(v___x_188_, 1);
v___x_201_ = lean_sarray_size(v_snd_200_);
v___x_202_ = lean_usize_shift_right(v___x_201_, v___x_181_);
v___x_203_ = lean_usize_dec_eq(v___x_202_, v___x_183_);
if (v___x_203_ == 0)
{
uint64_t v___x_204_; lean_object* v___x_205_; lean_object* v___x_206_; 
lean_inc(v_fst_199_);
lean_dec_ref(v___x_188_);
lean_del_object(v___x_186_);
v___x_204_ = 1ULL;
v___x_205_ = l_Lean_Runtime_Big_ofUInt64(v___x_204_);
v___x_206_ = l_Lean_Runtime_Big_add(v_fst_199_, v___x_205_);
lean_dec_ref(v___x_205_);
lean_dec(v_fst_199_);
if (v_isNeg_178_ == 0)
{
lean_object* v___x_208_; 
if (v_isShared_177_ == 0)
{
lean_ctor_set(v___x_176_, 0, v___x_206_);
v___x_208_ = v___x_176_;
goto v_reusejp_207_;
}
else
{
lean_object* v_reuseFailAlloc_209_; 
v_reuseFailAlloc_209_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_209_, 0, v___x_206_);
lean_ctor_set_uint8(v_reuseFailAlloc_209_, sizeof(void*)*1, v_isNeg_173_);
v___x_208_ = v_reuseFailAlloc_209_;
goto v_reusejp_207_;
}
v_reusejp_207_:
{
return v___x_208_;
}
}
else
{
lean_object* v___x_211_; 
if (v_isShared_177_ == 0)
{
lean_ctor_set(v___x_176_, 0, v___x_206_);
v___x_211_ = v___x_176_;
goto v_reusejp_210_;
}
else
{
lean_object* v_reuseFailAlloc_212_; 
v_reuseFailAlloc_212_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_212_, 0, v___x_206_);
v___x_211_ = v_reuseFailAlloc_212_;
goto v_reusejp_210_;
}
v_reusejp_210_:
{
lean_ctor_set_uint8(v___x_211_, sizeof(void*)*1, v___x_184_);
return v___x_211_;
}
}
}
else
{
lean_del_object(v___x_176_);
v___y_198_ = v___x_184_;
goto v___jp_197_;
}
}
v___jp_189_:
{
lean_object* v_fst_191_; lean_object* v___x_193_; 
v_fst_191_ = lean_ctor_get(v___x_188_, 0);
lean_inc(v_fst_191_);
lean_dec_ref(v___x_188_);
if (v_isShared_187_ == 0)
{
lean_ctor_set(v___x_186_, 0, v_fst_191_);
v___x_193_ = v___x_186_;
goto v_reusejp_192_;
}
else
{
lean_object* v_reuseFailAlloc_194_; 
v_reuseFailAlloc_194_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_194_, 0, v_fst_191_);
v___x_193_ = v_reuseFailAlloc_194_;
goto v_reusejp_192_;
}
v_reusejp_192_:
{
lean_ctor_set_uint8(v___x_193_, sizeof(void*)*1, v___y_190_);
return v___x_193_;
}
}
v___jp_195_:
{
uint8_t v___x_196_; 
v___x_196_ = 1;
v___y_190_ = v___x_196_;
goto v___jp_189_;
}
v___jp_197_:
{
if (v_isNeg_178_ == 0)
{
if (v_isNeg_173_ == 0)
{
v___y_190_ = v___y_198_;
goto v___jp_189_;
}
else
{
goto v___jp_195_;
}
}
else
{
if (v_isNeg_173_ == 0)
{
goto v___jp_195_;
}
else
{
v___y_190_ = v___y_198_;
goto v___jp_189_;
}
}
}
}
}
else
{
lean_del_object(v___x_176_);
lean_dec_ref(v_mag_174_);
return v_x_172_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigInt_emod(lean_object* v_x_216_, lean_object* v_x_217_){
_start:
{
uint8_t v_isNeg_218_; lean_object* v_mag_219_; lean_object* v_mag_220_; lean_object* v___x_222_; uint8_t v_isShared_223_; uint8_t v_isSharedCheck_245_; 
v_isNeg_218_ = lean_ctor_get_uint8(v_x_216_, sizeof(void*)*1);
v_mag_219_ = lean_ctor_get(v_x_216_, 0);
v_mag_220_ = lean_ctor_get(v_x_217_, 0);
v_isSharedCheck_245_ = !lean_is_exclusive(v_x_217_);
if (v_isSharedCheck_245_ == 0)
{
v___x_222_ = v_x_217_;
v_isShared_223_ = v_isSharedCheck_245_;
goto v_resetjp_221_;
}
else
{
lean_inc(v_mag_220_);
lean_dec(v_x_217_);
v___x_222_ = lean_box(0);
v_isShared_223_ = v_isSharedCheck_245_;
goto v_resetjp_221_;
}
v_resetjp_221_:
{
size_t v___x_224_; size_t v___x_225_; size_t v___x_226_; size_t v___x_227_; uint8_t v___x_228_; 
v___x_224_ = lean_sarray_size(v_mag_220_);
v___x_225_ = ((size_t)3ULL);
v___x_226_ = lean_usize_shift_right(v___x_224_, v___x_225_);
v___x_227_ = ((size_t)0ULL);
v___x_228_ = lean_usize_dec_eq(v___x_226_, v___x_227_);
if (v___x_228_ == 0)
{
lean_object* v___x_229_; 
lean_inc_ref(v_mag_219_);
lean_dec_ref(v_x_216_);
lean_inc_ref(v_mag_220_);
v___x_229_ = l_Lean_Runtime_Big_divMod(v_mag_219_, v_mag_220_);
if (v_isNeg_218_ == 0)
{
lean_object* v_snd_230_; lean_object* v___x_232_; 
lean_dec_ref(v_mag_220_);
v_snd_230_ = lean_ctor_get(v___x_229_, 1);
lean_inc(v_snd_230_);
lean_dec_ref(v___x_229_);
if (v_isShared_223_ == 0)
{
lean_ctor_set(v___x_222_, 0, v_snd_230_);
v___x_232_ = v___x_222_;
goto v_reusejp_231_;
}
else
{
lean_object* v_reuseFailAlloc_233_; 
v_reuseFailAlloc_233_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_233_, 0, v_snd_230_);
v___x_232_ = v_reuseFailAlloc_233_;
goto v_reusejp_231_;
}
v_reusejp_231_:
{
lean_ctor_set_uint8(v___x_232_, sizeof(void*)*1, v___x_228_);
return v___x_232_;
}
}
else
{
lean_object* v_snd_234_; size_t v___x_235_; size_t v___x_236_; uint8_t v___x_237_; 
v_snd_234_ = lean_ctor_get(v___x_229_, 1);
lean_inc(v_snd_234_);
lean_dec_ref(v___x_229_);
v___x_235_ = lean_sarray_size(v_snd_234_);
v___x_236_ = lean_usize_shift_right(v___x_235_, v___x_225_);
v___x_237_ = lean_usize_dec_eq(v___x_236_, v___x_227_);
if (v___x_237_ == 0)
{
lean_object* v___x_238_; lean_object* v___x_240_; 
v___x_238_ = l_Lean_Runtime_Big_sub(v_mag_220_, v_snd_234_);
lean_dec(v_snd_234_);
lean_dec_ref(v_mag_220_);
if (v_isShared_223_ == 0)
{
lean_ctor_set(v___x_222_, 0, v___x_238_);
v___x_240_ = v___x_222_;
goto v_reusejp_239_;
}
else
{
lean_object* v_reuseFailAlloc_241_; 
v_reuseFailAlloc_241_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_241_, 0, v___x_238_);
v___x_240_ = v_reuseFailAlloc_241_;
goto v_reusejp_239_;
}
v_reusejp_239_:
{
lean_ctor_set_uint8(v___x_240_, sizeof(void*)*1, v___x_228_);
return v___x_240_;
}
}
else
{
lean_object* v___x_243_; 
lean_dec_ref(v_mag_220_);
if (v_isShared_223_ == 0)
{
lean_ctor_set(v___x_222_, 0, v_snd_234_);
v___x_243_ = v___x_222_;
goto v_reusejp_242_;
}
else
{
lean_object* v_reuseFailAlloc_244_; 
v_reuseFailAlloc_244_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_244_, 0, v_snd_234_);
v___x_243_ = v_reuseFailAlloc_244_;
goto v_reusejp_242_;
}
v_reusejp_242_:
{
lean_ctor_set_uint8(v___x_243_, sizeof(void*)*1, v___x_228_);
return v___x_243_;
}
}
}
}
else
{
lean_del_object(v___x_222_);
lean_dec_ref(v_mag_220_);
return v_x_216_;
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_Runtime_Big_BigInt_cmp(lean_object* v_x_246_, lean_object* v_x_247_){
_start:
{
uint8_t v_isNeg_248_; lean_object* v_mag_249_; uint8_t v_isNeg_253_; lean_object* v_mag_254_; 
v_isNeg_248_ = lean_ctor_get_uint8(v_x_246_, sizeof(void*)*1);
v_mag_249_ = lean_ctor_get(v_x_246_, 0);
v_isNeg_253_ = lean_ctor_get_uint8(v_x_247_, sizeof(void*)*1);
v_mag_254_ = lean_ctor_get(v_x_247_, 0);
if (v_isNeg_253_ == 0)
{
if (v_isNeg_248_ == 0)
{
goto v___jp_265_;
}
else
{
goto v___jp_255_;
}
}
else
{
if (v_isNeg_248_ == 0)
{
goto v___jp_255_;
}
else
{
goto v___jp_265_;
}
}
v___jp_250_:
{
if (v_isNeg_248_ == 0)
{
uint8_t v___x_251_; 
v___x_251_ = 2;
return v___x_251_;
}
else
{
uint8_t v___x_252_; 
v___x_252_ = 0;
return v___x_252_;
}
}
v___jp_255_:
{
size_t v___x_256_; size_t v___x_257_; size_t v___x_258_; size_t v___x_259_; uint8_t v___x_260_; 
v___x_256_ = lean_sarray_size(v_mag_249_);
v___x_257_ = ((size_t)3ULL);
v___x_258_ = lean_usize_shift_right(v___x_256_, v___x_257_);
v___x_259_ = ((size_t)0ULL);
v___x_260_ = lean_usize_dec_eq(v___x_258_, v___x_259_);
if (v___x_260_ == 0)
{
goto v___jp_250_;
}
else
{
size_t v___x_261_; size_t v___x_262_; uint8_t v___x_263_; 
v___x_261_ = lean_sarray_size(v_mag_254_);
v___x_262_ = lean_usize_shift_right(v___x_261_, v___x_257_);
v___x_263_ = lean_usize_dec_eq(v___x_262_, v___x_259_);
if (v___x_263_ == 0)
{
goto v___jp_250_;
}
else
{
uint8_t v___x_264_; 
v___x_264_ = 1;
return v___x_264_;
}
}
}
v___jp_265_:
{
if (v_isNeg_248_ == 0)
{
uint8_t v___x_266_; 
v___x_266_ = l_Lean_Runtime_Big_cmp(v_mag_249_, v_mag_254_);
return v___x_266_;
}
else
{
uint8_t v___x_267_; 
v___x_267_ = l_Lean_Runtime_Big_cmp(v_mag_254_, v_mag_249_);
return v___x_267_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigInt_cmp___boxed(lean_object* v_x_268_, lean_object* v_x_269_){
_start:
{
uint8_t v_res_270_; lean_object* v_r_271_; 
v_res_270_ = l_Lean_Runtime_Big_BigInt_cmp(v_x_268_, v_x_269_);
lean_dec_ref(v_x_269_);
lean_dec_ref(v_x_268_);
v_r_271_ = lean_box(v_res_270_);
return v_r_271_;
}
}
LEAN_EXPORT uint64_t l_Lean_Runtime_Big_BigInt_low64(lean_object* v_x_272_){
_start:
{
uint8_t v_isNeg_273_; 
v_isNeg_273_ = lean_ctor_get_uint8(v_x_272_, sizeof(void*)*1);
if (v_isNeg_273_ == 0)
{
lean_object* v_mag_274_; uint64_t v___x_275_; 
v_mag_274_ = lean_ctor_get(v_x_272_, 0);
v___x_275_ = l_Lean_Runtime_Big_low64(v_mag_274_);
return v___x_275_;
}
else
{
lean_object* v_mag_276_; uint64_t v___x_277_; uint64_t v___x_278_; uint64_t v___x_279_; 
v_mag_276_ = lean_ctor_get(v_x_272_, 0);
v___x_277_ = 0ULL;
v___x_278_ = l_Lean_Runtime_Big_low64(v_mag_276_);
v___x_279_ = lean_uint64_sub(v___x_277_, v___x_278_);
return v___x_279_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_BigInt_low64___boxed(lean_object* v_x_280_){
_start:
{
uint64_t v_res_281_; lean_object* v_r_282_; 
v_res_281_ = l_Lean_Runtime_Big_BigInt_low64(v_x_280_);
lean_dec_ref(v_x_280_);
v_r_282_ = lean_box_uint64(v_res_281_);
return v_r_282_;
}
}
lean_object* runtime_initialize_Init_Data_Nat_Big_Div(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_Nat_Big_Int(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Nat_Big_Div(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_Nat_Big_Int(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Nat_Big_Div(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_Nat_Big_Int(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Nat_Big_Div(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Big_Int(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_Nat_Big_Int(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_Nat_Big_Int(builtin);
}
#ifdef __cplusplus
}
#endif
