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
size_t lean_sarray_size(lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Nat_Big_divMod(lean_object*, lean_object*);
lean_object* l_Nat_Big_ofUInt64(uint64_t);
lean_object* l_Nat_Big_add(lean_object*, lean_object*);
uint8_t l_Nat_Big_cmp(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Nat_Big_sub(lean_object*, lean_object*);
lean_object* l_Nat_Big_mul(lean_object*, lean_object*);
uint64_t l_Nat_Big_low64(lean_object*);
uint64_t lean_uint64_sub(uint64_t, uint64_t);
LEAN_EXPORT lean_object* l_Nat_Big_BigInt_neg(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_BigInt_add(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_BigInt_sub(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_BigInt_sub___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_BigInt_mul(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_BigInt_mul___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_BigInt_tdiv(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_BigInt_tmod(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_BigInt_ediv(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_BigInt_emod(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_Big_BigInt_cmp(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_BigInt_cmp___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Nat_Big_BigInt_low64(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_BigInt_low64___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_BigInt_neg(lean_object* v_x_1_){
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
LEAN_EXPORT lean_object* l_Nat_Big_BigInt_add(lean_object* v_x_21_, lean_object* v_x_22_){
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
v___x_34_ = l_Nat_Big_add(v_mag_24_, v_mag_29_);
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
v___x_39_ = l_Nat_Big_cmp(v_mag_24_, v_mag_29_);
v___x_40_ = lean_box(v___x_39_);
v___x_41_ = lean_obj_tag_nat(v___x_40_);
lean_dec(v___x_40_);
v___x_42_ = lean_unsigned_to_nat(0u);
v___x_43_ = lean_nat_dec_eq(v___x_41_, v___x_42_);
if (v___x_43_ == 0)
{
lean_object* v___x_44_; lean_object* v___x_46_; 
v___x_44_ = l_Nat_Big_sub(v_mag_24_, v_mag_29_);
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
v___x_48_ = l_Nat_Big_sub(v_mag_29_, v_mag_24_);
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
LEAN_EXPORT lean_object* l_Nat_Big_BigInt_sub(lean_object* v_a_54_, lean_object* v_b_55_){
_start:
{
lean_object* v___y_57_; uint8_t v___y_58_; lean_object* v___y_59_; uint8_t v___y_60_; lean_object* v___y_71_; lean_object* v___y_72_; uint8_t v___y_73_; lean_object* v___y_77_; uint8_t v_isNeg_89_; 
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
v___x_61_ = l_Nat_Big_cmp(v___y_59_, v___y_57_);
v___x_62_ = lean_box(v___x_61_);
v___x_63_ = lean_obj_tag_nat(v___x_62_);
lean_dec(v___x_62_);
v___x_64_ = lean_unsigned_to_nat(0u);
v___x_65_ = lean_nat_dec_eq(v___x_63_, v___x_64_);
if (v___x_65_ == 0)
{
lean_object* v___x_66_; lean_object* v___x_67_; 
v___x_66_ = l_Nat_Big_sub(v___y_59_, v___y_57_);
lean_dec_ref(v___y_57_);
v___x_67_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_67_, 0, v___x_66_);
lean_ctor_set_uint8(v___x_67_, sizeof(void*)*1, v___y_60_);
return v___x_67_;
}
else
{
lean_object* v___x_68_; lean_object* v___x_69_; 
v___x_68_ = l_Nat_Big_sub(v___y_57_, v___y_59_);
lean_dec_ref(v___y_57_);
v___x_69_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_69_, 0, v___x_68_);
lean_ctor_set_uint8(v___x_69_, sizeof(void*)*1, v___y_58_);
return v___x_69_;
}
}
v___jp_70_:
{
lean_object* v___x_74_; lean_object* v___x_75_; 
v___x_74_ = l_Nat_Big_add(v___y_72_, v___y_71_);
lean_dec_ref(v___y_71_);
v___x_75_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_75_, 0, v___x_74_);
lean_ctor_set_uint8(v___x_75_, sizeof(void*)*1, v___y_73_);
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
v___y_71_ = v_mag_81_;
v___y_72_ = v_mag_80_;
v___y_73_ = v_isNeg_79_;
goto v___jp_70_;
}
else
{
lean_object* v_mag_82_; lean_object* v_mag_83_; 
v_mag_82_ = lean_ctor_get(v_a_54_, 0);
v_mag_83_ = lean_ctor_get(v___y_77_, 0);
lean_inc_ref(v_mag_83_);
lean_dec_ref(v___y_77_);
v___y_57_ = v_mag_83_;
v___y_58_ = v_isNeg_78_;
v___y_59_ = v_mag_82_;
v___y_60_ = v_isNeg_79_;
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
v___y_57_ = v_mag_86_;
v___y_58_ = v_isNeg_78_;
v___y_59_ = v_mag_85_;
v___y_60_ = v_isNeg_84_;
goto v___jp_56_;
}
else
{
lean_object* v_mag_87_; lean_object* v_mag_88_; 
v_mag_87_ = lean_ctor_get(v_a_54_, 0);
v_mag_88_ = lean_ctor_get(v___y_77_, 0);
lean_inc_ref(v_mag_88_);
lean_dec_ref(v___y_77_);
v___y_71_ = v_mag_88_;
v___y_72_ = v_mag_87_;
v___y_73_ = v_isNeg_84_;
goto v___jp_70_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_BigInt_sub___boxed(lean_object* v_a_108_, lean_object* v_b_109_){
_start:
{
lean_object* v_res_110_; 
v_res_110_ = l_Nat_Big_BigInt_sub(v_a_108_, v_b_109_);
lean_dec_ref(v_a_108_);
return v_res_110_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_BigInt_mul(lean_object* v_x_111_, lean_object* v_x_112_){
_start:
{
uint8_t v_isNeg_113_; lean_object* v_mag_114_; uint8_t v_isNeg_115_; lean_object* v_mag_116_; lean_object* v___x_118_; uint8_t v_isShared_119_; uint8_t v_isSharedCheck_130_; 
v_isNeg_113_ = lean_ctor_get_uint8(v_x_111_, sizeof(void*)*1);
v_mag_114_ = lean_ctor_get(v_x_111_, 0);
v_isNeg_115_ = lean_ctor_get_uint8(v_x_112_, sizeof(void*)*1);
v_mag_116_ = lean_ctor_get(v_x_112_, 0);
v_isSharedCheck_130_ = !lean_is_exclusive(v_x_112_);
if (v_isSharedCheck_130_ == 0)
{
v___x_118_ = v_x_112_;
v_isShared_119_ = v_isSharedCheck_130_;
goto v_resetjp_117_;
}
else
{
lean_inc(v_mag_116_);
lean_dec(v_x_112_);
v___x_118_ = lean_box(0);
v_isShared_119_ = v_isSharedCheck_130_;
goto v_resetjp_117_;
}
v_resetjp_117_:
{
uint8_t v___y_121_; 
if (v_isNeg_115_ == 0)
{
if (v_isNeg_113_ == 0)
{
goto v___jp_128_;
}
else
{
goto v___jp_126_;
}
}
else
{
if (v_isNeg_113_ == 0)
{
goto v___jp_126_;
}
else
{
goto v___jp_128_;
}
}
v___jp_120_:
{
lean_object* v___x_122_; lean_object* v___x_124_; 
v___x_122_ = l_Nat_Big_mul(v_mag_114_, v_mag_116_);
lean_dec_ref(v_mag_116_);
if (v_isShared_119_ == 0)
{
lean_ctor_set(v___x_118_, 0, v___x_122_);
v___x_124_ = v___x_118_;
goto v_reusejp_123_;
}
else
{
lean_object* v_reuseFailAlloc_125_; 
v_reuseFailAlloc_125_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_125_, 0, v___x_122_);
v___x_124_ = v_reuseFailAlloc_125_;
goto v_reusejp_123_;
}
v_reusejp_123_:
{
lean_ctor_set_uint8(v___x_124_, sizeof(void*)*1, v___y_121_);
return v___x_124_;
}
}
v___jp_126_:
{
uint8_t v___x_127_; 
v___x_127_ = 1;
v___y_121_ = v___x_127_;
goto v___jp_120_;
}
v___jp_128_:
{
uint8_t v___x_129_; 
v___x_129_ = 0;
v___y_121_ = v___x_129_;
goto v___jp_120_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_BigInt_mul___boxed(lean_object* v_x_131_, lean_object* v_x_132_){
_start:
{
lean_object* v_res_133_; 
v_res_133_ = l_Nat_Big_BigInt_mul(v_x_131_, v_x_132_);
lean_dec_ref(v_x_131_);
return v_res_133_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_BigInt_tdiv(lean_object* v_x_134_, lean_object* v_x_135_){
_start:
{
uint8_t v_isNeg_136_; lean_object* v_mag_137_; uint8_t v_isNeg_138_; lean_object* v_mag_139_; lean_object* v___x_141_; uint8_t v_isShared_142_; uint8_t v_isSharedCheck_154_; 
v_isNeg_136_ = lean_ctor_get_uint8(v_x_134_, sizeof(void*)*1);
v_mag_137_ = lean_ctor_get(v_x_134_, 0);
lean_inc_ref(v_mag_137_);
lean_dec_ref(v_x_134_);
v_isNeg_138_ = lean_ctor_get_uint8(v_x_135_, sizeof(void*)*1);
v_mag_139_ = lean_ctor_get(v_x_135_, 0);
v_isSharedCheck_154_ = !lean_is_exclusive(v_x_135_);
if (v_isSharedCheck_154_ == 0)
{
v___x_141_ = v_x_135_;
v_isShared_142_ = v_isSharedCheck_154_;
goto v_resetjp_140_;
}
else
{
lean_inc(v_mag_139_);
lean_dec(v_x_135_);
v___x_141_ = lean_box(0);
v_isShared_142_ = v_isSharedCheck_154_;
goto v_resetjp_140_;
}
v_resetjp_140_:
{
uint8_t v___y_144_; 
if (v_isNeg_138_ == 0)
{
if (v_isNeg_136_ == 0)
{
goto v___jp_152_;
}
else
{
goto v___jp_150_;
}
}
else
{
if (v_isNeg_136_ == 0)
{
goto v___jp_150_;
}
else
{
goto v___jp_152_;
}
}
v___jp_143_:
{
lean_object* v___x_145_; lean_object* v_fst_146_; lean_object* v___x_148_; 
v___x_145_ = l_Nat_Big_divMod(v_mag_137_, v_mag_139_);
v_fst_146_ = lean_ctor_get(v___x_145_, 0);
lean_inc(v_fst_146_);
lean_dec_ref(v___x_145_);
if (v_isShared_142_ == 0)
{
lean_ctor_set(v___x_141_, 0, v_fst_146_);
v___x_148_ = v___x_141_;
goto v_reusejp_147_;
}
else
{
lean_object* v_reuseFailAlloc_149_; 
v_reuseFailAlloc_149_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_149_, 0, v_fst_146_);
v___x_148_ = v_reuseFailAlloc_149_;
goto v_reusejp_147_;
}
v_reusejp_147_:
{
lean_ctor_set_uint8(v___x_148_, sizeof(void*)*1, v___y_144_);
return v___x_148_;
}
}
v___jp_150_:
{
uint8_t v___x_151_; 
v___x_151_ = 1;
v___y_144_ = v___x_151_;
goto v___jp_143_;
}
v___jp_152_:
{
uint8_t v___x_153_; 
v___x_153_ = 0;
v___y_144_ = v___x_153_;
goto v___jp_143_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_BigInt_tmod(lean_object* v_x_155_, lean_object* v_x_156_){
_start:
{
uint8_t v_isNeg_157_; lean_object* v_mag_158_; lean_object* v_mag_159_; lean_object* v___x_161_; uint8_t v_isShared_162_; uint8_t v_isSharedCheck_168_; 
v_isNeg_157_ = lean_ctor_get_uint8(v_x_155_, sizeof(void*)*1);
v_mag_158_ = lean_ctor_get(v_x_155_, 0);
lean_inc_ref(v_mag_158_);
lean_dec_ref(v_x_155_);
v_mag_159_ = lean_ctor_get(v_x_156_, 0);
v_isSharedCheck_168_ = !lean_is_exclusive(v_x_156_);
if (v_isSharedCheck_168_ == 0)
{
v___x_161_ = v_x_156_;
v_isShared_162_ = v_isSharedCheck_168_;
goto v_resetjp_160_;
}
else
{
lean_inc(v_mag_159_);
lean_dec(v_x_156_);
v___x_161_ = lean_box(0);
v_isShared_162_ = v_isSharedCheck_168_;
goto v_resetjp_160_;
}
v_resetjp_160_:
{
lean_object* v___x_163_; lean_object* v_snd_164_; lean_object* v___x_166_; 
v___x_163_ = l_Nat_Big_divMod(v_mag_158_, v_mag_159_);
v_snd_164_ = lean_ctor_get(v___x_163_, 1);
lean_inc(v_snd_164_);
lean_dec_ref(v___x_163_);
if (v_isShared_162_ == 0)
{
lean_ctor_set(v___x_161_, 0, v_snd_164_);
v___x_166_ = v___x_161_;
goto v_reusejp_165_;
}
else
{
lean_object* v_reuseFailAlloc_167_; 
v_reuseFailAlloc_167_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_167_, 0, v_snd_164_);
v___x_166_ = v_reuseFailAlloc_167_;
goto v_reusejp_165_;
}
v_reusejp_165_:
{
lean_ctor_set_uint8(v___x_166_, sizeof(void*)*1, v_isNeg_157_);
return v___x_166_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_BigInt_ediv(lean_object* v_x_169_, lean_object* v_x_170_){
_start:
{
uint8_t v_isNeg_171_; lean_object* v_mag_172_; lean_object* v___x_174_; uint8_t v_isShared_175_; uint8_t v_isSharedCheck_212_; 
v_isNeg_171_ = lean_ctor_get_uint8(v_x_169_, sizeof(void*)*1);
v_mag_172_ = lean_ctor_get(v_x_169_, 0);
v_isSharedCheck_212_ = !lean_is_exclusive(v_x_169_);
if (v_isSharedCheck_212_ == 0)
{
v___x_174_ = v_x_169_;
v_isShared_175_ = v_isSharedCheck_212_;
goto v_resetjp_173_;
}
else
{
lean_inc(v_mag_172_);
lean_dec(v_x_169_);
v___x_174_ = lean_box(0);
v_isShared_175_ = v_isSharedCheck_212_;
goto v_resetjp_173_;
}
v_resetjp_173_:
{
uint8_t v_isNeg_176_; lean_object* v_mag_177_; size_t v___x_178_; size_t v___x_179_; size_t v___x_180_; size_t v___x_181_; uint8_t v___x_182_; 
v_isNeg_176_ = lean_ctor_get_uint8(v_x_170_, sizeof(void*)*1);
v_mag_177_ = lean_ctor_get(v_x_170_, 0);
v___x_178_ = lean_sarray_size(v_mag_177_);
v___x_179_ = ((size_t)3ULL);
v___x_180_ = lean_usize_shift_right(v___x_178_, v___x_179_);
v___x_181_ = ((size_t)0ULL);
v___x_182_ = lean_usize_dec_eq(v___x_180_, v___x_181_);
if (v___x_182_ == 0)
{
lean_object* v___x_184_; uint8_t v_isShared_185_; uint8_t v_isSharedCheck_210_; 
lean_inc_ref(v_mag_177_);
v_isSharedCheck_210_ = !lean_is_exclusive(v_x_170_);
if (v_isSharedCheck_210_ == 0)
{
lean_object* v_unused_211_; 
v_unused_211_ = lean_ctor_get(v_x_170_, 0);
lean_dec(v_unused_211_);
v___x_184_ = v_x_170_;
v_isShared_185_ = v_isSharedCheck_210_;
goto v_resetjp_183_;
}
else
{
lean_dec(v_x_170_);
v___x_184_ = lean_box(0);
v_isShared_185_ = v_isSharedCheck_210_;
goto v_resetjp_183_;
}
v_resetjp_183_:
{
lean_object* v_p_186_; uint8_t v___y_188_; uint8_t v___y_196_; 
v_p_186_ = l_Nat_Big_divMod(v_mag_172_, v_mag_177_);
if (v_isNeg_171_ == 0)
{
lean_del_object(v___x_174_);
v___y_196_ = v___x_182_;
goto v___jp_195_;
}
else
{
lean_object* v_fst_197_; lean_object* v_snd_198_; uint8_t v___y_200_; size_t v___x_207_; size_t v___x_208_; uint8_t v___x_209_; 
v_fst_197_ = lean_ctor_get(v_p_186_, 0);
v_snd_198_ = lean_ctor_get(v_p_186_, 1);
v___x_207_ = lean_sarray_size(v_snd_198_);
v___x_208_ = lean_usize_shift_right(v___x_207_, v___x_179_);
v___x_209_ = lean_usize_dec_eq(v___x_208_, v___x_181_);
if (v___x_209_ == 0)
{
lean_inc(v_fst_197_);
lean_dec_ref(v_p_186_);
lean_del_object(v___x_184_);
if (v_isNeg_176_ == 0)
{
v___y_200_ = v_isNeg_171_;
goto v___jp_199_;
}
else
{
v___y_200_ = v___x_182_;
goto v___jp_199_;
}
}
else
{
lean_del_object(v___x_174_);
v___y_196_ = v___x_182_;
goto v___jp_195_;
}
v___jp_199_:
{
uint64_t v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; lean_object* v___x_205_; 
v___x_201_ = 1ULL;
v___x_202_ = l_Nat_Big_ofUInt64(v___x_201_);
v___x_203_ = l_Nat_Big_add(v_fst_197_, v___x_202_);
lean_dec_ref(v___x_202_);
lean_dec(v_fst_197_);
if (v_isShared_175_ == 0)
{
lean_ctor_set(v___x_174_, 0, v___x_203_);
v___x_205_ = v___x_174_;
goto v_reusejp_204_;
}
else
{
lean_object* v_reuseFailAlloc_206_; 
v_reuseFailAlloc_206_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_206_, 0, v___x_203_);
v___x_205_ = v_reuseFailAlloc_206_;
goto v_reusejp_204_;
}
v_reusejp_204_:
{
lean_ctor_set_uint8(v___x_205_, sizeof(void*)*1, v___y_200_);
return v___x_205_;
}
}
}
v___jp_187_:
{
lean_object* v_fst_189_; lean_object* v___x_191_; 
v_fst_189_ = lean_ctor_get(v_p_186_, 0);
lean_inc(v_fst_189_);
lean_dec_ref(v_p_186_);
if (v_isShared_185_ == 0)
{
lean_ctor_set(v___x_184_, 0, v_fst_189_);
v___x_191_ = v___x_184_;
goto v_reusejp_190_;
}
else
{
lean_object* v_reuseFailAlloc_192_; 
v_reuseFailAlloc_192_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_192_, 0, v_fst_189_);
v___x_191_ = v_reuseFailAlloc_192_;
goto v_reusejp_190_;
}
v_reusejp_190_:
{
lean_ctor_set_uint8(v___x_191_, sizeof(void*)*1, v___y_188_);
return v___x_191_;
}
}
v___jp_193_:
{
uint8_t v___x_194_; 
v___x_194_ = 1;
v___y_188_ = v___x_194_;
goto v___jp_187_;
}
v___jp_195_:
{
if (v_isNeg_176_ == 0)
{
if (v_isNeg_171_ == 0)
{
v___y_188_ = v___y_196_;
goto v___jp_187_;
}
else
{
goto v___jp_193_;
}
}
else
{
if (v_isNeg_171_ == 0)
{
goto v___jp_193_;
}
else
{
v___y_188_ = v___y_196_;
goto v___jp_187_;
}
}
}
}
}
else
{
lean_del_object(v___x_174_);
lean_dec_ref(v_mag_172_);
return v_x_170_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_BigInt_emod(lean_object* v_x_213_, lean_object* v_x_214_){
_start:
{
uint8_t v_isNeg_215_; lean_object* v_mag_216_; lean_object* v_mag_217_; lean_object* v___x_219_; uint8_t v_isShared_220_; uint8_t v_isSharedCheck_242_; 
v_isNeg_215_ = lean_ctor_get_uint8(v_x_213_, sizeof(void*)*1);
v_mag_216_ = lean_ctor_get(v_x_213_, 0);
v_mag_217_ = lean_ctor_get(v_x_214_, 0);
v_isSharedCheck_242_ = !lean_is_exclusive(v_x_214_);
if (v_isSharedCheck_242_ == 0)
{
v___x_219_ = v_x_214_;
v_isShared_220_ = v_isSharedCheck_242_;
goto v_resetjp_218_;
}
else
{
lean_inc(v_mag_217_);
lean_dec(v_x_214_);
v___x_219_ = lean_box(0);
v_isShared_220_ = v_isSharedCheck_242_;
goto v_resetjp_218_;
}
v_resetjp_218_:
{
size_t v___x_221_; size_t v___x_222_; size_t v___x_223_; size_t v___x_224_; uint8_t v___x_225_; 
v___x_221_ = lean_sarray_size(v_mag_217_);
v___x_222_ = ((size_t)3ULL);
v___x_223_ = lean_usize_shift_right(v___x_221_, v___x_222_);
v___x_224_ = ((size_t)0ULL);
v___x_225_ = lean_usize_dec_eq(v___x_223_, v___x_224_);
if (v___x_225_ == 0)
{
lean_object* v___x_226_; 
lean_inc_ref(v_mag_216_);
lean_dec_ref(v_x_213_);
lean_inc_ref(v_mag_217_);
v___x_226_ = l_Nat_Big_divMod(v_mag_216_, v_mag_217_);
if (v_isNeg_215_ == 0)
{
lean_object* v_snd_227_; lean_object* v___x_229_; 
lean_dec_ref(v_mag_217_);
v_snd_227_ = lean_ctor_get(v___x_226_, 1);
lean_inc(v_snd_227_);
lean_dec_ref(v___x_226_);
if (v_isShared_220_ == 0)
{
lean_ctor_set(v___x_219_, 0, v_snd_227_);
v___x_229_ = v___x_219_;
goto v_reusejp_228_;
}
else
{
lean_object* v_reuseFailAlloc_230_; 
v_reuseFailAlloc_230_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_230_, 0, v_snd_227_);
v___x_229_ = v_reuseFailAlloc_230_;
goto v_reusejp_228_;
}
v_reusejp_228_:
{
lean_ctor_set_uint8(v___x_229_, sizeof(void*)*1, v___x_225_);
return v___x_229_;
}
}
else
{
lean_object* v_snd_231_; size_t v___x_232_; size_t v___x_233_; uint8_t v___x_234_; 
v_snd_231_ = lean_ctor_get(v___x_226_, 1);
lean_inc(v_snd_231_);
lean_dec_ref(v___x_226_);
v___x_232_ = lean_sarray_size(v_snd_231_);
v___x_233_ = lean_usize_shift_right(v___x_232_, v___x_222_);
v___x_234_ = lean_usize_dec_eq(v___x_233_, v___x_224_);
if (v___x_234_ == 0)
{
lean_object* v___x_235_; lean_object* v___x_237_; 
v___x_235_ = l_Nat_Big_sub(v_mag_217_, v_snd_231_);
lean_dec(v_snd_231_);
lean_dec_ref(v_mag_217_);
if (v_isShared_220_ == 0)
{
lean_ctor_set(v___x_219_, 0, v___x_235_);
v___x_237_ = v___x_219_;
goto v_reusejp_236_;
}
else
{
lean_object* v_reuseFailAlloc_238_; 
v_reuseFailAlloc_238_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_238_, 0, v___x_235_);
v___x_237_ = v_reuseFailAlloc_238_;
goto v_reusejp_236_;
}
v_reusejp_236_:
{
lean_ctor_set_uint8(v___x_237_, sizeof(void*)*1, v___x_225_);
return v___x_237_;
}
}
else
{
lean_object* v___x_240_; 
lean_dec_ref(v_mag_217_);
if (v_isShared_220_ == 0)
{
lean_ctor_set(v___x_219_, 0, v_snd_231_);
v___x_240_ = v___x_219_;
goto v_reusejp_239_;
}
else
{
lean_object* v_reuseFailAlloc_241_; 
v_reuseFailAlloc_241_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_241_, 0, v_snd_231_);
v___x_240_ = v_reuseFailAlloc_241_;
goto v_reusejp_239_;
}
v_reusejp_239_:
{
lean_ctor_set_uint8(v___x_240_, sizeof(void*)*1, v___x_225_);
return v___x_240_;
}
}
}
}
else
{
lean_del_object(v___x_219_);
lean_dec_ref(v_mag_217_);
return v_x_213_;
}
}
}
}
LEAN_EXPORT uint8_t l_Nat_Big_BigInt_cmp(lean_object* v_x_243_, lean_object* v_x_244_){
_start:
{
uint8_t v_isNeg_245_; lean_object* v_mag_246_; uint8_t v_isNeg_250_; lean_object* v_mag_251_; 
v_isNeg_245_ = lean_ctor_get_uint8(v_x_243_, sizeof(void*)*1);
v_mag_246_ = lean_ctor_get(v_x_243_, 0);
v_isNeg_250_ = lean_ctor_get_uint8(v_x_244_, sizeof(void*)*1);
v_mag_251_ = lean_ctor_get(v_x_244_, 0);
if (v_isNeg_250_ == 0)
{
if (v_isNeg_245_ == 0)
{
goto v___jp_262_;
}
else
{
goto v___jp_252_;
}
}
else
{
if (v_isNeg_245_ == 0)
{
goto v___jp_252_;
}
else
{
goto v___jp_262_;
}
}
v___jp_247_:
{
if (v_isNeg_245_ == 0)
{
uint8_t v___x_248_; 
v___x_248_ = 2;
return v___x_248_;
}
else
{
uint8_t v___x_249_; 
v___x_249_ = 0;
return v___x_249_;
}
}
v___jp_252_:
{
size_t v___x_253_; size_t v___x_254_; size_t v___x_255_; size_t v___x_256_; uint8_t v___x_257_; 
v___x_253_ = lean_sarray_size(v_mag_246_);
v___x_254_ = ((size_t)3ULL);
v___x_255_ = lean_usize_shift_right(v___x_253_, v___x_254_);
v___x_256_ = ((size_t)0ULL);
v___x_257_ = lean_usize_dec_eq(v___x_255_, v___x_256_);
if (v___x_257_ == 0)
{
goto v___jp_247_;
}
else
{
size_t v___x_258_; size_t v___x_259_; uint8_t v___x_260_; 
v___x_258_ = lean_sarray_size(v_mag_251_);
v___x_259_ = lean_usize_shift_right(v___x_258_, v___x_254_);
v___x_260_ = lean_usize_dec_eq(v___x_259_, v___x_256_);
if (v___x_260_ == 0)
{
goto v___jp_247_;
}
else
{
uint8_t v___x_261_; 
v___x_261_ = 1;
return v___x_261_;
}
}
}
v___jp_262_:
{
if (v_isNeg_245_ == 0)
{
uint8_t v___x_263_; 
v___x_263_ = l_Nat_Big_cmp(v_mag_246_, v_mag_251_);
return v___x_263_;
}
else
{
uint8_t v___x_264_; 
v___x_264_ = l_Nat_Big_cmp(v_mag_251_, v_mag_246_);
return v___x_264_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_BigInt_cmp___boxed(lean_object* v_x_265_, lean_object* v_x_266_){
_start:
{
uint8_t v_res_267_; lean_object* v_r_268_; 
v_res_267_ = l_Nat_Big_BigInt_cmp(v_x_265_, v_x_266_);
lean_dec_ref(v_x_266_);
lean_dec_ref(v_x_265_);
v_r_268_ = lean_box(v_res_267_);
return v_r_268_;
}
}
LEAN_EXPORT uint64_t l_Nat_Big_BigInt_low64(lean_object* v_x_269_){
_start:
{
uint8_t v_isNeg_270_; 
v_isNeg_270_ = lean_ctor_get_uint8(v_x_269_, sizeof(void*)*1);
if (v_isNeg_270_ == 0)
{
lean_object* v_mag_271_; uint64_t v___x_272_; 
v_mag_271_ = lean_ctor_get(v_x_269_, 0);
v___x_272_ = l_Nat_Big_low64(v_mag_271_);
return v___x_272_;
}
else
{
lean_object* v_mag_273_; uint64_t v___x_274_; uint64_t v___x_275_; uint64_t v___x_276_; 
v_mag_273_ = lean_ctor_get(v_x_269_, 0);
v___x_274_ = 0ULL;
v___x_275_ = l_Nat_Big_low64(v_mag_273_);
v___x_276_ = lean_uint64_sub(v___x_274_, v___x_275_);
return v___x_276_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_BigInt_low64___boxed(lean_object* v_x_277_){
_start:
{
uint64_t v_res_278_; lean_object* v_r_279_; 
v_res_278_ = l_Nat_Big_BigInt_low64(v_x_277_);
lean_dec_ref(v_x_277_);
v_r_279_ = lean_box_uint64(v_res_278_);
return v_r_279_;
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
