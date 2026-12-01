// Lean compiler output
// Module: Init.Data.Nat.Lemmas
// Imports: import all Init.Data.Nat.Bitwise.Basic public import Init.Data.Nat.Log2 import all Init.Data.Nat.Log2 import Init.TacticsExtra public import Init.Data.Nat.Div.Basic public import Init.PropLemmas import Init.ByCases import Init.Data.Nat.Dvd import Init.Data.Nat.Internal.Linear import Init.Data.Nat.MinMax import Init.Data.Nat.Mod import Init.Omega import Init.RCases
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
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_log2(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_allLTTR_loop___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_allLTTR_loop___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_allLTTR_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_allLTTR_loop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_allLTTR_split___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_allLTTR_split___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_allLTTR_split(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_allLTTR_split___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_allLTTR(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_allLTTR___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_anyLTTR_loop___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_anyLTTR_loop___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_anyLTTR_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_anyLTTR_loop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_anyLTTR_split___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_anyLTTR_split___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_anyLTTR_split(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_anyLTTR_split___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_anyLTTR(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_anyLTTR___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_decidableBallLT___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_decidableBallLT___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_decidableBallLT___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_decidableBallLT___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_decidableBallLT(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_decidableBallLT___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_decidableBallLTTR___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_decidableBallLTTR___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_decidableBallLTTR(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_decidableBallLTTR___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_decidableForallFin___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_decidableForallFin___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_decidableForallFin___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_decidableForallFin___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_decidableForallFin(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_decidableForallFin___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_decidableBallLE___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_decidableBallLE___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_decidableBallLE(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_decidableBallLE___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_decidableExistsLT___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_decidableExistsLT___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_decidableExistsLT___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_decidableExistsLT___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_decidableExistsLT(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_decidableExistsLT___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_decidableExistsLTTR___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_decidableExistsLTTR___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_decidableExistsLTTR(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_decidableExistsLTTR___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_decidableExistsLE___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_decidableExistsLE___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_decidableExistsLE___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_decidableExistsLE___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_decidableExistsLE(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_decidableExistsLE___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_decidableExistsLT_x27___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_decidableExistsLT_x27___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_decidableExistsLT_x27___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_decidableExistsLT_x27___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_decidableExistsLT_x27(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_decidableExistsLT_x27___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_decidableExistsLT_x27TR___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_decidableExistsLT_x27TR___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_decidableExistsLT_x27TR(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_decidableExistsLT_x27TR___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_decidableExistsLE_x27___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_decidableExistsLE_x27___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_decidableExistsLE_x27(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_decidableExistsLE_x27___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_decidableExistsFin___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_decidableExistsFin___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_decidableExistsFin___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_decidableExistsFin___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_decidableExistsFin(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_decidableExistsFin___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Nat_allLTTR_loop___redArg(lean_object* v_f_1_, lean_object* v_x_2_, lean_object* v_x_3_){
_start:
{
lean_object* v_zero_4_; uint8_t v_isZero_5_; 
v_zero_4_ = lean_unsigned_to_nat(0u);
v_isZero_5_ = lean_nat_dec_eq(v_x_2_, v_zero_4_);
if (v_isZero_5_ == 1)
{
lean_dec(v_x_3_);
lean_dec(v_x_2_);
lean_dec_ref(v_f_1_);
return v_isZero_5_;
}
else
{
lean_object* v___x_6_; uint8_t v___x_7_; 
lean_inc_ref(v_f_1_);
lean_inc(v_x_3_);
v___x_6_ = lean_apply_2(v_f_1_, v_x_3_, lean_box(0));
v___x_7_ = lean_unbox(v___x_6_);
if (v___x_7_ == 0)
{
uint8_t v___x_8_; 
lean_dec(v_x_3_);
lean_dec(v_x_2_);
lean_dec_ref(v_f_1_);
v___x_8_ = lean_unbox(v___x_6_);
return v___x_8_;
}
else
{
lean_object* v_one_9_; lean_object* v_n_10_; lean_object* v___x_11_; 
v_one_9_ = lean_unsigned_to_nat(1u);
v_n_10_ = lean_nat_sub(v_x_2_, v_one_9_);
lean_dec(v_x_2_);
v___x_11_ = lean_nat_add(v_x_3_, v_one_9_);
lean_dec(v_x_3_);
v_x_2_ = v_n_10_;
v_x_3_ = v___x_11_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_allLTTR_loop___redArg___boxed(lean_object* v_f_13_, lean_object* v_x_14_, lean_object* v_x_15_){
_start:
{
uint8_t v_res_16_; lean_object* v_r_17_; 
v_res_16_ = l_Nat_allLTTR_loop___redArg(v_f_13_, v_x_14_, v_x_15_);
v_r_17_ = lean_box(v_res_16_);
return v_r_17_;
}
}
LEAN_EXPORT uint8_t l_Nat_allLTTR_loop(lean_object* v_n_18_, lean_object* v_f_19_, lean_object* v_x_20_, lean_object* v_x_21_, lean_object* v_x_22_){
_start:
{
uint8_t v___x_23_; 
v___x_23_ = l_Nat_allLTTR_loop___redArg(v_f_19_, v_x_20_, v_x_21_);
return v___x_23_;
}
}
LEAN_EXPORT lean_object* l_Nat_allLTTR_loop___boxed(lean_object* v_n_24_, lean_object* v_f_25_, lean_object* v_x_26_, lean_object* v_x_27_, lean_object* v_x_28_){
_start:
{
uint8_t v_res_29_; lean_object* v_r_30_; 
v_res_29_ = l_Nat_allLTTR_loop(v_n_24_, v_f_25_, v_x_26_, v_x_27_, v_x_28_);
lean_dec(v_n_24_);
v_r_30_ = lean_box(v_res_29_);
return v_r_30_;
}
}
LEAN_EXPORT uint8_t l_Nat_allLTTR_split___redArg(lean_object* v_f_31_, lean_object* v_x_32_, lean_object* v_x_33_, lean_object* v_x_34_){
_start:
{
lean_object* v_zero_35_; uint8_t v_isZero_36_; 
v_zero_35_ = lean_unsigned_to_nat(0u);
v_isZero_36_ = lean_nat_dec_eq(v_x_32_, v_zero_35_);
if (v_isZero_36_ == 1)
{
uint8_t v___x_37_; 
lean_dec(v_x_32_);
v___x_37_ = l_Nat_allLTTR_loop___redArg(v_f_31_, v_x_33_, v_x_34_);
return v___x_37_;
}
else
{
lean_object* v___x_38_; uint8_t v___x_39_; 
v___x_38_ = lean_unsigned_to_nat(64u);
v___x_39_ = lean_nat_dec_le(v_x_33_, v___x_38_);
if (v___x_39_ == 0)
{
lean_object* v_one_40_; lean_object* v_n_41_; lean_object* v___x_42_; uint8_t v___x_43_; 
v_one_40_ = lean_unsigned_to_nat(1u);
v_n_41_ = lean_nat_sub(v_x_32_, v_one_40_);
lean_dec(v_x_32_);
v___x_42_ = lean_nat_shiftr(v_x_33_, v_one_40_);
lean_inc(v_x_34_);
lean_inc(v___x_42_);
lean_inc(v_n_41_);
lean_inc_ref(v_f_31_);
v___x_43_ = l_Nat_allLTTR_split___redArg(v_f_31_, v_n_41_, v___x_42_, v_x_34_);
if (v___x_43_ == 0)
{
lean_dec(v___x_42_);
lean_dec(v_n_41_);
lean_dec(v_x_34_);
lean_dec(v_x_33_);
lean_dec_ref(v_f_31_);
return v___x_39_;
}
else
{
lean_object* v___x_44_; lean_object* v___x_45_; 
v___x_44_ = lean_nat_sub(v_x_33_, v___x_42_);
lean_dec(v_x_33_);
v___x_45_ = lean_nat_add(v_x_34_, v___x_42_);
lean_dec(v___x_42_);
lean_dec(v_x_34_);
v_x_32_ = v_n_41_;
v_x_33_ = v___x_44_;
v_x_34_ = v___x_45_;
goto _start;
}
}
else
{
uint8_t v___x_47_; 
lean_dec(v_x_32_);
v___x_47_ = l_Nat_allLTTR_loop___redArg(v_f_31_, v_x_33_, v_x_34_);
return v___x_47_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_allLTTR_split___redArg___boxed(lean_object* v_f_48_, lean_object* v_x_49_, lean_object* v_x_50_, lean_object* v_x_51_){
_start:
{
uint8_t v_res_52_; lean_object* v_r_53_; 
v_res_52_ = l_Nat_allLTTR_split___redArg(v_f_48_, v_x_49_, v_x_50_, v_x_51_);
v_r_53_ = lean_box(v_res_52_);
return v_r_53_;
}
}
LEAN_EXPORT uint8_t l_Nat_allLTTR_split(lean_object* v_n_54_, lean_object* v_f_55_, lean_object* v_x_56_, lean_object* v_x_57_, lean_object* v_x_58_, lean_object* v_x_59_){
_start:
{
uint8_t v___x_60_; 
v___x_60_ = l_Nat_allLTTR_split___redArg(v_f_55_, v_x_56_, v_x_57_, v_x_58_);
return v___x_60_;
}
}
LEAN_EXPORT lean_object* l_Nat_allLTTR_split___boxed(lean_object* v_n_61_, lean_object* v_f_62_, lean_object* v_x_63_, lean_object* v_x_64_, lean_object* v_x_65_, lean_object* v_x_66_){
_start:
{
uint8_t v_res_67_; lean_object* v_r_68_; 
v_res_67_ = l_Nat_allLTTR_split(v_n_61_, v_f_62_, v_x_63_, v_x_64_, v_x_65_, v_x_66_);
lean_dec(v_n_61_);
v_r_68_ = lean_box(v_res_67_);
return v_r_68_;
}
}
LEAN_EXPORT uint8_t l_Nat_allLTTR(lean_object* v_n_69_, lean_object* v_f_70_){
_start:
{
lean_object* v___x_71_; lean_object* v___x_72_; uint8_t v___x_73_; 
v___x_71_ = lean_nat_log2(v_n_69_);
v___x_72_ = lean_unsigned_to_nat(0u);
v___x_73_ = l_Nat_allLTTR_split___redArg(v_f_70_, v___x_71_, v_n_69_, v___x_72_);
return v___x_73_;
}
}
LEAN_EXPORT lean_object* l_Nat_allLTTR___boxed(lean_object* v_n_74_, lean_object* v_f_75_){
_start:
{
uint8_t v_res_76_; lean_object* v_r_77_; 
v_res_76_ = l_Nat_allLTTR(v_n_74_, v_f_75_);
v_r_77_ = lean_box(v_res_76_);
return v_r_77_;
}
}
LEAN_EXPORT uint8_t l_Nat_anyLTTR_loop___redArg(lean_object* v_f_78_, lean_object* v_x_79_, lean_object* v_x_80_){
_start:
{
lean_object* v_zero_81_; uint8_t v_isZero_82_; 
v_zero_81_ = lean_unsigned_to_nat(0u);
v_isZero_82_ = lean_nat_dec_eq(v_x_79_, v_zero_81_);
if (v_isZero_82_ == 1)
{
uint8_t v___x_83_; 
lean_dec(v_x_80_);
lean_dec(v_x_79_);
lean_dec_ref(v_f_78_);
v___x_83_ = 0;
return v___x_83_;
}
else
{
lean_object* v___x_84_; uint8_t v___x_85_; 
lean_inc_ref(v_f_78_);
lean_inc(v_x_80_);
v___x_84_ = lean_apply_2(v_f_78_, v_x_80_, lean_box(0));
v___x_85_ = lean_unbox(v___x_84_);
if (v___x_85_ == 0)
{
lean_object* v_one_86_; lean_object* v_n_87_; lean_object* v___x_88_; 
v_one_86_ = lean_unsigned_to_nat(1u);
v_n_87_ = lean_nat_sub(v_x_79_, v_one_86_);
lean_dec(v_x_79_);
v___x_88_ = lean_nat_add(v_x_80_, v_one_86_);
lean_dec(v_x_80_);
v_x_79_ = v_n_87_;
v_x_80_ = v___x_88_;
goto _start;
}
else
{
uint8_t v___x_90_; 
lean_dec(v_x_80_);
lean_dec(v_x_79_);
lean_dec_ref(v_f_78_);
v___x_90_ = lean_unbox(v___x_84_);
return v___x_90_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_anyLTTR_loop___redArg___boxed(lean_object* v_f_91_, lean_object* v_x_92_, lean_object* v_x_93_){
_start:
{
uint8_t v_res_94_; lean_object* v_r_95_; 
v_res_94_ = l_Nat_anyLTTR_loop___redArg(v_f_91_, v_x_92_, v_x_93_);
v_r_95_ = lean_box(v_res_94_);
return v_r_95_;
}
}
LEAN_EXPORT uint8_t l_Nat_anyLTTR_loop(lean_object* v_n_96_, lean_object* v_f_97_, lean_object* v_x_98_, lean_object* v_x_99_, lean_object* v_x_100_){
_start:
{
uint8_t v___x_101_; 
v___x_101_ = l_Nat_anyLTTR_loop___redArg(v_f_97_, v_x_98_, v_x_99_);
return v___x_101_;
}
}
LEAN_EXPORT lean_object* l_Nat_anyLTTR_loop___boxed(lean_object* v_n_102_, lean_object* v_f_103_, lean_object* v_x_104_, lean_object* v_x_105_, lean_object* v_x_106_){
_start:
{
uint8_t v_res_107_; lean_object* v_r_108_; 
v_res_107_ = l_Nat_anyLTTR_loop(v_n_102_, v_f_103_, v_x_104_, v_x_105_, v_x_106_);
lean_dec(v_n_102_);
v_r_108_ = lean_box(v_res_107_);
return v_r_108_;
}
}
LEAN_EXPORT uint8_t l_Nat_anyLTTR_split___redArg(lean_object* v_f_109_, lean_object* v_x_110_, lean_object* v_x_111_, lean_object* v_x_112_){
_start:
{
lean_object* v_zero_113_; uint8_t v_isZero_114_; 
v_zero_113_ = lean_unsigned_to_nat(0u);
v_isZero_114_ = lean_nat_dec_eq(v_x_110_, v_zero_113_);
if (v_isZero_114_ == 1)
{
uint8_t v___x_115_; 
lean_dec(v_x_110_);
v___x_115_ = l_Nat_anyLTTR_loop___redArg(v_f_109_, v_x_111_, v_x_112_);
return v___x_115_;
}
else
{
lean_object* v___x_116_; uint8_t v___x_117_; 
v___x_116_ = lean_unsigned_to_nat(64u);
v___x_117_ = lean_nat_dec_le(v_x_111_, v___x_116_);
if (v___x_117_ == 0)
{
lean_object* v_one_118_; lean_object* v_n_119_; lean_object* v___x_120_; uint8_t v___x_121_; 
v_one_118_ = lean_unsigned_to_nat(1u);
v_n_119_ = lean_nat_sub(v_x_110_, v_one_118_);
lean_dec(v_x_110_);
v___x_120_ = lean_nat_shiftr(v_x_111_, v_one_118_);
lean_inc(v_x_112_);
lean_inc(v___x_120_);
lean_inc(v_n_119_);
lean_inc_ref(v_f_109_);
v___x_121_ = l_Nat_anyLTTR_split___redArg(v_f_109_, v_n_119_, v___x_120_, v_x_112_);
if (v___x_121_ == 0)
{
lean_object* v___x_122_; lean_object* v___x_123_; 
v___x_122_ = lean_nat_sub(v_x_111_, v___x_120_);
lean_dec(v_x_111_);
v___x_123_ = lean_nat_add(v_x_112_, v___x_120_);
lean_dec(v___x_120_);
lean_dec(v_x_112_);
v_x_110_ = v_n_119_;
v_x_111_ = v___x_122_;
v_x_112_ = v___x_123_;
goto _start;
}
else
{
lean_dec(v___x_120_);
lean_dec(v_n_119_);
lean_dec(v_x_112_);
lean_dec(v_x_111_);
lean_dec_ref(v_f_109_);
return v___x_121_;
}
}
else
{
uint8_t v___x_125_; 
lean_dec(v_x_110_);
v___x_125_ = l_Nat_anyLTTR_loop___redArg(v_f_109_, v_x_111_, v_x_112_);
return v___x_125_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_anyLTTR_split___redArg___boxed(lean_object* v_f_126_, lean_object* v_x_127_, lean_object* v_x_128_, lean_object* v_x_129_){
_start:
{
uint8_t v_res_130_; lean_object* v_r_131_; 
v_res_130_ = l_Nat_anyLTTR_split___redArg(v_f_126_, v_x_127_, v_x_128_, v_x_129_);
v_r_131_ = lean_box(v_res_130_);
return v_r_131_;
}
}
LEAN_EXPORT uint8_t l_Nat_anyLTTR_split(lean_object* v_n_132_, lean_object* v_f_133_, lean_object* v_x_134_, lean_object* v_x_135_, lean_object* v_x_136_, lean_object* v_x_137_){
_start:
{
uint8_t v___x_138_; 
v___x_138_ = l_Nat_anyLTTR_split___redArg(v_f_133_, v_x_134_, v_x_135_, v_x_136_);
return v___x_138_;
}
}
LEAN_EXPORT lean_object* l_Nat_anyLTTR_split___boxed(lean_object* v_n_139_, lean_object* v_f_140_, lean_object* v_x_141_, lean_object* v_x_142_, lean_object* v_x_143_, lean_object* v_x_144_){
_start:
{
uint8_t v_res_145_; lean_object* v_r_146_; 
v_res_145_ = l_Nat_anyLTTR_split(v_n_139_, v_f_140_, v_x_141_, v_x_142_, v_x_143_, v_x_144_);
lean_dec(v_n_139_);
v_r_146_ = lean_box(v_res_145_);
return v_r_146_;
}
}
LEAN_EXPORT uint8_t l_Nat_anyLTTR(lean_object* v_n_147_, lean_object* v_f_148_){
_start:
{
lean_object* v___x_149_; lean_object* v___x_150_; uint8_t v___x_151_; 
v___x_149_ = lean_nat_log2(v_n_147_);
v___x_150_ = lean_unsigned_to_nat(0u);
v___x_151_ = l_Nat_anyLTTR_split___redArg(v_f_148_, v___x_149_, v_n_147_, v___x_150_);
return v___x_151_;
}
}
LEAN_EXPORT lean_object* l_Nat_anyLTTR___boxed(lean_object* v_n_152_, lean_object* v_f_153_){
_start:
{
uint8_t v_res_154_; lean_object* v_r_155_; 
v_res_154_ = l_Nat_anyLTTR(v_n_152_, v_f_153_);
v_r_155_ = lean_box(v_res_154_);
return v_r_155_;
}
}
LEAN_EXPORT uint8_t l_Nat_decidableBallLT___redArg___lam__0(lean_object* v_inst_156_, lean_object* v_i_157_, lean_object* v_h_158_){
_start:
{
lean_object* v___x_159_; uint8_t v___x_160_; 
v___x_159_ = lean_apply_2(v_inst_156_, v_i_157_, lean_box(0));
v___x_160_ = lean_unbox(v___x_159_);
return v___x_160_;
}
}
LEAN_EXPORT lean_object* l_Nat_decidableBallLT___redArg___lam__0___boxed(lean_object* v_inst_161_, lean_object* v_i_162_, lean_object* v_h_163_){
_start:
{
uint8_t v_res_164_; lean_object* v_r_165_; 
v_res_164_ = l_Nat_decidableBallLT___redArg___lam__0(v_inst_161_, v_i_162_, v_h_163_);
v_r_165_ = lean_box(v_res_164_);
return v_r_165_;
}
}
LEAN_EXPORT uint8_t l_Nat_decidableBallLT___redArg(lean_object* v_n_166_, lean_object* v_inst_167_){
_start:
{
lean_object* v___f_168_; lean_object* v___x_169_; lean_object* v___x_170_; uint8_t v___x_171_; 
v___f_168_ = lean_alloc_closure((void*)(l_Nat_decidableBallLT___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_168_, 0, v_inst_167_);
v___x_169_ = lean_nat_log2(v_n_166_);
v___x_170_ = lean_unsigned_to_nat(0u);
v___x_171_ = l_Nat_allLTTR_split___redArg(v___f_168_, v___x_169_, v_n_166_, v___x_170_);
return v___x_171_;
}
}
LEAN_EXPORT lean_object* l_Nat_decidableBallLT___redArg___boxed(lean_object* v_n_172_, lean_object* v_inst_173_){
_start:
{
uint8_t v_res_174_; lean_object* v_r_175_; 
v_res_174_ = l_Nat_decidableBallLT___redArg(v_n_172_, v_inst_173_);
v_r_175_ = lean_box(v_res_174_);
return v_r_175_;
}
}
LEAN_EXPORT uint8_t l_Nat_decidableBallLT(lean_object* v_n_176_, lean_object* v_P_177_, lean_object* v_inst_178_){
_start:
{
uint8_t v___x_179_; 
v___x_179_ = l_Nat_decidableBallLT___redArg(v_n_176_, v_inst_178_);
return v___x_179_;
}
}
LEAN_EXPORT lean_object* l_Nat_decidableBallLT___boxed(lean_object* v_n_180_, lean_object* v_P_181_, lean_object* v_inst_182_){
_start:
{
uint8_t v_res_183_; lean_object* v_r_184_; 
v_res_183_ = l_Nat_decidableBallLT(v_n_180_, v_P_181_, v_inst_182_);
v_r_184_ = lean_box(v_res_183_);
return v_r_184_;
}
}
LEAN_EXPORT uint8_t l_Nat_decidableBallLTTR___redArg(lean_object* v_n_185_, lean_object* v_inst_186_){
_start:
{
uint8_t v___x_187_; 
v___x_187_ = l_Nat_decidableBallLT___redArg(v_n_185_, v_inst_186_);
return v___x_187_;
}
}
LEAN_EXPORT lean_object* l_Nat_decidableBallLTTR___redArg___boxed(lean_object* v_n_188_, lean_object* v_inst_189_){
_start:
{
uint8_t v_res_190_; lean_object* v_r_191_; 
v_res_190_ = l_Nat_decidableBallLTTR___redArg(v_n_188_, v_inst_189_);
v_r_191_ = lean_box(v_res_190_);
return v_r_191_;
}
}
LEAN_EXPORT uint8_t l_Nat_decidableBallLTTR(lean_object* v_n_192_, lean_object* v_P_193_, lean_object* v_inst_194_){
_start:
{
uint8_t v___x_195_; 
v___x_195_ = l_Nat_decidableBallLT___redArg(v_n_192_, v_inst_194_);
return v___x_195_;
}
}
LEAN_EXPORT lean_object* l_Nat_decidableBallLTTR___boxed(lean_object* v_n_196_, lean_object* v_P_197_, lean_object* v_inst_198_){
_start:
{
uint8_t v_res_199_; lean_object* v_r_200_; 
v_res_199_ = l_Nat_decidableBallLTTR(v_n_196_, v_P_197_, v_inst_198_);
v_r_200_ = lean_box(v_res_199_);
return v_r_200_;
}
}
LEAN_EXPORT uint8_t l_Nat_decidableForallFin___redArg___lam__0(lean_object* v_inst_201_, lean_object* v_i_202_, lean_object* v_h_203_){
_start:
{
lean_object* v___x_204_; uint8_t v___x_205_; 
v___x_204_ = lean_apply_1(v_inst_201_, v_i_202_);
v___x_205_ = lean_unbox(v___x_204_);
return v___x_205_;
}
}
LEAN_EXPORT lean_object* l_Nat_decidableForallFin___redArg___lam__0___boxed(lean_object* v_inst_206_, lean_object* v_i_207_, lean_object* v_h_208_){
_start:
{
uint8_t v_res_209_; lean_object* v_r_210_; 
v_res_209_ = l_Nat_decidableForallFin___redArg___lam__0(v_inst_206_, v_i_207_, v_h_208_);
v_r_210_ = lean_box(v_res_209_);
return v_r_210_;
}
}
LEAN_EXPORT uint8_t l_Nat_decidableForallFin___redArg(lean_object* v_n_211_, lean_object* v_inst_212_){
_start:
{
lean_object* v___f_213_; lean_object* v___x_214_; lean_object* v___x_215_; uint8_t v___x_216_; 
v___f_213_ = lean_alloc_closure((void*)(l_Nat_decidableForallFin___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_213_, 0, v_inst_212_);
v___x_214_ = lean_nat_log2(v_n_211_);
v___x_215_ = lean_unsigned_to_nat(0u);
v___x_216_ = l_Nat_allLTTR_split___redArg(v___f_213_, v___x_214_, v_n_211_, v___x_215_);
return v___x_216_;
}
}
LEAN_EXPORT lean_object* l_Nat_decidableForallFin___redArg___boxed(lean_object* v_n_217_, lean_object* v_inst_218_){
_start:
{
uint8_t v_res_219_; lean_object* v_r_220_; 
v_res_219_ = l_Nat_decidableForallFin___redArg(v_n_217_, v_inst_218_);
v_r_220_ = lean_box(v_res_219_);
return v_r_220_;
}
}
LEAN_EXPORT uint8_t l_Nat_decidableForallFin(lean_object* v_n_221_, lean_object* v_P_222_, lean_object* v_inst_223_){
_start:
{
uint8_t v___x_224_; 
v___x_224_ = l_Nat_decidableForallFin___redArg(v_n_221_, v_inst_223_);
return v___x_224_;
}
}
LEAN_EXPORT lean_object* l_Nat_decidableForallFin___boxed(lean_object* v_n_225_, lean_object* v_P_226_, lean_object* v_inst_227_){
_start:
{
uint8_t v_res_228_; lean_object* v_r_229_; 
v_res_228_ = l_Nat_decidableForallFin(v_n_225_, v_P_226_, v_inst_227_);
v_r_229_ = lean_box(v_res_228_);
return v_r_229_;
}
}
LEAN_EXPORT uint8_t l_Nat_decidableBallLE___redArg(lean_object* v_n_230_, lean_object* v_inst_231_){
_start:
{
lean_object* v___f_232_; lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; uint8_t v___x_237_; 
v___f_232_ = lean_alloc_closure((void*)(l_Nat_decidableBallLT___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_232_, 0, v_inst_231_);
v___x_233_ = lean_unsigned_to_nat(1u);
v___x_234_ = lean_nat_add(v_n_230_, v___x_233_);
v___x_235_ = lean_nat_log2(v___x_234_);
v___x_236_ = lean_unsigned_to_nat(0u);
v___x_237_ = l_Nat_allLTTR_split___redArg(v___f_232_, v___x_235_, v___x_234_, v___x_236_);
return v___x_237_;
}
}
LEAN_EXPORT lean_object* l_Nat_decidableBallLE___redArg___boxed(lean_object* v_n_238_, lean_object* v_inst_239_){
_start:
{
uint8_t v_res_240_; lean_object* v_r_241_; 
v_res_240_ = l_Nat_decidableBallLE___redArg(v_n_238_, v_inst_239_);
lean_dec(v_n_238_);
v_r_241_ = lean_box(v_res_240_);
return v_r_241_;
}
}
LEAN_EXPORT uint8_t l_Nat_decidableBallLE(lean_object* v_n_242_, lean_object* v_P_243_, lean_object* v_inst_244_){
_start:
{
uint8_t v___x_245_; 
v___x_245_ = l_Nat_decidableBallLE___redArg(v_n_242_, v_inst_244_);
return v___x_245_;
}
}
LEAN_EXPORT lean_object* l_Nat_decidableBallLE___boxed(lean_object* v_n_246_, lean_object* v_P_247_, lean_object* v_inst_248_){
_start:
{
uint8_t v_res_249_; lean_object* v_r_250_; 
v_res_249_ = l_Nat_decidableBallLE(v_n_246_, v_P_247_, v_inst_248_);
lean_dec(v_n_246_);
v_r_250_ = lean_box(v_res_249_);
return v_r_250_;
}
}
LEAN_EXPORT uint8_t l_Nat_decidableExistsLT___redArg___lam__0(lean_object* v_h_251_, lean_object* v_i_252_, lean_object* v_x_253_){
_start:
{
lean_object* v___x_254_; uint8_t v___x_255_; 
v___x_254_ = lean_apply_1(v_h_251_, v_i_252_);
v___x_255_ = lean_unbox(v___x_254_);
return v___x_255_;
}
}
LEAN_EXPORT lean_object* l_Nat_decidableExistsLT___redArg___lam__0___boxed(lean_object* v_h_256_, lean_object* v_i_257_, lean_object* v_x_258_){
_start:
{
uint8_t v_res_259_; lean_object* v_r_260_; 
v_res_259_ = l_Nat_decidableExistsLT___redArg___lam__0(v_h_256_, v_i_257_, v_x_258_);
v_r_260_ = lean_box(v_res_259_);
return v_r_260_;
}
}
LEAN_EXPORT uint8_t l_Nat_decidableExistsLT___redArg(lean_object* v_h_261_, lean_object* v_n_262_){
_start:
{
lean_object* v___f_263_; lean_object* v___x_264_; lean_object* v___x_265_; uint8_t v___x_266_; 
v___f_263_ = lean_alloc_closure((void*)(l_Nat_decidableExistsLT___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_263_, 0, v_h_261_);
v___x_264_ = lean_nat_log2(v_n_262_);
v___x_265_ = lean_unsigned_to_nat(0u);
v___x_266_ = l_Nat_anyLTTR_split___redArg(v___f_263_, v___x_264_, v_n_262_, v___x_265_);
return v___x_266_;
}
}
LEAN_EXPORT lean_object* l_Nat_decidableExistsLT___redArg___boxed(lean_object* v_h_267_, lean_object* v_n_268_){
_start:
{
uint8_t v_res_269_; lean_object* v_r_270_; 
v_res_269_ = l_Nat_decidableExistsLT___redArg(v_h_267_, v_n_268_);
v_r_270_ = lean_box(v_res_269_);
return v_r_270_;
}
}
LEAN_EXPORT uint8_t l_Nat_decidableExistsLT(lean_object* v_p_271_, lean_object* v_h_272_, lean_object* v_n_273_){
_start:
{
uint8_t v___x_274_; 
v___x_274_ = l_Nat_decidableExistsLT___redArg(v_h_272_, v_n_273_);
return v___x_274_;
}
}
LEAN_EXPORT lean_object* l_Nat_decidableExistsLT___boxed(lean_object* v_p_275_, lean_object* v_h_276_, lean_object* v_n_277_){
_start:
{
uint8_t v_res_278_; lean_object* v_r_279_; 
v_res_278_ = l_Nat_decidableExistsLT(v_p_275_, v_h_276_, v_n_277_);
v_r_279_ = lean_box(v_res_278_);
return v_r_279_;
}
}
LEAN_EXPORT uint8_t l_Nat_decidableExistsLTTR___redArg(lean_object* v_h_280_, lean_object* v_a_281_){
_start:
{
uint8_t v___x_282_; 
v___x_282_ = l_Nat_decidableExistsLT___redArg(v_h_280_, v_a_281_);
return v___x_282_;
}
}
LEAN_EXPORT lean_object* l_Nat_decidableExistsLTTR___redArg___boxed(lean_object* v_h_283_, lean_object* v_a_284_){
_start:
{
uint8_t v_res_285_; lean_object* v_r_286_; 
v_res_285_ = l_Nat_decidableExistsLTTR___redArg(v_h_283_, v_a_284_);
v_r_286_ = lean_box(v_res_285_);
return v_r_286_;
}
}
LEAN_EXPORT uint8_t l_Nat_decidableExistsLTTR(lean_object* v_p_287_, lean_object* v_h_288_, lean_object* v_a_289_){
_start:
{
uint8_t v___x_290_; 
v___x_290_ = l_Nat_decidableExistsLT___redArg(v_h_288_, v_a_289_);
return v___x_290_;
}
}
LEAN_EXPORT lean_object* l_Nat_decidableExistsLTTR___boxed(lean_object* v_p_291_, lean_object* v_h_292_, lean_object* v_a_293_){
_start:
{
uint8_t v_res_294_; lean_object* v_r_295_; 
v_res_294_ = l_Nat_decidableExistsLTTR(v_p_291_, v_h_292_, v_a_293_);
v_r_295_ = lean_box(v_res_294_);
return v_r_295_;
}
}
LEAN_EXPORT uint8_t l_Nat_decidableExistsLE___redArg___lam__0(lean_object* v_inst_296_, lean_object* v_i_297_, lean_object* v_x_298_){
_start:
{
lean_object* v___x_299_; uint8_t v___x_300_; 
v___x_299_ = lean_apply_1(v_inst_296_, v_i_297_);
v___x_300_ = lean_unbox(v___x_299_);
return v___x_300_;
}
}
LEAN_EXPORT lean_object* l_Nat_decidableExistsLE___redArg___lam__0___boxed(lean_object* v_inst_301_, lean_object* v_i_302_, lean_object* v_x_303_){
_start:
{
uint8_t v_res_304_; lean_object* v_r_305_; 
v_res_304_ = l_Nat_decidableExistsLE___redArg___lam__0(v_inst_301_, v_i_302_, v_x_303_);
v_r_305_ = lean_box(v_res_304_);
return v_r_305_;
}
}
LEAN_EXPORT uint8_t l_Nat_decidableExistsLE___redArg(lean_object* v_inst_306_, lean_object* v_n_307_){
_start:
{
lean_object* v___f_308_; lean_object* v___x_309_; lean_object* v___x_310_; lean_object* v___x_311_; lean_object* v___x_312_; uint8_t v___x_313_; 
v___f_308_ = lean_alloc_closure((void*)(l_Nat_decidableExistsLE___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_308_, 0, v_inst_306_);
v___x_309_ = lean_unsigned_to_nat(1u);
v___x_310_ = lean_nat_add(v_n_307_, v___x_309_);
v___x_311_ = lean_nat_log2(v___x_310_);
v___x_312_ = lean_unsigned_to_nat(0u);
v___x_313_ = l_Nat_anyLTTR_split___redArg(v___f_308_, v___x_311_, v___x_310_, v___x_312_);
return v___x_313_;
}
}
LEAN_EXPORT lean_object* l_Nat_decidableExistsLE___redArg___boxed(lean_object* v_inst_314_, lean_object* v_n_315_){
_start:
{
uint8_t v_res_316_; lean_object* v_r_317_; 
v_res_316_ = l_Nat_decidableExistsLE___redArg(v_inst_314_, v_n_315_);
lean_dec(v_n_315_);
v_r_317_ = lean_box(v_res_316_);
return v_r_317_;
}
}
LEAN_EXPORT uint8_t l_Nat_decidableExistsLE(lean_object* v_p_318_, lean_object* v_inst_319_, lean_object* v_n_320_){
_start:
{
uint8_t v___x_321_; 
v___x_321_ = l_Nat_decidableExistsLE___redArg(v_inst_319_, v_n_320_);
return v___x_321_;
}
}
LEAN_EXPORT lean_object* l_Nat_decidableExistsLE___boxed(lean_object* v_p_322_, lean_object* v_inst_323_, lean_object* v_n_324_){
_start:
{
uint8_t v_res_325_; lean_object* v_r_326_; 
v_res_325_ = l_Nat_decidableExistsLE(v_p_322_, v_inst_323_, v_n_324_);
lean_dec(v_n_324_);
v_r_326_ = lean_box(v_res_325_);
return v_r_326_;
}
}
LEAN_EXPORT uint8_t l_Nat_decidableExistsLT_x27___redArg___lam__0(lean_object* v_I_327_, lean_object* v_i_328_, lean_object* v_h_329_){
_start:
{
lean_object* v___x_330_; uint8_t v___x_331_; 
v___x_330_ = lean_apply_2(v_I_327_, v_i_328_, lean_box(0));
v___x_331_ = lean_unbox(v___x_330_);
return v___x_331_;
}
}
LEAN_EXPORT lean_object* l_Nat_decidableExistsLT_x27___redArg___lam__0___boxed(lean_object* v_I_332_, lean_object* v_i_333_, lean_object* v_h_334_){
_start:
{
uint8_t v_res_335_; lean_object* v_r_336_; 
v_res_335_ = l_Nat_decidableExistsLT_x27___redArg___lam__0(v_I_332_, v_i_333_, v_h_334_);
v_r_336_ = lean_box(v_res_335_);
return v_r_336_;
}
}
LEAN_EXPORT uint8_t l_Nat_decidableExistsLT_x27___redArg(lean_object* v_k_337_, lean_object* v_I_338_){
_start:
{
lean_object* v___f_339_; lean_object* v___x_340_; lean_object* v___x_341_; uint8_t v___x_342_; 
v___f_339_ = lean_alloc_closure((void*)(l_Nat_decidableExistsLT_x27___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_339_, 0, v_I_338_);
v___x_340_ = lean_nat_log2(v_k_337_);
v___x_341_ = lean_unsigned_to_nat(0u);
v___x_342_ = l_Nat_anyLTTR_split___redArg(v___f_339_, v___x_340_, v_k_337_, v___x_341_);
return v___x_342_;
}
}
LEAN_EXPORT lean_object* l_Nat_decidableExistsLT_x27___redArg___boxed(lean_object* v_k_343_, lean_object* v_I_344_){
_start:
{
uint8_t v_res_345_; lean_object* v_r_346_; 
v_res_345_ = l_Nat_decidableExistsLT_x27___redArg(v_k_343_, v_I_344_);
v_r_346_ = lean_box(v_res_345_);
return v_r_346_;
}
}
LEAN_EXPORT uint8_t l_Nat_decidableExistsLT_x27(lean_object* v_k_347_, lean_object* v_p_348_, lean_object* v_I_349_){
_start:
{
uint8_t v___x_350_; 
v___x_350_ = l_Nat_decidableExistsLT_x27___redArg(v_k_347_, v_I_349_);
return v___x_350_;
}
}
LEAN_EXPORT lean_object* l_Nat_decidableExistsLT_x27___boxed(lean_object* v_k_351_, lean_object* v_p_352_, lean_object* v_I_353_){
_start:
{
uint8_t v_res_354_; lean_object* v_r_355_; 
v_res_354_ = l_Nat_decidableExistsLT_x27(v_k_351_, v_p_352_, v_I_353_);
v_r_355_ = lean_box(v_res_354_);
return v_r_355_;
}
}
LEAN_EXPORT uint8_t l_Nat_decidableExistsLT_x27TR___redArg(lean_object* v_k_356_, lean_object* v_I_357_){
_start:
{
uint8_t v___x_358_; 
v___x_358_ = l_Nat_decidableExistsLT_x27___redArg(v_k_356_, v_I_357_);
return v___x_358_;
}
}
LEAN_EXPORT lean_object* l_Nat_decidableExistsLT_x27TR___redArg___boxed(lean_object* v_k_359_, lean_object* v_I_360_){
_start:
{
uint8_t v_res_361_; lean_object* v_r_362_; 
v_res_361_ = l_Nat_decidableExistsLT_x27TR___redArg(v_k_359_, v_I_360_);
v_r_362_ = lean_box(v_res_361_);
return v_r_362_;
}
}
LEAN_EXPORT uint8_t l_Nat_decidableExistsLT_x27TR(lean_object* v_k_363_, lean_object* v_p_364_, lean_object* v_I_365_){
_start:
{
uint8_t v___x_366_; 
v___x_366_ = l_Nat_decidableExistsLT_x27___redArg(v_k_363_, v_I_365_);
return v___x_366_;
}
}
LEAN_EXPORT lean_object* l_Nat_decidableExistsLT_x27TR___boxed(lean_object* v_k_367_, lean_object* v_p_368_, lean_object* v_I_369_){
_start:
{
uint8_t v_res_370_; lean_object* v_r_371_; 
v_res_370_ = l_Nat_decidableExistsLT_x27TR(v_k_367_, v_p_368_, v_I_369_);
v_r_371_ = lean_box(v_res_370_);
return v_r_371_;
}
}
LEAN_EXPORT uint8_t l_Nat_decidableExistsLE_x27___redArg(lean_object* v_k_372_, lean_object* v_I_373_){
_start:
{
lean_object* v___f_374_; lean_object* v___x_375_; lean_object* v___x_376_; lean_object* v___x_377_; lean_object* v___x_378_; uint8_t v___x_379_; 
v___f_374_ = lean_alloc_closure((void*)(l_Nat_decidableExistsLT_x27___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_374_, 0, v_I_373_);
v___x_375_ = lean_unsigned_to_nat(1u);
v___x_376_ = lean_nat_add(v_k_372_, v___x_375_);
v___x_377_ = lean_nat_log2(v___x_376_);
v___x_378_ = lean_unsigned_to_nat(0u);
v___x_379_ = l_Nat_anyLTTR_split___redArg(v___f_374_, v___x_377_, v___x_376_, v___x_378_);
return v___x_379_;
}
}
LEAN_EXPORT lean_object* l_Nat_decidableExistsLE_x27___redArg___boxed(lean_object* v_k_380_, lean_object* v_I_381_){
_start:
{
uint8_t v_res_382_; lean_object* v_r_383_; 
v_res_382_ = l_Nat_decidableExistsLE_x27___redArg(v_k_380_, v_I_381_);
lean_dec(v_k_380_);
v_r_383_ = lean_box(v_res_382_);
return v_r_383_;
}
}
LEAN_EXPORT uint8_t l_Nat_decidableExistsLE_x27(lean_object* v_k_384_, lean_object* v_p_385_, lean_object* v_I_386_){
_start:
{
uint8_t v___x_387_; 
v___x_387_ = l_Nat_decidableExistsLE_x27___redArg(v_k_384_, v_I_386_);
return v___x_387_;
}
}
LEAN_EXPORT lean_object* l_Nat_decidableExistsLE_x27___boxed(lean_object* v_k_388_, lean_object* v_p_389_, lean_object* v_I_390_){
_start:
{
uint8_t v_res_391_; lean_object* v_r_392_; 
v_res_391_ = l_Nat_decidableExistsLE_x27(v_k_388_, v_p_389_, v_I_390_);
lean_dec(v_k_388_);
v_r_392_ = lean_box(v_res_391_);
return v_r_392_;
}
}
LEAN_EXPORT uint8_t l_Nat_decidableExistsFin___redArg___lam__0(lean_object* v_n_393_, lean_object* v_inst_394_, lean_object* v_i_395_, lean_object* v_x_396_){
_start:
{
uint8_t v___x_397_; 
v___x_397_ = lean_nat_dec_lt(v_i_395_, v_n_393_);
if (v___x_397_ == 0)
{
uint8_t v___x_398_; 
lean_dec(v_i_395_);
lean_dec_ref(v_inst_394_);
v___x_398_ = 1;
return v___x_398_;
}
else
{
lean_object* v___x_399_; uint8_t v___x_400_; 
v___x_399_ = lean_apply_1(v_inst_394_, v_i_395_);
v___x_400_ = lean_unbox(v___x_399_);
return v___x_400_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_decidableExistsFin___redArg___lam__0___boxed(lean_object* v_n_401_, lean_object* v_inst_402_, lean_object* v_i_403_, lean_object* v_x_404_){
_start:
{
uint8_t v_res_405_; lean_object* v_r_406_; 
v_res_405_ = l_Nat_decidableExistsFin___redArg___lam__0(v_n_401_, v_inst_402_, v_i_403_, v_x_404_);
lean_dec(v_n_401_);
v_r_406_ = lean_box(v_res_405_);
return v_r_406_;
}
}
LEAN_EXPORT uint8_t l_Nat_decidableExistsFin___redArg(lean_object* v_n_407_, lean_object* v_inst_408_){
_start:
{
lean_object* v___f_409_; lean_object* v___x_410_; lean_object* v___x_411_; uint8_t v___x_412_; 
lean_inc(v_n_407_);
v___f_409_ = lean_alloc_closure((void*)(l_Nat_decidableExistsFin___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_409_, 0, v_n_407_);
lean_closure_set(v___f_409_, 1, v_inst_408_);
v___x_410_ = lean_nat_log2(v_n_407_);
v___x_411_ = lean_unsigned_to_nat(0u);
v___x_412_ = l_Nat_anyLTTR_split___redArg(v___f_409_, v___x_410_, v_n_407_, v___x_411_);
return v___x_412_;
}
}
LEAN_EXPORT lean_object* l_Nat_decidableExistsFin___redArg___boxed(lean_object* v_n_413_, lean_object* v_inst_414_){
_start:
{
uint8_t v_res_415_; lean_object* v_r_416_; 
v_res_415_ = l_Nat_decidableExistsFin___redArg(v_n_413_, v_inst_414_);
v_r_416_ = lean_box(v_res_415_);
return v_r_416_;
}
}
LEAN_EXPORT uint8_t l_Nat_decidableExistsFin(lean_object* v_n_417_, lean_object* v_P_418_, lean_object* v_inst_419_){
_start:
{
uint8_t v___x_420_; 
v___x_420_ = l_Nat_decidableExistsFin___redArg(v_n_417_, v_inst_419_);
return v___x_420_;
}
}
LEAN_EXPORT lean_object* l_Nat_decidableExistsFin___boxed(lean_object* v_n_421_, lean_object* v_P_422_, lean_object* v_inst_423_){
_start:
{
uint8_t v_res_424_; lean_object* v_r_425_; 
v_res_424_ = l_Nat_decidableExistsFin(v_n_421_, v_P_422_, v_inst_423_);
v_r_425_ = lean_box(v_res_424_);
return v_r_425_;
}
}
lean_object* runtime_initialize_Init_Data_Nat_Bitwise_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Log2(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Log2(uint8_t builtin);
lean_object* runtime_initialize_Init_TacticsExtra(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Div_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_PropLemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_ByCases(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Dvd(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Internal_Linear(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_MinMax(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Mod(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
lean_object* runtime_initialize_Init_RCases(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_Nat_Lemmas(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Nat_Bitwise_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Log2(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Log2(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_TacticsExtra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Div_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_PropLemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_ByCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Dvd(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Internal_Linear(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_MinMax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Mod(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_RCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_Nat_Lemmas(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Nat_Bitwise_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Log2(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Log2(uint8_t builtin);
lean_object* initialize_Init_TacticsExtra(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Div_Basic(uint8_t builtin);
lean_object* initialize_Init_PropLemmas(uint8_t builtin);
lean_object* initialize_Init_ByCases(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Dvd(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Internal_Linear(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_MinMax(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Mod(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
lean_object* initialize_Init_RCases(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_Nat_Lemmas(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Nat_Bitwise_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Log2(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Log2(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_TacticsExtra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Div_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_PropLemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_ByCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Dvd(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Internal_Linear(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_MinMax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Mod(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_RCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_Nat_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_Nat_Lemmas(builtin);
}
#ifdef __cplusplus
}
#endif
