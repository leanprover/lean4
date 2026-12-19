// Lean compiler output
// Module: Init.Data.Int.Order
// Imports: import Init.Data.Order.Lemmas public import Init.Data.Order.Classes public import Init.NotationExtra import Init.ByCases import Init.Data.Int.Lemmas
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
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_abs(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_Data_Int_Order_0__Int_add_match__1_splitter___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Int_Order_0__Int_add_match__1_splitter___redArg___closed__0;
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Order_0__Int_add_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Order_0__Int_add_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Order_0__Int_add_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Order_0__Int_add_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_Data_Int_Order_0__Int_neg_match__1_splitter___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Int_Order_0__Int_neg_match__1_splitter___redArg___closed__0;
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Order_0__Int_neg_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Order_0__Int_neg_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Order_0__Int_neg_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Order_0__Int_neg_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_Data_Int_Order_0__Int_toNat_match__1_splitter___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Int_Order_0__Int_toNat_match__1_splitter___redArg___closed__0;
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Order_0__Int_toNat_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Order_0__Int_toNat_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Order_0__Int_toNat_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Order_0__Int_toNat_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_Data_Int_Order_0__Int_sign_match__1_splitter___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Int_Order_0__Int_sign_match__1_splitter___redArg___closed__0;
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Order_0__Int_sign_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Order_0__Int_sign_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Order_0__Int_sign_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Order_0__Int_sign_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l___private_Init_Data_Int_Order_0__Int_add_match__1_splitter___redArg___closed__0(void){
_start:
{
lean_object* v_natZero_1_; lean_object* v_intZero_2_; 
v_natZero_1_ = lean_unsigned_to_nat(0u);
v_intZero_2_ = lean_nat_to_int(v_natZero_1_);
return v_intZero_2_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Order_0__Int_add_match__1_splitter___redArg(lean_object* v_m_3_, lean_object* v_n_4_, lean_object* v_h__1_5_, lean_object* v_h__2_6_, lean_object* v_h__3_7_, lean_object* v_h__4_8_){
_start:
{
lean_object* v_intZero_9_; uint8_t v_isNeg_10_; 
v_intZero_9_ = lean_obj_once(&l___private_Init_Data_Int_Order_0__Int_add_match__1_splitter___redArg___closed__0, &l___private_Init_Data_Int_Order_0__Int_add_match__1_splitter___redArg___closed__0_once, _init_l___private_Init_Data_Int_Order_0__Int_add_match__1_splitter___redArg___closed__0);
v_isNeg_10_ = lean_int_dec_lt(v_m_3_, v_intZero_9_);
if (v_isNeg_10_ == 0)
{
lean_object* v_a_11_; uint8_t v_isNeg_12_; 
lean_dec(v_h__4_8_);
lean_dec(v_h__3_7_);
v_a_11_ = lean_nat_abs(v_m_3_);
v_isNeg_12_ = lean_int_dec_lt(v_n_4_, v_intZero_9_);
if (v_isNeg_12_ == 0)
{
lean_object* v_a_13_; lean_object* v___x_14_; 
lean_dec(v_h__2_6_);
v_a_13_ = lean_nat_abs(v_n_4_);
v___x_14_ = lean_apply_2(v_h__1_5_, v_a_11_, v_a_13_);
return v___x_14_;
}
else
{
lean_object* v_abs_15_; lean_object* v_one_16_; lean_object* v_a_17_; lean_object* v___x_18_; 
lean_dec(v_h__1_5_);
v_abs_15_ = lean_nat_abs(v_n_4_);
v_one_16_ = lean_unsigned_to_nat(1u);
v_a_17_ = lean_nat_sub(v_abs_15_, v_one_16_);
lean_dec(v_abs_15_);
v___x_18_ = lean_apply_2(v_h__2_6_, v_a_11_, v_a_17_);
return v___x_18_;
}
}
else
{
lean_object* v_abs_19_; lean_object* v_one_20_; lean_object* v_a_21_; uint8_t v_isNeg_22_; 
lean_dec(v_h__2_6_);
lean_dec(v_h__1_5_);
v_abs_19_ = lean_nat_abs(v_m_3_);
v_one_20_ = lean_unsigned_to_nat(1u);
v_a_21_ = lean_nat_sub(v_abs_19_, v_one_20_);
lean_dec(v_abs_19_);
v_isNeg_22_ = lean_int_dec_lt(v_n_4_, v_intZero_9_);
if (v_isNeg_22_ == 0)
{
lean_object* v_a_23_; lean_object* v___x_24_; 
lean_dec(v_h__4_8_);
v_a_23_ = lean_nat_abs(v_n_4_);
v___x_24_ = lean_apply_2(v_h__3_7_, v_a_21_, v_a_23_);
return v___x_24_;
}
else
{
lean_object* v_abs_25_; lean_object* v_a_26_; lean_object* v___x_27_; 
lean_dec(v_h__3_7_);
v_abs_25_ = lean_nat_abs(v_n_4_);
v_a_26_ = lean_nat_sub(v_abs_25_, v_one_20_);
lean_dec(v_abs_25_);
v___x_27_ = lean_apply_2(v_h__4_8_, v_a_21_, v_a_26_);
return v___x_27_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Order_0__Int_add_match__1_splitter___redArg___boxed(lean_object* v_m_28_, lean_object* v_n_29_, lean_object* v_h__1_30_, lean_object* v_h__2_31_, lean_object* v_h__3_32_, lean_object* v_h__4_33_){
_start:
{
lean_object* v_res_34_; 
v_res_34_ = l___private_Init_Data_Int_Order_0__Int_add_match__1_splitter___redArg(v_m_28_, v_n_29_, v_h__1_30_, v_h__2_31_, v_h__3_32_, v_h__4_33_);
lean_dec(v_n_29_);
lean_dec(v_m_28_);
return v_res_34_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Order_0__Int_add_match__1_splitter(lean_object* v_motive_35_, lean_object* v_m_36_, lean_object* v_n_37_, lean_object* v_h__1_38_, lean_object* v_h__2_39_, lean_object* v_h__3_40_, lean_object* v_h__4_41_){
_start:
{
lean_object* v_intZero_42_; uint8_t v_isNeg_43_; 
v_intZero_42_ = lean_obj_once(&l___private_Init_Data_Int_Order_0__Int_add_match__1_splitter___redArg___closed__0, &l___private_Init_Data_Int_Order_0__Int_add_match__1_splitter___redArg___closed__0_once, _init_l___private_Init_Data_Int_Order_0__Int_add_match__1_splitter___redArg___closed__0);
v_isNeg_43_ = lean_int_dec_lt(v_m_36_, v_intZero_42_);
if (v_isNeg_43_ == 0)
{
lean_object* v_a_44_; uint8_t v_isNeg_45_; 
lean_dec(v_h__4_41_);
lean_dec(v_h__3_40_);
v_a_44_ = lean_nat_abs(v_m_36_);
v_isNeg_45_ = lean_int_dec_lt(v_n_37_, v_intZero_42_);
if (v_isNeg_45_ == 0)
{
lean_object* v_a_46_; lean_object* v___x_47_; 
lean_dec(v_h__2_39_);
v_a_46_ = lean_nat_abs(v_n_37_);
v___x_47_ = lean_apply_2(v_h__1_38_, v_a_44_, v_a_46_);
return v___x_47_;
}
else
{
lean_object* v_abs_48_; lean_object* v_one_49_; lean_object* v_a_50_; lean_object* v___x_51_; 
lean_dec(v_h__1_38_);
v_abs_48_ = lean_nat_abs(v_n_37_);
v_one_49_ = lean_unsigned_to_nat(1u);
v_a_50_ = lean_nat_sub(v_abs_48_, v_one_49_);
lean_dec(v_abs_48_);
v___x_51_ = lean_apply_2(v_h__2_39_, v_a_44_, v_a_50_);
return v___x_51_;
}
}
else
{
lean_object* v_abs_52_; lean_object* v_one_53_; lean_object* v_a_54_; uint8_t v_isNeg_55_; 
lean_dec(v_h__2_39_);
lean_dec(v_h__1_38_);
v_abs_52_ = lean_nat_abs(v_m_36_);
v_one_53_ = lean_unsigned_to_nat(1u);
v_a_54_ = lean_nat_sub(v_abs_52_, v_one_53_);
lean_dec(v_abs_52_);
v_isNeg_55_ = lean_int_dec_lt(v_n_37_, v_intZero_42_);
if (v_isNeg_55_ == 0)
{
lean_object* v_a_56_; lean_object* v___x_57_; 
lean_dec(v_h__4_41_);
v_a_56_ = lean_nat_abs(v_n_37_);
v___x_57_ = lean_apply_2(v_h__3_40_, v_a_54_, v_a_56_);
return v___x_57_;
}
else
{
lean_object* v_abs_58_; lean_object* v_a_59_; lean_object* v___x_60_; 
lean_dec(v_h__3_40_);
v_abs_58_ = lean_nat_abs(v_n_37_);
v_a_59_ = lean_nat_sub(v_abs_58_, v_one_53_);
lean_dec(v_abs_58_);
v___x_60_ = lean_apply_2(v_h__4_41_, v_a_54_, v_a_59_);
return v___x_60_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Order_0__Int_add_match__1_splitter___boxed(lean_object* v_motive_61_, lean_object* v_m_62_, lean_object* v_n_63_, lean_object* v_h__1_64_, lean_object* v_h__2_65_, lean_object* v_h__3_66_, lean_object* v_h__4_67_){
_start:
{
lean_object* v_res_68_; 
v_res_68_ = l___private_Init_Data_Int_Order_0__Int_add_match__1_splitter(v_motive_61_, v_m_62_, v_n_63_, v_h__1_64_, v_h__2_65_, v_h__3_66_, v_h__4_67_);
lean_dec(v_n_63_);
lean_dec(v_m_62_);
return v_res_68_;
}
}
static lean_object* _init_l___private_Init_Data_Int_Order_0__Int_neg_match__1_splitter___redArg___closed__0(void){
_start:
{
lean_object* v_natZero_69_; lean_object* v_intZero_70_; 
v_natZero_69_ = lean_unsigned_to_nat(0u);
v_intZero_70_ = lean_nat_to_int(v_natZero_69_);
return v_intZero_70_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Order_0__Int_neg_match__1_splitter___redArg(lean_object* v_n_71_, lean_object* v_h__1_72_, lean_object* v_h__2_73_){
_start:
{
lean_object* v_intZero_74_; uint8_t v_isNeg_75_; 
v_intZero_74_ = lean_obj_once(&l___private_Init_Data_Int_Order_0__Int_neg_match__1_splitter___redArg___closed__0, &l___private_Init_Data_Int_Order_0__Int_neg_match__1_splitter___redArg___closed__0_once, _init_l___private_Init_Data_Int_Order_0__Int_neg_match__1_splitter___redArg___closed__0);
v_isNeg_75_ = lean_int_dec_lt(v_n_71_, v_intZero_74_);
if (v_isNeg_75_ == 0)
{
lean_object* v_a_76_; lean_object* v___x_77_; 
lean_dec(v_h__2_73_);
v_a_76_ = lean_nat_abs(v_n_71_);
v___x_77_ = lean_apply_1(v_h__1_72_, v_a_76_);
return v___x_77_;
}
else
{
lean_object* v_abs_78_; lean_object* v_one_79_; lean_object* v_a_80_; lean_object* v___x_81_; 
lean_dec(v_h__1_72_);
v_abs_78_ = lean_nat_abs(v_n_71_);
v_one_79_ = lean_unsigned_to_nat(1u);
v_a_80_ = lean_nat_sub(v_abs_78_, v_one_79_);
lean_dec(v_abs_78_);
v___x_81_ = lean_apply_1(v_h__2_73_, v_a_80_);
return v___x_81_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Order_0__Int_neg_match__1_splitter___redArg___boxed(lean_object* v_n_82_, lean_object* v_h__1_83_, lean_object* v_h__2_84_){
_start:
{
lean_object* v_res_85_; 
v_res_85_ = l___private_Init_Data_Int_Order_0__Int_neg_match__1_splitter___redArg(v_n_82_, v_h__1_83_, v_h__2_84_);
lean_dec(v_n_82_);
return v_res_85_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Order_0__Int_neg_match__1_splitter(lean_object* v_motive_86_, lean_object* v_n_87_, lean_object* v_h__1_88_, lean_object* v_h__2_89_){
_start:
{
lean_object* v_intZero_90_; uint8_t v_isNeg_91_; 
v_intZero_90_ = lean_obj_once(&l___private_Init_Data_Int_Order_0__Int_neg_match__1_splitter___redArg___closed__0, &l___private_Init_Data_Int_Order_0__Int_neg_match__1_splitter___redArg___closed__0_once, _init_l___private_Init_Data_Int_Order_0__Int_neg_match__1_splitter___redArg___closed__0);
v_isNeg_91_ = lean_int_dec_lt(v_n_87_, v_intZero_90_);
if (v_isNeg_91_ == 0)
{
lean_object* v_a_92_; lean_object* v___x_93_; 
lean_dec(v_h__2_89_);
v_a_92_ = lean_nat_abs(v_n_87_);
v___x_93_ = lean_apply_1(v_h__1_88_, v_a_92_);
return v___x_93_;
}
else
{
lean_object* v_abs_94_; lean_object* v_one_95_; lean_object* v_a_96_; lean_object* v___x_97_; 
lean_dec(v_h__1_88_);
v_abs_94_ = lean_nat_abs(v_n_87_);
v_one_95_ = lean_unsigned_to_nat(1u);
v_a_96_ = lean_nat_sub(v_abs_94_, v_one_95_);
lean_dec(v_abs_94_);
v___x_97_ = lean_apply_1(v_h__2_89_, v_a_96_);
return v___x_97_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Order_0__Int_neg_match__1_splitter___boxed(lean_object* v_motive_98_, lean_object* v_n_99_, lean_object* v_h__1_100_, lean_object* v_h__2_101_){
_start:
{
lean_object* v_res_102_; 
v_res_102_ = l___private_Init_Data_Int_Order_0__Int_neg_match__1_splitter(v_motive_98_, v_n_99_, v_h__1_100_, v_h__2_101_);
lean_dec(v_n_99_);
return v_res_102_;
}
}
static lean_object* _init_l___private_Init_Data_Int_Order_0__Int_toNat_match__1_splitter___redArg___closed__0(void){
_start:
{
lean_object* v_natZero_103_; lean_object* v_intZero_104_; 
v_natZero_103_ = lean_unsigned_to_nat(0u);
v_intZero_104_ = lean_nat_to_int(v_natZero_103_);
return v_intZero_104_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Order_0__Int_toNat_match__1_splitter___redArg(lean_object* v_x_105_, lean_object* v_h__1_106_, lean_object* v_h__2_107_){
_start:
{
lean_object* v_intZero_108_; uint8_t v_isNeg_109_; 
v_intZero_108_ = lean_obj_once(&l___private_Init_Data_Int_Order_0__Int_toNat_match__1_splitter___redArg___closed__0, &l___private_Init_Data_Int_Order_0__Int_toNat_match__1_splitter___redArg___closed__0_once, _init_l___private_Init_Data_Int_Order_0__Int_toNat_match__1_splitter___redArg___closed__0);
v_isNeg_109_ = lean_int_dec_lt(v_x_105_, v_intZero_108_);
if (v_isNeg_109_ == 0)
{
lean_object* v_a_110_; lean_object* v___x_111_; 
lean_dec(v_h__2_107_);
v_a_110_ = lean_nat_abs(v_x_105_);
v___x_111_ = lean_apply_1(v_h__1_106_, v_a_110_);
return v___x_111_;
}
else
{
lean_object* v_abs_112_; lean_object* v_one_113_; lean_object* v_a_114_; lean_object* v___x_115_; 
lean_dec(v_h__1_106_);
v_abs_112_ = lean_nat_abs(v_x_105_);
v_one_113_ = lean_unsigned_to_nat(1u);
v_a_114_ = lean_nat_sub(v_abs_112_, v_one_113_);
lean_dec(v_abs_112_);
v___x_115_ = lean_apply_1(v_h__2_107_, v_a_114_);
return v___x_115_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Order_0__Int_toNat_match__1_splitter___redArg___boxed(lean_object* v_x_116_, lean_object* v_h__1_117_, lean_object* v_h__2_118_){
_start:
{
lean_object* v_res_119_; 
v_res_119_ = l___private_Init_Data_Int_Order_0__Int_toNat_match__1_splitter___redArg(v_x_116_, v_h__1_117_, v_h__2_118_);
lean_dec(v_x_116_);
return v_res_119_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Order_0__Int_toNat_match__1_splitter(lean_object* v_motive_120_, lean_object* v_x_121_, lean_object* v_h__1_122_, lean_object* v_h__2_123_){
_start:
{
lean_object* v_intZero_124_; uint8_t v_isNeg_125_; 
v_intZero_124_ = lean_obj_once(&l___private_Init_Data_Int_Order_0__Int_toNat_match__1_splitter___redArg___closed__0, &l___private_Init_Data_Int_Order_0__Int_toNat_match__1_splitter___redArg___closed__0_once, _init_l___private_Init_Data_Int_Order_0__Int_toNat_match__1_splitter___redArg___closed__0);
v_isNeg_125_ = lean_int_dec_lt(v_x_121_, v_intZero_124_);
if (v_isNeg_125_ == 0)
{
lean_object* v_a_126_; lean_object* v___x_127_; 
lean_dec(v_h__2_123_);
v_a_126_ = lean_nat_abs(v_x_121_);
v___x_127_ = lean_apply_1(v_h__1_122_, v_a_126_);
return v___x_127_;
}
else
{
lean_object* v_abs_128_; lean_object* v_one_129_; lean_object* v_a_130_; lean_object* v___x_131_; 
lean_dec(v_h__1_122_);
v_abs_128_ = lean_nat_abs(v_x_121_);
v_one_129_ = lean_unsigned_to_nat(1u);
v_a_130_ = lean_nat_sub(v_abs_128_, v_one_129_);
lean_dec(v_abs_128_);
v___x_131_ = lean_apply_1(v_h__2_123_, v_a_130_);
return v___x_131_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Order_0__Int_toNat_match__1_splitter___boxed(lean_object* v_motive_132_, lean_object* v_x_133_, lean_object* v_h__1_134_, lean_object* v_h__2_135_){
_start:
{
lean_object* v_res_136_; 
v_res_136_ = l___private_Init_Data_Int_Order_0__Int_toNat_match__1_splitter(v_motive_132_, v_x_133_, v_h__1_134_, v_h__2_135_);
lean_dec(v_x_133_);
return v_res_136_;
}
}
static lean_object* _init_l___private_Init_Data_Int_Order_0__Int_sign_match__1_splitter___redArg___closed__0(void){
_start:
{
lean_object* v_natZero_137_; lean_object* v_intZero_138_; 
v_natZero_137_ = lean_unsigned_to_nat(0u);
v_intZero_138_ = lean_nat_to_int(v_natZero_137_);
return v_intZero_138_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Order_0__Int_sign_match__1_splitter___redArg(lean_object* v_x_139_, lean_object* v_h__1_140_, lean_object* v_h__2_141_, lean_object* v_h__3_142_){
_start:
{
lean_object* v_natZero_143_; lean_object* v_intZero_144_; uint8_t v_isNeg_145_; 
v_natZero_143_ = lean_unsigned_to_nat(0u);
v_intZero_144_ = lean_obj_once(&l___private_Init_Data_Int_Order_0__Int_sign_match__1_splitter___redArg___closed__0, &l___private_Init_Data_Int_Order_0__Int_sign_match__1_splitter___redArg___closed__0_once, _init_l___private_Init_Data_Int_Order_0__Int_sign_match__1_splitter___redArg___closed__0);
v_isNeg_145_ = lean_int_dec_lt(v_x_139_, v_intZero_144_);
if (v_isNeg_145_ == 0)
{
lean_object* v_a_146_; uint8_t v_isZero_147_; 
lean_dec(v_h__3_142_);
v_a_146_ = lean_nat_abs(v_x_139_);
v_isZero_147_ = lean_nat_dec_eq(v_a_146_, v_natZero_143_);
if (v_isZero_147_ == 1)
{
lean_object* v___x_148_; lean_object* v___x_149_; 
lean_dec(v_a_146_);
lean_dec(v_h__1_140_);
v___x_148_ = lean_box(0);
v___x_149_ = lean_apply_1(v_h__2_141_, v___x_148_);
return v___x_149_;
}
else
{
lean_object* v_one_150_; lean_object* v_n_151_; lean_object* v___x_152_; 
lean_dec(v_h__2_141_);
v_one_150_ = lean_unsigned_to_nat(1u);
v_n_151_ = lean_nat_sub(v_a_146_, v_one_150_);
lean_dec(v_a_146_);
v___x_152_ = lean_apply_1(v_h__1_140_, v_n_151_);
return v___x_152_;
}
}
else
{
lean_object* v_abs_153_; lean_object* v_one_154_; lean_object* v_a_155_; lean_object* v___x_156_; 
lean_dec(v_h__2_141_);
lean_dec(v_h__1_140_);
v_abs_153_ = lean_nat_abs(v_x_139_);
v_one_154_ = lean_unsigned_to_nat(1u);
v_a_155_ = lean_nat_sub(v_abs_153_, v_one_154_);
lean_dec(v_abs_153_);
v___x_156_ = lean_apply_1(v_h__3_142_, v_a_155_);
return v___x_156_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Order_0__Int_sign_match__1_splitter___redArg___boxed(lean_object* v_x_157_, lean_object* v_h__1_158_, lean_object* v_h__2_159_, lean_object* v_h__3_160_){
_start:
{
lean_object* v_res_161_; 
v_res_161_ = l___private_Init_Data_Int_Order_0__Int_sign_match__1_splitter___redArg(v_x_157_, v_h__1_158_, v_h__2_159_, v_h__3_160_);
lean_dec(v_x_157_);
return v_res_161_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Order_0__Int_sign_match__1_splitter(lean_object* v_motive_162_, lean_object* v_x_163_, lean_object* v_h__1_164_, lean_object* v_h__2_165_, lean_object* v_h__3_166_){
_start:
{
lean_object* v_natZero_167_; lean_object* v_intZero_168_; uint8_t v_isNeg_169_; 
v_natZero_167_ = lean_unsigned_to_nat(0u);
v_intZero_168_ = lean_obj_once(&l___private_Init_Data_Int_Order_0__Int_sign_match__1_splitter___redArg___closed__0, &l___private_Init_Data_Int_Order_0__Int_sign_match__1_splitter___redArg___closed__0_once, _init_l___private_Init_Data_Int_Order_0__Int_sign_match__1_splitter___redArg___closed__0);
v_isNeg_169_ = lean_int_dec_lt(v_x_163_, v_intZero_168_);
if (v_isNeg_169_ == 0)
{
lean_object* v_a_170_; uint8_t v_isZero_171_; 
lean_dec(v_h__3_166_);
v_a_170_ = lean_nat_abs(v_x_163_);
v_isZero_171_ = lean_nat_dec_eq(v_a_170_, v_natZero_167_);
if (v_isZero_171_ == 1)
{
lean_object* v___x_172_; lean_object* v___x_173_; 
lean_dec(v_a_170_);
lean_dec(v_h__1_164_);
v___x_172_ = lean_box(0);
v___x_173_ = lean_apply_1(v_h__2_165_, v___x_172_);
return v___x_173_;
}
else
{
lean_object* v_one_174_; lean_object* v_n_175_; lean_object* v___x_176_; 
lean_dec(v_h__2_165_);
v_one_174_ = lean_unsigned_to_nat(1u);
v_n_175_ = lean_nat_sub(v_a_170_, v_one_174_);
lean_dec(v_a_170_);
v___x_176_ = lean_apply_1(v_h__1_164_, v_n_175_);
return v___x_176_;
}
}
else
{
lean_object* v_abs_177_; lean_object* v_one_178_; lean_object* v_a_179_; lean_object* v___x_180_; 
lean_dec(v_h__2_165_);
lean_dec(v_h__1_164_);
v_abs_177_ = lean_nat_abs(v_x_163_);
v_one_178_ = lean_unsigned_to_nat(1u);
v_a_179_ = lean_nat_sub(v_abs_177_, v_one_178_);
lean_dec(v_abs_177_);
v___x_180_ = lean_apply_1(v_h__3_166_, v_a_179_);
return v___x_180_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Int_Order_0__Int_sign_match__1_splitter___boxed(lean_object* v_motive_181_, lean_object* v_x_182_, lean_object* v_h__1_183_, lean_object* v_h__2_184_, lean_object* v_h__3_185_){
_start:
{
lean_object* v_res_186_; 
v_res_186_ = l___private_Init_Data_Int_Order_0__Int_sign_match__1_splitter(v_motive_181_, v_x_182_, v_h__1_183_, v_h__2_184_, v_h__3_185_);
lean_dec(v_x_182_);
return v_res_186_;
}
}
lean_object* runtime_initialize_Init_Data_Order_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Order_Classes(uint8_t builtin);
lean_object* runtime_initialize_Init_NotationExtra(uint8_t builtin);
lean_object* runtime_initialize_Init_ByCases(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Int_Lemmas(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_Int_Order(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Order_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Order_Classes(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_NotationExtra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_ByCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Int_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_Int_Order(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Order_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_Order_Classes(uint8_t builtin);
lean_object* initialize_Init_NotationExtra(uint8_t builtin);
lean_object* initialize_Init_ByCases(uint8_t builtin);
lean_object* initialize_Init_Data_Int_Lemmas(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_Int_Order(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Order_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Order_Classes(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_NotationExtra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_ByCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Int_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Int_Order(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_Int_Order(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_Int_Order(builtin);
}
#ifdef __cplusplus
}
#endif
