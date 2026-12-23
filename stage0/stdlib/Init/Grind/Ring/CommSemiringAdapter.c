// Lean compiler output
// Module: Init.Grind.Ring.CommSemiringAdapter
// Imports: public import Init.Grind.Ring.Envelope public import Init.Grind.Ring.CommSolver import Init.Data.Int.LemmasAux import Init.Omega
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
lean_object* l_Lean_Grind_CommRing_Mon_denote___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Grind_CommRing_Poly_ofVar(lean_object*);
lean_object* l_Lean_Grind_CommRing_Poly_combine(lean_object*, lean_object*);
lean_object* l_Lean_Grind_CommRing_Poly_mul__nc(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Int_pow(lean_object*, lean_object*);
lean_object* l_Lean_Grind_CommRing_Poly_ofMon(lean_object*);
lean_object* l_Lean_Grind_CommRing_Poly_pow__nc(lean_object*, lean_object*);
lean_object* l_Lean_Grind_CommRing_Poly_mul(lean_object*, lean_object*);
lean_object* l_Lean_Grind_CommRing_Poly_pow(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Grind_CommRing_Expr_toPolyS_spec__0(lean_object*);
static lean_once_cell_t l_Lean_Grind_CommRing_Expr_toPolyS___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Grind_CommRing_Expr_toPolyS___closed__0;
static lean_once_cell_t l_Lean_Grind_CommRing_Expr_toPolyS___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Grind_CommRing_Expr_toPolyS___closed__1;
static lean_once_cell_t l_Lean_Grind_CommRing_Expr_toPolyS___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Grind_CommRing_Expr_toPolyS___closed__2;
static lean_once_cell_t l_Lean_Grind_CommRing_Expr_toPolyS___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Grind_CommRing_Expr_toPolyS___closed__3;
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_toPolyS(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_toPolyS__nc(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_denoteSInt___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_denoteSInt___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_denoteSInt(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_denoteSInt___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteS___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteS___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteS(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteS___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteSList___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteSList___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteSList(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteSList___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Grind_CommRing_Expr_toPolyS_spec__0(lean_object* v_a_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_nat_to_int(v_a_1_);
return v___x_2_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_Expr_toPolyS___closed__0(void){
_start:
{
lean_object* v___x_3_; lean_object* v___x_4_; 
v___x_3_ = lean_unsigned_to_nat(1u);
v___x_4_ = lean_nat_to_int(v___x_3_);
return v___x_4_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_Expr_toPolyS___closed__1(void){
_start:
{
lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_5_ = lean_obj_once(&l_Lean_Grind_CommRing_Expr_toPolyS___closed__0, &l_Lean_Grind_CommRing_Expr_toPolyS___closed__0_once, _init_l_Lean_Grind_CommRing_Expr_toPolyS___closed__0);
v___x_6_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6_, 0, v___x_5_);
return v___x_6_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_Expr_toPolyS___closed__2(void){
_start:
{
lean_object* v___x_7_; lean_object* v___x_8_; 
v___x_7_ = lean_unsigned_to_nat(0u);
v___x_8_ = lean_nat_to_int(v___x_7_);
return v___x_8_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_Expr_toPolyS___closed__3(void){
_start:
{
lean_object* v___x_9_; lean_object* v___x_10_; 
v___x_9_ = lean_obj_once(&l_Lean_Grind_CommRing_Expr_toPolyS___closed__2, &l_Lean_Grind_CommRing_Expr_toPolyS___closed__2_once, _init_l_Lean_Grind_CommRing_Expr_toPolyS___closed__2);
v___x_10_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_10_, 0, v___x_9_);
return v___x_10_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_toPolyS(lean_object* v_x_11_){
_start:
{
switch(lean_obj_tag(v_x_11_))
{
case 0:
{
lean_object* v_k_12_; lean_object* v___x_14_; uint8_t v_isShared_15_; uint8_t v_isSharedCheck_21_; 
v_k_12_ = lean_ctor_get(v_x_11_, 0);
v_isSharedCheck_21_ = !lean_is_exclusive(v_x_11_);
if (v_isSharedCheck_21_ == 0)
{
v___x_14_ = v_x_11_;
v_isShared_15_ = v_isSharedCheck_21_;
goto v_resetjp_13_;
}
else
{
lean_inc(v_k_12_);
lean_dec(v_x_11_);
v___x_14_ = lean_box(0);
v_isShared_15_ = v_isSharedCheck_21_;
goto v_resetjp_13_;
}
v_resetjp_13_:
{
lean_object* v___x_16_; lean_object* v___x_17_; lean_object* v___x_19_; 
v___x_16_ = lean_nat_abs(v_k_12_);
lean_dec(v_k_12_);
v___x_17_ = lean_nat_to_int(v___x_16_);
if (v_isShared_15_ == 0)
{
lean_ctor_set(v___x_14_, 0, v___x_17_);
v___x_19_ = v___x_14_;
goto v_reusejp_18_;
}
else
{
lean_object* v_reuseFailAlloc_20_; 
v_reuseFailAlloc_20_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_20_, 0, v___x_17_);
v___x_19_ = v_reuseFailAlloc_20_;
goto v_reusejp_18_;
}
v_reusejp_18_:
{
return v___x_19_;
}
}
}
case 1:
{
lean_object* v_k_22_; lean_object* v___x_24_; uint8_t v_isShared_25_; uint8_t v_isSharedCheck_30_; 
v_k_22_ = lean_ctor_get(v_x_11_, 0);
v_isSharedCheck_30_ = !lean_is_exclusive(v_x_11_);
if (v_isSharedCheck_30_ == 0)
{
v___x_24_ = v_x_11_;
v_isShared_25_ = v_isSharedCheck_30_;
goto v_resetjp_23_;
}
else
{
lean_inc(v_k_22_);
lean_dec(v_x_11_);
v___x_24_ = lean_box(0);
v_isShared_25_ = v_isSharedCheck_30_;
goto v_resetjp_23_;
}
v_resetjp_23_:
{
lean_object* v___x_26_; lean_object* v___x_28_; 
v___x_26_ = lean_nat_to_int(v_k_22_);
if (v_isShared_25_ == 0)
{
lean_ctor_set_tag(v___x_24_, 0);
lean_ctor_set(v___x_24_, 0, v___x_26_);
v___x_28_ = v___x_24_;
goto v_reusejp_27_;
}
else
{
lean_object* v_reuseFailAlloc_29_; 
v_reuseFailAlloc_29_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_29_, 0, v___x_26_);
v___x_28_ = v_reuseFailAlloc_29_;
goto v_reusejp_27_;
}
v_reusejp_27_:
{
return v___x_28_;
}
}
}
case 3:
{
lean_object* v_i_31_; lean_object* v___x_32_; 
v_i_31_ = lean_ctor_get(v_x_11_, 0);
lean_inc(v_i_31_);
lean_dec_ref_known(v_x_11_, 1);
v___x_32_ = l_Lean_Grind_CommRing_Poly_ofVar(v_i_31_);
return v___x_32_;
}
case 5:
{
lean_object* v_a_33_; lean_object* v_b_34_; lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v___x_37_; 
v_a_33_ = lean_ctor_get(v_x_11_, 0);
lean_inc_ref(v_a_33_);
v_b_34_ = lean_ctor_get(v_x_11_, 1);
lean_inc_ref(v_b_34_);
lean_dec_ref_known(v_x_11_, 2);
v___x_35_ = l_Lean_Grind_CommRing_Expr_toPolyS(v_a_33_);
v___x_36_ = l_Lean_Grind_CommRing_Expr_toPolyS(v_b_34_);
v___x_37_ = l_Lean_Grind_CommRing_Poly_combine(v___x_35_, v___x_36_);
return v___x_37_;
}
case 7:
{
lean_object* v_a_38_; lean_object* v_b_39_; lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; 
v_a_38_ = lean_ctor_get(v_x_11_, 0);
lean_inc_ref(v_a_38_);
v_b_39_ = lean_ctor_get(v_x_11_, 1);
lean_inc_ref(v_b_39_);
lean_dec_ref_known(v_x_11_, 2);
v___x_40_ = l_Lean_Grind_CommRing_Expr_toPolyS(v_a_38_);
v___x_41_ = l_Lean_Grind_CommRing_Expr_toPolyS(v_b_39_);
v___x_42_ = l_Lean_Grind_CommRing_Poly_mul(v___x_40_, v___x_41_);
return v___x_42_;
}
case 8:
{
lean_object* v_a_43_; lean_object* v_k_44_; lean_object* v___x_46_; uint8_t v_isShared_47_; uint8_t v_isSharedCheck_71_; 
v_a_43_ = lean_ctor_get(v_x_11_, 0);
v_k_44_ = lean_ctor_get(v_x_11_, 1);
v_isSharedCheck_71_ = !lean_is_exclusive(v_x_11_);
if (v_isSharedCheck_71_ == 0)
{
v___x_46_ = v_x_11_;
v_isShared_47_ = v_isSharedCheck_71_;
goto v_resetjp_45_;
}
else
{
lean_inc(v_k_44_);
lean_inc(v_a_43_);
lean_dec(v_x_11_);
v___x_46_ = lean_box(0);
v_isShared_47_ = v_isSharedCheck_71_;
goto v_resetjp_45_;
}
v_resetjp_45_:
{
lean_object* v___x_48_; uint8_t v___x_49_; 
v___x_48_ = lean_unsigned_to_nat(0u);
v___x_49_ = lean_nat_dec_eq(v_k_44_, v___x_48_);
if (v___x_49_ == 0)
{
switch(lean_obj_tag(v_a_43_))
{
case 0:
{
lean_object* v_k_50_; lean_object* v___x_52_; uint8_t v_isShared_53_; uint8_t v_isSharedCheck_60_; 
lean_del_object(v___x_46_);
v_k_50_ = lean_ctor_get(v_a_43_, 0);
v_isSharedCheck_60_ = !lean_is_exclusive(v_a_43_);
if (v_isSharedCheck_60_ == 0)
{
v___x_52_ = v_a_43_;
v_isShared_53_ = v_isSharedCheck_60_;
goto v_resetjp_51_;
}
else
{
lean_inc(v_k_50_);
lean_dec(v_a_43_);
v___x_52_ = lean_box(0);
v_isShared_53_ = v_isSharedCheck_60_;
goto v_resetjp_51_;
}
v_resetjp_51_:
{
lean_object* v___x_54_; lean_object* v___x_55_; lean_object* v___x_56_; lean_object* v___x_58_; 
v___x_54_ = lean_nat_abs(v_k_50_);
lean_dec(v_k_50_);
v___x_55_ = lean_nat_to_int(v___x_54_);
v___x_56_ = l_Int_pow(v___x_55_, v_k_44_);
lean_dec(v_k_44_);
lean_dec(v___x_55_);
if (v_isShared_53_ == 0)
{
lean_ctor_set(v___x_52_, 0, v___x_56_);
v___x_58_ = v___x_52_;
goto v_reusejp_57_;
}
else
{
lean_object* v_reuseFailAlloc_59_; 
v_reuseFailAlloc_59_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_59_, 0, v___x_56_);
v___x_58_ = v_reuseFailAlloc_59_;
goto v_reusejp_57_;
}
v_reusejp_57_:
{
return v___x_58_;
}
}
}
case 3:
{
lean_object* v_i_61_; lean_object* v___x_63_; 
v_i_61_ = lean_ctor_get(v_a_43_, 0);
lean_inc(v_i_61_);
lean_dec_ref_known(v_a_43_, 1);
if (v_isShared_47_ == 0)
{
lean_ctor_set_tag(v___x_46_, 0);
lean_ctor_set(v___x_46_, 0, v_i_61_);
v___x_63_ = v___x_46_;
goto v_reusejp_62_;
}
else
{
lean_object* v_reuseFailAlloc_67_; 
v_reuseFailAlloc_67_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_67_, 0, v_i_61_);
lean_ctor_set(v_reuseFailAlloc_67_, 1, v_k_44_);
v___x_63_ = v_reuseFailAlloc_67_;
goto v_reusejp_62_;
}
v_reusejp_62_:
{
lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v___x_66_; 
v___x_64_ = lean_box(0);
v___x_65_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_65_, 0, v___x_63_);
lean_ctor_set(v___x_65_, 1, v___x_64_);
v___x_66_ = l_Lean_Grind_CommRing_Poly_ofMon(v___x_65_);
return v___x_66_;
}
}
default: 
{
lean_object* v___x_68_; lean_object* v___x_69_; 
lean_del_object(v___x_46_);
v___x_68_ = l_Lean_Grind_CommRing_Expr_toPolyS(v_a_43_);
v___x_69_ = l_Lean_Grind_CommRing_Poly_pow(v___x_68_, v_k_44_);
lean_dec(v_k_44_);
return v___x_69_;
}
}
}
else
{
lean_object* v___x_70_; 
lean_del_object(v___x_46_);
lean_dec(v_k_44_);
lean_dec_ref(v_a_43_);
v___x_70_ = lean_obj_once(&l_Lean_Grind_CommRing_Expr_toPolyS___closed__1, &l_Lean_Grind_CommRing_Expr_toPolyS___closed__1_once, _init_l_Lean_Grind_CommRing_Expr_toPolyS___closed__1);
return v___x_70_;
}
}
}
default: 
{
lean_object* v___x_72_; 
lean_dec_ref(v_x_11_);
v___x_72_ = lean_obj_once(&l_Lean_Grind_CommRing_Expr_toPolyS___closed__3, &l_Lean_Grind_CommRing_Expr_toPolyS___closed__3_once, _init_l_Lean_Grind_CommRing_Expr_toPolyS___closed__3);
return v___x_72_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Expr_toPolyS__nc(lean_object* v_x_73_){
_start:
{
switch(lean_obj_tag(v_x_73_))
{
case 0:
{
lean_object* v_k_74_; lean_object* v___x_76_; uint8_t v_isShared_77_; uint8_t v_isSharedCheck_83_; 
v_k_74_ = lean_ctor_get(v_x_73_, 0);
v_isSharedCheck_83_ = !lean_is_exclusive(v_x_73_);
if (v_isSharedCheck_83_ == 0)
{
v___x_76_ = v_x_73_;
v_isShared_77_ = v_isSharedCheck_83_;
goto v_resetjp_75_;
}
else
{
lean_inc(v_k_74_);
lean_dec(v_x_73_);
v___x_76_ = lean_box(0);
v_isShared_77_ = v_isSharedCheck_83_;
goto v_resetjp_75_;
}
v_resetjp_75_:
{
lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_81_; 
v___x_78_ = lean_nat_abs(v_k_74_);
lean_dec(v_k_74_);
v___x_79_ = lean_nat_to_int(v___x_78_);
if (v_isShared_77_ == 0)
{
lean_ctor_set(v___x_76_, 0, v___x_79_);
v___x_81_ = v___x_76_;
goto v_reusejp_80_;
}
else
{
lean_object* v_reuseFailAlloc_82_; 
v_reuseFailAlloc_82_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_82_, 0, v___x_79_);
v___x_81_ = v_reuseFailAlloc_82_;
goto v_reusejp_80_;
}
v_reusejp_80_:
{
return v___x_81_;
}
}
}
case 1:
{
lean_object* v_k_84_; lean_object* v___x_86_; uint8_t v_isShared_87_; uint8_t v_isSharedCheck_92_; 
v_k_84_ = lean_ctor_get(v_x_73_, 0);
v_isSharedCheck_92_ = !lean_is_exclusive(v_x_73_);
if (v_isSharedCheck_92_ == 0)
{
v___x_86_ = v_x_73_;
v_isShared_87_ = v_isSharedCheck_92_;
goto v_resetjp_85_;
}
else
{
lean_inc(v_k_84_);
lean_dec(v_x_73_);
v___x_86_ = lean_box(0);
v_isShared_87_ = v_isSharedCheck_92_;
goto v_resetjp_85_;
}
v_resetjp_85_:
{
lean_object* v___x_88_; lean_object* v___x_90_; 
v___x_88_ = lean_nat_to_int(v_k_84_);
if (v_isShared_87_ == 0)
{
lean_ctor_set_tag(v___x_86_, 0);
lean_ctor_set(v___x_86_, 0, v___x_88_);
v___x_90_ = v___x_86_;
goto v_reusejp_89_;
}
else
{
lean_object* v_reuseFailAlloc_91_; 
v_reuseFailAlloc_91_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_91_, 0, v___x_88_);
v___x_90_ = v_reuseFailAlloc_91_;
goto v_reusejp_89_;
}
v_reusejp_89_:
{
return v___x_90_;
}
}
}
case 3:
{
lean_object* v_i_93_; lean_object* v___x_94_; 
v_i_93_ = lean_ctor_get(v_x_73_, 0);
lean_inc(v_i_93_);
lean_dec_ref_known(v_x_73_, 1);
v___x_94_ = l_Lean_Grind_CommRing_Poly_ofVar(v_i_93_);
return v___x_94_;
}
case 5:
{
lean_object* v_a_95_; lean_object* v_b_96_; lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; 
v_a_95_ = lean_ctor_get(v_x_73_, 0);
lean_inc_ref(v_a_95_);
v_b_96_ = lean_ctor_get(v_x_73_, 1);
lean_inc_ref(v_b_96_);
lean_dec_ref_known(v_x_73_, 2);
v___x_97_ = l_Lean_Grind_CommRing_Expr_toPolyS__nc(v_a_95_);
v___x_98_ = l_Lean_Grind_CommRing_Expr_toPolyS__nc(v_b_96_);
v___x_99_ = l_Lean_Grind_CommRing_Poly_combine(v___x_97_, v___x_98_);
return v___x_99_;
}
case 7:
{
lean_object* v_a_100_; lean_object* v_b_101_; lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_104_; 
v_a_100_ = lean_ctor_get(v_x_73_, 0);
lean_inc_ref(v_a_100_);
v_b_101_ = lean_ctor_get(v_x_73_, 1);
lean_inc_ref(v_b_101_);
lean_dec_ref_known(v_x_73_, 2);
v___x_102_ = l_Lean_Grind_CommRing_Expr_toPolyS__nc(v_a_100_);
v___x_103_ = l_Lean_Grind_CommRing_Expr_toPolyS__nc(v_b_101_);
v___x_104_ = l_Lean_Grind_CommRing_Poly_mul__nc(v___x_102_, v___x_103_);
return v___x_104_;
}
case 8:
{
lean_object* v_a_105_; lean_object* v_k_106_; lean_object* v___x_108_; uint8_t v_isShared_109_; uint8_t v_isSharedCheck_133_; 
v_a_105_ = lean_ctor_get(v_x_73_, 0);
v_k_106_ = lean_ctor_get(v_x_73_, 1);
v_isSharedCheck_133_ = !lean_is_exclusive(v_x_73_);
if (v_isSharedCheck_133_ == 0)
{
v___x_108_ = v_x_73_;
v_isShared_109_ = v_isSharedCheck_133_;
goto v_resetjp_107_;
}
else
{
lean_inc(v_k_106_);
lean_inc(v_a_105_);
lean_dec(v_x_73_);
v___x_108_ = lean_box(0);
v_isShared_109_ = v_isSharedCheck_133_;
goto v_resetjp_107_;
}
v_resetjp_107_:
{
lean_object* v___x_110_; uint8_t v___x_111_; 
v___x_110_ = lean_unsigned_to_nat(0u);
v___x_111_ = lean_nat_dec_eq(v_k_106_, v___x_110_);
if (v___x_111_ == 0)
{
switch(lean_obj_tag(v_a_105_))
{
case 0:
{
lean_object* v_k_112_; lean_object* v___x_114_; uint8_t v_isShared_115_; uint8_t v_isSharedCheck_122_; 
lean_del_object(v___x_108_);
v_k_112_ = lean_ctor_get(v_a_105_, 0);
v_isSharedCheck_122_ = !lean_is_exclusive(v_a_105_);
if (v_isSharedCheck_122_ == 0)
{
v___x_114_ = v_a_105_;
v_isShared_115_ = v_isSharedCheck_122_;
goto v_resetjp_113_;
}
else
{
lean_inc(v_k_112_);
lean_dec(v_a_105_);
v___x_114_ = lean_box(0);
v_isShared_115_ = v_isSharedCheck_122_;
goto v_resetjp_113_;
}
v_resetjp_113_:
{
lean_object* v___x_116_; lean_object* v___x_117_; lean_object* v___x_118_; lean_object* v___x_120_; 
v___x_116_ = lean_nat_abs(v_k_112_);
lean_dec(v_k_112_);
v___x_117_ = lean_nat_to_int(v___x_116_);
v___x_118_ = l_Int_pow(v___x_117_, v_k_106_);
lean_dec(v_k_106_);
lean_dec(v___x_117_);
if (v_isShared_115_ == 0)
{
lean_ctor_set(v___x_114_, 0, v___x_118_);
v___x_120_ = v___x_114_;
goto v_reusejp_119_;
}
else
{
lean_object* v_reuseFailAlloc_121_; 
v_reuseFailAlloc_121_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_121_, 0, v___x_118_);
v___x_120_ = v_reuseFailAlloc_121_;
goto v_reusejp_119_;
}
v_reusejp_119_:
{
return v___x_120_;
}
}
}
case 3:
{
lean_object* v_i_123_; lean_object* v___x_125_; 
v_i_123_ = lean_ctor_get(v_a_105_, 0);
lean_inc(v_i_123_);
lean_dec_ref_known(v_a_105_, 1);
if (v_isShared_109_ == 0)
{
lean_ctor_set_tag(v___x_108_, 0);
lean_ctor_set(v___x_108_, 0, v_i_123_);
v___x_125_ = v___x_108_;
goto v_reusejp_124_;
}
else
{
lean_object* v_reuseFailAlloc_129_; 
v_reuseFailAlloc_129_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_129_, 0, v_i_123_);
lean_ctor_set(v_reuseFailAlloc_129_, 1, v_k_106_);
v___x_125_ = v_reuseFailAlloc_129_;
goto v_reusejp_124_;
}
v_reusejp_124_:
{
lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; 
v___x_126_ = lean_box(0);
v___x_127_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_127_, 0, v___x_125_);
lean_ctor_set(v___x_127_, 1, v___x_126_);
v___x_128_ = l_Lean_Grind_CommRing_Poly_ofMon(v___x_127_);
return v___x_128_;
}
}
default: 
{
lean_object* v___x_130_; lean_object* v___x_131_; 
lean_del_object(v___x_108_);
v___x_130_ = l_Lean_Grind_CommRing_Expr_toPolyS__nc(v_a_105_);
v___x_131_ = l_Lean_Grind_CommRing_Poly_pow__nc(v___x_130_, v_k_106_);
lean_dec(v_k_106_);
return v___x_131_;
}
}
}
else
{
lean_object* v___x_132_; 
lean_del_object(v___x_108_);
lean_dec(v_k_106_);
lean_dec_ref(v_a_105_);
v___x_132_ = lean_obj_once(&l_Lean_Grind_CommRing_Expr_toPolyS___closed__1, &l_Lean_Grind_CommRing_Expr_toPolyS___closed__1_once, _init_l_Lean_Grind_CommRing_Expr_toPolyS___closed__1);
return v___x_132_;
}
}
}
default: 
{
lean_object* v___x_134_; 
lean_dec_ref(v_x_73_);
v___x_134_ = lean_obj_once(&l_Lean_Grind_CommRing_Expr_toPolyS___closed__3, &l_Lean_Grind_CommRing_Expr_toPolyS___closed__3_once, _init_l_Lean_Grind_CommRing_Expr_toPolyS___closed__3);
return v___x_134_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_denoteSInt___redArg(lean_object* v_inst_135_, lean_object* v_k_136_){
_start:
{
lean_object* v___x_137_; lean_object* v___x_138_; uint8_t v___x_139_; 
v___x_137_ = lean_unsigned_to_nat(0u);
v___x_138_ = lean_obj_once(&l_Lean_Grind_CommRing_Expr_toPolyS___closed__2, &l_Lean_Grind_CommRing_Expr_toPolyS___closed__2_once, _init_l_Lean_Grind_CommRing_Expr_toPolyS___closed__2);
v___x_139_ = lean_int_dec_lt(v_k_136_, v___x_138_);
if (v___x_139_ == 0)
{
lean_object* v_ofNat_140_; lean_object* v___x_141_; lean_object* v___x_142_; 
v_ofNat_140_ = lean_ctor_get(v_inst_135_, 3);
lean_inc(v_ofNat_140_);
lean_dec_ref(v_inst_135_);
v___x_141_ = lean_nat_abs(v_k_136_);
v___x_142_ = lean_apply_1(v_ofNat_140_, v___x_141_);
return v___x_142_;
}
else
{
lean_object* v_ofNat_143_; lean_object* v___x_144_; 
v_ofNat_143_ = lean_ctor_get(v_inst_135_, 3);
lean_inc(v_ofNat_143_);
lean_dec_ref(v_inst_135_);
v___x_144_ = lean_apply_1(v_ofNat_143_, v___x_137_);
return v___x_144_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_denoteSInt___redArg___boxed(lean_object* v_inst_145_, lean_object* v_k_146_){
_start:
{
lean_object* v_res_147_; 
v_res_147_ = l_Lean_Grind_CommRing_denoteSInt___redArg(v_inst_145_, v_k_146_);
lean_dec(v_k_146_);
return v_res_147_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_denoteSInt(lean_object* v_00_u03b1_148_, lean_object* v_inst_149_, lean_object* v_k_150_){
_start:
{
lean_object* v___x_151_; 
v___x_151_ = l_Lean_Grind_CommRing_denoteSInt___redArg(v_inst_149_, v_k_150_);
return v___x_151_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_denoteSInt___boxed(lean_object* v_00_u03b1_152_, lean_object* v_inst_153_, lean_object* v_k_154_){
_start:
{
lean_object* v_res_155_; 
v_res_155_ = l_Lean_Grind_CommRing_denoteSInt(v_00_u03b1_152_, v_inst_153_, v_k_154_);
lean_dec(v_k_154_);
return v_res_155_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteS___redArg(lean_object* v_inst_156_, lean_object* v_ctx_157_, lean_object* v_p_158_){
_start:
{
if (lean_obj_tag(v_p_158_) == 0)
{
lean_object* v_k_159_; lean_object* v___x_160_; 
v_k_159_ = lean_ctor_get(v_p_158_, 0);
lean_inc(v_k_159_);
lean_dec_ref_known(v_p_158_, 1);
v___x_160_ = l_Lean_Grind_CommRing_denoteSInt___redArg(v_inst_156_, v_k_159_);
lean_dec(v_k_159_);
return v___x_160_;
}
else
{
lean_object* v_toAdd_161_; lean_object* v_toMul_162_; lean_object* v_k_163_; lean_object* v_v_164_; lean_object* v_p_165_; lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; lean_object* v___x_170_; 
v_toAdd_161_ = lean_ctor_get(v_inst_156_, 0);
lean_inc(v_toAdd_161_);
v_toMul_162_ = lean_ctor_get(v_inst_156_, 1);
v_k_163_ = lean_ctor_get(v_p_158_, 0);
lean_inc(v_k_163_);
v_v_164_ = lean_ctor_get(v_p_158_, 1);
lean_inc(v_v_164_);
v_p_165_ = lean_ctor_get(v_p_158_, 2);
lean_inc_ref(v_p_165_);
lean_dec_ref_known(v_p_158_, 3);
lean_inc_ref_n(v_inst_156_, 2);
v___x_166_ = l_Lean_Grind_CommRing_denoteSInt___redArg(v_inst_156_, v_k_163_);
lean_dec(v_k_163_);
v___x_167_ = l_Lean_Grind_CommRing_Mon_denote___redArg(v_inst_156_, v_ctx_157_, v_v_164_);
lean_inc(v_toMul_162_);
v___x_168_ = lean_apply_2(v_toMul_162_, v___x_166_, v___x_167_);
v___x_169_ = l_Lean_Grind_CommRing_Poly_denoteS___redArg(v_inst_156_, v_ctx_157_, v_p_165_);
v___x_170_ = lean_apply_2(v_toAdd_161_, v___x_168_, v___x_169_);
return v___x_170_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteS___redArg___boxed(lean_object* v_inst_171_, lean_object* v_ctx_172_, lean_object* v_p_173_){
_start:
{
lean_object* v_res_174_; 
v_res_174_ = l_Lean_Grind_CommRing_Poly_denoteS___redArg(v_inst_171_, v_ctx_172_, v_p_173_);
lean_dec_ref(v_ctx_172_);
return v_res_174_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteS(lean_object* v_00_u03b1_175_, lean_object* v_inst_176_, lean_object* v_ctx_177_, lean_object* v_p_178_){
_start:
{
lean_object* v___x_179_; 
v___x_179_ = l_Lean_Grind_CommRing_Poly_denoteS___redArg(v_inst_176_, v_ctx_177_, v_p_178_);
return v___x_179_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteS___boxed(lean_object* v_00_u03b1_180_, lean_object* v_inst_181_, lean_object* v_ctx_182_, lean_object* v_p_183_){
_start:
{
lean_object* v_res_184_; 
v_res_184_ = l_Lean_Grind_CommRing_Poly_denoteS(v_00_u03b1_180_, v_inst_181_, v_ctx_182_, v_p_183_);
lean_dec_ref(v_ctx_182_);
return v_res_184_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteSList___redArg(lean_object* v_inst_185_, lean_object* v_ctx_186_, lean_object* v_x_187_){
_start:
{
if (lean_obj_tag(v_x_187_) == 0)
{
lean_object* v_ofNat_188_; lean_object* v___x_189_; lean_object* v___x_190_; 
v_ofNat_188_ = lean_ctor_get(v_inst_185_, 3);
lean_inc(v_ofNat_188_);
lean_dec_ref(v_inst_185_);
v___x_189_ = lean_unsigned_to_nat(0u);
v___x_190_ = lean_apply_1(v_ofNat_188_, v___x_189_);
return v___x_190_;
}
else
{
lean_object* v_toAdd_191_; lean_object* v_head_192_; lean_object* v_tail_193_; lean_object* v___x_194_; lean_object* v___x_195_; lean_object* v___x_196_; 
v_toAdd_191_ = lean_ctor_get(v_inst_185_, 0);
lean_inc(v_toAdd_191_);
v_head_192_ = lean_ctor_get(v_x_187_, 0);
lean_inc(v_head_192_);
v_tail_193_ = lean_ctor_get(v_x_187_, 1);
lean_inc(v_tail_193_);
lean_dec_ref_known(v_x_187_, 2);
lean_inc_ref(v_inst_185_);
v___x_194_ = l_Lean_Grind_CommRing_Poly_denoteS___redArg(v_inst_185_, v_ctx_186_, v_head_192_);
v___x_195_ = l_Lean_Grind_CommRing_Poly_denoteSList___redArg(v_inst_185_, v_ctx_186_, v_tail_193_);
v___x_196_ = lean_apply_2(v_toAdd_191_, v___x_194_, v___x_195_);
return v___x_196_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteSList___redArg___boxed(lean_object* v_inst_197_, lean_object* v_ctx_198_, lean_object* v_x_199_){
_start:
{
lean_object* v_res_200_; 
v_res_200_ = l_Lean_Grind_CommRing_Poly_denoteSList___redArg(v_inst_197_, v_ctx_198_, v_x_199_);
lean_dec_ref(v_ctx_198_);
return v_res_200_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteSList(lean_object* v_00_u03b1_201_, lean_object* v_inst_202_, lean_object* v_ctx_203_, lean_object* v_x_204_){
_start:
{
lean_object* v___x_205_; 
v___x_205_ = l_Lean_Grind_CommRing_Poly_denoteSList___redArg(v_inst_202_, v_ctx_203_, v_x_204_);
return v___x_205_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_denoteSList___boxed(lean_object* v_00_u03b1_206_, lean_object* v_inst_207_, lean_object* v_ctx_208_, lean_object* v_x_209_){
_start:
{
lean_object* v_res_210_; 
v_res_210_ = l_Lean_Grind_CommRing_Poly_denoteSList(v_00_u03b1_206_, v_inst_207_, v_ctx_208_, v_x_209_);
lean_dec_ref(v_ctx_208_);
return v_res_210_;
}
}
lean_object* runtime_initialize_Init_Grind_Ring_Envelope(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Ring_CommSolver(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Int_LemmasAux(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Grind_Ring_CommSemiringAdapter(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Grind_Ring_Envelope(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Ring_CommSolver(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Int_LemmasAux(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Grind_Ring_CommSemiringAdapter(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Grind_Ring_Envelope(uint8_t builtin);
lean_object* initialize_Init_Grind_Ring_CommSolver(uint8_t builtin);
lean_object* initialize_Init_Data_Int_LemmasAux(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Grind_Ring_CommSemiringAdapter(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Grind_Ring_Envelope(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Ring_CommSolver(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Int_LemmasAux(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Ring_CommSemiringAdapter(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Grind_Ring_CommSemiringAdapter(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Grind_Ring_CommSemiringAdapter(builtin);
}
#ifdef __cplusplus
}
#endif
